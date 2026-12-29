//! Native implementations of untrusted LRAT/CNF/process hot paths for `bv_decide`:
//! - `Std.Tactic.BVDecide.LRAT.parseLRATProof` and `lratProofToString` (`Std/Tactic/BVDecide/LRAT/Parser.lean`),
//! - `Lean.Meta.Tactic.BVDecide.LRAT.trim` (`Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean`),
//! - `Lean.Meta.Tactic.BVDecide.LratCert.ofFile` (`Lean/Meta/Tactic/BVDecide/LRAT/Cert.lean`), fusing read+parse+trim+format
//!   in flat Rust arrays when `trace.Meta.Tactic.sat` and `trace.profiler` are disabled,
//! - `Lean.Meta.Tactic.BVDecide.External.runInterruptible` (`Lean/Meta/Tactic/BVDecide/External.lean`), awaiting child exit
//!   directly on its condition variable instead of exponential `IO.sleep` polling,
//! - `Std.Internal.Sat.CNF.dimacs` (`Std/Internal/Sat/CNF/Dimacs.lean`).
//!
//! The final certificate check (`Std.Tactic.BVDecide.Reflect.verifyCert` / `Std.Tactic.BVDecide.LRAT.Internal.check`)
//! is not overridden here and runs Lean's own proved checker on the certificate.
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::core::Core;
use lean_rt::containers::Int;
use lean_rt::interp::Rt;
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::prims::io::{InterruptibleOutcome, run_interruptible_process};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Nat, Prod, Str};
use lean_rt::views::{
    BvTimedOut, CnfClause, CoreContext, CoreState, EstOut, EstOutView, Except, IoProcessOutput,
    IoSpawnArgs, IoStdioConfig, LratAction, LratActionView,
};
use num_bigint::{BigInt, BigUint, Sign};
use rustc_hash::FxHashMap;
use std::time::Duration;

type Action = LratAction<Array<Any>, Nat>;
type Ids = Array<Nat>;
type Resolution = Prod<Nat, Ids>;
type Proof = Array<Action>;
type Cnf = Array<CnfClause<Nat>>;
type Parsed<T> = Result<T, std::borrow::Cow<'static, str>>;

// ---------------------------------------------------------------------------
// 1. LRAT parser and serializer (Lean `Obj` and flat Rust representations)
// ---------------------------------------------------------------------------

fn add(id: Obj<Nat>, clause: Obj<Array<Any>>, rup: Obj<Ids>, rat: Obj<Array<Resolution>>) -> Parsed<Obj<Action>> {
    let Some(first) = clause.borrow().get(0) else {
        if !rat.borrow().is_empty() {
            return Err("There cannot be any ratHints for adding the empty clause".into());
        }
        return Ok(Obj::add_empty(id, rup));
    };
    if rat.borrow().is_empty() && !rup.borrow().is_empty() {
        return Ok(Obj::add_rup(id, clause, rup));
    }
    // A nonempty clause without hints is a RAT step with no resolution candidates.
    let first = first.downcast::<Int>().expect("a parsed literal");
    let (magnitude, positive) = if let Some(n) = first.small() {
        (Obj::of_u64(n.unsigned_abs()), n > 0)
    } else {
        let n = first.big();
        let (sign, magnitude) = n.into_parts();
        (Obj::of_big(magnitude.into()), sign == Sign::Plus)
    };
    let pivot = Obj::pair(magnitude, Obj::bool_of(positive).erase());
    Ok(Obj::add_rat(id, clause, pivot, rup, rat))
}

// The lists in an action are usually short, but a certificate can keep millions of them alive.
// Reuse the temporary storage and give each Lean array exactly as many slots as it needs.
#[derive(Default)]
struct Lists {
    clause: Vec<Obj<Any>>,
    ids: Vec<Obj<Nat>>,
    rat: Vec<Obj<Resolution>>,
}

fn finish<T>(items: &mut Vec<Obj<T>>) -> Obj<Array<T>> {
    if items.is_empty() { Obj::empty() } else { Obj::array_of(items.drain(..)) }
}

/// Arbitrary-precision nonnegative integer (`Nat`), compact for the common `usize` case.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Small(usize),
    Big(Box<BigUint>),
}

impl Atom {
    #[inline]
    fn from_big_uint(mag: BigUint) -> Self {
        if let Ok(x) = usize::try_from(&mag) {
            Atom::Small(x)
        } else {
            Atom::Big(Box::new(mag))
        }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    #[inline]
    fn peek(&self) -> Parsed<u8> {
        self.bytes.get(self.pos).copied().ok_or_else(|| "unexpected end of input".into())
    }

    #[inline]
    fn take(&mut self) -> Parsed<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Ok(b)
    }

    #[inline]
    fn skip(&mut self, b: u8) -> Parsed<()> {
        if self.peek()? != b {
            return Err(format!("expected: '{b}'").into());
        }
        self.pos += 1;
        Ok(())
    }

    fn actions(&mut self) -> Parsed<Obj<Proof>> {
        let binary = matches!(self.peek()?, b'a' | b'd');
        let mut lists = Lists::default();
        let mut actions = Vec::with_capacity((self.bytes.len() / 24).min(1 << 20));
        while self.pos < self.bytes.len() {
            if binary {
                actions.push(self.binary_action(&mut lists)?);
                continue;
            }
            if self.bytes[self.pos] == b'c' {
                while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\r' | b'\n') {
                    self.pos += 1;
                }
            } else {
                actions.push(self.text_action(&mut lists)?);
            }
            self.skip_newline()?;
        }
        Ok(finish(&mut actions))
    }

    #[inline(always)]
    fn skip_newline(&mut self) -> Parsed<()> {
        // skipByteChar LF <|> skipString CRLF reports the second alternative's mismatch.
        if self.bytes.get(self.pos) == Some(&b'\n') {
            self.pos += 1;
            Ok(())
        } else {
            for want in [b'\r', b'\n'] {
                let got = self.peek()?;
                if got != want {
                    return Err(format!("expected byte {want}, got {got}").into());
                }
                self.pos += 1;
            }
            Ok(())
        }
    }

    #[inline(always)]
    fn binary_lit(&mut self) -> Parsed<i64> {
        let b0 = self.take()?;
        if b0 == 0 {
            return Err("Invalid zero byte in literal".into());
        }
        if b0 < 128 {
            let magnitude = i64::from(b0 >> 1);
            return Ok(if b0 & 1 == 0 { magnitude } else { -magnitude });
        }
        let mut n = u32::from(b0 & 127);
        let mut shift = 7;
        loop {
            let b = self.take()?;
            if shift == 28 && b > 15 {
                return Err("Excessive literal".into());
            }
            if b == 0 {
                return Err("Invalid zero byte in literal".into());
            }
            n |= u32::from(b & 127) << shift;
            if b < 128 {
                let magnitude = i64::from(n >> 1);
                return Ok(if n & 1 == 0 { magnitude } else { -magnitude });
            }
            shift += 7;
        }
    }

    #[inline(always)]
    fn binary_pos(&mut self) -> Parsed<Obj<Nat>> {
        let n = self.binary_lit()?;
        if n <= 0 {
            return Err("parsed non positive lit where positive was expected".into());
        }
        Ok(Obj::small(n as usize))
    }

    fn binary_ids(&mut self, ids: &mut Vec<Obj<Nat>>) -> Parsed<Obj<Ids>> {
        loop {
            let b = self.peek()?;
            if b == 0 || b & 1 != 0 {
                return Ok(finish(ids));
            }
            ids.push(self.binary_pos()?);
        }
    }

    fn binary_action(&mut self, lists: &mut Lists) -> Parsed<Obj<Action>> {
        match self.take()? {
            b'd' => {
                let ids = self.binary_ids(&mut lists.ids)?;
                self.skip(0)?;
                Ok(Obj::<Action>::del(ids))
            }
            b'a' => {
                let id = self.binary_pos()?;
                while self.peek()? != 0 {
                    lists.clause.push(Obj::of_i64(self.binary_lit()?).erase());
                }
                self.skip(0)?;
                let rup = self.binary_ids(&mut lists.ids)?;
                while self.peek()? != 0 {
                    let n = self.binary_lit()?;
                    if n >= 0 {
                        return Err("parsed non negative lit where negative was expected".into());
                    }
                    lists.rat.push(Obj::pair(Obj::small((-n) as usize), self.binary_ids(&mut lists.ids)?));
                }
                self.skip(0)?;
                add(id, finish(&mut lists.clause), rup, finish(&mut lists.rat))
            }
            b => Err(format!("Expected a or d got: {b}").into()),
        }
    }

    /// Fast path for a positive decimal integer (`<= 17` digits, fits in `u64`) followed immediately
    /// by `' '`. Leaves `self.pos` unchanged and returns `None` on anything else so the exact slow
    /// path handles big integers, zero terminators, and parse errors identically to stock Lean.
    #[inline(always)]
    fn fast_pos_space(&mut self) -> Option<Obj<Nat>> {
        let bytes = self.bytes;
        let mut i = self.pos;
        let b0 = *bytes.get(i)?;
        if !b0.is_ascii_digit() {
            return None;
        }
        if b0 == b'0' && !bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
            return None;
        }
        let mut v = u64::from(b0 - b'0');
        i += 1;
        let limit = (self.pos + 18).min(bytes.len());
        while i < limit {
            let b = bytes[i];
            if b.is_ascii_digit() {
                v = v * 10 + u64::from(b - b'0');
                i += 1;
            } else if b == b' ' {
                if v == 0 {
                    return None;
                }
                self.pos = i + 1;
                return Some(Obj::of_u64(v));
            } else {
                return None;
            }
        }
        None
    }

    /// Fast path for a signed nonzero decimal literal (`<= 8` digits, always fits in a small `i32`
    /// `Int`) followed immediately by `' '`. Leaves `self.pos` unchanged on any fallback case.
    #[inline(always)]
    fn fast_lit_space(&mut self) -> Option<Obj<Any>> {
        let bytes = self.bytes;
        let mut i = self.pos;
        let mut b = *bytes.get(i)?;
        let neg = if b == b'-' {
            i += 1;
            b = *bytes.get(i)?;
            true
        } else {
            false
        };
        if !b.is_ascii_digit() {
            return None;
        }
        if b == b'0' && !bytes.get(i + 1).is_some_and(u8::is_ascii_digit) {
            return None;
        }
        let start_digits = i;
        let mut v = u32::from(b - b'0');
        i += 1;
        let limit = (start_digits + 9).min(bytes.len());
        while i < limit {
            let c = bytes[i];
            if c.is_ascii_digit() {
                v = v * 10 + u32::from(c - b'0');
                i += 1;
            } else if c == b' ' {
                if v == 0 {
                    return None;
                }
                self.pos = i + 1;
                let sv = if neg { -(v as i32) } else { v as i32 };
                return Some(Obj::of_i64(i64::from(sv)).erase());
            } else {
                return None;
            }
        }
        None
    }

    fn positive(&mut self) -> Parsed<Obj<Nat>> {
        let start = self.pos;
        let mut n = Some(0u64);
        while let Some(&b @ b'0'..=b'9') = self.bytes.get(self.pos) {
            n = n.and_then(|x| x.checked_mul(10)?.checked_add(u64::from(b - b'0')));
            self.pos += 1;
        }
        if self.pos == start {
            self.peek()?;
            return Err("digit expected".into());
        }
        match n {
            Some(0) => Err("id was 0".into()),
            Some(x) => Ok(Obj::of_u64(x)),
            None => Ok(Obj::of_big(BigInt::parse_bytes(&self.bytes[start..self.pos], 10).expect("decimal digits"))),
        }
    }

    fn text_lit(&mut self) -> Parsed<Obj<Any>> {
        let negative = self.peek()? == b'-';
        if negative {
            self.pos += 1;
        }
        let n = self.positive()?;
        let lit = if let Some(x) = n.borrow().small() {
            Obj::of_i64(if negative { -(x as i64) } else { x as i64 })
        } else {
            let x = n.borrow().big();
            Obj::<Int>::of_int(if negative { -x } else { x })
        };
        Ok(lit.erase())
    }

    // many (attempt p). A failed attempt leaves the iterator at the start of the item.
    #[inline]
    fn attempt<T>(&mut self, p: impl FnOnce(&mut Self) -> Parsed<T>) -> Option<T> {
        let pos = self.pos;
        match p(self) {
            Ok(x) => Some(x),
            Err(_) => {
                self.pos = pos;
                None
            }
        }
    }

    fn text_list<T>(&mut self, items: &mut Vec<Obj<T>>, item: fn(&mut Self) -> Parsed<Obj<T>>) -> Parsed<Obj<Array<T>>> {
        while let Some(x) = self.attempt(item) {
            // The trailing space is outside the attempt, so its failure commits.
            self.skip(b' ')?;
            items.push(x);
        }
        Ok(finish(items))
    }

    #[inline]
    fn text_ids(&mut self, ids: &mut Vec<Obj<Nat>>) -> Parsed<Obj<Ids>> {
        while let Some(id) = self.fast_pos_space() {
            ids.push(id);
        }
        // Any non-digit, or a lone `0` not followed by another digit, always fails `attempt(positive)`
        // and rewinds `self.pos`, ending the list without entering the slow path.
        if let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() && !(b == b'0' && !self.bytes.get(self.pos + 1).is_some_and(u8::is_ascii_digit)) {
                return self.text_list(ids, Self::positive);
            }
        }
        Ok(finish(ids))
    }

    #[inline]
    fn text_clause(&mut self, lits: &mut Vec<Obj<Any>>) -> Parsed<Obj<Array<Any>>> {
        while let Some(lit) = self.fast_lit_space() {
            lits.push(lit);
        }
        if let Some(&b) = self.bytes.get(self.pos) {
            if (b.is_ascii_digit() && !(b == b'0' && !self.bytes.get(self.pos + 1).is_some_and(u8::is_ascii_digit)))
                || b == b'-'
            {
                return self.text_list(lits, Self::text_lit);
            }
        }
        Ok(finish(lits))
    }

    fn resolution(&mut self, ids: &mut Vec<Obj<Nat>>) -> Parsed<Obj<Resolution>> {
        self.skip(b'-')?;
        let id = match self.fast_pos_space() {
            Some(id) => id,
            None => {
                let id = self.positive()?;
                self.skip(b' ')?;
                id
            }
        };
        Ok(Obj::pair(id, self.text_ids(ids)?))
    }

    fn text_action(&mut self, lists: &mut Lists) -> Parsed<Obj<Action>> {
        let id = match self.fast_pos_space() {
            Some(id) => id,
            None => {
                let id = self.positive()?;
                self.skip(b' ')?;
                id
            }
        };
        if self.peek()? == b'd' {
            self.pos += 1;
            self.skip(b' ')?;
            let ids = self.text_ids(&mut lists.ids)?;
            self.skip(b'0')?;
            return Ok(Obj::<Action>::del(ids));
        }
        let clause = self.text_clause(&mut lists.clause)?;
        self.skip(b'0')?;
        self.skip(b' ')?;
        let rup = self.text_ids(&mut lists.ids)?;
        while self.bytes.get(self.pos) == Some(&b'-') {
            let Some(hint) = self.attempt(|p| p.resolution(&mut lists.ids)) else { break };
            lists.rat.push(hint);
        }
        self.skip(b'0')?;
        add(id, clause, rup, finish(&mut lists.rat))
    }

}

fn id(out: &mut impl FnMut(&str), n: Ref<Nat>) {
    if let Some(n) = n.small() {
        out(itoa::Buffer::new().format(n));
    } else {
        out(&n.big().to_string());
    }
    out(" ");
}

fn ids(out: &mut impl FnMut(&str), list: Ref<Ids>) {
    for n in list.iter() {
        id(out, n);
    }
}

fn clause(out: &mut impl FnMut(&str), lits: Ref<Array<Any>>) {
    for lit in lits.iter() {
        let n = lit.downcast::<Int>().expect("a clause literal");
        if let Some(n) = n.small() {
            out(itoa::Buffer::new().format(n));
        } else {
            out(&n.big().to_string());
        }
        out(" ");
    }
    out("0 ");
}

fn print_actions(actions: Ref<Proof>, out: &mut impl FnMut(&str)) {
    for action in actions.iter() {
        match action.view() {
            LratActionView::AddEmpty(a) => {
                id(out, a.id_());
                out("0 ");
                ids(out, a.rup_hints());
            }
            LratActionView::AddRup(a) => {
                id(out, a.id_());
                clause(out, a.c());
                ids(out, a.rup_hints());
            }
            LratActionView::AddRat(a) => {
                id(out, a.id_());
                clause(out, a.c());
                ids(out, a.rup_hints());
                for hint in a.rat_hints().iter() {
                    out("-");
                    id(out, hint.fst());
                    ids(out, hint.snd());
                }
            }
            LratActionView::Del(a) => {
                out("1 d ");
                ids(out, a.ids());
            }
        }
        out("0\n");
    }
}

fn serialize(actions: Ref<Proof>) -> Obj<Str> {
    let mut buf = Vec::with_capacity(actions.len().saturating_mul(24));
    print_actions(actions, &mut |s| buf.extend_from_slice(s.as_bytes()));
    Obj::string_of_ascii(&buf)
}

// ---------------------------------------------------------------------------
// 2. Native LRAT trimmer (`Lean.Meta.Tactic.BVDecide.LRAT.trim`)
// ---------------------------------------------------------------------------

enum TrimOutcome {
    Ok(Obj<Proof>),
    Err(&'static str),
    Fallback,
}

/// Exact port of `Lean.Meta.Tactic.BVDecide.LRAT.trim` (`Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean`),
/// returning [`TrimOutcome::Fallback`] on oversized IDs or malformed step references so Lean's own
/// implementation handles every edge case without aborting.
fn trim_lean_proof(proof: Ref<'_, Proof>) -> TrimOutcome {
    let n = proof.len();
    let mut initial_id: Option<usize> = None;
    for i in 0..n {
        let act = proof.get(i).unwrap();
        let id = match act.view() {
            LratActionView::AddEmpty(a) => Some(a.id_()),
            LratActionView::AddRup(a) => Some(a.id_()),
            LratActionView::AddRat(a) => Some(a.id_()),
            LratActionView::Del(_) => None,
        };
        if let Some(id) = id {
            let Some(v) = id.small() else { return TrimOutcome::Fallback; };
            initial_id = Some(v);
            break;
        }
    }
    let Some(initial_id) = initial_id else {
        return TrimOutcome::Err("LRAT proof doesn't contain a proper first proof step.");
    };

    let mut empty_id: Option<usize> = None;
    for i in (0..n).rev() {
        if let LratActionView::AddEmpty(a) = proof.get(i).unwrap().view() {
            let Some(v) = a.id_().small() else { return TrimOutcome::Fallback; };
            empty_id = Some(v);
            break;
        }
    }
    let Some(empty_id) = empty_id else {
        return TrimOutcome::Err("LRAT proof doesn't contain the empty clause.");
    };
    if empty_id < initial_id {
        return TrimOutcome::Fallback;
    }

    // Build `id -> index in proof` map (later overwrites earlier, matching `HashMap.insert`).
    let mut by_id: FxHashMap<usize, usize> = FxHashMap::with_capacity_and_hasher(n, Default::default());
    for i in 0..n {
        let act = proof.get(i).unwrap();
        let step_id = match act.view() {
            LratActionView::AddEmpty(a) => Some(a.id_()),
            LratActionView::AddRup(a) => Some(a.id_()),
            LratActionView::AddRat(a) => Some(a.id_()),
            LratActionView::Del(_) => None,
        };
        if let Some(id) = step_id {
            let Some(sid) = id.small() else { return TrimOutcome::Fallback; };
            by_id.insert(sid, i);
        }
    }
    let proof_count = by_id.len();
    let Some(last_use_len) = initial_id.checked_add(proof_count).filter(|&len| len <= DENSE_LIMIT) else {
        return TrimOutcome::Fallback;
    };
    if empty_id - initial_id >= proof_count || proof_count > DENSE_LIMIT {
        return TrimOutcome::Fallback;
    }
    let mut used = vec![false; proof_count];
    let mut last_use = vec![-1i64; last_use_len];
    let mut mapped = vec![0usize; proof_count];

    let update_last_use = |last_use: &mut [i64], hint: usize, user: usize| -> bool {
        let Some(slot) = last_use.get_mut(hint) else {
            return false;
        };
        let u = user as i64;
        if u > *slot {
            *slot = u;
        }
        true
    };

    // DFS use-def analysis from `empty_id`.
    let mut worklist = vec![empty_id];
    while let Some(cur_id) = worklist.pop() {
        let idx = cur_id.saturating_sub(initial_id);
        if used.get(idx).copied().unwrap_or(false) {
            continue;
        }
        if cur_id >= initial_id {
            let Some(slot) = used.get_mut(idx) else {
                return TrimOutcome::Fallback;
            };
            *slot = true;
        }
        let Some(&pos) = by_id.get(&cur_id) else {
            if cur_id >= initial_id {
                return TrimOutcome::Fallback;
            }
            continue;
        };
        match proof.get(pos).unwrap().view() {
            LratActionView::AddEmpty(a) => {
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    if !update_last_use(&mut last_use, hv, cur_id) {
                        return TrimOutcome::Fallback;
                    }
                    worklist.push(hv);
                }
            }
            LratActionView::AddRup(a) => {
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    if !update_last_use(&mut last_use, hv, cur_id) {
                        return TrimOutcome::Fallback;
                    }
                    worklist.push(hv);
                }
            }
            LratActionView::AddRat(a) => {
                let mut rat_flat = Vec::new();
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    if !update_last_use(&mut last_use, hv, cur_id) {
                        return TrimOutcome::Fallback;
                    }
                }
                for rh in a.rat_hints().iter() {
                    let Some(a_id) = rh.fst().small() else { return TrimOutcome::Fallback; };
                    if !update_last_use(&mut last_use, a_id, cur_id) {
                        return TrimOutcome::Fallback;
                    }
                    rat_flat.push(a_id);
                    for h in rh.snd().iter() {
                        let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                        if !update_last_use(&mut last_use, hv, cur_id) {
                            return TrimOutcome::Fallback;
                        }
                        rat_flat.push(hv);
                    }
                }
                worklist.extend(rat_flat);
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    worklist.push(hv);
                }
            }
            LratActionView::Del(_) => {}
        }
    }

    let map_ident = |mapped: &[usize], ident: usize| -> Option<usize> {
        if ident < initial_id {
            Some(ident)
        } else {
            mapped.get(ident - initial_id).copied()
        }
    };

    let mut next_mapped = initial_id;
    let mut new_proof: Vec<Obj<Action>> = Vec::new();
    let mut del_buf: Vec<Obj<Nat>> = Vec::new();
    let mut rup_buf: Vec<Obj<Nat>> = Vec::new();
    let mut rat_buf: Vec<Obj<Resolution>> = Vec::new();

    for cur_id in initial_id..=empty_id {
        let idx = cur_id - initial_id;
        if !used.get(idx).copied().unwrap_or(false) {
            continue;
        }
        if let Some(slot) = mapped.get_mut(idx) {
            *slot = next_mapped;
        }
        let Some(pos) = by_id.remove(&cur_id) else {
            return TrimOutcome::Fallback;
        };
        let step = proof.get(pos).unwrap();
        del_buf.clear();
        let new_step = match step.view() {
            LratActionView::AddEmpty(a) => {
                rup_buf.clear();
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    let Some(mh) = map_ident(&mapped, hv) else { return TrimOutcome::Fallback; };
                    rup_buf.push(Obj::small(mh));
                }
                Obj::add_empty(Obj::small(next_mapped), finish(&mut rup_buf))
            }
            LratActionView::AddRup(a) => {
                rup_buf.clear();
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    let Some(mh) = map_ident(&mapped, hv) else { return TrimOutcome::Fallback; };
                    if cur_id != empty_id && last_use.get(hv).copied().unwrap_or(-1) == cur_id as i64 {
                        del_buf.push(Obj::small(mh));
                    }
                    rup_buf.push(Obj::small(mh));
                }
                Obj::add_rup(Obj::small(next_mapped), a.c().to_owned(), finish(&mut rup_buf))
            }
            LratActionView::AddRat(a) => {
                rup_buf.clear();
                for h in a.rup_hints().iter() {
                    let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                    let Some(mh) = map_ident(&mapped, hv) else { return TrimOutcome::Fallback; };
                    if cur_id != empty_id && last_use.get(hv).copied().unwrap_or(-1) == cur_id as i64 {
                        del_buf.push(Obj::small(mh));
                    }
                    rup_buf.push(Obj::small(mh));
                }
                let rup_arr = finish(&mut rup_buf);
                rat_buf.clear();
                for rh in a.rat_hints().iter() {
                    let Some(a_id) = rh.fst().small() else { return TrimOutcome::Fallback; };
                    let Some(ma) = map_ident(&mapped, a_id) else { return TrimOutcome::Fallback; };
                    if cur_id != empty_id && last_use.get(a_id).copied().unwrap_or(-1) == cur_id as i64 {
                        del_buf.push(Obj::small(ma));
                    }
                    rup_buf.clear();
                    for h in rh.snd().iter() {
                        let Some(hv) = h.small() else { return TrimOutcome::Fallback; };
                        let Some(mh) = map_ident(&mapped, hv) else { return TrimOutcome::Fallback; };
                        if cur_id != empty_id && last_use.get(hv).copied().unwrap_or(-1) == cur_id as i64 {
                            del_buf.push(Obj::small(mh));
                        }
                        rup_buf.push(Obj::small(mh));
                    }
                    rat_buf.push(Obj::pair(Obj::small(ma), finish(&mut rup_buf)));
                }
                Obj::add_rat(
                    Obj::small(next_mapped),
                    a.c().to_owned(),
                    a.pivot().to_owned(),
                    rup_arr,
                    finish(&mut rat_buf),
                )
            }
            LratActionView::Del(_) => return TrimOutcome::Fallback,
        };
        new_proof.push(new_step);
        if !del_buf.is_empty() {
            new_proof.push(Obj::<Action>::del(finish(&mut del_buf)));
        }
        next_mapped += 1;
    }
    TrimOutcome::Ok(finish(&mut new_proof))
}

// ---------------------------------------------------------------------------
// 4. Native DIMACS formatter (`Std.Internal.Sat.CNF.dimacs`)
// ---------------------------------------------------------------------------

fn print_dimacs_body(cnf: Ref<'_, Cnf>, out: &mut impl FnMut(&str)) -> Atom {
    let mut max_lit = Atom::Small(0);
    let mut buf = itoa::Buffer::new();
    for c in cnf.iter() {
        let atoms = c.atoms();
        let pols = c.polarities();
        let pol_bytes = pols.as_slice();
        let n = atoms.len();
        for i in 0..n {
            let nat = atoms.get(i).expect("clause atom");
            let pol = pol_bytes.get(i).copied().unwrap_or(0) != 0;
            if let Some(x) = nat.small() {
                if let Atom::Small(m) = max_lit {
                    if x > m {
                        max_lit = Atom::Small(x);
                    }
                }
                if !pol {
                    out("-");
                }
                if let Some(xp1) = x.checked_add(1) {
                    out(buf.format(xp1));
                } else {
                    let big = BigUint::from(x) + 1u8;
                    out(&big.to_string());
                }
            } else {
                let (_, mag) = nat.big().into_parts();
                let cur = Atom::from_big_uint(mag.clone());
                if cur > max_lit {
                    max_lit = cur;
                }
                if !pol {
                    out("-");
                }
                let big = mag + 1u8;
                out(&big.to_string());
            }
            out(" ");
        }
        out("0\n");
    }
    max_lit
}

fn cnf_dimacs(cnf: Ref<'_, Cnf>) -> Obj<Str> {
    let mut body = Vec::with_capacity(cnf.len().saturating_mul(16));
    let max_lit = print_dimacs_body(cnf, &mut |s| body.extend_from_slice(s.as_bytes()));
    let num_vars = match max_lit {
        Atom::Small(x) => match x.checked_add(1) {
            Some(v) => v.to_string(),
            None => (BigUint::from(x) + 1u8).to_string(),
        },
        Atom::Big(b) => (b.as_ref() + 1u8).to_string(),
    };
    let header = format!("p cnf {num_vars} {}\n", cnf.len());
    let total = header.len().checked_add(body.len()).expect("DIMACS total size");
    let body_str = std::str::from_utf8(&body).expect("DIMACS body is ASCII");
    Obj::string_from_parts(total, |mut out| {
        out(&header);
        out(body_str);
    })
}

#[inline]
fn eat_eol(bytes: &[u8], pos: &mut usize) -> bool {
    if *pos < bytes.len() && bytes[*pos] == b'\r' {
        *pos += 1;
    }
    if *pos < bytes.len() && bytes[*pos] == b'\n' {
        *pos += 1;
        true
    } else {
        false
    }
}

/// Fast-path scan for a nonzero `u32` (no leading zero) followed immediately by `' '`, advancing
/// `*pos` past the space. Returns `None` on leading zero, missing space, or overflow so callers
/// decline cleanly to Lean's arbitrary-precision parser.
#[inline(always)]
fn parse_text_u32_space(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let start = *pos;
    let b0 = *bytes.get(start)?;
    if !matches!(b0, b'1'..=b'9') {
        return None;
    }
    let mut v = u32::from(b0 - b'0');
    let mut i = start + 1;
    // Up to 9 digits (max 999_999_999) never overflow `u32`.
    let fast_end = (start + 9).min(bytes.len());
    while i < fast_end {
        let b = bytes[i];
        if b.is_ascii_digit() {
            v = v * 10 + u32::from(b - b'0');
            i += 1;
        } else if b == b' ' {
            *pos = i + 1;
            return Some(v);
        } else {
            return None;
        }
    }
    while let Some(&b) = bytes.get(i) {
        if b.is_ascii_digit() {
            v = v.checked_mul(10)?.checked_add(u32::from(b - b'0'))?;
            i += 1;
        } else if b == b' ' {
            *pos = i + 1;
            return Some(v);
        } else {
            return None;
        }
    }
    None
}

// ---------------------------------------------------------------------------
// 4. Flat u32 fused `LratCert.ofFile` (zero intermediate Lean `IntAction` objs)
// ---------------------------------------------------------------------------

/// Dense threshold for flat `Vec` ID tables in `FlatProof::trim`; larger IDs fall back to Lean.
const DENSE_LIMIT: usize = 16_777_216;

enum FlatStep {
    AddEmpty { id: u32, rup: (u32, u32) },
    AddRup { id: u32, clause: (u32, u32), rup: (u32, u32) },
    AddRat { id: u32, clause: (u32, u32), rup: (u32, u32), rat: (u32, u32) },
    Del { ids: (u32, u32) },
}

struct FlatProof {
    steps: Vec<FlatStep>,
    lits: Vec<i32>,
    hints: Vec<u32>,
    rat_pairs: Vec<(u32, u32, u32)>,
}

impl FlatProof {
    fn parse(bytes: &[u8]) -> Option<Self> {
        if bytes.is_empty() || bytes.len() > u32::MAX as usize {
            return None;
        }
        let mut out = FlatProof {
            steps: Vec::with_capacity(bytes.len() / 16 + 16),
            lits: Vec::with_capacity(bytes.len() / 8 + 16),
            hints: Vec::with_capacity(bytes.len() / 4 + 16),
            rat_pairs: Vec::new(),
        };
        if matches!(bytes[0], b'a' | b'd') {
            out.parse_binary(bytes)?;
        } else {
            out.parse_text(bytes)?;
        }
        Some(out)
    }

    fn parse_binary(&mut self, bytes: &[u8]) -> Option<()> {
        let mut pos = 0usize;
        let len = bytes.len();
        let read_u32 = |pos: &mut usize| -> Option<u32> {
            let b0 = *bytes.get(*pos)?;
            *pos += 1;
            if b0 < 0x80 {
                return (b0 != 0).then_some(u32::from(b0));
            }
            let mut acc = u64::from(b0 & 0x7f);
            let mut shift = 7u32;
            loop {
                if *pos >= len || shift >= 35 {
                    return None;
                }
                let b = bytes[*pos];
                *pos += 1;
                if b == 0 {
                    return None;
                }
                acc |= u64::from(b & 0x7f) << shift;
                if b < 0x80 {
                    break;
                }
                shift += 7;
            }
            if acc == 0 || acc > u32::MAX as u64 {
                return None;
            }
            Some(acc as u32)
        };
        let read_lit = |pos: &mut usize| -> Option<Option<i32>> {
            if *pos < len && bytes[*pos] == 0 {
                *pos += 1;
                return Some(None);
            }
            let raw = read_u32(pos)?;
            let mag = (raw >> 1) as i64;
            if mag == 0 || mag > i32::MAX as i64 {
                return None;
            }
            let signed = if (raw & 1) != 0 { -mag } else { mag };
            Some(Some(signed as i32))
        };
        while pos < len {
            let kind = bytes[pos];
            pos += 1;
            if kind == b'd' {
                let off = u32::try_from(self.hints.len()).ok()?;
                loop {
                    let Some(v) = read_lit(&mut pos)? else { break };
                    if v <= 0 {
                        return None;
                    }
                    self.hints.push(v as u32);
                }
                let count = (self.hints.len() as u32) - off;
                self.steps.push(FlatStep::Del { ids: (off, count) });
            } else if kind == b'a' {
                let raw_id = read_u32(&mut pos)?;
                if (raw_id & 1) != 0 {
                    return None;
                }
                let id = raw_id >> 1;
                if id == 0 {
                    return None;
                }
                let coff = u32::try_from(self.lits.len()).ok()?;
                loop {
                    let Some(lit) = read_lit(&mut pos)? else { break };
                    self.lits.push(lit);
                }
                let clen = (self.lits.len() as u32) - coff;

                let roff = u32::try_from(self.hints.len()).ok()?;
                let rat_off = u32::try_from(self.rat_pairs.len()).ok()?;
                let mut cur_rat_neg: Option<u32> = None;
                let mut cur_rat_hoff = 0u32;
                let mut rup_len = 0u32;
                loop {
                    let Some(v) = read_lit(&mut pos)? else { break };
                    if v > 0 {
                        self.hints.push(v as u32);
                        if cur_rat_neg.is_none() {
                            rup_len += 1;
                        }
                    } else {
                        if let Some(prev_neg) = cur_rat_neg {
                            let hlen = (self.hints.len() as u32) - cur_rat_hoff;
                            self.rat_pairs.push((prev_neg, cur_rat_hoff, hlen));
                        }
                        cur_rat_neg = Some(v.unsigned_abs());
                        cur_rat_hoff = u32::try_from(self.hints.len()).ok()?;
                    }
                }
                if let Some(prev_neg) = cur_rat_neg {
                    let hlen = (self.hints.len() as u32) - cur_rat_hoff;
                    self.rat_pairs.push((prev_neg, cur_rat_hoff, hlen));
                }
                let rat_len = (self.rat_pairs.len() as u32) - rat_off;
                if clen == 0 {
                    if rat_len != 0 {
                        return None;
                    }
                    self.steps.push(FlatStep::AddEmpty { id, rup: (roff, rup_len) });
                } else if rat_len == 0 && rup_len != 0 {
                    self.steps.push(FlatStep::AddRup { id, clause: (coff, clen), rup: (roff, rup_len) });
                } else {
                    self.steps.push(FlatStep::AddRat {
                        id,
                        clause: (coff, clen),
                        rup: (roff, rup_len),
                        rat: (rat_off, rat_len),
                    });
                }
            } else {
                return None;
            }
        }
        Some(())
    }

    fn parse_text(&mut self, bytes: &[u8]) -> Option<()> {
        let mut pos = 0usize;
        let len = bytes.len();
        loop {
            while pos < len && bytes[pos] == b'c' {
                pos += 1;
                while pos < len && !matches!(bytes[pos], b'\r' | b'\n') {
                    pos += 1;
                }
                if !eat_eol(bytes, &mut pos) {
                    return None;
                }
            }
            if pos >= len {
                return Some(());
            }
            let id = parse_text_u32_space(bytes, &mut pos)?;
            if pos < len && bytes[pos] == b'd' {
                pos += 1;
                if pos >= len || bytes[pos] != b' ' {
                    return None;
                }
                pos += 1;
                let off = u32::try_from(self.hints.len()).ok()?;
                loop {
                    if pos < len && bytes[pos] == b'0' {
                        pos += 1;
                        break;
                    }
                    let did = parse_text_u32_space(bytes, &mut pos)?;
                    self.hints.push(did);
                }
                if !eat_eol(bytes, &mut pos) {
                    return None;
                }
                let count = (self.hints.len() as u32) - off;
                self.steps.push(FlatStep::Del { ids: (off, count) });
                continue;
            }
            let coff = u32::try_from(self.lits.len()).ok()?;
            loop {
                if pos < len && bytes[pos] == b'0' {
                    pos += 1;
                    break;
                }
                let neg = if pos < len && bytes[pos] == b'-' {
                    pos += 1;
                    true
                } else {
                    false
                };
                let mag = parse_text_u32_space(bytes, &mut pos)?;
                if mag > i32::MAX as u32 {
                    return None;
                }
                self.lits.push(if neg { -(mag as i32) } else { mag as i32 });
            }
            if pos >= len || bytes[pos] != b' ' {
                return None;
            }
            pos += 1;
            let clen = (self.lits.len() as u32) - coff;

            let roff = u32::try_from(self.hints.len()).ok()?;
            while pos < len && matches!(bytes[pos], b'1'..=b'9') {
                let h = parse_text_u32_space(bytes, &mut pos)?;
                self.hints.push(h);
            }
            let rup_len = (self.hints.len() as u32) - roff;

            let rat_off = u32::try_from(self.rat_pairs.len()).ok()?;
            while pos < len && bytes[pos] == b'-' {
                pos += 1;
                let neg_id = parse_text_u32_space(bytes, &mut pos)?;
                let hoff = u32::try_from(self.hints.len()).ok()?;
                while pos < len && matches!(bytes[pos], b'1'..=b'9') {
                    let h = parse_text_u32_space(bytes, &mut pos)?;
                    self.hints.push(h);
                }
                let hlen = (self.hints.len() as u32) - hoff;
                self.rat_pairs.push((neg_id, hoff, hlen));
            }
            if pos >= len || bytes[pos] != b'0' {
                return None;
            }
            pos += 1;
            if !eat_eol(bytes, &mut pos) {
                return None;
            }
            let rat_len = (self.rat_pairs.len() as u32) - rat_off;
            if clen == 0 {
                if rat_len != 0 {
                    return None;
                }
                self.steps.push(FlatStep::AddEmpty { id, rup: (roff, rup_len) });
            } else if rat_len == 0 && rup_len != 0 {
                self.steps.push(FlatStep::AddRup { id, clause: (coff, clen), rup: (roff, rup_len) });
            } else {
                self.steps.push(FlatStep::AddRat {
                    id,
                    clause: (coff, clen),
                    rup: (roff, rup_len),
                    rat: (rat_off, rat_len),
                });
            }
        }
    }

    fn trim(&self) -> Option<Self> {
        let initial_id = self.steps.iter().find_map(|s| match *s {
            FlatStep::AddEmpty { id, .. } | FlatStep::AddRup { id, .. } | FlatStep::AddRat { id, .. } => Some(id),
            FlatStep::Del { .. } => None,
        })?;
        let empty_id = self.steps.iter().rev().find_map(|s| match *s {
            FlatStep::AddEmpty { id, .. } => Some(id),
            _ => None,
        })?;

        // Track min/max non-del step IDs.
        let mut max_id = initial_id;
        for s in &self.steps {
            match *s {
                FlatStep::AddEmpty { id, .. } | FlatStep::AddRup { id, .. } | FlatStep::AddRat { id, .. } => {
                    if id < initial_id {
                        return None;
                    }
                    if id > max_id {
                        max_id = id;
                    }
                }
                FlatStep::Del { .. } => {}
            }
        }
        let range = (max_id as usize).saturating_sub(initial_id as usize) + 1;
        if range > DENSE_LIMIT || (initial_id as usize).saturating_add(range) > DENSE_LIMIT {
            return None;
        }
        // Dense table: `by_id_dense[id - initial_id] = step_index + 1` (0 = absent).
        let mut by_id_dense = vec![0u32; range];
        let mut proof_count = 0usize;
        for (i, s) in self.steps.iter().enumerate() {
            match *s {
                FlatStep::AddEmpty { id, .. } | FlatStep::AddRup { id, .. } | FlatStep::AddRat { id, .. } => {
                    let slot = &mut by_id_dense[(id - initial_id) as usize];
                    if *slot == 0 {
                        proof_count += 1;
                    }
                    *slot = (i as u32) + 1;
                }
                FlatStep::Del { .. } => {}
            }
        }
        let mut used = vec![false; proof_count];
        let last_use_len = (initial_id as usize).checked_add(proof_count)?;
        if last_use_len > DENSE_LIMIT {
            return None;
        }
        let mut last_use = vec![-1i32; last_use_len];
        let mut mapped = vec![0u32; proof_count];

        let update_last = |last_use: &mut [i32], hint: u32, user: u32| {
            if let Some(slot) = last_use.get_mut(hint as usize) {
                let u = user as i32;
                if u > *slot {
                    *slot = u;
                }
            }
        };

        let mut worklist = Vec::with_capacity(64);
        worklist.push(empty_id);
        let mut rat_flat = Vec::new();
        while let Some(cur_id) = worklist.pop() {
            let idx = cur_id.saturating_sub(initial_id) as usize;
            if used.get(idx).copied().unwrap_or(false) {
                continue;
            }
            if cur_id >= initial_id
                && let Some(slot) = used.get_mut(idx)
            {
                *slot = true;
            }
            if cur_id < initial_id {
                continue;
            }
            let pos1 = by_id_dense.get(idx).copied().unwrap_or(0);
            if pos1 == 0 {
                continue;
            }
            match self.steps[(pos1 - 1) as usize] {
                FlatStep::AddEmpty { rup: (ro, rl), .. } | FlatStep::AddRup { rup: (ro, rl), .. } => {
                    let slice = &self.hints[ro as usize..ro as usize + rl as usize];
                    for &hv in slice {
                        update_last(&mut last_use, hv, cur_id);
                        worklist.push(hv);
                    }
                }
                FlatStep::AddRat { rup: (ro, rl), rat: (ao, al), .. } => {
                    let rslice = &self.hints[ro as usize..ro as usize + rl as usize];
                    for &hv in rslice {
                        update_last(&mut last_use, hv, cur_id);
                    }
                    rat_flat.clear();
                    let pairs = &self.rat_pairs[ao as usize..ao as usize + al as usize];
                    for &(aid, ho, hl) in pairs {
                        update_last(&mut last_use, aid, cur_id);
                        rat_flat.push(aid);
                        for &hv in &self.hints[ho as usize..ho as usize + hl as usize] {
                            update_last(&mut last_use, hv, cur_id);
                            rat_flat.push(hv);
                        }
                    }
                    worklist.extend_from_slice(&rat_flat);
                    worklist.extend_from_slice(rslice);
                }
                FlatStep::Del { .. } => {}
            }
        }

        let map_id = |mapped: &[u32], ident: u32| -> u32 {
            if ident < initial_id {
                ident
            } else {
                mapped.get((ident - initial_id) as usize).copied().unwrap_or(0)
            }
        };

        let mut out = FlatProof {
            steps: Vec::with_capacity(proof_count),
            lits: Vec::with_capacity(self.lits.len() / 2 + 16),
            hints: Vec::with_capacity(self.hints.len() / 2 + 16),
            rat_pairs: Vec::new(),
        };
        let mut next_mapped = initial_id;
        let mut del_buf: Vec<u32> = Vec::with_capacity(32);

        for cur_id in initial_id..=empty_id {
            let idx = (cur_id - initial_id) as usize;
            if !used.get(idx).copied().unwrap_or(false) {
                continue;
            }
            mapped[idx] = next_mapped;
            let pos1 = by_id_dense.get(idx).copied().unwrap_or(0);
            if pos1 == 0 {
                return None;
            }
            del_buf.clear();
            match self.steps[(pos1 - 1) as usize] {
                FlatStep::AddEmpty { rup: (ro, rl), .. } => {
                    let out_ro = u32::try_from(out.hints.len()).ok()?;
                    for &hv in &self.hints[ro as usize..ro as usize + rl as usize] {
                        out.hints.push(map_id(&mapped, hv));
                    }
                    out.steps.push(FlatStep::AddEmpty { id: next_mapped, rup: (out_ro, rl) });
                }
                FlatStep::AddRup { clause: (co, cl), rup: (ro, rl), .. } => {
                    let out_co = u32::try_from(out.lits.len()).ok()?;
                    out.lits.extend_from_slice(&self.lits[co as usize..co as usize + cl as usize]);
                    let out_ro = u32::try_from(out.hints.len()).ok()?;
                    for &hv in &self.hints[ro as usize..ro as usize + rl as usize] {
                        if cur_id != empty_id && last_use.get(hv as usize).copied().unwrap_or(-1) == cur_id as i32 {
                            del_buf.push(map_id(&mapped, hv));
                        }
                        out.hints.push(map_id(&mapped, hv));
                    }
                    out.steps.push(FlatStep::AddRup {
                        id: next_mapped,
                        clause: (out_co, cl),
                        rup: (out_ro, rl),
                    });
                }
                FlatStep::AddRat { clause: (co, cl), rup: (ro, rl), rat: (ao, al), .. } => {
                    let out_co = u32::try_from(out.lits.len()).ok()?;
                    out.lits.extend_from_slice(&self.lits[co as usize..co as usize + cl as usize]);
                    let out_ro = u32::try_from(out.hints.len()).ok()?;
                    for &hv in &self.hints[ro as usize..ro as usize + rl as usize] {
                        if cur_id != empty_id && last_use.get(hv as usize).copied().unwrap_or(-1) == cur_id as i32 {
                            del_buf.push(map_id(&mapped, hv));
                        }
                        out.hints.push(map_id(&mapped, hv));
                    }
                    let out_ao = u32::try_from(out.rat_pairs.len()).ok()?;
                    for &(aid, ho, hl) in &self.rat_pairs[ao as usize..ao as usize + al as usize] {
                        if cur_id != empty_id && last_use.get(aid as usize).copied().unwrap_or(-1) == cur_id as i32 {
                            del_buf.push(map_id(&mapped, aid));
                        }
                        let out_ho = u32::try_from(out.hints.len()).ok()?;
                        for &hv in &self.hints[ho as usize..ho as usize + hl as usize] {
                            if cur_id != empty_id && last_use.get(hv as usize).copied().unwrap_or(-1) == cur_id as i32 {
                                del_buf.push(map_id(&mapped, hv));
                            }
                            out.hints.push(map_id(&mapped, hv));
                        }
                        out.rat_pairs.push((map_id(&mapped, aid), out_ho, hl));
                    }
                    out.steps.push(FlatStep::AddRat {
                        id: next_mapped,
                        clause: (out_co, cl),
                        rup: (out_ro, rl),
                        rat: (out_ao, al),
                    });
                }
                FlatStep::Del { .. } => return None,
            }
            if !del_buf.is_empty() {
                let doff = u32::try_from(out.hints.len()).ok()?;
                let dlen = u32::try_from(del_buf.len()).ok()?;
                out.hints.extend_from_slice(&del_buf);
                out.steps.push(FlatStep::Del { ids: (doff, dlen) });
            }
            next_mapped = next_mapped.checked_add(1)?;
        }
        Some(out)
    }

    fn format_to_string(&self) -> Obj<Str> {
        thread_local! {
            static FORMAT_BUF: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        FORMAT_BUF.with(|cell| {
            let mut buf = cell.borrow_mut();
            buf.clear();
            let est = self.steps.len().saturating_mul(24) + 64;
            if buf.capacity() < est {
                buf.reserve(est);
            }
            let mut ib = itoa::Buffer::new();
            let push_u32 = |buf: &mut Vec<u8>, ib: &mut itoa::Buffer, n: u32| {
                buf.extend_from_slice(ib.format(n).as_bytes());
                buf.push(b' ');
            };
            let push_i32 = |buf: &mut Vec<u8>, ib: &mut itoa::Buffer, n: i32| {
                buf.extend_from_slice(ib.format(n).as_bytes());
                buf.push(b' ');
            };
            for step in &self.steps {
                match *step {
                    FlatStep::AddEmpty { id, rup: (ro, rl) } => {
                        push_u32(&mut buf, &mut ib, id);
                        buf.extend_from_slice(b"0 ");
                        for &h in &self.hints[ro as usize..ro as usize + rl as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                    FlatStep::AddRup { id, clause: (co, cl), rup: (ro, rl) } => {
                        push_u32(&mut buf, &mut ib, id);
                        for &l in &self.lits[co as usize..co as usize + cl as usize] {
                            push_i32(&mut buf, &mut ib, l);
                        }
                        buf.extend_from_slice(b"0 ");
                        for &h in &self.hints[ro as usize..ro as usize + rl as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                    FlatStep::AddRat { id, clause: (co, cl), rup: (ro, rl), rat: (ao, al) } => {
                        push_u32(&mut buf, &mut ib, id);
                        for &l in &self.lits[co as usize..co as usize + cl as usize] {
                            push_i32(&mut buf, &mut ib, l);
                        }
                        buf.extend_from_slice(b"0 ");
                        for &h in &self.hints[ro as usize..ro as usize + rl as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        for &(aid, ho, hl) in &self.rat_pairs[ao as usize..ao as usize + al as usize] {
                            buf.push(b'-');
                            push_u32(&mut buf, &mut ib, aid);
                            for &h in &self.hints[ho as usize..ho as usize + hl as usize] {
                                push_u32(&mut buf, &mut ib, h);
                            }
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                    FlatStep::Del { ids: (doff, dlen) } => {
                        buf.extend_from_slice(b"1 d ");
                        for &h in &self.hints[doff as usize..doff as usize + dlen as usize] {
                            push_u32(&mut buf, &mut ib, h);
                        }
                        buf.extend_from_slice(b"0\n");
                    }
                }
            }
            let s = Obj::string_of_ascii(&buf);
            if buf.capacity() > 32 * 1024 * 1024 {
                *buf = Vec::new();
            }
            s
        })
    }
}

/// Check whether `LratCert.load`'s `withTraceNode` / `trace[Meta.Tactic.sat]` would record anything.
fn sat_trace_enabled(opts: Ref<'_, lean_rt::views::Options>) -> bool {
    if !opts.has_trace() {
        return false;
    }
    thread_local! {
        static SAT_TRACE_KEYS: ([Obj<lean_rt::views::Name>; 4], Obj<lean_rt::views::Name>) = {
            let n0 = Obj::<lean_rt::views::Name>::of_str("trace");
            let n1 = Obj::<lean_rt::views::Name>::str(n0.borrow().to_owned(), Obj::string_of("Meta"));
            let n2 = Obj::<lean_rt::views::Name>::str(n1.borrow().to_owned(), Obj::string_of("Tactic"));
            let n3 = Obj::<lean_rt::views::Name>::str(n2.borrow().to_owned(), Obj::string_of("sat"));
            let prof = Obj::<lean_rt::views::Name>::str(n0.borrow().to_owned(), Obj::string_of("profiler"));
            ([n3, n2, n1, n0], prof)
        };
    }
    SAT_TRACE_KEYS.with(|(keys, prof)| {
        if super::options::bool_in(opts, prof.borrow(), false) {
            return true;
        }
        for key in keys {
            if super::options::bool_in(opts, key.borrow(), false) {
                return true;
            }
            if !super::options::bool_in(opts, key.borrow(), true) {
                return false;
            }
        }
        false
    })
}

fn core_is_cancelled<C: Core>(rt: &mut Rt<MetaHost<C>>, core_ctx: Ref<'_, CoreContext>) -> bool {
    let cold = core_ctx.to_cold();
    if let Some(token) = cold.cancel_tk().get() {
        return token.set_ref().with_value(rt, |set| set.obj_tag() != 0);
    }
    false
}

// ---------------------------------------------------------------------------
// 5. Override registrations
// ---------------------------------------------------------------------------

lean_rt::prim! {
    fn parse[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::ParseLratProof => (proof) -> Obj<Except<Str, Proof>> {
        let mut p = Parser { bytes: proof.borrow().as_slice(), pos: 0 };
        Ok(match p.actions() {
            Ok(actions) => Obj::<Except<Str, Proof>>::ok(actions),
            Err(msg) => Obj::<Except<Str, Proof>>::error(Obj::string_of(&format!("offset {}: {msg}", p.pos))),
        })
    }
}

lean_rt::prim! {
    fn print_proof[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::LratProofToString => (proof) -> Obj<Str> {
        Ok(serialize(proof))
    }
}

lean_rt::prim! {
    fn trim_proof[C: Core](rt: MetaHost<C>) for lean_rt::overrides::TrimLratProof => (proof) -> Obj<Except<Str, Proof>> {
        match trim_lean_proof(proof) {
            TrimOutcome::Ok(trimmed) => Ok(Obj::<Except<Str, Proof>>::ok(trimmed)),
            TrimOutcome::Err(msg) => Ok(Obj::<Except<Str, Proof>>::error(Obj::string_of(msg))),
            TrimOutcome::Fallback => rt.fallback_fn((proof,)),
        }
    }
}

lean_rt::prim! {
    fn dimacs[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::CnfDimacs => (cnf) -> Obj<Str> {
        Ok(cnf_dimacs(cnf))
    }
}

lean_rt::prim! {
    fn of_file[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LratCertOfFile => (lrat_path, trim_proofs, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Str>> {
        if sat_trace_enabled(core_ctx.to_cold().options()) {
            return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
        }
        let read_res = lean_rt::calls::io_fs_read_bin_file(rt, lrat_path, Erased)?;
        let EstOutView::Ok(ok_read) = read_res.borrow().view() else {
            return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
        };
        let bytes_obj = ok_read.field0();
        let parsed = FlatProof::parse(bytes_obj.as_slice());
        let Some(proof) = parsed else {
            return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
        };
        let final_proof = if trim_proofs {
            let Some(trimmed) = proof.trim() else {
                return rt.fallback_fn((lrat_path, trim_proofs, core_ctx, core_st, w));
            };
            trimmed
        } else {
            proof
        };
        let cert = final_proof.format_to_string();
        Ok(Obj::<EstOut<Any, Any, Str>>::ok(cert))
    }
}

lean_rt::prim! {
    fn run_interruptible[C: Core](rt: MetaHost<C>) for lean_rt::overrides::BvRunInterruptible => (timeout, args, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>> {
        let Some(secs) = timeout.small().filter(|&s| s > 0) else {
            return rt.fallback_fn((timeout, args, core_ctx, core_st, w));
        };
        let timeout_dur = Duration::from_secs(secs as u64);
        // Clone `args` before updating stdio so spawn failure / fallback keeps the original arguments.
        let orig_args = args.borrow().to_owned();
        let mut spawn_args = args.into_mut();
        // `Stdio.null = 2`, `Stdio.piped = 0` (`Init/System/IO.lean`).
        spawn_args.set_to_stdio_config(Obj::<IoStdioConfig>::new(2, 0, 0));
        let outcome = run_interruptible_process(rt, spawn_args.into_obj().erase(), timeout_dur, |rt| {
            core_is_cancelled(rt, core_ctx)
        })?;
        match outcome {
            InterruptibleOutcome::Exited { exit_code, stdout, stderr } => {
                let out = Obj::<IoProcessOutput>::new(exit_code, Obj::string_of(&stdout), Obj::string_of(&stderr));
                Ok(Obj::<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>>::ok(Obj::<BvTimedOut<IoProcessOutput>>::success(out)))
            }
            InterruptibleOutcome::TimedOut => {
                Ok(Obj::<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>>::ok(Obj::<BvTimedOut<IoProcessOutput>>::timeout()))
            }
            InterruptibleOutcome::Cancelled => {
                let err = lean_rt::calls::throw_interrupt(rt, core_ctx, core_st, Erased)?;
                let ex = match err.borrow().view() {
                    EstOutView::Error(e) => e.field0().to_owned(),
                    EstOutView::Ok(_) => unreachable!("throw_interrupt always returns error"),
                };
                Ok(Obj::<EstOut<Any, Any, BvTimedOut<IoProcessOutput>>>::error(ex))
            }
            InterruptibleOutcome::SpawnFailed | InterruptibleOutcome::Fallback => {
                rt.fallback_fn((timeout, orig_args, core_ctx, core_st, w))
            }
            InterruptibleOutcome::IoError(io_err) => {
                let msg = lean_rt::calls::io_error_to_string(rt, io_err)?;
                super::boundary::meta_result::<C, BvTimedOut<IoProcessOutput>>(rt, msg.borrow().as_str())
            }
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(parse::<C>());
    rt.over_sig(print_proof::<C>());
    rt.over_sig(trim_proof::<C>());
    rt.over_sig(dimacs::<C>());
    rt.over_sig(of_file::<C>());
    rt.over_sig(run_interruptible::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(bytes: &[u8]) -> Result<Obj<Proof>, String> {
        let mut p = Parser { bytes, pos: 0 };
        p.actions().map_err(|msg| format!("offset {}: {msg}", p.pos))
    }

    fn make_cnf(clauses: &[&[(usize, bool)]]) -> Obj<Cnf> {
        let mut arr = Vec::with_capacity(clauses.len());
        for c in clauses {
            let mut atoms: Vec<Obj<Nat>> = c.iter().map(|&(a, _)| Obj::small(a)).collect();
            let pols: Vec<u8> = c.iter().map(|&(_, p)| if p { 1 } else { 0 }).collect();
            let atoms_obj = finish(&mut atoms);
            let pols_obj = Obj::<lean_rt::containers::ByteArray>::of_slice(&pols);
            arr.push(Obj::<CnfClause<Nat>>::new(atoms_obj, pols_obj));
        }
        finish(&mut arr)
    }

    #[test]
    fn both_grammars_preserve_pivots_and_hints() {
        let text = b"c comment\r\n20 d 1 64 0\r\n2 -3 0 0\n3 1 -2 0 1 2 0\n4 5 0 2 -3 1 2 -7 0\n5 0 3 4 0\n";
        let binary = [
            b'd', 2, 128, 1, 0,
            b'a', 4, 7, 0, 0,
            b'a', 6, 2, 5, 0, 2, 4, 0,
            b'a', 8, 10, 0, 4, 7, 2, 4, 15, 0,
            b'a', 10, 0, 6, 8, 0,
        ];
        for bytes in [text.as_slice(), binary.as_slice()] {
            let proof = parse(bytes).unwrap();
            let proof = proof.borrow();
            assert_eq!(serialize(proof).borrow().as_str(), "1 d 1 64 0\n2 -3 0 0\n3 1 -2 0 1 2 0\n4 5 0 2 -3 1 2 -7 0\n5 0 3 4 0\n");
            let LratActionView::AddRat(a) = proof.get(1).unwrap().view() else { panic!("RAT without hints") };
            assert_eq!(a.pivot().fst().small(), Some(3));
            assert!(!a.pivot().snd().downcast::<lean_rt::view::Bool>().unwrap().get());
            assert!(matches!(proof.get(2).unwrap().view(), LratActionView::AddRup(_)));
            let LratActionView::AddRat(a) = proof.get(3).unwrap().view() else { panic!("RAT with hints") };
            assert_eq!(a.pivot().fst().small(), Some(5));
            assert!(a.pivot().snd().downcast::<lean_rt::view::Bool>().unwrap().get());
            assert!(matches!(proof.get(4).unwrap().view(), LratActionView::AddEmpty(_)));
        }
    }

    #[test]
    fn text_values_preserve_arbitrary_precision() {
        let text = "184467440737095516161 -9999999999999999999999999 0 -9223372036854775808 0\n";
        let proof = parse(text.as_bytes()).unwrap();
        assert_eq!(serialize(proof.borrow()).borrow().as_str(), text);
        let LratActionView::AddRat(a) = proof.borrow().get(0).unwrap().view() else { panic!("RAT with a large pivot") };
        assert_eq!(a.pivot().fst().big().to_string(), "9999999999999999999999999");
    }

    #[test]
    fn text_fast_path_edge_cases_match_slow_grammar() {
        // Leading zeros, 8/9/10-digit literals, 18/19-digit IDs, and zero-zero terminators.
        let text = "05 007 -09 99999999 -999999999 2147483647 -2147483648 0 01 999999999999999999 1000000000000000000 0\n";
        let proof = parse(text.as_bytes()).unwrap();
        assert_eq!(
            serialize(proof.borrow()).borrow().as_str(),
            "5 7 -9 99999999 -999999999 2147483647 -2147483648 0 1 999999999999999999 1000000000000000000 0\n"
        );
        // Malformed double-zero and negative-zero keep exact error offsets.
        assert_eq!(parse(b"1 00 0\n").err().as_deref(), Some("offset 3: expected: '32'"));
        assert_eq!(parse(b"1 -0 0\n").err().as_deref(), Some("offset 2: expected: '48'"));
        assert_eq!(parse(b"1 0 00\n").err().as_deref(), Some("offset 5: expected byte 13, got 48"));
        // Binary varint with a zero continuation byte must be declined by FlatProof and rejected by Parser.
        let bad_bin = [b'a', 0x82, 0x00, 0x00, 0x00];
        assert!(FlatProof::parse(&bad_bin).is_none());
        assert_eq!(parse(&bad_bin).err().as_deref(), Some("offset 3: Invalid zero byte in literal"));
    }

    #[test]
    fn parse_errors_keep_the_committed_offset() {
        for (input, message) in [
            (&b""[..], "offset 0: unexpected end of input"),
            (b"0 0 0\n", "offset 1: id was 0"),
            (b"1 0 -3 7x", "offset 4: expected: '48'"),
            (b"1 2x", "offset 3: expected: '32'"),
            (b"1 0 0\rx", "offset 6: expected byte 10, got 120"),
            (b"1 0 -7 0\n", "offset 8: There cannot be any ratHints for adding the empty clause"),
            (b"d\x80\x80\x80\x80\x10", "offset 6: Excessive literal"),
            (b"a\x80\x00", "offset 3: Invalid zero byte in literal"),
            (b"a\x01", "offset 2: parsed non positive lit where positive was expected"),
            (b"a\x02\x00\x01", "offset 4: parsed non negative lit where negative was expected"),
            (b"d\x00\xff", "offset 3: Expected a or d got: 255"),
        ] {
            assert_eq!(parse(input).err().as_deref(), Some(message), "{input:?}");
        }
    }

    #[test]
    fn trim_drops_unused_steps_renumbers_and_inserts_deletions() {
        // Clauses 1..=4 are CNF; step 5 is unused; step 6 derives (2) from 1,2; step 7 derives empty from 6,3,4
        let raw = "5 1 0 1 3 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n";
        let proof = parse(raw.as_bytes()).unwrap();
        let TrimOutcome::Ok(trimmed) = trim_lean_proof(proof.borrow()) else { panic!("expected Ok") };
        // Step 6 -> id 5 (deletes 1 and 2 after last use), step 7 -> id 6 (uses remapped 5, 3, 4)
        assert_eq!(
            serialize(trimmed.borrow()).borrow().as_str(),
            "5 2 0 1 2 0\n1 d 1 2 0\n6 0 5 3 4 0\n"
        );
        // Missing step reference and oversized ID decline to Lean fallback instead of panicking.
        let missing = parse(b"5 2 0 1 2 0\n7 0 6 3 4 0\n").unwrap();
        assert!(matches!(trim_lean_proof(missing.borrow()), TrimOutcome::Fallback));
        let big = parse(b"184467440737095516160 0 1 0\n").unwrap();
        assert!(matches!(trim_lean_proof(big.borrow()), TrimOutcome::Fallback));
    }

    #[test]
    fn dimacs_formats_empty_and_nonempty_cnfs() {
        let empty = make_cnf(&[]);
        assert_eq!(cnf_dimacs(empty.borrow()).borrow().as_str(), "p cnf 1 0\n");

        let cnf = make_cnf(&[&[(0, true), (2, false)], &[(1, false)]]);
        assert_eq!(cnf_dimacs(cnf.borrow()).borrow().as_str(), "p cnf 3 2\n1 -3 0\n-2 0\n");
    }

    #[test]
    fn flat_proof_matches_trim_and_serialize() {
        // FlatProof parse + trim + format matches Lean `trim` + `lratProofToString` byte-for-byte.
        let raw = "5 1 0 1 3 0\n6 2 0 1 2 0\n7 0 6 3 4 0\n";
        let flat = FlatProof::parse(raw.as_bytes()).unwrap();
        let flat_trimmed = flat.trim().unwrap();
        assert_eq!(
            flat_trimmed.format_to_string().borrow().as_str(),
            "5 2 0 1 2 0\n1 d 1 2 0\n6 0 5 3 4 0\n"
        );
        // Empty input and comments with lone CR decline to Lean fallback (matching stock parse errors).
        assert!(FlatProof::parse(b"").is_none());
        assert!(FlatProof::parse(b"c bad\rcomment\n1 0 0\n").is_none());
        assert!(FlatProof::parse(b"c ok\r\n1 0 0\r\n").is_some());
    }
}
