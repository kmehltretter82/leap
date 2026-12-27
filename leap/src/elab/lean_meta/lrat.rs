//! Binary and text certificate parsing and text serialization from Std/Tactic/BVDecide/LRAT/Parser.lean.
//! The checker receives the same Lean actions, including the pivot and all resolution hints.
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::core::Core;
use lean_rt::containers::Int;
use lean_rt::interp::Rt;
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{Array, Nat, Prod, Str};
use lean_rt::views::{Except, LratAction, LratActionView};
use num_bigint::BigInt;

type Action = LratAction<Array<Any>, Nat>;
type Ids = Array<Nat>;
type Resolution = Prod<Nat, Ids>;
type Proof = Array<Action>;
type Parsed<T> = Result<T, std::borrow::Cow<'static, str>>;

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
        (Obj::of_big(magnitude.into()), sign == num_bigint::Sign::Plus)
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

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Parsed<u8> {
        self.bytes.get(self.pos).copied().ok_or_else(|| "unexpected end of input".into())
    }

    fn take(&mut self) -> Parsed<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Ok(b)
    }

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
        let mut actions = Obj::<Array<_>>::empty();
        while self.pos < self.bytes.len() {
            if binary {
                actions = actions.push(self.binary_action(&mut lists)?);
                continue;
            }
            if self.peek()? == b'c' {
                while self.pos < self.bytes.len() && !matches!(self.bytes[self.pos], b'\r' | b'\n') {
                    self.pos += 1;
                }
            } else {
                actions = actions.push(self.text_action(&mut lists)?);
            }
            // skipByteChar LF <|> skipString CRLF reports the second alternative's mismatch.
            if self.peek()? == b'\n' {
                self.pos += 1;
            } else {
                for want in [b'\r', b'\n'] {
                    let got = self.peek()?;
                    if got != want {
                        return Err(format!("expected byte {want}, got {got}").into());
                    }
                    self.pos += 1;
                }
            }
        }
        Ok(actions)
    }

    fn binary_lit(&mut self) -> Parsed<i64> {
        let mut n = 0u32;
        let mut shift = 0;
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

    fn resolution(&mut self, ids: &mut Vec<Obj<Nat>>) -> Parsed<Obj<Resolution>> {
        self.skip(b'-')?;
        let id = self.positive()?;
        self.skip(b' ')?;
        Ok(Obj::pair(id, self.text_list(ids, Self::positive)?))
    }

    fn text_action(&mut self, lists: &mut Lists) -> Parsed<Obj<Action>> {
        let id = self.positive()?;
        self.skip(b' ')?;
        if self.peek()? == b'd' {
            self.pos += 1;
            self.skip(b' ')?;
            let ids = self.text_list(&mut lists.ids, Self::positive)?;
            self.skip(b'0')?;
            return Ok(Obj::<Action>::del(ids));
        }
        let clause = self.text_list(&mut lists.clause, Self::text_lit)?;
        self.skip(b'0')?;
        self.skip(b' ')?;
        let rup = self.text_list(&mut lists.ids, Self::positive)?;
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
    // Count with the same printer, then fill one Lean string without a second certificate-sized buffer.
    let mut bytes = 0usize;
    print_actions(actions, &mut |s| bytes = bytes.checked_add(s.len()).expect("certificate size"));
    Obj::string_from_parts(bytes, |mut out| print_actions(actions, &mut out))
}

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

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(parse::<C>());
    rt.over_sig(print_proof::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(bytes: &[u8]) -> Result<Obj<Proof>, String> {
        let mut p = Parser { bytes, pos: 0 };
        p.actions().map_err(|msg| format!("offset {}: {msg}", p.pos))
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
}
