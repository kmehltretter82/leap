//! Independent export checker. Unrecognized obligations return the whole job
//! to the ordinary checker without publishing a result or changing its store.
use crate::table::{Probe, Table, pack};
use crate::{
    env::{Decl, Environment},
    scope_backend::PackedKind,
    term::{Expr, NodeView, PackedNode, Terms, Univ},
};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

pub(crate) static EXPORT: AtomicBool = AtomicBool::new(false);
static DONE: AtomicU64 = AtomicU64::new(0);
static REPLAY: AtomicU64 = AtomicU64::new(0);
static KEPT: AtomicU64 = AtomicU64::new(0);
static LOST: AtomicU64 = AtomicU64::new(0);
pub(crate) fn report() {
    eprintln!(
        "CORE accepted {} replay {} accepted_steps {} discarded_steps {}",
        DONE.load(Relaxed),
        REPLAY.load(Relaxed),
        KEPT.load(Relaxed),
        LOST.load(Relaxed)
    );
}

type Id = u32;
type Row = SmallVec<[Id; 4]>;
const LET: u32 = 0;
const SORT: u32 = 1;
const CONST: u32 = 2;
const APP: u32 = 3;
const PI: u32 = 4;
const LAM: u32 = 5;
const LOCAL: u32 = 6;
const NAT: u32 = 7;
const PROJ: u32 = 8;
const ROOT: u32 = 1 << 31;
const MASK: u32 = (1 << 28) - 1;

/// The high nibble is a tag. Applications and constants reference ordered
/// argument and universe rows respectively. A binder holds its domain and body.
#[derive(Clone, Copy, Hash, PartialEq, Eq)]
struct Term(u32, u32);
impl Term {
    fn parts(self) -> (u32, Id, Id) {
        (self.0 >> 28, self.0 & MASK, self.1)
    }
}

/// Rows share a contiguous backing store. The index is only an accelerator:
/// handles coincide exactly when every element of the row agrees.
#[derive(Default)]
struct Rows {
    data: Vec<Id>,
    ends: Vec<u32>,
    slots: Vec<Id>,
}

impl std::ops::Index<usize> for Rows {
    type Output = [Id];
    fn index(&self, i: usize) -> &[Id] {
        let start = if i == 0 { 0 } else { self.ends[i - 1] };
        &self.data[start as usize..self.ends[i] as usize]
    }
}

impl Rows {
    fn len(&self) -> usize {
        self.ends.len()
    }
    fn clear(&mut self) {
        self.data.clear();
        self.ends.clear();
        self.slots.fill(Id::MAX);
    }
    fn hash(r: &[Id]) -> usize {
        use std::hash::{Hash, Hasher};
        let mut h = rustc_hash::FxHasher::default();
        r.hash(&mut h);
        h.finish() as usize
    }
    #[cold]
    fn grow(&mut self) {
        let size = (self.slots.len() * 2).max(64);
        let mut slots = vec![Id::MAX; size];
        for i in 0..self.len() {
            let mut j = Self::hash(&self[i]) & (size - 1);
            while slots[j] != Id::MAX {
                j = (j + 1) & (size - 1);
            }
            slots[j] = i as Id;
        }
        self.slots = slots;
    }
    fn intern(&mut self, r: &[Id]) -> Id {
        if self.len() * 3 >= self.slots.len() * 2 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut j = Self::hash(r) & mask;
        loop {
            let id = self.slots[j];
            if id == Id::MAX {
                let v = self.len() as Id;
                self.data.extend_from_slice(r);
                self.ends.push(self.data.len() as u32);
                self.slots[j] = v;
                return v;
            }
            if &self[id as usize] == r {
                return id;
            }
            j = (j + 1) & mask;
        }
    }
}

#[derive(Default)]
struct Pool {
    terms: Vec<Term>,
    ids: Table<Id>,
    forced: Vec<Id>,
    equal: rustc_hash::FxHashSet<(Id, Id)>,
    declined: rustc_hash::FxHashSet<(Id, Id)>,
    checked: Vec<Option<Id>>,
    statements: FxHashMap<Id, Id>,
    rows: Rows,
    levels: crate::arena::Arena<Univ>,
    level_ids: FxHashMap<Univ, Id>,
    imported: FxHashMap<(Id, Expr, Id), Id>,
    scope: Option<(u64, u64)>,
    delta: FxHashMap<Id, Id>,
    instances: FxHashMap<(Id, Id), Id>,
    support: Vec<u64>,
    fresh: u32,
    steps: u32,
    exhausted: bool,
}

impl Pool {
    fn recycle(&mut self) {
        // A pool reset invalidates all handles. Reuse the backing allocations
        // for ordinary batches, releasing unusually large jobs.
        if self.terms.len() > 65_536
            || self.imported.len() > 131_072
            || self.rows.len() > 65_536
            || self.rows.data.len() > 393_216
            || self.levels.len() > 65_536
            || self.equal.len() > 65_536
            || self.instances.len() > 65_536
        {
            *self = Self::default();
            return;
        }
        self.terms.clear();
        self.support.clear();
        self.ids.clear();
        self.forced.clear();
        self.equal.clear();
        self.declined.clear();
        self.checked.clear();
        self.statements.clear();
        self.rows.clear();
        assert!(self.levels.truncate(0));
        self.level_ids.clear();
        self.imported.clear();
        self.delta.clear();
        self.instances.clear();
        self.scope = None;
        self.fresh = 0;
        self.steps = 0;
        self.exhausted = false;
    }
    fn tick(&mut self, depth: u32) -> Option<()> {
        self.steps += 1;
        if depth >= 128 || self.steps >= 32768 {
            self.exhausted = true;
        }
        (!self.exhausted).then_some(())
    }
    fn row(&mut self, r: Row) -> Id {
        self.rows.intern(&r)
    }
    fn level(&mut self, u: Univ) -> Id {
        let u = match u {
            Univ::Max(a, b) if a == 0 || a == b => return b,
            Univ::Max(a, 0) => return a,
            Univ::IMax(_, 0) => return 0,
            Univ::IMax(a, b) if a == 0 || a == b => return b,
            Univ::IMax(a, b) if matches!(self.levels[b as usize], Univ::Succ(_)) => {
                return self.level(Univ::Max(a, b));
            }
            Univ::Max(a, b) => {
                if let (Univ::Succ(x), Univ::Succ(y)) =
                    (self.levels[a as usize], self.levels[b as usize])
                {
                    let m = self.level(Univ::Max(x, y));
                    return self.level(Univ::Succ(m));
                }
                Univ::Max(a.min(b), a.max(b))
            }
            u => u,
        };
        if let Some(&l) = self.level_ids.get(&u) {
            return l;
        }
        let l = self.levels.len() as Id;
        self.levels.push(u);
        self.level_ids.insert(u, l);
        l
    }
    fn term(&mut self, k: u32, a: Id, b: Id) -> Option<Id> {
        if a > MASK {
            return None;
        }
        let t = Term(k << 28 | a, b);
        let key = pack(t.0, t.1);
        let slot = match self.ids.probe(key) {
            Probe::Found(v) => return Some(v),
            Probe::Vacant(slot) => slot,
        };
        let v = self.terms.len() as Id;
        let support = match k {
            LOCAL => self.support[b as usize] | 1u64.checked_shl(a).unwrap_or(u64::MAX),
            PROJ => self.support[a as usize],
            APP => self.support[a as usize] | self.row_support(b),
            PI | LAM => self.support[a as usize] | self.captures(b),
            LET => {
                let r = &self.rows[b as usize];
                self.support[a as usize] | self.support[r[0] as usize] | self.captures(r[1])
            }
            SORT | NAT | CONST => 0,
            _ => return None,
        };
        self.support.push(support);
        self.terms.push(t);
        self.ids.insert_at(slot, key, v);
        self.forced.push(if k == APP || k == LET || k == PROJ {
            Id::MAX
        } else {
            v
        });

        self.checked.push(None);
        Some(v)
    }
    fn row_support(&self, row: Id) -> u64 {
        self.rows[row as usize].iter().fold(0, |mask, &v| {
            if v == Id::MAX {
                mask
            } else {
                mask | self.support[v as usize]
            }
        })
    }
    fn captures(&self, closure: Id) -> u64 {
        self.row_support(self.rows[closure as usize][2])
    }
    // A name can be shared only when absent from the entire obligation.
    // The local key also includes its exact type. An untracked local makes
    // every enclosing support full, forcing fresh names outside the mask.
    fn local(&mut self, ty: Id, avoid: u64) -> Option<Id> {
        let used = avoid | self.support[ty as usize];
        let name = if used == u64::MAX {
            self.fresh += 1;
            63 + self.fresh
        } else {
            let start = ty.wrapping_mul(37) & 63;
            (start + used.rotate_right(start).trailing_ones()) & 63
        };
        self.term(LOCAL, name, ty)
    }
}

struct Core<'a> {
    t: &'a Terms,

    context: &'a crate::synthetic::Context,
    nat_max_size: u64,
    env: &'a Environment,
    p: Pool,
}
enum Comparison {
    Identical,
    Equal,
    Reduce(Id, Id),
}

impl Core<'_> {
    fn universe(&mut self, l: Id, params: &[Id], args: &[Id], d: u32) -> Option<Id> {
        self.p.tick(d)?;
        let u = match self.t.u.levels[l as usize] {
            Univ::Zero => Univ::Zero,
            Univ::Param(n) => return args.get(params.iter().position(|&x| x == n)?).copied(),
            Univ::Succ(a) => Univ::Succ(self.universe(a, params, args, d + 1)?),
            Univ::Max(a, b) => Univ::Max(
                self.universe(a, params, args, d + 1)?,
                self.universe(b, params, args, d + 1)?,
            ),
            Univ::IMax(a, b) => Univ::IMax(
                self.universe(a, params, args, d + 1)?,
                self.universe(b, params, args, d + 1)?,
            ),
        };
        Some(self.p.level(u))
    }
    // A closure refers only to the argument slots used by its body.
    // The local at index zero is the most recently introduced local.
    fn project(&mut self, p: PackedNode, frame: &[Id], skip: u32) -> Option<Id> {
        let n = self.t.loose_from_packed(&p).saturating_sub(skip as u64) as usize;
        if n > frame.len() || n > 64 {
            return None;
        }
        if n == 0 {
            return Some(0);
        }
        let mask = self.t.mask_from_packed(&p) >> skip;
        let mut buf = [Id::MAX; 64];
        let r = &mut buf[..n];
        r.copy_from_slice(&frame[..n]);
        for (i, x) in r.iter_mut().enumerate() {
            if mask & (1 << i) == 0 && i + (skip as usize) < 64 {
                *x = Id::MAX
            }
        }
        Some(self.p.rows.intern(r))
    }
    // The expression fixes the positions, so a lookup needs only the live
    // arguments in position order. Closures still use full positional rows.
    fn key_capture(&mut self, p: PackedNode, frame: &[Id]) -> Option<Id> {
        let n = self.t.loose_from_packed(&p) as usize;
        if n > 64 || n > frame.len() {
            return None;
        }
        let mask = self.t.mask_from_packed(&p);
        if mask == u64::MAX {
            return Some(self.p.rows.intern(&frame[..n]));
        }
        if mask.is_power_of_two() {
            let x = *frame.get(mask.trailing_zeros() as usize)?;
            return (x < ROOT).then_some(x | ROOT);
        }
        // A contiguous set of live slots already forms the exact key.
        let start = mask.trailing_zeros();
        if start < 64 {
            let run = mask >> start;
            if run & run.wrapping_add(1) == 0 {
                let end = start + run.trailing_ones();
                return Some(self.p.rows.intern(frame.get(start as usize..end as usize)?));
            }
        }
        let mut buf = [0; 64];
        let mut len = 0;
        let mut bits = mask;
        while bits != 0 {
            buf[len] = *frame.get(bits.trailing_zeros() as usize)?;
            bits &= bits - 1;
            len += 1;
        }
        Some(self.p.rows.intern(&buf[..len]))
    }
    fn close(&mut self, e: Expr, inst: Id, frame: &[Id]) -> Option<Id> {
        let cap = self.project(self.t.try_packed_uncached(e as usize)?, frame, 1)?;
        Some(self.p.rows.intern(&[e, inst, cap]))
    }
    fn open(&mut self, c: Id, x: Id, d: u32) -> Option<Id> {
        let r = &self.p.rows[c as usize];
        let (e, inst, cap) = (r[0], r[1], r[2]);
        let mut frame = Row::new();
        frame.push(x);
        frame.extend_from_slice(&self.p.rows[cap as usize]);
        self.read(e, inst, &frame, d + 1)
    }
    fn level_at(&mut self, l: Id, inst: Id, d: u32) -> Option<Id> {
        if l == 0 {
            return Some(0);
        }
        if let Some(&v) = self.p.instances.get(&(l, inst)) {
            return Some(v);
        }
        let v = self.level_instance(l, inst, d)?;
        self.p.instances.insert((l, inst), v);
        Some(v)
    }
    fn level_instance(&mut self, l: Id, inst: Id, d: u32) -> Option<Id> {
        if l == 0 {
            return Some(0);
        }
        if inst & ROOT != 0 {
            let names = Row::from_slice(&self.p.rows[(inst ^ ROOT) as usize]);
            let args: Row = names
                .iter()
                .map(|&n| self.p.level(Univ::Param(n)))
                .collect();
            return self.universe(l, &names, &args, d + 1);
        }
        let (_, n, r) = self.p.terms[(inst - 1) as usize].parts();
        let args = Row::from_slice(&self.p.rows[r as usize]);
        self.universe(l, &self.env.get_opt(n)?.params, &args, d + 1)
    }
    #[inline(always)]
    fn read(&mut self, e: Expr, inst: Id, frame: &[Id], d: u32) -> Option<Id> {
        self.p.tick(d)?;
        let packed = self.t.try_packed_uncached(e as usize)?;
        if packed.kind() == PackedKind::Bound {
            return frame
                .get(packed.unary() as usize)
                .copied()
                .filter(|x| *x != Id::MAX);
        }
        let inst = if packed.polymorphic() { inst } else { ROOT };
        let cap = if packed.meta().short_bound() == 0 {
            0
        } else {
            self.key_capture(packed, frame)?
        };
        let key = (inst, e, cap);
        if let Some(&v) = self.p.imported.get(&key) {
            return Some(v);
        }
        self.read_miss(key, packed, frame, d)
    }
    #[inline(never)]
    fn read_miss(
        &mut self,
        key: (Id, Expr, Id),
        packed: PackedNode,
        frame: &[Id],
        d: u32,
    ) -> Option<Id> {
        let (inst, e, _) = key;
        let node = self.t.view_packed(&packed);
        let (k, a, b) = match node {
            NodeView::Sort(l) => (SORT, self.level_at(l, inst, d + 1)?, 0),
            NodeView::Nat => {
                let bytes = self.t.nat_literal(e).bits().div_ceil(64).max(1) * 8;
                if bytes > self.nat_max_size {
                    return None;
                }
                (NAT, 0, e)
            }
            NodeView::Const(n, _) => {
                let decl = self.env.get_opt(n)?;
                let ls = self.t.const_universe_args_from_packed(packed);
                if decl.unsafe_ || decl.partial || ls.len() != decl.params.len() {
                    return None;
                }
                let mut row = Row::new();
                for l in ls {
                    row.push(self.level_at(l, inst, d + 1)?)
                }
                (CONST, n, self.p.row(row))
            }
            NodeView::Proj(n, i, e) => (
                PROJ,
                self.read(e, inst, frame, d + 1)?,
                self.p.rows.intern(&[n, i]),
            ),
            NodeView::App(mut f, a) => {
                let mut buf = [0; 256];
                let mut at = buf.len() - 1;
                buf[at] = a;
                loop {
                    let p = self.t.try_packed_uncached(f as usize)?;
                    if p.kind() != PackedKind::App {
                        break;
                    }
                    let (g, x) = p.binary();
                    at = at.checked_sub(1)?;
                    buf[at] = x;
                    f = g;
                }
                let h = self.read(f, inst, frame, d + 1)?;
                for x in &mut buf[at..] {
                    *x = self.read(*x, inst, frame, d + 1)?
                }
                (APP, h, self.p.rows.intern(&buf[at..]))
            }
            NodeView::Pi(a, b) | NodeView::Lam(a, b) => {
                let k = if matches!(node, NodeView::Pi(..)) {
                    PI
                } else {
                    LAM
                };
                (
                    k,
                    self.read(a, inst, frame, d + 1)?,
                    self.close(b, inst, frame)?,
                )
            }
            NodeView::Let(a, v, b) => {
                let ty = self.read(a, inst, frame, d + 1)?;
                let val = self.read(v, inst, frame, d + 1)?;
                let c = self.close(b, inst, frame)?;
                (LET, ty, self.p.rows.intern(&[val, c]))
            }
            _ => return None,
        };
        let v = self.p.term(k, a, b)?;
        self.p.imported.insert(key, v);
        Some(v)
    }
    // A projection carries its original subject. Opening the constructor
    // telescope substitutes earlier fields without checking them in isolation.
    fn projection_type(&mut self, subject: Id, field: Id, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        let key = &self.p.rows[field as usize];
        let (n, i) = (key[0], key[1]);
        let decl = self.env.get_opt(n)?;
        let crate::env::Kind::Inductive {
            params,
            indices: 0,
            ref ctors,
            has_projections: true,
            ..
        } = decl.kind
        else {
            return None;
        };
        if decl.unsafe_ || decl.partial || ctors.len() != 1 {
            return None;
        }
        let ctor = ctors[0];
        let cd = self.env.get_opt(ctor)?;
        let crate::env::Kind::Constructor {
            induct,
            params: p,
            fields,
        } = cd.kind
        else {
            return None;
        };
        if induct != n || p != params || i as usize >= fields || cd.unsafe_ || cd.partial {
            return None;
        }
        let ty = self.infer(subject, d + 1)?;
        let mut ty = self.whnf(ty, d + 1)?;
        for _ in 0..16 {
            let (head, args) = match self.p.terms[ty as usize].parts() {
                (APP, h, r) => (h, r),
                _ => (ty, 0),
            };
            if let (CONST, name, levels) = self.p.terms[head as usize].parts()
                && name == n
            {
                if self.p.rows[args as usize].len() != params
                    || self.p.rows[levels as usize].len() != cd.params.len()
                {
                    return None;
                }
                let c = self.p.term(CONST, ctor, levels)?;
                let mut sig = self.infer(c, d + 1)?;
                for j in 0..params + i as usize {
                    let pi = self.expose(sig, PI, d + 1)?;
                    let (_, _, body) = self.p.terms[pi as usize].parts();
                    let arg = if j < params {
                        self.p.rows[args as usize][j]
                    } else {
                        let key = self.p.rows.intern(&[n, (j - params) as u32]);
                        self.p.term(PROJ, subject, key)?
                    };
                    sig = self.open(body, arg, d + 1)?;
                }
                let pi = self.expose(sig, PI, d + 1)?;
                return Some(self.p.terms[pi as usize].parts().1);
            }
            ty = self.delta(ty, d + 1)?;
        }
        None
    }
    fn project_field(&mut self, subject: Id, field: Id, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        let key = &self.p.rows[field as usize];
        let (n, i) = (key[0], key[1] as usize);
        if let (APP, h, args) = self.p.terms[subject as usize].parts()
            && let (CONST, c, _) = self.p.terms[h as usize].parts()
            && let crate::env::Kind::Constructor {
                induct,
                params,
                fields,
            } = self.env.get_opt(c)?.kind
            && induct == n
            && i < fields
            && params + fields == self.p.rows[args as usize].len()
        {
            let crate::env::Kind::Inductive { result, .. } = self.env.get_opt(n)?.kind else {
                return None;
            };
            // Projection from a possible proof must be justified at the
            // constructor's own checked type before extracting a field.
            if !self.t.positive(result) {
                self.projection_type(subject, field, d + 1)?;
            }
            let value = self.p.rows[args as usize][params + i];
            return self.whnf(value, d + 1);
        }
        self.p.term(PROJ, subject, field)
    }
    // A forced value is for conversion only. It never grants a checked slot.
    fn whnf(&mut self, v: Id, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        let w = self.p.forced[v as usize];
        if w != Id::MAX {
            return Some(w);
        }
        let (k, a, b) = self.p.terms[v as usize].parts();
        let w = match k {
            PROJ => {
                let s = self.whnf(a, d + 1)?;
                self.project_field(s, b, d + 1)?
            }
            LET => {
                let r = &self.p.rows[b as usize];
                let body = self.open(r[1], r[0], d + 1)?;
                self.whnf(body, d + 1)?
            }
            APP => {
                let mut h = self.whnf(a, d + 1)?;
                let mut i = 0;
                let len = self.p.rows[b as usize].len();
                while i < len {
                    let (kind, _, body) = self.p.terms[h as usize].parts();
                    if kind != LAM {
                        break;
                    }
                    let arg = self.p.rows[b as usize][i];
                    i += 1;
                    let r = if i == len {
                        self.open(body, arg, d + 1)?
                    } else {
                        let r = &self.p.rows[body as usize];
                        let (mut e, inst, cap) = (r[0], r[1], r[2]);
                        let mut frame = Row::new();
                        frame.resize(len - i, Id::MAX);
                        frame.push(arg);
                        frame.extend_from_slice(&self.p.rows[cap as usize]);
                        // Only conversion consumes these binders. Checking the original
                        // function and all its arguments remains independent.
                        while i < len {
                            let NodeView::Lam(_, next) = self.t.try_view_node(e)? else {
                                break;
                            };
                            self.p.tick(d + 2)?;
                            self.p.tick(d + 1)?;
                            let x = self.p.rows[b as usize][i];
                            i += 1;
                            frame[len - i] = x;
                            e = next;
                        }
                        self.read(e, inst, &frame[len - i..], d + 2)?
                    };
                    h = self.whnf(r, d + 1)?;
                }
                if i == len {
                    h
                } else if let (APP, head, prefix) = self.p.terms[h as usize].parts() {
                    // A substituted head or beta result can already carry arguments.
                    // Join only the conversion spine. The original checked key stays intact.
                    let before = &self.p.rows[prefix as usize];
                    let after = &self.p.rows[b as usize][i..];
                    if before.len() + after.len() > 256 {
                        return None;
                    }
                    let mut joined = Row::from_slice(before);
                    joined.extend_from_slice(after);
                    let row = self.p.row(joined);
                    self.p.term(APP, head, row)?
                } else if i == 0 && h == a {
                    v
                } else {
                    let r = Row::from_slice(&self.p.rows[b as usize][i..]);
                    let r = self.p.row(r);
                    self.p.term(APP, h, r)?
                }
            }
            _ => return Some(v),
        };
        self.p.forced[v as usize] = w;
        Some(w)
    }
    fn apply_many(&mut self, head: Id, args: &[Id]) -> Option<Id> {
        if args.is_empty() {
            return Some(head);
        }
        if args.len() > 256 {
            return None;
        }
        let row = self.p.rows.intern(args);
        self.p.term(APP, head, row)
    }
    fn spine(&self, v: Id) -> (Id, Id) {
        match self.p.terms[v as usize].parts() {
            (APP, h, r) => (h, r),
            _ => (v, 0),
        }
    }
    fn expose_head(&mut self, v: Id, d: u32) -> Option<Id> {
        let mut v = self.whnf(v, d + 1)?;
        for _ in 0..32 {
            let Some(w) = self.delta(v, d + 1) else {
                return Some(v);
            };
            if w == v {
                return None;
            }
            v = w;
        }
        None
    }
    // Compute the major premise from the eliminator's own telescope.
    // Its type includes the family, universe instances, parameters and indices.
    fn major_type(&mut self, h: Id, r: Id, index: usize, d: u32) -> Option<Id> {
        let mut ty = self.infer(h, d + 1)?;
        for j in 0..index {
            let pi = self.expose(ty, PI, d + 1)?;
            let body = self.p.terms[pi as usize].parts().2;
            let x = self.p.rows[r as usize][j];
            ty = self.open(body, x, d + 1)?;
        }
        let pi = self.expose(ty, PI, d + 1)?;
        Some(self.p.terms[pi as usize].parts().1)
    }
    // Reconstruct a structure only at its independently inferred family.
    // The constructor receives the original parameters and all projections in order.
    fn reconstruct(&mut self, value: Id, owner: Id, d: u32) -> Option<Id> {
        use crate::env::Kind;
        self.p.tick(d)?;
        let decl = self.env.get_opt(owner)?;
        let Kind::Inductive {
            params,
            indices: 0,
            ref ctors,
            recursive: false,
            has_eta: true,
            has_projections: true,
            ..
        } = decl.kind
        else {
            return None;
        };
        let &[ctor] = ctors.as_slice() else {
            return None;
        };
        let cd = self.env.get_opt(ctor)?;
        let Kind::Constructor {
            induct,
            params: count,
            fields,
        } = cd.kind
        else {
            return None;
        };
        if decl.unsafe_
            || decl.partial
            || cd.unsafe_
            || cd.partial
            || induct != owner
            || count != params
            || params.checked_add(fields)? > 256
        {
            return None;
        }
        let ty = self.infer(value, d + 1)?;
        let family = self.expose_head(ty, d + 1)?;
        let (head, row) = self.spine(family);
        let (CONST, n, ls) = self.p.terms[head as usize].parts() else {
            return None;
        };
        if n != owner
            || self.p.rows[row as usize].len() != params
            || self.p.rows[ls as usize].len() != cd.params.len()
        {
            return None;
        }
        let h = self.p.term(CONST, ctor, ls)?;
        let mut args = Row::from_slice(&self.p.rows[row as usize]);
        for i in 0..fields {
            let key = self.p.rows.intern(&[owner, i as u32]);
            args.push(self.p.term(PROJ, value, key)?);
        }
        self.apply_many(h, &args)
    }
    fn ctor_family(&self, v: Id) -> Option<Id> {
        let (h, _) = self.spine(v);
        let (CONST, n, _) = self.p.terms[h as usize].parts() else {
            return None;
        };
        match self.env.get_opt(n)?.kind {
            crate::env::Kind::Constructor { induct, .. } => Some(induct),
            _ => None,
        }
    }
    // A literal and a predecessor count denote the literal minus that
    // count. Only the successor case can increase it, and only below
    // the original literal. This keeps large numerals in frozen storage.
    fn nat_constructor(&mut self, offset: Id, source: Expr, d: u32) -> Option<Id> {
        use crate::env::Kind;
        self.p.tick(d)?;
        let literal = self.t.nat_literal(source);
        let zero = literal.bits() <= 32 && literal.iter_u32_digits().next().unwrap_or(0) == offset;
        let nat = crate::synthetic::resolve(self.env, self.context, "Nat")?;
        let name = crate::synthetic::resolve(
            self.env,
            self.context,
            if zero { "Nat.zero" } else { "Nat.succ" },
        )?;
        let decl = self.env.get_opt(name)?;
        if decl.unsafe_
            || decl.partial
            || !decl.params.is_empty()
            || !matches!(decl.kind,Kind::Constructor{induct,params:0,fields} if induct==nat && fields==usize::from(!zero))
        {
            return None;
        }
        let h = self.p.term(CONST, name, 0)?;
        if zero {
            return Some(h);
        }
        let pred = self.p.term(NAT, offset.checked_add(1)?, source)?;
        self.apply_many(h, &[pred])
    }
    fn same_numeral(&self, a: Id, b: Expr, c: Id, f: Expr) -> bool {
        let x = self.t.nat_literal(b);
        let y = self.t.nat_literal(f);
        if a == c {
            return x == y;
        }
        // Compare the difference a limb at a time, even at the literal
        // size limit. No intermediate successor needs to be allocated.
        let (small, large) = if a < c { (x, y) } else { (y, x) };
        let mut carry = u64::from(a.abs_diff(c));
        let mut digits = large.iter_u64_digits();
        for word in small.iter_u64_digits() {
            let (next, overflow) = word.overflowing_add(carry);
            if digits.next() != Some(next) {
                return false;
            }
            carry = u64::from(overflow);
        }
        if carry != 0 && digits.next() != Some(carry) {
            return false;
        }
        digits.next().is_none()
    }
    fn eliminate(&mut self, h: Id, r: Id, n: Id, d: u32) -> Option<Id> {
        use crate::env::Kind;
        self.p.tick(d)?;
        let decl = self.env.get_opt(n)?;
        let (index, prefix) = match &decl.kind {
            Kind::Recursor {
                params,
                indices,
                motives,
                minors,
                induct,
                ..
            } => {
                let Kind::Inductive {
                    has_large_elim: true,
                    ..
                } = self.env.get_opt(*induct)?.kind
                else {
                    return None;
                };
                let p = params.checked_add(*motives)?.checked_add(*minors)?;
                (p.checked_add(*indices)?, p)
            }
            Kind::Quot(k) if k == "lift" => (5, 0),
            Kind::Quot(k) if k == "ind" => (4, 0),
            _ => return None,
        };
        let original = *self.p.rows[r as usize].get(index)?;
        let expected = self.major_type(h, r, index, d + 1)?;
        let mut major = original;
        if let Kind::Recursor {
            k: true,
            induct,
            params,
            ..
        } = decl.kind
        {
            let actual = self.infer(original, d + 1)?;
            self.equal(actual, expected, d + 1)?;
            let family = self.expose_head(actual, d + 1)?;
            let (head, row) = self.spine(family);
            let (CONST, owner, ls) = self.p.terms[head as usize].parts() else {
                return None;
            };
            if owner != induct {
                return None;
            }
            let Kind::Inductive { ref ctors, .. } = self.env.get_opt(induct)?.kind else {
                return None;
            };
            let c = self.p.term(CONST, *ctors.first()?, ls)?;
            let args = Row::from_slice(self.p.rows[row as usize].get(..params)?);
            major = self.apply_many(c, &args)?;
        } else if matches!(decl.kind, Kind::Quot(_)) || self.sort(expected, d + 1)? != 0 {
            major = self.expose_head(major, d + 1)?;
        }
        if let (NAT, offset, source) = self.p.terms[major as usize].parts() {
            major = self.nat_constructor(offset, source, d + 1)?;
        }
        if let Kind::Recursor { induct, .. } = decl.kind
            && self.ctor_family(major).is_none()
        {
            major = self.reconstruct(major, induct, d + 1)?;
        }
        let (ctor, args) = self.spine(major);
        let (CONST, c, _) = self.p.terms[ctor as usize].parts() else {
            return None;
        };
        let cd = self.env.get_opt(c)?;
        if cd.unsafe_ || cd.partial {
            return None;
        }
        let actual = self.infer(major, d + 1)?;
        self.equal(actual, expected, d + 1)?;
        let mut applied = Row::new();
        let fun = match &decl.kind {
            Kind::Recursor { rules, .. } => {
                let rule = rules.iter().find(|rule| rule.ctor == c)?;
                let Kind::Constructor { params, fields, .. } = cd.kind else {
                    return None;
                };
                let xs = &self.p.rows[args as usize];
                if fields != rule.nfields || params.checked_add(fields)? != xs.len() {
                    return None;
                }
                applied.extend_from_slice(&self.p.rows[r as usize][..prefix]);
                applied.extend_from_slice(&xs[params..]);
                self.read(rule.rhs, h + 1, &[], d + 1)?
            }
            Kind::Quot(_) => {
                let Kind::Quot(k) = &cd.kind else { return None };
                let xs = &self.p.rows[args as usize];
                if k != "ctor" || xs.len() != 3 {
                    return None;
                }
                applied.push(xs[2]);
                self.p.rows[r as usize][3]
            }
            _ => return None,
        };
        applied.extend_from_slice(&self.p.rows[r as usize][index + 1..]);
        self.apply_many(fun, &applied)
    }
    // Enter leading source lambdas at the head's own universe instance.
    // Residual binders capture the consumed prefix, while overapplication
    // keeps the unconsumed suffix in its original order.
    fn apply_definition(&mut self, head: Id, args: Id, mut e: Expr, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        let n = self.p.rows[args as usize].len();
        let mut frame = Row::new();
        frame.resize(n, Id::MAX);
        let mut i = 0;
        while i < n {
            let NodeView::Lam(_, next) = self.t.try_view_node(e)? else {
                break;
            };
            self.p.tick(d + 1)?;
            self.p.tick(d + 2)?;
            frame[n - 1 - i] = self.p.rows[args as usize][i];
            i += 1;
            e = next;
        }
        let v = self.read(e, head + 1, &frame[n - i..], d + 2)?;
        let rest = Row::from_slice(&self.p.rows[args as usize][i..]);
        self.apply_many(v, &rest)
    }
    // Expose one transparent head, leaving all arguments unreduced.
    fn delta(&mut self, v: Id, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        if let Some(&w) = self.p.delta.get(&v) {
            return Some(w);
        }
        let (k, a, b) = self.p.terms[v as usize].parts();
        let w = match k {
            PROJ => {
                // Reduce the receiver until the projection can select a field
                // or no further head reduction is available. Keep the enclosing
                // application intact until this receiver walk finishes.
                let mut s = self.delta(a, d + 1)?;
                for _ in 0..31 {
                    if let (CONST, n, _) = self.p.terms[self.spine(s).0 as usize].parts()
                        && matches!(
                            self.env.get_opt(n)?.kind,
                            crate::env::Kind::Constructor { .. }
                        )
                    {
                        break;
                    }
                    let Some(next) = self.delta(s, d + 1) else {
                        break;
                    };
                    if next == s {
                        return None;
                    }
                    s = next;
                }
                self.project_field(s, b, d + 1)?
            }
            CONST => {
                if self.context.is_opaque_def(a) {
                    return None;
                }
                let decl = self.env.get_opt(a)?;
                let crate::env::Kind::Definition { value, .. } = decl.kind else {
                    return None;
                };
                if decl.unsafe_
                    || decl.partial
                    || decl.params.len() != self.p.rows[b as usize].len()
                {
                    return None;
                }
                self.read(value, v + 1, &[], d + 1)?
            }
            APP => {
                if let (CONST, n, ls) = self.p.terms[a as usize].parts()
                    && let Some(decl) = self.env.get_opt(n)
                    && let crate::env::Kind::Definition { value, .. } = decl.kind
                    && matches!(self.t.try_view_node(value)?, NodeView::Lam(..))
                {
                    if self.context.is_opaque_def(n)
                        || decl.unsafe_
                        || decl.partial
                        || decl.params.len() != self.p.rows[ls as usize].len()
                    {
                        return None;
                    }
                    self.apply_definition(a, b, value, d + 1)?
                } else if let (CONST, n, _) = self.p.terms[a as usize].parts()
                    && matches!(
                        self.env.get_opt(n)?.kind,
                        crate::env::Kind::Recursor { .. } | crate::env::Kind::Quot(_)
                    )
                {
                    self.eliminate(a, b, n, d + 1)?
                } else {
                    let head = self.delta(a, d + 1)?;
                    self.p.term(APP, head, b)?
                }
            }
            _ => return None,
        };
        let w = self.whnf(w, d + 1)?;
        self.p.delta.insert(v, w);
        Some(w)
    }
    fn expose(&mut self, v: Id, kind: u32, d: u32) -> Option<Id> {
        let mut x = self.whnf(v, d + 1)?;
        for _ in 0..16 {
            if self.p.terms[x as usize].parts().0 == kind {
                return Some(x);
            }
            x = self.delta(x, d + 1)?;
        }
        None
    }
    fn rank(&self, v: Id) -> (u8, u32) {
        let h = match self.p.terms[v as usize].parts() {
            (APP, h, _) => h,
            _ => v,
        };
        match self.p.terms[h as usize].parts() {
            (PROJ, ..) => (3, 0),
            (CONST, n, _) if !self.context.is_opaque_def(n) => {
                match self.env.get_opt(n).map(|d| &d.kind) {
                    Some(crate::env::Kind::Definition { hints, .. }) => match hints {
                        crate::env::Hints::Regular(h) => (1, *h),
                        crate::env::Hints::Abbrev => (2, 0),
                        crate::env::Hints::Opaque => (0, 0),
                    },
                    _ => (0, 0),
                }
            }
            _ => (0, 0),
        }
    }
    // Conversion can ask for the statement of an application whose
    // arguments are checked independently by the original typing traversal.
    // These answers cannot discharge any of those checks.
    fn statement(&mut self, v: Id, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        if let Some(ty) = self.p.checked[v as usize] {
            return Some(ty);
        }
        let (APP, h, args) = self.p.terms[v as usize].parts() else {
            return self.infer(v, d + 1);
        };
        if let Some(&ty) = self.p.statements.get(&v) {
            return Some(ty);
        }
        let ty = self.statement(h, d + 1)?;
        let ty = self.telescope::<false>(ty, args, d)?;
        self.p.statements.insert(v, ty);
        Some(ty)
    }
    // For a well-formed Pi, imax is zero exactly when its codomain
    // has level zero. This query cannot establish formation of the Pi.
    fn proposition(&mut self, mut ty: Id, mut d: u32) -> Option<()> {
        while let (PI, domain, body) = self.p.terms[ty as usize].parts() {
            if self.p.checked[ty as usize].is_some() {
                break;
            }
            self.p.tick(d)?;
            let x = self.p.local(domain, self.p.captures(body))?;
            ty = self.open(body, x, d + 1)?;
            d += 1;
        }
        let sort = self.statement(ty, d + 1)?;
        let sort = self.expose(sort, SORT, d + 1)?;
        (self.p.terms[sort as usize].parts().1 == 0).then_some(())
    }
    fn proof_pair(&mut self, x: Id, y: Id, d: u32) -> Option<()> {
        self.p.tick(d)?;
        let ty = self.statement(x, d + 1)?;
        self.proposition(ty, d)?;
        let other = self.statement(y, d + 1)?;
        self.equal(ty, other, d + 1)
    }
    fn eta(&mut self, lambda: Id, function: Id, d: u32) -> Option<()> {
        self.p.tick(d)?;
        let ty = self.infer(function, d + 1)?;
        let target = self.expose(ty, PI, d + 1)?;
        self.check(lambda, ty, d + 1)?;
        let (LAM, dom, body) = self.p.terms[lambda as usize].parts() else {
            return None;
        };
        let avoid = self.p.support[lambda as usize]
            | self.p.support[function as usize]
            | self.p.support[ty as usize]
            | self.p.support[target as usize];
        let x = self.p.local(dom, avoid)?;
        let left = self.open(body, x, d + 1)?;
        let row = self.p.rows.intern(&[x]);
        let right = self.p.term(APP, function, row)?;
        self.equal(left, right, d + 1)
    }
    fn mismatch(&mut self, x: Id, y: Id, d: u32) -> Option<Comparison> {
        let a = self.rank(x);
        let b = self.rank(y);
        let mut u = x;
        let mut v = y;
        if a >= b {
            u = self.delta(x, d + 1).unwrap_or(x);
        }
        if b >= a || u == x {
            v = self.delta(y, d + 1).unwrap_or(y);
        }
        if a < b && v == y {
            u = self.delta(x, d + 1).unwrap_or(x);
        }
        if self.p.exhausted {
            return None;
        }
        if u == x && v == y {
            let left = self.p.terms[x as usize].parts().0;
            let right = self.p.terms[y as usize].parts().0;
            if left == LAM && right != LAM {
                return self.eta(x, y, d + 1).map(|_| Comparison::Equal);
            }
            if right == LAM && left != LAM {
                return self.eta(y, x, d + 1).map(|_| Comparison::Equal);
            }
            if matches!(left, SORT | PI | NAT | LAM) || matches!(right, SORT | PI | NAT | LAM) {
                return None;
            }
            return self.proof_pair(x, y, d + 1).map(|_| Comparison::Equal);
        }
        Some(Comparison::Reduce(u, v))
    }
    fn equal(&mut self, l: Id, r: Id, d: u32) -> Option<()> {
        if l == r || self.p.equal.contains(&(l, r)) {
            return Some(());
        }
        // A failed attempt can only decline a later comparison in this job.
        // Never use it to establish inequality or to skip checking a term.
        let key = (l.min(r), l.max(r));
        if !self.p.declined.is_empty() && self.p.declined.contains(&key) {
            return None;
        }
        let mut current = (l, r);
        let mut path = SmallVec::<[(Id, Id); 4]>::new();
        loop {
            let (x, y) = current;
            match self.compare_pair(x, y, d) {
                None => {
                    if !self.p.exhausted {
                        self.p.declined.insert((x.min(y), x.max(y)));
                        for (a, b) in path {
                            self.p.declined.insert((a.min(b), a.max(b)));
                        }
                    }
                    return None;
                }
                Some(Comparison::Identical) => break,
                Some(Comparison::Equal) => {
                    self.p.equal.insert(current);
                    break;
                }
                Some(Comparison::Reduce(a, b)) => {
                    // Only head reduction advances this loop. Congruence,
                    // binders and proof obligations retain their depth budget.
                    path.push(current);
                    if a == b || self.p.equal.contains(&(a, b)) {
                        break;
                    }
                    if self.p.declined.contains(&(a.min(b), a.max(b))) {
                        for (x, y) in path {
                            self.p.declined.insert((x.min(y), x.max(y)));
                        }
                        return None;
                    }
                    current = (a, b);
                }
            }
        }
        for pair in path {
            self.p.equal.insert(pair);
        }
        Some(())
    }
    fn compare_pair(&mut self, l: Id, r: Id, d: u32) -> Option<Comparison> {
        self.p.tick(d)?;
        let x = self.whnf(l, d + 1)?;
        let y = self.whnf(r, d + 1)?;
        if x == y {
            return Some(Comparison::Identical);
        }
        let (k, a, b) = self.p.terms[x as usize].parts();
        let (j, c, f) = self.p.terms[y as usize].parts();
        if k != j {
            if k == NAT && self.ctor_family(y).is_some() {
                return Some(Comparison::Reduce(self.nat_constructor(a, b, d + 1)?, y));
            }
            if j == NAT && self.ctor_family(x).is_some() {
                return Some(Comparison::Reduce(x, self.nat_constructor(c, f, d + 1)?));
            }
            return self.mismatch(x, y, d + 1);
        }
        match k {
            PROJ if b == f => {
                if self.equal(a, c, d + 1).is_none() {
                    return self.mismatch(x, y, d + 1);
                }
            }
            PI | LAM => {
                self.equal(a, c, d + 1)?;
                let z = self
                    .p
                    .local(a, self.p.support[x as usize] | self.p.support[y as usize])?;
                let u = self.open(b, z, d + 1)?;
                let v = self.open(f, z, d + 1)?;
                self.equal(u, v, d + 1)?;
            }
            APP => {
                let n = self.p.rows[b as usize].len();
                let same = n == self.p.rows[f as usize].len()
                    && (a == c
                        || match (
                            self.p.terms[a as usize].parts(),
                            self.p.terms[c as usize].parts(),
                        ) {
                            ((CONST, m, _), (CONST, n, _)) if m != n => false,
                            _ => self.equal(a, c, d + 1).is_some(),
                        })
                    && (0..n).all(|i| {
                        self.equal(
                            self.p.rows[b as usize][i],
                            self.p.rows[f as usize][i],
                            d + 1,
                        )
                        .is_some()
                    });
                // An unfolded function can erase arguments or expose a redex.
                // A failed congruence attempt says nothing about the whole pair.
                if !same {
                    if self.p.exhausted {
                        return None;
                    }
                    return self.mismatch(x, y, d + 1);
                }
            }
            SORT if crate::verified_universe::equivalent(&self.p.levels, a, c) => {}
            CONST
                if a == c
                    && self.p.rows[b as usize].len() == self.p.rows[f as usize].len()
                    && self.p.rows[b as usize]
                        .iter()
                        .zip(&self.p.rows[f as usize])
                        .all(|(&u, &v)| {
                            u == v || crate::verified_universe::equivalent(&self.p.levels, u, v)
                        }) => {}
            NAT if self.same_numeral(a, b, c, f) => {}
            _ => {
                return self.mismatch(x, y, d + 1);
            }
        }
        Some(Comparison::Equal)
    }
    fn sort(&mut self, v: Id, d: u32) -> Option<Id> {
        let ty = self.infer(v, d + 1)?;
        let ty = self.expose(ty, SORT, d + 1)?;
        let (k, l, _) = self.p.terms[ty as usize].parts();
        (k == SORT).then_some(l)
    }
    fn check(&mut self, v: Id, t: Id, d: u32) -> Option<()> {
        self.p.tick(d)?;
        if let Some(ty) = self.p.checked[v as usize] {
            return self.equal(ty, t, d + 1);
        }
        let (k, a, b) = self.p.terms[v as usize].parts();
        if k == LAM {
            let target = self.expose(t, PI, d + 1)?;
            let (pk, dom, body) = self.p.terms[target as usize].parts();
            if pk != PI {
                return None;
            }
            self.sort(a, d + 1)?;
            self.equal(a, dom, d + 1)?;
            let x = self.p.local(
                a,
                self.p.support[v as usize]
                    | self.p.support[t as usize]
                    | self.p.support[target as usize],
            )?;
            self.check_bodies(b, body, x, d + 1)?;
            // The expected type may mention a local absent from the lambda.
            // Only independently inferred types belong in a reusable slot.
            Some(())
        } else {
            let ty = self.infer(v, d + 1)?;
            self.equal(ty, t, d + 1)
        }
    }
    // Use the entire binder's mask, including its domain. Positions
    // above the mask cannot be projected precisely.
    fn live_support(&self, e: Expr, frame: &[Id]) -> Option<u64> {
        let p = self.t.try_packed_uncached(e as usize)?;
        let n = self.t.loose_from_packed(&p) as usize;
        if n > 64 || n > frame.len() {
            return None;
        }
        let mut bits = self.t.mask_from_packed(&p);
        if n < 64 {
            bits &= (1u64 << n) - 1;
        }
        let mut support = 0;
        while bits != 0 {
            let v = frame[bits.trailing_zeros() as usize];
            if v != Id::MAX {
                support |= self.p.support[v as usize];
            }
            bits &= bits - 1;
        }
        Some(support)
    }
    fn pi_level(&mut self, a: Id, body: Id, mut d: u32) -> Option<Id> {
        let mut domains = Row::new();
        domains.push(self.sort(a, d + 1)?);
        let x = self.p.local(a, self.p.captures(body))?;
        let (mut e, inst, mut frame) = self.cursor(body, x);
        while let NodeView::Pi(domain, next) = self.t.try_view_node(e)? {
            self.p.tick(d)?;
            let dom = self.read(domain, inst, &frame, d + 1)?;
            domains.push(self.sort(dom, d + 1)?);
            let x = self.p.local(dom, self.live_support(e, &frame)?)?;
            frame.insert(0, x);
            e = next;
            d += 1;
        }
        let tail = self.read(e, inst, &frame, d + 1)?;
        let mut level = self.sort(tail, d + 1)?;
        for dl in domains.into_iter().rev() {
            if level != 0 && dl != 0 && dl != level {
                level = self.p.level(Univ::IMax(dl, level));
            }
        }
        Some(level)
    }
    fn cursor(&self, closure: Id, x: Id) -> (Expr, Id, Row) {
        let r = &self.p.rows[closure as usize];
        let mut frame = Row::new();
        frame.push(x);
        frame.extend_from_slice(&self.p.rows[r[2] as usize]);
        (r[0], r[1], frame)
    }
    // A matched lambda and Pi introduce a single typed local. Both frames
    // retain their own outer captures and universe substitutions.
    fn check_bodies(&mut self, lhs: Id, rhs: Id, x: Id, mut d: u32) -> Option<()> {
        let (mut l, li, mut lf) = self.cursor(lhs, x);
        let (mut r, ri, mut rf) = self.cursor(rhs, x);
        while let (NodeView::Lam(a, b), NodeView::Pi(c, e)) =
            (self.t.try_view_node(l)?, self.t.try_view_node(r)?)
        {
            self.p.tick(d)?;
            let dom = self.read(a, li, &lf, d + 1)?;
            let expected = self.read(c, ri, &rf, d + 1)?;
            self.sort(dom, d + 1)?;
            self.equal(dom, expected, d + 1)?;
            let used = self.p.support[expected as usize]
                | self.live_support(l, &lf)?
                | self.live_support(r, &rf)?;
            let local = self.p.local(dom, used)?;
            lf.insert(0, local);
            rf.insert(0, local);
            l = b;
            r = e;
            d += 1;
        }
        let val = self.read(l, li, &lf, d + 1)?;
        let expected = self.read(r, ri, &rf, d + 1)?;
        self.check(val, expected, d + 1)
    }
    // Instantiating a Pi can expose another source Pi. Keep its substitution
    // on the stack until the result is needed or the spine changes shape.
    fn telescope<const CHECK: bool>(&mut self, mut ty: Id, args: Id, d: u32) -> Option<Id> {
        let n = self.p.rows[args as usize].len();
        let mut i = 0;
        while i < n {
            ty = self.expose(ty, PI, d + 1)?;
            let (pk, dom, body) = self.p.terms[ty as usize].parts();
            if pk != PI {
                return None;
            }
            let arg = self.p.rows[args as usize][i];
            if CHECK {
                self.check(arg, dom, d + 1)?;
            }
            i += 1;
            if i == n {
                return self.open(body, arg, d + 1);
            }
            let r = &self.p.rows[body as usize];
            let (mut e, inst, cap) = (r[0], r[1], r[2]);
            // Reserve the front for later arguments. Only the initialized
            // suffix is visible to an expression at each binder depth.
            let mut frame = Row::new();
            frame.resize(n - i, Id::MAX);
            frame.push(arg);
            frame.extend_from_slice(&self.p.rows[cap as usize]);
            while i < n {
                let NodeView::Pi(domain, next) = self.t.try_view_node(e)? else {
                    break;
                };
                let x = self.p.rows[args as usize][i];
                if CHECK {
                    let expected = self.read(domain, inst, &frame[n - i..], d + 1)?;
                    self.check(x, expected, d + 1)?;
                } else {
                    self.p.tick(d + 1)?;
                }
                i += 1;
                frame[n - i] = x;
                e = next;
            }
            ty = self.read(e, inst, &frame[n - i..], d + 1)?;
        }
        Some(ty)
    }
    fn infer(&mut self, v: Id, d: u32) -> Option<Id> {
        self.p.tick(d)?;
        if let Some(ty) = self.p.checked[v as usize] {
            return Some(ty);
        }
        let (k, a, b) = self.p.terms[v as usize].parts();
        let ty = match k {
            SORT => {
                let l = self.p.level(Univ::Succ(a));
                self.p.term(SORT, l, 0)?
            }
            CONST => {
                let decl = self.env.get_opt(a)?;
                self.read(decl.ty, v + 1, &[], d + 1)?
            }
            PROJ => self.projection_type(a, b, d + 1)?,
            LOCAL => b,
            NAT => {
                let n = crate::synthetic::resolve(self.env, self.context, "Nat")?;
                let decl = self.env.get_opt(n)?;
                if decl.partial || decl.unsafe_ || !decl.params.is_empty() {
                    return None;
                }
                self.p.term(CONST, n, 0)?
            }
            LET => {
                self.sort(a, d + 1)?;
                let r = &self.p.rows[b as usize];
                let (val, c) = (r[0], r[1]);
                self.check(val, a, d + 1)?;
                let body = self.open(c, val, d + 1)?;
                self.infer(body, d + 1)?
            }
            PI => {
                let level = self.pi_level(a, b, d + 1)?;
                self.p.term(SORT, level, 0)?
            }
            APP => {
                let ty = self.infer(a, d + 1)?;
                self.telescope::<true>(ty, b, d)?
            }
            _ => return None,
        };
        self.p.checked[v as usize] = Some(ty);
        Some(ty)
    }
    fn run(&mut self, decl: &Decl, value: Option<Expr>, theorem: bool) -> Option<()> {
        if decl.unsafe_ || decl.partial {
            return None;
        }
        self.p.level(Univ::Zero);
        self.p.row(Row::new());
        if decl.params.len() > 256 {
            return None;
        }
        let root = ROOT | self.p.rows.intern(&decl.params);
        let ty = self.read(decl.ty, root, &[], 0)?;
        let level = self.sort(ty, 0)?;
        if theorem && level != 0 {
            return None;
        }
        if let Some(e) = value {
            let v = self.read(e, root, &[], 0)?;
            self.check(v, ty, 0)?;
        }
        Some(())
    }
}

thread_local! {static STORAGE:std::cell::Cell<Pool>=std::cell::Cell::new(Pool::default());}
pub(crate) fn begin_batch() {
    STORAGE.set(Pool::default());
}

pub(crate) fn accepts(
    t: &Terms,
    env: &Environment,
    context: &crate::synthetic::Context,
    nat_max_size: u64,
    decl: &Decl,
    value: Option<Expr>,
    theorem: bool,
) -> bool {
    let mut c = Core {
        t,
        context,
        nat_max_size,
        env,
        p: STORAGE.take(),
    };
    let scope = (context.generation, nat_max_size);
    if context.live() || c.p.scope != Some(scope) {
        c.p.recycle();
    }
    c.p.scope = Some(scope);
    c.p.steps = 0;
    c.p.declined.clear();
    c.p.exhausted = false;
    let ok = c.run(decl, value, theorem).is_some() && !c.p.exhausted;
    let (n, w) = if ok { (&DONE, &KEPT) } else { (&REPLAY, &LOST) };
    n.fetch_add(1, Relaxed);
    w.fetch_add(c.p.steps.into(), Relaxed);
    // No term, support mask, level, or closure survives a generation reset.
    if c.p.terms.len() > 32_768
        || c.p.rows.len() > 32_768
        || c.p.rows.data.len() > 196_608
        || c.p.levels.len() > 32_768
        || c.p.imported.len() > 65_536
        || c.p.equal.len() > 32_768
        || c.p.instances.len() > 32_768
    {
        c.p.recycle();
    }
    STORAGE.set(c.p);
    ok
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::Kind, expr_ast::Node};

    fn declaration(ty: Expr) -> Decl {
        Decl {
            name: 1,
            params: vec![],
            ty,
            kind: Kind::Opaque,
            unsafe_: false,
            partial: false,
            identity: None,
        }
    }

    #[test]
    fn local_identity_survives_opening() {
        let mut t = Terms::new();
        let env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let p = t.node(Node::Bound(1));
        let q = t.node(Node::Bound(0));
        let result = t.node(Node::Bound(2));
        let h = t.node(Node::Bound(0));
        let body = t.node(Node::Lam(p, h));
        let body = t.node(Node::Lam(prop, body));
        let body = t.node(Node::Lam(prop, body));
        for (target, ok) in [(result, true), (p, false)] {
            let imp = t.node(Node::Pi(p, target));
            let ty = t.node(Node::Pi(prop, imp));
            let ty = t.node(Node::Pi(prop, ty));
            assert_eq!(
                accepts(
                    &t,
                    &env,
                    &crate::synthetic::Context::LIVE,
                    crate::limits::DEFAULT_NAT_MAX_SIZE,
                    &declaration(ty),
                    Some(body),
                    true
                ),
                ok
            );
        }
        assert!(!accepts(
            &t,
            &env,
            &crate::synthetic::Context::LIVE,
            crate::limits::DEFAULT_NAT_MAX_SIZE,
            &declaration(prop),
            Some(q),
            true
        ));
    }

    #[test]
    fn reject_undeclared_level_in_opaque_body() {
        let mut t = Terms::new();
        let env = Environment::new();
        let u = t.level(Univ::Param(2));
        let su = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(su));
        let bad = t.node(Node::Sort(u));
        let good = t.node(Node::Sort(0));
        assert!(accepts(
            &t,
            &env,
            &crate::synthetic::Context::LIVE,
            crate::limits::DEFAULT_NAT_MAX_SIZE,
            &declaration(ty),
            Some(good),
            false
        ));
        assert!(!accepts(
            &t,
            &env,
            &crate::synthetic::Context::LIVE,
            crate::limits::DEFAULT_NAT_MAX_SIZE,
            &declaration(ty),
            Some(bad),
            false
        ));
        assert!(!accepts(
            &t,
            &env,
            &crate::synthetic::Context::LIVE,
            crate::limits::DEFAULT_NAT_MAX_SIZE,
            &declaration(ty),
            Some(good),
            true
        ));
    }

    #[test]
    fn discarded_let_values_are_checked() {
        let mut t = Terms::new();
        let env = Environment::new();
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let prop = t.node(Node::Sort(0));
        let good = t.node(Node::Let(ty, prop, prop));
        let bad = t.node(Node::Let(prop, prop, prop));
        let d = declaration(ty);
        assert!(accepts(
            &t,
            &env,
            &crate::synthetic::Context::LIVE,
            crate::limits::DEFAULT_NAT_MAX_SIZE,
            &d,
            Some(good),
            false
        ));
        assert!(!accepts(
            &t,
            &env,
            &crate::synthetic::Context::LIVE,
            crate::limits::DEFAULT_NAT_MAX_SIZE,
            &d,
            Some(bad),
            false
        ));
    }

    #[test]
    fn beta_conversion_does_not_authorize_an_erased_argument() {
        let mut t = Terms::new();
        let env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,

            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let x = c.p.term(SORT, 0, 0).unwrap();
        let z = c.p.level(Univ::Succ(0));
        let typ = c.p.term(SORT, z, 0).unwrap();
        let body = c.close(ty, 0, &[]).unwrap();
        let fn_ty = c.p.term(PI, x, body).unwrap();
        let f = c.p.local(fn_ty, 0).unwrap();
        let row = c.p.row(smallvec::smallvec![x]);
        let bad = c.p.term(APP, f, row).unwrap();
        assert!(c.infer(bad, 0).is_none());
        let closure = c.close(prop, 0, &[]).unwrap();
        let lam = c.p.term(LAM, x, closure).unwrap();
        let app = c.p.term(APP, lam, row).unwrap();
        assert_eq!(c.whnf(app, 0), Some(x));
        assert!(c.check(app, typ, 0).is_none());
    }

    #[test]
    fn recycling_erases_every_job_identity() {
        let mut p = Pool::default();
        p.row(smallvec::smallvec![1, 2]);
        p.level(Univ::Param(10));
        p.term(SORT, 0, 0).unwrap();
        p.local(0, u64::MAX).unwrap();
        assert_ne!(p.fresh, 0);
        p.forced[0] = 1;
        p.delta.insert(1, 2);
        p.imported.insert((0, 0, 0), 1);
        p.instances.insert((1, 2), 1);
        p.equal.insert((0, 1));
        p.scope = Some((1, 1));
        p.recycle();
        assert!(p.support.is_empty() && p.forced.is_empty());
        assert_eq!(p.level(Univ::Zero), 0);
        assert_eq!(p.row(Row::new()), 0);
        assert_eq!(p.term(SORT, 0, 0), Some(0));
        assert_eq!(p.checked, &[None]);
        assert!(p.scope.is_none() && p.fresh == 0);
        assert_eq!(p.forced, &[0]);
        assert!(p.delta.is_empty() && p.imported.is_empty());
        assert!(p.instances.is_empty() && p.equal.is_empty());
    }

    #[test]
    fn imax_keeps_unknown_rhs_conditional() {
        let mut p = Pool::default();
        let zero = p.level(Univ::Zero);
        let x = p.level(Univ::Param(1));
        let y = p.level(Univ::Param(2));
        let sx = p.level(Univ::Succ(x));
        let sy = p.level(Univ::Succ(y));
        assert_eq!(p.level(Univ::IMax(x, zero)), zero);
        assert_ne!(p.level(Univ::IMax(x, y)), p.level(Univ::Max(x, y)));
        let m = p.level(Univ::Max(y, x));
        assert_eq!(p.level(Univ::IMax(sx, sy)), p.level(Univ::Succ(m)));
    }

    #[test]
    fn zero_charges_a_whole_word() {
        let mut t = Terms::new();
        let env = Environment::new();
        let e = t.node(Node::Nat(std::sync::Arc::new(0u32.into())));

        for size in [7, 8] {
            let mut c = Core {
                t: &t,
                env: &env,

                context: &crate::synthetic::Context::LIVE,
                nat_max_size: size,
                p: Pool::default(),
            };
            c.p.row(Row::new());
            assert_eq!(c.read(e, 0, &[], 0).is_some(), size == 8);
        }
    }

    #[test]
    fn retained_universes_belong_to_their_root() {
        let env = Environment::new();
        let ctx =
            crate::synthetic::Context::new(1, [None; crate::synthetic::SPELLINGS.len()], None);
        let mut t = Terms::new();
        let u = t.level(Univ::Param(11));
        let su = t.level(Univ::Succ(u));
        let ty = t.node(Node::Sort(su));
        let val = t.node(Node::Sort(u));
        let mut d = declaration(ty);
        d.params.push(11);
        begin_batch();
        assert!(accepts(&t, &env, &ctx, 8, &d, Some(val), false));
        d.params.clear();
        assert!(!accepts(&t, &env, &ctx, 8, &d, Some(val), false));
        d.params.push(12);
        assert!(!accepts(&t, &env, &ctx, 8, &d, Some(val), false));
    }

    #[test]
    fn identical_handle_numbers_in_two_batches() {
        let env = Environment::new();
        let ctx =
            crate::synthetic::Context::new(1, [None; crate::synthetic::SPELLINGS.len()], None);
        let mut ids = None;
        for ok in [true, false] {
            let mut t = Terms::new();
            let one = t.level(Univ::Succ(0));
            let two = t.level(Univ::Succ(one));
            let ty = t.node(Node::Sort(if ok { one } else { two }));
            let v = t.node(Node::Sort(0));
            assert_eq!(*ids.get_or_insert((ty, v)), (ty, v));
            begin_batch();
            assert_eq!(
                accepts(&t, &env, &ctx, 8, &declaration(ty), Some(v), false),
                ok
            );
        }
    }
    #[test]
    fn support_includes_types_captures_and_overflow() {
        let mut p = Pool::default();
        p.row(Row::new());
        let prop = p.term(SORT, 0, 0).unwrap();
        let q = p.local(prop, 0).unwrap();
        assert_eq!(p.local(prop, 0), Some(q));
        let h = p.local(q, 0).unwrap();
        let cap = p.row(smallvec::smallvec![Id::MAX, h]);
        let suspended = p.row(smallvec::smallvec![1, ROOT, cap]);
        let pi = p.term(PI, prop, suspended).unwrap();
        let avoid = p.support[pi as usize];
        assert_ne!(p.local(prop, avoid), Some(q));
        let mut used = 0;
        let mut ids = rustc_hash::FxHashSet::default();
        for _ in 0..70 {
            let v = p.local(prop, used).unwrap();
            assert!(ids.insert(v));
            used |= p.support[v as usize];
        }
        let wide = p.local(prop, used).unwrap();
        let args = p.row(smallvec::smallvec![wide]);
        let app = p.term(APP, q, args).unwrap();
        assert_eq!(p.support[app as usize], u64::MAX);
        let binding = p.row(smallvec::smallvec![app, suspended]);
        let z = p.term(LET, prop, binding).unwrap();
        assert_eq!(p.support[z as usize], u64::MAX);
    }

    #[test]
    fn a_checked_lambda_does_not_export_its_targets_local() {
        let mut t = Terms::new();
        let env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let inner = t.node(Node::Bound(0));
        let outer = t.node(Node::Bound(1));
        let id = t.node(Node::Lam(prop, inner));
        let result = t.node(Node::Let(prop, outer, prop));
        let target = t.node(Node::Pi(prop, result));
        let pick_outer = t.node(Node::Lam(prop, outer));
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let q = c.p.local(domain, 0).unwrap();
        let f = c.read(id, ROOT, &[], 0).unwrap();
        let g = c.read(pick_outer, ROOT, &[q], 0).unwrap();
        let ty = c.read(target, ROOT, &[q], 0).unwrap();
        assert!(c.check(f, ty, 0).is_some());
        assert_eq!(c.p.checked[f as usize], None);
        // Deliberately compare the inner variable to a captured outer one.
        // Reusing q when opening both bodies would prove this false equation.
        assert!(c.equal(f, g, 0).is_none());
        assert!(c.equal(g, f, 0).is_none());
    }

    #[test]
    fn warm_jobs_recheck_universes_safety_and_failed_obligations() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let u = t.level(Univ::Param(2));
        let su = t.level(Univ::Succ(u));
        let body = t.node(Node::Sort(u));
        let ty = t.node(Node::Sort(su));
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let typ = t.node(Node::Sort(one));
        let bad = t.constant(1, &[]);
        let mut unsafe_decl = declaration(typ);
        unsafe_decl.unsafe_ = true;
        env.insert(unsafe_decl.clone()).unwrap();
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        let mut poly = declaration(ty);
        poly.params.push(2);
        assert!(c.run(&poly, Some(body), false).is_some());
        assert!(c.run(&declaration(ty), Some(body), false).is_none());
        assert!(c.run(&declaration(typ), Some(body), false).is_none());
        assert!(c.run(&unsafe_decl, Some(bad), false).is_none());
        assert!(c.run(&declaration(typ), Some(bad), false).is_none());
        assert!(c.run(&declaration(typ), Some(prop), false).is_some());
        assert!(c.run(&declaration(prop), Some(prop), false).is_none());
        assert!(c.run(&declaration(prop), Some(prop), false).is_none());
    }

    #[test]
    fn failed_lambda_check_retains_only_the_local_inference() {
        let mut t = Terms::new();
        let env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let typ = t.node(Node::Sort(one));
        let x = t.node(Node::Bound(0));
        let id = t.node(Node::Lam(prop, x));
        let wrong = t.node(Node::Pi(prop, typ));
        let right = t.node(Node::Pi(prop, prop));
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        assert!(c.run(&declaration(wrong), Some(id), false).is_none());
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let local = c.p.local(domain, 0).unwrap();
        assert_eq!(c.p.checked[local as usize], Some(domain));
        assert!(c.run(&declaration(right), Some(id), false).is_some());
        assert!(c.run(&declaration(wrong), Some(id), false).is_none());
    }

    #[test]
    fn telescope_substitutes_in_order_and_checks_unused_arguments() {
        let mut t = Terms::new();
        let env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let p = t.node(Node::Bound(0));
        let result = t.node(Node::Bound(2));
        let last = t.node(Node::Pi(prop, result));
        let tail = t.node(Node::Pi(p, last));
        let ty = t.node(Node::Pi(prop, tail));
        // A let interrupts the source telescope before the third Pi.
        // Its result still refers to the first argument under three binders.
        let older = t.node(Node::Bound(3));
        let end_pi = t.node(Node::Pi(prop, older));
        let saved = t.node(Node::Bound(1));
        let via_let = t.node(Node::Let(saved, p, end_pi));
        let middle = t.node(Node::Pi(p, via_let));
        let interrupted = t.node(Node::Pi(prop, middle));
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let a = c.p.local(domain, 0).unwrap();
        let b = c.p.local(domain, c.p.support[a as usize]).unwrap();
        let h = c.p.local(a, 0).unwrap();
        let fun = c.read(ty, ROOT, &[], 0).unwrap();
        let good = c.p.row(smallvec::smallvec![a, h, b]);
        assert_eq!(c.telescope::<true>(fun, good, 0), Some(a));
        let split = c.read(interrupted, ROOT, &[], 0).unwrap();
        assert_eq!(c.telescope::<true>(split, good, 0), Some(a));
        let wrong_domain = c.p.row(smallvec::smallvec![b, h, a]);
        assert_eq!(c.telescope::<true>(fun, wrong_domain, 0), None);
        let unused_bad = c.p.row(smallvec::smallvec![a, h, h]);
        assert_eq!(c.telescope::<true>(fun, unused_bad, 0), None);
        let partial = c.p.row(smallvec::smallvec![a, h]);
        let rest = c.telescope::<true>(fun, partial, 0).unwrap();
        let end = c.p.row(smallvec::smallvec![b]);
        assert_eq!(c.telescope::<true>(rest, end, 0), Some(a));
    }

    #[test]
    fn row_interner_distinguishes_collisions_and_resets() {
        let mut rows = Rows::default();
        assert_eq!(rows.intern(&[]), 0);
        let mut values = Vec::new();
        for n in 0..5000 {
            let r = [n, 0, Id::MAX, n];
            if Rows::hash(&r) & 63 == 0 {
                let v = rows.intern(&r);
                assert_eq!(v as usize, values.len() + 1);
                values.push((r, v));
            }
        }
        assert!(values.len() > 42);
        for (r, v) in values {
            assert_eq!(rows.intern(&r), v);
            assert_eq!(&rows[v as usize], &r);
            assert_ne!(rows.intern(&r[..3]), v);
        }
        rows.clear();
        assert_eq!(rows.intern(&[]), 0);
        assert_eq!(rows.intern(&[7]), 1);
    }

    #[test]
    fn capture_keys_keep_positions_and_do_not_alias_rows() {
        let mut t = Terms::new();
        let env = Environment::new();
        let at = t.node(Node::Bound(2));
        let near = t.node(Node::Bound(0));
        let single = t.node(Node::App(at, at));
        let sparse = t.node(Node::App(at, near));
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        let a = t.try_packed_uncached(single as usize).unwrap();
        let b = t.try_packed_uncached(sparse as usize).unwrap();
        let key = c.key_capture(a, &[2, 3, 4]).unwrap();
        assert_eq!(key, ROOT | 4);
        assert_eq!(c.key_capture(a, &[5, 6, 4]), Some(key));
        assert_eq!(c.key_capture(a, &[2, 3]), None);
        let pair = c.key_capture(b, &[2, 3, 4]).unwrap();
        assert!(pair < ROOT);
        assert_eq!(c.key_capture(b, &[2, 8, 4]), Some(pair));
        assert_ne!(c.key_capture(b, &[4, 3, 2]), Some(pair));
    }
    #[test]
    fn conversion_joins_spines_without_publishing_a_check() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let pi = t.node(Node::Pi(prop, prop));
        let ty = t.node(Node::Pi(prop, pi));
        let outer = t.node(Node::Bound(1));
        let inner = t.node(Node::Lam(prop, outer));
        let first = t.node(Node::Lam(prop, inner));
        let mut env = Environment::new();
        let mut def = declaration(ty);
        def.kind = Kind::Definition {
            value: first,
            hints: crate::env::Hints::Abbrev,
        };
        env.insert(def).unwrap();
        let head = t.constant(1, &[]);
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let x = c.p.local(domain, 0).unwrap();
        let y = c.p.local(domain, c.p.support[x as usize]).unwrap();
        let h = c.read(head, ROOT, &[], 0).unwrap();
        let lhs = c.p.row(smallvec::smallvec![x]);
        let rhs = c.p.row(smallvec::smallvec![y]);
        let partial = c.p.term(APP, h, lhs).unwrap();
        let nested = c.p.term(APP, partial, rhs).unwrap();
        let xy = c.p.row(smallvec::smallvec![x, y]);
        let flat = c.p.term(APP, h, xy).unwrap();
        assert_eq!(c.whnf(nested, 0), Some(flat));
        let xx = c.p.row(smallvec::smallvec![x, x]);
        let same = c.p.term(APP, h, xx).unwrap();
        assert!(c.equal(flat, same, 0).is_some());
        let yx = c.p.row(smallvec::smallvec![y, x]);
        let other = c.p.term(APP, h, yx).unwrap();
        assert!(c.equal(flat, other, 0).is_none());
        let invalid = c.p.row(smallvec::smallvec![x, domain]);
        let bad = c.p.term(APP, h, invalid).unwrap();
        assert!(c.equal(flat, bad, 0).is_some());
        assert_eq!(c.p.checked[bad as usize], None);
        assert!(c.check(bad, domain, 0).is_none());
        c.p.declined.clear();
        c.p.steps = 32767;
        assert!(c.equal(x, y, 0).is_none());
        assert!(c.p.exhausted);
    }

    #[test]
    fn universe_comparison_preserves_parameter_identity() {
        let t = Terms::new();
        let env = Environment::new();
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        c.p.level(Univ::Zero);
        let u = c.p.level(Univ::Param(1));
        let v = c.p.level(Univ::Param(2));
        let su = c.p.level(Univ::Succ(u));
        let sv = c.p.level(Univ::Succ(v));
        let m = c.p.level(Univ::Max(u, su));
        assert_ne!(m, su);
        let a = c.p.term(SORT, su, 0).unwrap();
        let b = c.p.term(SORT, m, 0).unwrap();
        let other = c.p.term(SORT, sv, 0).unwrap();
        assert!(c.equal(a, b, 0).is_some());
        assert!(c.equal(a, other, 0).is_none());
        let mut constant = |l| {
            let row = c.p.rows.intern(&[l]);
            c.p.term(CONST, 1, row).unwrap()
        };
        let f = constant(su);
        let g = constant(m);
        let h = constant(sv);
        assert!(c.equal(f, g, 0).is_some());
        assert!(c.equal(f, h, 0).is_none());
    }

    #[test]
    fn matched_binders_keep_outer_target_and_check_unused_domains() {
        let mut t = Terms::new();
        let env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let z = t.node(Node::Bound(0));
        let outer = t.node(Node::Bound(2));
        let h = t.node(Node::Lam(z, z));
        let id = t.node(Node::Lam(prop, h));
        let id = t.node(Node::Lam(prop, id));
        let mk = |t: &mut Terms, result| {
            let p = t.node(Node::Pi(z, result));
            let p = t.node(Node::Pi(prop, p));
            t.node(Node::Pi(prop, p))
        };
        let wrong = mk(&mut t, outer);
        let inner = t.node(Node::Bound(1));
        let ok = mk(&mut t, inner);
        let through_let = t.node(Node::Pi(inner, outer));
        let rest = t.node(Node::Let(prop, z, through_let));
        let rest = t.node(Node::Pi(prop, rest));
        let split = t.node(Node::Pi(prop, rest));
        let bad = t.node(Node::Lam(prop, z));
        let unused = t.node(Node::Pi(bad, inner));
        let invalid = t.node(Node::Pi(prop, unused));
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        for (ty, valid) in [(ok, true), (wrong, false), (split, true), (wrong, false)] {
            assert_eq!(c.run(&declaration(ty), Some(id), true).is_some(), valid);
        }
        assert!(c.run(&declaration(invalid), None, false).is_none());
    }

    #[test]
    fn matched_binders_preserve_distinct_universe_instances() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let u = t.level(Univ::Param(11));
        let sort = t.node(Node::Sort(u));
        let arg = t.node(Node::Bound(0));
        let id = t.node(Node::Lam(sort, arg));
        let value = t.node(Node::Lam(prop, id));
        let arrow = t.node(Node::Pi(sort, sort));
        let target = t.node(Node::Pi(prop, arrow));
        let mut env = Environment::new();
        let mut decl = declaration(target);
        decl.params.push(11);
        env.insert(decl).unwrap();
        let mut c = Core {
            t: &t,
            env: &env,
            context: &crate::synthetic::Context::LIVE,
            nat_max_size: crate::limits::DEFAULT_NAT_MAX_SIZE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let one = c.p.level(Univ::Succ(0));
        let mut instance = |level| {
            let row = c.p.rows.intern(&[level]);
            c.p.term(CONST, 1, row).unwrap() + 1
        };
        let low = instance(0);
        let high = instance(one);
        let f = c.read(value, low, &[], 0).unwrap();
        let right = c.read(target, low, &[], 0).unwrap();
        let wrong = c.read(target, high, &[], 0).unwrap();
        assert!(c.check(f, right, 0).is_some());
        assert!(c.check(f, wrong, 0).is_none());
        assert!(c.check(f, right, 0).is_some());
    }
    #[test]
    fn projection_checks_subject_and_opens_dependent_fields() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let mut env = Environment::new();
        let mut family = declaration(ty);
        family.kind = Kind::Inductive {
            params: 0,
            indices: 0,
            ctors: vec![2],
            recursive: false,
            nested: 0,
            all: vec![1],
            result: one,
            index: 0,
            is_impredicative: false,
            is_k: false,
            has_projections: true,
            has_eta: true,
            has_large_elim: true,
        };
        env.insert(family).unwrap();
        let st = t.constant(1, &[]);
        let var = t.node(Node::Bound(0));
        let tail = t.node(Node::Pi(var, st));
        let sig = t.node(Node::Pi(prop, tail));
        let mut constructor = declaration(sig);
        constructor.name = 2;
        constructor.kind = Kind::Constructor {
            induct: 1,
            params: 0,
            fields: 2,
        };
        env.insert(constructor).unwrap();
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let proposition = c.read(prop, ROOT, &[], 0).unwrap();
        let p = c.p.local(proposition, 0).unwrap();
        let h = c.p.local(p, 0).unwrap();
        let s = c.read(st, ROOT, &[], 0).unwrap();
        let input = c.p.local(s, 0).unwrap();
        let fst = c.p.rows.intern(&[1, 0]);
        let snd = c.p.rows.intern(&[1, 1]);
        let first = c.p.term(PROJ, input, fst).unwrap();
        let second = c.p.term(PROJ, input, snd).unwrap();
        assert_eq!(c.infer(second, 0), Some(first));
        assert_eq!(c.p.support[second as usize], c.p.support[input as usize]);
        let mk = c.p.term(CONST, 2, 0).unwrap();
        let args = c.p.rows.intern(&[p, h]);
        let value = c.p.term(APP, mk, args).unwrap();
        let field = c.p.term(PROJ, value, snd).unwrap();
        assert!(c.check(field, p, 0).is_some());
        assert_eq!(c.whnf(field, 0), Some(h));
        for (n, i) in [(1, 2), (2, 0)] {
            let key = c.p.rows.intern(&[n, i]);
            let invalid = c.p.term(PROJ, value, key).unwrap();
            assert!(c.infer(invalid, 0).is_none());
        }
        let args = c.p.rows.intern(&[p, proposition]);
        let bad = c.p.term(APP, mk, args).unwrap();
        let field = c.p.term(PROJ, bad, fst).unwrap();
        assert_eq!(c.whnf(field, 0), Some(p));
        assert!(c.infer(field, 0).is_none());
        assert_eq!(c.p.checked[field as usize], None);
    }
    #[test]
    fn data_in_prop_cannot_claim_projections() {
        use crate::declaration::{Constructor, Declaration, Inductive, InductiveBlock, Signature};
        let mut input = crate::parse::Input::new(std::num::NonZeroUsize::MIN);
        let owner = input.env.name("Packed");
        let mk = input.env.str_name(owner, "mk");
        let prop = input.t.node(Node::Sort(0));
        let family = input.t.constant(owner, &[]);
        let ctor_ty = input.t.node(Node::Pi(prop, family));
        let block = Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: owner,
                    params: vec![],
                    ty: prop,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: mk,
                        params: vec![],
                        ty: ctor_ty,
                    },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: false,
                has_large_elim: false,
            }],
        });
        assert!(input.declare(block).is_err());
        let bad = input.t.node(Node::Proj(owner, 0, prop));
        assert!(!accepts(
            &input.t,
            &input.env,
            &crate::synthetic::Context::LIVE,
            8,
            &declaration(prop),
            Some(bad),
            false
        ));
    }
    #[test]
    fn failed_comparison_is_local_and_exhaustion_is_terminal() {
        let t = Terms::new();
        let env = Environment::new();
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let prop = c.p.term(SORT, 0, 0).unwrap();
        let p = c.p.local(prop, 0).unwrap();
        let q = c.p.local(prop, c.p.support[p as usize]).unwrap();
        assert!(c.equal(p, q, 0).is_none());
        assert!(c.p.declined.contains(&(p, q)));
        assert!(c.p.equal.is_empty());
        c.p.declined.clear();
        assert!(c.equal(p, q, 128).is_none());
        assert!(c.p.exhausted && c.p.declined.is_empty());
        c.p.recycle();
        assert!(c.p.declined.is_empty() && !c.p.exhausted);
    }

    #[test]
    fn proofs_need_the_same_proposition_and_data_stays_distinct() {
        let t = Terms::new();
        let env = Environment::new();
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let prop = c.p.term(SORT, 0, 0).unwrap();
        let p = c.p.local(prop, 0).unwrap();
        let q = c.p.local(prop, c.p.support[p as usize]).unwrap();
        let a = c.p.local(p, 0).unwrap();
        let b = c.p.local(p, c.p.support[a as usize]).unwrap();
        let other = c.p.local(q, 0).unwrap();
        assert_ne!(a, b);
        assert!(c.equal(a, b, 0).is_some());
        assert!(c.equal(a, other, 0).is_none());
        assert!(c.equal(p, q, 0).is_none());
    }

    #[test]
    fn function_eta_uses_a_fresh_argument_and_checks_its_domain() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let arrow = t.node(Node::Pi(prop, prop));
        let arg = t.node(Node::Bound(0));
        let f = t.node(Node::Bound(1));
        let fx = t.app(f, arg);
        let lam = t.node(Node::Lam(prop, fx));
        let bad = t.node(Node::Lam(ty, fx));
        let env = Environment::new();
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let a = c.read(arrow, ROOT, &[], 0).unwrap();
        let g = c.p.local(a, 0).unwrap();
        let h = c.p.local(a, c.p.support[g as usize]).unwrap();
        let left = c.read(lam, ROOT, &[g], 0).unwrap();
        let invalid = c.read(bad, ROOT, &[g], 0).unwrap();
        assert!(c.equal(g, left, 0).is_some());
        assert!(c.equal(left, h, 0).is_none());
        assert!(c.equal(invalid, g, 0).is_none());
        assert_eq!(c.p.checked[left as usize], None);
    }
    #[test]
    fn elimination_checks_the_family_and_preserves_trailing_arguments() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let mut env = Environment::new();
        let mut family = declaration(ty);
        family.kind = Kind::Inductive {
            params: 0,
            indices: 0,
            ctors: vec![2],
            recursive: false,
            nested: 0,
            all: vec![1],
            result: one,
            index: 0,
            is_impredicative: false,
            is_k: true,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
        };
        env.insert(family).unwrap();
        let st = t.constant(1, &[]);
        let mut ctor = declaration(st);
        ctor.name = 2;
        ctor.kind = Kind::Constructor {
            induct: 1,
            params: 0,
            fields: 0,
        };
        env.insert(ctor).unwrap();
        let sig = t.node(Node::Pi(st, ty));
        for (name, k) in [(3, false), (4, true)] {
            let mut rec = declaration(sig);
            rec.name = name;
            rec.kind = Kind::Recursor {
                params: 0,
                indices: 0,
                motives: 0,
                minors: 0,
                rules: vec![crate::env::Rule {
                    ctor: 2,
                    nfields: 0,
                    rhs: prop,
                }],
                k,
                induct: 1,
            };
            env.insert(rec).unwrap();
        }
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let s = c.read(st, ROOT, &[], 0).unwrap();
        let value = c.p.term(CONST, 2, 0).unwrap();
        let local = c.p.local(s, 0).unwrap();
        let out = c.read(prop, ROOT, &[], 0).unwrap();
        let wrong = c.p.local(out, 0).unwrap();
        for n in [3, 4] {
            let rec = c.p.term(CONST, n, 0).unwrap();
            assert!(c.eliminate(rec, 0, n, 0).is_none());
            let r = c.p.rows.intern(&[wrong]);
            assert!(c.eliminate(rec, r, n, 0).is_none());
            let r = c.p.rows.intern(&[local]);
            assert_eq!(c.eliminate(rec, r, n, 0), (n == 4).then_some(out));
            let r = c.p.rows.intern(&[value, local, wrong]);
            let expected = c.apply_many(out, &[local, wrong]);
            assert_eq!(c.eliminate(rec, r, n, 0), expected);
        }
    }
    #[test]
    fn quotient_elimination_requires_the_right_package() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let mut env = Environment::new();
        let a = t.constant(1, &[]);
        let b = t.constant(2, &[]);
        for (name, kind, mut sig, arity) in [
            (1, "type", ty, 0),
            (2, "type", ty, 0),
            (3, "ctor", a, 3),
            (4, "ctor", b, 3),
            (5, "ind", t.node(Node::Pi(a, prop)), 4),
            (6, "lift", t.node(Node::Pi(a, prop)), 5),
        ] {
            for _ in 0..arity {
                sig = t.node(Node::Pi(prop, sig))
            }
            let mut item = declaration(sig);
            item.name = name;
            item.kind = Kind::Quot(kind.to_string());
            env.insert(item).unwrap();
        }
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let x = c.p.local(domain, 0).unwrap();
        let y = c.p.local(domain, c.p.support[x as usize]).unwrap();
        for n in [5, 6] {
            let rec = c.p.term(CONST, n, 0).unwrap();
            for ctor in [3, 4] {
                let h = c.p.term(CONST, ctor, 0).unwrap();
                let major = c.apply_many(h, &[x, x, y]).unwrap();
                let mut args = vec![x; n as usize - 1];
                args.extend([major, x]);
                let row = c.p.rows.intern(&args);
                let expected = c.apply_many(x, &[y, x]).unwrap();
                assert_eq!(c.eliminate(rec, row, n, 0), (ctor == 3).then_some(expected));
            }
        }
    }
    #[test]
    fn beta_spines_keep_captures_instances_and_original_obligations() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let param = t.level(Univ::Param(11));
        let sort = t.node(Node::Sort(param));
        let lift = t.level(Univ::Succ(param));
        let type_of_sort = t.node(Node::Sort(lift));
        let outer = t.node(Node::Bound(2));
        let saved = t.node(Node::Bound(1));
        let through_let = t.node(Node::Let(prop, saved, outer));
        let second = t.node(Node::Lam(prop, through_let));
        let first = t.node(Node::Lam(prop, second));
        let pi = t.node(Node::Pi(prop, prop));
        let sig = t.node(Node::Pi(prop, pi));
        let mut env = Environment::new();
        let mut def = declaration(sig);
        def.kind = Kind::Definition {
            value: first,
            hints: crate::env::Hints::Abbrev,
        };
        env.insert(def).unwrap();
        let uty = t.node(Node::Pi(prop, type_of_sort));
        let mut poly = declaration(uty);
        poly.name = 2;
        poly.params.push(11);
        poly.kind = Kind::Definition {
            value: t.node(Node::Lam(prop, sort)),
            hints: crate::env::Hints::Abbrev,
        };
        env.insert(poly).unwrap();
        let free = t.node(Node::Lam(prop, outer));
        let capture = t.node(Node::Lam(prop, free));
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let x = c.p.local(domain, 0).unwrap();
        let y = c.p.local(domain, c.p.support[x as usize]).unwrap();
        let f = c.p.term(CONST, 1, 0).unwrap();
        let g = c.read(first, ROOT, &[], 0).unwrap();
        let captured = c.read(capture, ROOT, &[y], 0).unwrap();
        let pair = c.apply_many(captured, &[x, x]).unwrap();
        assert_eq!(c.whnf(pair, 0), Some(y));
        for h in [f, g] {
            let partial = c.apply_many(h, &[x]).unwrap();
            let rest = c.expose(partial, LAM, 0).unwrap();
            let full = c.apply_many(rest, &[y]).unwrap();
            assert_eq!(c.whnf(full, 0), Some(x));
            let bad = c.apply_many(h, &[x, domain]).unwrap();
            assert!(c.equal(bad, x, 0).is_some());
            assert!(c.infer(bad, 0).is_none());
            assert_eq!(c.p.checked[bad as usize], None);
            let extra = c.apply_many(h, &[x, y, y, x]).unwrap();
            let expected = c.apply_many(x, &[y, x]).unwrap();
            assert!(c.equal(extra, expected, 0).is_some());
        }
        let l = c.level_at(one, ROOT, 0).unwrap();
        for level in [0, l] {
            let ls = c.p.rows.intern(&[level]);
            let h = c.p.term(CONST, 2, ls).unwrap();
            let v = c.apply_many(h, &[x]).unwrap();
            let expected = c.p.term(SORT, level, 0).unwrap();
            assert_eq!(c.delta(v, 0), Some(expected));
        }
    }
    #[test]
    fn statement_hits_never_discharge_erased_argument_checks() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let p = t.node(Node::Bound(1));
        let inner = t.node(Node::Pi(prop, p));
        let ty = t.node(Node::Pi(prop, inner));
        let mut env = Environment::new();
        env.insert(declaration(ty)).unwrap();
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let domain = c.read(prop, ROOT, &[], 0).unwrap();
        let proposition = c.p.local(domain, 0).unwrap();
        let proof = c.p.local(proposition, 0).unwrap();
        let f = c.p.term(CONST, 1, 0).unwrap();
        let bad = c.apply_many(f, &[proposition, domain]).unwrap();
        let good = c.apply_many(f, &[proposition, proposition]).unwrap();
        for v in [bad, good] {
            assert_eq!(c.statement(v, 0), Some(proposition));
            assert_eq!(c.p.statements.get(&v), Some(&proposition));
            assert!(c.equal(v, proof, 0).is_some());
            assert_eq!(c.p.checked[v as usize], None);
        }
        assert!(c.check(bad, proposition, 0).is_none());
        assert_eq!(c.p.checked[bad as usize], None);
        assert!(c.check(good, proposition, 0).is_some());
        assert_eq!(c.p.checked[good as usize], Some(proposition));
        assert!(c.infer(bad, 0).is_none());
        c.p.recycle();
        assert!(c.p.statements.is_empty());
    }
    #[test]
    fn projection_reduces_the_receiver_chain_and_preserves_its_obligations() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let mut env = Environment::new();
        let mut family = declaration(ty);
        family.kind = Kind::Inductive {
            params: 0,
            indices: 0,
            ctors: vec![2],
            recursive: false,
            nested: 0,
            all: vec![1],
            result: one,
            index: 0,
            is_impredicative: false,
            is_k: false,
            has_projections: true,
            has_eta: true,
            has_large_elim: true,
        };
        env.insert(family).unwrap();
        let st = t.constant(1, &[]);
        let mut constructor = declaration(t.node(Node::Pi(ty, st)));
        constructor.name = 2;
        constructor.kind = Kind::Constructor {
            induct: 1,
            params: 0,
            fields: 1,
        };
        env.insert(constructor).unwrap();
        let mk = t.constant(2, &[]);
        let mut value = t.app(mk, prop);
        for n in 3..=12 {
            let mut def = declaration(st);
            def.name = n;
            def.kind = Kind::Definition {
                value,
                hints: crate::env::Hints::Regular(n),
            };
            env.insert(def).unwrap();
            value = t.constant(n, &[]);
        }
        let source = t.node(Node::Proj(1, 0, value));
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let x = c.read(source, ROOT, &[], 0).unwrap();
        let expected = c.read(prop, ROOT, &[], 0).unwrap();
        assert_eq!(c.delta(x, 0), Some(expected));
        assert_eq!(c.p.checked[x as usize], None);
        let target = c.read(ty, ROOT, &[], 0).unwrap();
        assert_eq!(c.infer(x, 0), Some(target));
    }
    #[test]
    fn head_reduction_spends_steps_without_spending_recursion_depth() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let ty = t.node(Node::Sort(one));
        let mut env = Environment::new();
        let mut value = prop;
        for n in 1..=180 {
            let mut def = declaration(ty);
            def.name = n;
            def.kind = Kind::Definition {
                value,
                hints: crate::env::Hints::Regular(n),
            };
            env.insert(def).unwrap();
            value = t.constant(n, &[]);
        }
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let x = c.read(value, ROOT, &[], 0).unwrap();
        let expected = c.read(prop, ROOT, &[], 0).unwrap();
        c.p.steps = 32750;
        assert!(c.equal(x, expected, 0).is_none());
        assert!(c.p.exhausted && c.p.declined.is_empty() && c.p.equal.is_empty());
        c.p.exhausted = false;
        c.p.steps = 0;
        assert!(c.equal(x, expected, 0).is_some());
        assert!(!c.p.exhausted && c.p.steps >= 180);
        assert!(c.p.equal.contains(&(x, expected)));
    }
    #[test]
    fn recycling_a_full_batch_keeps_storage_without_reusing_handles() {
        let mut p = Pool::default();
        for i in 0..32_769 {
            let v = p.term(CONST, i, 0).unwrap();
            p.imported.insert((ROOT, i, 0), v);
            p.checked[v as usize] = Some(v);
            p.statements.insert(v, v);
            p.equal.insert((v, 0));
            p.declined.insert((0, v));
        }
        let capacity = p.imported.capacity();
        p.recycle();
        assert_eq!(p.imported.capacity(), capacity);
        assert!(p.imported.is_empty() && p.checked.is_empty() && p.statements.is_empty());
        assert!(p.equal.is_empty() && p.declined.is_empty());
        assert_eq!(p.term(CONST, 32_768, 0), Some(0));
        assert_eq!(p.checked, &[None]);
    }
    #[test]
    fn exhausted_second_delta_cannot_publish_declines() {
        check_second_delta(false);
    }
    #[test]
    fn exhausted_second_delta_cannot_publish_equality() {
        check_second_delta(true);
    }
    fn check_second_delta(same: bool) {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let p = t.constant(1, &[]);
        let q = t.constant(2, &[]);
        let x = t.constant(3, &[]);
        let y = t.constant(4, &[]);
        for n in 1..=4 {
            let mut decl = declaration(prop);
            decl.name = n;
            if n >= 3 {
                decl.kind = Kind::Definition {
                    value: if same || n == 3 { p } else { q },
                    hints: crate::env::Hints::Regular(1),
                };
            }
            env.insert(decl).unwrap();
        }
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let [a, l, r] = [p, x, y].map(|e| c.read(e, ROOT, &[], 0).unwrap());
        assert_eq!(c.delta(l, 0), Some(a));
        assert_eq!(c.equal(a, r, 0).is_some(), same);
        assert_eq!(c.p.equal.contains(&(a, r)), same);
        assert_eq!(c.p.declined.contains(&(a.min(r), a.max(r))), !same);
        let path_key = (l.min(r), l.max(r));
        assert!(!c.p.declined.contains(&path_key));
        assert!(!c.p.equal.contains(&(l, r)));
        // compare_pair, two whnfs, cached left delta. Right delta hits the limit.
        c.p.steps = 32763;
        let result = c.equal(l, r, 0);
        assert!(c.p.exhausted);
        assert!(!c.p.equal.contains(&(l, r)));
        assert_eq!(result, None);
        assert!(!c.p.declined.contains(&path_key));
    }
    #[test]
    fn statement_hits_require_independent_dependent_argument_checks() {
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let p = t.constant(1, &[]);
        let q = t.constant(2, &[]);
        let hp = t.constant(3, &[]);
        let hq = t.constant(4, &[]);
        let f = t.constant(5, &[]);
        let family = t.constant(6, &[]);
        let var0 = t.node(Node::Bound(0));
        let var1 = t.node(Node::Bound(1));
        let tail = t.node(Node::Pi(var0, var1));
        let function_ty = t.node(Node::Pi(prop, tail));
        let family_ty = t.node(Node::Pi(p, prop));
        for (name, ty) in [
            (1, prop),
            (2, prop),
            (3, p),
            (4, q),
            (5, function_ty),
            (6, family_ty),
        ] {
            let mut decl = declaration(ty);
            decl.name = name;
            env.insert(decl).unwrap();
        }
        let partial = t.app(f, p);
        let bad = t.app(partial, hq);
        let good = t.app(partial, hp);
        let invalid_ty = t.app(family, bad);
        let valid_ty = t.app(family, hp);
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        let [pr, h, wrong, b, u, v, head] = [p, hp, hq, bad, invalid_ty, valid_ty, partial]
            .map(|e| c.read(e, ROOT, &[], 0).unwrap());
        let nested = c.apply_many(head, &[wrong]).unwrap();
        assert_ne!(nested, b);
        for term in [b, nested] {
            assert_eq!(c.statement(term, 0), Some(pr));
            assert_eq!(c.equal(term, h, 0), Some(()));
            assert!(c.p.equal.contains(&(term, h)));
        }
        assert_eq!(c.equal(u, v, 0), Some(()));
        assert!(c.p.equal.contains(&(u, v)));
        assert_eq!(c.equal(h, wrong, 0), None);
        assert_eq!(c.run(&declaration(p), Some(bad), true), None);
        c.p.steps = 0;
        c.p.exhausted = false;
        c.p.declined.clear();
        assert_eq!(c.equal(u, v, 0), Some(()));
        assert_eq!(c.run(&declaration(invalid_ty), None, false), None);
        assert_eq!(c.run(&declaration(p), Some(bad), true), None);
        assert_eq!(c.run(&declaration(p), Some(good), true), Some(()));
        for term in [b, nested, u] {
            assert_eq!(c.infer(term, 0), None);
            assert!(c.p.checked[term as usize].is_none());
        }
        assert!(!c.p.exhausted);
    }
    #[test]
    fn numerals_compare_one_constructor_at_a_time_and_preserve_large_predecessors() {
        let mut env = Environment::new();
        let mut t = Terms::new();
        let nat = env.name("Nat");
        let zero = env.name("Nat.zero");
        let succ = env.name("Nat.succ");
        let ty = t.constant(nat, &[]);
        let z = t.constant(zero, &[]);
        let s = t.constant(succ, &[]);
        let level = t.level(Univ::Succ(0));
        let mut owner = declaration(t.node(Node::Sort(level)));
        owner.name = nat;
        owner.kind = Kind::Inductive {
            params: 0,
            indices: 0,
            ctors: vec![zero, succ],
            recursive: true,
            nested: 0,
            all: vec![nat],
            result: level,
            index: 0,
            is_impredicative: false,
            is_k: false,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
        };
        env.insert(owner).unwrap();
        for (name, fields) in [(zero, 0), (succ, 1)] {
            let mut d = declaration(if fields == 0 {
                ty
            } else {
                t.node(Node::Pi(ty, ty))
            });
            d.name = name;
            d.kind = Kind::Constructor {
                induct: nat,
                params: 0,
                fields,
            };
            env.insert(d).unwrap();
        }
        let one = t.app(s, z);
        let two = t.app(s, one);
        let wide = num_bigint::BigUint::from(1u32) << 128usize;
        let [a, b, c, p, q] = [0u32.into(), 1u32.into(), 2u32.into(), &wide - 1u32, wide]
            .map(|n| t.node(Node::Nat(std::sync::Arc::new(n))));
        let wide_succ = t.app(s, p);
        let mut core = Core {
            t: &t,
            env: &env,
            nat_max_size: 24,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        core.p.row(Row::new());
        core.p.level(Univ::Zero);
        let [z, one, two, a, b, c, p, q, w] =
            [z, one, two, a, b, c, p, q, wide_succ].map(|e| core.read(e, ROOT, &[], 0).unwrap());
        for (x, y) in [(z, a), (b, one), (two, c), (q, w), (w, q)] {
            assert_eq!(core.equal(x, y, 0), Some(()));
            assert_eq!(core.infer(x, 0).unwrap(), core.infer(y, 0).unwrap());
        }
        for (x, y) in [(a, one), (b, two), (c, one), (p, w), (w, p)] {
            assert_eq!(core.equal(x, y, 0), None);
        }
        assert!(!core.p.exhausted);
    }
    #[test]
    fn proposition_query_never_certifies_an_unsorted_pi_domain() {
        let mut t = Terms::new();
        let prop = t.node(Node::Sort(0));
        let p = t.constant(1, &[]);
        let h = t.constant(2, &[]);
        let mut env = Environment::new();
        env.insert(declaration(prop)).unwrap();
        let mut witness = declaration(p);
        witness.name = 2;
        env.insert(witness).unwrap();
        let bad = t.node(Node::Pi(h, p));
        let good = t.node(Node::Pi(prop, p));
        let var = t.node(Node::Bound(0));
        let dependent = t.node(Node::Pi(prop, var));
        let data = t.node(Node::Pi(prop, prop));
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        c.p.row(Row::new());
        c.p.level(Univ::Zero);
        for e in [bad, good, dependent, data] {
            let v = c.read(e, ROOT, &[], 0).unwrap();
            assert_eq!(c.proposition(v, 0).is_some(), e != data);
            assert!(c.p.checked[v as usize].is_none());
            assert_eq!(c.infer(v, 0).is_some(), e != bad);
            assert!(!c.p.exhausted);
        }
    }
    #[test]
    fn raw_dependent_pi_probes_cannot_certify_domains_or_bodies() {
        // K : Prop → Type is constantly Prop. K Prop reduces to Prop but is ill typed.
        // f, g : (A : Prop) → (X : K A) → X. Probe f Prop and g Prop first.
        let mut t = Terms::new();
        let mut env = Environment::new();
        let prop = t.node(Node::Sort(0));
        let one = t.level(Univ::Succ(0));
        let type0 = t.node(Node::Sort(one));
        let var = t.node(Node::Bound(0));
        let p = t.constant(1, &[]);
        let k = t.constant(2, &[]);
        let f = t.constant(3, &[]);
        let g = t.constant(4, &[]);
        let h = t.constant(5, &[]);
        let ka = t.app(k, var);
        let dep = t.node(Node::Pi(ka, var));
        let ty = t.node(Node::Pi(prop, dep));
        let other = t.node(Node::Pi(prop, p));
        let k_ty = t.node(Node::Pi(prop, type0));
        let k_val = t.node(Node::Lam(prop, prop));
        for (name, sig) in [(1, prop), (2, k_ty), (3, ty), (4, ty), (5, other)] {
            let mut decl = declaration(sig);
            decl.name = name;
            if name == 2 {
                decl.kind = Kind::Definition {
                    value: k_val,
                    hints: crate::env::Hints::Regular(1),
                };
            }
            env.insert(decl).unwrap();
        }
        let raw = t.app(k, prop);
        let bad_ty = t.node(Node::Pi(raw, var));
        let bad_lam = t.node(Node::Lam(raw, var));
        let identity = t.node(Node::Pi(prop, prop));
        let bad = t.app(f, prop);
        let bad2 = t.app(g, prop);
        let good = t.app(f, p);
        let good2 = t.app(g, p);
        let mut c = Core {
            t: &t,
            env: &env,
            nat_max_size: 8,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        assert_eq!(c.run(&declaration(k_ty), Some(k_val), false), Some(()));
        assert_eq!(c.run(&declaration(ty), None, false), Some(()));
        let [l, r, d, pi, a, b, other_proof] =
            [bad, bad2, raw, bad_ty, good, good2, h].map(|e| c.read(e, ROOT, &[], 0).unwrap());
        assert_eq!(c.equal(l, r, 0), Some(()));
        assert_eq!(c.p.statements.get(&l), Some(&pi));
        assert!(c.p.equal.contains(&(l, r)));
        let atom = c.p.local(d, 0).unwrap();
        assert_eq!(c.p.checked[atom as usize], Some(d));
        assert!(c.p.checked[pi as usize].is_none());
        assert!(c.p.checked[d as usize].is_none());
        assert!(!c.p.exhausted);
        c.p.declined.clear();
        c.p.steps = 0;
        assert_eq!(c.equal(l, r, 0), Some(()));
        assert_eq!(c.run(&declaration(bad_ty), None, false), None);
        assert_eq!(c.run(&declaration(identity), Some(bad_lam), false), None);
        for v in [l, r, d, pi] {
            assert_eq!(c.infer(v, 0), None);
            assert!(c.p.checked[v as usize].is_none());
        }
        assert_eq!(c.equal(a, b, 0), Some(()));
        assert_eq!(c.equal(a, other_proof, 0), None);
        assert!(c.infer(a, 0).is_some());
        assert!(!c.p.exhausted);
    }
    #[test]
    fn frozen_offsets_preserve_boundaries_and_eliminator_fields() {
        let mut env = Environment::new();
        let mut t = Terms::new();
        let nat = env.name("Nat");
        let zero = env.name("Nat.zero");
        let succ = env.name("Nat.succ");
        let ty = t.constant(nat, &[]);

        let level = t.level(Univ::Succ(0));
        let mut owner = declaration(t.node(Node::Sort(level)));
        owner.name = nat;
        owner.kind = Kind::Inductive {
            params: 0,
            indices: 0,
            ctors: vec![zero, succ],
            recursive: true,
            nested: 0,
            all: vec![nat],
            result: level,
            index: 0,
            is_impredicative: false,
            is_k: false,
            has_projections: false,
            has_eta: false,
            has_large_elim: true,
        };
        env.insert(owner).unwrap();
        for (name, fields) in [(zero, 0), (succ, 1)] {
            let mut d = declaration(if fields == 0 {
                ty
            } else {
                t.node(Node::Pi(ty, ty))
            });
            d.name = name;
            d.kind = Kind::Constructor {
                induct: nat,
                params: 0,
                fields,
            };
            env.insert(d).unwrap();
        }
        let prop = t.node(Node::Sort(0));
        let mut invalid = declaration(t.node(Node::Pi(prop, ty)));
        invalid.name = succ;
        invalid.kind = Kind::Constructor {
            induct: nat,
            params: 0,
            fields: 1,
        };
        assert!(
            crate::builtins::validate(&mut t, &env, &crate::synthetic::Context::LIVE, &invalid)
                .is_err()
        );
        let mut pred = declaration(t.node(Node::Pi(ty, ty)));
        let name = env.name("selector");
        pred.name = name;
        let v = t.node(Node::Bound(0));
        let rhs = t.node(Node::Lam(ty, v));
        let z = t.constant(zero, &[]);
        pred.kind = Kind::Recursor {
            params: 0,
            indices: 0,
            motives: 0,
            minors: 0,
            rules: vec![
                crate::env::Rule {
                    ctor: zero,
                    nfields: 0,
                    rhs: z,
                },
                crate::env::Rule {
                    ctor: succ,
                    nfields: 1,
                    rhs,
                },
            ],
            k: false,
            induct: nat,
        };
        env.insert(pred).unwrap();
        let [a, b, c, mask, over, wide, max, carry] = [
            0u128,
            1,
            2,
            MASK as u128,
            MASK as u128 + 1,
            1u128 << 32,
            u64::MAX as u128,
            1u128 << 64,
        ]
        .map(|n| t.node(Node::Nat(std::sync::Arc::new(num_bigint::BigUint::from(n)))));
        let mut core = Core {
            t: &t,
            env: &env,
            nat_max_size: 16,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        core.p.row(Row::new());
        core.p.level(Univ::Zero);
        let [v0, v1, v2, vmax] = [a, b, c, max].map(|e| core.read(e, ROOT, &[], 0).unwrap());
        let zero_head = core.p.term(CONST, zero, 0).unwrap();
        let rec = core.p.term(CONST, name, 0).unwrap();
        assert_eq!(core.nat_constructor(MASK, mask, 0), Some(zero_head));
        assert_eq!(core.nat_constructor(MASK, over, 0), None);
        assert_eq!(core.p.term(NAT, MASK + 1, over), None);
        let high = core.nat_constructor(0, wide, 0).unwrap();
        assert_ne!(high, zero_head);
        for (x, y) in [
            (core.p.term(NAT, 1, b).unwrap(), v0),
            (core.p.term(NAT, 2, c).unwrap(), v0),
            (core.p.term(NAT, 1, c).unwrap(), v1),
            (core.p.term(NAT, 1, carry).unwrap(), vmax),
        ] {
            assert_eq!(core.equal(x, y, 0), Some(()));
            assert_eq!(core.equal(y, x, 0), Some(()));
        }
        let off1 = core.p.term(NAT, 1, c).unwrap();
        assert_eq!(core.equal(off1, v2, 0), None);
        assert_eq!(core.equal(vmax, off1, 0), None);
        assert_eq!(core.equal(off1, vmax, 0), None);
        let mut n = v2;
        for expect in [v1, v0, v0] {
            let row = core.p.rows.intern(&[n]);
            let r = core.eliminate(rec, row, name, 0).unwrap();
            n = core.whnf(r, 0).unwrap();
            assert_eq!(core.equal(n, expect, 0), Some(()));
        }
        assert_eq!(n, zero_head);
        assert!(!core.p.exhausted);
        core.p.recycle();
        core.p.level(Univ::Zero);
        core.p.row(Row::new());
        core.nat_max_size = 8;
        assert!(core.read(max, ROOT, &[], 0).is_some());
        assert_eq!(core.read(carry, ROOT, &[], 0), None);
    }
    #[test]
    fn offset_comparison_matches_natural_subtraction() {
        use num_bigint::BigUint;
        let mut t = Terms::new();
        let env = Environment::new();
        let mut inputs = Vec::new();
        let mut bases = vec![BigUint::from(0u32), BigUint::from(1u32)];
        for n in [28, 32, 63, 64, 65, 127, 128, 192, 257] {
            let v = BigUint::from(1u32) << n as usize;
            bases.extend([&v - 1u32, v]);
        }
        for value in bases {
            for off in [0u32, 1, 7, MASK] {
                let raw = &value + off;
                let source = t.node(Node::Nat(std::sync::Arc::new(raw)));
                inputs.push((off, source, value.clone()));
            }
        }
        let c = Core {
            t: &t,
            env: &env,
            nat_max_size: 40,
            context: &crate::synthetic::Context::LIVE,
            p: Pool::default(),
        };
        for (a, b, x) in &inputs {
            for (u, v, y) in &inputs {
                assert_eq!(c.same_numeral(*a, *b, *u, *v), x == y);
            }
        }
    }
    #[test]
    fn major_reconstruction_observes_parameters_dependent_fields_and_flags() {
        // S (A : Prop) with fields (B : Prop) and (b : B).
        for (eta, recursive) in [(true, false), (false, false), (false, true)] {
            let mut t = Terms::new();
            let prop = t.node(Node::Sort(0));
            let one = t.level(Univ::Succ(0));
            let ty = t.node(Node::Sort(one));
            let mut env = Environment::new();
            let mut family = declaration(t.node(Node::Pi(prop, ty)));
            family.kind = Kind::Inductive {
                params: 1,
                indices: 0,
                ctors: vec![2],
                recursive,
                nested: 0,
                all: vec![1],
                result: one,
                index: 0,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: eta,
                has_large_elim: true,
            };
            env.insert(family).unwrap();
            let st = t.constant(1, &[]);
            let [v0, v1, v2] = [0, 1, 2].map(|i| t.node(Node::Bound(i)));
            let mut sig = t.app(st, v2);
            for dom in [v0, prop, prop] {
                sig = t.node(Node::Pi(dom, sig));
            }
            let mut mk = declaration(sig);
            mk.name = 2;
            mk.kind = Kind::Constructor {
                induct: 1,
                params: 1,
                fields: 2,
            };
            env.insert(mk).unwrap();
            // Exercise the internal eliminator with a selector rule returning B.
            let major = t.app(st, v0);
            let sel = t.node(Node::Pi(major, prop));
            let mut rec = declaration(t.node(Node::Pi(prop, sel)));
            let mut rhs = v1;
            for dom in [v0, prop, prop] {
                rhs = t.node(Node::Lam(dom, rhs));
            }
            rec.name = 3;
            rec.kind = Kind::Recursor {
                params: 1,
                indices: 0,
                motives: 0,
                minors: 0,
                rules: vec![crate::env::Rule {
                    ctor: 2,
                    nfields: 2,
                    rhs,
                }],
                k: false,
                induct: 1,
            };
            env.insert(rec).unwrap();
            let mut c = Core {
                t: &t,
                env: &env,
                nat_max_size: 8,
                context: &crate::synthetic::Context::LIVE,
                p: Pool::default(),
            };
            c.p.row(Row::new());
            c.p.level(Univ::Zero);
            let sort = c.read(prop, ROOT, &[], 0).unwrap();
            let p = c.p.local(sort, 0).unwrap();
            let q = c.p.local(sort, c.p.support[p as usize]).unwrap();
            let head = c.read(st, ROOT, &[], 0).unwrap();
            let sp = c.apply_many(head, &[p]).unwrap();
            let v = c.p.local(sp, 0).unwrap();
            let [fst, snd] = [0, 1].map(|i| {
                let key = c.p.rows.intern(&[1, i]);
                c.p.term(PROJ, v, key).unwrap()
            });
            let ctor = c.p.term(CONST, 2, 0).unwrap();
            let expanded = c.apply_many(ctor, &[p, fst, snd]).unwrap();
            assert_eq!(c.reconstruct(v, 1, 0), eta.then_some(expanded));
            let rec = c.p.term(CONST, 3, 0).unwrap();
            let row = c.p.rows.intern(&[p, v]);
            let result = c.eliminate(rec, row, 3, 0).and_then(|r| c.whnf(r, 0));
            assert_eq!(result, eta.then_some(fst));
            let wrong = c.apply_many(ctor, &[q, fst, snd]).unwrap();
            let invalid = c.apply_many(ctor, &[p, fst, sort]).unwrap();
            let partial = c.apply_many(ctor, &[p, fst]).unwrap();
            for other in [wrong, invalid, partial] {
                assert_eq!(c.equal(v, other, 0), None);
                assert_eq!(c.equal(other, v, 0), None);
            }
            let row = c.p.rows.intern(&[q, v]);
            assert_eq!(c.eliminate(rec, row, 3, 0), None);
            assert_eq!(c.infer(invalid, 0), None);
            assert!(!c.p.exhausted);
        }
    }

    #[test]
    fn proof_only_structure_eta_uses_the_flag_at_a_variable_major() {
        for eta in [true, false] {
            let mut t = Terms::new();
            let prop = t.node(Node::Sort(0));
            let st = t.constant(1, &[]);
            let mut env = Environment::new();
            let mut family = declaration(prop);
            family.kind = Kind::Inductive {
                params: 0,
                indices: 0,
                ctors: vec![2],
                recursive: false,
                nested: 0,
                all: vec![1],
                result: 0,
                index: 0,
                is_impredicative: false,
                is_k: false,
                has_projections: true,
                has_eta: eta,
                has_large_elim: eta,
            };
            env.insert(family).unwrap();
            let mut mk = declaration(st);
            mk.name = 2;
            mk.kind = Kind::Constructor {
                induct: 1,
                params: 0,
                fields: 0,
            };
            env.insert(mk).unwrap();
            let mut rec = declaration(t.node(Node::Pi(st, prop)));
            rec.name = 3;
            rec.kind = Kind::Recursor {
                params: 0,
                indices: 0,
                motives: 0,
                minors: 0,
                rules: vec![crate::env::Rule {
                    ctor: 2,
                    nfields: 0,
                    rhs: st,
                }],
                k: false,
                induct: 1,
            };
            env.insert(rec).unwrap();
            let mut c = Core {
                t: &t,
                env: &env,
                nat_max_size: 8,
                context: &crate::synthetic::Context::LIVE,
                p: Pool::default(),
            };
            c.p.row(Row::new());
            c.p.level(Univ::Zero);
            let s = c.read(st, ROOT, &[], 0).unwrap();
            let v = c.p.local(s, 0).unwrap();
            let ctor = c.p.term(CONST, 2, 0).unwrap();
            let rec = c.p.term(CONST, 3, 0).unwrap();
            let row = c.p.rows.intern(&[v]);
            assert_eq!(c.reconstruct(v, 1, 0), eta.then_some(ctor));
            assert_eq!(c.eliminate(rec, row, 3, 0), eta.then_some(s));
            assert!(!c.p.exhausted);
        }
    }
}
