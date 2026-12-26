//! Independent export checker. Unrecognized obligations return the whole job
//! to the ordinary checker without publishing a result or changing its store.
use crate::{
    env::{Decl, Environment},
    term::{Expr, NodeView, Terms, Univ},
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
const BOUND: u32 = 0;
const SORT: u32 = 1;
const CONST: u32 = 2;
const APP: u32 = 3;
const PI: u32 = 4;
const LAM: u32 = 5;
const LOCAL: u32 = 6;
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

#[derive(Default)]
struct Pool {
    terms: Vec<Term>,
    ids: FxHashMap<Term, Id>,
    loose: Vec<u32>,
    checked: Vec<Option<Id>>,
    rows: Vec<Row>,
    row_ids: FxHashMap<Row, Id>,
    levels: Vec<Univ>,
    level_ids: FxHashMap<Univ, Id>,
    imported: FxHashMap<(Id, Expr), Id>,
    opened: FxHashMap<(Id, Id, u32), Id>,
    fresh: u32,
    steps: u32,
}

impl Pool {
    fn tick(&mut self, depth: u32) -> Option<()> {
        self.steps += 1;
        (depth < 128 && self.steps < 32768).then_some(())
    }
    fn row(&mut self, r: Row) -> Id {
        if let Some(&v) = self.row_ids.get(&r) {
            return v;
        }
        let v = self.rows.len() as Id;
        self.row_ids.insert(r.clone(), v);
        self.rows.push(r);
        v
    }
    fn level(&mut self, u: Univ) -> Id {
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
        if let Some(&v) = self.ids.get(&t) {
            return Some(v);
        }
        let loose = match k {
            BOUND => a + 1,
            PI | LAM => self.loose[a as usize].max(self.loose[b as usize].saturating_sub(1)),
            APP => self.rows[b as usize]
                .iter()
                .fold(self.loose[a as usize], |n, &x| {
                    n.max(self.loose[x as usize])
                }),
            _ => 0,
        };
        let v = self.terms.len() as Id;
        self.terms.push(t);
        self.ids.insert(t, v);
        self.loose.push(loose);
        self.checked.push(None);
        Some(v)
    }
    fn local(&mut self, ty: Id) -> Option<Id> {
        self.fresh += 1;
        self.term(LOCAL, self.fresh, ty)
    }
    // Substituends are closed over typed local handles. No lifting is needed.
    fn open(&mut self, v: Id, x: Id, n: u32, d: u32) -> Option<Id> {
        if self.loose[v as usize] <= n {
            return Some(v);
        }
        self.tick(d)?;
        if let Some(&w) = self.opened.get(&(v, x, n)) {
            return Some(w);
        }
        let (k, a, b) = self.terms[v as usize].parts();
        let w = match k {
            BOUND if a == n => x,
            BOUND => self.term(BOUND, a - 1, 0)?,
            APP => {
                let h = self.open(a, x, n, d + 1)?;
                let mut row = self.rows[b as usize].clone();
                for y in &mut row {
                    *y = self.open(*y, x, n, d + 1)?
                }
                let r = self.row(row);
                self.term(APP, h, r)?
            }
            PI | LAM => {
                let dom = self.open(a, x, n, d + 1)?;
                let body = self.open(b, x, n + 1, d + 1)?;
                self.term(k, dom, body)?
            }
            _ => return None,
        };
        self.opened.insert((v, x, n), w);
        Some(w)
    }
}

struct Core<'a> {
    t: &'a Terms,
    env: &'a Environment,
    p: Pool,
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
    // Instance zero belongs only to the job. Other instances are offset
    // constant handles, which include both the name and actual universes.
    fn read(&mut self, e: Expr, inst: Id, params: &[Id], args: &[Id], d: u32) -> Option<Id> {
        self.p.tick(d)?;
        if let Some(&v) = self.p.imported.get(&(inst, e)) {
            return Some(v);
        }
        let node = self.t.try_view_node(e)?;
        let (k, a, b) = match node {
            NodeView::Bound(i) => (BOUND, i, 0),
            NodeView::Sort(l) => (SORT, self.universe(l, params, args, d + 1)?, 0),
            NodeView::Const(n, _) => {
                let decl = self.env.get_opt(n)?;
                let ls = self.t.const_universe_args(e);
                if decl.unsafe_ || decl.partial || ls.len() != decl.params.len() {
                    return None;
                }
                let mut row = Row::new();
                for l in ls {
                    row.push(self.universe(l, params, args, d + 1)?)
                }
                (CONST, n, self.p.row(row))
            }
            NodeView::App(mut f, a) => {
                let mut r = Row::new();
                r.push(a);
                while let NodeView::App(g, x) = self.t.try_view_node(f)? {
                    if r.len() >= 256 {
                        return None;
                    }
                    r.push(x);
                    f = g;
                }
                r.reverse();
                let h = self.read(f, inst, params, args, d + 1)?;
                for x in &mut r {
                    *x = self.read(*x, inst, params, args, d + 1)?
                }
                (APP, h, self.p.row(r))
            }
            NodeView::Pi(a, b) | NodeView::Lam(a, b) => {
                let k = if matches!(node, NodeView::Pi(..)) {
                    PI
                } else {
                    LAM
                };
                (
                    k,
                    self.read(a, inst, params, args, d + 1)?,
                    self.read(b, inst, params, args, d + 1)?,
                )
            }
            _ => return None,
        };
        let v = self.p.term(k, a, b)?;
        self.p.imported.insert((inst, e), v);
        Some(v)
    }
    fn sort(&mut self, v: Id, d: u32) -> Option<Id> {
        let ty = self.infer(v, d + 1)?;
        let (k, l, _) = self.p.terms[ty as usize].parts();
        (k == SORT).then_some(l)
    }
    fn check(&mut self, v: Id, t: Id, d: u32) -> Option<()> {
        self.p.tick(d)?;
        if let Some(ty) = self.p.checked[v as usize] {
            return (ty == t).then_some(());
        }
        let (k, a, b) = self.p.terms[v as usize].parts();
        if k == LAM {
            let (pk, dom, body) = self.p.terms[t as usize].parts();
            if pk != PI || a != dom {
                return None;
            }
            self.sort(a, d + 1)?;
            let x = self.p.local(a)?;
            let val = self.p.open(b, x, 0, d + 1)?;
            let expected = self.p.open(body, x, 0, d + 1)?;
            self.check(val, expected, d + 1)?;
            self.p.checked[v as usize] = Some(t);
            Some(())
        } else {
            (self.infer(v, d + 1)? == t).then_some(())
        }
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
                let args = self.p.rows[b as usize].clone();
                self.read(decl.ty, v + 1, &decl.params, &args, d + 1)?
            }
            LOCAL => b,
            PI => {
                let dl = self.sort(a, d + 1)?;
                let x = self.p.local(a)?;
                let body = self.p.open(b, x, 0, d + 1)?;
                let bl = self.sort(body, d + 1)?;
                let level = if bl == 0 || dl == 0 || dl == bl {
                    bl
                } else {
                    self.p.level(Univ::IMax(dl, bl))
                };
                self.p.term(SORT, level, 0)?
            }
            APP => {
                let mut ty = self.infer(a, d + 1)?;
                for i in 0..self.p.rows[b as usize].len() {
                    let arg = self.p.rows[b as usize][i];
                    let (pk, dom, body) = self.p.terms[ty as usize].parts();
                    if pk != PI {
                        return None;
                    }
                    self.check(arg, dom, d + 1)?;
                    ty = self.p.open(body, arg, 0, d + 1)?;
                }
                ty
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
        let args: Row = decl
            .params
            .iter()
            .map(|&n| self.p.level(Univ::Param(n)))
            .collect();
        let ty = self.read(decl.ty, 0, &decl.params, &args, 0)?;
        let level = self.sort(ty, 0)?;
        if theorem && level != 0 {
            return None;
        }
        if let Some(e) = value {
            let v = self.read(e, 0, &decl.params, &args, 0)?;
            self.check(v, ty, 0)?;
        }
        Some(())
    }
}

pub(crate) fn accepts(
    t: &Terms,
    env: &Environment,
    decl: &Decl,
    value: Option<Expr>,
    theorem: bool,
) -> bool {
    let mut c = Core {
        t,
        env,
        p: Pool::default(),
    };
    let ok = c.run(decl, value, theorem).is_some();
    let (n, w) = if ok { (&DONE, &KEPT) } else { (&REPLAY, &LOST) };
    n.fetch_add(1, Relaxed);
    w.fetch_add(c.p.steps.into(), Relaxed);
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
            assert_eq!(accepts(&t, &env, &declaration(ty), Some(body), true), ok);
        }
        assert!(!accepts(&t, &env, &declaration(prop), Some(q), true));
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
        assert!(accepts(&t, &env, &declaration(ty), Some(good), false));
        assert!(!accepts(&t, &env, &declaration(ty), Some(bad), false));
        assert!(!accepts(&t, &env, &declaration(ty), Some(good), true));
    }
}
