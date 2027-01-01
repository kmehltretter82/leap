//! Lean's `Meta/Match/Rewrite`: rewriting an `if` by its condition (`rwIfWith`) and a matcher application by the
//! congruence equation of one alternative (`rwMatcher`), with proofs. Functional induction uses them on the goals
//! of the cases it splits into.
use super::super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use crate::meta::{MKind, R};
use crate::name::Name;

/// A rewrite of `e`: the new expression and the proof `e = expr`, `None` when nothing changed or the change is
/// definitional (Lean's `Simp.Result`).
pub struct Rewrite {
    pub expr: Expr,
    pub proof: Option<Expr>,
}

impl<C: Core> Elab<C> {
    /// Lean's `rwIfWith`: `ite c t f` (`dite`, `cond`) rewritten to the branch the hypothesis `hc` selects.
    pub(in crate::elab) fn rw_if_with(&mut self, hc: Expr, e: Expr) -> R<Rewrite> {
        let (f, args) = self.m.st_ref().app_args(e);
        let Some(E::Const(n, us)) = Some(self.m.st_ref().get(f)) else { return Ok(Rewrite { expr: e, proof: None }) };
        let us: Vec<crate::level::Level> = self.m.st_ref().lv.list_get(us).to_vec();
        let name = self.m.st_ref().names.display(n);
        let hct = self.m.infer(hc)?;
        match name.as_str() {
            "ite" | "dite" if args.len() == 5 => {
                let (alpha, c, h, t, fe) = (args[0], args[1], args[2], args[3], args[4]);
                let dep = name == "dite";
                if self.m.is_def_eq(c, hct)? {
                    let expr = if dep { self.m.st().beta(t, &[hc]) } else { t };
                    let thm = if dep { "dite_eq_left" } else { "ite_eq_left" };
                    let proof = self.mk_const_app(thm, &us, &[c, h, hc, alpha, t, fe]);
                    return Ok(Rewrite { expr, proof: Some(proof) });
                }
                let not_c = self.mk_const_app("Not", &[], &[c]);
                if self.m.is_def_eq(not_c, hct)? {
                    let expr = if dep { self.m.st().beta(fe, &[hc]) } else { fe };
                    let thm = if dep { "dite_eq_right" } else { "ite_eq_right" };
                    let proof = self.mk_const_app(thm, &us, &[c, h, hc, alpha, t, fe]);
                    return Ok(Rewrite { expr, proof: Some(proof) });
                }
            }
            "cond" if args.len() == 4 => {
                let (alpha, c, t, fe) = (args[0], args[1], args[2], args[3]);
                for (lit, thm, branch) in [("Bool.true", "Bool.cond_pos", t), ("Bool.false", "Bool.cond_neg", fe)] {
                    let b = self.mk_const_app(lit, &[], &[]);
                    let eq = self.mk_eq(c, b)?;
                    if self.m.is_def_eq(hct, eq)? {
                        let proof = self.mk_const_app(thm, &us, &[alpha, c, t, fe, hc]);
                        return Ok(Rewrite { expr: branch, proof: Some(proof) });
                    }
                }
            }
            _ => {}
        }
        Ok(Rewrite { expr: e, proof: None })
    }

    /// Lean's `rwMatcher`: the matcher application `e`, its discriminants substituted for alternative `alt_idx`'s
    /// patterns, rewritten to that alternative by its congruence equation, the equation's hypotheses discharged by
    /// assumption or reflexivity; `PSigma.casesOn` and `PSum.casesOn` reduced. Unchanged when it does not apply.
    pub(in crate::elab) fn rw_matcher(&mut self, alt_idx: usize, e: Expr) -> R<Rewrite> {
        let head = self.m.st_ref().const_name(self.m.st_ref().app_fn(e)).map(|n| self.m.st_ref().names.display(n));
        if matches!(head.as_deref(), Some("PSum.casesOn" | "PSigma.casesOn")) {
            let mut e = e;
            loop {
                if let Some(r) = self.m.reduce_rec_matcher(e)? {
                    e = self.m.st().head_beta(r);
                    continue;
                }
                let e2 = self.m.st().head_beta(e);
                if e2 == e {
                    break;
                }
                e = e2;
            }
            return Ok(Rewrite { expr: e, proof: None });
        }
        let Some(ma) = self.match_matcher_app(e, false) else { return Ok(Rewrite { expr: e, proof: None }) };
        let eqns = self.match_congr_eqns(ma.matcher_name)?;
        let Some(&thm) = eqns.get(alt_idx) else { return Ok(Rewrite { expr: e, proof: None }) };
        let s = self.m.save();
        match self.rw_matcher_core(thm, &ma, e) {
            Ok(Some(r)) => Ok(r),
            // `try … catch`: resource limits and interrupts are not caught.
            Err(ex) if ex.is_runtime() => Err(ex),
            _ => {
                self.m.restore(s);
                Ok(Rewrite { expr: e, proof: None })
            }
        }
    }

    fn rw_matcher_core(&mut self, thm: crate::name::Name, ma: &super::matcher_app::MatcherApp, e: Expr) -> R<Option<Rewrite>> {
        let (_, args) = self.m.st_ref().app_args(e);
        let c = self.m.st().cnst(thm, &ma.matcher_levels);
        let eq_proof = self.m.st().apps(c, &args);
        // `forallMetaTelescope`.
        let mut ty = self.m.infer(eq_proof)?;
        let mut hyps = Vec::new();
        loop {
            let t = self.m.whnf_forall(ty)?;
            let E::Pi(_, _, d, b) = self.m.st_ref().get(t) else { break };
            let mv = self.m.new_mvar(d, MKind::Natural);
            hyps.push(mv);
            ty = self.m.st().instantiate1(b, mv);
        }
        let proof = self.m.st().apps(eq_proof, &hyps);
        let heq = self.m.n("HEq");
        let (f, targs) = self.m.st_ref().app_args(ty);
        let (is_heq, lhs, rhs) = match self.m.st_ref().const_name(f) {
            Some(n) if n == heq && targs.len() == 4 => (true, targs[1], targs[3]),
            _ => match self.match_eq(ty)? {
                Some((_, l, r)) => (false, l, r),
                None => return Ok(None),
            },
        };
        if !self.m.is_def_eq(e, lhs)? {
            return Ok(None);
        }
        for &h in &hyps {
            let id = self.mvar_id(h);
            if self.m.is_assigned(id) {
                continue;
            }
            // `h.getType`: the declared type, its metavariables not instantiated, classifies the hypothesis.
            let ht = self.m.mdecl(id).ty;
            let ok = if self.is_eqn_thm_hypothesis(ht)? {
                self.assumption_for(id)?
            } else if {
                // `hType.isEq`: the application itself, not reduced.
                let (f, args) = self.m.st_ref().app_args(ht);
                args.len() == 3 && self.m.st_ref().is_const_of(f, self.m.k().eq)
            } || self.m.st_ref().const_name(self.m.st_ref().app_fn(ht)) == Some(heq) {
                self.assumption_for(id)? || self.refl_for(id, ht)?
            } else {
                true
            };
            if !ok {
                return Ok(None);
            }
        }
        if hyps.iter().any(|&h| !self.m.is_assigned(self.mvar_id(h))) {
            return Ok(None);
        }
        let rhs = self.m.instantiate_mvars(rhs);
        let proof = self.m.instantiate_mvars(proof);
        let proof = if is_heq {
            let proof_type = self.m.infer(proof)?;
            let (head, args) = self.m.st_ref().app_args(proof_type);
            let [alpha, lhs, beta, rhs] = *args.as_slice() else { return Ok(None) };
            // `mkEqOfHEq` requires the types on both sides to be definitionally equal.
            if self.m.st_ref().const_name(head) != Some(heq) || !self.m.is_def_eq(alpha, beta)? {
                return Ok(None);
            }
            let u = self.m.get_level(alpha)?;
            self.mk_const_app("eq_of_heq", &[u], &[alpha, lhs, rhs, proof])
        } else {
            proof
        };
        Ok(Some(Rewrite { expr: rhs, proof: Some(proof) }))
    }

    /// Lean's `Simp.isEqnThmHypothesis`: `∀ xs, eqs → False`, every binder an equation or depended on.
    pub(in crate::elab) fn is_eqn_thm_hypothesis(&mut self, t: Expr) -> R<bool> {
        if !matches!(self.m.st_ref().get(t), E::Pi(..)) {
            return Ok(false);
        }
        let heq = self.m.n("HEq");
        let fls = self.m.n("False");
        let mut x = t;
        loop {
            match self.m.st_ref().get(x) {
                E::Pi(_, _, d, b) => {
                    // `d.isEq || d.isHEq`: the application itself, not reduced.
                    let (f, args) = self.m.st_ref().app_args(d);
                    let is_eq = (args.len() == 3 && self.m.st_ref().is_const_of(f, self.m.k().eq))
                        || (args.len() == 4 && self.m.st_ref().is_const_of(f, heq));
                    if !(is_eq || self.m.st_ref().has_loose_bvar(b, 0)) {
                        return Ok(false);
                    }
                    x = b;
                }
                // `Expr.isFalse`: the annotations cleaned up.
                _ => { let x = self.cleanup_annotations(x); return Ok(self.m.st_ref().const_name(x) == Some(fls)) }
            }
        }
    }

    /// `MVarId.assumption`, as `<|>` uses it: whether it closed `g`.
    fn assumption_for(&mut self, g: u32) -> R<bool> {
        match self.assumption(g) {
            Ok(()) => Ok(true),
            Err(ex) if ex.is_runtime() => Err(ex),
            Err(_) => Ok(false),
        }
    }

    /// `MVarId.refl` for an `Eq` goal (its sides compared directly) and `MVarId.hrefl` (`apply HEq.refl`, leaving no
    /// goals) for an `HEq` goal.
    fn refl_for(&mut self, g: u32, t: Expr) -> R<bool> {
        let (f, args) = self.m.st_ref().app_args(t);
        if args.len() == 4 && self.m.st_ref().const_name(f) == Some(self.m.n("HEq")) {
            return Ok(self.try_congr_const(g, "HEq.refl", |goals| goals.is_empty())?.is_some());
        }
        // `MVarId.refl`'s `getType'`: the target instantiated.
        let t = self.m.instantiate_mvars(t);
        let Some((alpha, a, b)) = self.match_eq(t)? else { return Ok(false) };
        if !self.m.is_def_eq(a, b)? {
            return Ok(false);
        }
        let u = self.m.get_level(alpha)?;
        let p = self.mk_const_app("Eq.refl", &[u], &[alpha, a]);
        self.m.assign(g, p);
        Ok(true)
    }
}
