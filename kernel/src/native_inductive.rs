// Lean 4.33 and 4.34 use an inductive Decidable. In this encoding the
// comparison is scrutinized before the decision constructor is created.
// Check that computation on open arguments and both literal reductions
// of each eliminator, on the same native-disabled engine as the operation.
#[derive(Clone, Copy)]
struct Constructors {
    yes: Name,
    no: Name,
    eq: Name,
    refl: Name,
    dec_bool: Name,
    no_confusion: Name,
}

impl Constructors {
    fn resolve(c: &Closure) -> Option<Self> {
        Some(Self {
            yes: c.get("Decidable.isTrue")?,
            no: c.get("Decidable.isFalse")?,
            eq: c.get("Eq")?,
            refl: c.get("Eq.refl")?,
            dec_bool: c.get("instDecidableEqBool")?,
            no_confusion: c.get("Bool.noConfusion")?,
        })
    }

    fn ctor(self, truth: bool) -> Name {
        if truth { self.yes } else { self.no }
    }
}

impl Verifier<'_> {
    /// Check both eliminations of a decision. Division and modulus branch at
    /// Nat, and Nat.decLe itself branches at Decidable Q for Q : Prop.
    fn inductive_dite(&mut self, l: Logic, k: Constructors) -> Option<()> {
        let prop = self.prop();
        for truth in [false, true] {
            for at_decision in [false, true] {
                let (pq, q) = self.hole();
                let (pp, p) = self.hole();
                let (ph, h) = self.hole();
                let (pt, t) = self.hole();
                let (pe, e) = self.hole();
                let ty = if at_decision { self.decidable(l, q) } else { self.nat() };
                let np = self.not(l, p);
                let ht = if truth { p } else { np };
                let tt = self.arrow(p, ty);
                let et = self.arrow(np, ty);
                let d = self.app2(k.ctor(truth), p, h);
                let dt = self.decidable(l, p);
                self.typed(&[(pp, prop), (ph, ht)], dt, d)?;
                let dite = self.c1(l.dite, 1);
                let lhs = self.app(dite, &[ty, p, d, t, e]);
                let rhs = self.app(if truth { t } else { e }, &[h]);
                let ctx = [(pq, prop), (pp, prop), (ph, ht), (pt, tt), (pe, et)];
                self.holds(if at_decision { &ctx } else { &ctx[1..] }, ty, lhs, rhs)?;
            }
        }
        Some(())
    }

    /// The low bit in Nat.bitwise uses decide on the result of Nat.decEq.
    fn inductive_decide(&mut self, l: Logic, k: Constructors, decide: Name) -> Option<()> {
        let prop = self.prop();
        let b = self.c(self.bool_type()?);
        for truth in [false, true] {
            let (pp, p) = self.hole();
            let (ph, h) = self.hole();
            let ht = if truth { p } else { self.not(l, p) };
            let d = self.app2(k.ctor(truth), p, h);
            let lhs = self.app2(decide, p, d);
            let rhs = self.bool_lit(truth)?;
            self.holds(&[(pp, prop), (ph, ht)], b, lhs, rhs)?;
        }
        Some(())
    }

    fn bool_refl(&mut self, k: Constructors, b: Expr, value: Expr) -> Expr {
        let refl = self.c1(k.refl, 1);
        self.app(refl, &[b, value])
    }

    /// The four literal comparisons of Bool.decEq with explicitly typed evidence.
    fn inductive_bool(&mut self, l: Logic, k: Constructors) -> Option<()> {
        let b = self.c(self.bool_type()?);
        let prop = self.prop();
        for x in [false, true] {
            for y in [false, true] {
                let a = self.bool_lit(x)?;
                let z = self.bool_lit(y)?;
                let p = self.eq(k.eq, b, a, z);
                self.typed(&[], prop, p)?;
                let witness = if x == y {
                    self.bool_refl(k, b, a)
                } else {
                    let (ph, h) = self.hole();
                    let f = self.en.t.constant(k.no_confusion, &[0]);
                    let empty = self.c(l.false_);
                    let absurd = self.app(f, &[empty, a, z, h]);
                    self.lam(ph, p, absurd)
                };
                let ht = if x == y { p } else { self.not(l, p) };
                self.typed(&[], ht, witness)?;
                let d = self.app2(k.dec_bool, a, z);
                let rhs = self.app2(k.ctor(x == y), p, witness);
                let ty = self.decidable(l, p);
                self.holds(&[], ty, d, rhs)?;
            }
        }
        Some(())
    }

    /// Nat.decEq matches on beq with an equation for the chosen literal.
    /// Check the matcher for arbitrary branches, including the equation it passes.
    fn eq_matcher(&mut self, l: Logic, k: Constructors, matcher: Name) -> Option<()> {
        let b = self.c(self.bool_type()?);
        let prop = self.prop();
        for truth in [false, true] {
            let (pp, p) = self.hole();
            let (pt, t) = self.hole();
            let (pe, e) = self.hole();
            let v = self.bool_lit(truth)?;
            let yes = self.bool_lit(true)?;
            let no = self.bool_lit(false)?;
            let ty = self.decidable(l, p);
            let eq_true = self.eq(k.eq, b, v, yes);
            let eq_false = self.eq(k.eq, b, v, no);
            let tt = self.arrow(eq_true, ty);
            let et = self.arrow(eq_false, ty);
            let motive = self.konst(b, ty);
            let f = self.c1(matcher, 1);
            let lhs = self.app(f, &[motive, v, t, e]);
            let refl = self.bool_refl(k, b, v);
            let rhs = self.app(if truth { t } else { e }, &[refl]);
            self.holds(&[(pp, prop), (pt, tt), (pe, et)], ty, lhs, rhs)?;
        }
        Some(())
    }

    /// Nat.decLe tests ble = true with Bool.decEq. Nat.decEq uses its
    /// equation matcher on beq. In either case check the whole definition,
    /// including the proof converting each branch's hypothesis to evidence.
    fn inductive_decides(&mut self, l: Logic, k: Constructors, rel: Relation, d: Name, op: Name, c: &Closure) -> Option<()> {
        let nat = self.nat();
        let b = self.c(self.bool_type()?);
        let (px, x) = self.hole();
        let (py, y) = self.hole();
        let p = self.relation(rel, x, y);
        let result = self.decidable(l, p);
        let cmp = self.app2(op, x, y);
        let yes = self.bool_lit(true)?;
        let no = self.bool_lit(false)?;
        let ht = self.eq(k.eq, b, cmp, yes);
        let (pos, neg, he) = match rel {
            Relation::Le(_) => (c.get("Nat.le_of_ble_eq_true")?, c.get("Nat.not_le_of_not_ble_eq_true")?, self.not(l, ht)),
            Relation::Eq(_) => (c.get("Nat.eq_of_beq_eq_true")?, c.get("Nat.ne_of_beq_eq_false")?, self.eq(k.eq, b, cmp, no)),
        };
        let (ph, h) = self.hole();
        let pos = self.c(pos);
        let proof = self.app(pos, &[x, y, h]);
        self.typed(&[(px, nat), (py, nat), (ph, ht)], p, proof)?;
        let t = self.app2(k.yes, p, proof);
        let t = self.lam(ph, ht, t);
        let (ph, h) = self.hole();
        let neg = self.c(neg);
        let proof = self.app(neg, &[x, y, h]);
        let np = self.not(l, p);
        self.typed(&[(px, nat), (py, nat), (ph, he)], np, proof)?;
        let e = self.app2(k.no, p, proof);
        let e = self.lam(ph, he, e);
        let rhs = match rel {
            Relation::Le(_) => {
                self.inductive_bool(l, k)?;
                let test = self.app2(k.dec_bool, cmp, yes);
                let f = self.c1(l.dite, 1);
                self.app(f, &[result, ht, test, t, e])
            }
            Relation::Eq(_) => {
                let matcher = c.get("Nat.decEq.match_1")?;
                self.eq_matcher(l, k, matcher)?;
                let motive = self.konst(b, result);
                let f = self.c1(matcher, 1);
                self.app(f, &[motive, cmp, t, e])
            }
        };
        let lhs = self.app2(d, x, y);
        self.holds(&[(px, nat), (py, nat)], result, lhs, rhs)
    }
}
