import Layered.Check.HoldsRefusal
import Layered.Check.QueryLoop
import Layered.Check.QueryRead
import Layered.Check.ValidateAllDeps
import Layered.Check.NativeVerdicts
import Layered.Check.InputBuilders
import Layered.Check.Transaction
import Layered.Check.GenerateStages

/-!
# The checker's operations on every verdict

A query pass that requests a native authorization continues with the terms and value store it ended with, whatever
its verdict was. `Checker::reduce`, `Checker::infer` and `Checker::defeq` run the engine's public operations, each
followed by `diagnostic::verdict`: an accepted result passes through, and a refusal is read back. On every verdict
each operation is a readback step of the engine (`ReadbackPostIn`), in either authorization mode.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Session

namespace Layered.Check

variable {rows : U32 → Option env.Decl} {A : Option CheckScope} {G : Ghost} {Δ : Ctx} {en out : nbe.Engine}

/-! ### The engine's public operations -/

theorem weak_head_frameIn {v : nbe.V} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.weak_head en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ w, r = .Ok w → ValAt G' Δ (EngineRd out) out.d w := by
  unfold nbe.Engine.weak_head at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨a, ra, ba, aa⟩ := hv
  obtain ⟨G1, pre, result⟩ := engine_whnf_sound _ inv ra ba aa run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun w okW => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success w okW
  obtain ⟨b, read, bound, use, _⟩ := result
  exact ⟨b, read, by rw [pre.sameD]; exact bound _ ba, use Δ aa⟩

theorem read_back_frameIn {v : nbe.V} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en) (hv : ValAt G Δ (EngineRd en) en.d v)
    (call : nbe.Engine.read_back en v = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ x, r = .Ok x → x.val < termLen out.t.scope := by
  unfold nbe.Engine.read_back at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  obtain ⟨G1, pre, hout, hf⟩ := quote_valIn inv outer hv run
  obtain ⟨G', post, success⟩ := read_verdictIn pre.inv pre.outer hf diag
  refine ⟨G', pre.trans post, fun x hx => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success x hx
  exact hout x rfl

theorem infer_term_frameIn {e : U32} {chk : Bool} {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : nbe.Engine.infer_term en chk e = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v := by
  unfold nbe.Engine.infer_term at call
  obtain ⟨⟨inner, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv root CEnv.Below.root allows run
  obtain ⟨G', post, success⟩ := read_engine_verdictIn outer pre (fun f eq => by cases eq; exact result) diag
  refine ⟨G', post, fun v okV => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success v okV
  obtain ⟨a, read, bound, use, _⟩ := result
  exact ⟨a, read, bound _ CEnv.Below.root, use Δ (evalOrigin_allows_of_env allows)⟩

/-- Number of consecutive binders followed by written inference before the first ordinary call. -/
def writtenDepth : RawTerm → Nat
  | .lam _ b | .letE _ _ b _ => writtenDepth b + 1
  | _ => 0

private def WrittenPath (nodes : Nat → Option expr_ast.Node) (d : Nat) : Prop :=
  ∃ path : List U32, path.Nodup ∧ path.length = d + 1 ∧
    ∀ x ∈ path, ∃ t, RawTermDenotes nodes x t ∧ writtenDepth t ≤ d

private theorem WrittenPath.cons {nodes : Nat → Option expr_ast.Node} {d : Nat} {e : U32} {t : RawTerm}
    (tail : WrittenPath nodes d) (read : RawTermDenotes nodes e t) (len : writtenDepth t = d + 1) :
    WrittenPath nodes (d + 1) := by
  obtain ⟨xs, nd, hl, bound⟩ := tail
  have fresh : e ∉ xs := by
    intro mem
    obtain ⟨u, hu, le⟩ := bound e mem
    cases RawTermDenotes.functional read hu
    omega
  refine ⟨e :: xs, List.nodup_cons.mpr ⟨fresh, nd⟩, by rw [List.length_cons, hl], ?_⟩
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, read, len.le⟩
  obtain ⟨u, hu, le⟩ := bound x mem
  exact ⟨_, hu, Nat.le_succ_of_le le⟩

private theorem writtenPath_of_read {nodes : Nat → Option expr_ast.Node} {e : U32} {t : RawTerm}
    (read : RawTermDenotes nodes e t) : WrittenPath nodes (writtenDepth t) := by
  induction t generalizing e with
  | lam d b _ ih =>
    have saved := read
    cases read with
    | lam _ _ rb => exact (ih rb).cons saved rfl
  | letE d v b nd _ _ ih =>
    have saved := read
    cases read with
    | letE _ _ _ rb => exact (ih rb).cons saved rfl
  | _ =>
    exact ⟨[e], by simp, rfl, fun x mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, read, Nat.le_refl _⟩⟩

/-- Even through ordinary lets, where no fresh variable is allocated, the written binder
depth fits a U32. The terminal node occupies a distinct handle as well. -/
theorem writtenDepth_lt {nodes : Nat → Option expr_ast.Node} {e : U32} {t : RawTerm}
    (read : RawTermDenotes nodes e t) : writtenDepth t < 2 ^ 32 := by
  obtain ⟨path, nd, hl, _⟩ := writtenPath_of_read read
  have h := u32_nodup_length_le nd
  rw [hl] at h
  exact h

/-- Away from written lambdas and lets, inference quotes the type in the current environment.
An inference failure returns immediately, before any readback. -/
theorem infer_written_leaf_frameIn {env : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Layered.Nbe.Physical.EnvAt G Δ (EngineRd en) en.d env)
    (call : (do
      let (res, mid) ← nbe.Engine.infer en true env e
      match res with
      | .Ok v => nbe.Engine.quote mid v
      | .Err f => Result.ok (.Err f, mid)) = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G' Δ out f := by
  obtain ⟨σ, read, bound, allows⟩ := henv
  obtain ⟨⟨res, mid⟩, run, next⟩ := bind_eq_ok call
  obtain ⟨G1, pre, result⟩ := engine_infer_sound _ inv read bound allows run
  have pm := ReadbackPostIn.of_engine outer pre
  cases res with
  | Err f =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
    exact ⟨G1, pm, fun _ h => (by cases h), fun _ h => by cases h; exact FailureAt.of_engineIn outer pre result⟩
  | Ok v =>
    obtain ⟨ty, rv, bv, use, _⟩ := result
    have hv : ValAt G1 Δ (EngineRd mid) mid.d v :=
      ⟨ty, rv, by rw [pre.sameD]; exact bv _ bound, use Δ (evalOrigin_allows_of_env allows)⟩
    obtain ⟨G2, post, hout, hf⟩ := quote_valIn pm.inv pm.outer hv next
    exact ⟨G2, pm.trans post, hout, hf⟩

/-- Written lambda inference reuses the submitted domain and binder annotations on the resulting Pi. -/
theorem infer_written_pi_frameIn {dom body nm i : U32} {info : U8} {t : term.Terms}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (hd : dom.val < termLen en.t.scope) (hb : body.val < termLen en.t.scope)
    (call : term.Terms.node en.t (.Pi dom body nm info) = Result.ok (i, t)) :
    ReadbackPostIn A rows G Δ en { en with t := t } G ∧ i.val < termLen t.scope := by
  obtain ⟨d, rd⟩ := outer.decodes hd
  obtain ⟨b, rb⟩ := outer.decodes hb
  obtain ⟨post, bound, _⟩ := ReadbackPostIn.node inv outer (n := .Pi dom body nm info)
    ⟨d, b, rfl, rd, rb⟩ (fun _ hv => by cases hv) call
  exact ⟨post, bound⟩

/-- After quoting a written let body, either keep its binder or substitute the value.
Both writes preserve the private fork and return an expression in the extended store. -/
theorem infer_written_let_finish_frameIn {ty value body nm : U32} {nd used : Bool}
    {r : core.result.Result U32 nbe.Fail}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (ht : ty.val < termLen en.t.scope) (hv : value.val < termLen en.t.scope)
    (hb : body.val < termLen en.t.scope)
    (call : (if used then do
          let (i, t) ← term.Terms.node en.t (.Let ty value body nm nd)
          Result.ok (.Ok i, { en with t := t })
        else do
          let (i, t) ← term.Terms.subst en.t body value
          Result.ok (.Ok i, { en with t := t })) = Result.ok (r, out)) :
    ReadbackPostIn A rows G Δ en out G ∧ QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G Δ out f := by
  obtain ⟨v, rv⟩ := outer.decodes hv
  obtain ⟨b, rb⟩ := outer.decodes hb
  split at call
  · obtain ⟨⟨i, t⟩, write, done⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    obtain ⟨d, rd⟩ := outer.decodes ht
    obtain ⟨post, bound, _⟩ := ReadbackPostIn.node inv outer (n := .Let ty value body nm nd)
      ⟨d, v, b, rfl, rd, rv, rb⟩ (fun _ h => by cases h) write
    exact ⟨post, (fun _ h => by cases h; exact bound), fun _ h => by cases h⟩
  · obtain ⟨⟨i, t⟩, write, done⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    obtain ⟨growth, hu, bound⟩ := terms_subst_priv_ext (TermsPrivExt.of_base outer.store outer.levels outer.inst) rb rv write
    exact ⟨ReadbackPostIn.of_write inv outer growth (fun _ => MapKeep.of_u hu),
      (fun _ h => by cases h; exact bound), fun _ h => by cases h⟩

/-- A saturated variable mask consults the exact variable cache. The computed bit only selects
which of the two term writes to perform. -/
theorem infer_written_let_result_frameIn {ty value body nm : U32} {nd : Bool}
    {r : core.result.Result U32 nbe.Fail}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (ht : ty.val < termLen en.t.scope) (hv : value.val < termLen en.t.scope)
    (hb : body.val < termLen en.t.scope)
    (call : (do
      let v ← nbe.Engine.view en
      let mask ← nbe.View.mask v body
      let (mid, used) ← if mask = scope_backend.ALL_VARIABLES then do
          let mid ← nbe.Engine.exact_vars en body false
          let o ← std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 mid.s.exact_vars body
          let vars ← core.option.Option.expect o (toStr "exact variable set")
          let empty ← alloc.vec.Vec.is_empty alloc.alloc.Global vars
          let used ← if empty then Result.ok false else do
            let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) vars 0#usize
            Result.ok (decide (i = 0#u32))
          Result.ok (mid, used)
        else do
          let bits ← lift (mask &&& 1#u64)
          Result.ok (en, bits != 0#u64)
      if used then
        let (i, t) ← term.Terms.node mid.t (.Let ty value body nm nd)
        Result.ok (.Ok i, { mid with t := t })
      else
        let (i, t) ← term.Terms.subst mid.t body value
        Result.ok (.Ok i, { mid with t := t })) = Result.ok (r, out)) :
    ReadbackPostIn A rows G Δ en out G ∧ QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G Δ out f := by
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨mid, used⟩, select, write⟩ := bind_eq_ok call
  have pm : ReadbackPostIn A rows G Δ en mid G := by
    split at select
    · obtain ⟨_, ex, select⟩ := bind_eq_ok select
      iterate 4 obtain ⟨_, _, select⟩ := bind_eq_ok select
      cases Result.ok_injective select
      exact .of_engine outer (exact_vars_spec inv ex).1
    · obtain ⟨_, _, select⟩ := bind_eq_ok select
      cases Result.ok_injective select
      exact .refl inv outer
  obtain ⟨post, valid⟩ := infer_written_let_finish_frameIn (used := used) pm.inv pm.outer
    (pm.lt outer ht) (pm.lt outer hv) (pm.lt outer hb) write
  exact ⟨pm.trans post, valid⟩

/-- A refusal reports the written binder after the body has been checked at the inner depth. -/
theorem infer_written_source_frameIn {binder : U32} {f : nbe.Fail}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (failure : FailureAt G Δ en)
    (added : nbe.diagnostic.Engine.source_binder en binder = Result.ok (f, out)) :
    ReadbackPostIn A rows G Δ en out G ∧ FailureAt G Δ out f := by
  refine ⟨.of_engine outer (.of_source_binder inv added), ?_⟩
  have kept := source_binder_failureOK failure added
  obtain ⟨_, rfl⟩ := source_binder_engine_eq added
  exact kept

/-- Both kinds of written let check the value and obtain a type usable at the current depth. -/
theorem infer_written_value_frameIn {env : nbe.EnvId} {e ty value body nm : U32} {nd : Bool}
    {r : core.result.Result nbe.V nbe.Fail}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Layered.Nbe.Physical.EnvAt G Δ (EngineRd en) en.d env)
    (node : (worldIn A en).node e = some (.Let ty value body nm nd))
    (call : nbe.Engine.check_let_value en env e ty value = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧
      (∀ v, r = .Ok v → ValAt G' Δ (EngineRd out) out.d v) ∧ ∀ f, r = .Err f → FailureAt G' Δ out f := by
  have check : CheckLetValueSpec (worldIn A en) nbe.Engine.check_let_value :=
    Proof.Core.check_let_value.eq_functions ▸ (core_fixpoint_contract (worldIn A en)).check_let_value
  obtain ⟨σ, read, bound, allows⟩ := henv
  obtain ⟨G1, pre, result⟩ := check inv read bound allows node call
  refine ⟨G1, .of_engine outer pre, ?_, ?_⟩
  · intro v h
    cases h
    obtain ⟨tv, rv, bv, use, _⟩ := result
    exact ⟨tv, rv, by rw [pre.sameD]; exact bv _ bound, use Δ (evalOrigin_allows_of_env allows)⟩
  · intro f h
    cases h
    exact FailureAt.of_engineIn outer pre result

/-- Extending for a written binder produces an environment at the depth of the recursive call. -/
theorem infer_written_extend_frameIn {env inner : nbe.EnvId} {x : nbe.V} {d : U32}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Layered.Nbe.Physical.EnvAt G Δ (EngineRd en) d env)
    (hx : ValAt G Δ (EngineRd en) d x)
    (call : nbe.Engine.extend en env x = Result.ok (inner, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ Layered.Nbe.Physical.EnvAt G' Δ (EngineRd out) d inner := by
  obtain ⟨σ, read, bound, allows⟩ := henv
  obtain ⟨v, rx, bx, ax⟩ := hx
  obtain ⟨G1, pre, ri, use⟩ := Inv.of_extend inv read rx allows ax call
  exact ⟨G1, .of_engine outer pre, _, ri, Physical.CEnv.Below.push bound bx,
    use Δ (LocalOrigin.join_allows_refines allows ax).1⟩


/-- A have binds a fresh variable. An ordinary let instead binds a neutral head
containing the evaluated value and its checked type. -/
theorem infer_written_bound_frameIn {env : nbe.EnvId} {value : U32} {nd : Bool} {tv : nbe.V}
    {s : (nbe.Engine × nbe.V × nbe.V) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine)}
    {d : U32}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Physical.EnvAt G Δ (EngineRd en) en.d env)
    (htv : ValAt G Δ (EngineRd en) en.d tv)
    (depth : d.val = en.d.val + 1)
    (call : (if nd then do
        let (bound, mid) ← nbe.Engine.fresh en en.d tv
        Result.ok (Sum.inl (mid, tv, bound))
      else do
        let (r, mid) ← nbe.Engine.eval en env value
        match r with
        | .Ok v =>
          let (bound, next) ← nbe.Engine.head_value mid (.Let v tv)
          Result.ok (Sum.inl (next, tv, bound))
        | .Err f => Result.ok (Sum.inr (.Err f, mid))) = Result.ok s) :
    match s with
    | .inl (mid, dom, x) => ∃ G', ReadbackPostIn A rows G Δ en mid G' ∧
        ValAt G' Δ (EngineRd mid) mid.d dom ∧ ValAt G' Δ (EngineRd mid) d x
    | .inr (r, mid) => ∃ G', ReadbackPostIn A rows G Δ en mid G' ∧ QuoteOut r mid ∧
        ∀ f, r = .Err f → FailureAt G' Δ mid f := by
  have le : en.d.val ≤ d.val := by omega
  obtain ⟨ty, read, bound, allows⟩ := htv
  split at call
  · obtain ⟨⟨x, mid⟩, fresh, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨G1, pre, rx, ax⟩ := Inv.of_fresh inv read fresh
    exact ⟨G1, .of_engine outer pre, ValAt.post pre ⟨_, read, bound, allows⟩, _, rx,
      .neutral (.rigid (by omega) (Physical.CVal.Below.mono le bound)) (fun _ h => nomatch h),
      by rw [ax]; exact allows⟩
  · obtain ⟨σ, re, be, ae⟩ := henv
    obtain ⟨⟨r, mid⟩, ev, call⟩ := bind_eq_ok call
    obtain ⟨G1, pre, result⟩ := engine_eval_sound _ inv re be ae ev
    cases r with
    | Err f =>
      cases Result.ok_injective call
      exact ⟨G1, .of_engine outer pre, (fun _ h => by cases h),
        fun _ h => by cases h; exact FailureAt.of_engineIn outer pre result⟩
    | Ok v =>
      obtain ⟨a, rv, bv, use, _⟩ := result
      have ae1 : (G1.handles.env env).Allows Δ := by rw [pre.ghost.envOrigin re]; exact ae
      have av := use Δ (evalOrigin_allows_of_env ae1)
      have atv : (G1.handles.val tv).Allows Δ := by rw [pre.ghost.valOrigin read]; exact allows
      obtain ⟨⟨x, next⟩, wrap, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      simp only [nbe.Engine.head_value, lift, bind_ok] at wrap
      obtain ⟨G2, post, rx, ax⟩ := Inv.of_neutral_let pre.inv rv (read.mono pre.ext) av atv wrap
      have full := pre.trans post
      exact ⟨G2, .of_engine outer full, ValAt.post full ⟨_, read, bound, allows⟩, _, rx,
        .neutral (.letVal (Physical.CVal.Below.mono le (bv _ be)) (Physical.CVal.Below.mono le bound))
          (fun _ h => nomatch h), by rw [ax]; exact (LocalOrigin.join_allows_refines av atv).1⟩


private def WrittenPost (A : Option CheckScope) (rows : U32 → Option env.Decl)
    (G : Ghost) (Δ : Ctx) (en out : nbe.Engine) (r : core.result.Result U32 nbe.Fail) : Prop :=
  ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ QuoteOut r out ∧ ∀ f, r = .Err f → FailureAt G' Δ out f

private theorem WrittenPost.prepend {G1 : Ghost} {mid : nbe.Engine} {r : core.result.Result U32 nbe.Fail}
    (h : WrittenPost A rows G1 Δ mid out r) (pre : ReadbackPostIn A rows G Δ en mid G1) :
    WrittenPost A rows G Δ en out r := by
  obtain ⟨G2, post, rest⟩ := h
  exact ⟨G2, pre.trans post, rest⟩

private def WrittenFrame (A : Option CheckScope) (rows : U32 → Option env.Decl) (raw : RawTerm) : Prop :=
  ∀ {G Δ en out env e r}, Inv (worldIn A en) G Δ en → OuterOKIn A rows en →
    Physical.EnvAt G Δ (EngineRd en) en.d env →
    RawTermDenotes (termCell en.t.scope) e raw → en.d.val + writtenDepth raw < 2 ^ 32 →
    nbe.Engine.infer_written en env e = Result.ok (r, out) → WrittenPost A rows G Δ en out r

private theorem written_env_post {G1 : Ghost} {env : nbe.EnvId} {d : U32}
    (post : ReadbackPostIn A rows G Δ en out G1)
    (henv : Physical.EnvAt G Δ (EngineRd en) en.d env) (le : en.d.val ≤ d.val) :
    Physical.EnvAt G1 Δ (EngineRd out) d env := by
  obtain ⟨σ, read, bound, allows⟩ := Physical.EnvAt.mono post.ext post.ghost henv
  exact ⟨σ, read, Physical.CEnv.Below.mono le bound, allows⟩

/-- The recursive call starts one binder deeper. Its postcondition restores the
outer depth and keeps all previously readable cells, including the let domain. -/
private theorem written_body_frame {inner : nbe.EnvId} {body i j : U32} {raw : RawTerm}
    {r : core.result.Result U32 nbe.Fail}
    (ih : WrittenFrame A rows raw)
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Physical.EnvAt G Δ (EngineRd en) i inner)
    (read : RawTermDenotes (termCell en.t.scope) body raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (inc : i.val = en.d.val + 1)
    (call : nbe.Engine.infer_written { en with d := i } inner body = Result.ok (r, out))
    (dec : lift (out.d.wrapping_sub 1#u32) = Result.ok j) :
    WrittenPost A rows G Δ en { out with d := j } r := by
  obtain ⟨G1, post, valid, fail⟩ := ih (inv.with_depths i en.depth) (outer.with_depths i en.depth)
    henv read (show i.val + writtenDepth raw < 2 ^ 32 by omega) call
  have hd : out.d = i := post.d
  have hj : j = en.d := by
    apply UScalar.eq_of_val_eq
    rw [u32_sub_one_val dec (by rw [hd]; omega), hd, inc]
    omega
  exact ⟨G1, post.redepth (en := en) (z := out.depth) rfl hj, valid, fail⟩

private theorem written_binder_refusal {tv : nbe.V} {mid : nbe.Engine} {u f : nbe.Fail} {e : U32}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (hf : FailureAt G Δ en) (htv : ValAt G Δ (EngineRd en) en.d tv)
    (binder : nbe.diagnostic.Engine.binder_failure en tv = Result.ok (u, mid))
    (source : nbe.diagnostic.Engine.source_binder mid e = Result.ok (f, out)) :
    WrittenPost A rows G Δ en out (.Err f) := by
  have pre := ReadbackPostIn.of_engine outer (EnginePost.of_binder_failure inv binder)
  have failure : FailureAt G Δ mid := by
    have kept := binder_failure_failureOK hf htv binder
    obtain ⟨_, rfl⟩ := binder_failure_engine_eq binder
    exact kept
  obtain ⟨post, err⟩ := infer_written_source_frameIn pre.inv pre.outer failure source
  exact ⟨G, pre.trans post, (fun _ h => by cases h), fun _ _ => err⟩

private theorem written_let_frame {env : nbe.EnvId} {e ty value body nm : U32} {nd : Bool}
    {raw : RawTerm} {r : core.result.Result U32 nbe.Fail}
    (ih : WrittenFrame A rows raw)
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Physical.EnvAt G Δ (EngineRd en) en.d env)
    (node : (worldIn A en).node e = some (.Let ty value body nm nd))
    (ht : ty.val < termLen en.t.scope) (hv : value.val < termLen en.t.scope)
    (read : RawTermDenotes (termCell en.t.scope) body raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (call : nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once
      (env, e, ty, value, nd, body, nm) en = Result.ok (r, out)) :
    WrittenPost A rows G Δ en out r := by
  have call := (nbe.Engine.infer_written.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut9EngineResultU32Fail.call_once.eq_def
    (env, e, ty, value, nd, body, nm) en).symm.trans call
  obtain ⟨⟨res, mid⟩, check, call⟩ := bind_eq_ok call
  obtain ⟨G1, pre, hok, hfail⟩ := infer_written_value_frameIn inv outer henv node check
  cases res with
  | Err f =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, pre, (fun _ h => by cases h), fun _ _ => hfail f rfl⟩
  | Ok tv =>
    obtain ⟨s, bound, call⟩ := bind_eq_ok call
    have d := u32_add_one_val (i := mid.d) (by rw [pre.d]; omega)
    have hbound := infer_written_bound_frameIn (nd := nd) (value := value) pre.inv pre.outer
      (written_env_post pre henv (by rw [pre.d])) (hok tv rfl) d bound
    rcases s with ⟨m, dom, x⟩ | ⟨res', m⟩
    · obtain ⟨G2, p2, hdom, hx⟩ := hbound
      obtain ⟨⟨inner, m2⟩, extend, call⟩ := bind_eq_ok call
      have pre2 := pre.trans p2
      obtain ⟨G3, p3, hi⟩ := infer_written_extend_frameIn p2.inv p2.outer
        (written_env_post pre2 henv (d := mid.d.wrapping_add 1#u32) (by rw [d, pre.d]; omega)) hx extend
      obtain ⟨i, inc, call⟩ := bind_eq_ok call
      obtain ⟨⟨res', m3⟩, recCall, call⟩ := bind_eq_ok call
      obtain ⟨j, dec, call⟩ := bind_eq_ok call
      have pre3 := pre2.trans p3
      have eq : i = mid.d.wrapping_add 1#u32 := by rw [← Result.ok_injective inc, p3.d, p2.d]
      subst i
      obtain ⟨G4, p4, valid, failure⟩ := written_body_frame ih p3.inv p3.outer hi
        (read.mono pre3.xN.cells) (by rw [pre3.d]; exact room) (by rw [p3.d, p2.d]; exact d) recCall dec
      have pre4 := pre3.trans p4
      cases res' with
      | Ok bt =>
        obtain ⟨post, rest⟩ := infer_written_let_result_frameIn (nm := nm) (nd := nd) p4.inv p4.outer
          (pre4.lt outer ht) (pre4.lt outer hv) (valid bt rfl) call
        exact ⟨G4, pre4.trans post, rest⟩
      | Err f =>
        obtain ⟨⟨u, m4⟩, binder, call⟩ := bind_eq_ok call
        obtain ⟨⟨f', m5⟩, source, done⟩ := bind_eq_ok call
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
        have hdom' := ValAt.mono (p3.trans p4).ext (p3.trans p4).ghost hdom
        exact (written_binder_refusal p4.inv p4.outer (failure f rfl)
          (by rw [(p3.trans p4).d]; exact hdom') binder source).prepend pre4
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      obtain ⟨G2, p2, rest⟩ := hbound
      exact ⟨G2, pre.trans p2, rest⟩


private theorem written_under_frame {env : nbe.EnvId} {body : U32} {dom : nbe.V}
    {raw : RawTerm} {r : core.result.Result U32 nbe.Fail}
    (ih : WrittenFrame A rows raw)
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Physical.EnvAt G Δ (EngineRd en) en.d env)
    (hdom : ValAt G Δ (EngineRd en) en.d dom)
    (read : RawTermDenotes (termCell en.t.scope) body raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (call : nbe.Engine.under
      nbe.Engine.infer_written.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail
      en dom (env, body) = Result.ok (r, out)) : WrittenPost A rows G Δ en out r := by
  unfold nbe.Engine.under at call
  obtain ⟨⟨x, e1⟩, fresh, call⟩ := bind_eq_ok call
  obtain ⟨i, inc, call⟩ := bind_eq_ok call
  obtain ⟨⟨res, e2⟩, run, call⟩ := bind_eq_ok call
  obtain ⟨j, dec, call⟩ := bind_eq_ok call
  obtain ⟨D, rd, bd, ad⟩ := hdom
  obtain ⟨G1, step, rx, ax⟩ := Inv.of_fresh inv rd fresh
  have p1 := ReadbackPostIn.of_engine outer step
  have hi : i.val = en.d.val + 1 := by
    rw [← Result.ok_injective inc]
    change (e1.d.wrapping_add 1#u32).val = _
    rw [p1.d, u32_add_one_val (by omega)]
  have le : en.d.val ≤ i.val := by omega
  have hx : ValAt G1 Δ (EngineRd e1) i x :=
    ⟨_, rx, .neutral (.rigid (by omega) (Physical.CVal.Below.mono le bd)) (fun _ h => nomatch h),
      by rw [ax]; exact ad⟩
  have run := (nbe.Engine.infer_written.closure.closure'.Insts.CoreOpsFunctionFnOncePairMut4EngineVResultU32Fail.call_once.eq_def
    (env, body) ({ e1 with d := i }, x)).symm.trans run
  obtain ⟨⟨inner, mid⟩, extend, run⟩ := bind_eq_ok run
  obtain ⟨G2, p2, hinner⟩ := infer_written_extend_frameIn (p1.inv.with_depths i e1.depth)
    (p1.outer.with_depths i e1.depth) (written_env_post (out := e1) p1 henv le) hx extend
  obtain ⟨G3, p3, hok, hfail⟩ := ih p2.inv p2.outer
    (by rw [p2.d]; exact hinner) ((read.mono p1.xN.cells).mono p2.xN.cells)
    (by rw [p2.d]; change i.val + writtenDepth raw < 2 ^ 32; omega) run
  have p23 := p2.trans p3
  have hj : j = e1.d := by
    apply UScalar.eq_of_val_eq
    have hd : e2.d = i := p23.d
    rw [u32_sub_one_val dec (by rw [hd]; omega), hd, hi, p1.d]
    omega
  have pre := p1.trans (p23.redepth (en := e1) (z := e2.depth) rfl hj)
  cases res with
  | Ok bt =>
    simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G3, pre, hok, hfail⟩
  | Err f =>
    simp only [core.result.Result.is_err, bind_ok, ↓reduceIte] at call
    obtain ⟨⟨u, e3⟩, binder, done⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
    have post := ReadbackPostIn.of_engine pre.outer (EnginePost.of_binder_failure pre.inv binder)
    have dom' : ValAt G3 Δ (EngineRd e2) j dom := by
      rw [hj, p1.d]
      exact ValAt.mono pre.ext pre.ghost ⟨_, rd, bd, ad⟩
    have kept := binder_failure_failureOK (en := { e2 with d := j }) (hfail f rfl) dom' binder
    refine ⟨G3, pre.trans post, (fun _ h => by cases h), fun _ _ => ?_⟩
    obtain ⟨_, rfl⟩ := binder_failure_engine_eq binder
    exact kept


private theorem written_lambda_frame {env : nbe.EnvId} {e ty body nm : U32} {info : U8}
    {raw : RawTerm} {r : core.result.Result U32 nbe.Fail}
    (ih : WrittenFrame A rows raw)
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (henv : Physical.EnvAt G Δ (EngineRd en) en.d env)
    (ht : ty.val < termLen en.t.scope)
    (read : RawTermDenotes (termCell en.t.scope) body raw)
    (room : en.d.val + (writtenDepth raw + 1) < 2 ^ 32)
    (call : nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once
      (env, ty, body, nm, info, e) en = Result.ok (r, out)) :
    WrittenPost A rows G Δ en out r := by
  have call := (nbe.Engine.infer_written.closure.Insts.CoreOpsFunctionFnOnceTupleMut8EngineResultU32Fail.call_once.eq_def
    (env, ty, body, nm, info, e) en).symm.trans call
  obtain ⟨σ, re, be, ae⟩ := henv
  obtain ⟨⟨res, e1⟩, infer, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, result⟩ := engine_infer_sound _ inv re be ae infer
  cases res with
  | Err f =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, .of_engine outer p1, (fun _ h => by cases h), fun _ _ => FailureAt.of_engineIn outer p1 result⟩
  | Ok v =>
    obtain ⟨_, rv, bv, use, ev⟩ := result
    obtain ⟨⟨res2, e2⟩, sort, call⟩ := bind_eq_ok call
    have sortSpec : SourceSortLevelSpec (worldIn A en) nbe.Engine.source_sort_level :=
      Proof.Core.source_sort_level.eq_functions ▸ (core_fixpoint_contract (worldIn A en)).source_sort_level
    obtain ⟨G2, p2, sortRes⟩ := sortSpec p1.inv rv (by rw [p1.sameD]; exact bv _ be)
      (use Δ (evalOrigin_allows_of_env ae)) (Physical.EnvAt.post p1 ⟨_, re, be, ae⟩)
      (infer_out_node (evalOrigin_allows_of_env ae) ev) sort
    have p12 := p1.trans p2
    cases res2 with
    | Err f =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G2, .of_engine outer p12, (fun _ h => by cases h), fun _ _ => FailureAt.of_engineIn outer p12 sortRes⟩
    | Ok _ =>
      obtain ⟨⟨res3, e3⟩, eval, call⟩ := bind_eq_ok call
      have ae2 : (G2.handles.env env).Allows Δ := by rw [p12.ghost.envOrigin re]; exact ae
      obtain ⟨G3, p3, evalRes⟩ := engine_eval_sound _ p12.inv (re.mono p12.ext)
        (by rw [p12.sameD]; exact be) ae2 eval
      have pre := ReadbackPostIn.of_engine outer (p12.trans p3)
      cases res3 with
      | Err f =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G3, pre, (fun _ h => by cases h), fun _ _ => FailureAt.of_engineIn outer (p12.trans p3) evalRes⟩
      | Ok dom =>
        obtain ⟨_, rd, bd, useD, _⟩ := evalRes
        obtain ⟨⟨res4, e4⟩, under, call⟩ := bind_eq_ok call
        have ae3 : (G3.handles.env env).Allows Δ := by rw [pre.ghost.envOrigin re]; exact ae
        have hd : ValAt G3 Δ (EngineRd e3) e3.d dom :=
          ⟨_, rd, by rw [pre.d]; exact bd _ be, useD Δ (evalOrigin_allows_of_env ae3)⟩
        obtain ⟨G4, p4, valid, failure⟩ := written_under_frame ih pre.inv pre.outer
          (Physical.EnvAt.post (p12.trans p3) ⟨_, re, be, ae⟩) hd (read.mono pre.xN.cells)
          (by rw [pre.d]; exact room) under
        have pre4 := pre.trans p4
        cases res4 with
        | Ok bt =>
          obtain ⟨⟨i, t⟩, write, done⟩ := bind_eq_ok call
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
          obtain ⟨post, hi⟩ := infer_written_pi_frameIn (nm := nm) (info := info) p4.inv p4.outer
            (pre4.lt outer ht) (valid bt rfl) write
          exact ⟨G4, pre4.trans post, (fun _ h => by cases h; exact hi), fun _ h => by cases h⟩
        | Err f =>
          obtain ⟨⟨u, e5⟩, source, done⟩ := bind_eq_ok call
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
          obtain ⟨post, err⟩ := infer_written_source_frameIn p4.inv p4.outer (failure f rfl) source
          exact ⟨G4, pre4.trans post, (fun _ h => by cases h), fun _ _ => err⟩


private theorem written_guard {T : Type} {r : core.result.Result U32 nbe.Fail}
    {inst : core.ops.function.FnOnce T nbe.Engine ((core.result.Result U32 nbe.Fail) × nbe.Engine)}
    {args : T}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (call : (do
      let (res, mid) ← nbe.Engine.heartbeat en
      match res with
      | .Ok _ => nbe.Engine.guarded inst mid args
      | .Err f => Result.ok (.Err f, mid)) = Result.ok (r, out))
    (step : ∀ {mid next}, ReadbackPostIn A rows G Δ en mid G →
      inst.call_once args mid = Result.ok (r, next) → WrittenPost A rows G Δ mid next r) :
    WrittenPost A rows G Δ en out r := by
  obtain ⟨⟨res, mid⟩, beat, call⟩ := bind_eq_ok call
  have hp := Inv.of_heartbeat inv beat
  have pre := ReadbackPostIn.of_engine outer hp
  cases res with
  | Err f =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, pre, (fun _ h => by cases h),
      fun _ _ => FailureAt.of_engineIn outer hp (FailureIn.of_plain (heartbeat_err beat))⟩
  | Ok _ =>
    rcases guarded_spec pre.inv call with ⟨rfl, post, hf⟩ | ⟨d1, d2, next, run, rfl, _⟩
    · exact ⟨G, pre.trans (.of_engine pre.outer post), (fun _ h => by cases h),
        fun _ _ => FailureAt.of_engineIn pre.outer post hf⟩
    have start := pre.redepth (en := en) (x := en.d) (y := en.depth) (z := d1) (w := mid.d) rfl pre.d
    obtain ⟨G1, post, valid, failure⟩ := step start run
    exact ⟨G1, pre.trans (post.redepth (en := mid) (z := d2) rfl post.d), valid, failure⟩

theorem written_lam_read {nodes : Nat → Option expr_ast.Node}
    {e ty body nm : U32} {info : U8} {raw : RawTerm}
    (read : RawTermDenotes nodes e raw) (cell : nodes e.val = some (.Lam ty body nm info)) :
    ∃ a b, raw = .lam a b ∧ RawTermDenotes nodes ty a ∧ RawTermDenotes nodes body b := by
  cases read <;> grind

theorem written_let_read {nodes : Nat → Option expr_ast.Node}
    {e ty value body nm : U32} {nd : Bool} {raw : RawTerm}
    (read : RawTermDenotes nodes e raw) (cell : nodes e.val = some (.Let ty value body nm nd)) :
    ∃ a v b, raw = .letE a v b nd ∧ RawTermDenotes nodes ty a ∧ RawTermDenotes nodes value v ∧
      RawTermDenotes nodes body b := by
  cases read <;> grind


private theorem written_frame_depth (A : Option CheckScope) (rows : U32 → Option env.Decl)
    (n : Nat) (raw : RawTerm) (depth : writtenDepth raw = n) : WrittenFrame A rows raw := by
  induction n using Nat.strong_induction_on generalizing raw with
  | ind n ih =>
    intro G Δ en out env e r inv outer henv read room call
    have run := (nbe.Engine.infer_written.eq_def en env e).symm.trans call
    obtain ⟨v, view, run⟩ := bind_eq_ok run
    obtain ⟨nv, decoded, run⟩ := bind_eq_ok run
    obtain ⟨node, cell, _, _, lam, _, letE, _⟩ := view_node_world inv.world view decoded
    cases nv with
    | Lam ty body nm info =>
      rw [lam _ _ _ _ rfl, worldIn_node] at cell
      obtain ⟨a, b, rfl, ht, hb⟩ := written_lam_read read cell
      have recBody : WrittenFrame A rows b := ih (writtenDepth b) (by rw [← depth, writtenDepth]; omega) b rfl
      refine written_guard inv outer run ?_
      intro mid next pre step
      exact written_lambda_frame (nm := nm) (info := info) (e := e) recBody pre.inv pre.outer
        (written_env_post pre henv (by rw [pre.d])) (rawTermDenotes_lt pre.outer.store.terms.store (ht.mono pre.xN.cells))
        (hb.mono pre.xN.cells) (by rw [pre.d]; exact room) step
    | Let ty value body nm nd =>
      rw [letE _ _ _ _ _ rfl] at cell
      have hc := cell
      rw [worldIn_node] at hc
      obtain ⟨a, w, b, rfl, ht, hv, hb⟩ := written_let_read read hc
      have recBody : WrittenFrame A rows b := ih (writtenDepth b) (by rw [← depth, writtenDepth]; omega) b rfl
      refine written_guard inv outer run ?_
      intro mid next pre step
      exact written_let_frame recBody pre.inv pre.outer (written_env_post pre henv (by rw [pre.d]))
        (pre.wx.node e _ cell) (rawTermDenotes_lt pre.outer.store.terms.store (ht.mono pre.xN.cells))
        (rawTermDenotes_lt pre.outer.store.terms.store (hv.mono pre.xN.cells)) (hb.mono pre.xN.cells)
        (by rw [pre.d]; exact room) step
    | _ => exact infer_written_leaf_frameIn (e := e) inv outer henv run

/-- Written inference enters at the root and reads back any refusal in the resulting fork. -/
theorem infer_query_frameIn {e : U32} {raw : RawTerm}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A en) G Δ en) (outer : OuterOKIn A rows en)
    (hd : en.d = 0#u32) (read : RawTermDenotes (termCell en.t.scope) e raw)
    (call : nbe.Engine.infer_query en e = Result.ok (r, out)) :
    ∃ G', ReadbackPostIn A rows G Δ en out G' ∧ ∀ x, r = .Ok x → x.val < termLen out.t.scope := by
  unfold nbe.Engine.infer_query at call
  obtain ⟨⟨res, mid⟩, run, diag⟩ := bind_eq_ok call
  have root := envRep_root_id inv.cache.substRoots
  have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  have room : en.d.val + writtenDepth raw < 2 ^ 32 := by
    rw [hd, show (0#u32).val = 0 from rfl, Nat.zero_add]
    exact writtenDepth_lt read
  obtain ⟨G1, pre, valid, failure⟩ := written_frame_depth A rows _ raw rfl inv outer
    ⟨_, root, Physical.CEnv.Below.root, allows⟩ read room run
  obtain ⟨G2, post, success⟩ := read_verdictIn pre.inv pre.outer failure diag
  refine ⟨G2, pre.trans post, fun x hx => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := success x hx
  exact valid x rfl


/-! ### The checker's operations -/

theorem reduce_frameIn {ck ck' : check.Checker} {e : U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (call : check.Checker.reduce ck e = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      ∀ x, r = .Ok x → x.val < termLen ck'.en.t.scope := by
  unfold check.Checker.reduce at call
  obtain ⟨b, -, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G, .refl inv outer, rfl, fun x hx => by cases hx; exact he⟩
  · obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
    obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G1, p1, rfl, fun _ hx => by cases hx⟩
    | Ok val =>
      obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
      obtain ⟨G2, p2, v2⟩ := weak_head_frameIn p1.inv p1.outer (v1 val rfl) h2
      cases r2 with
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G2, p1.trans p2, rfl, fun _ hx => by cases hx⟩
      | Ok val1 =>
        obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
        obtain ⟨G3, p3, v3⟩ := read_back_frameIn p2.inv p2.outer (v2 val1 rfl) h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨G3, (p1.trans p2).trans p3, rfl, v3⟩

theorem infer_frameIn {ck ck' : check.Checker} {e : U32} {chk : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.infer ck e chk = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      ∀ x, r = .Ok x → x.val < termLen ck'.en.t.scope := by
  unfold check.Checker.infer at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := infer_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl, fun _ hx => by cases hx⟩
  | Ok val =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := read_back_frameIn p1.inv p1.outer (v1 val rfl) h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G2, p1.trans p2, rfl, v2⟩

theorem defeq_frameIn {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (inv : Inv (worldIn A ck.en) G Δ ck.en) (outer : OuterOKIn A rows ck.en)
    (call : check.Checker.defeq ck a b = Result.ok (r, ck')) :
    ∃ G', ReadbackPostIn A rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } := by
  unfold check.Checker.defeq at call
  obtain ⟨⟨r1, en1⟩, h1, call⟩ := bind_eq_ok call
  obtain ⟨G1, p1, v1⟩ := eval_term_frameIn inv outer h1
  cases r1 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨G1, p1, rfl⟩
  | Ok x =>
    obtain ⟨⟨r2, en2⟩, h2, call⟩ := bind_eq_ok call
    obtain ⟨G2, p2, v2⟩ := eval_term_frameIn p1.inv p1.outer h2
    cases r2 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G2, p1.trans p2, rfl⟩
    | Ok y =>
      obtain ⟨⟨r3, en3⟩, h3, call⟩ := bind_eq_ok call
      obtain ⟨G3, p3⟩ := types_agree_frameIn p2.inv p2.outer (valAt_post p2 (v1 x rfl)) (v2 y rfl) h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨G3, (p1.trans p2).trans p3, rfl⟩

/-! ### Declarations stay closed while the terms grow -/

theorem RawTermDenotes.child_raw {nodes : Nat → Option expr_ast.Node} {e c : U32} {x : expr_ast.Node}
    {raw : RawTerm} (h : RawTermDenotes nodes e raw) (hx : nodes e.val = some x) (hc : c ∈ nodeChildren x) :
    ∃ rc, RawTermDenotes nodes c rc := by
  cases h with
  | app hn h1 h2 | lam hn h1 h2 | pi hn h1 h2 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | letE hn h1 h2 h3 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | proj hn h1 =>
    rw [hn] at hx; cases hx
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact ⟨_, h1⟩
  | _ => rename_i hn; rw [hn] at hx; cases hx; simp [nodeChildren] at hc

/-- A node below a root that decodes in a smaller arena, in a larger one, is below it in the smaller one and
decodes there. -/
private theorem nodeBelow_back {nb na : scope_backend.Storage} (hx : TermArenasExtend nb na) {root : U32}
    {raw : RawTerm} (hr : RawTermDenotes (termCell nb) root raw) {e : U32}
    (h : NodeBelow (termCell na) root e) :
    NodeBelow (termCell nb) root e ∧ ∃ re, RawTermDenotes (termCell nb) e re := by
  induction h with
  | root => exact ⟨.root, raw, hr⟩
  | child hb hn hc ih =>
    obtain ⟨hb', re, hre⟩ := ih
    obtain ⟨y, hy⟩ : ∃ y, termCell nb _ = some y := by cases hre <;> exact ⟨_, ‹_›⟩
    rw [hx.cells _ _ hy] at hn
    cases hn
    exact ⟨.child hb' hy hc, RawTermDenotes.child_raw hre hy hc⟩

/-- The roots of a declared row are closed terms. -/
theorem EnvOK.root_closed {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) {m : U32} {d : env.Decl}
    (hd : lookupDeclInMap ev.decls m = Result.ok (some d)) {root : U32} (hroot : root ∈ declRoots d) :
    TermClosed t root := by
  have hrow : rows m = some d := by
    have := hE.table.map m
    rw [hd] at this
    exact (Result.ok_injective this).symm
  unfold declRoots at hroot
  rcases List.mem_cons.mp hroot with rfl | hroot
  · exact hE.tyClosed m d hrow
  · cases hk : d.kind <;> simp only [hk, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hroot
    case Definition v hints => rw [hroot]; exact (hE.valueClosed m d v hints hrow hk).toTermClosed
    case Recursor np ni nm nmin rules k ind =>
      obtain ⟨r, hr, rfl⟩ := hroot
      exact hE.rhsClosed m d np ni nm nmin rules k ind r hrow hk hr

/-- The declarations stay closed while the node arena grows. -/
theorem DeclsClosed.grow {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : DeclsClosed t ev) (hE : EnvOK t ev ctx rows)
    (hx : TermArenasExtend t.scope t'.scope) : DeclsClosed t' ev := by
  have hroot : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ root ∈ declRoots d,
      ∃ raw, RawTermDenotes (termCell t.scope) root raw := fun m d hd root hr =>
    let ⟨raw, hraw, _⟩ := hE.root_closed hd hr
    ⟨raw, hraw⟩
  have hback : ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ e x,
      NodeBelow (termCell t'.scope) root e → termCell t'.scope e.val = some x →
      NodeBelow (termCell t.scope) root e ∧ termCell t.scope e.val = some x := by
    intro m d hd root hr e x hb hc
    obtain ⟨raw, hraw⟩ := hroot m d hd root hr
    obtain ⟨hb', re, hre⟩ := nodeBelow_back hx hraw hb
    obtain ⟨y, hy⟩ : ∃ y, termCell t.scope e.val = some y := by cases hre <;> exact ⟨_, ‹_›⟩
    rw [hx.cells _ _ hy] at hc
    cases hc
    exact ⟨hb', hy⟩
  refine ⟨h.partialShape, fun m d hd root hr n hn => ?_, h.blockMeta, fun m d hd root hr e k hb hc => ?_,
    fun m d hd root hr e x hb hc => ?_, fun m d hd root hr e x hb hc => ?_⟩
  · obtain ⟨raw, hraw⟩ := hroot m d hd root hr
    exact h.consts m d hd root hr n (constReach_back hx hn hraw)
  · obtain ⟨hb', hc'⟩ := hback m d hd root hr e _ hb hc
    exact h.nat m d hd root hr e k hb' hc'
  · obtain ⟨hb', hc'⟩ := hback m d hd root hr e _ hb hc
    exact h.str m d hd root hr e x hb' hc'
  · obtain ⟨hb', hc'⟩ := hback m d hd root hr e _ hb hc
    exact h.byteArray m d hd root hr e x hb' hc'

/-! ### The request of a pass -/

private theorem keep_native {s s' : nbe.Store} {k : nbe.Known}
    (h : nbe.Store.keep_verdicts_for s k = Result.ok s') :
    s'.native = s.native ∨ s'.native.contents.entries = [] := by
  unfold nbe.Store.keep_verdicts_for at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    right
    simp only [std.collections.hash.map.HashMap.clear] at hhm
    cases Result.ok_injective hhm
    rfl
  · cases Result.ok_injective h
    exact .inl rfl

private theorem engine_new_store {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen} {ev : env.Environment}
    {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (h : nbe.Engine.new cfg t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.wanted = none ∧ (en.s.native = s.native ∨ en.s.native.contents.entries = []) := by
  unfold nbe.Engine.new at h
  unwind h using [keep_native]
  all_goals
    cases Result.ok_injective h
    exact ⟨rfl, by assumption⟩

/-- A fresh engine requests no native operation. -/
theorem engine_new_wanted {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen} {ev : env.Environment}
    {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {en : nbe.Engine}
    (h : nbe.Engine.new cfg t frozen ev ctx s params unsafe_ partial_ = Result.ok en) : en.wanted = none := by
  exact (engine_new_store h).1

theorem QueryChecker.wanted {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms} {s : nbe.Store}
    {ck : check.Checker} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (hq : QueryChecker mask ev params t s ck) : ck.en.wanted = none := by
  obtain ⟨_, v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck
  obtain ⟨s1, -, hck⟩ := bind_eq_ok hck
  obtain ⟨e, he, hck⟩ := bind_eq_ok hck
  cases Result.ok_injective hck
  exact (engine_new_store he).1

/-- A query pass starts with the verdict map it is given, or with an empty one. -/
theorem QueryChecker.receipts {ev : env.Environment} {params : alloc.vec.Vec U32} {t : term.Terms}
    {s : nbe.Store} {ck : check.Checker} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} (hq : QueryChecker mask ev params t s ck)
    (hv : VerdictsOK t ev synthetic.Context.LIVE s.native) :
    VerdictsOK t ev synthetic.Context.LIVE ck.en.s.native := by
  obtain ⟨_, v, ck0, -, hck, rfl⟩ := hq
  unfold check.Checker.new check.Checker.with_safety at hck
  obtain ⟨s1, hs1, hck⟩ := bind_eq_ok hck
  obtain ⟨e, he, hck⟩ := bind_eq_ok hck
  cases Result.ok_injective hck
  have hn1 : s1.native = s.native := by
    unfold nbe.Store.new_local_context at hs1
    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1
    rfl
  rcases (engine_new_store he).2 with h | h
  · intro m hm
    exact hv m (by rw [← hn1, ← h]; exact hm)
  · intro m hm
    rw [h] at hm
    cases hm

theorem checker_local_wanted {c c' : check.Checker} {ty x : U32} {val binder : Option U32}
    (h : check.Checker.local c ty val binder = Result.ok (x, c')) : c'.en.wanted = c.en.wanted := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpl, h⟩ := bind_eq_ok h
  have he : e.wanted = c.en.wanted := by
    unfold nbe.Engine.push_local at hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    obtain ⟨_, _, hpl⟩ := bind_eq_ok hpl
    cases Result.ok_injective hpl
    rfl
  cases binder with
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact he
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact he

theorem open_loop0_loop0_wanted (n q : Usize) :
    ∀ (c : check.Checker) (locals : alloc.vec.Vec U32) (e : U32) (i : Usize) out,
      parse.query.open_loop0_loop0 c n locals q e i = Result.ok out →
        (∀ err c', out = Sum.inl (err, c') → c'.en.wanted = c.en.wanted) ∧
        (∀ c' ls' body, out = Sum.inr (c', ls', body) → c'.en.wanted = c.en.wanted) := by
  partial_induct parse.query.open_loop0_loop0
  intro loop ih c locals e i out h
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, lift, bind_ok] at h
    obtain ⟨n1, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h2⟩ := bind_eq_ok h1
    have hs : (∀ err c', s1 = Sum.inr (err, c') → c'.en.wanted = c.en.wanted) ∧
        (∀ c1 ls1 b, s1 = Sum.inl (c1, ls1, b) → c1.en.wanted = c.en.wanted) := by
      cases n1 with
      | Lam ty b =>
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective h3
          obtain ⟨⟨ty1, t1⟩, -, hin1⟩ := bind_eq_ok hin
          obtain ⟨⟨x, ck⟩, hloc, hin2⟩ := bind_eq_ok hin1
          obtain ⟨ls2, -, hin3⟩ := bind_eq_ok hin2
          cases Result.ok_injective hin3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; have hw := checker_local_wanted hloc; exact hw⟩
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective hx
          cases Result.ok_injective h3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; rfl⟩
      | Let ty v b =>
        by_cases hq : q = 0#usize
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨⟨c1, ls1⟩, hin, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective h3
          obtain ⟨⟨ty1, t1⟩, -, hin1⟩ := bind_eq_ok hin
          obtain ⟨⟨v1, t2⟩, -, hin2⟩ := bind_eq_ok hin1
          obtain ⟨⟨x, ck⟩, hloc, hin3⟩ := bind_eq_ok hin2
          obtain ⟨ls2, -, hin4⟩ := bind_eq_ok hin3
          cases Result.ok_injective hin4
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; have hw := checker_local_wanted hloc; exact hw⟩
        · simp only [hq, ↓reduceIte] at hs1
          obtain ⟨_, hx, h3⟩ := bind_eq_ok hs1
          cases Result.ok_injective hx
          cases Result.ok_injective h3
          exact ⟨(fun _ _ h => by cases h), fun _ _ _ h => by cases h; rfl⟩
      | _ =>
        iterate 6 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        exact ⟨(fun _ _ h => by cases h; rfl), fun _ _ _ h => by cases h⟩
    cases s1 with
    | inl p =>
      obtain ⟨c1, ls1, b⟩ := p
      have hw1 := hs.2 c1 ls1 b rfl
      obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ h2
      exact ⟨fun err c' ho => (ih1 err c' ho).trans hw1, fun c' ls' body ho => (ih2 c' ls' body ho).trans hw1⟩
    | inr p =>
      obtain ⟨err, c'⟩ := p
      have hw := hs.1 err c' rfl
      cases Result.ok_injective h2
      exact ⟨(fun _ _ ho => by cases ho; exact hw), fun _ _ _ ho => by cases ho⟩
  · simp only [hlt, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨(fun _ _ ho => by cases ho), fun _ _ _ ho => by cases ho; rfl⟩

theorem open_loop0_wanted (n : Usize) :
    ∀ (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)) (c : check.Checker)
      (locals bodies : alloc.vec.Vec U32) out,
      parse.query.open_loop0 iter c n locals bodies = Result.ok out → out.2.en.wanted = c.en.wanted := by
  partial_induct parse.query.open_loop0
  intro loop ih iter c locals bodies out h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h1; rfl
  | some p =>
    obtain ⟨q, e⟩ := p
    obtain ⟨sm, hs, h2⟩ := bind_eq_ok h1
    have hw := open_loop0_loop0_wanted n q _ _ _ _ _ hs
    cases sm with
    | inl p1 =>
      obtain ⟨e1, c1⟩ := p1
      cases Result.ok_injective h2
      exact hw.1 _ _ rfl
    | inr t =>
      obtain ⟨c1, ls1, body⟩ := t
      obtain ⟨⟨i, t1⟩, -, h3⟩ := bind_eq_ok h2
      obtain ⟨bs1, -, h4⟩ := bind_eq_ok h3
      exact (ih _ _ _ _ _ h4).trans (show c1.en.wanted = c.en.wanted from hw.2 c1 ls1 body rfl)

/-- `open` requests no native operation of its own. -/
theorem open_wanted {ck ck' : check.Checker} {es : Slice U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (h : parse.query.open ck es n = Result.ok (r, ck')) : ck'.en.wanted = ck.en.wanted := by
  unfold parse.query.open at h
  obtain ⟨it, -, h1⟩ := bind_eq_ok h
  obtain ⟨en, -, h2⟩ := bind_eq_ok h1
  exact open_loop0_wanted n _ _ _ _ _ h2

/-! ### A pass that requests an authorization -/

/-- The operands of a query. -/
def queryOperands : parse.query.Query → List U32
  | .Whnf e => [e]
  | .Infer e => [e]
  | .DefEq a b => [a, b]

private theorem openSteps_first_len {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32}
    {e body : U32} {k : Nat} (hs : OpenSteps q c ls e k c' ls' body) (hq : q = 0#usize) :
    ls'.val.length = ls.val.length + k := by
  induction hs with
  | done => simp
  | varFirst _ _ _ _ hpush _ ih => rw [ih, Leap.Refinement.Models.vec_push_val hpush]; simp; omega
  | letFirst _ _ _ _ _ hpush _ ih => rw [ih, Leap.Refinement.Models.vec_push_val hpush]; simp; omega
  | varLater hq0 => exact absurd hq hq0
  | letLater hq0 => exact absurd hq hq0

private theorem openedBinders_varOK {sc : scope_backend.Storage} {L : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)} {xs : List U32},
      OpenedBinders (termCell sc) args p bs ids zs →
      (∀ k z, zs[k]? = some z → L.val[p + k]? = some z) →
      List.Forall₂ (fun (x i : U32) => termCell sc x.val = some (.Free i)) xs ids →
      ∃ ps, List.Forall₂ (VarOK sc L) xs ps
  | _, _, [], [], [], _, _, _, hx => by cases hx; exact ⟨[], .nil⟩
  | _, p, b :: _, i :: _, z :: _, _, ⟨hi, hb, hrest⟩, hL, hx => by
    cases hx with
    | cons hx0 hxs =>
      obtain ⟨ps, hps⟩ := openedBinders_varOK hrest (fun k z' hz => by
        have := hL (k + 1) z' (by simpa using hz)
        rwa [show p + (k + 1) = p + 1 + k by omega] at this) hxs
      have hz0 : L.val[i.val]? = some z := by rw [hi]; simpa using hL 0 z (by simp)
      obtain ⟨rt', hrt'⟩ : ∃ rt', RawTermDenotes (termCell sc) z.1 rt' := by
        cases b with
        | inl t => obtain ⟨-, rt, -, h⟩ := hb; exact ⟨_, h⟩
        | inr tv => obtain ⟨rt, rv, v1, -, -, h, -⟩ := hb; exact ⟨_, h⟩
      exact ⟨(i, rt') :: ps, .cons ⟨z.1, z.2, hx0, hz0, hrt'⟩ hps⟩

/-- Opening a query's single operand: its body lies in the opened store, and closing a later checker's term over the
opened locals is a checker step. -/
theorem retry_open_first {G : Ghost} {Δ : Ctx} {ck ck1 : check.Checker} {e : U32}
    {n : Usize} {ls bs : alloc.vec.Vec U32} {ta : RawTerm}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (hloc : ck.en.locals.val = []) (hta : RawTermDenotes (termCell ck.en.t.scope) e ta)
    (hrun : OpenRun n ck (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) (e :: List.nil) 0#usize ck1 ls bs) :
    ∃ r, bs.val = [r] ∧ QuotePost .full rows G Δ ck.en ck1.en G ∧ r.val < termLen ck1.en.t.scope ∧
      ∀ {G2 : Ghost} {ck2 ck3 : check.Checker} {w0 w : U32} {lam : Bool},
        QuotePost .full rows G Δ ck1.en ck2.en G2 → ck2.en.locals = ck1.en.locals → w0.val < termLen ck2.en.t.scope → ls.val ≠ [] →
        check.Checker.bind ck2 (alloc.vec.Vec.deref ls) w0 lam = Result.ok (w, ck3) →
        QuotePost .full rows G2 Δ ck2.en ck3.en G2 := by
  have hn : n.val < 2 ^ 32 := OpenRun.count_lt hinv ho hta hrun
  obtain ⟨hpost, -, fs', gs', -, hgs'⟩ :=
    openRun_post hrun hinv ho (.cons hta .nil) .nil .nil (fun h => absurd rfl h)
  cases hrun with
  | @cons _ _ _ _ _ _ q' c1 ls1 body r t1 bs1 _ _ _ hs hsub hpush _ hrest =>
    have hbs : bs1.val = [r] := by rw [Leap.Refinement.Models.vec_push_val hpush]; rfl
    cases hrest
    rw [hbs] at hgs'
    obtain _ | ⟨hr, -⟩ := hgs'
    have hlt : r.val < termLen ({ c1.en with t := t1 } : nbe.Engine).t.scope := by
      obtain ⟨x, hx⟩ : ∃ x, termCell ({ c1.en with t := t1 } : nbe.Engine).t.scope r.val = some x := by
        cases hr <;> exact ⟨_, ‹_›⟩
      exact termCell_some_lt hpost.outer.store.terms.store.packed hx
    refine ⟨r, hbs, hpost, hlt, ?_⟩
    intro G2 ck2 ck3 w0 w lam hq2 hl2 hw0 hlsne hb
    obtain ⟨hp1, -, hl1, tb, fs1, hb1, hfs1⟩ :=
      openSteps_post hs hinv ho hta .nil (fun h => absurd rfl h)
    have hdv : (alloc.vec.Vec.deref ls).val = ls.val := by simp [alloc.vec.Vec.deref, Slice.from_val]
    obtain ⟨hq, -⟩ := subst_many_post (values := alloc.vec.Vec.deref ls) hp1.inv hp1.outer
      (by rw [hdv]; exact hl1) hb1 (by rw [hdv]; exact hfs1) hsub
    obtain ⟨bs0, xs, ids, zs, -, hls1, hloc1, hxs, hob⟩ :=
      openSteps_first hs hinv ho hta .nil (fun h => absurd rfl h) rfl
    rw [hloc] at hob hloc1
    simp only [List.nil_append] at hloc1
    have hnew : (alloc.vec.Vec.new U32).val = [] := rfl
    rw [hnew, List.nil_append] at hls1
    obtain ⟨ps, hps⟩ := openedBinders_varOK (L := c1.en.locals) hob
      (fun k z hz => by rw [hloc1]; simpa using hz) hxs
    have hx := hq.xN.trans hq2.xN
    have hlen := openSteps_first_len hs rfl
    rw [hnew, List.length_nil, Nat.zero_add] at hlen
    obtain ⟨hil, hzl⟩ := hob.length
    have hxl := hxs.length_eq
    have hloc2 : ck2.en.locals.val ≠ [] := by
      rw [hl2]
      change c1.en.locals.val ≠ []
      rw [hloc1]
      intro hz
      apply hlsne
      rw [hls1]
      apply List.eq_nil_of_length_eq_zero
      rw [hxl, hil, ← hzl, hz]
      rfl
    have hfor : List.Forall₂ (VarOK ck2.en.t.scope ck2.en.locals) (alloc.vec.Vec.deref ls).val ps := by
      rw [hdv, hls1, hl2]
      exact hps.imp fun _ _ h => h.mono hx
    obtain ⟨rb, hrb⟩ := hq2.outer.decodes hw0
    exact (checker_bind_post (G := G2) hq2.inv hq2.outer hloc2 hfor
      (by rw [hdv, hlen]; exact hn) hrb hb).1

/-- A pass that requests an authorization is a checker step, whatever its answer. Its `open` requests nothing, so
it opened its operands, and every later step is a checker step on every verdict. -/
theorem answer_retry_post {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker}
    {q : parse.query.Query} {n : Usize} {r : core.result.Result parse.query.Answer (error_ast.Error error.Diagnostic)}
    {op : U32} (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en) (hloc : ck.en.locals.val = []) (hw : ck.en.wanted = none)
    (hd : ck.en.d = 0#u32)
    (hops : ∀ x ∈ queryOperands q, x.val < termLen ck.en.t.scope)
    (h : parse.query.answer ck q n = Result.ok (r, ck')) (hw' : ck'.en.wanted = some op) :
    ∃ G', QuotePost .full rows G Δ ck.en ck'.en G' := by
  unfold parse.query.answer at h
  cases q
  case DefEq a b =>
    obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      rw [open_wanted hop, hw] at hw'
      cases hw'
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hop
      have hslv : sl.val = a :: b :: List.nil := by
        rw [← Result.ok_injective hsl]
        rfl
      rw [hslv] at hrun
      obtain ⟨ta, hta⟩ := ho.decodes (hops a (by simp [queryOperands]))
      obtain ⟨tb, htb⟩ := ho.decodes (hops b (by simp [queryOperands]))
      obtain ⟨hp1, -, -, -⟩ := openRun_post hrun hinv ho (tes := [ta, tb]) (.cons hta (.cons htb .nil))
        .nil .nil (fun h => absurd rfl h)
      obtain ⟨_, -, h3⟩ := bind_eq_ok h2
      obtain ⟨_, -, h4⟩ := bind_eq_ok h3
      obtain ⟨⟨r3, c3⟩, hdq, h5⟩ := bind_eq_ok h4
      obtain ⟨G2, p2, -⟩ := defeq_frameIn (A := (some .full)) hp1.inv (hp1.outer.toIn (some .full)) hdq
      cases r3 <;>
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
        exact ⟨G2, hp1.trans p2.toQuotePost⟩
  all_goals
    rename_i e
    obtain ⟨sl, hsl, h1⟩ := bind_eq_ok h
    obtain ⟨⟨r2, c2⟩, hop, h2⟩ := bind_eq_ok h1
    cases r2 with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h2)
      rw [open_wanted hop, hw] at hw'
      cases hw'
    | Ok p =>
      obtain ⟨ls, bs⟩ := p
      have hrun := open_ok hop
      have hslv : sl.val = e :: List.nil := by
        rw [← Result.ok_injective hsl]
        rfl
      rw [hslv] at hrun
      obtain ⟨ta, hta⟩ := ho.decodes (hops e (by simp [queryOperands]))
      obtain ⟨r1, hbs, hp1, hr1, hbindF⟩ := retry_open_first hinv ho hloc hta hrun
      obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
      have e2 := vec_index_usize_val hi2
      rw [hbs] at e2
      obtain rfl : r1 = i2 := by simpa using e2
      obtain ⟨⟨r3, c3⟩, hstep, h4⟩ := bind_eq_ok h3
      first
        | change check.Checker.reduce c2 r1 = _ at hstep
          obtain ⟨G2, p2, -, hok2⟩ := reduce_frameIn (A := some .full) hp1.inv (hp1.outer.toIn (some .full)) hr1 hstep
        | obtain ⟨raw, read⟩ := hp1.outer.decodes hr1
          obtain ⟨G2, p2, hok2⟩ := infer_query_frameIn (A := some .full) hp1.inv (hp1.outer.toIn (some .full))
            (hp1.d.trans hd) read hstep
      have q2 := p2.toQuotePost
      cases r3 with
      | Err _ =>
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h4)
        exact ⟨G2, hp1.trans q2⟩
      | Ok w0 =>
        obtain ⟨rLv, -, h5⟩ := bind_eq_ok h4
        cases rLv with
        | Err _ =>
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
          exact ⟨G2, hp1.trans q2⟩
        | Ok u =>
          obtain ⟨b, hb, h6⟩ := bind_eq_ok h5
          have hbv : b = ls.val.isEmpty := by
            simp only [alloc.vec.Vec.is_empty] at hb
            exact (Result.ok_injective hb).symm
          split at h6
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h6)
            exact ⟨G2, hp1.trans q2⟩
          · rename_i hb0
            obtain ⟨⟨val2, c4⟩, hbind, h7⟩ := bind_eq_ok h6
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h7)
            have hne : ls.val ≠ [] := fun h0 => hb0 (by rw [hbv, h0]; rfl)
            exact ⟨G2, (hp1.trans q2).trans (hbindF q2 p2.sameLocals (hok2 w0 rfl) hne hbind)⟩

/-! ### The passes of a query -/

/-- An authorization that keeps the cells keeps the world read off the terms. -/
theorem staticWorld_of_cells {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hx : TermArenasEq t'.scope t.scope) (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope)
    (hl : arenaCell t'.u.levels = arenaCell t.u.levels) :
    staticWorld t' ev ctx kn = staticWorld t ev ctx kn := by
  have hn := hx.cells_eq hw' hw
  have hm : ∀ n, NativeMatch t' ev ctx n ↔ NativeMatch t ev ctx n := fun n =>
    ⟨NativeMatch.of_equal_cells hx.symm hw' hw hl.symm, NativeMatch.of_equal_cells hx hw hw' hl⟩
  unfold staticWorld
  rw [hn, hl]
  rw [show NativeMatch t' ev ctx = NativeMatch t ev ctx from funext (fun n => propext (hm n))]

/-- What a query pass needs of its terms and store: the term store's and environment's invariants, closed
declarations, receipts for the verdict map and a store invariant in the world read off the terms. -/
structure QueryState (rows : U32 → Option env.Decl) (ev : env.Environment) (kn : nbe.Known) (t : term.Terms)
    (s : nbe.Store) : Prop where
  store : StoreOK t.u.levels t.scope
  levels : LevelArenaWF t.u.levels
  inst : InstOK t
  env : EnvOK t ev synthetic.Context.LIVE rows
  closed : DeclsClosed t ev
  receipts : VerdictsOK t ev synthetic.Context.LIVE s.native
  inv : ∃ G, StoreInv (staticWorld t ev synthetic.Context.LIVE kn) G s ev

/-- A store seeded with a verdict map satisfies the store invariant in every world that authorizes the map. -/
theorem with_verdicts_storeInv {known : nbe.Known} {hm : NativeVerdicts} {s : nbe.Store}
    (hs : nbe.Store.with_verdicts known hm = Result.ok s) {W : Nbe.World} {ev : env.Environment}
    (hn : NativeOK W ⟨s, ev⟩) : StoreInv W Ghost.init s ev := by
  unfold nbe.Store.with_verdicts at hs
  obtain ⟨fresh, hdef, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  have inv := (store_default_inv (W := W) (env := ev) hdef).1
  exact inv.transport (hnat := hn) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid

/-- The first pass of a query starts from the post-guard input's terms and the store its guards seed, which
satisfy what a query pass needs when the input's terms, environment and holders do. -/
theorem QueryStart.state {inp ready : parse.Input} {q : parse.query.Query} {store : nbe.Store}
    (start : QueryStart inp q ready store) (hok : StoreOK ready.t.u.levels ready.t.scope)
    (hlw : LevelArenaWF ready.t.u.levels) (hinst : InstOK ready.t)
    (hE : EnvOK ready.t ready.env synthetic.Context.LIVE rows) (hc : DeclsClosed ready.t ready.env)
    (base : HolderOK ready.t ready.env ready.base_verdicts.1 ready.base_verdicts.2)
    (pool : ∀ s ∈ ready.stores.val, HolderOK ready.t ready.env s.verdict_known s.native) :
    ∃ kn, nbe.Known.new ready.env synthetic.Context.LIVE = Result.ok kn ∧
      KnownResolutions ready.env synthetic.Context.LIVE kn ∧ QueryState rows ready.env kn ready.t store := by
  have receipts := start.verdicts base pool
  obtain ⟨_, known, _, _, _, hk, _, hs⟩ := start
  exact ⟨known, hk, knownResolutions_of_live_known hk, hok, hlw, hinst, hE, hc, receipts, Ghost.init,
    with_verdicts_storeInv hs (VerdictsOK.nativeOK_static receipts)⟩

end Layered.Check
