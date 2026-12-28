import Layered.Nbe.Physical.KeyEnv
import Layered.Nbe.Physical.WideScan
import Layered.Nbe.Physical.WideSuffix

/-! # Selection and installation of a wide inference key -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Models

namespace Layered.Nbe.Physical.WideKey

private noncomputable abbrev compareHandles (en : nbe.Engine) (node : nbe.EnvNode)
    (n : Usize) (values : Slice nbe.V) : Result Bool :=
  if n = 1#usize then do
      let v ← Slice.index_usize values 0#usize
      nbe.V.Insts.CoreCmpPartialEqV.eq node.value v
    else do
      let i ← nbe.EnvNode.frame_start node
      let start ← lift (UScalar.cast .Usize i)
      let stop ← lift (Usize.wrapping_add start n)
      let slice ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V)
        en.s.frame_values { start, «end» := stop }
      core.slice.cmp.PartialEqSlice.eq nbe.V.Insts.CoreCmpPartialEqV slice values

/-- A hash finds a candidate only. Equality of the actual slice supplies every
captured handle, or the inline value when the slice has length one. -/
private theorem captured_eq {en : nbe.Engine} {node : nbe.EnvNode} {n : Usize} {values : Slice nbe.V}
    (size : values.val.length = n.val)
    (framed : frameWord node.link ≠ nbe.NONE)
    (sparse : isDenseFrameWord (frameWord node.link) = false)
    (run : compareHandles en node n values = ok true) :
    (values.val.length = 1 → values.val = [node.value]) ∧
    (values.val.length ≠ 1 → ∀ k (hk : k < values.val.length),
      en.s.frame_values.val[(frameWord node.link).val + k]? = some (values.val[k]'hk)) := by
  unfold compareHandles at run
  split at run
  · rename_i single
    subst n
    have length : values.val.length = 1 := size
    obtain ⟨v, atZero, run⟩ := bind_eq_ok run
    unfold nbe.V.Insts.CoreCmpPartialEqV.eq at run
    have same : node.value = v := of_decide_eq_true (Result.ok_injective run)
    refine ⟨fun _ => ?_, fun h => False.elim (h length)⟩
    rw [same]
    unfold Slice.index_usize at atZero
    split at atZero
    · simp at atZero
    · rename_i read
      cases Result.ok_injective atZero
      obtain ⟨u, eq⟩ := List.length_eq_one_iff.mp length
      rw [eq]
      simpa [eq] using read
  · rename_i many
    have ne : values.val.length ≠ 1 := fun h =>
      many (UScalar.eq_of_val_eq (size.symm.trans h))
    obtain ⟨i, first, run⟩ := bind_eq_ok run
    have index := env_node_sparse_frame_start_spec first framed sparse
    subst i
    simp only [lift, bind_ok] at run
    obtain ⟨slice, take, run⟩ := bind_eq_ok run
    have same := slice_v_eq_true run
    obtain ⟨_, _, _, atIndex⟩ := vec_index_range_eq_k take
    refine ⟨fun h => False.elim (ne h), fun _ k hk => ?_⟩
    have found := atIndex k (by rw [same]; exact hk)
    rw [cast_u32_usize_val] at found
    simpa [same] using found

private theorem reuse {W G Δ en} {source target parent : nbe.EnvId} {σ τ : CEnv}
    {old : nbe.EnvNode} {n : Usize} {values : Slice nbe.V} {mask : U64} {e : U32}
    (inv : Inv W G Δ en) (read : EnvRep (EngineRd en) source σ)
    (allow : (G.handles.env source).Allows Δ) (entry : WideFrameEntry G (EngineRd en) target)
    (atId : (EngineRd en).envAt target = some (Rd.EnvCore.ofNode old))
    (sub : (EngineRd en).SubstOptReads old.subst σ.substOpt) (len : old.len.val = σ.cells.length)
    (par : EnvRep (EngineRd en) parent τ) (tail : τ.cells = σ.cells.drop 64)
    (suffix : UsableBy (G.handles.env source) (G.handles.env parent))
    (sameParent : nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq old.parent parent = ok true)
    (sameMask : old.presence = mask) (cover : WordCovers W e mask.val)
    (count : values.val.length = n.val) (size : values.val.length = (maskIndices 64 mask.val).length)
    (cells : ∀ k (hk : k < values.val.length),
      EnvHasCell (EngineRd en) source ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk))
    (same : compareHandles en old n values = ok true) :
    EnvRep (EngineRd en) target (wideWindow σ mask.val) ∧
      Agree W e (wideWindow σ mask.val) σ ∧
      UsableBy (G.handles.env source) (G.handles.env target) := by
  unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at sameParent
  have parents : old.parent = parent := of_decide_eq_true (Result.ok_injective sameParent)
  subst parent
  subst mask
  have layout : frameWord old.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord old.link) = false := by
    obtain ⟨_, _, _, _, found, _, _, framed, sparse, _⟩ := entry
    cases Option.some.inj (found.symm.trans atId)
    exact ⟨framed, sparse⟩
  obtain ⟨one, many⟩ := captured_eq (en := en) (node := old) count layout.1 layout.2 same
  obtain ⟨rep, usable⟩ := wideWindow_hit (captured := values.val) inv.envOrigin read allow entry atId
    sub len par tail suffix size cells one many
  exact ⟨rep, cover.agree σ, usable⟩

/-- The scan chooses how many bits may be dropped. Soundness only needs the
engine unchanged, since OR with the remaining bits preserves coverage. -/
theorem leading_run :
    ∀ (en : nbe.Engine) (i e : U32) (node : nbe.EnvNode) (n : U32) (world : env.Environment) (ctx : synthetic.Context)
      (out : nbe.Engine) (k : U32),
      nbe.Engine.wide_key_loop en i e node n world ctx = ok (out, k) → out = en := by
  partial_induct nbe.Engine.wide_key_loop
  intro rec ih en i e node n world ctx out k run
  dsimp only at run
  obtain ⟨step, choose, run⟩ := bind_eq_ok run
  split at choose
  · obtain ⟨_, _, choose⟩ := bind_eq_ok choose
    obtain ⟨_, _, choose⟩ := bind_eq_ok choose
    obtain ⟨next, _, choose⟩ := bind_eq_ok choose
    cases next with
    | inl =>
      obtain ⟨_, _, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      exact ih _ _ _ _ _ _ _ _ _ run
    | inr =>
      cases Result.ok_injective choose
      exact (Prod.mk.inj (Result.ok_injective run)).1.symm
  · cases Result.ok_injective choose
    exact (Prod.mk.inj (Result.ok_injective run)).1.symm

theorem sparse_trial {en out : nbe.Engine} {parent id : nbe.EnvId} {len sub start : U32}
    {mask : U64} {inlineVal : nbe.V}
    (run : nbe.Engine.sparse_frame en parent len sub mask start inlineVal = ok (id, out)) :
    out.first_trial_env = en.first_trial_env := by
  unfold nbe.Engine.sparse_frame at run
  iterate 4 obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  rfl

abbrev Prepared := (nbe.Engine × U32 × nbe.V) ⊕
  (core.result.Result nbe.EnvId nbe.Fail × nbe.Engine)

noncomputable abbrev prepareBody (en : nbe.Engine) (n : Usize) (values : Slice nbe.V) :
    Result Prepared :=
  if n = 1#usize then do
      let v ← Slice.index_usize values 0#usize
      ok (Sum.inl (en, 0#u32, v))
    else do
      let (r, next) ← nbe.Engine.frame_start en
      match r with
      | .Ok start =>
        let slots ← alloc.vec.Vec.extend_from_slice nbe.V.Insts.CoreCloneClone next.s.frame_values values
        ok (Sum.inl ({ next with s := { next.s with frame_values := slots } }, start, nbe.UNUSED))
      | .Err f => ok (Sum.inr (core.result.Result.Err f, next))

theorem prepare {W G Δ en} {values : Slice nbe.V} {n : Usize} {out : Prepared}
    (inv : Inv W G Δ en) (size : values.val.length = n.val)
    (run : prepareBody en n values = ok out) :
    match out with
    | .inl (next, start, inlineVal) =>
      EnginePost W G Δ en next G ∧ next.first_trial_env = en.first_trial_env ∧ start.val < 2 ^ 30 ∧
      (values.val.length = 1 → values.val = [inlineVal]) ∧
      (values.val.length ≠ 1 → ∀ k (hk : k < values.val.length),
        next.s.frame_values.val[start.val + k]? = some (values.val[k]'hk))
    | .inr (r, next) => EnginePost W G Δ en next G ∧ ∃ f, r = core.result.Result.Err f ∧ FailureIn W G Δ next f := by
  unfold prepareBody at run
  split at run
  · rename_i single
    subst n
    have length : values.val.length = 1 := size
    obtain ⟨_, atZero, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    refine ⟨.refl inv, rfl, by decide, fun _ => ?_, fun h => False.elim (h length)⟩
    unfold Slice.index_usize at atZero
    split at atZero
    · simp at atZero
    · rename_i read
      cases Result.ok_injective atZero
      obtain ⟨_, eq⟩ := List.length_eq_one_iff.mp length
      rw [eq]
      simpa [eq] using read
  · rename_i many
    have ne : values.val.length ≠ 1 := fun h =>
      many (UScalar.eq_of_val_eq (size.symm.trans h))
    obtain ⟨⟨r, next⟩, loc, finish⟩ := bind_eq_ok run
    have spec := frame_start_spec inv loc
    cases r with
    | Err f =>
      cases Result.ok_injective finish
      exact ⟨spec.1, f, rfl, spec.2⟩
    | Ok start =>
      obtain ⟨eq, position⟩ := spec
      subst next
      obtain ⟨slots, appended, returned⟩ := bind_eq_ok finish
      cases Result.ok_injective returned
      obtain ⟨pos, small⟩ := frame_id_spec position
      have stored := vec_extend_from_slice_v appended
      refine ⟨inv.appendCaptures stored, rfl, small, fun h => False.elim (ne h), fun _ k hk => ?_⟩
      change slots.val[start.val + k]? = _
      have base : start.val = en.s.frame_values.val.length := by simpa [alloc.vec.Vec.len] using pos
      rw [stored, base, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hk]

theorem unchanged {W G G' Δ en out} {env : nbe.EnvId} {σ : CEnv} {e : U32}
    (post : EnginePost W G Δ en out G') (read : EnvRep (EngineRd en) env σ) :
    FastKeyOk W G Δ en env e σ (.Ok env) out := by
  refine ⟨G', post, σ, read.mono post.ext, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ h => h⟩,
    fun _ h => h, ?_⟩
  rw [post.ghost.envOrigin read]
  exact .refl _

theorem previous {W G G' Δ en mid out} {env : nbe.EnvId} {σ : CEnv} {e : U32}
    {r : core.result.Result nbe.EnvId nbe.Fail}
    (post : EnginePost W G Δ en mid G') (read : EnvRep (EngineRd en) env σ)
    (key : FastKeyOk W G' Δ mid env e σ r out) : FastKeyOk W G Δ en env e σ r out := by
  obtain ⟨G'', tail, result⟩ := key
  refine ⟨G'', post.trans tail, ?_⟩
  rw [post.ghost.envOrigin read] at result
  exact result

theorem projected {W G G' Δ en out} {env id : nbe.EnvId} {σ : CEnv} {e : U32} {mask : Nat}
    (post : EnginePost W G Δ en out G')
    (read : EnvRep (EngineRd out) id (wideWindow σ mask))
    (cover : WordCovers W e mask)
    (use : UsableBy (G.handles.env env) (G'.handles.env id)) :
    FastKeyOk W G Δ en env e σ (.Ok id) out := by
  have rest := wideWindow_restricts σ mask
  exact ⟨G', post, _, read, cover.agree σ, rest, fun _ h => CEnv.Below.of_restricts rest h, use⟩

noncomputable abbrev registerSource (en : nbe.Engine) (env id parent : nbe.EnvId) (hash : U32) :
    Result (core.result.Result nbe.EnvId nbe.Fail × nbe.Engine) := do
      let (o, put) ← core.option.Option.as_mut en.s.wide
      let (table, wrap) ← core.option.Option.unwrapMut0T0 o
      let (result, updated, usage, budget) ←
        nbe.wide.WideReads.remember_frame table parent hash id en.s.support en.budget
      match result with
      | .Ok stored =>
        if stored then
          ok (core.result.Result.Ok id,
            { en with s := { en.s with wide := put (wrap updated), support := usage }, budget })
        else
          ok (core.result.Result.Ok env,
            { en with s := { en.s with wide := put (wrap updated), support := usage }, budget })
      | .Err err =>
        let (f, failed) ← nbe.Engine.fail
          (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic)
          { en with s := { en.s with wide := put (wrap updated), support := usage }, budget } err
        ok (core.result.Result.Err f, failed)

/-- A declined or interrupted registration retains the appended frame and all
its readings. The index receives a new entry only on a successful insertion. -/
private theorem register {W G Δ en out} {env id parent : nbe.EnvId} {σ : CEnv}
    {e : U32} {mask : Nat} {hash : U32} {r : core.result.Result nbe.EnvId nbe.Fail}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (source : EnvRep (EngineRd en) env σ) (entry : WideFrameEntry G (EngineRd en) id)
    (read : EnvRep (EngineRd en) id (wideWindow σ mask)) (cover : WordCovers W e mask)
    (use : UsableBy (G.handles.env env) (G.handles.env id))
    (run : registerSource en env id parent hash = ok (r, out)) :
    FastKeyOk W G Δ en env e σ r out := by
  unfold registerSource at run
  cases table : en.s.wide with
  | none => simp [table, core.option.Option.as_mut, core.option.Option.unwrapMut0T0] at run
  | some t =>
    simp only [table, core.option.Option.as_mut, core.option.Option.unwrapMut0T0, bind_ok] at run
    obtain ⟨_, unwrapped, run⟩ := bind_eq_ok run
    cases Result.ok_injective unwrapped
    obtain ⟨⟨result, next, usage, budget⟩, write, run⟩ := bind_eq_ok run
    have valid := inv.cache.wide
    rw [table] at valid
    have post := inv.setSupport (some next) usage en.s.speculative budget
      (valid.remember entry write) (.inr ⟨idle, trial⟩)
    cases result with
    | Err =>
      obtain ⟨⟨_, _⟩, failed, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨G, post.trans (.of_fail post.inv failed), FailureIn.of_plain (fail_from_diag_plain failed)⟩
    | Ok stored =>
      cases stored with
      | false =>
        cases Result.ok_injective run
        exact unchanged post source
      | true =>
        cases Result.ok_injective run
        exact projected post (read.mono post.ext) cover use

theorem installThen {W G Δ en out} {env parent : nbe.EnvId} {σ τ : CEnv}
    {e len subst : U32} {mask : U64} {r : core.result.Result nbe.EnvId nbe.Fail}
    {n : Usize} {values : Slice nbe.V}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (read : EnvRep (EngineRd en) env σ) (allow : (G.handles.env env).Allows Δ)
    (sub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (length : len.val = σ.cells.length) (wide : 64 < len.val)
    (par : EnvRep (EngineRd en) parent τ) (tail : τ.cells = σ.cells.drop 64)
    (suffix : UsableBy (G.handles.env env) (G.handles.env parent))
    (count : values.val.length = n.val)
    (size : values.val.length = (maskIndices 64 mask.val).length)
    (cells : ∀ k (hk : k < values.val.length),
      EnvHasCell (EngineRd en) env ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk))
    {mid after : nbe.Engine} {start : U32} {inlineVal : nbe.V} {id : nbe.EnvId}
    (stage : prepareBody en n values = ok (.inl (mid, start, inlineVal)))
    (append : nbe.Engine.sparse_frame mid parent len subst mask start inlineVal = ok (id, after))
    (registerKey : ∀ {H}, Inv W H Δ after → after.region = none → after.first_trial_env = nbe.NONE →
      EnvRep (EngineRd after) env σ → WideFrameEntry H (EngineRd after) id →
      EnvRep (EngineRd after) id (wideWindow σ mask.val) →
      UsableBy (H.handles.env env) (H.handles.env id) → FastKeyOk W H Δ after env e σ r out) :
    FastKeyOk W G Δ en env e σ r out := by
  obtain ⟨front, noTrial, small, one, many⟩ := prepare inv count stage
  obtain ⟨G', added, entry, rep, origin⟩ :=
    wide_install front.inv (read.mono front.ext) allow (front.ext.substOpt sub)
      length wide (par.mono front.ext) tail suffix size
      (fun k hk => EnvHasCell.mono front.ext (cells k hk)) one many small append
  have post := front.trans added
  have allowed : UsableBy (G'.handles.env env) (G'.handles.env id) := by
    rw [post.ghost.envOrigin read]
    exact origin
  exact previous post read (registerKey post.inv (post.effect.idle idle)
    ((sparse_trial append).trans (noTrial.trans trial)) (read.mono post.ext)
    entry rep allowed)

private theorem install {W G Δ en out} {env parent : nbe.EnvId} {σ τ : CEnv}
    {e len subst : U32} {mask : U64} {hash : U32} {r : core.result.Result nbe.EnvId nbe.Fail}
    {n : Usize} {values : Slice nbe.V}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (read : EnvRep (EngineRd en) env σ) (allow : (G.handles.env env).Allows Δ)
    (sub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (length : len.val = σ.cells.length) (wide : 64 < len.val)
    (par : EnvRep (EngineRd en) parent τ) (tail : τ.cells = σ.cells.drop 64)
    (suffix : UsableBy (G.handles.env env) (G.handles.env parent))
    (cover : WordCovers W e mask.val) (count : values.val.length = n.val)
    (size : values.val.length = (maskIndices 64 mask.val).length)
    (cells : ∀ k (hk : k < values.val.length),
      EnvHasCell (EngineRd en) env ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk))
    (run : (do
      let place ← prepareBody en n values
      match place with
      | .inl t =>
        let (mid, start, inlineVal) := t
        let (id, after) ← nbe.Engine.sparse_frame mid parent len subst mask start inlineVal
        registerSource after env id parent hash
      | .inr p => ok p) = ok (r, out)) :
    FastKeyOk W G Δ en env e σ r out := by
  obtain ⟨place, stage, run⟩ := bind_eq_ok run
  cases place with
  | inr p =>
    cases Result.ok_injective run
    obtain ⟨post, f, rfl, failed⟩ := prepare inv count stage
    exact ⟨G, post, failed⟩
  | inl p =>
    rcases p with ⟨mid, start, inlineVal⟩
    obtain ⟨⟨id, after⟩, append, run⟩ := bind_eq_ok run
    exact installThen inv idle trial read allow sub length wide par tail suffix count size cells
      stage append (fun inv idle trial src entry rep allowed =>
        register inv idle trial src entry rep cover allowed run)

noncomputable abbrev candidateBody (en : nbe.Engine) (env parent id : nbe.EnvId) (len subst : U32)
    (mask : U64) (n : Usize) (values : Slice nbe.V) :
    Result (core.result.Result nbe.EnvId nbe.Fail × nbe.Engine) := do
      let i ← lift (UScalar.cast .Usize id)
      let old ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvNode) en.s.envs i
      let b ← nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq old.parent parent
      if b then
        if old.len = len then
          if old.subst = subst then
            if old.presence = mask then
              let same ← compareHandles en old n values
              if same then ok (core.result.Result.Ok id, en)
              else ok (core.result.Result.Ok env, en)
            else ok (core.result.Result.Ok env, en)
          else ok (core.result.Result.Ok env, en)
        else ok (core.result.Result.Ok env, en)
      else ok (core.result.Result.Ok env, en)

/-- The suffix lookup either checks the candidate or attempts a new frame.
The latter requires a second successful debit before touching the frame store. -/
noncomputable abbrev lookupBody (en : nbe.Engine) (env parent : nbe.EnvId) (len subst : U32)
    (mask : U64) (n : Usize) (values : Slice nbe.V) (hash : U32) (found : Option nbe.EnvId) :
    Result (core.result.Result nbe.EnvId nbe.Fail × nbe.Engine) := do
  match found with
  | none =>
    let (paid, next) ← nbe.Engine.wide_step en
    match paid with
    | .Ok b =>
      if b then
        let place ← prepareBody next n values
        match place with
        | .inl t =>
          let (mid, start, inlineVal) := t
          let (id, after) ← nbe.Engine.sparse_frame mid parent len subst mask start inlineVal
          registerSource after env id parent hash
        | .inr p => ok p
      else ok (core.result.Result.Ok env, next)
    | .Err f => ok (core.result.Result.Err f, next)
  | some id => candidateBody en env parent id len subst mask n values

/-- A bucket hit can still be a hash collision. The candidate must agree on
the parent, length, substitution, mask and every captured handle. -/
theorem candidate {W G Δ en out} {env parent id : nbe.EnvId} {σ τ : CEnv}
    {e len subst : U32} {mask : U64} {r : core.result.Result nbe.EnvId nbe.Fail}
    {n : Usize} {values : Slice nbe.V}
    (inv : Inv W G Δ en) (entry : WideFrameEntry G (EngineRd en) id)
    (read : EnvRep (EngineRd en) env σ) (allow : (G.handles.env env).Allows Δ)
    (sub : (EngineRd en).SubstOptReads subst σ.substOpt) (length : len.val = σ.cells.length)
    (par : EnvRep (EngineRd en) parent τ) (tail : τ.cells = σ.cells.drop 64)
    (suffix : UsableBy (G.handles.env env) (G.handles.env parent))
    (cover : WordCovers W e mask.val) (count : values.val.length = n.val)
    (size : values.val.length = (maskIndices 64 mask.val).length)
    (cells : ∀ k (hk : k < values.val.length),
      EnvHasCell (EngineRd en) env ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk))
    (run : candidateBody en env parent id len subst mask n values = ok (r, out)) :
    FastKeyOk W G Δ en env e σ r out := by
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  cases Result.ok_injective cast
  obtain ⟨old, load, run⟩ := bind_eq_ok run
  have atId := WideSuffix.current_node (en := en) (id := id) load
  obtain ⟨b, sameParent, checks⟩ := bind_eq_ok run
  iterate 4
    split at checks
    case isFalse =>
      cases Result.ok_injective checks
      exact unchanged (.refl inv) read
  rename_i parentOK lengthOK substOK maskOK
  subst b len subst
  obtain ⟨same, compare, checks⟩ := bind_eq_ok checks
  cases same with
  | false =>
    cases Result.ok_injective checks
    exact unchanged (.refl inv) read
  | true =>
    cases Result.ok_injective checks
    obtain ⟨rep, _, use⟩ := reuse inv read allow entry atId sub length par tail suffix sameParent
      maskOK cover count size cells compare
    exact projected (.refl inv) rep cover use

theorem captured {W G Δ en} {env : nbe.EnvId} {σ : CEnv} {node : nbe.EnvNode}
    {mask : U64} {cnt : Usize} {items values : Slice nbe.V}
    (inv : Inv W G Δ en) (read : EnvRep (EngineRd en) env σ) (wide : 64 < σ.cells.length)
    (atId : (EngineRd en).envAt env = some (Rd.EnvCore.ofNode node))
    (collect : nbe.Engine.collect_values_slice en env mask (Array.repeat 64#usize nbe.UNUSED).to_slice =
      ok (.Ok cnt, items))
    (slice : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V))
      ((Array.repeat 64#usize nbe.UNUSED).from_slice items) { «end» := cnt } = ok values) :
    (EngineRd en).SubstOptReads node.subst σ.substOpt ∧ node.len.val = σ.cells.length ∧
    values.val.length = cnt.val ∧ ∃ size : values.val.length = (maskIndices 64 mask.val).length,
      ∀ k (hk : k < values.val.length),
        EnvHasCell (EngineRd en) env ((maskIndices 64 mask.val)[k]'(size ▸ hk)) (values.val[k]'hk) := by
  obtain ⟨_, found, sub, len⟩ := read.nodeOpt
  cases Option.some.inj (found.symm.trans atId)
  refine ⟨sub, len, ?_⟩
  obtain ⟨current, load, eq⟩ := Option.map_eq_some_iff.mp atId
  have length : current.len.val = σ.cells.length :=
    (congrArg (fun x : Rd.EnvCore => x.len.val) eq).trans len
  have small : mask.val < 2 ^ current.len.val :=
    Nat.lt_of_lt_of_le (show mask.val < 2 ^ 64 from mask.hBounds)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have fits : (maskIndices 64 mask.val).length ≤ (64#usize).val := by
    simpa [maskIndices] using List.length_filter_le (mask.val.testBit ·) (List.range 64)
  exact collected_handles inv load small (by decide) fits collect slice

/-- Entry to projection is reached only on an ordinary checked miss. A decline
keeps the original key, including when suffix reconstruction grew the store. -/
theorem wide_key {W G Δ en out} {env : nbe.EnvId} {σ : CEnv} {e : U32}
    {r : core.result.Result nbe.EnvId nbe.Fail}
    (inv : Inv W G Δ en) (idle : en.region = none) (trial : en.first_trial_env = nbe.NONE)
    (read : EnvRep (EngineRd en) env σ) (allow : (G.handles.env env).Allows Δ)
    (wide : 64 < σ.cells.length) (run : nbe.Engine.wide_key en env e = ok (r, out)) :
    FastKeyOk W G Δ en env e σ r out := by
  unfold nbe.Engine.wide_key at run
  obtain ⟨⟨table, usage⟩, init, run⟩ := bind_eq_ok run
  have valid : WideCacheOK W G (EngineRd en) table := by
    split at init
    · obtain ⟨⟨_, _⟩, new, init⟩ := bind_eq_ok init
      cases Result.ok_injective init
      exact WideCacheOK.fresh new
    · cases Result.ok_injective init
      exact inv.cache.wide
  have start := inv.setSupport table usage true en.budget valid (.inr ⟨idle, trial⟩)
  obtain ⟨⟨paid, first⟩, debit, run⟩ := bind_eq_ok run
  obtain ⟨step, trial1, failed⟩ := ScanOK.wide_step start.inv idle trial debit
  have front := start.trans step
  cases paid with
  | Err f =>
    cases Result.ok_injective run
    exact ⟨G, front, failed f rfl⟩
  | Ok b =>
    cases b with
    | false =>
      cases Result.ok_injective run
      exact unchanged front read
    | true =>
      obtain ⟨_, cast, run⟩ := bind_eq_ok run
      cases Result.ok_injective cast
      obtain ⟨node, load, run⟩ := bind_eq_ok run
      have atId := WideSuffix.current_node (en := first) (id := env) load
      obtain ⟨⟨same, k⟩, leading, scan⟩ := bind_eq_ok run
      have eq := leading_run _ _ _ _ _ _ _ _ _ leading
      subst same
      change (if k = 0#u32 then _ else _) = _ at scan
      by_cases zero : k = 0#u32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true zero)] at scan
        cases Result.ok_injective scan
        exact unchanged front read
      rw [ite_eq_right_of_eq_false _ _ (eq_false zero)] at scan
      obtain ⟨⟨word, second⟩, compute, scan⟩ := bind_eq_ok scan
      obtain ⟨scanned, trial2, result⟩ := ScanOK.read_word front.inv (front.effect.idle idle) trial1 compute
      have before := front.trans scanned
      cases word with
      | Err =>
        cases Result.ok_injective scan
        exact ⟨G, before, result⟩
      | Ok o =>
        cases o with
        | none =>
          cases Result.ok_injective scan
          exact unchanged before read
        | some bits =>
          obtain ⟨_, _, scan⟩ := bind_eq_ok scan
          obtain ⟨_, _, scan⟩ := bind_eq_ok scan
          obtain ⟨mask, combine, scan⟩ := bind_eq_ok scan
          have cover : WordCovers W e mask.val := by
            cases Result.ok_injective combine
            rw [UScalar.val_or]
            exact WordCovers.or_right result
          change (if mask = node.presence then _ else _) = _ at scan
          by_cases sameMask : mask = node.presence
          · rw [ite_eq_left_of_eq_true _ _ (eq_true sameMask)] at scan
            cases Result.ok_injective scan
            exact unchanged before read
          rw [ite_eq_right_of_eq_false _ _ (eq_false sameMask)] at scan
          obtain ⟨_, borrow, after⟩ := bind_eq_ok scan
          cases Result.ok_injective borrow
          obtain ⟨⟨n, items⟩, collect, after⟩ := bind_eq_ok after
          cases n with
          | Err =>
            cases Result.ok_injective after
            exact unchanged before read
          | Ok cnt =>
            obtain ⟨⟨choice, third⟩, walk, after⟩ := bind_eq_ok after
            obtain ⟨H, moved, trial3, parentRep⟩ :=
              WideSuffix.suffix before.inv (read.mono before.ext) allow walk
            have post := before.trans moved
            cases choice with
            | none =>
              cases Result.ok_injective after
              exact unchanged post read
            | some parent =>
              obtain ⟨τ, par, tail, suffix⟩ := parentRep parent rfl
              obtain ⟨values, slice, after⟩ := bind_eq_ok after
              obtain ⟨sub, len, count, size, cells⟩ := captured before.inv (read.mono before.ext)
                wide (scanned.ext.envs _ _ atId) collect slice
              obtain ⟨hash, _, after⟩ := bind_eq_ok after
              obtain ⟨_, shared, after⟩ := bind_eq_ok after
              cases Result.ok_injective shared
              obtain ⟨t, unwrap, after⟩ := bind_eq_ok after
              have tableEq : third.s.wide = some t := by
                cases eq : third.s.wide <;> simp [eq, core.option.Option.unwrap, Result.ofOption] at unwrap
                exact congrArg some unwrap
              obtain ⟨found, lookup, after⟩ := bind_eq_ok after
              have origin := post.ghost.envOrigin read
              rw [← origin] at suffix allow
              refine previous post read ?_
              cases found with
              | some id =>
                have valid := post.inv.cache.wide
                rw [tableEq] at valid
                exact candidate post.inv (valid.frame lookup) (read.mono post.ext) allow
                  (moved.ext.substOpt sub) len par tail suffix cover count size
                  (fun k hk => EnvHasCell.mono moved.ext (cells k hk)) after
              | none =>
                obtain ⟨⟨paid, fourth⟩, pay, after⟩ := bind_eq_ok after
                obtain ⟨last, trial4, failure⟩ := ScanOK.wide_step post.inv
                  (post.effect.idle idle) (trial3.trans trial2) pay
                cases paid with
                | Err f =>
                  cases Result.ok_injective after
                  exact ⟨H, last, failure f rfl⟩
                | Ok b =>
                  cases b with
                  | false =>
                    cases Result.ok_injective after
                    exact unchanged last (read.mono post.ext)
                  | true =>
                    refine previous last (read.mono post.ext) ?_
                    have extended := moved.ext.trans last.ext
                    exact install (hash := hash) last.inv ((post.trans last).effect.idle idle) trial4
                      (read.mono (post.trans last).ext) allow (extended.substOpt sub)
                      len (len.symm ▸ wide) (par.mono last.ext) tail suffix cover count size
                      (fun k hk => EnvHasCell.mono extended (cells k hk)) after

/-- The admission countdown is control state. A positive decision implies the
environment really is longer than the window. -/
theorem project {W G Δ en out} {env : nbe.EnvId} {σ : CEnv} {b : Bool}
    (inv : Inv W G Δ en) (read : EnvRep (EngineRd en) env σ)
    (run : nbe.Engine.project_wide en env = ok (b, out)) :
    EnginePost W G Δ en out G ∧ out.region = en.region ∧
    out.first_trial_env = en.first_trial_env ∧ (b = true → 64 < σ.cells.length) := by
  unfold nbe.Engine.project_wide at run
  obtain ⟨_, cast, run⟩ := bind_eq_ok run
  cases Result.ok_injective cast
  obtain ⟨node, load, run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run
    exact ⟨.refl inv, rfl, rfl, fun h => by cases h⟩
  rename_i long
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  refine ⟨inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl inv.trialEvals, rfl, rfl, ?_⟩
  obtain ⟨_, found, _, len⟩ := read.nodeOpt
  cases Option.some.inj (found.symm.trans (WideSuffix.current_node (en := en) (id := env) load))
  rw [← len]
  exact fun _ => Nat.lt_of_not_ge long

end Layered.Nbe.Physical.WideKey
