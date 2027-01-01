import Lean

/-! A proof search runs its rules in saved states of others, whose environments have only the module uses recorded there.
Earlier proofs have recorded the same ones. -/

open Lean Meta Elab Tactic

def simpRule (g : MVarId) : MetaM (List MVarId) := do
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpGoal g ctx (simprocs := #[← Simp.getSimprocs])
  return r.elim [] fun (_, g) => [g]
def inState {α} (s : Meta.SavedState) (x : MetaM α) : MetaM α := do
  let initial ← saveState
  try s.restore; x finally initial.restore
def viaTactic (stx : TSyntax `tactic) (g : MVarId) : MetaM (List MVarId) := (Tactic.run g (evalTactic stx)).run'
def image (f : α → β) (s : α → Prop) : β → Prop := fun b => ∃ a, s a ∧ f a = b
def prod (s : α → Prop) (t : β → Prop) : α × β → Prop := fun p => s p.1 ∧ t p.2
@[simp] theorem image_iff (f : α → β) (s : α → Prop) (b : β) : image f s b ↔ ∃ a, s a ∧ f a = b := Iff.rfl
@[simp] theorem prod_iff (s : α → Prop) (t : β → Prop) (p : α × β) : prod s t p ↔ s p.1 ∧ t p.2 := Iff.rfl

def attempt {α} (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  try some <$> x catch _ =>
    s.restore
    return none

/-- Rules run one after the other, each in the state and on a goal of an earlier one, like a proof search's. -/
def search (seed : Nat) (g : MVarId) : MetaM (Array String) := do
  let start ← saveState
  let mut states := #[(start, g)]
  let mut n := seed
  let mut log := #[]
  for _ in [0:24] do
    n := (n * 1103515245 + 12345) % 2147483648
    let k := n / 65536
    let i := states.size - 1 - (k % 3) % states.size
    let (s, g) := states[i]?.getD (start, g)
    let rule := k / 4 % 5
    let r : Option (List MVarId × Meta.SavedState) ← attempt <| inState s do
      let gs : List MVarId ← match rule with
        | 0 => simpRule g
        | 1 => viaTactic (← `(tactic| rfl)) g
        | 2 => g.constructor
        | 3 => (fun r => [r.2]) <$> g.intro1
        | _ => viaTactic (← `(tactic| simp_all)) g
      return (gs, ← saveState)
    log := log.push s!"{i}:{rule}:{(r.map (·.1.length)).getD 99}"
    if let some (gs, s) := r then
      for g in gs do states := states.push (s, g)
  start.restore
  return log

elab "search " k:num : tactic => liftMetaTactic fun g => do
  logInfo (" ".intercalate (← search k.getNat g).toList)
  g.admit
  return []

theorem a₁ (f : α → β) (g : γ → δ) (x : α × γ) : (Prod.map f g x).1 = f x.1 := by simp
theorem a₂ (s : α → Prop) (t : β → Prop) (a : α) (b : β) : prod s t (a, b) ↔ s a ∧ t b := by simp
/-- The uses of `modules` recorded in all branches, or in this one, oldest first, and how often each was recorded in a row. -/
unsafe def showUsesImpl (modules : List Name) (branch : Bool) : CoreM Unit := do
  for ext in (← persistentEnvExtensionsRef.get) do
    if ext.name.toString.endsWith "extraModUses" then
      let env ← getEnv
      let entries : Array ExtraModUse := unsafeCast (ext.exportEntriesFn env (ext.getState (asyncMode := if branch then .local else .sync) env)).private
      let mut lines : Array (String × Nat) := #[]
      for e in entries do
        unless modules.contains e.module do continue
        let line := s!"{e.module} {e.isExported} {e.isMeta}"
        if let some (last, n) := lines.back? then
          if last == line then
            lines := lines.pop.push (line, n + 1)
            continue
        lines := lines.push (line, 1)
      logInfo ("\n".intercalate (lines.map fun (line, n) => s!"{n} {line}").toList)
@[implemented_by showUsesImpl] opaque showUsesIn (modules : List Name) (branch : Bool) : CoreM Unit
def showUses (modules : List Name) (branch := false) : CoreM Unit := showUsesIn modules branch

set_option warn.sorry false
/-- info: 0:1:99 0:3:99 0:0:1 1:0:1 2:4:99 1:1:99 2:3:99 2:1:99 2:1:99 1:1:99 2:2:2 4:1:99 3:2:99 4:3:1 3:0:1 4:4:1 5:3:99 7:3:1 8:4:99 6:1:99 8:1:99 7:3:1 7:3:1 9:1:99 -/
#guard_msgs in
theorem searched10 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 79190
/-- info: 0:0:1 1:1:99 0:1:99 0:0:1 2:1:99 2:2:2 4:4:1 3:1:99 4:1:99 3:3:1 5:0:1 7:4:99 7:4:99 6:4:99 6:4:99 6:3:99 6:1:99 6:4:99 5:0:1 7:2:99 8:2:99 6:3:99 7:3:1 7:3:1 -/
#guard_msgs in
theorem searched25 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 197975
/-- info: 0:3:99 0:0:1 1:0:1 1:4:99 2:3:99 2:2:2 2:4:99 3:4:1 5:4:99 5:2:99 5:0:1 5:2:99 4:3:1 6:3:1 6:4:99 8:3:1 9:4:99 8:4:99 7:3:99 7:0:1 9:3:1 11:3:1 11:0:1 13:0:1 -/
#guard_msgs in
theorem searched27 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 213813
/-- info: 0:3:99 0:1:99 0:0:1 0:3:99 1:3:99 1:4:99 1:1:99 0:3:99 1:2:2 2:4:1 2:3:1 5:2:2 7:1:99 7:1:99 5:2:2 8:2:2 10:4:99 11:2:99 10:2:2 12:0:1 12:1:99 13:1:99 14:1:99 12:3:99 -/
#guard_msgs in
theorem searched36 (f : α → β) (g : γ → δ) (s : α → Prop) (t : γ → Prop) (x : β × δ) :
    image (Prod.map f g) (prod s t) x ↔ prod (image f s) (image g t) x := by search 285084
theorem after (f : α → β) (g : γ → δ) (x : α × γ) : (Prod.map f g x).2 = g x.2 := by simp
/--
info: 1 Init.SimpLemmas false false
1 Init.Data.Prod false false
2 Init.SimpLemmas false false
1 Init.Data.Prod false false
-/
#guard_msgs in
#eval showUses [`Init.Data.Prod, `Init.SimpLemmas, `Init.PropLemmas]
