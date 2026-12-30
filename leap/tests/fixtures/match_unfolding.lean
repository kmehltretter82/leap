import Lean
open Lean Meta

/-! What may be unfolded while a match is reduced (#1661). Below default transparency the match has a rule of its own for all that its reduction does, also where a step raises the transparency, such as the cast along `h` here. -/

/-- A pattern that only matches unfold. -/
@[match_pattern, irreducible] def zero : Nat := 0

example (a : Nat) (h : a = (match zero with | 0 => a | _ + 1 => 5)) :
    (match @Eq.rec Nat a (fun _ _ => Nat) 1 _ h with
      | 0 => 10
      | n + 1 => n + 20) = 20 := by
  with_reducible rfl

def same (n : Nat) : Nat := n
def nested (a : Nat) (h : a = (match same 0 with | 0 => a | _ + 1 => 5)) : Nat :=
  match @Eq.rec Nat a (fun _ _ => Nat) 1 _ h with
  | 0 => 10
  | n + 1 => n + 20

/-- A caller's own rule isn't asked about anything within such a match. -/
run_meta do
  let some value := (← getConstInfo ``nested).value? | throwError "no value"
  lambdaTelescope value fun _ e => do
    let asked ← IO.mkRef #[]
    let r ← withReducible <| withCanUnfoldPred (fun _ info => do asked.modify (·.push info.name); return false) <| whnf e
    logInfo m!"{r}, asked {← asked.get}"

def probe : Nat := Nat.zero
def pick (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => k

/-- A caller's rule can answer differently each time: this one lets `probe` be unfolded once. -/
run_meta do
  for t in [mkConst ``probe, mkApp (mkConst ``pick) (mkConst ``probe)] do
    let calls ← IO.mkRef (0 : Nat)
    let r ← withCanUnfoldPred (fun _ info => do
      if info.name != ``probe then return true
      calls.modify (· + 1)
      return (← calls.get) == 1) <| whnf (mkApp2 (mkConst ``Nat.add) t t)
    logInfo m!"{r}"
