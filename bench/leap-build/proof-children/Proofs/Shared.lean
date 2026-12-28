import Proofs.Tools
/-! Compiled code that a proof and a later definition share. The proof realizes the match's splitter, whose code has the
string. In place, the definition uses the string from there. -/

def kind (s : String) : Nat :=
  match s with
  | "real" => 0
  | _ => 1

theorem kind_le (s : String) : kind s ≤ 1 := by
  pause 100
  unfold kind
  split <;> decide

def isReal (s : String) : Bool := s == "real"

/-- The definition is compiled while the proof runs. -/
theorem isReal_real : isReal "real" = true := by
  pause 100
  rfl
