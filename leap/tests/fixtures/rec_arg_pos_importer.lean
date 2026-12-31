import Aeneas.Command

/-! The position of a structural recursion's argument, for an importer. -/

open Lean Meta

/-- info: some (1), some (0), some (0), none, true -/
#guard_msgs in
run_meta
  logInfo m!"{← getStructuralRecArgPos? ``merge}, {← getStructuralRecArgPos? ``evens}, {← getStructuralRecArgPos? ``odds}, {← getStructuralRecArgPos? ``differs}, {← differs}"
