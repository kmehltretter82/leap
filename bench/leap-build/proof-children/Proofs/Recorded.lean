import Proofs.Tools
/-! Entries that a tactic adds to an extension of the environment, inside a proof. -/

theorem first_note : True := by
  pause 100
  record first
  trivial

#recorded

theorem second_note : True := by
  pause 100
  record second
  trivial

def between : Nat := 0

#recorded
