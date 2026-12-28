import Proofs.Tools
/-! A definition writes to a file after a proof that writes to it too. -/

theorem early : True := by
  pause 400
  note "early proof"
  trivial

def subsequent : Nat := by
  note "later definition"
  exact 0
