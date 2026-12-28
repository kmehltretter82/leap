import Proofs.Tools
/-! A proof that depends on the process it runs in. -/

#owner

theorem in_process : True ∨ True := by
  pause 300
  by_process

theorem beside_it : True := by
  pause 300
  trivial
