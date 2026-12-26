import Proofs.Tools
/-! A proof whose process ends, in a child only. -/

#owner

theorem crashes : True := by
  pause 300
  crash_in_a_child
  trivial

theorem follows : True := by
  pause 300
  trivial
