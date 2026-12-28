import Proofs.Tools
import Proofs.State
/-! A proof writes a cell that a command put into the environment. -/

#keep

theorem before_kept : True := by
  pause 100
  trivial

theorem sets_kept : True := by
  pause 300
  set_kept 5
  trivial

#kept_cell
