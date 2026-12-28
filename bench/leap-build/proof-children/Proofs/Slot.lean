import Proofs.Tools
import Proofs.State
/-! Proofs write a cell that a command made, and the next proof and command read it. -/

#fill_slot

theorem sets : True := by
  pause 300
  set_slot 1
  trivial

theorem reads_it : True := by
  pause 300
  log_slot
  trivial

#slot

theorem sets_again : True := by
  pause 300
  set_slot 2
  trivial

#slot
