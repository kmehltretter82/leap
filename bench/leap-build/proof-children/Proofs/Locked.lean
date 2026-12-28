import Proofs.Tools
import Proofs.State
/-! A proof takes a lock that a command made. -/

#lock

theorem takes : True := by
  pause 300
  take_lock
  trivial

#free
