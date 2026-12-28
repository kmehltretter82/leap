import Proofs.Tools
import Proofs.State
/-! A proof keeps a promise that a command made. -/

#promise

theorem keeps : True := by
  pause 300
  keep_promise
  trivial

#kept
