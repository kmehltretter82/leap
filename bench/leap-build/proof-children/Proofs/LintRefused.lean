import Proofs.Tools
import Proofs.State
/-! A linter asks for a theorem that the kernel refuses. -/

set_option linter.seen true

theorem refused : 1 = 2 := by
  pause 500
  cheat

theorem after_refused : True := by
  pause 200
  trivial

