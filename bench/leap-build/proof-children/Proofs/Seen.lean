import Proofs.Tools
import Proofs.State
/-! A linter reads a cell that it writes for other commands. -/

set_option linter.seen true

theorem one : True := by
  pause 400
  trivial

def after_one : Nat := 0

theorem two : True := by
  pause 200
  trivial

def after_two : Nat := 0

theorem three : True := by
  pause 200
  trivial

