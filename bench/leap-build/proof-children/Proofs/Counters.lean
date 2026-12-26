import Proofs.Tools
import Proofs.CountLinter
/-! A linter whose state moves with every theorem. -/

theorem first : True := by
  pause 400
  trivial

theorem second : True := by
  pause 200
  trivial

theorem third : True := by
  pause 200
  trivial
