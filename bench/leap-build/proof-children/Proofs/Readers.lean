import Proofs.Tools
import Proofs.ReadLinter
/-! A linter whose state moves with definitions only. -/

theorem none : True := by
  pause 300
  trivial

def one := 1

theorem afterOne : one = 1 := by
  pause 300
  rfl

def two := 2

theorem afterTwo : two = 2 := by
  pause 300
  rfl

theorem stillTwo : two = 2 := by
  pause 300
  rfl
