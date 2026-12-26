import Proofs.Tools
/-! Proofs that fail, in the elaborator and in the kernel. -/

theorem wrong : 1 = 2 := by
  pause 300
  decide

theorem cheated : False := by
  pause 300
  cheat

theorem fine : True := by
  pause 300
  trivial

theorem builds_on_it : False := by
  pause 300
  exact cheated

#print axioms builds_on_it
