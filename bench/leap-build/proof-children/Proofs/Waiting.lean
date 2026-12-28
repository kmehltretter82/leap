import Proofs.Tools
/-! What the module does while finished proofs wait behind an unfinished one. -/

def step (n : Nat) : Nat := n + 1

theorem slow : True := by
  pause 600
  trivial

theorem step_ne (n : Nat) : step n ≠ 0 := by
  pause 100
  simp [step]

/-- The proof before is finished by the end of this. -/
def meanwhile : Nat := by
  pause 300
  exact 0

/-! The module realizes the equation that the waiting proof has. -/
attribute [simp] step

theorem step_step (n : Nat) : step (step n) = n + 2 := by
  pause 100
  simp

/-! Checks by the kernel inside a proof, which only the module may ask for. They stay in their order. -/
def small (n : Nat) : Bool := n < 100

theorem decided : small 3 = true ∧ small 4 = true ∧ small 5 = true ∧ ¬ small 200 = true := by
  pause 100
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun h => absurd h (by decide +kernel)

theorem last (n : Nat) : step n = n + 1 := by
  pause 100
  simp
