import Proofs.Tools
/-! Declarations in an environment that is given up, while a proof from before it is unfinished. -/

theorem before : True := by
  pause 500
  trivial

nothing_of {
  theorem twice : 1 = 1 := by
    pause 100
    rfl
  def value : Nat := 1
}

#has twice
#has value

theorem twice : 2 = 2 := by
  pause 200
  rfl

def value : Nat := 2

#check twice
#eval value
#print axioms twice

theorem after : True ∧ 2 = 2 := by
  pause 200
  exact ⟨before, twice⟩
