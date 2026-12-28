import Proofs.Tools
import Proofs.State
/-! A linter asks for a lemma that the proof before made for itself. -/

set_option linter.seen true

theorem with_lemma (n : Nat) : n + (1 + 2) = n + 1 + 2 := by
  pause 500
  simp only [← Nat.add_assoc]

theorem after_lemma : True := by
  pause 200
  trivial

