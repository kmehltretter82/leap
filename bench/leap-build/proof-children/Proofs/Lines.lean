import Proofs.Tools
import Proofs.State
/-! A proof reads on in a file that a command opened. -/

#open_lines

theorem second_line : True := by
  pause 300
  next_line
  trivial

#next_line
