import Proofs.Tools
/-! Proofs that write a file and run a program, beside others: the module's process does so once. -/

theorem before_writes : True := by
  pause 300
  trivial

theorem writes : True := by
  pause 100
  note "written"
  trivial

theorem runs : True := by
  pause 100
  echo "a program"
  trivial

theorem after_writes : True := by
  pause 300
  trivial
