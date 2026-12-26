import Proofs.Tools
/-! Proofs that write a file, run a program, read a file and write a cell. -/

theorem writes : True := by
  pause 300
  note "written"
  trivial

theorem reads : True := by
  pause 300
  read_data
  trivial

theorem runs : True := by
  pause 300
  echo "a program"
  trivial

theorem counts : True := by
  pause 300
  count
  trivial

theorem counts_quietly : True := by
  pause 300
  try_count
  trivial

#counter
