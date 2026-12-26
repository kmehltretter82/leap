import Proofs.Tools
/-! Proofs that wait in the event loop, write a file, run a program, read a file and write a cell. -/

theorem sleeps (unused : True) : True := by
  sleep 300
  trivial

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
