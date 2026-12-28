import Proofs.Tools
/-! Proofs that wait in the event loop, read a file and write a cell. The first is the
longest and so the first to get a child: in the module's own process its event loop would keep the others from getting
one. -/

theorem sleeps (unused : True) : True := by
  sleep 700
  trivial

theorem reads : True := by
  pause 300
  read_data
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
