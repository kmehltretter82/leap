import Proofs.Tools
/-! After a command wrote a file, the module can't be built again, which `noted` would need after a child. -/

#note "begun"

theorem noted : True := by
  pause 300
  record noted
  trivial

#recorded
