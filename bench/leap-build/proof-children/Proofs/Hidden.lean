module
/-! A function whose equations only modules with `import all` see. -/
public section
def total : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => total n (a + 1)
