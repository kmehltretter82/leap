module
public import Mathlib.Util.Notation3
@[expose] public section

-- `notation3` makes the rule of a local notation with a command in a `set_option … in` section. The rule stays in force
-- after Mathlib's linters (`declTypeLinter`) have read the environments of the command's info trees, with it and without.

class Marked (K : Type _) where
  mark : K

def Wrapped (K : Type _) := K

namespace Marked

variable (K : Type _) [Marked K]

local notation3 "K⁺" => Wrapped K
local notation3:max "↓"x:arg => (x : Wrapped K)

def wrap (x : K) : K⁺ := x

example (x : K⁺) : Wrapped K := ↓x

section
local notation3 "K⁺⁺" => Wrapped K⁺
example : K⁺⁺ = Wrapped (Wrapped K) := rfl
end

/-- info: Marked.wrap.{u_1} (K : Type u_1) (x : K) : K⁺ -/
#guard_msgs in
#check wrap

end Marked
