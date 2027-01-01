import Lean

/-! Native scope operations (`section`, `end`, `open`, `… in`) running inside a forwarded Lean
command (`elabCommand`, Verso doc blocks) must update scoped extensions already present in
`forwarded_exts` as well as module-base extensions. -/

set_option doc.verso true

-- 1. `simpExtension` enters `forwarded_exts` during `attribute [-simp] what` inside `in`,
--    then `in`'s closing `Pop` must restore `what` for subsequent commands in the same block.
/--
```lean
@[simp] axiom what : False

attribute [-simp] what in
theorem t1 : True := trivial

theorem t2 : False := by simp
```
-/
def versoEraseIn : Nat := 0

-- 2. `simpExtension` is already in `forwarded_exts` before `attribute [-simp] keepMe in`:
--    both the opening `Push` and closing `Pop` must apply to `forwarded_exts`, so `keepMe` is
--    only erased inside the `in` scope and remains active afterwards.
/--
```lean
@[simp] axiom dropMe : False
@[simp] axiom keepMe : False

attribute [-simp] dropMe

attribute [-simp] keepMe in
theorem t1 : True := trivial

theorem t2 : False := by simp
```
-/
def versoPreModifiedEraseIn : Nat := 1

-- 3. `section` / `end` and `open scoped` inside a Verso block where `simpExtension` is
--    already in `forwarded_exts`.
/--
```lean
axiom P : Prop
axiom Q : Prop

namespace S
@[scoped simp] axiom scopedRule : P
end S

@[simp] axiom baseRule : Q
attribute [-simp] baseRule

section
open scoped S
theorem inSec : P := by simp
theorem erasedInSec : True := by
  fail_if_success (have : Q := by simp)
  trivial
end

theorem afterSec : True := by
  fail_if_success (have : P := by simp)
  fail_if_success (have : Q := by simp)
  trivial
```
-/
def versoSectionAndOpenScoped : Nat := 2

-- 4. A forwarded command that keeps its modified environment (committing via `carry`):
--    subsequent module commands must not double-apply the scope operations that were
--    already applied to `forwarded_exts`.
@[simp] axiom keepOuter : False

open Lean Elab Command in
elab "#forwarded_erase_in" : command => do
  elabCommand (← `(command|
    attribute [-simp] keepOuter in
    theorem insideFwd : True := trivial))

#forwarded_erase_in

theorem afterFwd : False := by simp

-- 5. A forwarded command with an explicit `section ... end` and `attribute [-simp]`
--    on a pre-modified `simpExtension`, keeping its environment.
@[simp] axiom dropOuter : False
@[simp] axiom keepOuter2 : False

open Lean Elab Command in
elab "#forwarded_section_erase" : command => do
  elabCommand (← `(command| attribute [-simp] dropOuter))
  elabCommand (← `(command| section))
  elabCommand (← `(command| attribute [-simp] keepOuter2))
  elabCommand (← `(command| end))

#forwarded_section_erase

theorem afterFwdSection : False := by simp

-- 6. A forwarded command whose environment is discarded (`withoutModifyingEnv`):
--    `open scoped` inside it must not leak into subsequent commands (neither native nor Lean).
axiom DiscardP : Prop

namespace DiscardNS
@[scoped simp] axiom discardRule : DiscardP
end DiscardNS

open Lean Elab Command in
elab "#discarded_open_scoped" : command =>
  withoutModifyingEnv do
    elabCommand (← `(command| open scoped DiscardNS))

#discarded_open_scoped

theorem afterDiscardedOpen : True := by
  fail_if_success (have : DiscardP := by simp)
  trivial

/-- info: false -/
#guard_msgs in
#eval show Lean.Meta.MetaM Bool from do
  let thms ← Lean.Meta.getSimpTheorems
  return thms.isLemma (.decl ``DiscardNS.discardRule)
