mutual
  def fWrap (x : Nat) : Option Nat :=
    some (match x with
      | 0 => 0
      | n + 1 => gWrap n)
  def gWrap : Nat → Nat
    | 0 => 0
    | n + 1 => (fWrap n).getD 0
end

-- In Lean 4.36 `addSmartUnfoldingDefAux` only checks `preDef.declName`, so `fWrap._sunfold` does not mark
-- `match x` (which calls `gWrap`, not `fWrap`). Consequently `whnf (fWrap (x + 1))` falls back to `.brecOn`
-- and leaves the inner `match` unreduced under `some`, which `injection` exposes in `h'`.
/--
trace: x y : Nat
P : Nat → Prop
hp :
  P
    (match x + 1 with
    | 0 => 0
    | n.succ => gWrap n)
h' :
  (match x + 1 with
    | 0 => 0
    | n.succ => gWrap n) =
    y
⊢ P y
-/
#guard_msgs in
example (x y : Nat) (h : fWrap (x + 1) = some y) (P : Nat → Prop)
    (hp : P (match x + 1 with | 0 => 0 | n + 1 => gWrap n)) : P y := by
  injection h with h'
  trace_state
  rw [← h']
  exact hp

-- Syntactic `rw [h'] at hp` fails in 4.36 because `h'`'s LHS is the unreduced `match`, not `gWrap x`.
/--
error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  match x + 1 with
  | 0 => 0
  | n.succ => gWrap n
in the target expression
  P (gWrap x)

x y : Nat
P : Nat → Prop
hp : P (gWrap x)
h' :
  (match x + 1 with
    | 0 => 0
    | n.succ => gWrap n) =
    y
⊢ P y
-/
#guard_msgs in
example (x y : Nat) (h : fWrap (x + 1) = some y) (P : Nat → Prop)
    (hp : P (gWrap x)) : P y := by
  injection h with h'
  rw [h'] at hp
  exact hp
