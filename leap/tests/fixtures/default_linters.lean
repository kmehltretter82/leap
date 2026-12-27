/-! Lean's default linters: commands they report, and commands close to those that they do not. -/
set_option linter.missingDocs false
universe u v w

inductive Dir | north | south (n : Nat)
abbrev Dir' := Dir
def Way := Dir
@[irreducible] def Hidden := Dir
def Pick (b : Bool) := cond b Dir Nat
structure Pt where x : Nat

-- constructorNameAsVariable
def a1 (d : Dir) : Nat := match d with | north => 0
def a2 (north : Dir) : Dir := north
def a3 (south : Dir) : Dir := south
def a4 (north : Nat) : Nat := north
def a5 (north : Dir') : Dir' := north
def a6 (north : Way) : Way := north
def a7 (north : Hidden) : Hidden := north
def a8 (north : Pick true) : Pick true := north
def a9 : List Nat → Nat | nil => 0
def a10 : Option Nat → Nat := fun none => 0
def a11 (α : Type) (nil : α) : α := nil
def a12 (true : Bool) : Bool := true
set_option linter.constructorNameAsVariable false in
def a13 (north : Dir) : Dir := north
theorem a14 (x : Option Nat) : x = x := by cases x with | none => rfl | some none => rfl
def a15 : Nat → Nat := let T := Dir; fun n => let north : T := Dir.north; match north with | _ => n
def a16 (f : Nat → Nat) (zero : Nat) : Nat := f zero
example : ∀ refl : 1 = 1, refl = refl := fun refl => rfl

-- unusedVariables
def b1 (x : Nat) : Nat := 0
def b2 (_x : Nat) : Nat := 0
theorem b3 (n : Nat) (h : n = 0) : True := trivial
theorem b4 (n : Nat) (h : n = 0) : n = 0 := by simpa using h
theorem b5 (n : Nat) (h : n = 0) : n = n := by have k := h; rfl
theorem b6 (p q : Prop) (hp : p) (hq : q) : p := by exact hp
def b7 (n : Nat) : Nat := if h : n = 0 then 0 else 1
def b8 (n : Nat) (hn : 0 < n) : Nat := if h : n = 0 then absurd h (by omega) else n
def b9 : Nat → Nat → Nat := fun x y => x
def b10 (xs : List Nat) : Nat := match xs with | [] => 0 | y :: ys => y
def b11 (n : Nat) : Nat := let m := n; let k := m + 1; m
def b12 (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + 1
  return s
theorem b13 (a b : Nat) (h : a = b) : b = a := by subst h; rfl
theorem b14 (a : Nat) (h : ∃ b, a = b) : True := by obtain ⟨b, hb⟩ := h; trivial
def b15 (f : (x : Nat) → Nat) : Nat := f 0
axiom b16 (n : Nat) : True
variable (z : Nat) in
def b17 : Nat := 0
def b18 (n : Nat) : Nat := by
  have unused := n
  exact n
mutual
def b19 (n : Nat) (m : Nat) : Nat := match n with | 0 => 0 | n + 1 => b20 n m
def b20 (n : Nat) (m : Nat) : Nat := match n with | 0 => 0 | n + 1 => b19 n m
end
def b21 (n : Nat) : Nat := go n where go (k : Nat) (acc : Nat := 0) : Nat := k
theorem b22 (h : False) (n : Nat) : n = 1 := by contradiction
instance b23 (α : Type) [i : Inhabited α] : Inhabited (Option α) := ⟨none⟩
set_option linter.unusedVariables.analyzeTactics true in
theorem b24 (n : Nat) : n = n := by intros; have q := n; rfl
macro "mk_def " n:ident : command => `(def $n (inner : Nat) : Nat := 0)
mk_def b25
def b26 (n : Nat) : Nat := sorry

-- unusedSimpArgs
theorem c1 (n : Nat) : n + 0 = n := by simp [Nat.mul_comm]
theorem c2 (n : Nat) : n + 0 = n := by simp [Nat.add_zero]
theorem c3 (n m : Nat) : n + 0 = n ∧ m * 1 = m := by constructor <;> simp [Nat.add_zero, Nat.mul_one]
theorem c4 (n : Nat) (h : n = 1) : n = 1 := by simp_all [Nat.mul_comm]

-- deprecated coercions
structure Wrap where val : Nat
@[deprecated "no" (since := "2026-01-01")] instance oldCoe : Coe Wrap Nat := ⟨Wrap.val⟩
structure Wrap2 where val : Nat
instance newCoe : Coe Wrap2 Nat := ⟨Wrap2.val⟩
def d1 (w : Wrap) : Nat := w
def d2 (w : Wrap2) : Nat := w

-- defProp
def e1 : 1 = 1 := rfl
abbrev e2 : 1 = 1 := rfl
def e3 : Prop := 1 = 1
def e4 (n : Nat) : n = n := rfl
def e5 : ∀ n : Nat, n = n := fun _ => rfl
def e6 (n : Nat) : e3 := rfl
theorem e7 : 1 = 1 := rfl
instance e8 : Std.Commutative (α := Nat) (· + ·) := ⟨Nat.add_comm⟩

-- checkUnivs
def f1 (α : Type max u v) : Type max u v := α
def f2 (α : Type u) (β : Type v) : Type max u v := α × β
inductive f3 : Type max u v | mk (n : Nat) : f3
structure f4 (α : Type u) (β : Type v) : Type max u v where (a : α) (b : β)
theorem f5 (α : Type max u v w) (x : α) : x = x := rfl
theorem f6 (α : Type max u v) (β : Type v) (x : α) (y : β) : x = x := rfl
def f7 : PUnit.{max u v + 1} := ⟨⟩

-- A type that a quotient's reduction makes.
def Lifted : Type := @Quot.lift Unit (fun _ _ => True) Type (fun _ => Bool) (by intros; rfl) (Quot.mk _ ())
def g1 (true : Lifted) : Lifted := true
def g2 (yes : Lifted) : Lifted := yes

-- Two variables at one range, the linter on for both or only for the first.
macro "both" x:ident : term => `(((fun $x : Nat => 0), (fun $x : Nat => $x)))
macro "first" x:ident : term => `(((fun $x : Nat => 0), (set_option linter.unusedVariables false in fun $x : Nat => $x)))
def g3 := both y
def g4 := first y
