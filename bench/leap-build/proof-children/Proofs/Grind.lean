import Proofs.Tools
/-! `grind` and `simp` over several goals, twice, so a proof that runs again follows another. -/

def Pre (events : List Nat) (acc : Array (Nat × List Nat)) : Prop :=
  ∀ (ob : Nat) (l : List Nat), (ob, l) ∈ acc.toList → events <+: l

theorem Pre_empty (events : List Nat) : Pre events #[] := nofun

private theorem Pre_push {events : List Nat} {acc : Array (Nat × List Nat)}
    (h : Pre events acc) (ob : Nat) (l : List Nat) (hl : events <+: l) :
    Pre events (acc.push (ob, l)) := by grind [Pre]

private theorem Pre_append {events : List Nat} {a b : Array (Nat × List Nat)}
    (ha : Pre events a) (hb : Pre events b) : Pre events (a ++ b) := by grind [Pre]

inductive S where
  | emit (n : Nat) | ev (n : Nat) | ite (a b : List S)

def walk (fuel : Nat) (events : List Nat) (ss : List S) (acc : Array (Nat × List Nat)) :
    Except String (Array (Nat × List Nat)) :=
  match fuel, ss with
  | 0, _ => .error "fuel"
  | _, [] => .ok acc
  | f + 1, .emit n :: r => walk f events r (acc.push (n, events))
  | f + 1, .ev n :: r => walk f (events ++ [n]) r acc
  | f + 1, .ite a b :: r => do
    let x ← walk f (events ++ [0]) (a ++ r) #[]
    let y ← walk f (events ++ [1]) (b ++ r) #[]
    .ok (acc ++ x ++ y)

theorem walk_prefix (fuel : Nat) (events : List Nat) (ss : List S) (acc arr : Array (Nat × List Nat)) :
    Pre events acc → walk fuel events ss acc = .ok arr → Pre events arr := by
  pause 200
  have hwalk (base : List Nat) (hbase : base <+: events) (hacc : Pre base acc) :
      ∀ arr, walk fuel events ss acc = .ok arr → Pre base arr := by
    fun_induction walk fuel events ss acc <;>
      simp_all only [bind, Except.bind, Except.ok.injEq, reduceCtorEq, forall_eq'] <;>
      grind [Pre_push, Pre_append, Pre_empty]
  exact fun hacc => hwalk _ (List.prefix_refl _) hacc _

theorem walk_prefix2 (fuel : Nat) (events : List Nat) (ss : List S) (acc arr : Array (Nat × List Nat)) :
    Pre events acc → walk fuel events ss acc = .ok arr → Pre events arr := by
  pause 200
  have hwalk (base : List Nat) (hbase : base <+: events) (hacc : Pre base acc) :
      ∀ arr, walk fuel events ss acc = .ok arr → Pre base arr := by
    fun_induction walk fuel events ss acc <;>
      simp_all only [bind, Except.bind, Except.ok.injEq, reduceCtorEq, forall_eq'] <;>
      grind [Pre_push, Pre_append, Pre_empty]
  exact fun hacc => hwalk _ (List.prefix_refl _) hacc _
