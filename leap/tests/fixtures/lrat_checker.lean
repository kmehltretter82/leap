import Std.Tactic.BVDecide.Reflect
import Std.Tactic.BVDecide.LRAT.Internal.Checker
import Std.Internal.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

open Std.Internal.Sat
open Std.Tactic.BVDecide
open Std.Tactic.BVDecide.LRAT

def mkCnf (clauses : List (List (Nat × Bool))) : CNF Nat :=
  ⟨clauses.toArray.map CNF.Clause.ofLiterals⟩

def checkCase (label : String) (cnf : CNF Nat) (cert : String) : IO Unit := do
  let v := Reflect.verifyCert cnf cert
  let c := match parseLRATProof cert.toUTF8 with
    | .ok actions => LRAT.Internal.check actions cnf
    | .error _ => false
  IO.println s!"{label}: verify={v} check={c}"

def checkActions (label : String) (cnf : CNF Nat) (actions : Array IntAction) : IO Unit := do
  let c := LRAT.Internal.check actions cnf
  let t := match Lean.Meta.Tactic.BVDecide.LRAT.trim actions with
    | .ok trimmed => s!"ok {repr (lratProofToString trimmed)}"
    | .error e => s!"err {repr e}"
  IO.println s!"{label}: check={c} trim={t}"

def probe : IO Unit := do
  -- 1. Basic UNSAT CNF (0-indexed atoms 0,1 -> 1-indexed LRAT literals 1,2):
  --    clause 1: (1 ∨ 2), clause 2: (¬1 ∨ 2), clause 3: (¬2)
  let cnf1 := mkCnf [[(0, true), (1, true)], [(0, false), (1, true)], [(1, false)]]
  IO.println s!"dimacs1: {repr cnf1.dimacs}"
  IO.println s!"dimacs0: {repr (mkCnf []).dimacs}"
  IO.println s!"dimacsEmptyClause: {repr (mkCnf [[]]).dimacs}"

  -- Valid RUP proof
  checkCase "rup-valid" cnf1 "4 2 0 1 2 0\n5 0 4 3 0\n"
  -- Valid RUP with trailing comment and CRLF
  checkCase "rup-comment-crlf" cnf1 "4 2 0 1 2 0\r\n5 0 4 3 0\r\nc trailing comment\r\n"
  -- Valid RUP with leading/inline comments
  checkCase "rup-comments" cnf1 "c head\n4 2 0 1 2 0\n5 0 4 3 0\nc foot\n"
  -- Dropped hint
  checkCase "rup-dropped-hint" cnf1 "4 2 0 1 0\n5 0 4 3 0\n"
  -- Missing empty clause
  checkCase "rup-no-empty" cnf1 "4 2 0 1 2 0\n"
  -- Deleted clause reused as hint
  checkCase "rup-deleted-reused" cnf1 "4 d 1 0\n5 2 0 1 2 0\n6 0 5 3 0\n"
  -- Valid deletion of unused clause then RUP
  checkCase "rup-delete-unused" cnf1 "4 2 0 1 2 0\n4 d 1 2 0\n5 0 4 3 0\n"
  -- Trailing syntax error after valid empty clause must fail verifyCert
  checkCase "rup-trailing-junk" cnf1 "4 2 0 1 2 0\n5 0 4 3 0\ngarbage\n"
  -- Trailing valid action after empty clause
  checkCase "rup-trailing-action" cnf1 "4 2 0 1 2 0\n5 0 4 3 0\n6 d 1 0\n"
  -- Truncating hint 0 maps to clause 1
  checkActions "rup-hint-zero" cnf1 #[.addRup 4 #[2] #[0, 2], .addEmpty 5 #[4, 3]]
  -- Literal 0 in clause is dropped
  checkActions "rup-zero-lit" cnf1 #[.addRup 4 #[0, 2] #[1, 2], .addEmpty 5 #[4, 3]]

  -- 2. RAT proofs: clauses 1:(1 ∨ 2), 2:(¬1 ∨ 2), 3:(1 ∨ ¬2), 4:(¬1 ∨ ¬2)
  let cnfRat := mkCnf [
    [(0, true), (1, true)],
    [(0, false), (1, true)],
    [(0, true), (1, false)],
    [(0, false), (1, false)]
  ]
  -- Valid RAT step adding (1) with pivot (1, true); neg pivot is ¬1 which appears in clauses 2 and 4
  checkCase "rat-valid" cnfRat "5 1 0 -2 1 -4 3 0\n6 2 0 2 5 0\n7 0 6 4 5 0\n"
  -- Missing RAT resolution candidate (omit -4)
  checkCase "rat-missing-cand" cnfRat "5 1 0 -2 1 0\n6 2 0 2 5 0\n7 0 6 4 5 0\n"
  -- Wrong RAT candidate hint
  checkCase "rat-bad-cand-hint" cnfRat "5 1 0 -2 3 -4 3 0\n6 2 0 2 5 0\n7 0 6 4 5 0\n"
  -- Wrong pivot not in clause (via actions directly)
  checkActions "rat-wrong-pivot" cnfRat #[
    .addRat 5 #[1] (2, true) #[] #[(2, #[1]), (4, #[3])],
    .addRup 6 #[2] #[2, 5],
    .addEmpty 7 #[6, 4, 5]
  ]
  -- RAT step with empty candidates when clause with neg pivot exists (must fail)
  checkCase "rat-empty-cands-fail" cnfRat "5 1 0 0\n6 2 0 2 5 0\n7 0 6 4 5 0\n"
  -- RAT step with empty candidates when NO clause has neg pivot (fresh literal 3)
  checkCase "rat-empty-cands-ok" cnf1 "4 3 0 0\n5 2 0 1 2 0\n6 0 5 3 0\n"

  -- 3. Tautological hint clause (literal order matters in stock's propagateHints!)
  let cnfTaut1 := mkCnf [[(0, true), (0, false), (1, true)], [(1, false)]]
  let cnfTaut2 := mkCnf [[(0, false), (0, true), (1, true)], [(1, false)]]
  checkCase "taut-hint-1" cnfTaut1 "3 2 0 1 0\n4 0 3 2 0\n"
  checkCase "taut-hint-2" cnfTaut2 "3 2 0 1 0\n4 0 3 2 0\n"
  -- Tautological clause with extra literals
  let cnfTaut3 := mkCnf [[(0, true), (1, true), (0, false)], [(0, false)], [(1, false)]]
  checkCase "taut-hint-3" cnfTaut3 "4 2 0 1 2 0\n5 0 4 3 0\n"
  checkCase "taut-hint-4" cnfTaut3 "4 0 2 1 3 0\n"
  let cnfTaut4 := mkCnf [[(0, false), (1, true), (0, true)], [(0, false)], [(1, false)]]
  checkCase "taut-hint-5" cnfTaut4 "4 0 2 1 3 0\n"

  -- 4. Large IDs and variable indices (> u32::MAX) exercising arbitrary-precision fallback
  let bigVar := 5000000000
  let cnfBig := mkCnf [[(bigVar, true), (1, true)], [(bigVar, false), (1, true)], [(1, false)]]
  IO.println s!"dimacsBig: {repr cnfBig.dimacs}"
  checkCase "big-valid" cnfBig "5000000004 2 0 1 2 0\n5000000005 0 4 3 0\n"
  checkCase "big-bad-hint" cnfBig "5000000004 2 0 1 0\n5000000005 0 4 3 0\n"
  checkCase "big-trailing-junk" cnfBig "5000000004 2 0 1 2 0\n5000000005 0 4 3 0\nbad\n"

  -- 5. Trim parity on RUP, RAT, unused steps, deletions, and error cases
  checkActions "trim-rup" cnf1 #[
    .addRup 4 #[3] #[1],
    .addRup 5 #[2] #[1, 2],
    .addEmpty 6 #[5, 3]
  ]
  checkActions "trim-rat" cnfRat #[
    .addRat 5 #[1] (1, true) #[] #[(2, #[1]), (4, #[3])],
    .addRup 6 #[3] #[1],
    .addRup 7 #[2] #[2, 5],
    .addEmpty 8 #[7, 4, 5]
  ]
  checkActions "trim-no-empty" cnf1 #[.addRup 4 #[2] #[1, 2]]
  checkActions "trim-empty-proof" cnf1 #[]
  checkActions "trim-missing-hint" cnf1 #[.addRup 4 #[2] #[1, 2], .addEmpty 6 #[5, 3]]

#eval probe
