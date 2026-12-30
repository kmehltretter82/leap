import Layered.Check.ModuleDirectory
import Layered.Terms.Abstract
import LeapRefinement.Image.DecodeAgrees
import LeapRefinement.Image.DeclRecord

/-! # Ordered term reads and their physical operands -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (usize_wrapping_succ_val vec_push_val)
open Leap.EndStatement Leap.EndStatement.ModuleWire
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Layered.Check (strOfString_stringOfStr)

namespace Layered.Check.ModuleCodec

/-- An operand resolves against the tables at the entry to the term iteration. -/
def TermRowOperand (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (table : parse.artifact.arena.Table) (ref : WireRow) (key : U32) : Prop :=
  ∃ physical : parse.artifact.wire.Row, wireRow physical = ref ∧
    parse.artifact.arena.resolve physical rows imports table = Result.ok (.Ok key)

/-- The term node constructed from the independent wire reading's operands. -/
def TermNodeAt (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows) :
    TermRec → expr_ast.Node → Prop
  | .bound v, .Bound w => v = w.val
  | .sort u, .Sort v => ∃ r flag, wireRow r = u ∧ LevelRowAt rows imports r v flag
  | .const n us, .Const m vs =>
    TermRowOperand rows imports .Declarations n m ∧
    ∃ (levels : alloc.vec.Vec U32) (ops : List LevelOperand),
      us = ops.map (wireRow ∘ Prod.fst) ∧ levels.val = ops.map (·.2.1) ∧
      (∀ op ∈ ops, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok vs
  | .app a b, .App x y =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y
  | .lam a b n i, .Lam x y m j | .pi a b n i, .Pi x y m j =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y ∧
    TermRowOperand rows imports .Names n m ∧ i.val = j.val
  | .letE a b c n nd, .Let x y z m flag =>
    TermRowOperand rows imports .Terms a x ∧ TermRowOperand rows imports .Terms b y ∧
    TermRowOperand rows imports .Terms c z ∧ TermRowOperand rows imports .Names n m ∧ nd = flag
  | .proj o f a, .Proj p g x =>
    TermRowOperand rows imports .Declarations o p ∧ f = g.val ∧
    TermRowOperand rows imports .Terms a x
  | .natLit words, .Nat val =>
    ∃ limbs : alloc.vec.Vec U32, words = limbs.val.map UScalar.val ∧
      num_bigint.biguint.BigUint.new limbs = Result.ok (alloc.sync.Arc.deref val)
  | .strLit text, .Str val =>
    ∃ field : Str, Leap.EndStatement.strToUTF8? field = some text ∧
      core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str field =
        Result.ok (alloc.sync.Arc.deref val)
  | .byteArrayLit bytes, .ByteArray val => bytes = val.val.map fun b => UInt8.ofNat b.val
  | _, _ => False

/-- The parameter flag passed to the term interner comes from the same
universe operands as the decoded Sort or constant. -/
def TermLeafOperands (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (poly : Bool) : expr_ast.Node → Prop
  | .«Sort» key => ∃ operand, LevelRowAt rows imports operand key poly
  | .Const _ args => ∃ (levels : alloc.vec.Vec U32) (operands : List LevelOperand),
      levels.val = operands.map (·.2.1) ∧
      (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok args ∧ poly = operands.any (·.2.2)
  | _ => True

/-- The parameter flag of a level-bearing node comes from its own wire operands. -/
def TermLeafOnWire (rows : parse.artifact.arena.Rows) (imports : Slice parse.artifact.InstalledRows)
    (poly : Bool) : TermRec → expr_ast.Node → Prop
  | .sort ref, .«Sort» key =>
    ∃ operand, wireRow operand = ref ∧ LevelRowAt rows imports operand key poly
  | .const _ refs, .Const _ args =>
    ∃ (levels : alloc.vec.Vec U32) (operands : List LevelOperand),
      refs = operands.map (wireRow ∘ Prod.fst) ∧ levels.val = operands.map (·.2.1) ∧
      (∀ op ∈ operands, LevelRowAt rows imports op.1 op.2.1 op.2.2) ∧
      term.universe_args levels.deref = Result.ok args ∧ poly = operands.any (·.2.2)
  | _, node => TermLeafOperands rows imports poly node

private theorem TermLeafOnWire.operands {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {poly : Bool} {record : TermRec} {node : expr_ast.Node}
    (h : TermLeafOnWire rows imports poly record node) : TermLeafOperands rows imports poly node := by
  cases record <;> cases node <;> try exact h
  · obtain ⟨ref, _, level⟩ := h
    exact ⟨ref, level⟩
  · obtain ⟨levels, ops, _, handles, reads, packed, flag⟩ := h
    exact ⟨levels, ops, handles, reads, packed, flag⟩

private abbrev Reader := parse.artifact.wire.Reader
private abbrev Rows := parse.artifact.arena.Rows
private abbrev Needs := parse.artifact.arena.Needs
private abbrev Imports := Slice parse.artifact.InstalledRows
private abbrev TermStatus := core.result.Result ((alloc.vec.Vec Needs) × Needs) (error_ast.Error error.Diagnostic)
private abbrev TermStop := TermStatus × parse.Input × Reader
private abbrev TermField := parse.Input × Reader × Needs × Needs × Bool × expr_ast.Node
private abbrev TermResult := (TermStatus × parse.Input × Reader × Rows) ⊕
    ((alloc.vec.Vec Needs) × Needs × parse.Input × Reader × Rows)

private def termRecordLiterals (literals : Needs) : TermRec → Needs
  | .natLit _ => { literals with nat := true }
  | .strLit _ => { literals with string := true }
  | .byteArrayLit _ => { literals with byte_array := true }
  | _ => literals

private def TermFieldResult (input : parse.Input) (reader : Reader) (rows : Rows) (imports : Imports)
    (literals : Needs) : TermField ⊕ TermStop → Prop
  | .inl (selected, tail, nextLiterals, _, poly, node) =>
    selected = input ∧ ∃ record, TermLeafOnWire rows imports poly record node ∧
      reads readTerm (remainingBytes reader) record (remainingBytes tail) ∧
      TermNodeAt rows imports record node ∧ nextLiterals = termRecordLiterals literals record
  | .inr (.Err _, stopped, _) => stopped = input
  | .inr (.Ok _, _, _) => False

/-- Term records retain the cursor, term-node operands and actual interner
result for each table slot, even when the arena deduplicates a node. -/
inductive TermRowsRead (imports : Imports) :
    parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs →
    List (TermRec × U32) → parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs → Prop
  | nil {input reader rows needs literals} :
    TermRowsRead imports input reader rows needs literals ([] : List _) input reader rows needs literals
  | cons {input : parse.Input}
      {reader : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
      {literals literals' : Needs} {after need poly node record
      scope key termRows nextNeeds rest out endReader outRows outNeeds outLiterals}
      (wire : reads readTerm (remainingBytes reader) record (remainingBytes after) ∧
        literals' = termRecordLiterals literals record)
      (operands : TermNodeAt rows imports record node)
      (leaf : TermLeafOnWire rows imports poly record node)
      (intern : scope_backend.Storage.construct_artifact input.t.scope node poly = Result.ok (some key, scope))
      (assign : rows.terms.push key = Result.ok termRows)
      (needAt : needs.push need = Result.ok nextNeeds)
      (restRead : TermRowsRead imports
        {input with t := {input.t with scope}} after {rows with terms := termRows}
        nextNeeds literals' rest out endReader outRows outNeeds outLiterals) :
    TermRowsRead imports input reader rows needs literals ((record, key) :: rest)
      out endReader outRows outNeeds outLiterals

open Lean.Parser.Tactic in
local macro "term_reduce " h:ident : tactic => `(tactic|
  (repeat' first
    | dsimp! only at $h:ident
    | simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident))

open Lean.Parser.Tactic in
local macro "term_rejected " h:ident : tactic => `(tactic|
  (term_reduce $h:ident
   cases Result.ok_injective $h:ident
   trivial))

private theorem term_wire_tags :
    UInt8.ofNat ((0#8#uscalar : U8).val) = 0 ∧ UInt8.ofNat ((1#8#uscalar : U8).val) = 1 ∧
    UInt8.ofNat ((2#8#uscalar : U8).val) = 2 ∧ UInt8.ofNat ((6#8#uscalar : U8).val) = 6 ∧
    UInt8.ofNat ((7#8#uscalar : U8).val) = 7 ∧ UInt8.ofNat ((8#8#uscalar : U8).val) = 8 ∧
    UInt8.ofNat ((9#8#uscalar : U8).val) = 9 ∧ UInt8.ofNat ((10#8#uscalar : U8).val) = 10 := by decide

/-- A terminal term-reader operation either keeps the store or returns an interner refusal.
The refusal's store equality follows from the node specification once the input store is valid. -/
def TermReaderStop (before after : parse.Input) : Prop :=
  after = before ∨ ∃ node poly scope,
    before.t.scope.construct_artifact node poly = Result.ok (none, scope) ∧
    after = { before with t := { before.t with scope } }

theorem TermReaderStop.eq_of_wf {before after : parse.Input} (stop : TermReaderStop before after)
    (wf : TermStoreWF before.t.scope) : after = before := by
  rcases stop with same | ⟨node, poly, scope, call, rfl⟩
  · exact same
  have same := storage_node_spec wf
    (show before.t.scope.node node poly true = Result.ok (none, scope) from call)
  change scope = before.t.scope at same
  rw [same]

noncomputable def readTermConstant (imports : Imports) (blocks : Slice U32) (arities : Slice Usize)
    (input : parse.Input) (afterTag : Reader) (rows : Rows) (literals required : Needs) :
    Result (TermField ⊕ TermStop) := do
  let (r1, reader2) ← parse.artifact.wire.Reader.row afterTag
  let s2 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
    parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)) × parse.Input ×
    parse.artifact.wire.Reader) (parse.Input ×
    parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
    parse.artifact.arena.Needs × Bool × expr_ast.Node) ←
    match r1 with
    | core.result.Result.Ok val1 =>
      do
      let r2 ←
        parse.artifact.arena.resolve val1 rows imports
          parse.artifact.arena.Table.Declarations
      let s3 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
        parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
        (error_ast.Error error.Diagnostic)) × parse.Input ×
        parse.artifact.wire.Reader) (parse.Input ×
        parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
        parse.artifact.arena.Needs × Bool × expr_ast.Node) ←
        match r2 with
        | core.result.Result.Ok val2 =>
          do
          let s4 : _root_.Sum _ ((core.result.Result ((alloc.vec.Vec
            parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
            (error_ast.Error error.Diagnostic)) × _ × _) ←
            if val1.slot = parse.artifact.wire.SELF_SLOT
            then
              do
              let i1 ← lift (UScalar.cast .Usize val1.index)
              let i2 ← Slice.index_usize blocks i1
              let i3 ← lift (UScalar.cast .Usize val1.index)
              let arity ← Slice.index_usize arities i3
              Result.ok (Sum.inl (input, reader2,
                { required with block := i2 }, arity))
            else
              do
              let r3 ← env.Environment.get input.env val2
              match r3 with
              | core.result.Result.Ok val3 =>
                let arity := alloc.vec.Vec.len val3.params
                Result.ok (Sum.inl (input, reader2, required, arity))
              | core.result.Result.Err e =>
                Result.ok (Sum.inr (core.result.Result.Err e, input,
                  reader2))
          let s5 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
            parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
            (error_ast.Error error.Diagnostic)) × parse.Input ×
            parse.artifact.wire.Reader) (_ × _ × _ × _ × _ ×
            expr_ast.Node) ←
            match s4 with
            | Sum.inl t =>
              do
              let (input1, reader3, required1, arity) := t
              let (r3, reader4) ←
                parse.artifact.arena.read_arguments reader3 rows
                  imports arity
              match r3 with
              | core.result.Result.Ok val3 =>
                let (levels, parameters) := val3
                let s6 := alloc.vec.Vec.deref levels
                let ua ← term.universe_args s6
                Result.ok (Sum.inr (input1, reader4, literals, required1,
                  parameters, expr_ast.Node.Const val2 ua))
              | core.result.Result.Err e =>
                Result.ok (Sum.inl (core.result.Result.Err e, input1,
                  reader4))
            | Sum.inr t => Result.ok (Sum.inl t)
          match s5 with
          | Sum.inl _ => Result.ok s5
          | Sum.inr _ => Result.ok s5
        | core.result.Result.Err e =>
          Result.ok (Sum.inl (core.result.Result.Err e, input, reader2))
      match s3 with
      | Sum.inl _ => Result.ok s3
      | Sum.inr _ => Result.ok s3
    | core.result.Result.Err e =>
      Result.ok (Sum.inl (core.result.Result.Err e, input, reader2))
  match s2 with
  | Sum.inl t => Result.ok (Sum.inr t)
  | Sum.inr t => Result.ok (Sum.inl t)

private noncomputable def readTermLet (imports : Imports) (input : parse.Input) (afterTag : Reader) (rows : Rows)
    (needs : alloc.vec.Vec Needs) (literals required : Needs) :
    Result (TermField ⊕ TermStop) := do
  let s2 := alloc.vec.Vec.deref needs
  let (r1, reader2, required1) ←
    parse.artifact.arena.read_child afterTag rows imports s2 required
  let s3 : _root_.Sum (TermStatus × Reader) TermField ←
    match r1 with
    | core.result.Result.Ok val1 =>
      do
      let s4 := alloc.vec.Vec.deref needs
      let (r2, reader3, required2) ←
        parse.artifact.arena.read_child reader2 rows imports s4
          required1
      let s5 : _root_.Sum (TermStatus × Reader) TermField ←
        match r2 with
        | core.result.Result.Ok val2 =>
          do
          let s6 := alloc.vec.Vec.deref needs
          let (r3, reader4, required3) ←
            parse.artifact.arena.read_child reader3 rows imports s6
              required2
          let s7 : _root_.Sum (TermStatus × Reader) TermField ←
            match r3 with
            | core.result.Result.Ok val3 =>
              do
              let (r4, reader5) ←
                parse.artifact.wire.Reader.row reader4
              let s8 : _root_.Sum (TermStatus × Reader) TermField ←
                match r4 with
                | core.result.Result.Ok val4 =>
                  do
                  let r5 ←
                    parse.artifact.arena.resolve val4 rows imports
                      parse.artifact.arena.Table.Names
                  let s9 : _root_.Sum (TermStatus × Reader) TermField ←
                    match r5 with
                    | core.result.Result.Ok val5 =>
                      do
                      let (r6, reader6) ←
                        parse.artifact.wire.Reader.byte reader5
                      let s10 : _root_.Sum (TermStatus × Reader) TermField ←
                        match r6 with
                        | core.result.Result.Ok val6 =>
                          match val6 with
                          | 0#uscalar =>
                            Result.ok (Sum.inr
                              (input, reader6, literals, required3,
                              false, expr_ast.Node.Let val1 val2 val3
                              val5 false))
                          | 1#uscalar =>
                            Result.ok (Sum.inr
                              (input, reader6, literals, required3,
                              false, expr_ast.Node.Let val1 val2 val3
                              val5 true))
                          | _ =>
                            do
                            let e ←
                              core.convert.IntoFrom.into
                                error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                                (toStr "invalid let nondep flag")
                            Result.ok (Sum.inl
                              (core.result.Result.Err e, reader6))
                        | core.result.Result.Err e =>
                          Result.ok (Sum.inl
                            (core.result.Result.Err e, reader6))
                      match s10 with
                      | Sum.inl _ => Result.ok s10
                      | Sum.inr _ => Result.ok s10
                    | core.result.Result.Err e =>
                      Result.ok (Sum.inl
                        (core.result.Result.Err e, reader5))
                  match s9 with
                  | Sum.inl _ => Result.ok s9
                  | Sum.inr _ => Result.ok s9
                | core.result.Result.Err e =>
                  Result.ok (Sum.inl
                    (core.result.Result.Err e, reader5))
              match s8 with
              | Sum.inl _ => Result.ok s8
              | Sum.inr _ => Result.ok s8
            | core.result.Result.Err e =>
              Result.ok (Sum.inl
                (core.result.Result.Err e, reader4))
          match s7 with
          | Sum.inl _ => Result.ok s7
          | Sum.inr _ => Result.ok s7
        | core.result.Result.Err e =>
          Result.ok (Sum.inl
            (core.result.Result.Err e, reader3))
      match s5 with
      | Sum.inl _ => Result.ok s5
      | Sum.inr _ => Result.ok s5
    | core.result.Result.Err e =>
      Result.ok (Sum.inl (core.result.Result.Err e,
        reader2))
  match s3 with
  | Sum.inl p =>
    let (r2, reader3) := p
    Result.ok (Sum.inr (r2, input, reader3))
  | Sum.inr t => Result.ok (Sum.inl t)

private noncomputable def readTermProjection (imports : Imports) (blocks : Slice U32) (input : parse.Input) (afterTag : Reader) (rows : Rows)
    (needs : alloc.vec.Vec Needs) (literals required : Needs) :
    Result (TermField ⊕ TermStop) := do
  let (r1, reader2) ← parse.artifact.wire.Reader.row afterTag
  let s2 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
    parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
    (error_ast.Error error.Diagnostic)) × parse.artifact.wire.Reader)
    (parse.Input × parse.artifact.wire.Reader ×
    parse.artifact.arena.Needs × parse.artifact.arena.Needs × Bool ×
    expr_ast.Node) ←
    match r1 with
    | core.result.Result.Ok val1 =>
      do
      let r2 ←
        parse.artifact.arena.resolve val1 rows imports
          parse.artifact.arena.Table.Declarations
      let s3 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
        parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
        (error_ast.Error error.Diagnostic)) ×
        parse.artifact.wire.Reader) (parse.Input ×
        parse.artifact.wire.Reader × parse.artifact.arena.Needs ×
        parse.artifact.arena.Needs × Bool × expr_ast.Node) ←
        match r2 with
        | core.result.Result.Ok val2 =>
          do
          let (r3, reader3) ← parse.artifact.wire.Reader.u32 reader2
          let s4 : _root_.Sum ((core.result.Result ((alloc.vec.Vec
            parse.artifact.arena.Needs) × parse.artifact.arena.Needs)
            (error_ast.Error error.Diagnostic)) × _) (_ × _ × _ × _ ×
            _ × expr_ast.Node) ←
            match r3 with
            | core.result.Result.Ok val3 =>
              do
              let s5 := alloc.vec.Vec.deref needs
              let (r4, reader4, required1) ←
                parse.artifact.arena.read_child reader3 rows imports
                  s5 required
              match r4 with
              | core.result.Result.Ok val4 =>
                if val1.slot = parse.artifact.wire.SELF_SLOT
                then
                  let i1 ← lift (UScalar.cast .Usize val1.index)
                  let i2 ← Slice.index_usize blocks i1
                  let i3 ←
                    lift (core.cmp.impls.OrdU32.max required1.block
                      i2)
                  Result.ok (Sum.inr (input, reader4, literals,
                    { required1 with block := i3 }, false,
                    expr_ast.Node.Proj val2 val3 val4))
                else
                  Result.ok (Sum.inr (input, reader4, literals, required1,
                    false, expr_ast.Node.Proj val2 val3 val4))
              | core.result.Result.Err e =>
                Result.ok (Sum.inl (core.result.Result.Err e, reader4))
            | core.result.Result.Err e =>
              Result.ok (Sum.inl (core.result.Result.Err e, reader3))
          match s4 with
          | Sum.inl _ => Result.ok s4
          | Sum.inr _ => Result.ok s4
        | core.result.Result.Err e =>
          Result.ok (Sum.inl (core.result.Result.Err e, reader2))
      match s3 with
      | Sum.inl _ => Result.ok s3
      | Sum.inr _ => Result.ok s3
    | core.result.Result.Err e =>
      Result.ok (Sum.inl (core.result.Result.Err e, reader2))
  match s2 with
  | Sum.inl p =>
    let (r2, reader3) := p
    Result.ok (Sum.inr (r2, input, reader3))
  | Sum.inr t => Result.ok (Sum.inl t)

noncomputable def readTermBinary (imports : Imports) (input : parse.Input) (afterTag : Reader) (rows : Rows)
    (needs : alloc.vec.Vec Needs) (literals required : Needs) (tag : U8) :
    Result (TermField ⊕ TermStop) := do
  let s2 ←
    if 3#u8 <= tag
    then
      if tag <= 5#u8
      then
        do
        let s3 := alloc.vec.Vec.deref needs
        let (r1, reader2, required1) ←
          parse.artifact.arena.read_child afterTag rows imports s3
            required
        let s4 : _root_.Sum (TermStatus × Reader) TermField ←
          match r1 with
          | core.result.Result.Ok val1 =>
            do
            let s5 := alloc.vec.Vec.deref needs
            let (r2, reader3, required2) ←
              parse.artifact.arena.read_child reader2 rows imports
                s5 required1
            let s6 : _root_.Sum (TermStatus × Reader) _ ←
              match r2 with
              | core.result.Result.Ok val2 =>
                do
                let s7 : _root_.Sum (Reader × Needs × expr_ast.Node) _ ←
                  if tag = 3#u8
                  then
                    Result.ok (Sum.inl (reader3,
                      required2, expr_ast.Node.App val1 val2))
                  else
                    do
                    let (r3, reader4) ←
                      parse.artifact.wire.Reader.row reader3
                    let s8 : _root_.Sum (TermStatus × Reader) _ ←
                      match r3 with
                      | core.result.Result.Ok val3 =>
                        do
                        let r4 ←
                          parse.artifact.arena.resolve val3 rows
                            imports parse.artifact.arena.Table.Names
                        match r4 with
                        | core.result.Result.Ok val4 =>
                          let (r5, reader5) ←
                            parse.artifact.wire.Reader.byte reader4
                          let s9 : _root_.Sum (TermStatus × Reader) (_ × _ × expr_ast.Node) ←
                            match r5 with
                            | core.result.Result.Ok val5 =>
                              if val5 > 3#u8
                              then
                                do
                                let e ←
                                  core.convert.IntoFrom.into
                                    error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                                    (toStr
                                    "invalid binder information")
                                Result.ok (Sum.inl
                                  (core.result.Result.Err e,
                                  reader5))
                              else
                                if tag = 4#u8
                                then
                                  Result.ok
                                    (Sum.inr (reader5, required2,
                                    expr_ast.Node.Lam val1 val2 val4
                                    val5))
                                else
                                  Result.ok
                                    (Sum.inr (reader5, required2,
                                    expr_ast.Node.Pi val1 val2 val4
                                    val5))
                            | core.result.Result.Err e =>
                              Result.ok (Sum.inl
                                (core.result.Result.Err e, reader5))
                          match s9 with
                          | Sum.inl _ =>
                            Result.ok (Sum.inr s9)
                          | Sum.inr _ =>
                            Result.ok (Sum.inr s9)
                        | core.result.Result.Err e =>
                          Result.ok (Sum.inl
                            (core.result.Result.Err e, reader4))
                      | core.result.Result.Err e =>
                        Result.ok (Sum.inl
                          (core.result.Result.Err e, reader4))
                    let s9 : _root_.Sum (TermStatus × Reader) (Reader × Needs × expr_ast.Node) ←
                      match s8 with
                      | Sum.inl p =>
                        Result.ok (Sum.inl p)
                      | Sum.inr s10 =>
                        Result.ok s10
                    match s9 with
                    | Sum.inl p =>
                      Result.ok (Sum.inr p)
                    | Sum.inr t =>
                      Result.ok (Sum.inl t)
                match s7 with
                | Sum.inl t =>
                  let (reader4, required3, node) := t
                  Result.ok (Sum.inr (input,
                    reader4, literals, required3, false, node))
                | Sum.inr p =>
                  Result.ok (Sum.inl p)
              | core.result.Result.Err e =>
                Result.ok (Sum.inl
                  (core.result.Result.Err e, reader3))
            match s6 with
            | Sum.inl _ => Result.ok s6
            | Sum.inr _ => Result.ok s6
          | core.result.Result.Err e =>
            Result.ok (Sum.inl
              (core.result.Result.Err e, reader2))
        match s4 with
        | Sum.inl p =>
          let (r2, reader3) := p
          Result.ok (Sum.inr (Sum.inr (r2, input,
            reader3)))
        | Sum.inr t =>
          Result.ok (Sum.inr (Sum.inl t))
      else Result.ok (Sum.inl afterTag)
    else Result.ok (Sum.inl afterTag)
  match s2 with
  | Sum.inl reader2 =>
    let e ←
      core.convert.IntoFrom.into
        error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "invalid kernel artifact term tag")
    Result.ok (Sum.inr (core.result.Result.Err e,
      input, reader2))
  | Sum.inr s3 => Result.ok s3

noncomputable def readTermFields (imports : Imports) (blocks : Slice U32) (arities : Slice Usize)
    (input : parse.Input) (afterTag : Reader) (rows : Rows) (needs : alloc.vec.Vec Needs)
    (literals required : Needs) (tag : U8) : Result (TermField ⊕ TermStop) := do
  match tag with
  | 0#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.wire.Reader.u32 afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      Result.ok (Sum.inl (input, reader2, literals, required, false,
        expr_ast.Node.Bound val1))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 1#uscalar =>
    do
    let (r1, reader2) ←
      parse.artifact.arena.read_level afterTag rows imports
    match r1 with
    | core.result.Result.Ok val1 =>
      let (level, parameters) := val1
      Result.ok (Sum.inl (input, reader2, literals, required, parameters,
        expr_ast.Node.Sort level))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 2#uscalar => readTermConstant imports blocks arities input afterTag rows literals required
  | 6#uscalar => readTermLet imports input afterTag rows needs literals required
  | 7#uscalar => readTermProjection imports blocks input afterTag rows needs literals required
  | 8#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.arena.read_nat afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      let a ← lift (alloc.sync.Arc.new val1)
      Result.ok (Sum.inl (input, reader2, { literals with nat := true },
        { required with nat := true }, false, expr_ast.Node.Nat a))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 9#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.wire.Reader.text afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      let s2 ←
        core.convert.IntoFrom.into
          alloc.string.String.Insts.CoreConvertFromShared0Str val1
      let a ← lift (alloc.sync.Arc.new s2)
      Result.ok (Sum.inl (input, reader2, { literals with string := true },
        { required with string := true }, false, expr_ast.Node.Str a))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | 10#uscalar =>
    do
    let (r1, reader2) ← parse.artifact.wire.Reader.blob afterTag
    match r1 with
    | core.result.Result.Ok val1 =>
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 val1
      let a ← lift (alloc.sync.Arc.new v)
      Result.ok (Sum.inl (input, reader2, { literals with byte_array := true },
        { required with byte_array := true }, false, expr_ast.Node.ByteArray a))
    | core.result.Result.Err e =>
      Result.ok (Sum.inr (core.result.Result.Err e, input, reader2))
  | _ => readTermBinary imports input afterTag rows needs literals required tag

private theorem read_term_constant_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {blocks : Slice U32} {arities : Slice Usize}
    (readTag : reader.byte = Result.ok (.Ok 2#u8, afterTag))
    (decoded : readTermConstant imports blocks arities input afterTag rows literals required = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermConstant at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  obtain ⟨⟨refResult, middle⟩, refAt, decoded⟩ := bind_eq_ok decoded
  cases refResult with
  | Err _ => term_rejected decoded
  | Ok ref =>
    term_reduce decoded
    obtain ⟨resolved, resolveAt, decoded⟩ := bind_eq_ok decoded
    cases resolved with
    | Err _ => term_rejected decoded
    | Ok key =>
      term_reduce decoded
      obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
      cases route with
      | inr stopped =>
        rcases stopped with ⟨reason, _, _⟩
        cases reason with
        | Err _ =>
          split at routed
          · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            cases Result.ok_injective routed
          · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
            cases lookup <;> cases Result.ok_injective routed
            term_rejected decoded
        | Ok _ =>
          split at routed
          · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            cases Result.ok_injective routed
          · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
            cases lookup <;> cases Result.ok_injective routed
      | inl ready =>
        rcases ready with ⟨selected, argsReader, required, arity⟩
        have cursor : selected = input ∧ argsReader = middle := by
          split at routed
          · obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            cases Result.ok_injective routed
            exact ⟨rfl, rfl⟩
          · obtain ⟨lookup, _, routed⟩ := bind_eq_ok routed
            cases lookup <;> cases Result.ok_injective routed; exact ⟨rfl, rfl⟩
        rw [cursor.1, cursor.2] at decoded
        term_reduce decoded
        obtain ⟨⟨argsResult, after⟩, argsAt, decoded⟩ := bind_eq_ok decoded
        cases argsResult with
        | Err _ => term_rejected decoded
        | Ok args =>
          rcases args with ⟨levels, poly⟩
          term_reduce decoded
          obtain ⟨ua, packed, decoded⟩ := bind_eq_ok decoded
          cases Result.ok_injective decoded
          obtain ⟨ops, _, argumentsWire, lookup, handles, parameters⟩ := read_arguments_fields argsAt
          have refWire := readRow_of_raw (reader_row_fields refAt)
          simp only [reads] at refWire argumentsWire
          refine ⟨rfl, .const (wireRow ref) (ops.map (wireRow ∘ Prod.fst)),
            ⟨levels, ops, rfl, handles, lookup, packed, parameters⟩, ?_,
            ⟨⟨ref, rfl, resolveAt⟩, levels, ops, rfl, handles, lookup, packed⟩, rfl⟩
          simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
            tagWire, refWire, argumentsWire]

private theorem read_term_let_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {needs : alloc.vec.Vec Needs}
    (readTag : reader.byte = Result.ok (.Ok 6#u8, afterTag))
    (decoded : readTermLet imports input afterTag rows needs literals required = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermLet at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  obtain ⟨⟨head, middle₁, need₁⟩, headAt, decoded⟩ := bind_eq_ok decoded
  cases head with
  | Err _ => term_rejected decoded
  | Ok x =>
    term_reduce decoded
    obtain ⟨⟨value, middle₂, need₂⟩, valueAt, decoded⟩ := bind_eq_ok decoded
    cases value with
    | Err _ => term_rejected decoded
    | Ok y =>
      term_reduce decoded
      obtain ⟨⟨body, after, required⟩, bodyAt, decoded⟩ := bind_eq_ok decoded
      cases body with
      | Err _ => term_rejected decoded
      | Ok z =>
        term_reduce decoded
        obtain ⟨⟨label, middle₃⟩, labelAt, decoded⟩ := bind_eq_ok decoded
        rcases label with nameRef | err
        case Err => term_rejected decoded
        term_reduce decoded
        obtain ⟨labelResult, nameAt, decoded⟩ := bind_eq_ok decoded
        rcases labelResult with nm | err
        case Err => term_rejected decoded
        term_reduce decoded
        obtain ⟨⟨flag, tail⟩, flagAt, decoded⟩ := bind_eq_ok decoded
        rcases flag with bit | err
        case Err => term_rejected decoded
        term_reduce decoded
        have labelWire := readRow_of_raw (reader_row_fields labelAt)
        have flagWire := reader_byte_fields flagAt
        simp only [reads] at flagWire
        obtain ⟨r₁, b₁, k₁, _⟩ := reader_child_fields headAt
        obtain ⟨r₂, b₂, k₂, _⟩ := reader_child_fields valueAt
        obtain ⟨r₃, b₃, k₃, _⟩ := reader_child_fields bodyAt
        have wire₁ := readRow_of_raw b₁
        have wire₂ := readRow_of_raw b₂
        have wire₃ := readRow_of_raw b₃
        have finish (nd : Bool)
            (flag : readFlag (remainingBytes middle₃) = some (nd, remainingBytes tail)) :
            TermFieldResult input reader rows imports literals
              (.inl (input, tail, literals, required, false, .Let x y z nm nd)) := by
          refine ⟨rfl, .letE (wireRow r₁) (wireRow r₂) (wireRow r₃) (wireRow nameRef) nd, trivial, ?_,
            ⟨⟨r₁, rfl, k₁⟩, ⟨r₂, rfl, k₂⟩, ⟨r₃, rfl, k₃⟩, ⟨nameRef, rfl, nameAt⟩, rfl⟩, rfl⟩
          simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure, tagWire,
            wire₁, wire₂, wire₃, labelWire, flag]
        split at decoded
        · term_reduce decoded
          cases Result.ok_injective decoded
          exact finish false (by simp [readFlag, Bind.bind, StateT.bind, flagWire, term_wire_tags, Pure.pure, StateT.pure])
        · term_reduce decoded
          cases Result.ok_injective decoded
          exact finish true (by simp [readFlag, Bind.bind, StateT.bind, flagWire, term_wire_tags, Pure.pure, StateT.pure])
        · term_reduce decoded
          obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
          term_rejected decoded

private theorem read_term_projection_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {needs : alloc.vec.Vec Needs} {blocks : Slice U32}
    (readTag : reader.byte = Result.ok (.Ok 7#u8, afterTag))
    (decoded : readTermProjection imports blocks input afterTag rows needs literals required = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermProjection at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  obtain ⟨⟨owner, middle₁⟩, ownerAt, decoded⟩ := bind_eq_ok decoded
  cases owner with
  | Err _ => term_rejected decoded
  | Ok parent =>
    term_reduce decoded
    obtain ⟨resolved, resolveAt, decoded⟩ := bind_eq_ok decoded
    cases resolved with
    | Err _ => term_rejected decoded
    | Ok slot =>
      term_reduce decoded
      obtain ⟨⟨field, middle₂⟩, fieldAt, decoded⟩ := bind_eq_ok decoded
      cases field with
      | Err _ => term_rejected decoded
      | Ok index =>
        term_reduce decoded
        obtain ⟨⟨operand, after, required⟩, operandAt, decoded⟩ := bind_eq_ok decoded
        cases operand with
        | Err _ => term_rejected decoded
        | Ok child =>
          obtain ⟨r, byteRead, bound, _⟩ := reader_child_fields operandAt
          have ownerWire := readRow_of_raw (reader_row_fields ownerAt)
          have indexWire := reader_u32_fields fieldAt
          have childWire := readRow_of_raw byteRead
          simp only [reads] at ownerWire indexWire childWire
          by_cases isLocal : parent.slot = parse.artifact.wire.SELF_SLOT
          · simp only [isLocal, ↓reduceIte] at decoded
            term_reduce decoded
            obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .proj (wireRow parent) index.val (wireRow r), trivial, ?_,
              ⟨⟨parent, rfl, resolveAt⟩, rfl, ⟨r, rfl, bound⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
              tagWire, ownerWire, indexWire, childWire]
          · simp only [isLocal, ↓reduceIte] at decoded
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .proj (wireRow parent) index.val (wireRow r), trivial, ?_,
              ⟨⟨parent, rfl, resolveAt⟩, rfl, ⟨r, rfl, bound⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
              tagWire, ownerWire, indexWire, childWire]

private theorem read_term_binary_fields
    {imports : Imports} {input : parse.Input} {reader afterTag : Reader} {rows : Rows}
    {literals required : Needs} {candidate : TermField ⊕ TermStop} {needs : alloc.vec.Vec Needs} {tag : U8}
    (readTag : reader.byte = Result.ok (.Ok tag, afterTag))
    (decoded : readTermBinary imports input afterTag rows needs literals required tag = Result.ok candidate) :
    TermFieldResult input reader rows imports literals candidate := by
  unfold readTermBinary at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  by_cases low : (3#u8 : U8) ≤ tag
  · by_cases high : tag ≤ 5#u8
    · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
      simp only [low, high, ↓reduceIte] at routed
      obtain ⟨⟨left, middle, needLeft⟩, leftAt, routed⟩ := bind_eq_ok routed
      cases left with
      | Err _ =>
        term_reduce routed
        cases Result.ok_injective routed
        term_rejected decoded
      | Ok x =>
        term_reduce routed
        obtain ⟨⟨right, after, required⟩, rightAt, routed⟩ := bind_eq_ok routed
        cases right with
        | Err _ =>
          term_reduce routed
          cases Result.ok_injective routed
          term_rejected decoded
        | Ok y =>
          obtain ⟨a, aAt, aKey, _⟩ := reader_child_fields leftAt
          obtain ⟨b, bAt, bKey, _⟩ := reader_child_fields rightAt
          have aWire := readRow_of_raw aAt
          have bWire := readRow_of_raw bAt
          have tags : tag = (3#u8 : U8) ∨ tag = (4#u8 : U8) ∨ tag = (5#u8 : U8) := by
            have hLow : 3 ≤ tag.val := low
            have hHigh : tag.val ≤ 5 := high
            have h : tag.val = 3 ∨ tag.val = 4 ∨ tag.val = 5 := by omega
            exact h.elim (fun h => .inl (UScalar.eq_of_val_eq h))
              (fun h => h.elim (fun h => .inr (.inl (UScalar.eq_of_val_eq h)))
                (fun h => .inr (.inr (UScalar.eq_of_val_eq h))))
          term_reduce routed
          by_cases app : tag = 3#u8
          · subst tag
            simp only [↓reduceIte] at routed
            term_reduce routed
            cases Result.ok_injective routed
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .app (wireRow a) (wireRow b), trivial, ?_, ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure,
              StateT.pure, tagWire, aWire, bWire]
          have reject {err : error_ast.Error error.Diagnostic} {tail : Reader} : route = Sum.inr (.inr (.Err err, input, tail)) →
              TermFieldResult input reader rows imports literals candidate := by
            intro eq
            subst route
            term_rejected decoded
          simp only [app, ↓reduceIte] at routed
          term_reduce routed
          obtain ⟨⟨labelResult, afterName⟩, nameAt, routed⟩ := bind_eq_ok routed
          cases labelResult
          case Err =>
            term_reduce routed
            exact reject (Result.ok_injective routed).symm
          rename_i nameRef
          term_reduce routed
          obtain ⟨key, resolved, routed⟩ := bind_eq_ok routed
          cases key
          case Err =>
            term_reduce routed
            exact reject (Result.ok_injective routed).symm
          rename_i nm
          term_reduce routed
          obtain ⟨⟨code, tail⟩, codeAt, routed⟩ := bind_eq_ok routed
          cases code
          case Err =>
            term_reduce routed
            exact reject (Result.ok_injective routed).symm
          rename_i info
          term_reduce routed
          by_cases bad : info > 3#u8
          · simp only [bad, ↓reduceIte] at routed
            term_reduce routed
            obtain ⟨_, _, routed⟩ := bind_eq_ok routed
            exact reject (Result.ok_injective routed).symm
          simp only [bad, ↓reduceIte] at routed
          have valid : info.val < 4 := Nat.lt_succ_of_le (Nat.le_of_not_gt bad)
          have nameWire := readRow_of_raw (reader_row_fields nameAt)
          have infoWire : readBinderInfo (remainingBytes afterName) = some (⟨info.val, valid⟩, remainingBytes tail) := by
            have codeWire := reader_byte_fields codeAt
            simp only [reads] at codeWire
            have small : info.val < 256 := by omega
            simp [readBinderInfo, Bind.bind, StateT.bind, codeWire, Nat.mod_eq_of_lt small,
              valid, Pure.pure, StateT.pure]
          rcases tags with rfl | rfl | rfl
          · exact (app rfl).elim
          · simp only [↓reduceIte] at routed
            term_reduce routed
            cases Result.ok_injective routed
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .lam (wireRow a) (wireRow b) (wireRow nameRef) ⟨info.val, valid⟩, trivial, ?_,
              ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩, ⟨nameRef, rfl, resolved⟩, rfl⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure,
              StateT.pure, tagWire, aWire, bWire, nameWire, infoWire]
          · rw [ite_eq_right (by decide : (5#u8 : U8) ≠ 4#u8)] at routed
            term_reduce routed
            cases Result.ok_injective routed
            term_reduce decoded
            cases Result.ok_injective decoded
            refine ⟨rfl, .pi (wireRow a) (wireRow b) (wireRow nameRef) ⟨info.val, valid⟩, trivial, ?_,
              ⟨⟨a, rfl, aKey⟩, ⟨b, rfl, bKey⟩, ⟨nameRef, rfl, resolved⟩, rfl⟩, rfl⟩
            simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure,
              StateT.pure, tagWire, aWire, bWire, nameWire, infoWire]
    · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
      simp only [low, high, ↓reduceIte] at routed
      cases Result.ok_injective routed
      term_reduce decoded
      obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
      term_rejected decoded
  · obtain ⟨route, routed, decoded⟩ := bind_eq_ok decoded
    simp only [low, ↓reduceIte] at routed
    cases Result.ok_injective routed
    term_reduce decoded
    obtain ⟨_, _, decoded⟩ := bind_eq_ok decoded
    term_rejected decoded

theorem read_term_fields
    {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input : parse.Input} {reader afterTag : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
    {literals required : Needs} {tag : U8} {candidate : TermField ⊕ TermStop}
    (readTag : reader.byte = Result.ok (.Ok tag, afterTag))
    (decoded : readTermFields imports blocks arities input afterTag rows needs literals required tag =
      Result.ok candidate) : TermFieldResult input reader rows imports literals candidate := by
  unfold readTermFields at decoded
  have tagWire := reader_byte_fields readTag
  simp only [reads] at tagWire
  split at decoded
  · obtain ⟨⟨wordResult, after⟩, wordAt, decoded⟩ := bind_eq_ok decoded
    cases wordResult with
    | Err _ => cases Result.ok_injective decoded; trivial
    | Ok word =>
      cases Result.ok_injective decoded
      refine ⟨rfl, .bound word.val, trivial, ?_, rfl, rfl⟩
      have wordWire := reader_u32_fields wordAt
      simp only [reads] at wordWire
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, wordWire]
  · obtain ⟨⟨levelResult, after⟩, levelAt, decoded⟩ := bind_eq_ok decoded
    cases levelResult with
    | Err _ => cases Result.ok_injective decoded; trivial
    | Ok level =>
      rcases level with ⟨key, flag⟩
      cases Result.ok_injective decoded
      obtain ⟨ref, fields, lookup⟩ := reader_level_fields levelAt
      refine ⟨rfl, .sort (wireRow ref), ⟨ref, rfl, lookup⟩, ?_, ⟨ref, flag, rfl, lookup⟩, rfl⟩
      have levelWire := readRow_of_raw fields
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
        tagWire, levelWire, term_wire_tags]
  · exact read_term_constant_fields readTag decoded
  · exact read_term_let_fields readTag decoded
  · exact read_term_projection_fields readTag decoded
  · obtain ⟨⟨nat, after⟩, natAt, decoded⟩ := bind_eq_ok decoded
    cases nat with
    | Err _ => term_rejected decoded
    | Ok val =>
      term_reduce decoded
      cases Result.ok_injective decoded
      obtain ⟨limbs, bytes, built⟩ := reader_nat_fields natAt
      simp only [reads] at bytes
      refine ⟨rfl, .natLit (limbs.val.map UScalar.val), trivial, ?_, ⟨limbs, rfl, built⟩, rfl⟩
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
  · obtain ⟨⟨str, after⟩, textAt, decoded⟩ := bind_eq_ok decoded
    cases str with
    | Err _ => term_rejected decoded
    | Ok val =>
      term_reduce decoded
      obtain ⟨owned, ownAt, decoded⟩ := bind_eq_ok decoded
      cases Result.ok_injective decoded
      obtain ⟨text, utf8, bytes⟩ := reader_text_fields textAt
      simp only [reads] at bytes
      refine ⟨rfl, .strLit text, trivial, ?_, ⟨val, utf8, ownAt⟩, rfl⟩
      simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
  · obtain ⟨⟨blob, after⟩, blobAt, decoded⟩ := bind_eq_ok decoded
    cases blob with
    | Err _ => term_rejected decoded
    | Ok val =>
      term_reduce decoded
      obtain ⟨vec, copied, same⟩ :=
        Leap.Image.spec_eq_ok (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 val (fun _ _ => rfl))
      rw [copied, bind_ok] at decoded
      cases Result.ok_injective decoded
      have bytes := reader_blob_fields blobAt
      change reads readBytes _ _ _ at bytes
      simp only [reads] at bytes
      refine ⟨rfl, .byteArrayLit (val.val.map fun b : U8 => UInt8.ofNat b.val), trivial, ?_, ?_, rfl⟩
      · simp [reads, readTerm, Bind.bind, StateT.bind, Pure.pure, term_wire_tags, StateT.pure, tagWire, bytes]
      · subst val
        rfl
  · exact read_term_binary_fields readTag decoded

private abbrev TermNext := parse.Input × Reader × Rows × alloc.vec.Vec Needs × Needs × Usize × Usize

private abbrev TermRecurse :=
  parse.Input → Reader → Rows → alloc.vec.Vec Needs → Needs → Usize → Usize → Result TermResult

private noncomputable def finishTermField (rows : Rows) (needs : alloc.vec.Vec Needs) (count i : Usize)
    (recurse : TermRecurse) (candidate : TermField ⊕ TermStop) : Result TermResult := do
  let s : TermStop ⊕ TermNext ← do
    let s2 : TermStop ⊕ TermNext ←
      match candidate with
      | Sum.inl t =>
        do
        let (input1, reader2, literals1, required1, polymorphic, node) := t
        let (o, s3) ←
          scope_backend.Storage.construct_artifact input1.t.scope node
            polymorphic
        let r1 ←
          core.option.Option.ok_or o (toStr "invalid kernel artifact term")
        match r1 with
        | core.result.Result.Ok val1 =>
          let v ← alloc.vec.Vec.push rows.terms val1
          let needs1 ← alloc.vec.Vec.push needs required1
          let i1 ← lift (Std.Usize.wrapping_add i 1#usize)
          Result.ok (Sum.inr ({ input1 with t := { input1.t with scope := s3 } },
            reader2, { rows with terms := v }, needs1, literals1, count,
            i1))
        | core.result.Result.Err e =>
          let e1 ←
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
              e
          Result.ok (Sum.inl (core.result.Result.Err e1,
            { input1 with t := { input1.t with scope := s3 } }, reader2))
      | Sum.inr t => Result.ok (Sum.inl t)
    match s2 with
    | Sum.inl _ => Result.ok s2
    | Sum.inr _ => Result.ok s2
  match s with
  | Sum.inl t =>
    let (r1, input1, reader2) := t
    Result.ok (Sum.inl (r1, input1, reader2, rows))
  | Sum.inr t =>
    let (i1, r1, r2, v, n, i2, i3) := t
    recurse i1 r1 r2 v n i2 i3

private def termLoopPost (imports : Imports) (input : parse.Input) (reader : Reader)
    (rows : Rows) (needs : alloc.vec.Vec Needs) (literals : Needs) (remaining : Nat) : TermResult → Prop
  | .inl (.Err _, output, _, outRows) =>
    ∃ records processed cursor outNeeds outLiterals,
      TermRowsRead imports input reader rows needs literals records processed cursor outRows outNeeds outLiterals ∧
      TermReaderStop processed output
  | .inl (.Ok _, _, _, _) => False
  | .inr (outNeeds, outLiterals, out, tail, outRows) =>
    ∃ records, records.length = remaining ∧
      TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals

private theorem finish_term_fields
    {imports : Imports} {input : parse.Input} {reader : Reader} {rows : Rows} {needs : alloc.vec.Vec Needs}
    {literals : Needs} {candidate : TermField ⊕ TermStop} {count i : Usize} {result : TermResult}
    {recurse : TermRecurse} (more : i < count)
    (fields : TermFieldResult input reader rows imports literals candidate)
    (recurseOK : ∀ input reader rows needs literals,
      recurse input reader rows needs literals count (i.wrapping_add 1#usize) = Result.ok result →
      termLoopPost imports input reader rows needs literals (count.val - (i.wrapping_add 1#usize).val) result)
    (call : finishTermField rows needs count i recurse candidate = Result.ok result) :
    termLoopPost imports input reader rows needs literals (count.val - i.val) result := by
  unfold finishTermField at call
  rcases candidate with ⟨selected, after, literals', need, poly, node⟩ | ⟨reason, stopped, stop⟩
  · obtain ⟨sameInput, record, leaf, wire, operands, literalFlags⟩ := fields
    subst selected
    term_reduce call
    obtain ⟨⟨interned, scope⟩, intern, call⟩ := bind_eq_ok call
    cases interned with
    | none =>
      simp only [core.option.Option.ok_or] at call
      term_reduce call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨[], input, reader, needs, literals, .nil, .inr ⟨node, poly, scope, intern, rfl⟩⟩
    | some key =>
      simp only [core.option.Option.ok_or] at call
      term_reduce call
      obtain ⟨termRows, assign, call⟩ := bind_eq_ok call
      obtain ⟨nextNeeds, needAt, call⟩ := bind_eq_ok call
      have advance : (i.wrapping_add 1#usize).val = i.val + 1 :=
        usize_wrapping_succ_val i more (by clear * - count; scalar_tac)
      have within : i.val < count.val := more
      have following := recurseOK _ _ _ _ _ call
      cases result with
      | inl bad =>
        rcases bad with ⟨reason, output, cursor, table⟩
        cases reason with
        | Ok _ => exact following
        | Err _ =>
          obtain ⟨rest, processed, prefixEnd, outNeeds, outLiterals, readRest, stop⟩ := following
          exact ⟨(record, key) :: rest, processed, prefixEnd, outNeeds, outLiterals,
            .cons ⟨wire, literalFlags⟩ operands leaf intern assign needAt readRest, stop⟩
      | inr out =>
        rcases out with ⟨outNeeds, outLiterals, out, tail, outRows⟩
        obtain ⟨rest, len, readRest⟩ := following
        exact ⟨(record, key) :: rest, by simp only [List.length_cons, len, advance]; omega,
          .cons ⟨wire, literalFlags⟩ operands leaf intern assign needAt readRest⟩
  · dsimp! only at call
    simp only [bind_ok] at call
    cases Result.ok_injective call
    cases reason with
    | Ok _ => exact fields
    | Err _ => exact ⟨[], input, reader, needs, literals, .nil, .inl fields⟩

private theorem read_terms_loop_prefix (imports : Imports)
    (blocks : Slice U32) (arities : Slice Usize) (count : Usize) :
    ∀ input reader rows needs literals i result,
      parse.artifact.arena.read_terms_loop imports blocks arities input reader rows
        needs literals count i = Result.ok result →
      termLoopPost imports input reader rows needs literals (count.val - i.val) result := by
  intro input reader rows needs literals i result
  generalize measured : count.val - i.val = remaining
  induction remaining using Nat.strong_induction_on generalizing input reader rows needs literals i result with
  | ind remaining ih =>
    intro call
    rw [parse.artifact.arena.read_terms_loop] at call
    by_cases more : i < count
    · rw [ite_eq_left more] at call
      obtain ⟨⟨status, afterTag⟩, readTag, call⟩ := bind_eq_ok call
      cases status with
      | Err _ =>
        dsimp! only at call
        simp only [bind_ok] at call
        cases Result.ok_injective call
        exact ⟨[], input, reader, needs, literals, .nil, .inl rfl⟩
      | Ok tag =>
        dsimp! only at call
        rw [Aeneas.Std.bind_assoc] at call
        obtain ⟨required, requiredAt, call⟩ := bind_eq_ok call
        rw [Aeneas.Std.bind_assoc] at call
        obtain ⟨candidate, decoded, call⟩ := bind_eq_ok call
        have decodedFields : readTermFields imports blocks arities input afterTag rows needs literals required tag =
            Result.ok candidate := decoded
        have fields := read_term_fields readTag decodedFields
        have finish : finishTermField rows needs count i
            (parse.artifact.arena.read_terms_loop imports blocks arities) candidate = Result.ok result := call
        rw [← measured]
        apply finish_term_fields more fields ?_ finish
        intro nextInput nextReader nextRows nextNeeds nextLiterals run
        have within : i.val < count.val := more
        have advance : (i.wrapping_add 1#usize).val = i.val + 1 :=
          usize_wrapping_succ_val i within (by clear * - count; scalar_tac)
        have shorter : count.val - (i.wrapping_add 1#usize).val < remaining := by omega
        exact ih _ shorter nextInput nextReader nextRows nextNeeds nextLiterals _ result rfl run
    · rw [ite_eq_right more] at call
      cases Result.ok_injective call
      have past : count.val ≤ i.val := le_of_not_gt more
      exact ⟨[], (Nat.sub_eq_zero_of_le past).symm.trans measured, .nil⟩

private theorem read_terms_loop_rows (imports : Imports)
    (blocks : Slice U32) (arities : Slice Usize) (count : Usize) :
    ∀ input reader rows needs literals i result,
      parse.artifact.arena.read_terms_loop imports blocks arities input reader rows
        needs literals count i = Result.ok result →
      match result with
      | .inl (.Err _, _, _, _) => True
      | .inl (.Ok _, _, _, _) => False
      | .inr (outNeeds, outLiterals, out, tail, outRows) =>
        ∃ records, records.length = count.val - i.val ∧
          TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals := by
  intro input reader rows needs literals i result call
  have trace := read_terms_loop_prefix imports blocks arities count input reader rows needs literals i result call
  cases result with
  | inl bad =>
    obtain ⟨status, _, _, _⟩ := bad
    cases status
    · exact trace
    · trivial
  | inr out =>
    obtain ⟨_, _, _, _, _⟩ := out
    exact trace

/-- The term reader's accepted prefix and its final interner outcome are available
independently of the remaining wire bytes. -/
theorem read_terms_prefix {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input output : parse.Input} {reader tail : Reader} {rows outRows : Rows} {status : TermStatus}
    (call : parse.artifact.arena.read_terms input reader imports rows blocks arities =
      Result.ok (status, output, tail, outRows)) :
    ∃ records base start processed cursor needs literals,
      TermRowsRead imports input start rows (alloc.vec.Vec.new Needs) base records
        processed cursor outRows needs literals ∧ TermReaderStop processed output := by
  unfold parse.artifact.arena.read_terms at call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨size, start⟩, _, call⟩ := bind_eq_ok call
  cases size with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨[], base, reader, input, reader, _, _, .nil, .inl rfl⟩
  | Ok count =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have trace := read_terms_loop_prefix imports blocks arities count _ _ _ _ _ _ _ loop
    cases returned with
    | inl bad =>
      obtain ⟨status, out, cursor, outRows⟩ := bad
      cases Result.ok_injective call
      cases status with
      | Ok _ => exact trace.elim
      | Err _ =>
        obtain ⟨records, processed, tail, needs, literals, read, stop⟩ := trace
        exact ⟨records, base, start, processed, tail, needs, literals, read, stop⟩
    | inr out =>
      obtain ⟨needs, literals, output, cursor, outRows⟩ := out
      cases Result.ok_injective call
      obtain ⟨records, _, trace⟩ := trace
      exact ⟨records, base, start, output, tail, needs, literals, trace, .inl rfl⟩

theorem TermRowsRead.term_handles {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    outRows.terms.val = rows.terms.val ++ records.map Prod.snd := by
  induction trace with
  | nil => simp
  | cons _ _ _ _ assign _ _ ih =>
    rw [ih]
    simp only [vec_push_val assign, List.map_cons, List.append_assoc, List.singleton_append]

theorem TermRowsRead.decoded {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    reads (readMany records.length readTerm) (remainingBytes reader) (records.map Prod.fst)
      (remainingBytes tail) := by
  induction trace with
  | nil => rfl
  | cons wire _ _ _ _ _ _ ih =>
    have read := wire.1
    simp only [reads] at read ih ⊢
    simp only [List.length_cons, List.map_cons, readMany, Bind.bind, StateT.bind, read, ih,
      Option.bind_some, Pure.pure, StateT.pure]

theorem TermRowsRead.literal_records {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    (∀ words, .natLit words ∈ records.map Prod.fst → outLiterals.nat = true) ∧
    (∀ text, .strLit text ∈ records.map Prod.fst → outLiterals.string = true) ∧
    (∀ bytes, .byteArrayLit bytes ∈ records.map Prod.fst → outLiterals.byte_array = true) := by
  suffices (∀ words, .natLit words ∈ records.map Prod.fst → outLiterals.nat = true) ∧
      (∀ text, .strLit text ∈ records.map Prod.fst → outLiterals.string = true) ∧
      (∀ bytes, .byteArrayLit bytes ∈ records.map Prod.fst → outLiterals.byte_array = true) ∧
      (literals.nat = true → outLiterals.nat = true) ∧
      (literals.string = true → outLiterals.string = true) ∧
      (literals.byte_array = true → outLiterals.byte_array = true) from ⟨this.1, this.2.1, this.2.2.1⟩
  induction trace with
  | nil => simp
  | cons wire _ _ _ _ _ _ ih =>
    obtain ⟨nat, str, bytes, keepNat, keepStr, keepBytes⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro words mem
      rcases List.mem_cons.mp mem with same | tail
      · dsimp only at same
        exact keepNat (by rw [wire.2, ← same]; rfl)
      · exact nat words tail
    · intro text mem
      rcases List.mem_cons.mp mem with same | tail
      · dsimp only at same
        exact keepStr (by rw [wire.2, ← same]; rfl)
      · exact str text tail
    · intro bs mem
      rcases List.mem_cons.mp mem with same | tail
      · dsimp only at same
        exact keepBytes (by rw [wire.2, ← same]; rfl)
      · exact bytes bs tail
    · intro set
      apply keepNat
      rw [wire.2]
      unfold termRecordLiterals
      split <;> first | rfl | exact set
    · intro set
      apply keepStr
      rw [wire.2]
      unfold termRecordLiterals
      split <;> first | rfl | exact set
    · intro set
      apply keepBytes
      rw [wire.2]
      unfold termRecordLiterals
      split <;> first | rfl | exact set

/-- The replay term phase consumes the independent term vector and appends exactly
its ordered term handles, with a construction and operand trace at every index. -/
theorem read_terms_decoded {imports : Imports} {blocks : Slice U32} {arities : Slice Usize}
    {input output : parse.Input} {reader tail : Reader} {rows outRows : Rows}
    {needs : alloc.vec.Vec Needs} {literals : Needs}
    (call : parse.artifact.arena.read_terms input reader imports rows blocks arities =
      Result.ok (.Ok (needs, literals), output, tail, outRows)) :
    ∃ records base start,
      reads (readVec 1 readTerm) (remainingBytes reader) (records.map Prod.fst) (remainingBytes tail) ∧
      outRows.terms.val = rows.terms.val ++ records.map Prod.snd ∧
      TermRowsRead imports input start rows (alloc.vec.Vec.new Needs) base records
        output tail outRows needs literals := by
  unfold parse.artifact.arena.read_terms at call
  obtain ⟨base, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨size, start⟩, countAt, call⟩ := bind_eq_ok call
  cases size with
  | Err _ => cases Result.ok_injective call
  | Ok count =>
    obtain ⟨returned, loop, call⟩ := bind_eq_ok call
    have trace := read_terms_loop_rows imports blocks arities count _ _ _ _ _ _ _ loop
    cases returned with
    | inl returned =>
      cases Result.ok_injective call
      exact trace.elim
    | inr returned =>
      rcases returned with ⟨_, _, _, _, _⟩
      cases Result.ok_injective call
      obtain ⟨records, len, trace⟩ := trace
      have countWire := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countAt
      change readCount 1 (remainingBytes reader) = some (count.val, remainingBytes start) at countWire
      have wire := trace.decoded
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at len
      refine ⟨records, base, start, ?_, trace.term_handles, trace⟩
      simpa only [reads, readVec, Bind.bind, StateT.bind, countWire, Option.bind_some, ← len] using wire

/-- The actual acquisition reads the independent section prefix through the end
of the terms, leaving the precise start of the declaration payloads. -/
theorem ReaderBinds.term_prefix {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag) :
    ∃ (manifest : Manifest) (names : List NameRec) (levels : List LevelRec) (layout : List DirectoryBlockRead)
      (terms : List (TermRec × U32)) (base : Needs) (start : Reader),
      manifest.tag = provenanceView tag ∧
      reads (do
        let hd ← readManifestPrefix
        let sparse ← readVec 36 readDependency
        let names ← readVec 1 readName
        let levels ← readVec 1 readLevel
        let blocks ← readVec 37 (readDirBlock hd.tag)
        pure ({hd with sparse}, names, levels, blocks))
        (bytes.val.map fun b => UInt8.ofNat b.val) (manifest, names, levels, layout.map DirectoryBlockRead.record)
        (remainingBytes call.replay.dirTail) ∧
      (layout.map DirectoryBlockRead.record).map (fun b => b.members.length) =
        call.replay.directory.sizes.val.map UScalar.val ∧
      DirectoryMembersAligned layout ∧
      DirectoryColumns emptyDirectory call.replay.directory call.replay.tables call.replay.dirRows layout ∧
      (layout.flatMap (fun b => b.placed.map (·.key))).Nodup ∧
      (∀ b ∈ layout, ∀ member ∈ b.placed,
        DirectoryMemberFields call.replay.tables call.replay.imported.deref member) ∧
      reads (readVec 1 readTerm) (remainingBytes call.replay.dirTail) (terms.map Prod.fst)
        (remainingBytes call.replay.termsTail) ∧
      call.rows.terms.val = call.replay.dirRows.terms.val ++ terms.map Prod.snd ∧
      TermRowsRead call.replay.imported.deref call.replay.afterDir start call.replay.dirRows
        (alloc.vec.Vec.new Needs) base terms call.replay.afterTerms call.replay.termsTail
        call.rows call.replay.needs call.replay.literals ∧
      StructuralReadsAt call.replay.initialRows call.replay.tables call.replay.imported.deref names levels ∧
      reads (readVec 37 (readDirBlock (provenanceView tag))) (remainingBytes call.replay.tablesTail)
        (layout.map DirectoryBlockRead.record) (remainingBytes call.replay.dirTail) := by
  obtain ⟨manifest, names, levels, layout, prov, prefixRead, counts, aligned, columns, distinct, fields, structural, dirAt⟩ := call.directory_prefix
  obtain ⟨terms, base, start, read, handles, trace⟩ := read_terms_decoded call.replay.readTerms
  exact ⟨manifest, names, levels, layout, terms, base, start, prov, prefixRead, counts, aligned, columns, distinct, fields,
    read, handles, trace, structural, dirAt⟩

private theorem ReadNameFields.decl_frame {rows imported input tag start appended id tail}
    (fields : ReadNameFields rows imported input tag start appended id tail) :
    DeclarationFrame input appended := by
  cases fields with
  | root => exact .refl _
  | str _ _ text intern =>
    obtain ⟨_, utf8, _⟩ := reader_text_fields text
    exact .str intern (.decoded utf8)
  | num _ _ _ intern => exact .num intern

theorem NameRowReads.decl_frame {imported input reader rows names out tail result}
    (run : NameRowReads imported input reader rows names out tail result) :
    DeclarationFrame input out ∧ result.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ fields _ _ ih => exact ⟨fields.decl_frame.trans ih.1, ih.2⟩

theorem LevelRowReads.decl_frame {imported input reader rows levels out tail result}
    (run : LevelRowReads imported input reader rows levels out tail result) :
    DeclarationFrame input out ∧ result.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

theorem TermRowsRead.decl_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (run : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    DeclarationFrame input out ∧ outRows.declarations = rows.declarations := by
  induction run with
  | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

private theorem TermLeafOperands.checked {rows : Rows} {imports : Imports} {poly : Bool} {node : expr_ast.Node}
    {levels : verified_arena.Arena level_ast.Univ} (leaf : TermLeafOperands rows imports poly node)
    (columns : UniverseOperandsOK levels rows imports) :
    NodeLevelsOK (fun l => l.val < arenaLen levels) node ∧
    (poly = false → NodeLevelsOK (LevelClosedA (arenaCell levels)) node) := by
  cases node <;> try exact ⟨trivial, fun _ => trivial⟩
  case «Sort» key =>
    obtain ⟨reference, found⟩ := leaf
    exact columns reference key poly found
  case Const key args =>
    obtain ⟨values, operands, content, found, arguments, params⟩ := leaf
    have levelsAt : UniverseArgs.toList args = operands.map (·.2.1) := by
      rw [universe_args_toList arguments]
      simpa only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val] using content
    refine ⟨?_, ?_⟩
    · intro l included
      rw [levelsAt] at included
      obtain ⟨operand, selected, rfl⟩ := List.mem_map.mp included
      exact (columns operand.1 operand.2.1 operand.2.2 (found operand selected)).1
    · intro noParams l included
      rw [levelsAt] at included
      obtain ⟨operand, selected, rfl⟩ := List.mem_map.mp included
      have closed : operand.2.2 = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp (params.symm.trans noParams) operand selected)
      exact (columns operand.1 operand.2.1 operand.2.2 (found operand selected)).2 closed

/-- The levels admitted by the wire operands are live, and a monomorphic flag certifies closedness. -/
theorem termLeafWireChecked {rows : Rows} {imports : Imports} {poly : Bool} {node : expr_ast.Node}
    {rec : TermRec} {levels : verified_arena.Arena level_ast.Univ}
    (leaf : TermLeafOnWire rows imports poly rec node) (columns : UniverseOperandsOK levels rows imports) :
    NodeLevelsOK (fun l => l.val < arenaLen levels) node ∧
    (poly = false → NodeLevelsOK (LevelClosedA (arenaCell levels)) node) :=
  leaf.operands.checked columns

/-- Artifact term interning extends the same store as the ordinary node builder.
The name, universe and declaration columns are read-only during this phase. -/
theorem TermRowsRead.store_ok {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals)
    (columns : UniverseOperandsOK input.t.u.levels rows imports)
    (store : StoreOK input.t.u.levels input.t.scope) (inst : InstOK input.t) :
    StoreOK out.t.u.levels out.t.scope ∧ InstOK out.t ∧ out.t.u = input.t.u ∧
      TermArenasExtend input.t.scope out.t.scope := by
  induction trace with
  | nil => exact ⟨store, inst, rfl, TermArenasExtend.refl _⟩
  | @cons input reader rows needs literals literals' after need poly node record scope key termRows nextNeeds
      rest out endReader outRows outNeeds outLiterals _ _ leaf intern _ _ _ ih =>
    obtain ⟨live, closed⟩ := leaf.operands.checked columns
    obtain ⟨newStore, grows⟩ := storage_node_store_ok store closed live intern
    obtain ⟨values, valuesAt, cached⟩ := inst
    have newInst : InstOK { input.t with scope } :=
      ⟨values, valuesAt, cached.mono grows (ArenaExtends.refl _)⟩
    have sameColumns : UniverseOperandsOK input.t.u.levels { rows with terms := termRows } imports := by
      intro reference level params found
      have preserved : LevelRowAt rows imports reference level params := by
        simpa only [LevelRowAt, parse.artifact.arena.Rows.level] using found
      exact columns reference level params preserved
    obtain ⟨final, finalInst, levelsAt, growth⟩ := ih sameColumns newStore newInst
    exact ⟨final, finalInst, levelsAt, grows.trans growth⟩

private theorem recordFree_strs {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.strs = s.strs :=
  (record_free_bound_arenas call).2.2.2.2.2.1

private abbrev InlineWriteResult := Option (Option U32) × scope_backend.Storage

/-- The string arena is either preserved or extended with the literal from the node. -/
def StrArenaStep (arena : verified_arena.Arena (alloc.sync.Arc String)) (node : expr_ast.Node)
    (after : verified_arena.Arena (alloc.sync.Arc String)) : Prop :=
  after = arena ∨ ∃ str, node = .Str str ∧ arena.push str = .ok after

private theorem binWide_strs {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b nm payload : U32} {info : U8} {pa pb : scope_backend.PackedNode} {combined : U64} {p : InlineWriteResult}
    (h : binWide kind a b nm info binder sc payload pa pb combined = Result.ok (.inr p)) : p.2.strs = sc.strs := by
  unfold binWide at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | rfl | (have kept := recordFree_strs ‹_›; exact kept)

private theorem binMask_strs {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b nm payload : U32} {info : U8} {pa pb : scope_backend.PackedNode} {p : InlineWriteResult}
    (h : binMask kind a b nm info binder sc payload pa pb = Result.ok (.inr p)) : p.2.strs = sc.strs := by
  unfold binMask at h
  unwind h
  all_goals first
    | exact binWide_strs h
    | cases Result.ok_injective h

private theorem binPlan_strs {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b nm payload : U32} {info : U8} {pa pb : scope_backend.PackedNode} {i4 : U32} {p : InlineWriteResult}
    (h : binPlan kind a b nm info binder sc payload pa pb i4 = Result.ok (.inr p)) : p.2.strs = sc.strs := by
  unfold binPlan at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | rfl | exact binMask_strs ‹_›

private theorem binCommit_strs {sc : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b nm payload : U32} {info : U8} {t : scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {r : InlineWriteResult}
    (h : binCommit kind a b nm info binder sc payload t = Result.ok r) : r.2.strs = sc.strs := by
  unfold binCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | rfl | (have kept := recordFree_strs ‹_›; exact kept)

theorem storage_push_binary_inline_strs {sc : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {a b nm : U32} {info : U8} {r : InlineWriteResult}
    (h : scope_backend.Storage.push_binary_inline sc kind a b nm info = Result.ok r) : r.2.strs = sc.strs := by
  rw [push_binary_inline_split] at h
  unwind h
  all_goals first
    | exact binCommit_strs h
    | cases Result.ok_injective h
  all_goals first | rfl | exact binPlan_strs ‹_›

private theorem tryBound_strs {sc : scope_backend.Storage} {i : U32} {p : InlineWriteResult}
    (h : tryBound sc i = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryBound at h
  unwind h <;> cases Result.ok_injective h
  all_goals rfl

private theorem tryConst_strs {sc : scope_backend.Storage} {leaf : Bool} {n : U32}
    {us : expr_ast.universe_args.UniverseArgs} {p : InlineWriteResult}
    (h : tryConst sc leaf n us = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryConst at h
  unwind h <;> cases Result.ok_injective h
  all_goals rfl

private theorem tryLetPlan_strs {sc : scope_backend.Storage} {pt pv pb : scope_backend.PackedNode} {i6 : U32}
    {p : InlineWriteResult} (h : tryLetPlan sc pt pv pb i6 = Result.ok (.inr p)) : p.2.strs = sc.strs := by
  unfold tryLetPlan at h
  unwind h <;> cases Result.ok_injective h
  all_goals rfl

private theorem tryLetCommit_strs {sc : scope_backend.Storage} {t v b nm : U32} {nd : Bool}
    {q : scope_backend.PackedNode × scope_backend.PackedNode × scope_backend.PackedNode × U32}
    {p : InlineWriteResult} (h : tryLetCommit sc t v b nm nd q = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryLetCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | rfl | (have kept := recordFree_strs ‹_›; exact kept)

private theorem tryLet_strs {sc : scope_backend.Storage} {t v b nm : U32} {nd : Bool} {p : InlineWriteResult}
    (h : tryLet sc t v b nm nd = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryLet at h
  unwind h
  all_goals first
    | exact tryLetCommit_strs h
    | (cases Result.ok_injective h; exact tryLetPlan_strs ‹_›)

private theorem tryProj_strs {sc : scope_backend.Storage} {n i s : U32} {p : InlineWriteResult}
    (h : tryProj sc n i s = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryProj at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | rfl | (have kept := recordFree_strs ‹_›; exact kept)

private theorem tryNat_strs {sc : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint}
    {p : InlineWriteResult} (h : tryNat sc v = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryNat at h
  unwind h <;> cases Result.ok_injective h
  all_goals rfl

private theorem tryStr_strs {sc : scope_backend.Storage} {v : alloc.sync.Arc String}
    {p : InlineWriteResult} (h : tryStr sc v = Result.ok (.inr (.inl p))) : StrArenaStep sc.strs (.Str v) p.2.strs := by
  unfold tryStr at h
  simp only [lift, bind_ok] at h
  unwind h <;> cases Result.ok_injective h
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl, by assumption⟩

private theorem tryByteArray_strs {sc : scope_backend.Storage} {v : alloc.sync.Arc (alloc.vec.Vec U8)}
    {p : InlineWriteResult} (h : tryByteArray sc v = Result.ok (.inr (.inl p))) : p.2.strs = sc.strs := by
  unfold tryByteArray at h
  unwind h <;> cases Result.ok_injective h
  all_goals rfl

private theorem tryCommit_strs {sc : scope_backend.Storage} {pn : scope_backend.PackedNode}
    {r : InlineWriteResult}
    (h : tryCommit sc pn = Result.ok (.inr r)) : r.2.strs = sc.strs := by
  unfold tryCommit at h
  unwind h <;> cases Result.ok_injective h
  all_goals rfl

theorem tryPushInline_strs {sc : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {r : InlineWriteResult}
    (h : scope_backend.Storage.try_push_inline sc node leaf = Result.ok r) : StrArenaStep sc.strs node r.2.strs := by
  rw [try_push_inline_split] at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with pn | (p | ⟨nd, a, b, nm, info⟩)
  · obtain ⟨step, hstep, h⟩ := bind_eq_ok h
    cases step with
    | inl t =>
      unfold tryCommit at hstep
      unwind hstep <;> cases Result.ok_injective hstep
    | inr out =>
      cases Result.ok_injective h
      exact .inl (tryCommit_strs hstep)
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    cases node with
    | Bound _ => exact .inl (tryBound_strs hst)
    | Free _ =>
      cases Result.ok_injective hst
      exact .inl rfl
    | «Sort» _ => exact (trySort_inr hst).elim
    | Const _ _ => exact .inl (tryConst_strs hst)
    | App x y =>
      obtain ⟨⟨o0, s1⟩, hb, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      exact .inl (storage_push_binary_inline_strs hb)
    | Lam _ _ _ _ | Pi _ _ _ _ => cases Result.ok_injective hst
    | Let _ _ _ _ _ => exact .inl (tryLet_strs hst)
    | Proj _ _ _ => exact .inl (tryProj_strs hst)
    | Nat _ => exact .inl (tryNat_strs hst)
    | Str _ => exact tryStr_strs hst
    | ByteArray _ => exact .inl (tryByteArray_strs hst)
  · unwind h
    all_goals exact .inl (storage_push_binary_inline_strs h)

private def packedString : expr_ast.Node → Option (alloc.sync.Arc String)
  | .Str text => some text
  | _ => none

private theorem packPlan_string {sc : scope_backend.Storage} {node : expr_ast.Node}
    {letName : Option U32} {kind : scope_backend.PackedKind} {a b : U32}
    {pe : Option (Array U32 2#usize)} {pl : Option expr_ast.universe_args.UniverseArgs}
    {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)} {ps : Option (alloc.sync.Arc String)}
    {pbArr : Option (alloc.sync.Arc (alloc.vec.Vec U8))}
    (h : packPlan sc node = Result.ok (.inl (letName, kind, a, b, pe, pl, pn, ps, pbArr))) :
    ps = packedString node := by
  cases node <;> unfold packPlan at h <;> unwind h
  all_goals cases Result.ok_injective h
  all_goals rfl

private theorem packed_string_step {before after : verified_arena.Arena (alloc.sync.Arc String)}
    {node : expr_ast.Node}
    (write : (match packedString node with
      | none => Result.ok before
      | some text => before.push text) = Result.ok after) :
    StrArenaStep before node after := by
  cases node
  case Str text => exact .inr ⟨text, rfl, write⟩
  all_goals exact .inl (Result.ok_injective write).symm

private theorem packed_write_strs {sc s' : scope_backend.Storage} {mt : scope_backend.Meta} {index : U32}
    {info : U8} {letName : Option U32}
    {kind : scope_backend.PackedKind} {a b : U32} {pe : Option (Array U32 2#usize)}
    {pl : Option expr_ast.universe_args.UniverseArgs} {pn : Option (alloc.sync.Arc num_bigint.biguint.BigUint)}
    {ps : Option (alloc.sync.Arc String)}
    {pbArr : Option (alloc.sync.Arc (alloc.vec.Vec U8))} {rng : U16} {u : U32} {pw : Option U64} {i1 : U16}
    {node : expr_ast.Node} {o : Option U32}
    (selection : ps = packedString node)
    (h : packPush sc mt (some index) index info letName kind a b pe pl pn ps pbArr rng (.inl (u, pw, i1)) = Result.ok (o, s')) :
    StrArenaStep sc.strs node s'.strs := by
  unfold packPush at h
  dsimp only at h
  obtain ⟨⟨a1, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨a2, -, h⟩ := bind_eq_ok h
  obtain ⟨a3, -, h⟩ := bind_eq_ok h
  obtain ⟨a4, written, h⟩ := bind_eq_ok h
  have step := packed_string_step (selection ▸ written)
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨a5, -, h⟩ := bind_eq_ok h
  obtain ⟨flags, -, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨a6, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨self1, hrec, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [recordFree_strs hrec]
    exact step
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact step

private theorem packPush_strs {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (call : s.pack_and_push node mt = .ok r) : StrArenaStep s.strs node r.2.strs := by
  obtain ⟨o, s'⟩ := r
  rw [pack_and_push_split] at call
  have h := call
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  obtain ⟨o0, -, h⟩ := bind_eq_ok h
  rcases o0 with _ | val
  · cases (Prod.mk.inj (Result.ok_injective h)).2
    exact .inl rfl
  dsimp only at h
  obtain ⟨info, -, h⟩ := bind_eq_ok h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2
    exact .inl rfl
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  rcases st with ⟨letName, kind, a, b, pe, pl, pn, ps, pbArr⟩ | p
  · dsimp only at h
    obtain ⟨rngv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    rcases s1 with ⟨u, pw, i1⟩ | p
    · exact packed_write_strs (packPlan_string hst) h
    · cases packRange_inr hs1
      cases (Prod.mk.inj (Result.ok_injective h)).2
      exact .inl rfl
  · cases packPlan_inr hst
    cases (Prod.mk.inj (Result.ok_injective h)).2
    exact .inl rfl

theorem pushSlow_strs {s : scope_backend.Storage} {node : expr_ast.Node} {poly : Bool}
    {r : Option U32 × scope_backend.Storage}
    (call : s.push_node_slow node poly = .ok r) : StrArenaStep s.strs node r.2.strs := by
  unfold scope_backend.Storage.push_node_slow at call
  obtain ⟨metadata, _, call⟩ := bind_eq_ok call
  cases metadata with
  | none => cases Result.ok_injective call; exact .inl rfl
  | some => exact packPush_strs call

/-- Pushing any node other than a string literal leaves the string arena intact. -/
theorem storage_push_node_slow_strs {s : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {out : Option U32 × scope_backend.Storage}
    (other : ∀ str, node ≠ .Str str)
    (call : s.push_node_slow node poly = .ok out) : out.2.strs = s.strs := by
  rcases pushSlow_strs call with same | ⟨str, kind, _⟩
  · exact same
  · exact (other str kind).elim

/-- Constructing a free variable preserves the string arena. -/
theorem freeVariable_strs {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.strs = s.strs := by
  unfold scope_backend.Storage.free_variable at call
  wind_using call [recordFree_strs]
  all_goals
    cases Result.ok_injective call
    first | rfl | assumption

private theorem same_after_hint {st output : scope_backend.Storage} {hash : U64} {key id : U32}
    (call : (do
      let tag ← lift (UScalar.cast .U32 hash)
      let hints ← st.hints.insert tag id
      .ok (some id, { st with hints := hints })) = Result.ok (some key, output)) :
    output.strs = st.strs := by
  simp only [lift, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  rfl

private theorem constructArtifact_strs {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (wf : TermStoreWF s)
    (call : s.construct_artifact node poly = .ok (some key, s')) : StrArenaStep s.strs node s'.strs := by
  unfold scope_backend.Storage.construct_artifact scope_backend.Storage.node at call
  split at call
  · exact .inl (freeVariable_strs call)
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
        obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
        cases hit with
        | none => cases Result.ok_injective foundAt
        | some =>
          cases Sum.inr.inj (Result.ok_injective foundAt)
          cases Result.ok_injective call
          exact .inl rfl
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        cases inlineResult with
        | none =>
          cases (try_push_inline_spec wf inlineAt : inline = s)
          obtain ⟨⟨slowResult, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
          cases slowResult with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            rw [same_after_hint call]
            exact pushSlow_strs slowAt
        | some inlineKey =>
          cases inlineKey with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            rw [same_after_hint call]
            exact tryPushInline_strs inlineAt
    · simp only [Bool.eq_false_iff.mpr okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call

private def StringBytesOK (str : alloc.sync.Arc String) : Prop :=
  ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
    alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
    alloc.string.String.from_utf8 v = .ok (.Ok str)

private theorem strBytesOK_of_owned {str : alloc.sync.Arc String} {field : Str}
    (made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str field =
      .ok (alloc.sync.Arc.deref str)) : StringBytesOK str := by
  have asStr : StdModel.stringOfStr field = .ok str := made
  have valid : StdModel.utf8Error field.val 0 = none := by
    unfold StdModel.stringOfStr at asStr
    split at asStr
    · exact Leap.Image.utf8Error_of_fromUTF8 _ (by assumption) _
    · exact (vis_not_ok asStr).elim
  obtain ⟨vec, converted, val⟩ :=
    Leap.Image.spec_eq_ok (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 field (fun _ _ => rfl))
  have same : alloc.vec.Vec.deref vec = field := by
    subst field
    apply Slice.ext
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  refine ⟨field, vec, strOfString_stringOfStr asStr, converted, ?_⟩
  unfold alloc.string.String.from_utf8 core.str.converts.from_utf8
  simp only [same, valid, bind_ok, asStr]

/-- A completed hinted string-node write has read the literal's UTF-8 bytes. -/
theorem nodeStringBytesOK {s sc : scope_backend.Storage} {str : alloc.sync.Arc String}
    {poly : Bool} {key : U32}
    (call : s.node (.Str str) poly true = .ok (some key, sc)) : StringBytesOK str := by
  unfold scope_backend.Storage.node at call
  simp only [↓reduceIte] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨ready, _, call⟩ := bind_eq_ok call
  cases ready with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨hash, hashAt, _⟩ := bind_eq_ok call
    unfold verified_node_eq.fingerprint at hashAt
    simp only [lift, bind_ok] at hashAt
    obtain ⟨bytes, encoded, _⟩ := bind_eq_ok hashAt
    change StdModel.strOfString str = .ok bytes at encoded
    have roundtrip := Leap.Image.utf8_strOfString encoded
    have owned : StdModel.stringOfStr bytes = .ok str := by
      unfold StdModel.stringOfStr
      change (match Leap.Image.utf8 (Leap.Image.bytesN bytes.val) with
        | some text => Result.ok text
        | none => Result.fail _) = .ok str
      rw [roundtrip]
    exact strBytesOK_of_owned owned

private theorem preserveNodeStrs {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (store : TermStoreWF s)
    (stringBytes : ∀ str, node = .Str str → StringBytesOK str)
    (prior : ∀ i str, arenaCell s.strs i = some str → StringBytesOK str)
    (call : s.node node poly true = .ok (some key, sc)) :
    ∀ i str, arenaCell sc.strs i = some str → StringBytesOK str := by
  have spec := storage_node_spec store call
  intro i str cell
  rcases constructArtifact_strs store (show s.construct_artifact node poly = _ from call) with same | ⟨added, rfl, push⟩
  · exact prior i str (by rwa [← same])
  · have room : arenaLen s.strs < Usize.max := by
      have addedCall := push
      unfold verified_arena.Arena.push at addedCall
      obtain ⟨tail, written, done⟩ := bind_eq_ok addedCall
      have length := congrArg List.length (Leap.Refinement.Models.vec_push_val written)
      have after := spec.1.strs.bounded
      have newTail : sc.strs.tail = tail :=
        (congrArg verified_arena.Arena.tail (Result.ok_injective done)).symm
      have baseEq : sc.strs.base = s.strs.base :=
        (congrArg verified_arena.Arena.base (Result.ok_injective done)).symm
      simp only [arenaLen, baseEq, newTail, length, List.length_append, List.length_singleton] at after ⊢
      omega
    obtain ⟨_, _, _, latest, others⟩ := arena_push_wf store.strs room push
    by_cases new : i = arenaLen s.strs
    · rw [new, latest] at cell
      cases Option.some.inj cell
      exact stringBytes _ rfl
    · exact prior i str (by rwa [others i new] at cell)

/-- String arena entries remain UTF-8 during hinted node construction. The
fingerprint of a newly interned string reads its UTF-8 bytes first. -/
theorem storage_node_strs_utf8 {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (store : TermStoreWF s)
    (prior : ∀ i str, arenaCell s.strs i = some str → StringBytesOK str)
    (call : s.node node poly true = .ok (some key, sc)) :
    ∀ i str, arenaCell sc.strs i = some str → StringBytesOK str := by
  apply preserveNodeStrs store _ prior call
  intro str isString
  subst node
  exact nodeStringBytesOK call

/-- The term reader's node construction preserves the UTF-8 round trip of every
string-arena entry. A new string comes from the decoded byte slice of its wire record. -/
theorem TermNodeAt.construct_strs_utf8 {s sc : scope_backend.Storage}
    {a : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {rec : ModuleWire.TermRec} {node : expr_ast.Node} {poly : Bool} {key : U32}
    (operand : TermNodeAt a imports rec node) (store : TermStoreWF s)
    (prior : ∀ i str, arenaCell s.strs i = some str → StringBytesOK str)
    (call : s.construct_artifact node poly = .ok (some key, sc)) :
    ∀ i str, arenaCell sc.strs i = some str → StringBytesOK str := by
  apply preserveNodeStrs store _ prior call
  intro str isString
  subst node
  cases rec <;> try exact operand.elim
  obtain ⟨field, _, made⟩ := operand
  exact strBytesOK_of_owned made

private theorem TermRowsRead.level_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records out tail outRows outNeeds outLiterals) :
    outRows.levels = rows.levels ∧ outRows.level_parameters = rows.level_parameters := by
  induction trace with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

/-- The ordered syntax passes preserve the physical store before any payload
row is checked. Imported universe operands are read at their actual table slots. -/
theorem ReplayBinds.syntax_store {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    (store : StoreOK opened.t.u.levels opened.t.scope)
    (levels : LevelArenaWF opened.t.u.levels) (inst : InstOK opened.t)
    (imported : ImportedUniversesOK opened.t.u.levels call.imported.deref) :
    StoreOK call.afterTerms.t.u.levels call.afterTerms.t.scope ∧
      LevelArenaWF call.afterTerms.t.u.levels ∧ InstOK call.afterTerms.t ∧
      ArenaExtends opened.t.u.levels call.afterTerms.t.u.levels ∧
      TermArenasExtend opened.t.scope call.afterTerms.t.scope ∧
      LocalUniversesOK call.afterTerms.t.u.levels rows := by
  obtain ⟨_, _, _, afterNames, _, named, _, _, _, _, _, names, _, _, levelRows⟩ := read_tables_rows call.readTables
  obtain ⟨namedTerms, namedLevels, namedFlags⟩ := names.level_frame
  have initialLevels : LocalUniversesOK afterNames.t.u.levels named := by
    have initial := call.init
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at initial
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initial
    simp [LocalUniversesOK, namedLevels, namedFlags, ← Result.ok_injective initial, alloc.vec.Vec.new]
  obtain ⟨tablesWF, levelGrowth, localColumns, importedColumns, tablesTerms⟩ :=
    levelRows.universe_store (namedTerms.symm ▸ levels) initialLevels (namedTerms.symm ▸ imported)
  obtain ⟨_, _, _, _, _, _, _, _, dirTerms, dirLevels, dirFlags, _, _⟩ := directory_placement call.readDirectory
  have skeleton := congrArg term.Terms.scope tablesTerms
  have tablesScope : call.afterTables.t.scope = afterNames.t.scope := skeleton
  have storeAt : StoreOK call.afterDir.t.u.levels call.afterDir.t.scope := by
    rw [dirTerms, tablesScope]
    exact (namedTerms.symm ▸ store).mono_levels levelGrowth tablesWF.mem
  have instAt : InstOK call.afterDir.t := by
    rw [dirTerms, tablesTerms]
    exact (namedTerms.symm ▸ inst).level_grow levelGrowth
  have levelOperands : UniverseOperandsOK call.afterDir.t.u.levels call.dirRows call.imported.deref := by
    apply UniverseOperandsOK.of_columns
    · simpa only [LocalUniversesOK, dirTerms, dirLevels, dirFlags] using localColumns
    · rw [dirTerms]
      exact importedColumns
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  obtain ⟨output, instOutput, outputLevels, nodes⟩ := terms.store_ok levelOperands storeAt instAt
  refine ⟨output, ?_, instOutput, ?_, ?_, ?_⟩
  · rwa [outputLevels, dirTerms]
  · rw [outputLevels, dirTerms]
    simpa only [namedTerms] using levelGrowth
  · simpa only [dirTerms, tablesScope, namedTerms] using nodes
  · obtain ⟨levelsKept, flagsKept⟩ := terms.level_frame
    simpa only [LocalUniversesOK, outputLevels, dirTerms, levelsKept, flagsKept, dirLevels, dirFlags]
      using localColumns

/-- At the first payload block, every reserved declaration key is absent from
the opened receiver. Reading the syntax tables and directory preserves both
the effective declaration table and the rows saved by its active mask. -/
theorem ReplayBinds.payload_prefix_fresh {opened replayed : parse.Input}
    {reader : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (call : ReplayBinds opened replayed reader arg tag rows addresses) :
    DirectoryRowFrame opened call.afterTerms rows.declarations.val ∧ rows.declarations.val.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, names, _, _, levels⟩ := read_tables_rows call.readTables
  obtain ⟨namesFrame, namesDecls⟩ := names.decl_frame
  obtain ⟨levelsFrame, levelsDecls⟩ := levels.decl_frame
  have tablesFrame := namesFrame.trans levelsFrame
  have empty : call.tables.declarations.val = [] := by
    rw [levelsDecls, namesDecls]
    have initial := call.init
    unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at initial
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at initial
    rw [← Result.ok_injective initial]
    rfl
  obtain ⟨blocks, _, _, _, columns, distinct, _, directoryFrame⟩ := directory_placement call.readDirectory
  obtain ⟨_, _, declared, _, _, _, _, _⟩ := columns
  obtain ⟨_, _, _, _, _, terms⟩ := read_terms_decoded call.readTerms
  obtain ⟨termsFrame, termsDecls⟩ := terms.decl_frame
  simp only [empty, List.nil_append] at declared
  rw [termsDecls, declared]
  refine ⟨⟨(tablesFrame.trans directoryFrame.1.1).trans termsFrame, ?_⟩, distinct⟩
  intro key found
  simpa only [tablesFrame.1.1] using directoryFrame.1.2 key found

end Layered.Check.ModuleCodec
