"""Which constants made on demand (`realizeConst`) the module's own environment has: equations, matchers' splitters, induction principles, and a theorem
and a compiled definition of the file's own. Each declaration is a function, and commands that ask for constants of it in random order: commands that keep
what they made, commands that discard it, proofs, tactic blocks that fail after they asked, definitions and examples. What a proof made stays on its
branch, and what a command discarded is in no environment until something asks again. At the end the module's data is made, as for its `.olean`."""
from random import Random

COMPONENT = 'realizations by branch'

PRELUDE = '''META
open Lean Meta Elab Tactic Command

/-- Ask for constants that are made for `f` on demand. -/
META def ask (kind : String) (f : Name) : MetaM Unit := do
  match kind with
  | "equations" => discard <| getEqnsFor? f
  | "cases" => executeReservedNameAction (f ++ `fun_cases)
  | "induction" => executeReservedNameAction (f ++ `induct)
  | "theorem" =>
    let n := f ++ `made
    realizeConst f n do
      addDecl <| .thmDecl { name := n, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
      modifyEnv (congrKindsExt.insert · n #[.eq])
      setFunIndInfo { funName := f, funIndName := n, levelMask := #[], params := #[] }
  | _ =>
    let n := f ++ `code
    realizeConst f n do
      addAndCompile <| .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe }

elab "ask " k:str f:ident : tactic => do ask k.getString (← realizeGlobalConstNoOverload f)
elab "#ask " k:str f:ident : command => liftTermElabM do ask k.getString (← realizeGlobalConstNoOverload f)
elab "#ask_discarded " k:str f:ident : command => liftTermElabM <| withoutModifyingEnv do ask k.getString (← realizeGlobalConstNoOverload f)

META def made (env : Environment) (f : Name) : List Name :=
  [f ++ `eq_1, f ++ `eq_def, mkPrivateName env (f ++ `match_1 ++ `splitter), f ++ `match_1 ++ `splitter, f ++ `induct, f ++ `fun_cases, f ++ `made, f ++ `code]

/-- Which of them the environment has. -/
elab "#has " f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f
  let env ← getEnv
  let all := made env f
  logInfo m!"{all.filter (env.contains (skipRealize := true))} in its view, {all.filter (env.setExporting true |>.contains (skipRealize := true))} in the exported one"

/-- Which of them the module's data has. -/
elab "#data " f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload f
  let env ← getEnv
  let all := made env f
  let data ← mkModuleData env .private
  let exported ← mkModuleData env .exported
  logInfo m!"constants {all.filter data.constNames.contains}, names of code {all.filter data.extraConstNames.contains}, exported {all.filter exported.constNames.contains}"
'''
KINDS = ['equations', 'cases', 'induction', 'theorem', 'code']
STEPS = ['#ask "{k}" {f}', '#ask_discarded "{k}" {f}', '#ask_discarded "{k}" {f}', 'theorem {t} : True := by ask "{k}" {f}; trivial',
         'theorem {t} : True := by ask "{k}" {f}; trivial', 'theorem {t} : True := by first | (ask "{k}" {f}; fail) | trivial',
         'def {t} : Nat := by ask "{k}" {f}; exact 0', 'example : True := by ask "{k}" {f}; trivial']


def declarations(r: Random, n: int) -> tuple[str, list[str]]:
    module = r.random() < .5
    head = 'module\n\npublic meta import Lean\npublic import Lean\npublic section' if module else 'import Lean'

    def declaration(i: int) -> str:
        f = f'f{i}'
        lines = [f'def {f} : List Nat → List Nat → Nat\n  | [], _ => 0\n  | _, [] => 1\n  | _ :: xs, _ :: ys => {f} xs ys + 1']
        # Few kinds, so that one of them is asked for again.
        kinds = r.sample(KINDS, r.randint(1, 2))
        for j in range(r.randint(1, 4)):
            lines += [r.choice(STEPS).format(k=r.choice(kinds), f=f, t=f'{f}_{j}'), f'#has {f}']
        return '\n'.join([*lines, f'#data {f}'])
    return PRELUDE.replace('META\nopen', head + '\nopen').replace('META ', 'meta ' if module else ''), [declaration(i) for i in range(n)]
