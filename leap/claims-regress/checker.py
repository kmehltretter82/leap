"""checker.py LEAP CLAIM OUT: what `leanchecker` says of theorems that a claim proves and that other modules of a project have too, or
whose statements mean something else there, in the new directory OUT. leap writes no `.olean` files: stock Lean and checker.lean do.
LEAP is an installation's `leap`, beside its verifier."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here, leap, claim, out = Path(__file__).parent, Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(sys.argv[3])
stock = Path(os.environ.get('ELAN_HOME') or Path.home() / '.elan') / 'toolchains/leanprover--lean4---v4.36.0'
(out / 'VLean').mkdir(parents=True)
out = out.resolve()
env = {**os.environ, 'LEAN_PATH': f'{out}:{stock}/lib/lean'}


def lean(*args): subprocess.run([stock / 'bin/lean', *args], env=env, check=True, cwd=out)


for name, text in {
    'Def': 'def double (n : Nat) : Nat := n + n\n',
    'Truth': 'import Def\ntheorem truth (n : Nat) : double n % 2 = 0 := (congrArg (· % 2) (Nat.two_mul n).symm).trans (Nat.mul_mod_right 2 n)\n',
    'Block': 'inductive Block where | mk\ninductive Nest where | mk : List Nest → Nest\n',
    'VLean/Core': (here.parent / 'lean-vlean/VLean/Core.lean').read_text(),
    'Ordinary': (here / 'demo/Demo/Ordinary.lean').read_text().replace('import VLean\n', 'import VLean.Core\n'),
    'First': 'module\npublic import VLean.Core\npublic axiom T : @VLean.sound = @VLean.sound\n',
    'Second': 'module\nimport First\npublic def dummy := Prop\n',
    'Third': 'module\nimport Second\npublic import VLean.Core\npublic theorem T : @VLean.sound = @VLean.sound := Eq.refl @VLean.sound\n',
    'Other': 'module\npublic axiom T : True\n',
    'Between': 'module\nimport Other\npublic theorem by_axiom : True := T\n',
    'Lone': 'module\nimport Between\npublic theorem T : True := True.intro\n',
}.items():
    (out / f'{name}.lean').write_text(text)
    lean(f'{name}.lean', '-o', f'{name}.olean')
(out / 'leanchecker').symlink_to(leap)

ITSELF, UNSEEN = "Itself: while replaying declaration 'double_even':\nunknown constant double_even\n", "Using: unknown constant 'lemma'"
AXIOM = 'error: Stated: stated: the vlean certificate of `stated` is refused: its statement rests on the axiom `U`'
def twice(theorem, module, name, first, second): return f"Cannot check '{theorem}' in {module}: both {first} and {second} declare '{name}', and"
# The modules that a root imports, in this order and others, or one that is the root, and what is wrong with it:
# a part of the message, or two for `--fresh` and the default mode.
CASES = {
    'a claim': ([['Cert']], None),
    'with a proof beside it': ([['Cert', 'Valid'], ['Valid', 'Cert']], None),
    'with a proof by itself beside it': ([['Cert', 'Itself'], ['Itself', 'Cert']], ITSELF),
    'with a proof by what is not imported beside it': ([['Lemma', 'Cert', 'Using'], ['Using', 'Cert', 'Lemma'], ['Cert', 'Lemma', 'Using']], UNSEEN),
    'over a proof': ([['CertOver']], twice('double_even', 'CertOver', 'double_even', 'Valid', 'CertOver')),
    'below a proof': ([['ValidOver']], twice('double_even', 'ValidOver', 'double_even', 'Cert', 'ValidOver')),
    'below a proof by a lemma of the claim': ([['ByLemma'], ['Cert', 'ByLemma'], ['ByLemma', 'Cert']], twice('double_even', 'ByLemma', 'double_even', 'Cert', 'ByLemma')),
    'beside a proof by a lemma of another proof': ([['ByOther', 'Cert'], ['Cert', 'ByOther']], twice('double_even', 'ByOther', 'double_even', 'Valid', 'ByOther')),
    'an axiom in its statement': ([['Stated']], AXIOM),
    'an axiom in its statement that another module proves': ([['Stated', 'Proves'], ['Proves', 'Stated']], AXIOM),
    'an axiom in its statement that is a theorem of another import': ([['StatedOverBoth']], twice('stated', 'StatedOverBoth', 'U', 'Forbidden', 'Proves')),
    # In one module, without imports.
    'alone': ([['Flat']], None),
    'a recursor that is an unsafe axiom': ([['FlatUnsafeRec']], "Cannot check 'double_even' in FlatUnsafeRec: FlatUnsafeRec declares 'Nat' without the 'Nat.rec' that"),
    'a quotient without its induction': ([['FlatNoInd']], "without the 'Quot.ind' that belongs to it"),
    'a quotient with an unsafe constructor': ([['FlatUnsafeMk']], "'Quot.mk'"),
    'a quotient without its constructor': ([['FlatNoMk']], "'Quot.mk'"),
    'a quotient without its lift': ([['FlatNoLift']], "without the 'Quot.lift' that belongs to it"),
    # The merge of `--fresh` refuses these before the check of what a certificate rests on.
    'the same recursor twice': ([['FlatTwoRec']], ("environment already contains 'True.rec'", "FlatTwoRec declares 'True.rec' twice")),
    'the same constant of the quotient twice': ([['FlatTwoInd']], ("environment already contains 'Quot.ind'", "FlatTwoInd declares 'Quot.ind' twice")),
    'an axiom in place of a constructor of lists': ([['FlatOwnNil']], None),
    'that axiom twice': ([['FlatOwnNilTwice']], ("environment already contains 'List.nil'", "FlatOwnNilTwice declares 'List.nil' twice")),
    'that axiom twice in an import': ([['OverSupport']], ("environment already contains 'List.nil'", "in OverSupport: SupportNilTwice declares 'List.nil' twice")),
    'a definition in place of a constructor of lists': ([['FlatNilByTheorem']], None),
    'that definition by an axiom that is a theorem too': ([['FlatNilByAxiomFirst']], "FlatNilByAxiomFirst declares 'ReviewU' twice"),
    'that definition by a theorem that is an axiom too': ([['FlatNilByTheoremFirst']], "FlatNilByTheoremFirst declares 'ReviewU' twice"),
    'another such axiom twice': ([['FlatOwnConsTwice']], ("environment already contains 'List.cons'", "FlatOwnConsTwice declares 'List.cons' twice")),
    'a definition twice that only the kernel looks up': ([['FlatTwoEager']], ("environment already contains 'eagerReduce'", "FlatTwoEager declares 'eagerReduce' twice")),
    'a recursor of another type': ([['FlatOtherRec']], 'Invalid recursor Nat.rec'),
    'a nested type, which the claim says nothing of': ([['Nested']], 'the vlean certificate of `nested` is refused'),
    'a nested type without a recursor of its own': ([['NestedNoRec']], "declares 'Nest' without the 'Nest.rec_1' that belongs to it"),
    'a recursor that another module declares': ([['BesideRec']], 'Nat.rec'),
    # `Other` has the axiom that `Lone` proves below its import. That is refused over the module's own imports, whatever the claim.
    'an ordinary theorem that an import has as an axiom': ([['Cert', 'Lone'], ['Lone', 'Cert']], "environment already contains 'T'"),
    'a type that two modules have between them': ([['OverBlock']], "Cannot check 'over' in OverBlock: BlockType declares 'Block' without the 'Block.rec' that belongs to it"),
}
# Without claims, as leap is without them, also where `VLean` is imported: a second proof is checked where the first one is known.
PLAIN = {
    'two proofs': ([['Valid', 'Again'], ['Again', 'Valid'], ['VLean.Core', 'Valid', 'Again']], None),
    'a proof by itself, after another': ([['Valid', 'Itself']], None),
    'a proof by itself, before another': ([['Itself', 'Valid']], 'unknown constant'),
    'alone, by a proof': ([['Plain']], None),
    # Theorems about the axiom behind claims are no certificates.
    'theorems about the axiom': ([['Ordinary']], None),
    'one that an import has as an axiom, for itself': ([['Third']], None),
    'an ordinary theorem that an import has as an axiom, without a claim': ([['Lone']], None),
}


def check(case):
    what, k, imports, wrong, claims, fresh = case
    if isinstance(wrong, tuple): wrong = wrong[0 if fresh else 1]
    done = subprocess.run([out / 'leanchecker', *['--fresh'][:fresh], imports[0] if len(imports) == 1 else f'Root{k}'], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    ok = (done.returncode == 0) == (wrong is None) and (wrong or '') in done.stdout and ('Found a vlean certificate' in done.stdout) == (claims and fresh)
    said = '' if ok else f': exit {done.returncode}, expected {wrong}\n{done.stdout}'
    return f"{what}, {' '.join(imports)}{', fresh' if fresh else ''}: {'accepted' if done.returncode == 0 else 'refused'}{said}", ok


# With claims, the default mode checks the same.
cases = [(what, imports, wrong, claims, fresh) for of, claims in ((CASES, True), (PLAIN, False)) for what, (orders, wrong) in of.items() for imports in orders for fresh in ([True, False] if claims else [True])]
# The modules, and a root for each case.
lean('--run', here / 'checker.lean', claim, out, *(' '.join(imports) for _, imports, *_ in cases))
with ThreadPoolExecutor(4) as pool: results = list(pool.map(check, [(what, k, *rest) for k, (what, *rest) in enumerate(cases)]))
for said, _ in results: print(said)
sys.exit(not all(ok for _, ok in results))
