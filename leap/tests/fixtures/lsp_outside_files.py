"""LSP test: `lean --server` on a file outside any Lake project (#1053). Lean's server runs `lake setup-file` for it in its
own directory, whose project configures the file. The other modules, with all that they import, come from `LEAN_PATH`: each
from the first directory that has its top-level name. `lsp_outside_files.py make DIRECTORY` makes the projects in PROJECTS
there, to be built in this order; `lsp_outside_files.py change DIRECTORY` then makes the changes in CHANGES;
`lsp_outside_files.py LEAN DIRECTORY` prints the messages of each case as JSON."""
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from threading import Lock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

OUT = ".lake/build/lib/lean"
DEP = "app/.lake/packages/dep"


def config(name: str, targets: list[str], options: str = "", **libraries: str) -> str:
    """A `lakefile.toml` with the libraries given by the one root of each."""
    return f"name = \"{name}\"\ndefaultTargets = {json.dumps(targets)}\n{options}" + "".join(
        f"[[lean_lib]]\nname = \"{library}\"\nroots = [\"{root}\"]\n" for library, root in libraries.items())


PROJECTS = {
    # `Unbuilt` is declared here, and built only in `b`.
    "a": {"lakefile.toml": config("a", ["Lib", "OnlyA"], Lib="Lib", OnlyA="OnlyA", Unbuilt="Unbuilt"),
          "Lib.lean": "import Lib.Basic\n", "Lib/Basic.lean": "def value := 7\n", "OnlyA.lean": "def valA := 7\n", "Unbuilt.lean": "def built := 1\n"},
    "b": {"lakefile.toml": config("b", ["Lib", "OnlyB", "Unbuilt"], "leanOptions = {autoImplicit = false}\n", Lib="Lib", OnlyB="OnlyB", Unbuilt="Unbuilt"),
          "Lib.lean": "import Lib.Basic\nimport Lib.Extra\n", "Lib/Basic.lean": "def value := 42\n", "Lib/Extra.lean": "def extra := 1\n",
          "OnlyB.lean": "def valB := 42\n", "Unbuilt.lean": "def built := 777\n"},
    "custom": {"lakefile.toml": config("custom", ["Lib"], "buildDir = \"artifacts\"\nleanLibDir = \"oleans\"\n", Lib="Lib"),
               "Lib.lean": "import Lib.Basic\n", "Lib/Basic.lean": "def value := 9\n"},
    # Its library has a place for every module, also for `Init`.
    "wild": {"lakefile.lean": "import Lake\nopen Lake DSL\npackage wild\n@[default_target]\nlean_lib Wild where\n  srcDir := \"src\"\n  globs := #[.submodules .anonymous]\n",
             "src/Foo.lean": "prelude\naxiom foo : Prop\n"},
    # The package and the project share the name `Shared`.
    "app": {"lakefile.toml": config("app", ["Lib", "OnlyApp", "Second"], "[[require]]\nname = \"dep\"\npath = \".lake/packages/dep\"\n",
                                    Lib="Lib", OnlyApp="OnlyApp", Second="Shared.Second"),
            "Lib.lean": "import Lib.Basic\n", "Lib/Basic.lean": "def value := 11\n", "OnlyApp.lean": "import Dep\nimport Shared.First\ndef valApp := 11\n",
            "Shared/Second.lean": "def second := 2\n",
            ".lake/packages/dep/lakefile.toml": config("dep", ["Dep"], Dep="Dep", First="Shared.First"), ".lake/packages/dep/Dep.lean": "def dep := 100\n",
            ".lake/packages/dep/Shared/First.lean": "def first := 1\n"},
    "app/nested": {"lakefile.toml": config("nested", ["Nested"], Nested="Nested"), "Nested.lean": "def nested := 42\n"},
    "other": {"lakefile.toml": config("other", ["Dep"], Dep="Dep"), "Dep.lean": "def dep := 40\n"},
}
OPTION = {number: config("new-option", ["Lib"], f"leanOptions = {{maxRecDepth = {number}}}\n", Lib="Lib") for number in [1000, 2000]}
# What changes in projects once they are built: None is a directory. They are like the first else.
CHANGES = {
    "new-import": {"Lib/Basic.lean": "import Absent\ndef value := 89\n"},
    "new-value": {"Lib/Basic.lean": "def value := 88\n"},
    "restored-value": {"Lib/Basic.lean": "def value := 88\n"},
    "new-option": {"lakefile.toml": OPTION[2000]},
    "broken-elsewhere": {"OnlyA.lean": "import OnlyA\n"},
    "other-version": {},
    "built-by-leap": {},
    "with-lean": {f"{OUT}/Lean": None},
    "with-std": {f"{OUT}/Std": None},
    "with-lake": {f"{OUT}/Lake": None},
}
PROJECTS |= {name: PROJECTS["a"] for name in CHANGES}
PROJECTS["new-option"] = {"lakefile.toml": OPTION[1000], "Lib.lean": "import Lib.Basic\n", "Lib/Basic.lean": (
    "import Lean\nopen Lean Elab Term\nelab \"max_rec_depth\" : term => return mkNatLit ((← getOptions).get `maxRecDepth 0)\n"
    "def value : Nat := max_rec_depth\n")}
VALUE, ONLY_B, EXTRA = "import Lib.Basic\n#eval value\n", "import OnlyB\n#eval valB\n", "import Lib.Extra\n#eval extra\n"
SECOND, ONLY_APP = "import Shared.Second\n#eval second\n", "import OnlyApp\n#eval valApp + dep\n"
# Only `b` turns `autoImplicit` off.
IMPLICIT = "def ident (x : \u03b1) := x\n"
# The server's directory, the entries of LEAN_PATH, and the file.
CASES = {
    "in the project": ("a", [], VALUE),
    "in the project, with its LEAN_PATH": ("a", ["a"], VALUE),
    "with neither": ("outside", [], VALUE),
    "LEAN_PATH alone": ("outside", ["a"], VALUE),
    "a directory without modules first": ("outside", [".", "a"], VALUE),
    "a relative directory": ("outside", ["../a"], VALUE),
    "the first of two": ("outside", ["a", "b"], VALUE),
    "the first of two, the other way": ("outside", ["b", "a"], VALUE),
    "a module of the second": ("outside", ["a", "b"], ONLY_B),
    "the project's own before LEAN_PATH": ("a", ["b"], VALUE),
    "beside the project": ("a", ["b"], ONLY_B),
    "a module that the first lacks": ("outside", ["a", "b"], EXTRA),
    "a module of the first, the other way": ("outside", ["b", "a"], EXTRA),
    "a module that the first has not built": ("outside", ["a", "b"], "import Unbuilt\n#eval built\n"),
    "modules of two projects": ("outside", ["a", "b"], "import OnlyA\nimport OnlyB\n#eval valA + valB\n"),
    "the project's options": ("b", [], VALUE + IMPLICIT),
    "no options by LEAN_PATH": ("outside", ["b"], VALUE + IMPLICIT),
    "no imports and no options": ("outside", ["b"], IMPLICIT),
    "only the toolchain's modules": ("outside", ["b"], "import Lean.Data.Json\n#eval 1\n"),
    "the server's options beside LEAN_PATH": ("b", ["a"], "import OnlyA\n#eval valA\n" + IMPLICIT),
    "a directory that the project names": ("outside", ["custom/artifacts/oleans"], VALUE),
    "one that it doesn't have": ("outside", ["custom"], VALUE),
    "a library of all modules": ("outside", ["wild"], "import Foo\n#check foo\n"),
    "a library of all modules first": ("outside", ["wild", "a"], VALUE),
    "a project with a package": ("outside", [DEP, "app"], "import Dep\nimport Lib.Basic\n#eval value + dep\n"),
    "a module that needs the package": ("outside", [DEP, "app"], ONLY_APP),
    "a module without its package": ("outside", ["app"], ONLY_APP),
    "a package that isn't there": ("outside", ["app"], "import Lib.Basic\nimport Dep\n#eval value\n"),
    "another project for the package": ("outside", ["other", DEP, "app"], ONLY_APP),
    "a name that the package has too": ("outside", [DEP, "app"], SECOND),
    "a name that the package has too, the other way": ("outside", ["app", DEP], SECOND),
    "imports that changed since the build": ("outside", ["new-import"], VALUE),
    "a value that changed since the build": ("outside", ["new-value"], VALUE),
    "a value that changed since Lake restored the build": ("outside", ["restored-value"], VALUE),
    "an option that changed since the build": ("outside", ["new-option"], VALUE),
    "a package's option that changed with its revision": ("outside", ["pinned/.lake/packages/package", "pinned"], "import Package\n#eval value\n"),
    "a build of another version of Lean": ("outside", ["other-version"], VALUE),
    "a project that only leap has built, before another": ("outside", ["built-by-leap", "b"], VALUE),
    "another module that is broken now": ("outside", ["broken-elsewhere"], VALUE),
    "a directory before Lean's own modules": ("outside", ["with-lean"], "import Lean.Data.Json\n#eval 1\n"),
    "a directory before Lean's own modules, with an import of the project": ("outside", ["with-lean"], "import Lean.Data.Json\nimport Lib.Basic\n#eval value\n"),
    "the project's import before Lean's own": ("outside", ["with-lean"], VALUE),
    "Lean's own modules in the project's server": ("a", ["with-lean"], "import Lean.Data.Json\nimport Lib.Basic\n#eval value\n"),
    "a directory before what Lean's own modules import": ("outside", ["with-std"], "import Lean.Data.Json\n#eval 1\n"),
    "a directory before what Lean's module doesn't import": ("outside", ["with-std"], "import Lean.Data.Name\n#eval 1\n"),
    "a directory of Lean's that the file doesn't need": ("outside", ["with-lake"], "import Lean.Data.Json\nimport Lib.Basic\n#eval value\n"),
    "the LEAN_PATH of lake env": ("a", ["env a"], VALUE),
    "the LEAN_PATH of lake env, with Lean's own modules": ("a", ["env a"], "import Lean.Data.Json\n#eval 1\n"),
    "the LEAN_PATH of lake env, outside the project": ("outside", ["env a"], "import Lean.Data.Json\nimport Lib.Basic\n#eval value\n"),
    "the LEAN_PATH of lake env, with a package": ("outside", ["env app"], ONLY_APP),
    "a link to the toolchain's directory": ("outside", ["a", "toolchain"], "import Lean.Data.Json\nimport Lib.Basic\n#eval value\n"),
    "a directory after the toolchain's": ("outside", ["toolchain", "with-lean"], "import Lean.Data.Json\nimport Lib.Basic\n#eval value\n"),
    "a directory before the toolchain's": ("outside", ["with-lean", "toolchain"], "import Lean.Data.Json\n#eval 1\n"),
    "a module that the toolchain lacks": ("outside", ["toolchain", "with-lean"], "import Lean.Absent\n"),
    "a project inside the server's": ("app", ["app/nested"], "import Nested\n#eval nested\n"),
}


def make(root: Path) -> None:
    for project, files in PROJECTS.items():
        for file, text in files.items():
            (root / project / file).parent.mkdir(parents=True, exist_ok=True)
            (root / project / file).write_text(text)
    for project in ["outside", DEP, *PROJECTS]:
        (root / project).mkdir(parents=True, exist_ok=True)
        (root / project / "lean-toolchain").write_text(os.environ["TOOLCHAIN"] + "\n")
    (root / "toolchain").symlink_to(Path(os.environ["SYSROOT"], "lib"))


def change(root: Path) -> None:
    for project, files in CHANGES.items():
        for file, text in files.items():
            if text is None:
                (root / project / file).mkdir(parents=True)
            else:
                (root / project / file).write_text(text)


def entry(root: Path, name: str) -> str:
    """The entry of LEAN_PATH for a project, or for a directory that is one itself; a relative one stays so. `env P` is what
    Lake has there for the project P."""
    if name.startswith("env "):
        lake = Path(os.environ["SYSROOT"], "bin/lake")
        return subprocess.run([lake, "env", "printenv", "LEAN_PATH"], cwd=root / name[4:], check=True, text=True, stdout=subprocess.PIPE).stdout.strip()
    if name == "toolchain":
        return str(root / "toolchain/lean")
    if name == ".":
        return str(root / "outside")
    directory = name if name.endswith("oleans") else f"{name}/{OUT}"
    return directory if name.startswith("..") else f"{root}/{directory}"


# leap's servers build a project's modules as they open a file, so those of one project run one after the other.
LOCKS = {name.split("/")[0]: Lock() for name in sorted(PROJECTS)}


def messages(lean: str, root: Path, case: str) -> list[str]:
    directory, entries, _ = CASES[case]
    names = {name.removeprefix("../").removeprefix("env ").split("/")[0] for name in [directory, *entries]}
    locks = [LOCKS[name] for name in sorted(names & LOCKS.keys())]
    for lock in locks:
        lock.acquire()
    try:
        return open_file(lean, root, case)
    finally:
        for lock in locks:
            lock.release()


def open_file(lean: str, root: Path, case: str) -> list[str]:
    directory, entries, text = CASES[case]
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    if entries:
        env["LEAN_PATH"] = ":".join(entry(root, e) for e in entries)
    file = root / "outside" / f"Open{list(CASES).index(case)}.lean"
    file.write_text(text)
    client = LspClient([lean, "--server"], root / directory, env)
    client.start()
    try:
        client.initialize((root / "outside").as_uri())
        client.did_open(file.as_uri(), text, 1)
        client.wait_for_diagnostics(file.as_uri(), 1)
        return [d["message"].strip().replace(str(root), "ROOT") for d in client.diagnostics.get(file.as_uri())]
    finally:
        client.close()


if sys.argv[1] == "make":
    make(Path(sys.argv[2]).resolve())
elif sys.argv[1] == "change":
    change(Path(sys.argv[2]).resolve())
elif sys.argv[1] == "projects":
    print("\n".join(PROJECTS))
else:
    root = Path(sys.argv[2]).resolve()
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda case: messages(sys.argv[1], root, case), CASES))
    print(json.dumps(dict(zip(CASES, results)), ensure_ascii=False))
