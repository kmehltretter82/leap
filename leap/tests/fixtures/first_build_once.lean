import Lake
open Lake DSL System

package root

require dep from "dep"

#eval IO.eprintln "the configuration says this"

@[default_target]
lean_lib Root

/-- Writes the command line that it runs under, and what a `lake` that it starts prints. -/
@[default_target]
target ran pkg : FilePath := Job.async do
  let command ← IO.FS.readFile "/proc/self/cmdline"
  let nested ← IO.Process.output { cmd := "lake", args := #["env", "echo", "nested"], cwd := pkg.dir }
  IO.FS.writeFile (pkg.dir / "ran.txt") (command ++ nested.stdout)
  return pkg.dir / "ran.txt"
