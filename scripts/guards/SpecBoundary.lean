import Lean

/-!
# The trusted specification's boundary

Run from the repository root, after `lake build`:

    lake env lean --run scripts/guards/SpecBoundary.lean [--owned NAME]… [--module M]…

The trusted specification (`Tamalean/Spec/`) is what a reader checks by hand to trust a theorem;
the rest of Tamalean (the engine, its split attacker, the proof library) is checked by Lean's
kernel against it and need not be read.  This script checks two things about the boundary
between them, and fails (exit code 1) when either does not hold.  Unlike `SpecClosure.lean`,
which reports what the statements' meaning reaches while the definitions move, it is strict from
the start.

**Imports.**  Every module whose name starts with `Tamalean.Spec` (every Lean file under
`Tamalean/Spec/`, and `Tamalean/Spec.lean`) imports, directly or through other modules, only
modules that are Lean's own, Mathlib's, or the specification's: never one of the engine, the
proof library, the theories, the examples or the tests.  The imports are read from the modules'
`.olean` headers, so the check is about what is imported, used or not (stronger than the walk of
`SpecClosure.lean`, which an unused import passes).  A module of Tamalean must be named
`Tamalean.Spec…`; any other module must come from Lean's toolchain (`Init`, `Std`, `Lean`, `Lake`)
or from `.lake/packages/`, where Lake puts Mathlib and the packages Mathlib requires (Tamalean
requires nothing but Mathlib).  The walk follows the imports of the specification's modules; it
does not enter Lean's or Mathlib's, which cannot import Tamalean.  On failure it prints the
chain of imports from a module of the specification to the module outside.

**Names.**  The model (`Model`, the top layer a human reads) is created in the specification, and
the names it owns are declared there: every constant named `Tamalean.Spec.Syntax.Model` or
`Tamalean.Spec.Syntax.Model.…` (by its user name, so a private constant counts too) is declared
in a module `Tamalean.Spec…`.  The check runs over the environment of `Tamalean.Spec`,
`Tamalean.Engine` and `Tamalean.Core`, so a name added in any of them is seen (`--module M`
imports more).  Today no such constant exists, so the check passes vacuously; it is there so that
the first one is declared in the specification.  `--owned NAME` adds a namespace to the owned
ones.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean System

namespace TamaleanGuards.SpecBoundary

/-- The specification's modules are named below this. -/
def specRoot : Name := `Tamalean.Spec

/-- The namespaces the specification owns: their constants are declared in `Tamalean.Spec…`. -/
def owned : Array Name := #[`Tamalean.Spec.Syntax.Model]

/-- The modules imported for the names check. -/
def modules : Array Name := #[`Tamalean.Spec, `Tamalean.Engine, `Tamalean.Core]

/-- The module of every Lean file under `Tamalean/Spec/`, and `Tamalean.Spec`. -/
def specModules : IO (Array Name) := do
  let mut mods := #[specRoot]
  let dir : FilePath := "Tamalean" / "Spec"
  if ← dir.isDir then
    for f in ← dir.walkDir do
      if f.extension == some "lean" then
        let parts := (f.withExtension "").components.filter (· != ".")
        mods := mods.push (parts.foldl (fun n c => .str n c) .anonymous)
  return mods.qsort Name.lt

/-- The imports of a module, from its `.olean` header. -/
def importsOf (m : Name) : IO (Array Name) := do
  let f ← findOLean m
  unless ← f.pathExists do
    throw <| IO.userError s!"no .olean for {m} ({f}): run `lake build` first"
  let (data, _) ← readModuleData f
  return data.imports.map (·.module)

/-- Why a module outside the specification may not be imported by it, or `none` if it may: a
module of Tamalean must be the specification's; any other must be Lean's or Mathlib's. -/
def outsideReason (sysroot packages : FilePath) (m : Name) : IO (Option String) := do
  if m.getRoot == `Tamalean then
    return if specRoot.isPrefixOf m then none else some "a module of Tamalean outside Tamalean.Spec"
  let f ← findOLean m
  let s := f.toString
  if s.startsWith sysroot.toString || s.startsWith packages.toString then return none
  return some s!"neither Lean's nor Mathlib's ({f})"

/-- The imports check: the chains from a specification module to a module outside. -/
def checkImports : IO (Array String) := do
  let sysroot ← findSysroot
  let packages := (← IO.currentDir) / ".lake" / "packages"
  let roots ← specModules
  -- breadth first from every specification module; `parent` gives the chain back
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := roots.foldl (·.insert ·) {}
  let mut todo := roots.toList
  let mut bad : Array String := #[]
  let mut checked : NameSet := {}
  while true do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      for i in ← importsOf m do
        if seen.contains i then continue
        seen := seen.insert i
        parent := parent.insert i m
        if specRoot.isPrefixOf i then
          todo := todo ++ [i]
        else if !checked.contains i then
          checked := checked.insert i
          if let some why ← outsideReason sysroot packages i then
            let mut chain := [i]
            let mut cur := i
            while true do
              match parent[cur]? with
              | some p => chain := p :: chain; cur := p
              | none => break
            bad := bad.push s!"{" → ".intercalate (chain.map toString)}: {why}"
  return bad

/-- The names check: the constants of an owned namespace declared outside the specification, by
module. -/
def checkOwners (env : Environment) (owned : Array Name) : Array (Name × Array Name) := Id.run do
  let mut byModule : Std.HashMap Name (Array Name) := {}
  for (n, _) in env.constants.toList do
    let u := (privateToUserName? n).getD n
    unless owned.any (·.isPrefixOf u) do continue
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless specRoot.isPrefixOf m do
      byModule := byModule.insert m ((byModule.getD m #[]).push n)
  return byModule.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    |>.map fun (m, ns) => (m, ns.qsort Name.lt)

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let rec option (flag : String) : List String → List Name
    | f :: n :: rest => if f == flag then n.toName :: option flag rest else option flag (n :: rest)
    | _ => []
  initSearchPath (← findSysroot)
  let specMods ← specModules
  let badImports ← checkImports
  for b in badImports do
    IO.println s!"spec boundary: imports outside the specification: {b}"
  let owned := owned ++ (option "--owned" args).toArray
  let env ← importModules ((modules ++ (option "--module" args).toArray).map ({ module := · })) {}
  let badOwners := checkOwners env owned
  for (m, ns) in badOwners do
    IO.println s!"spec boundary: declared in {m}, outside the specification: \
      {", ".intercalate (ns.toList.map toString)}"
  let nBad := badOwners.foldl (· + ·.2.size) 0
  let ms := (← IO.monoMsNow) - start
  IO.println s!"spec boundary: {specMods.size} modules of Tamalean.Spec, \
    {badImports.size} imports reaching outside it; \
    {nBad} constants of {", ".intercalate (owned.toList.map toString)} declared outside it, \
    of {env.header.moduleNames.size} modules ({ms / 1000}.{(ms % 1000) / 100} s)"
  return if badImports.isEmpty && badOwners.isEmpty then 0 else 1

end TamaleanGuards.SpecBoundary

def main (args : List String) : IO UInt32 := TamaleanGuards.SpecBoundary.main args
