import Lean

/-!
# The trusted specification's boundary

Run from the repository root, after `lake build`:

    lake env lean --run scripts/guards/SpecBoundary.lean [--owned NAME]… [--module M]…

The trusted specification (`Tamalean/Spec/`) is what a reader checks by hand to trust a theorem;
the rest of Tamalean (the engine, its split attacker, the proof library) is checked by Lean's
kernel against it and need not be read.  This script checks three things about the
specification, and one about every library, and fails (exit code 1) when one does not hold.
Unlike `SpecClosure.lean`, which reports what the statements' meaning reaches while the
definitions move, it is strict from the start.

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
the names it owns are declared there: every constant named `Tamalean.Spec.Model` or
`Tamalean.Spec.Model.…` (the model's functions and its statements; by its user name, so a
private constant counts too) is declared
in a module `Tamalean.Spec…`.  The check runs over the environment of `Tamalean.Spec`,
`Tamalean.Engine` and `Tamalean.Metatheory`, so a name added in any of them is seen (`--module M`
imports more).  Today no such constant exists, so the check passes vacuously; it is there so that
the first one is declared in the specification.  `--owned NAME` adds a namespace to the owned
ones.

**Namespaces.**  The namespaces of the specification follow its file paths: every constant that
a module of the specification declares is named below the namespace of the module's folder
(`Tamalean/Spec/Statements.lean` and `Tamalean/Spec/Traces.lean` below `Tamalean.Spec`);
deeper namespaces are allowed.  The folder `Tamalean/Spec/Model/`, which holds the library
`Tamalean.Spec.Model`, adds no namespace: `Tamalean/Spec/Model/Term.lean` declares below
`Tamalean.Spec` too, so that the structure `Model` and its statements share one namespace.
A theory has a namespace of its own: `Tamalean/Spec/Model/Theories/AC.lean` declares below
`Tamalean.Spec.Theories.AC`.  The files of proofs are the other exception: a proof sits next
to what it proves, so that dot notation finds it (`h.symm` finds `GFact.EqModE.symm` only in the
namespace of `GFact.EqModE`), and a module under `…/Proofs/` declares below the namespace of the
folder that holds `Proofs/` (`Tamalean/Spec/Model/Proofs/Theories/AC.lean` below
`Tamalean.Spec`: it proves `AC.comm` and `EquationalEq.of_instances`).  The check reads
the constants by their user names, so a private constant counts too, and so does a name that
Lean generates (`f.match_1`, `f.eq_1`, an instance's name), which is placed in the current
namespace.  Lean may also generate, in a module of the specification, an equation lemma of a
constant declared outside it (`List.foo.eq_1`): such a name is skipped.

**Libraries.**  Outside the specification, every constant that a module declares is named below
its library (of `lakefile.toml`, the one whose name is the longest prefix of the module's), or
extends a constant of another library, or of Lean or Mathlib, for dot notation
(`Tamalean.Spec.GTerm.foo`).  Skipped: the names Lean generates, options (`tamalean.…`), `initFn`
and syntax categories.  The check imports what `lake build` and `lake test` build.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean System

namespace TamaleanGuards.SpecBoundary

/-- The specification's modules are named below this. -/
def specRoot : Name := `Tamalean.Spec

/-- The namespaces the specification owns: their constants are declared in `Tamalean.Spec…`. -/
def owned : Array Name := #[`Tamalean.Spec.Model]

/-- The folder of the library `Tamalean.Spec.Model`, which adds no namespace. -/
def modelFolder : Name := `Tamalean.Spec.Model

/-- The modules imported for the names check. -/
def modules : Array Name := #[`Tamalean.Spec, `Tamalean.Engine, `Tamalean.Metatheory]

/-- The `lean_lib` names of `lakefile.toml`, and its default targets. -/
def lakefile : IO (Array Name × Array Name) := do
  let mut libs := #[]
  let mut targets := #[]
  let mut inLib := false
  for l in ← IO.FS.lines "lakefile.toml" do
    let quoted := ((l.splitOn "\"").toArray.zipIdx.filter (·.2 % 2 == 1)).map (·.1.toName)
    if l.startsWith "[" then inLib := l.startsWith "[[lean_lib]]"
    else if inLib && l.startsWith "name = " then libs := libs ++ quoted.extract 0 1
    else if l.startsWith "defaultTargets = " then targets := quoted
  return (libs, targets)

/-- The module of every Lean file under `dir`. -/
def modulesUnder (dir : FilePath) : IO (Array Name) := do
  let mut mods := #[]
  for f in ← dir.walkDir do
    if f.extension == some "lean" then
      let parts := (f.withExtension "").components.filter (· != ".")
      mods := mods.push (parts.foldl (fun n c => .str n c) .anonymous)
  return mods.qsort Name.lt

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

/-- The namespace below which a module of the specification declares, as the module doc says:
its folder's, a theory's own, or for a file of proofs the folder's that holds `Proofs/`; the
folder `Tamalean/Spec/Model/` is skipped. -/
def requiredPrefix (m : Name) : Name :=
  let m' := if modelFolder.isPrefixOf m && m != modelFolder then
    m.replacePrefix modelFolder specRoot else m
  let cs := m'.components
  let ofList (l : List Name) : Name := l.foldl (fun n c => n ++ c) .anonymous
  match cs.idxOf? `Proofs with
  | some i => ofList (cs.take i)
  | none =>
    let folder := cs.dropLast
    if folder.getLast? == some `Theories then m' else ofList folder

/-- The last component of a name that Lean generates for a declaration: an equation lemma, a
`match`, a proof or another auxiliary definition. -/
def isGeneratedSuffix : Name → Bool
  | .str _ s =>
    let numbered (p : String) := s.startsWith p && (s.drop p.length).all Char.isDigit &&
      s.length > p.length
    s.startsWith "_" || numbered "eq_" || numbered "match_" || numbered "proof_" ||
      numbered "congr_eq_" ||
      ["eq_def", "eq_unfold", "induct", "induct_unfolding", "mutual_induct", "fun_cases",
        "splitter", "congr_simp", "else_eq"].contains s
  | _ => false

/-- The declaration that a generated name belongs to: the name without its generated
components. -/
partial def generatedBase (n : Name) : Name :=
  if isGeneratedSuffix n then generatedBase n.getPrefix else n

/-- The namespaces check: the constants of a module of the specification that are not below its
namespace, by module; and the number of constants checked. -/
def checkNamespaces (env : Environment) : Array (Name × Array Name) × Nat := Id.run do
  let mut byModule : Std.HashMap Name (Array Name) := {}
  let mut checked := 0
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless specRoot.isPrefixOf m do continue
    let u := (privateToUserName? n).getD n
    -- an equation lemma generated here for a declaration of another module, outside
    let base := generatedBase u
    if base != u then
      if let some bidx := env.getModuleIdxFor? base then
        if let some bm := env.header.moduleNames[bidx.toNat]? then
          unless specRoot.isPrefixOf bm do continue
    checked := checked + 1
    unless (requiredPrefix m).isPrefixOf u do
      byModule := byModule.insert m ((byModule.getD m #[]).push u)
  let bad := byModule.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    |>.map fun (m, ns) => (m, ns.qsort Name.lt)
  return (bad, checked)

/-- The libraries check: the constants of a module outside the specification that are not below
its library and extend no constant of another library, by module. -/
def checkLibraries (env : Environment) (libs : Array Name) :
    Array (Name × Name × Array Name) × Nat := Id.run do
  let modOf (n : Name) : Option Name := do env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?
  let libOf (m : Name) : Option Name := libs.foldl (init := none) fun best l =>
    if l.isPrefixOf m && best.all (·.getNumParts < l.getNumParts) then some l else best
  let mut byModule : Std.HashMap Name (Name × Array Name) := {}
  let mut checked := 0
  for (n, _) in env.constants.toList do
    let some m := modOf n | continue
    unless m.getRoot == `Tamalean && !specRoot.isPrefixOf m do continue
    let some lib := libOf m | continue
    let u := (privateToUserName? n).getD n
    let base := generatedBase u
    -- generated at the root, or for a declaration of another module
    if base.isAnonymous || (base != u && modOf base != some m) then continue
    checked := checked + 1
    if lib.isPrefixOf base then continue
    if [`tamalean, `initFn].contains base.getRoot || (`Lean.Parser.Category).isPrefixOf base then
      continue
    -- an extension of a constant of another library, or of Lean or Mathlib
    let mut p := base.getPrefix
    let mut extends_ := false
    while !p.isAnonymous && !extends_ do
      extends_ := env.contains p && (modOf p).all (!lib.isPrefixOf ·)
      p := p.getPrefix
    unless extends_ do
      byModule := byModule.insert m (lib, ((byModule[m]?.map (·.2)).getD #[]).push u)
  let bad := byModule.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    |>.map fun (m, l, ns) => (m, l, ns.qsort Name.lt)
  return (bad, checked)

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
  let env ← importModules
    ((modules ++ specMods ++ (option "--module" args).toArray).map ({ module := · })) {}
  let badOwners := checkOwners env owned
  for (m, ns) in badOwners do
    IO.println s!"spec boundary: declared in {m}, outside the specification: \
      {", ".intercalate (ns.toList.map toString)}"
  let nBad := badOwners.foldl (· + ·.2.size) 0
  let (badNamespaces, nChecked) := checkNamespaces env
  for (m, ns) in badNamespaces do
    IO.println s!"spec boundary: declared in {m}, not below {requiredPrefix m}: \
      {", ".intercalate (ns.toList.map toString)}"
  let nBadNs := badNamespaces.foldl (· + ·.2.size) 0
  let (libs, targets) ← lakefile
  let tests := (← modulesUnder "Tamalean").filter (`Tamalean.Test).isPrefixOf
  let envAll ← importModules ((targets ++ tests).map ({ module := · })) {}
  let (badLibraries, nLib) := checkLibraries envAll libs
  for (m, l, ns) in badLibraries do
    IO.println s!"spec boundary: declared in {m}, not below its library {l}: \
      {", ".intercalate (ns.toList.map toString)}"
  let nBadLib := badLibraries.foldl (· + ·.2.2.size) 0
  let ms := (← IO.monoMsNow) - start
  IO.println s!"spec boundary: {specMods.size} modules of Tamalean.Spec, \
    {badImports.size} imports reaching outside it; \
    {nBad} constants of {", ".intercalate (owned.toList.map toString)} declared outside it; \
    {nBadNs} of its {nChecked} constants not below their module's namespace; \
    of {env.header.moduleNames.size} modules; outside it, {nBadLib} of {nLib} constants not \
    below their library ({ms / 1000}.{(ms % 1000) / 100} s)"
  return if badImports.isEmpty && badOwners.isEmpty && badNamespaces.isEmpty &&
    badLibraries.isEmpty then 0 else 1

end TamaleanGuards.SpecBoundary

def main (args : List String) : IO UInt32 := TamaleanGuards.SpecBoundary.main args
