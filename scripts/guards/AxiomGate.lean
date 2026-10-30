import Lean

/-!
# The axiom gate

Run from the repository root, after `lake build` and `lake test` (CI does):

    lake env lean --run scripts/guards/AxiomGate.lean

It fails (exit code 1) when a declaration of a module under `Tamalean/` (the engine, the proof
library, the theories, the examples and the tests) depends on an axiom other than Lean's
`propext`, `Classical.choice` and `Quot.sound`: on `sorryAx` (a `sorry`), on the axiom that
`native_decide` adds for each use (`<decl>._native.native_decide.ax_<n>`; Lean 4.35 has no
`Lean.ofReduceBool` and `Lean.trustCompiler` any more), which `tamalean.nativeCheck` adds too,
or on an `axiom` of our own.

It reads the axioms off the declarations' types and values, along the edges `#print axioms`
follows, and does not trust the axiom lists Lean records in the `.olean` files: those leave out
some of the axioms a walk finds (in the tree of 2026-10-30, `propext` for 138 declarations, none
of them a disallowed axiom).  The walk is `axiomMasks` of `Fingerprint.lean`, with the set of
disallowed axioms in place of a bit mask.

It imports every module that `lake build` (the `defaultTargets` of `lakefile.toml`, by root
module in `libRoots`) and `lake test` (every module under `Tamalean/Test/`) build, and fails as
well when a Lean file under `Tamalean/` is not among them: no build reads such a file, so
nothing would check it.

A run takes about 10 seconds (6 to 11 measured): 2 to 4 to load the `.olean` files, the rest
for the walk over the 90,000 constants the declarations reach.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean System

namespace TamaleanGuards.AxiomGate

/-- The root modules of the libraries `lake build` builds (`defaultTargets` in
`lakefile.toml`). -/
def libRoots : Array Name :=
  #[`Tamalean.Engine, `Tamalean.Core, `Tamalean.Theories, `Tamalean.Examples.Minimal,
    `Tamalean.Examples.DH, `Tamalean.Examples.Xor]

/-- The test library's modules (`globs = ["Tamalean.Test.*"]`): `Tamalean.Test` and all below
it. -/
def isTestModule (m : Name) : Bool := (`Tamalean.Test).isPrefixOf m

/-- The axioms every proof may use. -/
def allowed : NameSet := .ofList [``propext, ``Classical.choice, ``Quot.sound]

/-- The module of every Lean file under `dir`, named as Lean names it (`Tamalean/Core/X.lean` is
`Tamalean.Core.X`). -/
def modulesUnder (dir : FilePath) : IO (Array Name) := do
  let mut mods := #[]
  for f in ← dir.walkDir do
    if f.extension == some "lean" then
      let parts := (f.withExtension "").components.filter (· != ".")
      mods := mods.push (parts.foldl (fun n c => .str n c) .anonymous)
  return mods.qsort Name.lt

/-- The constants whose axioms count as `n`'s, as Lean's `CollectAxioms.collect` follows them:
those in the type (of an axiom too) and the value (of a definition, a theorem or an opaque
constant), and an inductive type's constructors. -/
def axEdges (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- For every constant reachable from `roots` along `axEdges`, the axioms outside `allowed` it
reaches.  Constants refer to each other in cycles (an inductive type and its constructors), so
the sets are those of the strongly connected components, found by Tarjan's algorithm
(iteratively: the dependency chains are deep). -/
def disallowedAxioms (env : Environment) (roots : Array Name) : Std.HashMap Name NameSet :=
    Id.run do
  let own := fun (n : Name) => match env.find? n with
    | some (.axiomInfo _) => if allowed.contains n then ({} : NameSet) else {n}
    | _ => {}
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut acc : Std.HashMap Name NameSet := {}
  let mut onStack : NameSet := {}
  let mut stack : Array Name := #[]
  let mut res : Std.HashMap Name NameSet := {}
  let mut next := 0
  for root in roots do
    if index.contains root then continue
    -- frames: a constant and the index of its next edge
    index := index.insert root next; low := low.insert root next; next := next + 1
    acc := acc.insert root (own root); stack := stack.push root; onStack := onStack.insert root
    let mut frames : Array (Name × Array Name × Nat) := #[(root, axEdges env root, 0)]
    while !frames.isEmpty do
      let (v, es, i) := frames.back!
      if i < es.size then
        frames := frames.set! (frames.size - 1) (v, es, i + 1)
        let w := es[i]!
        if let some m := res[w]? then
          acc := acc.insert v (acc.getD v {} ∪ m)
        else if !index.contains w then
          index := index.insert w next; low := low.insert w next; next := next + 1
          acc := acc.insert w (own w); stack := stack.push w; onStack := onStack.insert w
          frames := frames.push (w, axEdges env w, 0)
        else if onStack.contains w then
          low := low.insert v (min (low.getD v 0) (index.getD w 0))
      else
        frames := frames.pop
        if low.getD v 0 == index.getD v 0 then
          -- `v` roots a component: its members are the stack above it
          let mut members : Array Name := #[]
          let mut axs : NameSet := {}
          let mut done := false
          while !done do
            match stack.back? with
            | none => done := true
            | some m =>
              stack := stack.pop
              onStack := onStack.erase m
              members := members.push m
              axs := axs ∪ acc.getD m {}
              done := m == v
          for m in members do
            res := res.insert m axs
        if !frames.isEmpty then
          let u := frames.back!.1
          low := low.insert u (min (low.getD u 0) (low.getD v 0))
          if let some m := res[v]? then
            acc := acc.insert u (acc.getD u {} ∪ m)
  return res

/-- An axiom, with what usually puts it into a proof. -/
def describe (ax : Name) : String :=
  if ax == ``sorryAx then "sorryAx (`sorry`)"
  else if ax.components.contains `_native then s!"{ax} (`native_decide`, `tamalean.nativeCheck`)"
  else ax.toString

def main : IO UInt32 := do
  let start ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let files ← modulesUnder "Tamalean"
  let env ← importModules ((libRoots ++ files.filter isTestModule).map ({ module := · })) {}
  let mut failed := false
  -- Every file under `Tamalean/` is built, so the walk below sees its declarations.
  let built : NameSet := .ofArray env.header.moduleNames
  let unbuilt := files.filter (!built.contains ·)
  unless unbuilt.isEmpty do
    failed := true
    IO.println s!"axiom gate: {unbuilt.size} Lean file(s) under Tamalean/ that neither \
      `lake build` nor `lake test` builds (import each from its library's root module):"
    for m in unbuilt do IO.println s!"  {m}"
  -- Every declaration of a module under `Tamalean/`, and the disallowed axioms it reaches.
  let ours := env.constants.toList.filterMap fun (n, _) => do
    let mod ← env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?
    if mod.getRoot == `Tamalean then some n else none
  let axs := disallowedAxioms env ours.toArray
  let bad := (ours.filterMap fun n => do
    let s := axs.getD n {}
    if s.isEmpty then none else some (n, s.toList)).toArray.qsort (fun a b => Name.lt a.1 b.1)
  unless bad.isEmpty do
    failed := true
    IO.println s!"axiom gate: {bad.size} declaration(s) depend on an axiom other than propext, \
      Classical.choice and Quot.sound:"
    for (n, s) in bad.extract 0 100 do
      IO.println s!"  {n}: {", ".intercalate (s.map describe)}"
    if bad.size > 100 then IO.println s!"  … and {bad.size - 100} more"
  if failed then return 1
  let ms := (← IO.monoMsNow) - start
  IO.println s!"axiom gate: the {ours.length} declarations of the {files.size} modules under \
    Tamalean/ depend on propext, Classical.choice and Quot.sound at most \
    ({ms / 1000}.{(ms % 1000) / 100} s)"
  return 0

end TamaleanGuards.AxiomGate

def main : IO UInt32 := TamaleanGuards.AxiomGate.main
