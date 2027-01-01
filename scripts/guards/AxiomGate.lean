import Lean

/-!
# The axiom gate

Run from the repository root, after `lake build` and `lake test` (CI does):

    lake env lean --run scripts/guards/AxiomGate.lean

It fails (exit code 1) when a declaration of a module under `Tamalean/` (the trusted
specification, the engine, the proof library, the theories, the examples but WireGuard, and the
tests) depends on an axiom other than Lean's `propext`, `Classical.choice` and `Quot.sound`: on
`sorryAx` (a `sorry`), on the axiom that `native_decide` adds for each use
(`<decl>._native.native_decide.ax_<n>`; Lean has no `Lean.ofReduceBool` and `Lean.trustCompiler`
any more), which `tamalean.check "native"` adds too, or on an `axiom` of our own.

One folder is the exception: a declaration of a module under `Tamalean/Examples/Native/`, the
folder of every proof that compiled code checks (`set_option tamalean.check "native"`), the
WireGuard example's among them, may also depend on the axioms `native_decide` added for the proofs
of that folder (`nativeAxiomOk`).  Every other declaration may not, so a theorem elsewhere that
uses a theorem of the folder fails the gate.

It also fails when a check reaches an `implemented_by` of ours (`reachedImplementations`).

It reads the axioms off the declarations' types and values, along the edges `#print axioms`
follows, and does not trust the axiom lists Lean records in the `.olean` files: those leave out
some of the axioms a walk finds (`propext` for some declarations, which is no disallowed
axiom).

Without arguments, it imports every module that `lake build` (the `defaultTargets` of
`lakefile.toml`, by root module in `libRoots`; the gate fails when that leaves one out) and
`lake test` (every module under `Tamalean/Test/`) build.  That every Lean file under `Tamalean/`
is among them is checked before the build (`check-orphan-modules`), but the WireGuard example's,
a library of its own that only the nightly build builds.  The nightly build runs the gate on it
by naming the library's root module, after building it:

    lake env lean --run scripts/guards/AxiomGate.lean Tamalean.Examples.Native.WireGuard

So run, the gate imports the modules named, and no others, with the same rule.

A run takes about 10 seconds (6 to 11 measured): 2 to 4 to load the `.olean` files, the rest
for the walk over the 90,000 constants the declarations reach.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean System

namespace TamaleanGuards.AxiomGate

/-- The root modules of the libraries `lake build` builds (`defaultTargets` in
`lakefile.toml`; `main` checks that none is left out). -/
def libRoots : Array Name :=
  #[`Tamalean, `Tamalean.Spec, `Tamalean.Engine, `Tamalean.Metatheory,
    `Tamalean.Examples.Minimal, `Tamalean.Examples.DH, `Tamalean.Examples.Xor,
    `Tamalean.Examples.DHModule, `Tamalean.Examples.UserTheory, `Tamalean.Examples.HEncMonoid,
    `Tamalean.Examples.HEncGroup, `Tamalean.Examples.Native]

/-- The `defaultTargets` of `lakefile.toml`: the quoted names from the line that starts with
`defaultTargets` to the first `]`.  A library is named after its root module. -/
def defaultTargets : IO (Array Name) := do
  let lines := (← IO.FS.readFile "lakefile.toml").splitOn "\n"
  let rest := "\n".intercalate (lines.dropWhile (!·.startsWith "defaultTargets"))
  let list := (rest.splitOn "]")[0]!
  return ((list.splitOn "\"").toArray.zipIdx.filter (·.2 % 2 == 1)).map (·.1.toName)

/-- The test library's modules (`globs = ["Tamalean.Test.*"]`): `Tamalean.Test` and all below
it. -/
def isTestModule (m : Name) : Bool := (`Tamalean.Test).isPrefixOf m

/-- The axioms every proof may use. -/
def allowed : NameSet := .ofList [``propext, ``Classical.choice, ``Quot.sound]

/-- The module of every Lean file under `dir`, named as Lean names it (`Tamalean/Metatheory/X.lean` is
`Tamalean.Metatheory.X`). -/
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

/-- The folder whose proofs compiled code checks: its modules are those below this name. -/
def nativeFolder : Name := `Tamalean.Examples.Native

/-- The module that declares `n`. -/
def moduleOf (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?

/-- Whether `n` is declared in a module under `Tamalean/Examples/Native/`. -/
def inNativeFolder (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => nativeFolder.isPrefixOf m && m != nativeFolder
  | none => false

/-- Whether `ax` is an axiom that `native_decide` adds for a proof:
`<decl>._native.native_decide.ax_<n>`, maybe made private. -/
def isNativeAxiom (ax : Name) : Bool :=
  match privateToUserName ax with
  | .str (.str (.str _ "_native") "native_decide") s => s.startsWith "ax_"
  | _ => false

/-- **The folder's exception**: the dependency of `n` on `ax` is allowed when `n` is declared
under `Tamalean/Examples/Native/` and `ax` is an axiom `native_decide` added for a proof of that
folder. -/
def nativeAxiomOk (env : Environment) (n ax : Name) : Bool :=
  inNativeFolder env n && isNativeAxiom ax && inNativeFolder env ax

/-- An axiom, with what usually puts it into a proof. -/
def describe (ax : Name) : String :=
  if ax == ``sorryAx then "sorryAx (`sorry`)"
  else if ax.components.contains `_native then
    s!"{ax} (`native_decide`, `tamalean.check \"native\"`)"
  else ax.toString

/-! ## No check reaches an `implemented_by` of ours -/

/-- What compiled code runs for `roots`: the definitions their values reach, and what the compiler
runs in place of one (`implemented_by`, `@[csimp]`, a `partial def`'s recursive body). -/
def compiledClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut todo := roots
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some (.defnInfo v) => todo := todo ++ v.value.getUsedConstants
    | some (.opaqueInfo v) => todo := todo ++ v.value.getUsedConstants
    | _ => pure ()
    if let some g := Compiler.getImplementedBy? env n then todo := todo.push g
    let body := Compiler.mkUnsafeRecName n
    if env.contains body then todo := todo.push body
    if let some e := csimp.find? n then todo := todo.push e.toDeclName
  return seen

/-- No check may reach an `implemented_by` of ours: the ones the native axioms reach. -/
def reachedImplementations (env : Environment) : Array Name :=
  let roots := env.constants.toList.toArray.flatMap fun (n, ci) =>
    if ci.isAxiom && isNativeAxiom n then ci.type.getUsedConstants else #[]
  -- `extern` counts too; Lean's `T.ctorIdx` of a type of ours runs Lean's `T.ctorIdx._impl`
  let ctorIdx := fun n => (isCtorIdxCore? env n).isSome &&
    Compiler.getImplementedBy? env n == some (.str n "_impl")
  ((compiledClosure env roots).toArray.filter fun n =>
    (moduleOf env n).any (·.getRoot == `Tamalean) &&
      (isExtern env n || ((Compiler.getImplementedBy? env n).isSome && !ctorIdx n))).qsort
    Name.lt

/-- Without arguments, the gate imports what `lake build` and `lake test` build.  With arguments,
it imports the modules they name instead: the nightly build runs it so over the WireGuard example,
which neither `lake build` nor `lake test` builds.  The rule is the same. -/
def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  initSearchPath (← findSysroot)
  if args.isEmpty then
    let targets ← defaultTargets
    let missing := targets.filter (!libRoots.contains ·)
    if targets.isEmpty || !missing.isEmpty then
      IO.println s!"axiom gate: libRoots must name every default target of lakefile.toml; \
        it leaves out {if targets.isEmpty then "all (none found)" else toString missing}"
      return 1
  let roots ← if args.isEmpty then
      pure (libRoots ++ (← modulesUnder "Tamalean").filter isTestModule)
    else pure (args.toArray.map String.toName)
  let env ← importModules (roots.map ({ module := · })) {}
  let mut failed := false
  -- Every declaration of a module under `Tamalean/`, and the disallowed axioms it reaches.
  let ours := env.constants.toList.filterMap fun (n, _) => do
    let mod ← moduleOf env n
    if mod.getRoot == `Tamalean then some n else none
  let axs := disallowedAxioms env ours.toArray
  let bad := (ours.filterMap fun n => do
    let s := (axs.getD n {}).toList.filter fun ax => !nativeAxiomOk env n ax
    if s.isEmpty then none else some (n, s)).toArray.qsort (fun a b => Name.lt a.1 b.1)
  -- the declarations of the folder that use the exception
  let native := ours.filter fun n => (axs.getD n {}).toList.any (nativeAxiomOk env n)
  unless bad.isEmpty do
    failed := true
    IO.println s!"axiom gate: {bad.size} declaration(s) depend on an axiom other than propext, \
      Classical.choice and Quot.sound:"
    for (n, s) in bad.extract 0 100 do
      IO.println s!"  {n}: {", ".intercalate (s.map describe)}"
    if bad.size > 100 then IO.println s!"  … and {bad.size - 100} more"
  let impls := reachedImplementations env
  unless impls.isEmpty do
    failed := true
    IO.println s!"axiom gate: checks reach {impls.size} implementation(s) of ours, which no \
      proof is about:"
    for n in impls do
      IO.println s!"  {n} ↦ {(Compiler.getImplementedBy? env n).getD `extern}"
  if failed then return 1
  let ms := (← IO.monoMsNow) - start
  let mods := env.header.moduleNames.filter (·.getRoot == `Tamalean)
  IO.println s!"axiom gate: the {ours.length} declarations of the {mods.size} modules under \
    Tamalean/ depend on propext, Classical.choice and Quot.sound at most, but {native.length} \
    under Tamalean/Examples/Native/, which also depend on the axioms native_decide added there; \
    no check reaches an implemented_by of ours ({ms / 1000}.{(ms % 1000) / 100} s)"
  return 0

end TamaleanGuards.AxiomGate

def main (args : List String) : IO UInt32 := TamaleanGuards.AxiomGate.main args
