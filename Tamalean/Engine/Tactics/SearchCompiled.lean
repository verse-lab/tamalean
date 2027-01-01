module

public import Lean.Meta.Eval
public import Lean.Meta.WHNF
public import Lean.Meta.InferType
public import Lean.Compiler.IR.CompilerM
import Lean.Compiler.Options
import Lean.Compiler.NoncomputableAttr
public import Lean.Compiler.ImplementedByAttr
public import Tamalean.Engine.Syntax.EnumDecEq

/-!
# The search runs no interpreted code

`certify`, `certify_all_traces`, `certify_leaf` and `source_table` evaluate the search with
`evalExpr`: Lean compiles the closed term that applies the search to its inputs (the registry,
the criteria's data, the seeded lemmas, the leaf) and runs it.  It runs a function natively where
a loaded shared library has it, that is, where its module is precompiled (`lakefile.toml`:
`Tamalean.Engine`, besides Lean itself and ProofWidgets), and interprets every other function.
The search's own code is the engine's; what it may run interpreted are the functions its inputs
hold, which it calls at every node: a theory's normalizing constructor and gates, a criterion's
forbidden patterns, a table's guards, a ranking.

**The functions the search is given** (`interpretedSearch`).  The search can call only what its
arguments hold at a position of function type: a field of a structure, an element of a list or an
option, an argument a native function closes over.  `walkValue` reads them off the arguments'
types, reducing a value as far as needed to see its constructor, and unfolding only declarations
no precompiled library provides (`reduceTracking`), a match of theirs once its discriminants are
reduced.  Where Lean reduces a value itself (a match's discriminant, what a recursive definition's
unfolding matches on), the walk reduces it first, so that its fields stay credited to the code
that built them.  A function that ends as a lambda is code of
the declaration it was unfolded from, which is interpreted; one that ends as an application of a
native function is native code, and its arguments are read in turn.  A model's signature is
reported apart (`signatureTypes`): a model the frontend generates declares its symbols as
enumerations in its own file, with their tables over them.

**What the compiler builds.**  A native function applied to arguments in a value an imported
declaration builds is a native closure only if that declaration's compiled code builds it so: the
compiler may inline a small function into a lambda of its own (`ForbiddenPattern.ofStep`, with
`check := stepCheck bad`, did), which is then interpreted.  So the declaration's IR is read too
(`closuresOf`), and the engine's functions meant to be stored as closures are `@[noinline]`.

**The term's code** (`interpretedFunctions`, for reports only).  The term's compiled code (Lean's
IR), followed through every declaration that is not native, over-approximates: evaluating a
model's criteria builds every field of their requirements, among them functions only the
soundness proofs read, which the search never sees.

With `tamalean.searchCompiled`, the tactics refuse, before they search, a search given
interpreted code outside the model's signature.  The libraries with searches set it
(`lakefile.toml`), so a change that gives the search interpreted code again fails the build and
the tests (`Test/Tactics/SearchCompiled.lean`).  The trace class `tamalean.searchCompiled` lists
what the search is given and what the term's code reaches. -/

public section

namespace Tamalean.Engine.SearchCompiled

open Lean Meta IR

register_option tamalean.searchCompiled : Bool := {
  defValue := false
  descr := "the search tactics fail, before they search, when the search would run a function \
    that no precompiled module provides, which Lean would interpret"
}

/-- The modules whose code runs natively: Lean's own (in Lean's shared library), and the
libraries `lakefile.toml` precompiles, ProofWidgets', `Tamalean.Spec.Model` and
`Tamalean.Engine`.  (`Tamalean.Spec.Model` names its modules by prefix; the other modules of
`Tamalean.Spec`, the semantics, are not precompiled, and the search runs none of them.)  A
library's shared library holds only what its root imports; `check-orphan-modules` checks that
`Tamalean.Engine` imports every module of the engine. -/
def nativeRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `ProofWidgets, `Tamalean.Spec.Model, `Tamalean.Engine]

/-- `m` is a module whose code runs natively. -/
def isNativeModule (m : Name) : Bool :=
  nativeRoots.any (·.isPrefixOf m)

/-- The IR of `n`, as the interpreter finds it: the full IR a `meta import` or `import all`
provides, else the module's exported IR, else that of the current file. -/
def interpDecl? (env : Environment) (n : Name) : Option Decl :=
  -- a module's entries are sorted by `Name.quickLt` (`declMapExt`'s export), so they are searched
  -- as the interpreter searches them, by bisection: a scan of a large model's module was slow
  -- for every lookup
  let find := fun (ds : Array Decl) =>
    ds.binSearch (Decl.extern n #[] default default) fun a b => Name.quickLt a.name b.name
  match env.getModuleIdxFor? n with
  | some idx =>
      find (declMapExt.getModuleIREntries env idx) <|> find (declMapExt.getModuleEntries env idx)
  | none => (declMapExt.getState env).find? n

/-- The declarations `b` calls (`false`) and those it closes over, building a closure that may be
called later (`true`). -/
partial def calledIn (b : FnBody) (acc : Array (Name × Bool) := #[]) : Array (Name × Bool) :=
  match b with
  | .vdecl _ _ v b =>
      let acc := match v with
        | .fap f _ _ => acc.push (f, false)
        | .pap f _ _ => acc.push (f, true)
        | _ => acc
      calledIn b acc
  | .jdecl _ _ v b => calledIn b (calledIn v acc)
  | .case _ _ _ alts => alts.foldl (fun acc alt => calledIn alt.body acc) acc
  | b => if b.isTerminal then acc else calledIn b.body acc

/-- `n`'s code runs natively: its module is precompiled.  A declaration of the current file is
not. -/
def isNative (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => isNativeModule (env.header.moduleNames[idx.toNat]!)
  | none => false

/-- What `interpretedFunctions` finds: the interpreted functions that may run during the search
(`hot`), and those that run only while the search's inputs are evaluated (`once`), each with the
module it comes from (`none`: the current file). -/
structure Interpreted where
  hot : Array (Name × Option Name) := #[]
  once : Array (Name × Option Name) := #[]

/-- **The functions the compiled declaration `root` may run interpreted**, from `root`'s IR,
through every declaration that is not native.  Evaluating `root` runs its code and that of the
declarations it calls, once: it builds the search's inputs.  A closure it builds (a partial
application, in the IR) is data the search may call at any step, and so is every closure built by
code that runs then: the functions they reach are `hot`.  Native declarations are not followed:
compiled code calls interpreted code only through a closure it is given.  `root` itself is not
reported. -/
partial def interpretedFunctions (env : Environment) (root : Name) (rootHot := false)
    (constants := true) : Interpreted := Id.run do
  let mut seen : Std.HashSet (Name × Bool) := {}
  let mut todo : Array (Name × Bool) := #[(root, rootHot)]
  let mut out : Interpreted := {}
  while h : todo.size > 0 do
    let (n, hot) := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains (n, hot) then continue
    seen := seen.insert (n, hot)
    if n != root && isNative env n then continue
    let mod? := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
    let report := fun (out : Interpreted) =>
      if n == root then out
      else if hot then { out with hot := out.hot.push (n, mod?) }
      else { out with once := out.once.push (n, mod?) }
    match interpDecl? env n with
    | some (.fdecl _ xs _ body _) =>
        -- a constant is data, read where it is used (`walkValue`), unless asked for
        if xs.size == 0 && n != root && !constants then continue
        if xs.size > 0 then out := report out
        -- a constant's code runs once, when it is first evaluated
        let hot := hot && xs.size > 0
        todo := todo ++ (calledIn body).map fun (f, closure) => (f, hot || closure)
    | some (.extern _ xs _ _) =>
        if xs.size > 0 then out := report out
    | none => out := report out
  return out

/-- `e`, closed, compiled as `evalExpr` compiles it, in an environment that is then dropped, and
read by `k` with the name it is compiled under. -/
def withCompiled {α : Type} (e : Lean.Expr) (k : Environment → Name → α) : MetaM α :=
  withoutModifyingEnv do
    let name := mkPrivateName (← getEnv) (← mkFreshUserName `_searchCompiled)
    let value ← instantiateMVars e
    let us := collectLevelParams {} value |>.params
    let type ← inferType value
    let decl := Declaration.defnDecl
      { name := name, levelParams := us.toList, type := type, value := value,
        hints := .opaque, safety := .safe }
    withOptions (Elab.async.set · false) do
    withOptions (Lean.Compiler.compiler.postponeCompile.set · false) do
    withOptions (Lean.Compiler.compiler.relaxedMetaCheck.set · true) do
      addAndCompile decl
    return k (← getEnv) name

/-- The functions the closed term `e` may run interpreted when `evalExpr` runs it, by its code
alone (`interpretedFunctions`): every closure its evaluation builds counts as called. -/
def interpretedIn (e : Lean.Expr) : MetaM Interpreted :=
  withCompiled e fun env n => interpretedFunctions env n

/-! ## The functions the search is given -/

/-- Whether a value of type `ty` may hold a function at some position, with the answers so far
for the types read (`cache`).  `seen` breaks cycles through recursive types; an answer `false`
reached with a cycle cut is not cached, since it may be one only because of the cut. -/
partial def mayHoldFunctions (ty : Lean.Expr) (seen : List Lean.Expr := []) :
    StateT (Std.HashMap Lean.Expr Bool) MetaM Bool := do
  if let some b := (← get)[ty]? then return b
  let b ← go (← whnf ty)
  if !ty.hasFVar && (b || seen.isEmpty) then modify (·.insert ty b)
  return b
where
  go (ty : Lean.Expr) : StateT (Std.HashMap Lean.Expr Bool) MetaM Bool := do
    if ty.isSort then return false
    if ← isProp ty then return false
    if ty.isForall then
      -- a function, unless it builds a type or a proof
      return !(← forallTelescope ty fun _ b => do return (← whnf b).isSort || (← isProp b))
    let .const I _ := ty.getAppFn | return false
    let some (.inductInfo info) := (← getEnv).find? I | return false
    if seen.any (· == ty) then return false
    let args := ty.getAppArgs
    if args.size < info.numParams then return false
    let params := args[:info.numParams].toArray
    for c in info.ctors do
      let some (.ctorInfo ci) := (← getEnv).find? c | continue
      let cty ← instantiateForall ci.type params
      let cache ← get
      let (found, cache) ← forallTelescope cty fun xs _ => do
        let mut cache := cache
        for x in xs do
          let (b, cache') ← (mayHoldFunctions (← inferType x) (ty :: seen)).run cache
          cache := cache'
          if b then return (true, cache)
        return (false, cache)
      set cache
      if found then return true
    return false

/-- `c` may be unfolded to read what a value holds: its code is not native, or it is plumbing
of Lean's core library (`List.map`, `List.append`, …), whose results are data built from its
arguments. -/
def unfoldable (env : Environment) (c : Name) : Bool :=
  !isNative env c ||
    match env.getModuleIdxFor? c with
    | some idx => (`Init).isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => true

/-- `e`, marked as code of `origin` (`none`: of the term), so that a value read off it after
the application it is an argument of is unfolded is credited to the code that wrote it. -/
def withOrigin (origin : Option Name) (e : Lean.Expr) : Lean.Expr :=
  if e.isMData then e
  else .mdata (KVMap.empty.insert `searchCompiled.origin
    (.ofName (origin.getD .anonymous))) e

/-- The origin `withOrigin` marked `e` with, and `e` without the mark. -/
def readOrigin? : Lean.Expr → Option (Lean.Expr × Option Name)
  | .mdata d e => (d.find `searchCompiled.origin).map fun
      | .ofName n => (e, if n.isAnonymous then none else some n)
      | _ => (e, none)
  | _ => none

/-- `e` reduced until its head is a constructor, a lambda, or a function whose code is native
(`unfoldable`), with the last declaration unfolded on the way, the one whose code built it. -/
partial def reduceTracking (e : Lean.Expr) (origin : Option Name) (fuel : Nat := 200) :
    MetaM (Lean.Expr × Option Name) := do
  if fuel == 0 then return (e, origin)
  -- an argument of an unfolded application is the code of the declaration that wrote it
  if let some (e', o) := readOrigin? e then return ← reduceTracking e' o (fuel - 1)
  -- projections are reduced here, not by `whnfCore`, which would unfold the structure unseen
  let e ← withConfig (fun c => { c with proj := .no }) (Meta.whnfCore e)
  let env ← getEnv
  let f := e.getAppFn
  let args := e.getAppArgs
  -- a marked argument that became the head: its code is its origin's
  if let some (f', o) := readOrigin? f then return ← reduceTracking (mkAppN f' args) o (fuel - 1)
  -- `a` reduced here, marked as the code that built it, and so are its fields: where Lean reduces
  -- a value itself (a match's discriminant, what a recursive definition's unfolding matches on),
  -- what it reads off it would otherwise be credited to the code that reads it
  let marked (a : Lean.Expr) : MetaM Lean.Expr := do
    let (a', o) ← reduceTracking a origin (fuel - 1)
    let fields := match a'.getAppFn with
      | .const k _ => match env.find? k with
        | some (.ctorInfo ci) => a'.getAppArgs.mapIdx fun j x =>
            if j < ci.numParams then x else withOrigin o x
        | _ => a'.getAppArgs
      | _ => a'.getAppArgs
    return withOrigin o (mkAppN a'.getAppFn fields)
  match f with
  | Lean.Expr.proj S i s =>
      let (s', o) ← reduceTracking s origin (fuel - 1)
      if let .const c _ := s'.getAppFn then
        if let some (.ctorInfo ci) := env.find? c then
          if h : ci.numParams + i < s'.getAppArgs.size then
            return ← reduceTracking (mkAppN s'.getAppArgs[ci.numParams + i] args) o (fuel - 1)
      return (mkAppN (Lean.Expr.proj S i s') args, o)
  | .const c _ =>
      if let some info ← getProjectionFnInfo? c then
        if h : info.numParams < args.size then
          let some S := env.getProjectionStructureName? c | return (e, origin)
          let p := mkAppN (Lean.Expr.proj S info.i args[info.numParams]) args[info.numParams + 1:]
          return ← reduceTracking p origin (fuel - 1)
      if (env.find? c).any ConstantInfo.isCtor || !unfoldable env c then return (e, origin)
      -- the arguments keep the origin of the code that wrote them (`withOrigin`)
      let mut args₀ := args.map (withOrigin origin)
      if hasSmartUnfoldingDecl env c then
        for i in [:args₀.size] do
          let ty ← whnf (← inferType args₀[i]!)
          unless ty.isForall || ty.isSort || (← isProp ty) do
            args₀ := args₀.set! i (← marked args₀[i]!)
      let e₀ := mkAppN f args₀
      match ← withTransparency .all (unfoldDefinition? e₀) with
      | some e' => reduceTracking e' (if isNative env c then origin else some c) (fuel - 1)
      | none =>
          -- a match of code that is not native, once its discriminants are reduced
          let some info ← getMatcherInfo? c | return (e, origin)
          if isNative env c || args.size < info.arity then return (e, origin)
          let mut args' := args
          for i in [info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs] do
            args' := args'.set! i (← marked args[i]!)
          let e' ← withConfig (fun c => { c with proj := .no }) (Meta.whnfCore (mkAppN f args'))
          if e'.getAppFn.isConstOf c then return (e, origin)
          reduceTracking e' origin (fuel - 1)
  | _ => return (e, origin)

/-- What `walkValue` finds the search may call interpreted: a function a declaration's
code builds (a lambda, named by that declaration), or a declaration whose code is not native
and that could not be read further. -/
structure Found where
  /-- what is called, as a message -/
  what : MessageData
  /-- the declaration whose code it is -/
  decl : Option Name
  /-- it is a function of the model's signature (`signatureTypes`) -/
  signature : Bool := false

/-- The types of a model's signature.  Its functions (a symbol's arity, name, kind, equality)
are the model's own: a model the frontend generates declares its symbols as enumerations in its
own file, with these functions over them, which no library precompiles.  The search reads them
seldom, and equality, which it reads at almost every step, over a copy of the signature whose
equalities are compiled (`boxSymbols`).  They are reported apart, and `tamalean.searchCompiled`
lets them run interpreted: compiling them needs the symbols as data, which changes what a model's
users write. -/
def signatureTypes : List Name :=
  [`Tamalean.Spec.GProtocolSignature, `Tamalean.Spec.GActionSignature,
    `Tamalean.Spec.GFactSignature, `Tamalean.Spec.GTermSignature]

/-- The declarations whose closures the compiled code of `d` builds (partial applications in its
IR), through the auxiliary declarations the compiler makes (`d._redArg`, `d._lam_0`, closed terms
`…._closed_0`, which it extracts once per module and may share between declarations) and the
constants it reads, and whether all of that code could be read: the IR of an auxiliary
declaration of an imported module is not always visible from the importing file. -/
partial def closuresOf (env : Environment) (d : Name) : Array Name × Bool := Id.run do
  let mut todo := #[d]
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut complete := true
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some (.fdecl _ _ _ body _) := interpDecl? env n | complete := false; continue
    for (f, closure) in calledIn body do
      if closure then out := out.push f
      -- the compiler's auxiliary declarations, of `d` or shared with another declaration of the
      -- module (a closed term is extracted once per module), and the constants it reads
      let aux := d.isPrefixOf f || match f with
        | .str _ s => s.startsWith "_"
        | _ => false
      let constant := match interpDecl? env f with
        | some (.fdecl _ xs _ _ _) => xs.isEmpty
        | _ => false
      if !closure && !isNative env f && (aux || constant) then todo := todo.push f
  return (out, complete)

/-- The innermost application under a chain of projections. -/
partial def underProj : Lean.Expr → Lean.Expr
  | .proj _ _ s => underProj s
  | e => if e.getAppFn.isProj then underProj e.getAppFn else e

/-! ## What a closed value means in this file

A cache kept for the rest of the process (the walk's findings below a value, the settlings the
tactics evaluate) is keyed by a closed term, whose constants mean the same for the whole process
when they are imported: the modules a file imports do not change while it is elaborated.  The
declarations of the current file do: in the language server a file's process outlives its edits,
and a declaration edited above a goal is elaborated again.  So an entry records the declarations
of the current file its term reaches (`localDeps`), as they were, and is used only while each is
still the same (`localDepsCurrent`). -/

/-- Declarations of the current file, by name, as an entry of a cache saw them. -/
abbrev LocalDeps := Array (Name × ConstantInfo)

/-- The constants a declaration names in its type and value, its constructors or its type, and the
implementation it is compiled from (`getImplementedBy?`, a `partial def`'s `_unsafe_rec`). -/
def declRefs (env : Environment) (n : Name) (ci : ConstantInfo) : Array Name := Id.run do
  let mut next := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then next := next ++ v.getUsedConstants
  match ci with
  | .inductInfo v => next := next ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => next := next.push v.induct
  | _ => pure ()
  if let some impl := Compiler.getImplementedBy? env n then next := next.push impl
  return next.push (n ++ `_unsafe_rec)

/-- **The declarations of the current file `e` reaches**, and those they reach in turn
(`declRefs`), with what each is now.  `extra` are more names to start from.  Imported declarations
are left out: they mean the same for the whole process; so are theorems: neither compiled code nor
the walk reads a proof, and the proof of a theorem being elaborated may not be there yet.  `refs`
keeps `declRefs` of the declarations met, for the next call in the same environment. -/
def localDepsWith (env : Environment) (e : Lean.Expr) (extra : Array Name)
    (refs : NameMap (Array Name)) : LocalDeps × NameMap (Array Name) := Id.run do
  let isLocal := fun (n : Name) => (env.getModuleIdxFor? n).isNone
  let mut refs := refs
  let mut todo : Array Name := (e.getUsedConstants ++ extra).filter isLocal
  let mut seen : NameSet := {}
  let mut out : LocalDeps := #[]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ac := env.findAsync? n | continue
    if ac.kind == .thm then continue
    let ci := ac.toConstantInfo
    out := out.push (n, ci)
    let next ← match refs.find? n with
      | some r => pure r
      | none =>
          let r := (declRefs env n ci).filter isLocal
          refs := refs.insert n r
          pure r
    todo := todo ++ next.filter (!seen.contains ·)
  return (out, refs)

/-- `localDepsWith`, on its own. -/
def localDeps (env : Environment) (e : Lean.Expr) (extra : Array Name := #[]) : LocalDeps :=
  (localDepsWith env e extra {}).1

/-- Every declaration of `deps` is still what it was (`localDeps`). -/
def localDepsCurrent (env : Environment) (deps : LocalDeps) : Bool :=
  deps.all fun (n, ci) => match env.findAsync? n with
    | some ac => ac.kind != .thm && ac.toConstantInfo == ci
    | none => false

/-- `e` reaches no declaration of the current file: only imported constants, which mean the same
for the whole process. -/
def onlyImported (env : Environment) (e : Lean.Expr) : Bool :=
  (e.find? fun c => c.isConst && (env.getModuleIdxFor? c.constName!).isNone).isNone

/-- The walk's state: the values read (`seen`), what it found, how many values it read, the values
it is reading, each with its depth from 1 (`path`: a value met again below itself is a cycle,
which the walk of that value completes), and the least depth of a value on the path that the walk
below the current value met again, `0` where it passed over a value it does not know the findings
of (`low`): the walk of a value is complete, and remembered (`walkMemo`), where `low` is at least
its own depth.  Each walk has its own: several goals may be elaborated at once (`Elab.async`). -/
structure WalkState where
  seen : Std.HashSet Lean.Expr := {}
  found : Array Found := #[]
  n : Nat := 0
  path : Std.HashMap Lean.Expr Nat := {}
  low : Nat := 1000000000
  /-- `declRefs` of the current file's declarations met (`localDepsWith`). -/
  refs : NameMap (Array Name) := {}

/-- The walk, with the answers of `mayHoldFunctions`. -/
abbrev WalkM := StateT WalkState <| StateT (Std.HashMap Lean.Expr Bool) MetaM

/-- What the walk found below a closed value, and the declarations of the current file the value
reaches, as they were then (`localDeps`). -/
structure WalkMemo where
  deps : LocalDeps
  found : Array Found

/-- **What the walk found below a value, kept for the rest of the process** (`walkValue`): the
searches of a file's goals are given the same registry, criteria data and sources, which the walk
would otherwise read again for every goal.  Keyed by the value, the declaration whose code it is
and whether it is the signature's.  An entry is kept only where the walk below the value was
complete: no value below it passed over as read already, and the bound on the values read not
reached (`WalkState.low`); it is used only while the declarations of the current file the value
reaches are what they were (`localDepsCurrent`).  Walks running at once share it: each entry is
written whole, and two walks that write the same key write the same findings. -/
initialize walkMemo : IO.Ref (Std.HashMap (Lean.Expr × Option Name × Bool) WalkMemo) ←
  IO.mkRef {}

/-- The answers of `mayHoldFunctions` for closed types made of imported constants only, kept for
the rest of the process. -/
initialize mayHoldMemo : IO.Ref (Std.HashMap Lean.Expr Bool) ← IO.mkRef {}

/-- Of the answers `cache` of `mayHoldFunctions`, keep those for types of imported constants only
(`onlyImported`) that the memo read before (`old`) lacks. -/
def keepMayHold (old cache : Std.HashMap Lean.Expr Bool) : MetaM Unit := do
  let env ← getEnv
  let new := cache.fold (init := #[]) fun acc ty b =>
    if old.contains ty || !onlyImported env ty then acc else acc.push (ty, b)
  unless new.isEmpty do mayHoldMemo.modify fun m => new.foldl (fun m (ty, b) => m.insert ty b) m

/-- What the walk found below the closed value `key.1`, remembered, if the declarations it reaches
are still what they were. -/
def walkMemoFind? (key : Lean.Expr × Option Name × Bool) : WalkM (Option (Array Found)) := do
  let some m := (← walkMemo.get)[key]? | return none
  return if localDepsCurrent (← getEnv) m.deps then some m.found else none

mutual

/-- **The functions `e` holds**, and the interpreted code among them: `e` itself if it
is a function (`functionLeaf`), else the functions its fields hold, read off the constructor it
reduces to (`reduceTracking`), or for a structure off its projections.  A value native code
builds holds the functions of its arguments. -/
partial def walkValue (e : Lean.Expr) (origin : Option Name) (sig := false) :
    WalkM Unit := do
  let s ← get
  -- a value is read once for each declaration whose code it is, and for the signature or not
  let seenKey := Lean.mkMData ((KVMap.empty.insert `searchCompiled.seen
    (.ofName (origin.getD .anonymous))).insert `searchCompiled.sig (.ofBool sig)) e
  if s.seen.contains seenKey || s.n > 20000 then
    -- a value read already in this walk, whose walk was complete: what it found, again, so that
    -- the walk of the values above it stays complete; otherwise they are not remembered
    if s.n ≤ 20000 && !e.hasFVar && !e.hasMVar then
      if let some fs ← walkMemoFind? (e, origin, sig) then
        modify fun s => { s with found := s.found ++ fs }
        return
      -- a value the walk is reading, met again below itself: a cycle, complete at that value
      if let some d := s.path[seenKey]? then
        modify fun s => { s with low := min s.low d }
        return
    modify fun s => { s with low := 0 }
    return
  -- a closed value walked before: what was found below it (`walkMemo`)
  let memo := !e.hasFVar && !e.hasMVar
  let key := (e, origin, sig)
  if memo then
    if let some fs ← walkMemoFind? key then
      modify fun s => { s with seen := s.seen.insert seenKey, found := s.found ++ fs, n := s.n + 1 }
      return
  let d := s.path.size + 1
  let low₀ := s.low
  let start := s.found.size
  set { s with seen := s.seen.insert seenKey, n := s.n + 1, path := s.path.insert seenKey d,
               low := d + 1 }
  walkValueRead e origin sig
  let s ← get
  set { s with path := s.path.erase seenKey, low := min low₀ s.low }
  if memo && s.low ≥ d then
    let (deps, refs) := localDepsWith (← getEnv) e origin.toArray s.refs
    modify fun s => { s with refs }
    walkMemo.modify (·.insert key { deps, found := s.found.extract start s.found.size })

/-- `walkValue` on a value not read before. -/
partial def walkValueRead (e : Lean.Expr) (origin : Option Name) (sig : Bool) :
    WalkM Unit := do
  let ty ← whnf (← inferType e)
  unless ← (mayHoldFunctions ty : StateT _ MetaM Bool) do return
  let sig := sig || ty.getAppFn.constName?.any signatureTypes.contains
  if ty.isForall then return ← functionLeaf e origin sig
  let (e', o) ← reduceTracking e origin
  let env ← getEnv
  if let .const c _ := e'.getAppFn then
    if let some (.ctorInfo ci) := env.find? c then
      for a in e'.getAppArgs[ci.numParams:] do walkValue a o sig
      return
  if let .const I _ := ty.getAppFn then
    if isStructure env I && !e'.getAppFn.isConst then
      for i in [:(getStructureFields env I).size] do walkValue (.proj I i e') o sig
      return
  walkStuck e' o sig

/-- A value or function no further reducible: native code applied to arguments, which hold the
functions it may call, or code that is not native. -/
partial def walkStuck (e : Lean.Expr) (origin : Option Name) (sig : Bool) :
    WalkM Unit := do
  if let some (e', o) := readOrigin? e then return ← walkStuck e' o sig
  let e := underProj e
  if let some (f', o) := readOrigin? e.getAppFn then
    return ← walkStuck (mkAppN f' e.getAppArgs) o sig
  match e.getAppFn with
  | .const c _ =>
      if isNative (← getEnv) c then
        for a in e.getAppArgs do walkValue a origin sig
      else
        let what := m!"{MessageData.ofConstName c} (its code could not be read further)"
        modify fun s => { s with found := s.found.push ⟨what, some c, sig⟩ }
  | .fvar _ | .bvar _ | .mvar _ => return
  | _ =>
      modify fun s => { s with found := s.found.push ⟨m!"{e}", origin, sig⟩ }

/-- A function the search may call: reduced (`reduceTracking`), a lambda is code of the
declaration it was unfolded from, which is not native; an application of a native function is
native code, closing over its arguments. -/
partial def functionLeaf (e : Lean.Expr) (origin : Option Name) (sig : Bool) :
    WalkM Unit := do
  if let some (e', o) := readOrigin? e then return ← functionLeaf e' o sig
  -- a lambda of a declaration's code applied to arguments, giving a function: the compiler may
  -- have eta-expanded the lambda, and the function be a closure of it (`checkerData` mapped the
  -- patterns to their checks so, before `PatternCheck`)
  if e.isApp && e.getAppFn.consumeMData.isLambda then
    if let some d := origin then
      if !isNative (← getEnv) d then
        let what := m!"{e}, a lambda of {MessageData.ofConstName d}'s code applied to arguments, \
          which the compiler may eta-expand into a closure of its own"
        modify fun s => { s with found := s.found.push ⟨what, some d, sig⟩ }
  let (e', o) ← reduceTracking e origin
  if e'.isLambda then
    modify fun s => { s with found := s.found.push ⟨m!"{e'}", o, sig⟩ }
  else
    -- a native function applied to arguments, as the declaration `o` builds it: the closure is
    -- native only if `o`'s compiled code builds a closure of the function; where it builds none,
    -- the compiler inlined the function into code of its own, or of a declaration it calls
    if let (.const g _, some d) := (e'.getAppFn, o) then
      let env ← getEnv
      let (cs, complete) := closuresOf env d
      -- the compiled code of a declaration of the current file may not be there yet: it is read
      -- for imported ones, where a module that builds a value is compiled before it is used
      if isNative env g && !isNative env d && (env.getModuleIdxFor? d).isSome && complete &&
          !cs.any (g.isPrefixOf ·) then
        let what := m!"{e'}, which {MessageData.ofConstName d}'s compiled code builds no \
          closure of: the compiler inlined {MessageData.ofConstName g}"
        modify fun s => { s with found := s.found.push ⟨what, some d, sig⟩ }
    walkStuck e' o sig

end

/-- **The interpreted code the search `e`, an application, may call**: what the functions its
arguments hold run that is not native (`walkValue`).  Code of a model's signature, found where it
is read or built from a signature (`signatureTypes`), is marked so. -/
def interpretedSearch (e : Lean.Expr) : MetaM (Array Found) := do
  let e ← instantiateMVars e
  let old ← mayHoldMemo.get
  let (((), st), cache) ← ((e.getAppArgs.forM fun a => walkValue a none).run {}).run old
  keepMayHold old cache
  st.found.mapM fun f => do
    let some d := f.decl | return f
    let some ci := (← getEnv).find? d | return f
    let sig ← forallTelescope ci.type fun _ ty => do
      return (← whnf ty).getAppFn.constName?.any signatureTypes.contains
    return { f with signature := f.signature || sig }

/-- With `tamalean.searchCompiled`, an error naming the interpreted code the search `e` may
call (`interpretedSearch`), if any; `what` names the tactic.  With the trace class
`tamalean.searchCompiled`, the same, and what the term's code reaches (`interpretedIn`). -/
def checkSearchCompiled (what : String) (e : Lean.Expr) : MetaM Unit := do
  let traced ← isTracingEnabledFor `tamalean.searchCompiled
  let on := tamalean.searchCompiled.get (← getOptions)
  unless on || traced do return
  -- the search as a function of its fuel: its body is the application
  let app := if e.isLambda then e.bindingBody!.instantiate1 (mkNatLit 0) else e
  let all ← interpretedSearch app
  let found := all.filter (!·.signature)
  let env ← getEnv
  let line := fun (f : Found) =>
    let mod? := f.decl.bind fun d => (env.getModuleIdxFor? d).map fun i =>
      env.header.moduleNames[i.toNat]!
    let decl := match f.decl with
      | some d => MessageData.ofConstName d
      | none => m!"the term"
    m!"\n  {decl} ({mod?.map toString |>.getD "this file"}): {f.what}"
  -- a value found again through `walkMemo` is listed once
  let lines ← if found.isEmpty then pure [] else do
    let mut seen : Std.HashSet String := {}
    let mut out := #[]
    for f in found do
      let l := line f
      let k ← l.toString
      unless seen.contains k do
        seen := seen.insert k
        out := out.push l
    pure out.toList
  if traced then
    let mut code : Std.HashSet Name := {}
    for f in all do
      if let some d := f.decl then
        let r := interpretedFunctions env d (rootHot := true) (constants := false)
        code := r.hot.foldl (fun c (n, _) => c.insert n) (code.insert d)
    let codeLines := (code.toArray.qsort (·.toString < ·.toString)).toList.map fun n =>
      let mod? := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
      m!"\n  {n} ({mod?.map toString |>.getD "this file"})"
    trace[tamalean.searchCompiled] m!"{what}: the interpreted code they reach:\
      {MessageData.joinSep codeLines ""}"
    let r ← interpretedIn e
    let fmt := fun (fs : Array (Name × Option Name)) =>
      MessageData.joinSep (fs.toList.map fun (n, m?) =>
        m!"\n  {n} ({m?.map toString |>.getD "this file"})") ""
    let sigLines := (all.filter (·.signature)).toList.map line
    trace[tamalean.searchCompiled] m!"{what}: the functions the search is given, interpreted:\
      {MessageData.joinSep lines ""}\n\
      the model's signature's, interpreted (`signatureTypes`):{MessageData.joinSep sigLines ""}\n\
      by the term's code alone, interpreted at a call of a closure it builds:{fmt r.hot}\n\
      interpreted once, while the search's inputs are evaluated:{fmt r.once}"
  if on && !found.isEmpty then
    throwError m!"{what}: the search would call code that no precompiled module provides, \
      which Lean interprets (`tamalean.searchCompiled`):{MessageData.joinSep lines ""}"

initialize Lean.registerTraceClass `tamalean.searchCompiled

/-! ## The search compares symbols by compiled code

The search tactics evaluate the search over a copy of the model's signature whose equalities are
compiled (`enumBoxed`; `EnumDecEq.lean` says why), and rebuild over it the model's values that may
hold functions built from the signature, such as its carrier and its criteria.  Data, such as the
registry and the source tables, is kept. -/

/-- The type `ty` is an enumeration, or has no constructor: compiled code stores its values as
scalars (`EnumDecEq.lean`). -/
def enumOrEmpty (ty : Lean.Expr) : MetaM Bool := do
  let .const T [] ← whnf ty | return false
  if ← isEnumType T then return true
  match (← getEnv).find? T with
  | some (.inductInfo v) => return v.ctors.isEmpty && v.numParams == 0 && v.numIndices == 0
  | _ => return false

/-- `c` is a signature whose symbol types are enumerations, or empty. -/
def enumSignature (c : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? c | return false
  unless ci.type.isConstOf ``Tamalean.Spec.GProtocolSignature do return false
  let act := mkApp (mkConst ``Tamalean.Spec.GProtocolSignature.toGActionSignature) (mkConst c)
  let tsig := mkApp (mkConst ``Tamalean.Spec.GActionSignature.toGTermSignature) act
  #[mkApp (mkConst ``Tamalean.Spec.GTermSignature.FunSym) tsig,
    mkApp (mkConst ``Tamalean.Spec.GActionSignature.ActionSym) act,
    mkApp (mkConst ``Tamalean.Spec.GProtocolSignature.FactSym) (mkConst c)].allM enumOrEmpty

/-- `c` is a model's facts and actions (`FASig`) whose types are enumerations, or empty, from a
module that is not precompiled. -/
def enumFA (c : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? c | return false
  unless ci.type.isConstOf ``Tamalean.Spec.FASig && !isNative (← getEnv) c do return false
  #[mkApp (mkConst ``Tamalean.Spec.FASig.FactSym) (mkConst c),
    mkApp (mkConst ``Tamalean.Spec.FASig.ActionSym) (mkConst c)].allM enumOrEmpty

/-- The value of `c` if the search rebuilds it over the copy: a definition of a file that is not
precompiled, of a structure that may hold functions (`holds` caches `mayHoldFunctions`).  Not a
`noncomputable` one: the copy compiles only what the term does. -/
def rebuiltValue? (holds : IO.Ref (Std.HashMap Lean.Expr Bool)) (c : Name) (ls : List Level) :
    MetaM (Option Lean.Expr) := do
  let env ← getEnv
  if isNative env c || isNoncomputable env c then return none
  let some (.defnInfo v) := env.find? c | return none
  let .const S _ := (← whnf v.type).getAppFn | return none
  unless isStructure env S do return none
  let (b, cache) ← (mayHoldFunctions v.type).run (← holds.get)
  holds.set cache
  return if b then some (v.value.instantiateLevelParams v.levelParams ls) else none

/-- **The search's term over the copy of its signature**: `e` with each signature whose symbol
types are enumerations replaced by `enumBoxed` of it, each model's facts and actions whose types
are enumerations by `enumBoxedFA` of them, and the values the model built functions of
from it rebuilt (`rebuiltValue?`).  The kernel reads the result as `e`. -/
partial def boxSymbols (e : Lean.Expr) : MetaM Lean.Expr := do
  let sigs ← IO.mkRef ({} : Std.HashMap Name (Option Name))
  -- the box of `c`: `enumBoxed` for a signature, `enumBoxedFA` for a model's facts and actions
  let boxOf? (c : Name) : MetaM (Option Name) := do
    if let some b := (← sigs.get)[c]? then return b
    let b ← if ← enumSignature c then pure (some ``Tamalean.Engine.enumBoxed)
      else if ← enumFA c then pure (some ``Tamalean.Engine.enumBoxedFA) else pure none
    sigs.modify (·.insert c b)
    return b
  -- a signature defined from facts and actions (`Model.sig theories FA`) is rebuilt below
  let sigConst (c : Name) : MetaM Bool := do
    return ((← getEnv).find? c).any (·.type.isConstOf ``Tamalean.Spec.GProtocolSignature)
  unless ← e.getUsedConstants.anyM (fun c => return (← boxOf? c).isSome || (← sigConst c)) do
    return e
  let values ← IO.mkRef ({} : Std.HashMap Lean.Expr Lean.Expr)
  let old ← mayHoldMemo.get
  let holds ← IO.mkRef old
  let rec go (e : Lean.Expr) : MetaM Lean.Expr :=
    Core.transform e (pre := fun
      | sub@(.const c ls) => do
          if let some box ← boxOf? c then return .done (mkApp (mkConst box) sub)
          if let some r := (← values.get)[sub]? then return .done r
          -- a value that mentions no signature of the copy stays as it is
          let r ← match ← rebuiltValue? holds c ls with
            | some v => do
                let v' ← go v
                pure (if v' == v then sub else v')
            | none => pure sub
          values.modify (·.insert sub r)
          return .done r
      | _ => return .continue)
  let r ← go e
  keepMayHold old (← holds.get)
  return r

end Tamalean.Engine.SearchCompiled
