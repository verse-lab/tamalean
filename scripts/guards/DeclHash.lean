import Lean

/-!
# Every declaration's type and value, hashed

Run from the repository root, after `lake build` and `lake test`:

    lake env lean --run scripts/guards/DeclHash.lean OUT.tsv [MODULE]…

It writes one line per constant of `Tamalean` (private ones too), sorted: its name, its kind, a
hash of its type, a hash of its value, and its module.  Values are hashed for definitions and
opaque constants; a theorem's is left out (a proof may change without changing what anything
means), and so are those of inductive types, constructors and recursors, which their types
determine.  Without modules named, it imports what the axiom gate imports: what `lake build` and
`lake test` build.

`scripts/guards/check-move` compares two such files, of a PR's base and of the PR.  A PR that
moves declarations between files, and changes nothing else, keeps every line but the module: the
same names, the same terms, the same instances chosen.

The hashes are taken modulo three things that a move changes and that change no meaning:

* **Names that carry their module.**  A private name has its module in it
  (`_private.Tamalean.Engine.Syntax.Rule.0.…`), and so has a hygienic name
  (`v._@.Tamalean.Engine.Syntax.Rule._hyg.5`, the universe of an enumeration's
  `noConfusionType`).  Names are hashed without both, in constants and in universe parameters
  (which are numbered in order).
* **Match helpers.**  Lean shares one helper (`f.match_1`) among the definitions of a module that
  match the same way, and names it after the first.  A definition that stays when that first one
  moves gets a helper of its own, under its own name.  A reference to a helper is hashed as the
  helper's own type and value, so its name does not matter, and helpers get no line of their own.
* **Binder names**, which the hash of a term leaves out anyway.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean System

namespace TamaleanGuards.DeclHash

/-- The root modules of the libraries `lake build` builds, as in the axiom gate. -/
def libRoots : Array Name :=
  #[`Tamalean, `Tamalean.Spec, `Tamalean.Engine, `Tamalean.Metatheory,
    `Tamalean.Examples.Minimal, `Tamalean.Examples.DH, `Tamalean.Examples.Xor,
    `Tamalean.Examples.DHModule, `Tamalean.Examples.UserTheory, `Tamalean.Examples.HEncMonoid,
    `Tamalean.Examples.HEncGroup, `Tamalean.Examples.Native]

/-- The module of every Lean file under `dir`, as the axiom gate finds them. -/
def modulesUnder (dir : FilePath) : IO (Array Name) := do
  let mut mods := #[]
  for f in ← dir.walkDir do
    if f.extension == some "lean" then
      let parts := (f.withExtension "").components.filter (· != ".")
      mods := mods.push (parts.foldl (fun n c => .str n c) .anonymous)
  return mods.qsort Name.lt

/-- A name without its module: no macro scopes, no private prefix. -/
def canon (n : Name) : Name :=
  let n := n.eraseMacroScopes
  (privateToUserName? n).getD n

/-- A match helper, or a theorem about one (`f.match_1.congr_eq_1`). -/
def isMatchHelper (n : Name) : Bool :=
  (canon n).components.any fun c => match c with
    | .str _ s => s.startsWith "match_"
    | _ => false

/-- A match helper's own name, as opposed to a theorem about it. -/
def isMatcher (n : Name) : Bool :=
  match canon n with
  | .str _ s => s.startsWith "match_"
  | _ => false

/-- `e` with names canonical, universe parameters numbered, and references to match helpers
replaced by their hashes. -/
partial def canonExpr (env : Environment) (memo : IO.Ref (Std.HashMap Name UInt64))
    (lps : List Name) (e : Expr) : IO Expr := do
  let ps := (List.range lps.length).map fun i => Level.param (Name.mkSimple s!"u{i}")
  let e := e.instantiateLevelParams lps ps
  let mut helpers : Std.HashMap Name Name := {}
  for c in e.getUsedConstants do
    if isMatcher c then
      helpers := helpers.insert c (Name.mkSimple s!"match#{← helperHash env memo c}")
  let helpers' := helpers
  -- a projection's structure too (`replace` does not enter what it returns)
  let rec go (e : Expr) : Expr := e.replace fun
    | .const n ls => some (.const (helpers'.getD n (canon n)) ls)
    | .proj s i b => some (.proj (canon s) i (go b))
    | _ => none
  return go e
where
  helperHash (env : Environment) (memo : IO.Ref (Std.HashMap Name UInt64)) (n : Name) :
      IO UInt64 := do
    if let some h := (← memo.get)[n]? then return h
    let h ← match env.find? n with
      | some ci => do
        let t ← canonExpr env memo ci.levelParams ci.type
        let v ← match ci.value? with
          | some v => canonExpr env memo ci.levelParams v
          | none => pure (mkConst `none)
        pure (mixHash (hash t) (hash v))
      | none => pure 0
    memo.modify (·.insert n h)
    return h

def moduleOf (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n).toNat]?

def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let some out := args.head? | do
    IO.eprintln "usage: lake env lean --run scripts/guards/DeclHash.lean OUT.tsv [MODULE]…"
    return 2
  initSearchPath (← findSysroot)
  let mods ← if args.tail.isEmpty then
      pure (libRoots ++ (← modulesUnder "Tamalean").filter (`Tamalean.Test).isPrefixOf)
    else pure (args.tail.toArray.map String.toName)
  let env ← importModules (mods.map ({ module := · })) {}
  let memo ← IO.mkRef ({} : Std.HashMap Name UInt64)
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some m := moduleOf env n | continue
    unless m.getRoot == `Tamalean do continue
    if isMatchHelper n then continue
    let t := hash (← canonExpr env memo ci.levelParams ci.type)
    let (kind, v) ← match ci with
      | .defnInfo d => do pure ("def", hash (← canonExpr env memo ci.levelParams d.value))
      | .opaqueInfo d => do pure ("opaque", hash (← canonExpr env memo ci.levelParams d.value))
      | .thmInfo _ => pure ("theorem", (0 : UInt64))
      | .inductInfo _ => pure ("inductive", 0)
      | .ctorInfo _ => pure ("constructor", 0)
      | .recInfo _ => pure ("recursor", 0)
      | .axiomInfo _ => pure ("axiom", 0)
      | .quotInfo _ => pure ("quot", 0)
    lines := lines.push s!"{canon n}\t{kind}\t{t}\t{v}\t{m}"
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile out (String.join (sorted.toList.map (· ++ "\n")))
  let ms := (← IO.monoMsNow) - start
  IO.println s!"decl hash: {lines.size} constants of Tamalean, from {mods.size} modules, \
    written to {out} ({ms / 1000}.{(ms % 1000) / 100} s)"
  return 0

end TamaleanGuards.DeclHash

def main (args : List String) : IO UInt32 := TamaleanGuards.DeclHash.main args
