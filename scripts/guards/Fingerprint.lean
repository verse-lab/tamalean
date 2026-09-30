import TamaleanCore
import TamaleanTheories
import TamaleanMinimalExample
import TamaleanDHExample
import TamaleanXorExample
import TamaleanSpthy
import Lean.Compiler.IR.EmitUtil

/-!
# Regression fingerprint of the built tree

Run from the repository root, after a full `lake build`:

    FP_OUT=fp.tsv lake env lean scripts/guards/Fingerprint.lean

and compare two runs with `python3 scripts/guards/compare.py old.tsv new.tsv`.  It writes one
line per constant of every library that depends on `TamaleanCore`, and one line per compiled
declaration the plan search and the models' registries run:

* `C name lib kind type value norm-type norm-value axioms`: hashes of the constant's type and,
  for a definition, its value; the same hashes after renaming Mathlib's `Multiset`, `Finset`
  and `Set` constants to their `TamaleanCore` counterparts; and the axioms a theorem or
  definition depends on, as a bit mask (see `axBit`).
* `I name module ir canon weak`: a hash of the compiled (IR) body of every declaration reachable
  from the search's entry points and from every registry, source list and lemma list the models
  define; the same hash with every call of a compiler specialization replaced by that
  specialization's own hash; and that hash taken after `weaken`.  The compiler shares a
  specialization such as `List.elem._at_.M.f.spec_0` with every later module, named after the
  module that created it first, so the name changes with the imports while the code does not;
  and it numbers variables in the order it created them, which the imports can change too
  (`weaken`).  Specializations get lines of their own, marked `S`.
* `X module`: every module the compiled code of the search itself (without the visualizer and
  the models) comes from.

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean

namespace TamaleanGuards

/-- The libraries fingerprinted; `Tamalean` and `TamaleanMinimal` do not use `TamaleanCore`. -/
def libs : List Name :=
  [`TamaleanCore, `TamaleanTheories, `TamaleanMinimalExample, `TamaleanDHExample,
    `TamaleanXorExample, `TamaleanSpthy]

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

/-- Mathlib's multiset, finite-set and set API, renamed into `TamaleanCore`, so a statement
over Mathlib's types and the same statement over `TamaleanCore`'s get the same hash. -/
def normName (env : Environment) (n : Name) : Name :=
  if (modOf env n).getRoot == `Mathlib &&
      [`Multiset, `Finset, `Set, `setOf].contains n.getRoot then
    `TamaleanCore ++ n
  else n

def normExpr (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (normName env n) ls)
    | _ => none

/-- One bit per axiom of interest; anything else sets bit 64. -/
def axBit : Name → Nat
  | ``Classical.choice => 1 | ``propext => 2 | ``Quot.sound => 4
  | ``sorryAx => 8 | ``Lean.ofReduceBool => 16 | ``Lean.trustCompiler => 32
  | ``Lean.ofReduceNat => 128 | _ => 64

partial def axOf (env : Environment) (n : Name) : StateM (Std.HashMap Name Nat) Nat := do
  if let some v := (← get).get? n then return v
  modify (·.insert n 0)
  let some ci := env.find? n | return 0
  let r ← match ci with
    | .axiomInfo _ => pure (axBit n)
    | _ => do
      let mut acc := 0
      for c in ci.getUsedConstantsAsSet.toList do
        acc := acc ||| (← axOf env c)
      pure acc
  modify (·.insert n r)
  return r

partial def irClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some d := IR.findEnvDecl env n then
        for m in (IR.collectUsedDecls env [d]).toList do
          unless seen.contains m do stack := m :: stack
  return seen

/-- A compiler specialization, whose name records where it was first needed. -/
def isSpec (n : Name) : Bool := (n.toString.splitOn "._at_.").length > 1

/-- Sort the parameters of a join point's header line, `block_ (x_ : obj) (x_ : u8) :=`. -/
def sortParams (l : String) : String :=
  if l.startsWith "block_" then
    match l.splitOn " :=" with
    | [pre, post] =>
      match pre.splitOn " (" with
      | hd :: ps =>
        hd ++ String.join ((ps.toArray.qsort (· < ·)).toList.map (" (" ++ ·)) ++ " :=" ++ post
      | [] => l
    | _ => l
  else l

/-- Drop the numbers of IR variables (`x_12`) and join points (`block_3`), and sort the lines
and each join point's parameters: the compiler numbers variables, orders join-point parameters
and places reference-count instructions in the order in which it happened to create them, which
can change with the imports even when the code does not. -/
def weaken (body : String) : String :=
  let strip (sep : String) (s : String) : String :=
    match s.splitOn sep with
    | [] => s
    | p :: ps =>
      sep.intercalate (p :: ps.map fun q => String.ofList (q.toList.dropWhile Char.isDigit))
  let lines := (body.splitOn "\n").map fun l =>
    sortParams (strip "block_" (strip "x_" l)).trimAscii.toString
  "\n".intercalate (lines.toArray.qsort (· < ·)).toList

/-- Hashes of a declaration's IR, with each specialization it calls (or is) replaced by the
specialization's own hash: exactly, and after `weaken`. -/
partial def canonIR (env : Environment) (n : Name) :
    StateM (Std.HashMap Name (UInt64 × UInt64)) (UInt64 × UInt64) := do
  if let some h := (← get).get? n then return h
  modify (·.insert n (0, 0))
  let h ← match IR.findEnvDecl env n with
    | none => pure (hash n.toString, hash n.toString)
    | some d => do
      let mut body := toString (format d)
      let mut weak := body
      let specs := (IR.collectUsedDecls env [d]).toList.filter isSpec
      let specs := specs.toArray.qsort (fun a b => a.toString.length > b.toString.length)
      for u in specs do
        let (hu, wu) ← if u == n then pure (0, 0) else canonIR env u
        body := body.replace u.toString s!"SPEC{hu}"
        weak := weak.replace u.toString s!"SPEC{wu}"
      pure (hash body, hash (weaken weak))
  modify (·.insert n h)
  return h

/-- The entry points of the plan search (whole plans and single steps), the checker and lemma
seeding. -/
def searchRoots : List Name :=
  [``TamaleanCore.Refutation.Search.synthPlanReport,
    ``TamaleanCore.Refutation.Search.synthPlanData,
    ``TamaleanCore.Refutation.Search.synthPlanE,
    ``TamaleanCore.Refutation.Search.acceptedMoves,
    ``TamaleanCore.Refutation.Search.pickFailure,
    ``TamaleanCore.Refutation.Search.nodeStep,
    ``TamaleanCore.Refutation.Search.closingPlanData,
    ``TamaleanCore.Refutation.Search.outlineData,
    ``TamaleanCore.Refutation.Checker.checkPlan,
    ``TamaleanCore.ReusableLemma.seededIn]

/-- The entry points of the visualizer, which also imports ProofWidgets. -/
def visualizerRoots : List Name :=
  [``TamaleanCore.Refutation.Interactive.Visualize.nextSteps,
    ``TamaleanCore.Refutation.Interactive.Visualize.renderPanel,
    ``TamaleanCore.Refutation.Interactive.Visualize.renderForWidget]

/-- The head constant of a type's conclusion, looking through `List`. -/
def resultHead (ty : Expr) : Name :=
  let b := ty.getForallBody
  let b := if b.isAppOfArity ``List 1 then b.appArg! else b
  b.getAppFn.constName?.getD .anonymous

/-- Registries, source and lemma lists, and their `Default…` instances. -/
def modelHeads : List Name :=
  [``TamaleanCore.GRuleRegistry, ``TamaleanCore.DefaultSources, ``TamaleanCore.DefaultLemmas,
    ``TamaleanCore.SourceRefinement, ``TamaleanCore.ReusableLemma]

def hex (h : UInt64) : String := String.ofList (Nat.toDigits 16 h.toNat)

run_meta do
  let env ← getEnv
  let out := (← IO.getEnv "FP_OUT").getD "fingerprint.tsv"
  let mut lines : Array String := #[]
  let mut st : Std.HashMap Name Nat := {}
  let mut modelRoots : List Name := []
  for (n, ci) in env.constants.toList do
    let lib := (modOf env n).getRoot
    unless libs.contains lib do continue
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "ax"
      | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .quotInfo _ => "quot"
    let (vh, vn) := match ci with
      | .defnInfo d => (hex (hash d.value), hex (hash (normExpr env d.value)))
      | _ => ("-", "-")
    let (ax, st') := (axOf env n).run st
    st := st'
    let (th, tn) := (hex (hash ci.type), hex (hash (normExpr env ci.type)))
    lines := lines.push s!"C\t{n}\t{lib}\t{kind}\t{th}\t{vh}\t{tn}\t{vn}\t{ax}"
    if lib != `TamaleanCore && ci matches .defnInfo _ && modelHeads.contains (resultHead ci.type)
    then modelRoots := n :: modelRoots
  let seen := irClosure env (searchRoots ++ visualizerRoots ++ modelRoots)
  let mut mods : NameSet := {}
  let mut cst : Std.HashMap Name (UInt64 × UInt64) := {}
  for n in seen.toList do
    let body := match IR.findEnvDecl env n with
      | some d => toString (format d)
      | none => "<none>"
    let ((c, w), cst') := (canonIR env n).run cst
    cst := cst'
    let tag := if isSpec n then "S" else "I"
    lines := lines.push s!"{tag}\t{n}\t{modOf env n}\t{hex (hash body)}\t{hex c}\t{hex w}"
  for n in (irClosure env searchRoots).toList do
    mods := mods.insert (modOf env n)
  for m in mods.toList do
    lines := lines.push s!"X\t{m}"
  IO.FS.writeFile out (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
  IO.println s!"{lines.size} lines; {modelRoots.length} model roots; IR closure {seen.size}"

end TamaleanGuards
