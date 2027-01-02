module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Examples.Xor.Model
public import Tamalean.Examples.DHModule.Model
public import Tamalean.Metatheory.Theories.TableCriteria
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.SearchCompiled
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.SearchCompiled

/-!
# The search runs no interpreted code

The libraries with searches set `tamalean.searchCompiled` (`lakefile.toml`): a search that would
call a function no precompiled module provides, which Lean would interpret, is an error, before it
searches (`Tamalean/Engine/Tactics/SearchCompiled.lean`).  So every `certify` of the examples and
the tests runs compiled, and a change that gives the search interpreted code again fails the
build.  What is checked here:

* a search given a function written in this file, which no library precompiles, is refused,
  with the function named;
* the same search with the engine's own ranking runs;
* the criteria of a table's parts give the search the engine's code only (xor's, in LAK06;
  additive Diffie–Hellman's, in its case study);
* `lakefile.toml` precompiles the libraries whose code the check counts as native
  (`SearchCompiled.nativeRoots`), and only those of this package.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.SearchCompiled

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Examples.Minimal.MinimalPSK

/-! ## A function of this file is interpreted -/

/-- The oldest goal first, written here: its keys are a function of this file. -/
def oldestHere : Heuristic protocolSig :=
  { name := "oldest first, here", keys := some fun _ cs => cs.map fun c => [-(c.age : Int)] }

/--
error: certify: the search would call code that no precompiled module provides, which Lean interprets (`tamalean.searchCompiled`):
  oldestHere (this file): fun x cs => List.map (fun c => [-↑c.age]) cs
-/
#guard_msgs in
set_option tamalean.searchCompiled true in
example :
    model.Holds (tamarinFormula
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify ranked_by oldestHere

/-! ## The engine's own functions are not -/

set_option tamalean.searchCompiled true in
example :
    model.Holds (tamarinFormula
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify ranked_by .oldestFirst

/-! ## A table's parts give the search the engine's code -/

namespace XorParts
open Lean Elab Tamalean.Metatheory.Theories Tamalean.Examples.Xor.LAK06

/-- xor's table in LAK06, as its parts: one, cancelling at `⊕` with the unit `zero`. -/
def parts : TableCriteria.Parts theorySymbols where
  parts := [⟨[Fun.xor, Fun.zero], some (.cancelling Fun.xor Fun.zero)⟩]
  ok := by decide +kernel

theorem ok : TableCriteria.okB registryOverTheory parts = true := by decide +kernel

theorem full : TableCriteria.fullB registryOverTheory parts = true := by decide +kernel

-- the criteria from the parts' slices, as a model gets them
/-- info: [] -/
#guard_msgs in
run_elab do
  let e ← Term.elabTerm (← `(id (Tamalean.Metatheory.Builtin.criteria
    Tamalean.Examples.Xor.LAK06.registry [registryPairingHead]
    (TableCriteria.enabled registryOverTheory parts ok full [registryPairingHead]).order
    (TableCriteria.enabled registryOverTheory parts ok full [registryPairingHead]).fresh))) none
  let found ← Tamalean.Engine.SearchCompiled.interpretedSearch (← instantiateMVars e)
  logInfo m!"{(found.filter (!·.signature)).toList.map (·.what)}"

end XorParts

namespace ModuleParts
open Lean Elab Tamalean.Metatheory.Theories Tamalean.Examples.DHModule.Dh

/-- Additive Diffie–Hellman's table in its case study, as its parts: one, a ring acting on a group
merged over its powers. -/
def parts : TableCriteria.Parts theorySymbols where
  parts := [⟨[Fun.add, Fun.neg, Fun.DH_zero, Fun.mult, Fun.one, Fun.exp, Fun.DH_neutral, Fun.gmult],
    some (.ringAction Fun.add Fun.neg Fun.DH_zero Fun.mult Fun.one Fun.exp Fun.DH_neutral
      Fun.gmult)⟩]
  ok := by decide +kernel

theorem ok : TableCriteria.okB registryOverTheory parts = true := by decide +kernel

theorem full : TableCriteria.fullB registryOverTheory parts = true := by decide +kernel

-- the criteria from the parts' slices, as a model gets them
/-- info: [] -/
#guard_msgs in
run_elab do
  let e ← Term.elabTerm (← `(id (Tamalean.Metatheory.Builtin.criteria
    Tamalean.Examples.DHModule.Dh.registry [registryPairingHead]
    (TableCriteria.enabled registryOverTheory parts ok full [registryPairingHead]).order
    (TableCriteria.enabled registryOverTheory parts ok full [registryPairingHead]).fresh))) none
  let found ← Tamalean.Engine.SearchCompiled.interpretedSearch (← instantiateMVars e)
  logInfo m!"{(found.filter (!·.signature)).toList.map (·.what)}"

end ModuleParts

/-! ## The precompiled libraries -/

/-- The names of the libraries `lakefile.toml` declares, each with whether it precompiles its
modules. -/
def lakeLibraries (toml : String) : List (String × Bool) :=
  (toml.splitOn "[[lean_lib]]").drop 1 |>.filterMap fun block =>
    let block := (block.splitOn "\n[").head!
    let lines := block.splitOn "\n" |>.map String.trimAscii |>.map (·.toString)
    (lines.find? (·.startsWith "name = ")).map fun l =>
      (((l.drop 7).toString.replace "\"" "").trimAscii.toString,
        lines.contains "precompileModules = true")

/- The check counts a module of this package as native exactly when `lakefile.toml` precompiles
its library: `Tamalean.Engine`, and no other. -/
#guard_msgs in
#eval show IO Unit from do
  let libs := lakeLibraries (← IO.FS.readFile "lakefile.toml")
  unless libs.any (·.1 == "Tamalean.Engine") do
    throw <| .userError "lakefile.toml: no library Tamalean.Engine"
  for (name, pre) in libs do
    let native := Tamalean.Engine.SearchCompiled.isNativeModule name.toName
    unless native == pre do
      throw <| .userError s!"lakefile.toml: the library {name} {if pre then "is" else "is not"} \
        precompiled, but `SearchCompiled.nativeRoots` counts its code as \
        {if native then "native" else "interpreted"}"

end Tamalean.Test.Tactics.SearchCompiled
