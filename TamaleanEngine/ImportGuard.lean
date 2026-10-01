import TamaleanEngine.Search.RefutationSearch
import TamaleanEngine.Tactics.RefutationInteractive
import TamaleanEngine.Proof.Checker.LemmaReuse
import TamaleanEngine.Theory.RTheoryFresh
import TamaleanEngine.Proof.Sources.FreshSafeOnConstructors
import TamaleanEngine.Proof.Sources.ConstructorSources
import TamaleanEngine.Theory.GroundLayer
import TamaleanEngine.Proof.Invariants.KeyedOrigin

/-!
# The plan search is built on Lean alone

`certify` and the other refutation tactics run the plan search compiled, and with
`precompileModules` the engine library is compiled to native code.  Lake compiles a precompiled
module's imports along with it, a whole library at a time, so one Mathlib import under the
search would compile all of Mathlib.  So `TamaleanEngine` imports no Mathlib, Batteries or Aesop,
nor the proof library `TamaleanCore`, and this module fails the build if that changes:

* here, for the modules whose code the search, the tactics that run it, and the models'
  registries and source lists run: they may import only Lean and `TamaleanEngine`;
* in the library root `TamaleanEngine`, for the whole library, which may import ProofWidgets as
  well (the visualizer's panel, `RefutationVisualize`);
* in the root of the proof library, `TamaleanCore`, which may import `TamaleanEngine`, its own
  modules and ProofWidgets, and nothing else outside Lean.
-/

namespace TamaleanCore.ImportGuard

open Lean Elab Command

/-- Fail unless every module in the environment comes from Lean, `TamaleanEngine` or one of the
libraries and packages `extra`. -/
def checkImports (extra : List Name := []) : CommandElabM Unit := do
  let allowed := [`Init, `Lean, `Std, `Lake, `TamaleanEngine] ++ extra
  let bad := (← getEnv).header.moduleNames.filter (!allowed.contains ·.getRoot)
  unless bad.isEmpty do
    throwError "this library must not import these modules, which would be compiled along \
      with the engine or would bring Mathlib in: {bad.toList.take 10}"

end TamaleanCore.ImportGuard

run_cmd TamaleanCore.ImportGuard.checkImports
