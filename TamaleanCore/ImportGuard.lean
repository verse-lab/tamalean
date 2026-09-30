import TamaleanCore.Search.RefutationSearch
import TamaleanCore.Tactics.RefutationInteractive
import TamaleanCore.Proof.Checker.LemmaReuse
import TamaleanCore.Theory.RTheoryFresh
import TamaleanCore.Proof.Sources.FreshSafeOnConstructors
import TamaleanCore.Proof.Sources.ConstructorSources
import TamaleanCore.Theory.GroundLayer
import TamaleanCore.Proof.Invariants.KeyedOrigin

/-!
# The plan search is built on Lean alone

`certify` and the other refutation tactics run the plan search compiled, and with
`precompileModules` the library is compiled to native code.  Lake compiles a precompiled
module's imports along with it, a whole library at a time, so one Mathlib import under the
search would compile all of Mathlib.  So `TamaleanCore` imports no Mathlib, Batteries or Aesop,
and this module fails the build if that changes:

* here, for the modules whose code the search, the tactics that run it, and the models'
  registries and source lists run (every `TamaleanCore` module with compiled code the search
  or a model reaches, except the visualizer): they may import only Lean and `TamaleanCore`;
* in the library root `TamaleanCore`, for the whole library, which may import ProofWidgets as
  well (the visualizer's panel, `RefutationVisualize`).
-/

namespace TamaleanCore.ImportGuard

open Lean Elab Command

/-- Fail unless every module in the environment comes from Lean, `TamaleanCore` or one of the
packages `extra`. -/
def checkImports (extra : List Name := []) : CommandElabM Unit := do
  let allowed := [`Init, `Lean, `Std, `Lake, `TamaleanCore] ++ extra
  let bad := (← getEnv).header.moduleNames.filter (!allowed.contains ·.getRoot)
  unless bad.isEmpty do
    throwError "TamaleanCore must not import these modules, which would be compiled along with \
      it: {bad.toList.take 10}"

end TamaleanCore.ImportGuard

run_cmd TamaleanCore.ImportGuard.checkImports
