import Tamalean.Examples.DH.Modulo

/-!
# `exec` over the base model, by the honest run

The upstream `exec` lemma asks for one trace containing both

* `Commit("R", "I", <A, B, k>)`, and
* `Commit("I", "R", <A, B, k>)`

for the same agents and key.  `exec` below states it over the model **without** the ground
verify equation (`DH.baseRegistry`: the same rules, the DH group and the six destructor
equations), modulo that model's equations (`ModuloTheory.Sat`).  Its witness is the honest run
of `Modulo.lean` (`Modulo.honestRun`), which `witness` checks in the kernel over the base model
as it does over the whole model there (`Modulo.exec`): Alice computes `("g"^~y)^~x`, Bob
`("g"^~x)^~y`, and both commit on the one DH normal form of the key.
-/

namespace Tamalean.Examples.DH.Trace

open Tamalean.Core
open Tamalean.Examples.DH.DH hiding registry rtheory
open Tamalean.Examples.DH.DH renaming baseRegistry → registry, baseRtheory → rtheory

/-- The upstream `exec` property over the base model, modulo the base model's equations,
proved by the honest run. -/
theorem exec : ModuloTheory.Sat registry Properties.execFormula := by
  witness Modulo.honestRun

end Tamalean.Examples.DH.Trace
