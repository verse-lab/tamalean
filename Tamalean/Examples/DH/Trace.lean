import Tamalean.Examples.DH.Modulo

/-!
# `exec` over the base model, by the honest run

The upstream `exec` lemma asks for one trace containing both

* `Commit("R", "I", <A, B, k>)`, and
* `Commit("I", "R", <A, B, k>)`

for the same agents and key.  `exec` below states it over the model **without** the ground
verify equation (`DH.baseRegistry`: the same rules, the DH group and the six destructor
equations), in the `existsTrace` form.  Its witness is the honest run of `Modulo.lean`
(`Modulo.honestRun`), which `witness` checks in the kernel over the base model as it does over
the whole model there (`Modulo.exec_sat`): Alice computes `("g"^~y)^~x`, Bob `("g"^~x)^~y`,
and both commit on the one DH normal form of the key.
-/

namespace Tamalean.Examples.DH.Trace

open Tamalean.Core
open Tamalean.Examples.DH.DH hiding registry rtheory
open Tamalean.Examples.DH.DH renaming baseRegistry → registry, baseRtheory → rtheory

private abbrev Term := protocolSig.GTerm

private def app2 (f : protocolSig.FunSym) (a b : Term) : Term := .func f [a, b]
private def pair (a b : Term) : Term := app2 .pair a b

/-- The upstream `exec` property over the base model, proved by the honest run. -/
theorem exec :
    registry.existsTrace (fun dt =>
      ∃ (i j : Nat) (a b k : Term),
        registry.actionAtIdx dt
          (.ProtoAction .Commit [.const "R", .const "I", pair a (pair b k)]) i ∧
        registry.actionAtIdx dt
          (.ProtoAction .Commit [.const "I", .const "R", pair a (pair b k)]) j) := by
  obtain ⟨dt, htr, hfu, a, -, b, -, k, -, i, j, hi, hj⟩ :
      TraceFormula.Sat registry Modulo.execFormula := by
    witness Modulo.honestRun
  exact ⟨dt, htr, hfu, i, j, _, _, _, hi, hj⟩

end Tamalean.Examples.DH.Trace
