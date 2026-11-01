module

public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.DH.Modulo
public import Tamalean.Core.Theory.GroundLayerSound
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Core.Theory.GroundLayerSound
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The ground layer at the DH model: `verify(sign(m, k), pk(k)) = true`

The upstream `dh.spthy` declares

    equations: verify(sign(m, k), pk(k)) = true

and `Model.lean` registers it verbatim.  The frontend emits it as a ground layer
(`GroundRules`, `RTheory.withGround`) on top of the rest of the theory.  The rest is
`DH.baseRtheory`: Tamarin's DH group ⊎ the model's six destructor equations.  This module is
the acceptance test of that layer, as the frontend emitted it:

* `DH.rtheory` is `DH.baseRtheory.withGround DH.groundRules …` and holds exactly the upstream
  equation (`rtheory_eq`, `groundRules_rules`).  Every side condition was discharged by
  `decide` at generation time.  The base's alien-subterm law is the generic
  `withDestructors_alienSubterm`.
* Its equations are the base's **plus the upstream verify equation** (`rtheory_equations`),
  and its normalizer is certified for them (`cert`, `faithful`).
* The redex `verify(sign(~0, ~1), pk(~1))` normalizes to `true`.  A wrong key stays stuck, and
  the key is matched modulo DH (all by `decide`).
* The base carrier is **not** faithful to the full upstream theory
  (`baseRegistry_not_faithful_full`).  That is why the layer is needed.
-/

public section

namespace Tamalean.Test.Theories.DHGroundLayer

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Examples.DH Tamalean.Examples.DH.DH

/-- The frontend's ground rule is `verify(sign(m, k), pk(k)) → true`, with `m = ?0`,
`k = ?1`. -/
theorem verifyGroundAxiom_eq :
    verifyGroundAxiom =
      ⟨.verify, [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func .pk [.metaVar ⟨1⟩]],
        .func .«true» []⟩ := rfl

/-- The model's ground rules: just the verify equation. -/
theorem groundRules_rules : groundRules.rules = [verifyGroundAxiom] := rfl

/-- The base carrier (builtin ⊎ destructors) has the alien-subterm law — generically. -/
theorem baseRtheory_alienSubterm : baseRtheory.AlienSubterm :=
  withDestructors_alienSubterm _ _ _ _

/-- The verify rule is foreign to the base carrier, and the base's equations never mention
`verify`.  All four checks by `decide`. -/
theorem groundRules_disjoint : groundRules.DisjointFrom baseRtheory :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **The model's theory** is the base with the ground layer on top. -/
theorem rtheory_eq :
    rtheory = baseRtheory.withGround groundRules baseRtheory_alienSubterm groundRules_disjoint :=
  rfl

/-- Its equations: exactly the base's (Tamarin's DH group and the six destructor equations)
together with the upstream verify equation. -/
theorem rtheory_equations :
    rtheory.equations =
      Tamalean.Theories.DHGroup.eqs Modulo.dhSyms ++ destructors.equations ++
        [Modulo.verifyEq] :=
  Modulo.dhE_eq

/-- **The certificate** of the combined constructor, for the base's equations together with
the verify equation. -/
theorem cert :
    NormalizerCert (baseRtheory.equations ++ groundRules.equations)
      (groundTop baseRtheory groundRules) :=
  groundTop_cert baseRtheory groundRules baseRtheory_alienSubterm groundRules_disjoint

/-- **Faithfulness**: equal normal forms is equality modulo the full upstream theory. -/
theorem faithful :
    IsNormalizingFor
      (Tamalean.Theories.DHGroup.eqs Modulo.dhSyms ++ destructors.equations ++ [Modulo.verifyEq])
      rtheory.rNorm := by
  rw [← rtheory_equations]
  exact rtheory.rNorm_isNormalizingFor

/-! ## Acceptance by `decide` -/

/-- The redex. -/
def redex : protocolSig.GTerm :=
  .func .verify [.func .sign [.fresh 0, .fresh 1], .func .pk [.fresh 1]]

/-- The redex collapses to `true`. -/
theorem verify_redex : rtheory.rNorm redex = .func .«true» [] := by decide

/-- …in the model's registry too. -/
theorem registry_verify_redex : registry.theory.normTerm redex = .func .«true» [] := by decide

/-- A wrong key stays stuck. -/
theorem verify_wrong_key :
    rtheory.rNorm (.func .verify [.func .sign [.fresh 0, .fresh 1], .func .pk [.fresh 2]]) =
      .func .verify [.func .sign [.fresh 0, .fresh 1], .func .pk [.fresh 2]] := by decide

/-- A signature by `~1` does not verify against the *key* `~1` itself (only against `pk(~1)`). -/
example :
    rtheory.rNorm (.func .verify [.func .sign [.fresh 0, .fresh 1], .fresh 1]) =
      .func .verify [.func .sign [.fresh 0, .fresh 1], .fresh 1] := by decide

/-- The key is matched modulo DH: `(g^~1)^~2` and `(g^~2)^~1` are the same key. -/
example :
    rtheory.rNorm (.func .verify [
        .func .sign [.fresh 0, .func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]],
        .func .pk [.func .exp [.func .exp [.const "g", .fresh 2], .fresh 1]]]) =
      .func .«true» [] := by decide

/-- A redex exposed only by a destructor projection also collapses. -/
example :
    rtheory.rNorm (.func .verify [
        .func .extract [.func .sign [.func .sign [.fresh 0, .fresh 1], .fresh 9]],
        .func .pk [.fresh 1]]) = .func .«true» [] := by decide

/-- The layers interact: `exp('g', verify-redex * inv(true)) = 'g'`. -/
example :
    rtheory.rNorm (.func .exp [.const "g", .func .mult [redex, .func .inv [.func .«true» []]]]) =
      .const "g" := by decide

/-- Terms without a verify redex normalize as before: the honest shared key. -/
example :
    rtheory.rNorm (.func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]) =
      baseRtheory.rNorm (.func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]) := by decide

/-! ## Why the layer is needed -/

/-- The redex equals `true` modulo the full upstream theory. -/
theorem redex_eq_true : EquationalEq rtheory.equations redex (.func .«true» []) :=
  EquationalEq.equation Modulo.verifyEq_mem (fun x => .fresh x.val)

/-- **The base carrier is not faithful to the full upstream theory**: it keeps the redex
apart from `true`. -/
theorem baseRegistry_not_faithful_full :
    ¬ IsNormalizingFor rtheory.equations baseRegistry.theory.normTerm := by
  intro h
  have := (h _ _).mp redex_eq_true
  exact absurd this (by decide)

end Tamalean.Test.Theories.DHGroundLayer
