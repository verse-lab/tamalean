module

public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.DH.Modulo
public import Tamalean.Metatheory.Theory.DestructorLayerSound
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# A ground equation at the DH model: `verify(sign(m, k), pk(k)) = true`

The upstream `dh.spthy` declares

    equations: verify(sign(m, k), pk(k)) = true

and `Model.lean` registers it verbatim.  The frontend emits it with the model's six destructor
equations in the one layer of the model's equations (`DestructorRules.addGround`,
`RTheory.withDestructors`) over Tamarin's DH group.  `Modulo.withoutGround` is the same layer
without it, which the model does not declare.  This module is the acceptance test of that layer,
as the frontend emitted it:

* `Dh.rtheory` is the group with `Dh.equationRules`, the destructor equations and the ground one
  (`rtheory_eq`, `groundRules_rules`).  Every side condition was discharged by `decide` at
  generation time.
* Its equations are the group's and the destructor equations **plus the upstream verify
  equation** (`rtheory_equations`),
  and its normalizer is certified for them (`cert`, `faithful`).
* The redex `verify(sign(~0, ~1), pk(~1))` normalizes to `true`.  A wrong key stays stuck, and
  the key is matched modulo DH (all by `decide`).
* The carrier without the ground equation is **not** faithful to the full upstream theory
  (`withoutGround_not_faithful_full`).  That is why the layer is needed.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHGroundLayer

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Examples.DH Tamalean.Examples.DH.Dh

/-- The frontend's ground rule is `verify(sign(m, k), pk(k)) → true`, with `m = ?0`,
`k = ?1`. -/
theorem verifyGroundAxiom_eq :
    verifyGroundAxiom =
      ⟨Fun.verify, [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func Fun.pk [.metaVar ⟨1⟩]],
        .func Fun.«true» []⟩ := rfl

/-- The model's ground rules: just the verify equation. -/
theorem groundRules_rules : groundRules.rules = [verifyGroundAxiom] := rfl

/-- The model's equations are foreign to the group: their heads are opaque to it, and their
argument patterns and right-hand sides are constructor patterns.  All three checks by
`decide`. -/
theorem equationRules_disjoint :
    equationRules.DisjointFrom (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols) :=
  ⟨by decide, by decide, by decide⟩

/-- **The model's theory** is the group with the layer of all the model's equations. -/
theorem rtheory_eq :
    rtheory = RTheory.withDestructors (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols)
      equationRules (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable theorySymbols)
      equationRules_disjoint :=
  rfl

/-- Its equations: exactly Tamarin's DH group's and the six destructor equations, together with the
upstream verify equation. -/
theorem rtheory_equations :
    rtheory.equations =
      EquationalTheory.equations Modulo.dhSyms ++ destructors.equations ++
        [Modulo.verifyEq] :=
  Modulo.rtheory_equations

/-- **The certificate** of the combined constructor, for the group's equations together with the
destructor equations and the verify equation. -/
theorem cert :
    NormalizerCert ((Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols).equations ++
        equationRules.equations)
      (destrTop (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols) equationRules) :=
  destrTop_cert _ _ (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable theorySymbols)
    equationRules_disjoint

/-- **Faithfulness**: equal normal forms is equality modulo the full upstream theory. -/
theorem faithful :
    IsNormalizingFor
      (EquationalTheory.equations Modulo.dhSyms ++ destructors.equations ++
        [Modulo.verifyEq])
      rtheory.rNorm := by
  rw [← rtheory_equations]
  exact rtheory.rNorm_isNormalizingFor

/-! ## Acceptance by `decide` -/

/-- The redex. -/
def redex : protocolSig.GTerm :=
  .func Fun.verify [.func Fun.sign [.fresh 0, .fresh 1], .func Fun.pk [.fresh 1]]

/-- The redex collapses to `true`. -/
theorem verify_redex : rtheory.rNorm redex = .func Fun.«true» [] := by decide

/-- …in the model's registry too. -/
theorem registry_verify_redex : registry.theory.normTerm redex = .func Fun.«true» [] := by decide

/-- A wrong key stays stuck. -/
theorem verify_wrong_key :
    rtheory.rNorm
        (.func Fun.verify [.func Fun.sign [.fresh 0, .fresh 1], .func Fun.pk [.fresh 2]]) =
      .func Fun.verify [.func Fun.sign [.fresh 0, .fresh 1], .func Fun.pk [.fresh 2]] := by decide

/-- A signature by `~1` does not verify against the *key* `~1` itself (only against `pk(~1)`). -/
example :
    rtheory.rNorm (.func Fun.verify [.func Fun.sign [.fresh 0, .fresh 1], .fresh 1]) =
      .func Fun.verify [.func Fun.sign [.fresh 0, .fresh 1], .fresh 1] := by decide

/-- The key is matched modulo DH: `(g^~1)^~2` and `(g^~2)^~1` are the same key. -/
example :
    rtheory.rNorm (.func Fun.verify [
        .func Fun.sign [.fresh 0, .func Fun.exp [.func Fun.exp [.const "g", .fresh 1], .fresh 2]],
        .func Fun.pk [.func Fun.exp [.func Fun.exp [.const "g", .fresh 2], .fresh 1]]]) =
      .func Fun.«true» [] := by decide

/-- A redex exposed only by a destructor projection also collapses. -/
example :
    rtheory.rNorm (.func Fun.verify [
        .func Fun.extract [.func Fun.sign [.func Fun.sign [.fresh 0, .fresh 1], .fresh 9]],
        .func Fun.pk [.fresh 1]]) = .func Fun.«true» [] := by decide

/-- The layers interact: `exp('g', verify-redex * inv(true)) = 'g'`. -/
example :
    rtheory.rNorm
        (.func Fun.exp [.const "g", .func Fun.mult [redex, .func Fun.inv [.func Fun.«true» []]]]) =
      .const "g" := by decide

/-- Terms without a verify redex normalize as before: the honest shared key. -/
example :
    rtheory.rNorm (.func Fun.exp [.func Fun.exp [.const "g", .fresh 1], .fresh 2]) =
      Modulo.withoutGround.rNorm
        (.func Fun.exp [.func Fun.exp [.const "g", .fresh 1], .fresh 2]) := by
  decide

/-! ## Why the layer is needed -/

/-- The redex equals `true` modulo the full upstream theory. -/
theorem redex_eq_true : EquationalEq rtheory.equations redex (.func Fun.«true» []) :=
  (Modulo.dhE_iff _ _).mpr (EquationalEq.equation Modulo.verifyEq_mem (fun x => .fresh x.val))

/-- **The carrier without the ground equation is not faithful to the full upstream theory**: it
keeps the redex apart from `true`. -/
theorem withoutGround_not_faithful_full :
    ¬ IsNormalizingFor rtheory.equations (GTheory.ofRTheory Modulo.withoutGround).normTerm := by
  intro h
  have := (h _ _).mp redex_eq_true
  exact absurd this (by decide)

end Tamalean.Test.Theories.DHGroundLayer
