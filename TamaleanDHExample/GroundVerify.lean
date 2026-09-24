import TamaleanDHExample.Model
import TamaleanDHExample.Modulo
import TamaleanCore.GroundLayer

/-!
# The ground layer at the DH model: `verify(sign(m, k), pk(k)) = true`

The upstream `dh.spthy` declares

    equations: verify(sign(m, k), pk(k)) = true

and `Model.lean` leaves it out, because the destructor layer cannot host a ground right-hand
side.  This module is the acceptance test of `TamaleanCore/GroundLayer.lean` at the model's
theory `DH.rtheory` (Tamarin's DH group ⊎ the model's six destructor equations):

* `rtheoryV := DH.rtheory.withGround groundRules …` — every side condition by `decide`, the
  alien-subterm law of the base from the generic `withDestructors_alienSubterm`;
* its equations are the current model's **plus the upstream verify equation**
  (`rtheoryV_equations`), and its normalizer is certified for them (`cert`, `faithful`);
* the redex `verify(sign(~0, ~1), pk(~1))` normalizes to `true`, a wrong key stays stuck, and
  the key is matched modulo DH (all by `decide`);
* the current carrier `DH.registry.theory` is **not** faithful to the full upstream theory
  (`registry_not_faithful_full`), which is why the layer is needed.

Nothing here changes `DH.registry`; retargeting the model is a later stage.
-/

namespace TamaleanDHExample.GroundVerify

open TamaleanCore TamaleanCore.Normalization TamaleanDHExample.DH

/-- `verify(sign(m, k), pk(k)) → true`, with `m = ?0`, `k = ?1`. -/
def verifyRule : GRewriteRule protocolSig.toGTermSignature :=
  ⟨.verify, [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func .pk [.metaVar ⟨1⟩]],
    .func .«true» []⟩

/-- The model's ground rules: just the verify equation. -/
def groundRules : GroundRules protocolSig.toGTermSignature where
  rules := [verifyRule]
  rhs_ground := by decide
  heads_nodup := by decide

/-- The base carrier (builtin ⊎ destructors) has the alien-subterm law — generically. -/
theorem rtheory_alienSubterm : rtheory.AlienSubterm :=
  withDestructors_alienSubterm _ _ _ _

/-- The verify rule is foreign to the base carrier, and the base's equations never mention
`verify`.  All four checks by `decide`. -/
theorem groundRules_disjoint : groundRules.DisjointFrom rtheory :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **The model's full theory**: Tamarin's DH group, the model's six destructor equations, and
the verify equation, as one certified rewrite theory modulo AC. -/
def rtheoryV : RTheory protocolSig.toGTermSignature :=
  rtheory.withGround groundRules rtheory_alienSubterm groundRules_disjoint

/-- The upstream equation, as a pattern pair. -/
def verifyEq : protocolSig.GTermPattern × protocolSig.GTermPattern :=
  (.func .verify [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func .pk [.metaVar ⟨1⟩]],
    .func .«true» [])

/-- Its equations: exactly the current model's (Tamarin's DH group and the six destructor
equations) together with the upstream verify equation. -/
theorem rtheoryV_equations :
    rtheoryV.equations =
      TamaleanTheories.DHGroup.eqs Modulo.dhSyms ++ destructors.equations ++ [verifyEq] := by
  rw [rtheoryV, withGround_equations]
  rfl

/-- **The certificate** of the combined constructor, for the base's equations together with
the verify equation. -/
theorem cert :
    NormalizerCert (rtheory.equations ++ groundRules.equations) (groundTop rtheory groundRules) :=
  groundTop_cert rtheory groundRules rtheory_alienSubterm groundRules_disjoint

/-- **Faithfulness**: equal normal forms is equality modulo the full upstream theory. -/
theorem faithful :
    IsNormalizingFor
      (TamaleanTheories.DHGroup.eqs Modulo.dhSyms ++ destructors.equations ++ [verifyEq])
      rtheoryV.rNorm := by
  rw [← rtheoryV_equations]
  exact rtheoryV.rNorm_isNormalizingFor

/-! ## Acceptance by `decide` -/

/-- The redex. -/
def redex : protocolSig.GTerm :=
  .func .verify [.func .sign [.fresh 0, .fresh 1], .func .pk [.fresh 1]]

/-- The redex collapses to `true`. -/
theorem verify_redex : rtheoryV.rNorm redex = .func .«true» [] := by decide

/-- A wrong key stays stuck. -/
theorem verify_wrong_key :
    rtheoryV.rNorm (.func .verify [.func .sign [.fresh 0, .fresh 1], .func .pk [.fresh 2]]) =
      .func .verify [.func .sign [.fresh 0, .fresh 1], .func .pk [.fresh 2]] := by decide

/-- A signature by `~1` does not verify against the *key* `~1` itself (only against `pk(~1)`). -/
example :
    rtheoryV.rNorm (.func .verify [.func .sign [.fresh 0, .fresh 1], .fresh 1]) =
      .func .verify [.func .sign [.fresh 0, .fresh 1], .fresh 1] := by decide

/-- The key is matched modulo DH: `(g^~1)^~2` and `(g^~2)^~1` are the same key. -/
example :
    rtheoryV.rNorm (.func .verify [
        .func .sign [.fresh 0, .func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]],
        .func .pk [.func .exp [.func .exp [.const "g", .fresh 2], .fresh 1]]]) =
      .func .«true» [] := by decide

/-- A redex exposed only by a destructor projection also collapses. -/
example :
    rtheoryV.rNorm (.func .verify [
        .func .extract [.func .sign [.func .sign [.fresh 0, .fresh 1], .fresh 9]],
        .func .pk [.fresh 1]]) = .func .«true» [] := by decide

/-- The layers interact: `exp('g', verify-redex * inv(true)) = 'g'`. -/
example :
    rtheoryV.rNorm (.func .exp [.const "g", .func .mult [redex, .func .inv [.func .«true» []]]]) =
      .const "g" := by decide

/-- Terms without a verify redex normalize as before: the honest shared key. -/
example :
    rtheoryV.rNorm (.func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]) =
      rtheory.rNorm (.func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]) := by decide

/-! ## Why the layer is needed -/

/-- The redex equals `true` modulo the full upstream theory. -/
theorem redex_eq_true : EquationalEq rtheoryV.equations redex (.func .«true» []) := by
  have hmem : verifyEq ∈ rtheoryV.equations := by
    rw [rtheoryV_equations]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact EquationalEq.equation hmem (fun x => .fresh x.val)

/-- **The current carrier is not faithful to the full upstream theory**: it keeps the redex
apart from `true`. -/
theorem registry_not_faithful_full :
    ¬ IsNormalizingFor rtheoryV.equations registry.theory.normTerm := by
  intro h
  have := (h _ _).mp redex_eq_true
  exact absurd this (by decide)

end TamaleanDHExample.GroundVerify
