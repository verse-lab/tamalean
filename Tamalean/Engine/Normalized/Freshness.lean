module

import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Normalized.Linearity
public import Tamalean.Engine.Normalized.Carrier

/-!
# Freshness: the registry checks

The decidable checks of a registry's freshness discipline: `GRuleRegistry.frFromFreshB` (a registry
concludes `Fr` facts and logs the built-in `Fresh` action only by copies of the `fr` rule, with
`GProtocolRule.isFrShapeB`), the property `GRuleRegistry.frFromFresh` it decides, and
`GRuleRegistry.freshPayloadCheck` (every `Fr(p)` conclusion carries `isFresh(p)`).  That the check
decides the property (`frFromFresh_of_B`) is proved here, since the registry's evidence takes it
(`RegistryEvidence.ofChecks`); the other proofs about these definitions are in
`FreshnessSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A registry concludes `Fr` facts and logs the built-in `Fresh` action only by copies of
the `fr` rule `[] --[Fresh(~x)]-> [Fr(~x)]`: a rule that concludes `Fr p` or logs `Fresh p`
has no premises, the sole action `Fresh p`, the sole conclusion `Fr p`, and the side condition
`isFresh p`.

The conjuncts do different work.  The sole action and the sole conclusion are what the
equivalence of the label reading of freshness with Tamarin's DG4 uses
(`GRuleRegistry.freshUnique_iff_freshInstanceUnique`): together they make a step conclude
`Fr t` exactly when its label contains `Fresh t`
(`GStep.Fr_mem_conclusion_iff_Fresh_mem_label`).  The sole conclusion also makes such a step
produce `Fr t` once (`GStep.linProduces_Fr_eq_one`).  `premises = []` is what makes
`GDetailedTrace.FreshInstanceUnique` Tamarin's DG4, which is about the nodes of the Fresh rule,
a rule with no premises: with it, the steps concluding `Fr` are instances of that rule.
`isFresh p` is the sort of Tamarin's `~x`.

Vacuous for protocol rules: they can neither conclude `Fr` (`conclusionsProtocolOnly`, Tamarin's
well-formedness check 3 in `lib/theory/src/Theory/Tools/Wellformedness.hs`) nor log a built-in
action (`actionsProtocolOnly`).  Attacker-role rules skip both checks, so on them this is a real
condition: `fr` passes it, and every registry built the standard way does
(`GRuleRegistry.frFromFresh_of_default`). -/
def GRuleRegistry.frFromFresh (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.Fr p ∈ lr.rule.conclusions ∨ GActionPattern.Fresh p ∈ lr.rule.actions →
      lr.rule.premises = [] ∧ lr.rule.actions = [GActionPattern.Fresh p] ∧
        lr.rule.conclusions = [GFactPattern.Fr p] ∧
          GTermCondition.isFresh p ∈ lr.rule.sideConditions

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The shape `frFromFresh` requires of a rule concluding `Fr p` or logging `Fresh p`. -/
def GProtocolRule.isFrShapeB (rule : GProtocolRule Sig) (p : Sig.GTermPattern) : Bool :=
  rule.premises.isEmpty && decide (rule.actions = [GActionPattern.Fresh p]) &&
    decide (rule.conclusions = [GFactPattern.Fr p]) &&
      decide (GTermCondition.isFresh p ∈ rule.sideConditions)

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Decidable form of `frFromFresh`, checkable by `decide` on a concrete
registry (vacuous on protocol rules, holds for the attacker rules). -/
@[nospecialize]
def GRuleRegistry.frFromFreshB (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p => lr.rule.isFrShapeB p
      | _ => true) &&
    (lr.rule.actions.all fun ap =>
      match ap with
      | .Fresh p => lr.rule.isFrShapeB p
      | _ => true)

/-- The check decides the discipline. -/
theorem GRuleRegistry.frFromFresh_of_B {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : registry.frFromFreshB = true) : registry.frFromFresh := by
  intro lr hlr p hp
  have h1 := (List.all_eq_true.mp h) lr hlr
  simp only [Bool.and_eq_true] at h1
  have h2 : lr.rule.isFrShapeB p = true := by
    rcases hp with hp | hp
    · exact (List.all_eq_true.mp h1.1) (GFactPattern.Fr p) hp
    · exact (List.all_eq_true.mp h1.2) (GActionPattern.Fresh p) hp
  simp only [GProtocolRule.isFrShapeB, Bool.and_eq_true, List.isEmpty_iff,
    decide_eq_true_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

/-! ## Fresh payloads -/

/-- Check that every `Fr(p)` conclusion carries the side condition
`isFresh(p)`.  This is what turns a reachable freshness resource into a
structurally fresh ground term; it is intentionally separate from
`frFromFreshB`, which (with `FreshUnique`) supplies uniqueness of the resource. -/
def GRuleRegistry.freshPayloadCheck (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p => decide (GTermCondition.isFresh p ∈ lr.rule.sideConditions)
      | _ => true

end Tamalean.Engine
