module

public import Tamalean.Engine.Normalized.Freshness
public import Tamalean.Engine.Syntax.Attacker

/-!
# Standard registries

For an arbitrary registry a rogue protocol rule could itself conclude `KU(senc …)`, so the
classification of the rules that conclude an attacker fact would be false.
`GRuleRegistry.Standard` pins the registry to `defaultAttackerRules ++ protocolRules` with the
protocol rules concluding no attacker facts; `GRuleRegistry.StandardWith` allows the
theory-deconstruction and union-deconstruction rules of a model with an equational builtin.

The producer classification of a standard registry is in `StandardRegistrySound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.StandardRegistry

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A rule after the default attacker in a standard registry: it concludes no attacker
(`KU`/`KD`) fact, and it is constructor-only — a decidable Bool check.  Rule validity
(`GProtocolRule.valid`) does not ask that a protocol rule is constructor-only, as the
specification has no destructors, so the check asks it, and a standard registry is constructor-only
(`GRuleRegistry.StandardWith.constructorOnly`). -/
def protoConcludesNoAttacker (R : GLawfulProtocolRule Sig) : Bool :=
  R.rule.constructorOnly &&
    R.rule.conclusions.all fun fp => match fp with
      | .KU _ => false | .KD _ => false | _ => true

/-- A destructor axiom is well-formed for deconstruction — a decidable Bool check: it has a
**single carrier** (its rhs occurs in exactly one argument) and a **variable rhs**. -/
def axiomDeconWF (ax : GLawfulRewriteRule Sig.toGTermSignature) : Bool :=
  decide ((ax.rule.args.filter (ax.rule.rhs.occursIn ·)).length = 1) &&
    (match ax.rule.rhs with | .metaVar _ => true | _ => false)

/-- A **standard registry over the theory symbols `thys` and the union symbols `unions`**: the
default attacker rules for some rewrite axioms, the theory-deconstruction rules for `thys`
(`AttackerRules.kdTheoryRules`) and the union-deconstruction rules for `unions`
(`AttackerRules.kdUnionRules`), followed by constructor-only rules that conclude no `KU`/`KD`
fact directly (`protoConcludesNoAttacker`), with well-formed destructor axioms.  The `KU` producers are the same for every
`thys` and `unions` (`coerce`/`pub`/`genFresh`/`kuApply`, see `ku_producer_classification`);
the `KD` producers are `irecv`, the destruction rules of the axioms, when `thys ≠ []` the
theory-deconstruction rules, and when `unions ≠ []` the union-deconstruction rules.

`unions` defaults to `[]`: only a model over multiset union has a union symbol.  A statement
about a registry that is `StandardWith thys` is therefore about a registry **without union
deconstruction**, and does not apply to a multiset model, whose registry is
`StandardWith thys unions` for its union symbol.  The producer classification and the
induction over attacker knowledge (`KnowledgeInvariant.knowledge_induction`) are stated for
every `unions`.

Decidable for a concrete registry — `⟨by decide, _, _, _, rfl, by decide, by decide⟩`, or
`by decide` outright. -/
def _root_.Tamalean.Engine.GRuleRegistry.StandardWith (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (thys : List Sig.FunSym) (unions : List Sig.FunSym := []) : Prop :=
  registry.freshPayloadCheck = true ∧
  ∃ (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)),
    registry.rules = defaultAttackerRules Sig axioms thys unions ++ ps ∧
    ps.all protoConcludesNoAttacker = true ∧
    axioms.all axiomDeconWF = true

/-- A **standard** registry: the default attacker rules for some rewrite axioms, **without
theory-deconstruction rules**, followed by protocol rules that conclude no `KU`/`KD` fact
directly, with well-formed destructor axioms.  This is what lets us classify the producers
of an attacker fact (any `KU`-producer is `coerce`/`pub`/`genFresh`/`kuApply`; any
`KD`-producer is `irecv` or a destruction rule of an axiom).

It is `StandardWith registry []`: every free-algebra registry is standard, a registry over an
equational builtin (whose theory symbols generate `kdTheory` rules) is `StandardWith` its
symbols instead: over a theory, `KD x^y` can be *built* by `d_exp`.

The conditions are **decidable** — `by decide` discharges `Standard` for any concrete
registry of the `defaultAttackerRules ++ ps` shape. -/
def _root_.Tamalean.Engine.GRuleRegistry.Standard (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Prop :=
  registry.StandardWith []

end Tamalean.Engine.StandardRegistry
