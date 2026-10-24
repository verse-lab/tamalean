import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Syntax.Attacker

/-!
# Standard registries

For an arbitrary registry a rogue protocol rule could itself conclude `KU(senc …)`, so the
classification of the rules that conclude an attacker fact would be false.
`GRuleRegistry.Standard` pins the registry to `defaultAttackerRules ++ protocolRules` with the
protocol rules concluding no attacker facts; `GRuleRegistry.StandardWith` allows the
theory-deconstruction and union-deconstruction rules of a model with an equational builtin.

The producer classification of a standard registry is in `StandardRegistrySound.lean`.
-/

namespace Tamalean.Core.DerivedSources

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- A rule after the default attacker in a standard registry: it concludes no attacker
(`KU`/`KD`) fact, and it is constructor-only — a decidable Bool check.  A protocol rule is
constructor-only by its validity (`GProtocolRule.valid`); an attacker rule need not be, so the
check asks it, and a standard registry is constructor-only (`GRuleRegistry.StandardWith.constructorOnly`). -/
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
the `KD` producers are `irecv`, the destruction rules of the axioms
(`kd_producer_classification_with`), when `thys ≠ []` the theory-deconstruction rules, and
when `unions ≠ []` the union-deconstruction rules.

`unions` defaults to `[]`: only a model over multiset union has a union symbol.  A statement
about a registry that is `StandardWith thys` is therefore about a registry **without union
deconstruction**, and does not apply to a multiset model, whose registry is
`StandardWith thys unions` for its union symbol.  The producer classifications and the
induction over attacker knowledge (`KnowledgeInvariant.knowledge_induction`) are stated for
every `unions`.  The source theorems built on them are not: each would need its own argument at
a union deconstruction, which concludes `KD` of a part of its premise.

Decidable for a concrete registry — `⟨by decide, _, _, _, rfl, by decide, by decide⟩`, or
`by decide` outright. -/
def _root_.Tamalean.Core.GRuleRegistry.StandardWith (registry : GRuleRegistry Sig)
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
symbols instead.  The anchoring, keyed-extraction and derived-source layers — which read
every `KD` fact as a deconstruction of an output — are stated for `Standard` registries:
over a theory, `KD x^y` can be *built* by `d_exp`, and those layers' conclusions are false.

The conditions are **decidable** — `by decide` discharges `Standard` for any concrete
registry of the `defaultAttackerRules ++ ps` shape. -/
def _root_.Tamalean.Core.GRuleRegistry.Standard (registry : GRuleRegistry Sig) : Prop :=
  registry.StandardWith []

end Tamalean.Core.DerivedSources
