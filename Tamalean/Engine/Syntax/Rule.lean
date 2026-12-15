module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Spec.Model.Rule

/-!
# Protocol rules

A protocol *rule* is the parameterized description of one step kind: rule
parameters, premises, actions, conclusions, and side conditions, all as
patterns over the protocol's signature (`GProtocolRule`).  A *step* is then an
instantiation of a rule inside a concrete trace (`GStep`, in
`Tamalean.Core.Normalized.Semantics`).  The rule is the single source of truth — the
forward semantics, the backward-search sources, and their completeness lemmas
are all derived from it (plan Steps 1e and 3).

A protocol author declares one `GLawfulProtocolRule` per rule (containing only
the rule data; validity is checked by `rfl`) and lists the rules in a
`GRuleRegistry` (`Registry.lean`).  The registry *is* the protocol.

Validity is a decidable check `GProtocolRule.valid` combining:

* `wellScoped` — every meta variable used by the rule is a declared rule
  parameter;
* `wellFormed` — all fact/action/function symbols are applied at their
  declared arities;
* `constructorOnly` — protocol rules apply no destructor symbol, in any pattern;
* `premisesProtocolOnly` — protocol rules consume only `In`, `Fr` and protocol facts;
* `conclusionsProtocolOnly` — protocol rules produce only `Out` and protocol
  facts (`In`/`Fr`/`KD`/`KU`/`K` are framework-managed, which is what makes
  guarantees like "only the built-in `fr` rule produces freshness" provable
  generically);
* `actionsProtocolOnly` — protocol rules emit only protocol actions
  (`Fresh`/`K`/`KU` labels belong to built-in rules);
* `sidesOnVariables` — every side condition of a protocol rule is a sort condition on a
  variable (`isFresh ?x`, `isConst ?x`), as in Tamarin, where a sort belongs to a variable
  (`~x`, `$x`) and no side condition is on a term.

An attacker rule passes the first two checks only.  That every rule of a *registry* is
constructor-only is a property of the registry (`GRuleRegistry.constructorOnlyB`), not of rule
validity: the invariants that every term of a trace is destructor-free and well-formed rest on it,
and the attacker the frontend generates has it (`AttackerRules.defaultAttackerRules_constructorOnly`),
but an attacker rule that applies a destructor symbol, as Tamarin's attacker may, is a lawful rule.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Core

-- The specification does not decide the equality of side conditions, nor print roles.
deriving instance DecidableEq for GTermCondition
deriving instance Repr for RuleRole

-- ============================================================================
-- Side conditions
-- ============================================================================

end Tamalean.Core

namespace Tamalean.Spec

open Tamalean.Core

namespace GTermCondition

variable {TSig : GTermSignature}

def subst {TSig : GTermSignature} (σ : TermMetaId → GTermPattern TSig) :
    GTermCondition TSig → GTermCondition TSig
  | .isFresh t => .isFresh (t.subst σ)
  | .isConst t => .isConst (t.subst σ)

instance (c : GTermCondition TSig) (tv : TermValuation TSig) : Decidable (c.eval tv) :=
  match c with
  | .isFresh t => inferInstanceAs (Decidable (t.eval tv).IsFresh)
  | .isConst t => inferInstanceAs (Decidable (t.eval tv).IsConst)

/-- The condition's pattern applies no destructor symbol (`GTermPattern.constructorOnly`). -/
def constructorOnly : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.constructorOnly

def toString : GTermCondition TSig → String
  | .isFresh t => s!"isFresh({t})"
  | .isConst t => s!"isConst({t})"

instance : ToString (GTermCondition TSig) := ⟨toString⟩

end GTermCondition

-- ============================================================================
-- Rules
-- ============================================================================

namespace GProtocolRule

variable {Sig : GProtocolSignature}

theorem wellScoped_of_valid {step : GProtocolRule Sig} {role : RuleRole}
    (h : step.valid role = true) : step.wellScoped = true := by
  cases role <;> simp only [valid, Bool.and_eq_true] at h
  · exact h.1.1
  · exact h.1.1

theorem wellFormed_of_valid {step : GProtocolRule Sig} {role : RuleRole}
    (h : step.valid role = true) : step.wellFormed = true := by
  cases role <;> simp only [valid, Bool.and_eq_true] at h
  · exact h.1.2
  · exact h.1.2

/-- A valid *protocol* rule is constructor-only.  An attacker rule need not be. -/
theorem constructorOnly_of_valid_protocol {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.constructorOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.1.1

theorem premisesProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.premisesProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.1.2

theorem conclusionsProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.conclusionsProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.2

theorem actionsProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.actionsProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.2

/-- A valid *protocol* rule has side conditions on variables only.  An attacker rule need not. -/
theorem sidesOnVariables_of_valid_protocol {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.sidesOnVariables = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.2

/-- **The rule concludes no `K`**, the textbook attacker's knowledge fact (`GFact.K`).  Every rule
of a registry below the textbook attacker has it (`GRuleRegistry.noKB`): a protocol rule by
validity (`noKB_of_valid_protocol`), a rule of the split attacker by its shape. -/
def noKB (rule : GProtocolRule Sig) : Bool :=
  rule.conclusions.all fun fp => !fp.isK

/-- A valid *protocol* rule concludes no `K`: it concludes only `Out` and protocol facts
(`conclusionsProtocolOnly`). -/
theorem noKB_of_valid_protocol {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.noKB = true := by
  have hC := conclusionsProtocolOnly_of_valid h
  simp only [conclusionsProtocolOnly, noKB, List.all_eq_true] at hC ⊢
  intro fp hfp
  have := hC fp hfp
  cases fp <;> simp_all [GFactPattern.isK]

def toString (rule : GProtocolRule Sig) : String :=
  let prems := joinSep ", " (rule.premises.map GFactPattern.toString)
  let acts := joinSep ", " (rule.actions.map GActionPattern.toString)
  let concls := joinSep ", " (rule.conclusions.map GFactPattern.toString)
  s!"{rule.name}: [{prems}] --[{acts}]-> [{concls}]"

instance : ToString (GProtocolRule Sig) := ⟨toString⟩

end GProtocolRule

-- ============================================================================
-- Lawful protocol rules
-- ============================================================================

namespace GLawfulProtocolRule

variable {Sig : GProtocolSignature}

def name (lawfulRule : GLawfulProtocolRule Sig) : String :=
  lawfulRule.rule.name

end GLawfulProtocolRule

end Tamalean.Spec

/-! Decidable equality of rules and lawful rules.  These two instances sit in namespace
`Refutation.Checker`, where the constraint language first needed them, so they keep their names. -/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/- `GLawfulProtocolRule` contains a proof field, so its computational equality
is equality of the underlying rule and role; proof irrelevance closes validity. -/
instance : DecidableEq (GProtocolRule Sig) := fun a b =>
  if h : a.name = b.name ∧
      a.params = b.params ∧
      a.premises = b.premises ∧
      a.actions = b.actions ∧
      a.conclusions = b.conclusions ∧
      a.sideConditions = b.sideConditions then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro hab; subst b; exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

instance : DecidableEq (GLawfulProtocolRule Sig) := fun a b =>
  if h : a.rule = b.rule ∧ a.role = b.role then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro hab; subst b; exact h ⟨rfl, rfl⟩)

end Tamalean.Core.Refutation.Checker
