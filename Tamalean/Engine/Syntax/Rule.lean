module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Spec.Model.Rule

/-!
# Protocol rules

A protocol *rule* is the parameterized description of one step kind: rule
parameters, premises, actions, conclusions, and side conditions, all as
patterns over the protocol's signature (`GProtocolRule`).  A *step* is then an
instantiation of a rule inside a concrete trace (`GStep`, in
`Tamalean.Metatheory.Normalized.Semantics`).  The rule is the single source of truth — the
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

An attacker rule passes the first two checks only.

Validity says nothing of destructors, which the specification does not have: a rule may apply any
function symbol, as in Tamarin.  That a rule applies no destructor is the engine's check
(`GProtocolRule.constructorOnly`, against the destructors the engine infers, `Destructors`), and
that every rule of a *registry* is constructor-only is a property of the registry
(`GRuleRegistry.constructorOnlyB`): the invariants that every term of a trace is destructor-free
and well-formed rest on it.  The attacker the frontend generates has it
(`AttackerRules.defaultAttackerRules_constructorOnly`), and the frontend checks it of every protocol
rule of a model (`GRuleRegistry.rules_constructorOnly_of_default_protocol`); an attacker rule that
applies a destructor symbol, as Tamarin's attacker may, is a lawful rule.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

-- The specification does not decide the equality of side conditions, nor print roles.
deriving instance DecidableEq for GTermCondition
deriving instance Repr for RuleRole

/-- Two side conditions compared, borrowing them. -/
def GTermCondition.beqB {TSig : GTermSignature} : (a b : @& GTermCondition TSig) → Bool
  | .isFresh p, .isFresh q | .isConst p, .isConst q => termBeqB p q
  | _, _ => false

theorem GTermCondition.beqB_iff {TSig : GTermSignature} (a b : GTermCondition TSig) :
    GTermCondition.beqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [GTermCondition.beqB, termBeqB_iff]

-- ============================================================================
-- Side conditions
-- ============================================================================

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine

namespace GTermCondition

variable {TSig : GTermSignature} [Destructors TSig]

@[specialize] def subst {TSig : GTermSignature} (σ : TermMetaId → GTermPattern TSig) :
    GTermCondition TSig → GTermCondition TSig
  | .isFresh t => .isFresh (t.subst σ)
  | .isConst t => .isConst (t.subst σ)

instance (c : GTermCondition TSig) (tv : TermValuation TSig) : Decidable (c.eval tv) :=
  match c with
  | .isFresh t => inferInstanceAs (Decidable (t.eval tv).IsFresh)
  | .isConst t => inferInstanceAs (Decidable (t.eval tv).IsConst)

/-- The condition's pattern applies no destructor symbol (`GTerm.constructorOnly`). -/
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

/-- No destructor symbol occurs in any premise/action/conclusion pattern.

This is the **no-stuck-terms restriction**: destructor symbols (`fst`, `sdec`, …) are applied
only inside rewrite rules, never in messages or facts, so a rule cannot send a "stuck" term like
`fst(x)`.  When every rule of a registry has it (`GRuleRegistry.constructorOnlyB`), every term in
a trace is constructor-built (`DestructorFree.lean`).  It is the engine's check, against the
destructors it infers (`Destructors`); rule validity does not ask it (`valid`).  The frontend
checks it of every protocol rule of a model
(`GRuleRegistry.rules_constructorOnly_of_default_protocol`); attacker rules need not have it,
since Tamarin's attacker applies destructor symbols too. -/
def constructorOnly [Destructors Sig.toGTermSignature] (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all GFact.constructorOnly
    && rule.actions.all GAction.constructorOnly
    && rule.conclusions.all GFact.constructorOnly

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

theorem premisesProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.premisesProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.1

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
  cases fp <;> simp_all [GFact.isK]

def toString (rule : GProtocolRule Sig) : String :=
  let prems := joinSep ", " (rule.premises.map GFact.toString)
  let acts := joinSep ", " (rule.actions.map GAction.toString)
  let concls := joinSep ", " (rule.conclusions.map GFact.toString)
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

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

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

/-- Two rules compared, borrowing them. -/
def GProtocolRule.beqB (a b : @& GProtocolRule Sig) : Bool :=
  a.name == b.name && listBeqB (fun x y => decide (x = y)) a.params b.params &&
    listBeqB GFact.beqB a.premises b.premises && listBeqB GAction.beqB a.actions b.actions &&
    listBeqB GFact.beqB a.conclusions b.conclusions &&
    listBeqB GTermCondition.beqB a.sideConditions b.sideConditions

theorem GProtocolRule.beqB_iff (a b : GProtocolRule Sig) :
    GProtocolRule.beqB a b = true ↔ a = b := by
  cases a; cases b
  simp [GProtocolRule.beqB, listBeqB_iff GFact.beqB_iff, listBeqB_iff GAction.beqB_iff,
    listBeqB_iff GTermCondition.beqB_iff,
    listBeqB_iff (f := fun x y : TermMetaId => decide (x = y)) (by simp), and_assoc]

def GProtocolRule.decEqB (a b : @& GProtocolRule Sig) : Decidable (a = b) :=
  decidable_of_iff _ (GProtocolRule.beqB_iff a b)

@[csimp] theorem instDecidableEqGProtocolRule_eq_decEqB :
    @instDecidableEqGProtocolRule = @GProtocolRule.decEqB := by
  funext Sig a b; exact Subsingleton.elim _ _

/-- Two lawful rules compared, borrowing them. -/
def GLawfulProtocolRule.beqB (a b : @& GLawfulProtocolRule Sig) : Bool :=
  GProtocolRule.beqB a.rule b.rule && decide (a.role = b.role)

theorem GLawfulProtocolRule.beqB_iff (a b : GLawfulProtocolRule Sig) :
    GLawfulProtocolRule.beqB a b = true ↔ a = b := by
  cases a; cases b
  simp only [GLawfulProtocolRule.beqB, Bool.and_eq_true, GProtocolRule.beqB_iff,
    decide_eq_true_eq, GLawfulProtocolRule.mk.injEq]

def GLawfulProtocolRule.decEqB (a b : @& GLawfulProtocolRule Sig) : Decidable (a = b) :=
  decidable_of_iff _ (GLawfulProtocolRule.beqB_iff a b)

@[csimp] theorem instDecidableEqGLawfulProtocolRule_eq_decEqB :
    @instDecidableEqGLawfulProtocolRule = @GLawfulProtocolRule.decEqB := by
  funext Sig a b; exact Subsingleton.elim _ _

end Tamalean.Engine.Refutation.Checker
