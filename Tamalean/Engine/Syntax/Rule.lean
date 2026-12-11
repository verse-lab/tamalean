module

public import Tamalean.Engine.Syntax.Pattern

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

namespace Tamalean.Core

-- ============================================================================
-- Side conditions
-- ============================================================================

/-- Structured side conditions on rule parameters: that a parameter is a fresh name
(`isFresh`) or a public name (`isConst`). In a Tamarin file they are the sorts of
variables, `~x` and `$x`. -/
inductive GTermCondition (TSig : GTermSignature) where
  | isFresh : GTermPattern TSig → GTermCondition TSig
  | isConst : GTermPattern TSig → GTermCondition TSig
  deriving DecidableEq

namespace GTermCondition

variable {TSig : GTermSignature}

def eval (c : GTermCondition TSig) (tv : TermValuation TSig) : Prop :=
  match c with
  | .isFresh t => (t.eval tv).IsFresh
  | .isConst t => (t.eval tv).IsConst

instance (c : GTermCondition TSig) (tv : TermValuation TSig) : Decidable (c.eval tv) :=
  match c with
  | .isFresh t => inferInstanceAs (Decidable (t.eval tv).IsFresh)
  | .isConst t => inferInstanceAs (Decidable (t.eval tv).IsConst)

def metas : GTermCondition TSig → List TermMetaId
  | .isFresh t | .isConst t => t.metas

def subst (σ : TermMetaId → GTermPattern TSig) : GTermCondition TSig → GTermCondition TSig
  | .isFresh t => .isFresh (t.subst σ)
  | .isConst t => .isConst (t.subst σ)

def wellFormed : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.wellFormed

/-- The condition's pattern applies no destructor symbol (`GTermPattern.constructorOnly`). -/
def constructorOnly : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.constructorOnly

/-- The condition is a sort condition on a variable: `isFresh ?x` or `isConst ?x`, Tamarin's
`~x` and `$x`. -/
def onVariable : GTermCondition TSig → Bool
  | .isFresh (.metaVar _) | .isConst (.metaVar _) => true
  | _ => false

def toString : GTermCondition TSig → String
  | .isFresh t => s!"isFresh({t})"
  | .isConst t => s!"isConst({t})"

instance : ToString (GTermCondition TSig) := ⟨toString⟩

end GTermCondition

-- ============================================================================
-- Rules
-- ============================================================================

/-- The parameterized description of one protocol rule.

Meta variables occurring in `premises`, `actions`, `conclusions`, and
`sideConditions` are the rule's local parameters and must be listed in
`params`.  The order of `params` determines the numbering of fresh
source-local metas during backward-source derivation. -/
structure GProtocolRule (Sig : GProtocolSignature) where
  name : String
  /-- Rule parameters (local variables of the rule), e.g. `I`, `sid`, `R`,
      `psk`, `n` for `i1Send`. -/
  params : List TermMetaId
  premises : List (GFactPattern Sig)
  actions : List (GActionPattern Sig)
  conclusions : List (GFactPattern Sig)
  sideConditions : List (GTermCondition Sig.toGTermSignature) := []
  deriving DecidableEq

/-- The role of a rule determines which validity checks it must pass.

Protocol rules are subject to the full discipline.  Attacker/built-in rules
(freshness generation, the Dolev-Yao intruder, and the generated
construction/destruction rules) legitimately consume/produce
`In`/`Fr`/`KD`/`KU` facts and emit `Fresh`/`K`/`KU` labels, so the
protocol-only checks are skipped for them. -/
inductive RuleRole
  | protocol
  | attacker
  deriving DecidableEq, Repr

namespace GProtocolRule

variable {Sig : GProtocolSignature}

/-- All meta variables used anywhere in the rule. -/
def metas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.premises.flatMap GFactPattern.metas
    ++ rule.actions.flatMap GActionPattern.metas
    ++ rule.conclusions.flatMap GFactPattern.metas
    ++ rule.sideConditions.flatMap GTermCondition.metas

/-- Every meta variable used by the rule is a declared rule parameter. -/
def wellScoped (rule : GProtocolRule Sig) : Bool :=
  rule.metas.all (rule.params.contains ·)

/-- All symbols are applied at their declared arities. -/
def wellFormed (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all GFactPattern.wellFormed
    && rule.actions.all GActionPattern.wellFormed
    && rule.conclusions.all GFactPattern.wellFormed
    && rule.sideConditions.all GTermCondition.wellFormed

/-- Protocol rules consume only `In`, `Fr`, and protocol facts.  `Fr` premises
are the freshness resource (Tamarin's `Fr(~n)`); `Out` is consumed exclusively
by the intruder's `isend`, `KD`/`KU` are intruder-internal, and `K` is the textbook attacker's
(`GFact.K`). -/
def premisesProtocolOnly (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all fun fp =>
    match fp with
    | .In _ | .Fr _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules produce only `Out` and protocol facts.  `In`, `Fr`, `KD`,
`KU` are produced exclusively by built-in rules, and `K` only by the textbook attacker's rules
(`noKB`). -/
def conclusionsProtocolOnly (rule : GProtocolRule Sig) : Bool :=
  rule.conclusions.all fun fp =>
    match fp with
    | .Out _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules emit only protocol actions.  The built-in `Fresh`, `K`, `KU` labels are
emitted exclusively by built-in rules (a model's own action named `Fresh` is a protocol
action). -/
def actionsProtocolOnly (rule : GProtocolRule Sig) : Bool :=
  rule.actions.all fun ap =>
    match ap with
    | .ProtoAction _ _ => true
    | _ => false

/-- No destructor symbol occurs in any premise/action/conclusion pattern.

This is the **no-stuck-terms restriction**: destructor symbols (`fst`, `sdec`, …) are applied
only inside rewrite rules, never in messages or facts, so a rule cannot send a "stuck" term like
`fst(x)`.  When every rule of a registry has it (`GRuleRegistry.constructorOnlyB`), every term in
a trace is constructor-built (`DestructorFree.lean`).  Protocol rules must have it (`valid`);
attacker rules need not, since Tamarin's attacker applies destructor symbols too.  See
`GTermSignature.isDestructor`. -/
def constructorOnly (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all GFactPattern.constructorOnly
    && rule.actions.all GActionPattern.constructorOnly
    && rule.conclusions.all GFactPattern.constructorOnly

/-- Every side condition is a sort condition on a variable (`GTermCondition.onVariable`): the
rule says that a variable is fresh or public, and nothing of a term.  Tamarin has no other side
conditions: a sort belongs to a variable (`~x`, `$x`), and the frontend writes one condition per
sorted variable.  Protocol rules must have it (`valid`); then every registry the frontend builds
has it (`GRuleRegistry.sidesOnVariablesB`, `KnowledgeInvariant.ProtocolSplit.sidesOnVariablesB`),
since the default attacker's rules do too. -/
def sidesOnVariables (rule : GProtocolRule Sig) : Bool :=
  rule.sideConditions.all GTermCondition.onVariable

/-- Combined validity check a step must pass (by `rfl`), depending on its
role.  Scoping and arities apply to *every* step; the no-stuck-terms restriction
(`constructorOnly`), the protocol-only discipline on premises/conclusions/actions and side
conditions that are sort conditions on variables (`sidesOnVariables`) apply to protocol rules,
and are skipped for attacker rules.  Whether every rule of a registry is constructor-only is the
registry's check (`GRuleRegistry.constructorOnlyB`). -/
def valid (step : GProtocolRule Sig) (role : RuleRole) : Bool :=
  step.wellScoped
    && step.wellFormed
    && match role with
       | .attacker => true
       | .protocol =>
         step.constructorOnly
           && step.premisesProtocolOnly
           && step.conclusionsProtocolOnly
           && step.actionsProtocolOnly
           && step.sidesOnVariables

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

/-- A protocol rule that passes the validity check for its role.

The protocol author declares one of these per rule, e.g.
`def i1Send : GLawfulProtocolRule Sig where rule := …`; the role defaults to
`.protocol` and the validity proof is discharged by the default `rfl` at
declaration time.  All backward-search data and lemmas are derived from the
rule data by the framework (plan Step 3) — users never implement source
builders or completeness proofs by hand. -/
structure GLawfulProtocolRule (Sig : GProtocolSignature) where
  rule : GProtocolRule Sig
  role : RuleRole := .protocol
  valid : rule.valid role = true := by rfl

namespace GLawfulProtocolRule

variable {Sig : GProtocolSignature}

def name (lawfulRule : GLawfulProtocolRule Sig) : String :=
  lawfulRule.rule.name

end GLawfulProtocolRule

end Tamalean.Core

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
