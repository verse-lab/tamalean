import TamaleanCore.Theory

/-!
# Protocol rules and the registry

A protocol *rule* is the parameterized description of one step kind: rule
parameters, premises, actions, conclusions, and side conditions, all as
patterns over the protocol's signature (`GProtocolRule`).  A *step* is then an
instantiation of a rule inside a concrete trace (`GStep`, in
`TamaleanCore.Semantics`).  The rule is the single source of truth — the
forward semantics, the backward-search sources, and their completeness lemmas
are all derived from it (plan Steps 1e and 3).

A protocol author declares one `GLawfulProtocolRule` per rule (containing only
the rule data; validity is checked by `rfl`) and lists the rules in a
`GRuleRegistry`.  The registry *is* the protocol.

Validity is a decidable check `GProtocolRule.valid` combining:

* `wellScoped` — every meta variable used by the rule is a declared rule
  parameter;
* `wellFormed` — all fact/action/function symbols are applied at their
  declared arities;
* `conclusionsProtocolOnly` — protocol rules produce only `Out` and protocol
  facts (`In`/`Fr`/`KD`/`KU` are framework-managed, which is what makes
  guarantees like "only the built-in `fr` rule produces freshness" provable
  generically);
* `actionsProtocolOnly` — protocol rules emit only protocol actions
  (`Fresh`/`K`/`KU` labels belong to built-in rules).
-/

namespace TamaleanCore

-- ============================================================================
-- Side conditions
-- ============================================================================

/-- Structured side conditions on rule parameters, such as a freshness
requirement or the circumstance that a parameter is a constant. These
conditions appear in a classical Tamarin file as variable
modifiers (~ or !). -/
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

/-- Theory-aware side-condition evaluation.  The condition is checked on the
same normalized term that can enter a trace or state. -/
def evalT {Sig : GProtocolSignature} (T : GTheory Sig)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) : Prop :=
  match c with
  | .isFresh t => (T.normTerm (t.eval tv)).IsFresh
  | .isConst t => (T.normTerm (t.eval tv)).IsConst

instance (c : GTermCondition TSig) (tv : TermValuation TSig) : Decidable (c.eval tv) :=
  match c with
  | .isFresh t => inferInstanceAs (Decidable (t.eval tv).IsFresh)
  | .isConst t => inferInstanceAs (Decidable (t.eval tv).IsConst)

instance {Sig : GProtocolSignature} (T : GTheory Sig)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) :
    Decidable (c.evalT T tv) := by
  cases c <;> simp only [evalT] <;> infer_instance

def metas : GTermCondition TSig → List TermMetaId
  | .isFresh t | .isConst t => t.metas

def subst (σ : TermMetaId → GTermPattern TSig) : GTermCondition TSig → GTermCondition TSig
  | .isFresh t => .isFresh (t.subst σ)
  | .isConst t => .isConst (t.subst σ)

def wellFormed : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.wellFormed

/-- The condition only depends on the valuation's values at its metas. -/
lemma eval_congr {tv₁ tv₂ : TermValuation TSig} (c : GTermCondition TSig)
    (h : ∀ id ∈ c.metas, tv₁ id = tv₂ id) : c.eval tv₁ ↔ c.eval tv₂ := by
  cases c with
  | isFresh t => rw [eval, eval, GTermPattern.eval_congr t h]
  | isConst t => rw [eval, eval, GTermPattern.eval_congr t h]

lemma evalT_congr {Sig : GProtocolSignature} (T : GTheory Sig)
    {tv₁ tv₂ : Sig.TermValuation} (c : GTermCondition Sig.toGTermSignature)
    (h : ∀ id ∈ c.metas, tv₁ id = tv₂ id) : c.evalT T tv₁ ↔ c.evalT T tv₂ := by
  cases c with
  | isFresh t => rw [evalT, evalT, GTermPattern.eval_congr t h]
  | isConst t => rw [evalT, evalT, GTermPattern.eval_congr t h]

lemma evalT_subst {Sig : GProtocolSignature} (T : GTheory Sig)
    (σ : TermMetaId → Sig.GTermPattern)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) :
    (c.subst σ).evalT T tv ↔ c.evalT T (fun id => (σ id).eval tv) := by
  cases c <;> simp [subst, evalT, GTermPattern.eval_subst]

lemma evalT_iff_eval_of_syntacticMatching {Sig : GProtocolSignature}
    (T : GTheory Sig) (h : T.syntacticMatching = true)
    (c : GTermCondition Sig.toGTermSignature) (tv : Sig.TermValuation) :
    c.evalT T tv ↔ c.eval tv := by
  cases c <;>
    simp [evalT, eval, T.normTerm_eq_self_of_syntacticMatching h]

lemma eval_subst (σ : TermMetaId → GTermPattern TSig) (c : GTermCondition TSig)
    (tv : TermValuation TSig) :
    (c.subst σ).eval tv ↔ c.eval (fun id => (σ id).eval tv) := by
  cases c <;> rw [subst, eval, eval, GTermPattern.eval_subst]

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
by the intruder's `isend`, and `KD`/`KU` are intruder-internal. -/
def premisesProtocolOnly (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all fun fp =>
    match fp with
    | .In _ | .Fr _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules produce only `Out` and protocol facts.  `In`, `Fr`, `KD`,
`KU` are produced exclusively by built-in rules. -/
def conclusionsProtocolOnly (rule : GProtocolRule Sig) : Bool :=
  rule.conclusions.all fun fp =>
    match fp with
    | .Out _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules emit only protocol actions.  `Fresh`, `K`, `KU` labels are
emitted exclusively by built-in rules. -/
def actionsProtocolOnly (rule : GProtocolRule Sig) : Bool :=
  rule.actions.all fun ap =>
    match ap with
    | .ProtoAction _ _ => true
    | _ => false

/-- No destructor symbol occurs in any premise/action/conclusion pattern.

This is the **stage-1 no-stuck-terms restriction**: destructor symbols
(`fst`, `sdec`, …) exist only inside rewrite rules, never in messages or
facts, so a protocol cannot send a "stuck" term like `fst(x)`.  Under this
restriction every term in a trace is constructor-built, and the free term
algebra coincides with the equational (subterm-convergent) semantics.  See
`GTermSignature.isDestructor`. -/
def constructorOnly (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all GFactPattern.constructorOnly
    && rule.actions.all GActionPattern.constructorOnly
    && rule.conclusions.all GFactPattern.constructorOnly

/-- Combined validity check a step must pass (by `rfl`), depending on its
role.  Scoping, arities, and the no-stuck-terms restriction
(`constructorOnly`) apply to *every* step; the protocol-only discipline on
premises/conclusions/actions is skipped for attacker rules. -/
def valid (step : GProtocolRule Sig) (role : RuleRole) : Bool :=
  step.wellScoped
    && step.wellFormed
    && step.constructorOnly
    && match role with
       | .attacker => true
       | .protocol =>
         step.premisesProtocolOnly
           && step.conclusionsProtocolOnly
           && step.actionsProtocolOnly

lemma wellScoped_of_valid {step : GProtocolRule Sig} {role : RuleRole}
    (h : step.valid role = true) : step.wellScoped = true := by
  cases role <;> simp [valid, Bool.and_eq_true] at h
  · exact h.1.1.1
  · exact h.1.1

lemma wellFormed_of_valid {step : GProtocolRule Sig} {role : RuleRole}
    (h : step.valid role = true) : step.wellFormed = true := by
  cases role <;> simp [valid, Bool.and_eq_true] at h
  · exact h.1.1.2
  · exact h.1.2

lemma constructorOnly_of_valid {step : GProtocolRule Sig} {role : RuleRole}
    (h : step.valid role = true) : step.constructorOnly = true := by
  cases role <;> simp [valid, Bool.and_eq_true] at h
  · exact h.1.2
  · exact h.2

lemma premisesProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.premisesProtocolOnly = true := by
  simp [valid, Bool.and_eq_true] at h
  exact h.2.1.1

lemma conclusionsProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.conclusionsProtocolOnly = true := by
  simp [valid, Bool.and_eq_true] at h
  exact h.2.1.2

lemma actionsProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.actionsProtocolOnly = true := by
  simp [valid, Bool.and_eq_true] at h
  exact h.2.2

def toString (rule : GProtocolRule Sig) : String :=
  let prems := String.intercalate ", " (rule.premises.map GFactPattern.toString)
  let acts := String.intercalate ", " (rule.actions.map GActionPattern.toString)
  let concls := String.intercalate ", " (rule.conclusions.map GFactPattern.toString)
  s!"{rule.name}: [{prems}] --[{acts}]-> [{concls}]"

instance : ToString (GProtocolRule Sig) := ⟨toString⟩

end GProtocolRule

-- ============================================================================
-- Lawful protocol rules and the registry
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

/-- The protocol author supplies this registry explicitly: the value-level list
of rules that constitute the protocol, typically the framework's
`defaultAttackerRules` prepended to the protocol-specific rules.  The forward
semantics and the backward-search lookups are both derived from it. -/
structure GRuleRegistry (Sig : GProtocolSignature) where
  rules : List (GLawfulProtocolRule Sig)
  /-- The equational theory used by the forward semantics.  The identity
  carrier is a default, so existing free-algebra registries remain
  definitionally unchanged. -/
  theory : GTheory Sig := GTheory.free Sig

namespace GRuleRegistry

variable {Sig : GProtocolSignature}

def names (registry : GRuleRegistry Sig) : List String :=
  registry.rules.map (·.name)

/-- Every registered rule passes its role's validity check — by construction,
since each `GLawfulProtocolRule` carries the proof. -/
lemma rules_valid (registry : GRuleRegistry Sig) :
    ∀ lawfulRule ∈ registry.rules, lawfulRule.rule.valid lawfulRule.role = true :=
  fun lawfulRule _ => lawfulRule.valid

end GRuleRegistry

end TamaleanCore
