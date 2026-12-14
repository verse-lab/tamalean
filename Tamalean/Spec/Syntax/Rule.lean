module

public import Tamalean.Spec.Syntax.Pattern

/-!
# Rules and their validity

Side conditions (`GTermCondition`), rules (`GProtocolRule`), the validity of a rule for its role
(`GProtocolRule.valid`) and rules with their role and validity (`GLawfulProtocolRule`).
-/

@[expose] public section

namespace Tamalean.Core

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

def metas : GTermCondition TSig → List TermMetaId
  | .isFresh t | .isConst t => t.metas

def subst (σ : TermMetaId → GTermPattern TSig) : GTermCondition TSig → GTermCondition TSig
  | .isFresh t => .isFresh (t.subst σ)
  | .isConst t => .isConst (t.subst σ)

def wellFormed : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.wellFormed

/-- The condition is a sort condition on a variable: `isFresh ?x` or `isConst ?x`, Tamarin's
`~x` and `$x`. -/
def onVariable : GTermCondition TSig → Bool
  | .isFresh (.metaVar _) | .isConst (.metaVar _) => true
  | _ => false

end GTermCondition

/-- The parameterized description of one protocol rule.

Meta variables occurring in `premises`, `actions`, `conclusions`, and
`sideConditions` are the rule's local parameters and must be listed in
`params`.  The order of `params` determines the numbering of fresh
source-local metas during backward-source derivation. -/
structure GProtocolRule (Sig : GProtocolSignature) (Kn : Knowledge) where
  name : String
  /-- Rule parameters (local variables of the rule), e.g. `I`, `sid`, `R`,
      `psk`, `n` for `i1Send`. -/
  params : List TermMetaId
  premises : List (GFactPattern Sig Kn)
  actions : List (GActionPattern Sig Kn)
  conclusions : List (GFactPattern Sig Kn)
  sideConditions : List (GTermCondition Sig.toGTermSignature) := []
  deriving DecidableEq

/-- The role of a rule determines which validity checks it must pass.

Protocol rules are subject to the full discipline.  Attacker/built-in rules
(freshness generation, the attacker's rules) legitimately consume/produce
`In`/`Fr` and knowledge facts and emit `Fresh` and knowledge actions, so the
protocol-only checks are skipped for them.  Protocol rules name no knowledge at all: their layer
has none (`Knowledge.protocol`). -/
inductive RuleRole
  | protocol
  | attacker
  deriving DecidableEq, Repr

namespace GProtocolRule

variable {Sig : GProtocolSignature} {Kn : Knowledge}

/-- All meta variables used anywhere in the rule. -/
def metas (rule : GProtocolRule Sig Kn) : List TermMetaId :=
  rule.premises.flatMap GFact.metas
    ++ rule.actions.flatMap GAction.metas
    ++ rule.conclusions.flatMap GFact.metas
    ++ rule.sideConditions.flatMap GTermCondition.metas

/-- Every meta variable used by the rule is a declared rule parameter. -/
def wellScoped (rule : GProtocolRule Sig Kn) : Bool :=
  rule.metas.all (rule.params.contains ·)

/-- All symbols are applied at their declared arities. -/
def wellFormed (rule : GProtocolRule Sig Kn) : Bool :=
  rule.premises.all GFact.wellFormed
    && rule.actions.all GAction.wellFormed
    && rule.conclusions.all GFact.wellFormed
    && rule.sideConditions.all GTermCondition.wellFormed

/-- Protocol rules consume only `In`, `Fr`, and protocol facts.  `Fr` premises
are the freshness resource (Tamarin's `Fr(~n)`); `Out` is consumed exclusively
by the attacker.  (A protocol rule has no knowledge facts to consume: `Knowledge.protocol`.) -/
def premisesProtocolOnly (rule : GProtocolRule Sig Kn) : Bool :=
  rule.premises.all fun fp =>
    match fp with
    | .In _ | .Fr _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules produce only `Out` and protocol facts.  `In` and `Fr` are produced exclusively
by built-in rules.  (A protocol rule has no knowledge facts to produce: `Knowledge.protocol`.) -/
def conclusionsProtocolOnly (rule : GProtocolRule Sig Kn) : Bool :=
  rule.conclusions.all fun fp =>
    match fp with
    | .Out _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules emit only protocol actions.  The built-in `Fresh` label is emitted exclusively
by the rule that draws fresh names (a model's own action named `Fresh` is a protocol action).
(A protocol rule has no knowledge actions to emit: `Knowledge.protocol`.) -/
def actionsProtocolOnly (rule : GProtocolRule Sig Kn) : Bool :=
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
def constructorOnly (rule : GProtocolRule Sig Kn) : Bool :=
  rule.premises.all GFact.constructorOnly
    && rule.actions.all GAction.constructorOnly
    && rule.conclusions.all GFact.constructorOnly

/-- Every side condition is a sort condition on a variable (`GTermCondition.onVariable`): the
rule says that a variable is fresh or public, and nothing of a term.  Tamarin has no other side
conditions: a sort belongs to a variable (`~x`, `$x`), and the frontend writes one condition per
sorted variable.  Protocol rules must have it (`valid`); then every registry the frontend builds
has it (`GRuleRegistry.sidesOnVariablesB`, `KnowledgeInvariant.ProtocolSplit.sidesOnVariablesB`),
since the default attacker's rules do too. -/
def sidesOnVariables (rule : GProtocolRule Sig Kn) : Bool :=
  rule.sideConditions.all GTermCondition.onVariable

/-- Combined validity check a step must pass (by `rfl`), depending on its
role.  Scoping and arities apply to *every* step; the no-stuck-terms restriction
(`constructorOnly`), the protocol-only discipline on premises/conclusions/actions and side
conditions that are sort conditions on variables (`sidesOnVariables`) apply to protocol rules,
and are skipped for attacker rules.  Whether every rule of a registry is constructor-only is the
registry's check (`GRuleRegistry.constructorOnlyB`). -/
def valid (step : GProtocolRule Sig Kn) (role : RuleRole) : Bool :=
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

variable {Kn' : Knowledge}

/-- **The rule on another layer**: its facts and actions on that layer (`GFact.mapKnow`,
`GAction.mapKnow`). -/
def mapKnow (f : Kn.Fact → Kn'.Fact) (g : Kn.Action → Kn'.Action) (rule : GProtocolRule Sig Kn) :
    GProtocolRule Sig Kn' where
  name := rule.name
  params := rule.params
  premises := rule.premises.map (GFact.mapKnow f)
  actions := rule.actions.map (GAction.mapKnow g)
  conclusions := rule.conclusions.map (GFact.mapKnow f)
  sideConditions := rule.sideConditions

end GProtocolRule

/-- A protocol rule that passes the validity check for its role.

The protocol author declares one of these per rule, e.g.
`def i1Send : GLawfulProtocolRule Sig where rule := …`; the role defaults to
`.protocol` and the validity proof is discharged by the default `rfl` at
declaration time.  All backward-search data and lemmas are derived from the
rule data by the framework (plan Step 3) — users never implement source
builders or completeness proofs by hand. -/
structure GLawfulProtocolRule (Sig : GProtocolSignature) (Kn : Knowledge) where
  rule : GProtocolRule Sig Kn
  role : RuleRole := .protocol
  valid : rule.valid role = true := by rfl


end Tamalean.Core
