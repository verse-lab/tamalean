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

namespace GTermCondition

def eval {TSig : GTermSignature} (c : GTermCondition TSig) (tv : TermValuation TSig) : Prop :=
  match c with
  | .isFresh t => (t.eval tv).IsFresh
  | .isConst t => (t.eval tv).IsConst

def metas {TSig : GTermSignature} : GTermCondition TSig → List TermMetaId
  | .isFresh t | .isConst t => t.metas

def subst {TSig : GTermSignature} (σ : TermMetaId → GTermPattern TSig) :
    GTermCondition TSig → GTermCondition TSig
  | .isFresh t => .isFresh (t.subst σ)
  | .isConst t => .isConst (t.subst σ)

def wellFormed {TSig : GTermSignature} : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.wellFormed

/-- The condition is a sort condition on a variable: `isFresh ?x` or `isConst ?x`, Tamarin's
`~x` and `$x`. -/
def onVariable {TSig : GTermSignature} : GTermCondition TSig → Bool
  | .isFresh (.metaVar _) | .isConst (.metaVar _) => true
  | _ => false

end GTermCondition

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

/-- The role of a rule determines which validity checks it must pass.

Protocol rules are subject to the full discipline.  Attacker/built-in rules
(freshness generation, the Dolev-Yao intruder, and the generated
construction/destruction rules) legitimately consume/produce
`In`/`Fr`/`KD`/`KU` facts and emit `Fresh`/`K`/`KU` labels, so the
protocol-only checks are skipped for them. -/
inductive RuleRole
  | protocol
  | attacker
  deriving DecidableEq

namespace GProtocolRule

/-- All meta variables used anywhere in the rule. -/
def metas {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.premises.flatMap GFactPattern.metas
    ++ rule.actions.flatMap GActionPattern.metas
    ++ rule.conclusions.flatMap GFactPattern.metas
    ++ rule.sideConditions.flatMap GTermCondition.metas

/-- Every meta variable used by the rule is a declared rule parameter. -/
def wellScoped {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
  rule.metas.all (rule.params.contains ·)

/-- All symbols are applied at their declared arities. -/
def wellFormed {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all GFactPattern.wellFormed
    && rule.actions.all GActionPattern.wellFormed
    && rule.conclusions.all GFactPattern.wellFormed
    && rule.sideConditions.all GTermCondition.wellFormed

/-- Protocol rules consume only `In`, `Fr`, and protocol facts.  `Fr` premises
are the freshness resource (Tamarin's `Fr(~n)`); `Out` is consumed exclusively
by the intruder's `isend`, `KD`/`KU` are intruder-internal, and `K` is the textbook attacker's
(`GFact.K`). -/
def premisesProtocolOnly {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all fun fp =>
    match fp with
    | .In _ | .Fr _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules produce only `Out` and protocol facts.  `In`, `Fr`, `KD`,
`KU` are produced exclusively by built-in rules, and `K` only by the textbook attacker's rules
(`noKB`). -/
def conclusionsProtocolOnly {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
  rule.conclusions.all fun fp =>
    match fp with
    | .Out _ | .ProtoFact _ _ => true
    | _ => false

/-- Protocol rules emit only protocol actions.  The built-in `Fresh`, `K`, `KU` labels are
emitted exclusively by built-in rules (a model's own action named `Fresh` is a protocol
action). -/
def actionsProtocolOnly {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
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
def constructorOnly {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
  rule.premises.all GFactPattern.constructorOnly
    && rule.actions.all GActionPattern.constructorOnly
    && rule.conclusions.all GFactPattern.constructorOnly

/-- Every side condition is a sort condition on a variable (`GTermCondition.onVariable`): the
rule says that a variable is fresh or public, and nothing of a term.  Tamarin has no other side
conditions: a sort belongs to a variable (`~x`, `$x`), and the frontend writes one condition per
sorted variable.  Protocol rules must have it (`valid`); then every registry the frontend builds
has it (`GRuleRegistry.sidesOnVariablesB`, `KnowledgeInvariant.ProtocolSplit.sidesOnVariablesB`),
since the default attacker's rules do too. -/
def sidesOnVariables {Sig : GProtocolSignature} (rule : GProtocolRule Sig) : Bool :=
  rule.sideConditions.all GTermCondition.onVariable

/-- Combined validity check a step must pass (by `rfl`), depending on its
role.  Scoping and arities apply to *every* step; the no-stuck-terms restriction
(`constructorOnly`), the protocol-only discipline on premises/conclusions/actions and side
conditions that are sort conditions on variables (`sidesOnVariables`) apply to protocol rules,
and are skipped for attacker rules.  Whether every rule of a registry is constructor-only is the
registry's check (`GRuleRegistry.constructorOnlyB`). -/
def valid {Sig : GProtocolSignature} (step : GProtocolRule Sig) (role : RuleRole) : Bool :=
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

end GProtocolRule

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

end Tamalean.Core
