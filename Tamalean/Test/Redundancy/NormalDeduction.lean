module

public import Tamalean.Metatheory.Theories.DHGroup.NormalDeduction
public import Tamalean.Examples.DH.Model
public import Tamalean.Test.Spthy.DHExponent
public import Tamalean.Test.Redundancy.NormalConstruction
meta import Tamalean.Metatheory.Theories.DHGroup.NormalDeduction
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Test.Redundancy.NormalConstruction
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Normal deduction under Diffie–Hellman, end to end

Every valid trace of a model over Diffie–Hellman whose rules do not multiply has a counterpart
whose steps at the theory's symbols are Tamarin's: constructions in normal form, deconstructions
of an exponentiation at the base and of an inverse only, and no exponentiation after another
(`DHGroup.DeductionRequirements.eliminate`, with `eliminate_valid`, `eliminate_criterion`,
`kuFreeLabels_eliminate`).  Such a model has the criterion among its redundancy criteria
(`Builtin.deductionCriteria`), right after normal construction.  What is checked here, by the
kernel:

* **the tests of the criterion** on terms: which products, inverses and exponentiations are
  normal applications;
* **the requirements**, which the frontend emits and the kernel decides
  (`registryNormalDeduction`), for the models below and for two of the repository's
  (`dh_exponent.spthy`, and the signed Diffie–Hellman example with its ground equation); a model
  whose rule publishes a product of two names has none, keeps the criteria without normal
  deduction, and the frontend says which rule fails the multiplication restriction
  (`tamalean.criteriaInfo`);
* **the criterion among a model's criteria** (`Names`): the traces they keep, and their
  elimination on a trace;
* **the four forbidden patterns**, each on the contexts it closes and on those it must not:
  `kdUnadmittedRule`, `kdUnadmittedPremise`, `kdTwice` and `kuCancels`, the last by a
  construction's arguments and by what it concludes; the plan checker at a leaf hinted to one;
  and that no non-redundant trace realizes a context one closes;
* **a search the patterns close** (`Chains`): the secrecy of an exponent the attacker sees only
  under `'g'^·`, whose chain through `d_exp_0` used to run to the search's bound;
* **the elimination on traces**, by `decide +kernel`: its steps, that they replay, their labels
  and the criterion, on
  - two exponentiations in a row whose merged exponent cancels to a name (`Names.regress`):
    one construction with the name;
  - two exponentiations in a row on a received exponentiation (`Names.chain`): one
    exponentiation with the product of the two exponents;
  - the rules Tamarin does not have (`Names.extra`: at the exponent, of a product, of a term
    that is no inverse): constructions;
  - constructions that cancel, followed by two exponentiations (`Restricted.cancelling`): the
    inverse of the product of the exponents is built, one exponentiation with it gives the
    inverse of a name, and `d_inv_0` the name;
  - a destruction of a ciphertext that the counterpart has only by construction, for an
    equation whose right-hand side sits two levels down (`Deep.deep`): the deconstruction rule
    one level down the equation, from the part the attacker received;
* **why the rules must not multiply** (`Product`, `ProductBase`): on a model that outputs a
  product the check fails, and the elimination, which is still a function, returns steps that
  are no trace: the merged exponent `~a` is `(~a*~b)*inv(~b)`, which no normal step derives;
* the theorems on a trace, and the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NormalDeduction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A model whose rule does not multiply -/

tamarin_theory DhNames
builtins: diffie-hellman
rule Leak: [Fr(~a), Fr(~b), Fr(~h)] --[Secret(~a)]-> [Out(~a), Out(~b), Out(~h), Out('g'^~a)]
end

namespace Names

open DhNames

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- **The requirements**, as the frontend emits them, each decided by the kernel but for the
carrier's laws: normal construction's, the multiplication restriction, the five symbols, and
the rules that read `KD`. -/
example : registryNormalDeduction =
    ⟨registryNormalConstruction, ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩,
      by decide +kernel, by decide +kernel⟩ := rfl

abbrev requirements : DeductionRequirements registry theorySymbols :=
  registryNormalDeduction

def nf (t : Term) : Term := registry.theory.normTerm t
def a : Term := .fresh 0
def b : Term := .fresh 1
def h : Term := .fresh 2
def g : Term := .const "g"
def ga : Term := nf (.func Fun.exp [g, a])
private def ab : Term := nf (.func Fun.mult [a, b])
private def ib : Term := nf (.func Fun.inv [b])
private def hab : Term := nf (.func Fun.exp [h, ab])
private def ha : Term := nf (.func Fun.exp [h, a])
def gab : Term := nf (.func Fun.exp [ga, b])
def gabh : Term := nf (.func Fun.exp [gab, h])

/-! ### The tests -/

/-- A product is a normal application when nothing cancels and at most one factor has a
denominator… -/
example : multNormal theorySymbols a b = true ∧ multNormal theorySymbols ab h = true ∧
    multNormal theorySymbols a ib = true := by decide +kernel

/-- …so not `(~a*~b)*inv(~b)`, which cancels, nor `inv(~a)*inv(~b)`, whose normal form is
`inv(~a*~b)`, nor a product with `one`. -/
example : multNormal theorySymbols ab ib = false ∧
    multNormal theorySymbols (nf (.func Fun.inv [a])) ib = false ∧
    multNormal theorySymbols a (.func Fun.one []) = false := by decide +kernel

/-- An inverse is one of a term without a denominator; an exponentiation has a base that is no
exponentiation and an exponent that is not `one`. -/
example : invNormal theorySymbols ab = true ∧ invNormal theorySymbols ib = false ∧
    expNormal theorySymbols h ab = true ∧ expNormal theorySymbols hab ib = false ∧
    expNormal theorySymbols h (.func Fun.one []) = false := by decide +kernel

/-- The deconstructions Tamarin has a variant for: at the base of `exp`, of an exponentiation;
at `inv`, of an inverse. -/
example : admits theorySymbols Fun.exp 0 ga [b] = true ∧
    admits theorySymbols Fun.exp 0 h [b] = false ∧ admits theorySymbols Fun.exp 1 ga [b] = false ∧
    admits theorySymbols Fun.mult 0 a [b] = false ∧ admits theorySymbols Fun.inv 0 ib [] = true ∧
    admits theorySymbols Fun.inv 0 b [] = false := by
  decide +kernel

/-! ### The traces -/

/-- The attacker receives the three names and `'g'^~a`, and coerces `~a` and `~b`. -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]), (TextbookAttacker.fr S, vals [h]),
   (Leak, vals [a, b, h]),
   (AttackerRules.irecv S, vals [a]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [h]), (AttackerRules.irecv S, vals [ga]),
   (AttackerRules.coerce S, vals [a]), (AttackerRules.coerce S, vals [b])]

/-- **Two exponentiations whose merged exponent cancels to a name**: `d_exp_0(~h, ~a*~b)` and
`d_exp_0(~h^(~a*~b), inv(~b))`, which conclude `~h^~a`. -/
private def regress : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.kuApply S Fun.mult (by decide), vals [a, b]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [b]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [h, ab]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [hab, ib]),
   (AttackerRules.coerce S, vals [ha])])

/-- **Two exponentiations on a received exponentiation**: `d_exp_0('g'^~a, ~b)` and
`d_exp_0('g'^(~a*~b), ~h)`; the result is sent to the protocol. -/
def chain : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.coerce S, vals [h]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [ga, b]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [gab, h]),
   (AttackerRules.coerce S, vals [gabh]),
   (AttackerRules.isend S, vals [gabh])])

/-- **The rules Tamarin does not have**: a deconstruction of a product, of a term that is no
inverse, at the exponent, and at the second argument of `mult`. -/
private def extra : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.kdTheory S Fun.mult 0 (by decide), vals [a, b]),
   (AttackerRules.kdTheory S Fun.inv 0 (by decide), vals [b]),
   (AttackerRules.coerce S, vals [h]),
   (AttackerRules.kdTheory S Fun.exp 1 (by decide), vals [h, a]),
   (AttackerRules.kdTheory S Fun.mult 1 (by decide), vals [a, b])])

/-- The three are traces, and none meets the criterion. -/
example : (registry.replayFrom initialState regress).isSome = true ∧
    (registry.replayFrom initialState chain).isSome = true ∧
    (registry.replayFrom initialState extra).isSome = true := by decide +kernel

example : ¬ normalDeduction requirements.tests regress ∧
    ¬ normalDeduction requirements.tests chain ∧ ¬ normalDeduction requirements.tests extra := by
  decide +kernel

/-- **The merged exponent cancels to a name.**  The first exponentiation is on a base that is
no exponentiation: `ku_exp(~h, ~a*~b)`.  The second is on a term known only by construction,
which `ku_exp(~h, ~a*~b)` built: one construction from `~h` with `(~a*~b)*inv(~b) = ~a`, which
is known. -/
example : names (requirements.eliminate regress) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "coerce", "coerce", "ku_mult",
      "ku_inv", "coerce", "ku_exp", "ku_exp"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate regress)).isSome = true ∧
    (requirements.eliminate regress).kuFreeLabels = regress.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate regress) := by decide +kernel

/-- The last step concludes what the two exponentiations concluded, by construction. -/
example : (requirements.eliminate regress).getLast?.map (·.conclusion) =
    some {GFact.KU ha} := by decide +kernel

/-- **One exponentiation with the product of the exponents.**  `d_exp_0('g'^~a, ~b)` stays: it
reads an exponentiation that no exponentiation concluded.  The second reads what it concluded:
`ku_mult(~b, ~h)`, and `d_exp_0('g'^~a, ~b*~h)`. -/
example : names (requirements.eliminate chain) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "coerce", "d_exp_0", "coerce",
      "ku_mult", "d_exp_0", "coerce", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate chain)).isSome = true ∧
    (requirements.eliminate chain).kuFreeLabels = chain.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate chain) := by decide +kernel

/-- **Constructions for the rules Tamarin does not have**: `ku_mult(~a, ~b)`, `ku_inv(~b)`,
`ku_exp(~h, ~a)`; the second product is known. -/
example : names (requirements.eliminate extra) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "coerce", "coerce", "ku_mult",
      "ku_inv", "coerce", "ku_exp"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate extra)).isSome = true ∧
    (requirements.eliminate extra).kuFreeLabels = extra.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate extra) := by decide +kernel

/-! ### The theorems on a trace -/

theorem chain_valid : registry.ValidTrace chain :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The counterpart is a valid trace that meets the criterion, and normal construction's, with
the labels of the original: the attacker sends `'g'^(~a*~b*~h)` in both. -/
example : registry.ValidTrace (requirements.eliminate chain) ∧
    normalDeduction requirements.tests (requirements.eliminate chain) ∧
    normalConstructionCriterion requirements.normal.inT (requirements.eliminate chain) ∧
    (requirements.eliminate chain).kuFreeLabels = chain.kuFreeLabels :=
  have hv := requirements.eliminate_valid chain_valid
  ⟨hv, requirements.eliminate_criterion chain_valid,
    requirements.normalConstruction_of_normalDeduction hv.1
      (requirements.eliminate_criterion chain_valid),
    requirements.kuFreeLabels_eliminate chain_valid⟩

example : (requirements.eliminate chain).kuFreeLabels.getLast? =
    some ({GAction.K gabh} : ActionLabel S.toGActionSignature) := by decide +kernel

/-! ### The criterion among the model's criteria -/

abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- **The traces the model's criteria keep**: normal construction, normal deduction right after
it, no coerced pair, the merges, no step of the deconstruction rule at the second argument of
`mult`, and deconstruction before construction with fresh names
(`Tamalean/Test/Redundancy/DeductionOrder.lean`, `Tamalean/Test/Redundancy/DeductionFresh.lean`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction requirements.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion (Tamalean.Metatheory.Theories.DHGroup.splitGroups registry theorySymbols) dt ∧
        ForbiddenDeconstruction.criterion
          (Tamalean.Metatheory.Theories.DHGroup.forbiddenExp theorySymbols requirements.tests.inT) dt :=
  Builtin.nonRedundant_iff

/-- The checker's evidence for them: eager splitting of `pair`, and the merges (and the ordering
of deconstruction before construction). -/
example : Refutation.Checker.ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] ∧
    Refutation.Checker.ReductionEvidence.kuUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.kdUnique (R := criteria) = true := by decide

/-- **The criteria's elimination on the three traces** has the steps of normal deduction's: the
later eliminations find no coerced pair, nothing derived twice and no step at the second
argument of `mult`. -/
example : names (criteria.eliminate regress) = names (requirements.eliminate regress) ∧
    names (criteria.eliminate chain) = names (requirements.eliminate chain) ∧
    names (criteria.eliminate extra) = names (requirements.eliminate extra) := by decide +kernel

/-- The same from the elimination's specification: a valid trace the criteria keep, with the
labels of the original. -/
theorem eliminate_chain : registry.ValidTrace (criteria.eliminate chain) ∧
    criteria.NonRedundant (criteria.eliminate chain) ∧
    (criteria.eliminate chain).kuFreeLabels = chain.kuFreeLabels :=
  criteria.eliminate_spec chain chain_valid

end Names

/-! ## The forbidden patterns -/

namespace Patterns

open DhNames Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
def expP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.exp [a, b]
private def pairP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.pair [a, b]
def g : S.GTermPattern := .const "g"

/-- The model's patterns: normal construction's, normal deduction's four, pairing's, the
second argument's and fresh names'. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain", "forbiddenExp"] := rfl

/-- The patterns that close a context, by name. -/
private def closing (ctx : Ctx S) : List String :=
  (criteria.patterns.filter (·.check (.of ctx) ctx)).map (·.name)

/-- A node of the deconstruction rule of `f` at position `i`, at `#s`. -/
def dAt (f : protocolSig.FunSym) (i : Nat) (inst : List S.GTermPattern) (s : TimeMetaId)
    (hf : S.isDestructor f = false := by decide) : Ctx S :=
  [.node s ⟨AttackerRules.kdTheory S f i hf, inst⟩]

/-- A node of the construction rule of `f`, at `#s`. -/
private def kuAt (f : protocolSig.FunSym) (inst : List S.GTermPattern) (s : TimeMetaId)
    (hf : S.isDestructor f = false := by decide) : Ctx S :=
  [.node s ⟨AttackerRules.kuApply S f hf, inst⟩]

/-! ### `kdUnadmittedRule` -/

/-- **A step of a rule without an admitted instance**: the rule at the exponent of `exp`
(`d_exp_1`) and the two at `mult`, whatever their arguments.  The second argument's own pattern
closes `d_mult_1` too. -/
example : closing (dAt Fun.exp 1 [mv 0, mv 1] ⟨1⟩) = ["kdUnadmittedRule"] ∧
    closing (dAt Fun.mult 0 [mv 0, mv 1] ⟨1⟩) = ["kdUnadmittedRule"] ∧
    closing (dAt Fun.mult 1 [mv 0, mv 1] ⟨1⟩) = ["kdUnadmittedRule", "kdSecondArgument"] := by
  decide +kernel

/-- **Not the rules that have admitted instances**: `d_exp_0` and `d_inv_0` on arguments of
which the context says nothing. -/
example :
    closing (dAt Fun.exp 0 [mv 0, mv 1] ⟨1⟩) = [] ∧ closing (dAt Fun.inv 0 [mv 0] ⟨1⟩) = [] := by
  decide +kernel

/-! ### `kdUnadmittedPremise` -/

/-- **`d_exp_0` of a term that is no exponentiation**: a pair, a fresh name, and a metavariable
that the context's equations define as a pair. -/
example : ∀ ctx ∈ [
    dAt Fun.exp 0 [pairP (mv 0) (mv 1), mv 2] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: dAt Fun.exp 0 [mv 0, mv 2] ⟨1⟩,
    Constraint.eqTerm (mv 5) (pairP (mv 0) (mv 1)) :: dAt Fun.exp 0 [mv 5, mv 2] ⟨1⟩],
    closing ctx = ["kdUnadmittedPremise"] := by decide +kernel

/-- …and a public name, the constant `'g'`, the inverse of a constant and `one`, whose `KD` in the
state before the step fresh names forbid too (`kdFresh`). -/
example : ∀ ctx ∈ [
    .termCondition (.isConst (mv 0)) :: dAt Fun.exp 0 [mv 0, mv 2] ⟨1⟩,
    dAt Fun.exp 0 [g, mv 2] ⟨1⟩,
    dAt Fun.exp 0 [.func Fun.inv [g], mv 2] ⟨1⟩,
    dAt Fun.exp 0 [.func Fun.one [], mv 2] ⟨1⟩],
    closing ctx = ["kdUnadmittedPremise", "kdFresh"] := by decide +kernel

/-- **Not what may be an exponentiation**: `'g'^?0`; a metavariable without a sort; a product,
which is `'g'^~x` at `?0 = 'g'^~x`, `?1 = one`; an inverse, which is one at
`?0 = inv('g'^~x)`; and an application of a destructor, which may normalize to anything. -/
example : ∀ ctx ∈ [
    dAt Fun.exp 0 [expP g (mv 0), mv 2] ⟨1⟩,
    dAt Fun.exp 0 [mv 0, mv 2] ⟨1⟩,
    dAt Fun.exp 0 [.func Fun.mult [mv 0, mv 1], mv 2] ⟨1⟩,
    dAt Fun.exp 0 [.func Fun.inv [mv 0], mv 2] ⟨1⟩,
    dAt Fun.exp 0 [.func Fun.fst [mv 0], mv 2] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-- **`d_inv_0` of a term that is no inverse**: a pair, a fresh name, the exponentiation
`'g'^~?0`, and a tower of exponentiations over `'g'` or over a pair, whose normal form is the
base or an exponentiation of it whatever the exponents are. -/
example : ∀ ctx ∈ [
    dAt Fun.inv 0 [pairP (mv 0) (mv 1)] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: dAt Fun.inv 0 [mv 0] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: dAt Fun.inv 0 [expP g (mv 0)] ⟨1⟩,
    dAt Fun.inv 0 [expP (expP g (mv 0)) (mv 1)] ⟨1⟩,
    dAt Fun.inv 0 [expP (expP (pairP (mv 3) (mv 4)) (mv 0)) (mv 1)] ⟨1⟩],
    closing ctx = ["kdUnadmittedPremise"] := by decide +kernel

/-- **Not what may be an inverse**: `inv(?0)`; a metavariable without a sort; a product; an
exponentiation of a metavariable, and a tower over `inv('g')`, which is `inv('g')` when the
exponents cancel. -/
example : ∀ ctx ∈ [
    dAt Fun.inv 0 [.func Fun.inv [mv 0]] ⟨1⟩,
    dAt Fun.inv 0 [mv 0] ⟨1⟩,
    dAt Fun.inv 0 [.func Fun.mult [mv 0, mv 1]] ⟨1⟩,
    dAt Fun.inv 0 [expP (mv 0) (mv 1)] ⟨1⟩,
    dAt Fun.inv 0 [expP (expP (.func Fun.inv [g]) (mv 0)) (mv 1)] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-! ### `kdTwice` -/

/-- Two deconstructions in a row on `'g'^?0`: `d_exp_0` with `?1` at `#1`, and `d` at `#2`. -/
def after (second : Ctx S) (link : List (Constraint S)) : Ctx S :=
  dAt Fun.exp 0 [expP g (mv 0), mv 1] ⟨1⟩ ++ second ++ link

/-- `d_exp_0` at `#1` supplies the `KD` premise of `d_exp_0` at `#2`. -/
def twiceCtx : Ctx S :=
  after (dAt Fun.exp 0 [expP (expP g (mv 0)) (mv 1), mv 2] ⟨2⟩) [.edge ⟨1⟩ 0 ⟨2⟩ 0]

/-- **An edge from the conclusion of `d_exp_0` into the `KD` premise of `d_exp_0`.** -/
example : closing twiceCtx = ["kdTwice"] := by decide +kernel

/-- **Not two `d_exp_0` steps the context only orders**: the later one may read a `KD` that
another step concluded.  Nor an edge between `d_exp_0` and `d_inv_0`, either way: the inverse of
`inv(~w)^(~e*~f)`'s base is taken after an exponentiation
(`Restricted.cancelling`). -/
example : closing (after (dAt Fun.exp 0 [expP (expP g (mv 0)) (mv 1), mv 2] ⟨2⟩)
      [Constraint.ltIdx ⟨1⟩ ⟨2⟩]) = [] ∧
    closing (after (dAt Fun.inv 0 [mv 3] ⟨2⟩) [.edge ⟨1⟩ 0 ⟨2⟩ 0]) = [] ∧
    closing (dAt Fun.inv 0 [mv 3] ⟨1⟩ ++ dAt Fun.exp 0 [mv 4, mv 1] ⟨2⟩ ++ [.edge ⟨1⟩ 0 ⟨2⟩ 0]) =
      [] := by
  decide +kernel

/-! ### `kuCancels` -/

/-- **A construction whose arguments cancel**: `ku_exp` whose base is the exponentiation
`'g'^~?0` or `DH_neutral`, or whose exponent is `one`; `ku_mult` with an argument `one`;
`ku_inv` of the inverse of a fresh name, and of `one`.  The step may log the normal form of a
normal application, `'g'^(~?0*?1)` for the first: the pattern reads the node's arguments. -/
example : ∀ ctx ∈ [
    .termCondition (.isFresh (mv 0)) :: kuAt Fun.exp [expP g (mv 0), mv 1] ⟨1⟩,
    kuAt Fun.exp [.func Fun.DH_neutral [], mv 1] ⟨1⟩,
    kuAt Fun.exp [mv 0, .func Fun.one []] ⟨1⟩,
    kuAt Fun.mult [.func Fun.one [], mv 1] ⟨1⟩,
    kuAt Fun.mult [mv 1, .func Fun.one []] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: kuAt Fun.inv [.func Fun.inv [mv 0]] ⟨1⟩,
    kuAt Fun.inv [.func Fun.one []] ⟨1⟩],
    closing ctx = ["kuCancels"] := by decide +kernel

/-- **Not a construction that may be normal**: on metavariables without a sort; `ku_exp` whose
base is `?0^?1` or `'g'^?1`, which is `?0` or `'g'` at `?1 = one`; `ku_inv` of `inv(?0)`, which
is a product at `?0 = inv(~a*~b)`. -/
example : ∀ ctx ∈ [
    kuAt Fun.exp [mv 0, mv 1] ⟨1⟩,
    kuAt Fun.exp [expP (mv 0) (mv 1), mv 2] ⟨1⟩,
    kuAt Fun.exp [expP g (mv 1), mv 2] ⟨1⟩,
    kuAt Fun.mult [mv 0, mv 1] ⟨1⟩,
    kuAt Fun.inv [mv 0] ⟨1⟩,
    kuAt Fun.inv [.func Fun.inv [mv 0]] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-- A step of `ku_f` at `#s`, as a reduction that adds it records it: its node, and the `KU` of
the application it logs. -/
private def kuLog (f : protocolSig.FunSym) (inst : List S.GTermPattern) (s : TimeMetaId)
    (hf : S.isDestructor f = false := by decide) : Ctx S :=
  kuAt f inst s hf ++ [Constraint.observed (.KU (.func f inst)) s]

private def multP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.mult [a, b]
private def invP (a : S.GTermPattern) : S.GTermPattern := .func Fun.inv [a]
private def oneP : S.GTermPattern := .func Fun.one []
private def neutralP : S.GTermPattern := .func Fun.DH_neutral []

/-- **A construction that concludes no application of its symbol**: `ku_mult` whose product the
context equates with `DH_neutral`, with the exponentiation `'g'^~?0`, or with `inv(~?0)`;
`ku_inv` equated with `one`; `ku_exp` equated with `inv(~?0)`.  A normal product is a product,
a normal inverse an inverse, a normal exponentiation an exponentiation. -/
example : ∀ ctx ∈ [
    Constraint.eqTerm (multP (mv 1) (mv 2)) neutralP ::
      kuLog Fun.mult [mv 1, mv 2] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) ::
      Constraint.eqTerm (multP (mv 1) (mv 2)) (expP g (mv 0)) :: kuLog Fun.mult [mv 1, mv 2] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) ::
      Constraint.eqTerm (invP (mv 0)) (multP (mv 1) (mv 2)) ::
      kuLog Fun.mult [mv 1, mv 2] ⟨1⟩,
    Constraint.eqTerm (invP (mv 1)) oneP :: kuLog Fun.inv [mv 1] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) ::
      Constraint.eqTerm (expP (mv 1) (mv 2)) (invP (mv 0)) :: kuLog Fun.exp [mv 1, mv 2] ⟨1⟩],
    closing ctx = ["kuCancels"] := by decide +kernel

/-- A construction that concludes a pair is closed by normal construction's pattern too. -/
example : closing (Constraint.eqTerm (multP (mv 1) (mv 2)) (pairP (mv 3) (mv 4)) ::
    kuLog Fun.mult [mv 1, mv 2] ⟨1⟩) = ["kuOffLayer", "kuCancels"] := by decide +kernel

/-- **Not a construction that may conclude an application of its symbol**: `ku_exp` equated
with `'g'^~?0`, `ku_mult` with a product or with a metavariable without a sort, and `ku_inv`
with `inv(?0)`. -/
example : ∀ ctx ∈ [
    .termCondition (.isFresh (mv 0)) ::
      Constraint.eqTerm (expP (mv 1) (mv 2)) (expP g (mv 0)) :: kuLog Fun.exp [mv 1, mv 2] ⟨1⟩,
    Constraint.eqTerm (multP (mv 1) (mv 2)) (multP (mv 3) (mv 4)) ::
      kuLog Fun.mult [mv 1, mv 2] ⟨1⟩,
    Constraint.eqTerm (multP (mv 1) (mv 2)) (mv 0) :: kuLog Fun.mult [mv 1, mv 2] ⟨1⟩,
    Constraint.eqTerm (invP (mv 1)) (invP (mv 0)) :: kuLog Fun.inv [mv 1] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-! ### In a plan, and on a trace -/

/-- **The plan checker closes a leaf hinted to each of the four**, on the context with its
nodes: a pattern is given the context itself. -/
example : checkLeafPlan registry D (dAt Fun.exp 1 [mv 0, mv 1] ⟨1⟩)
      (.leaf (.closer (.pattern 1) [0])) = some [] ∧
    checkLeafPlan registry D (dAt Fun.exp 0 [pairP (mv 0) (mv 1), mv 2] ⟨1⟩)
      (.leaf (.closer (.pattern 2) [0])) = some [] ∧
    checkLeafPlan registry D twiceCtx (.leaf (.closer (.pattern 3) [0, 1, 2])) = some [] ∧
    checkLeafPlan registry D (kuAt Fun.mult [.func Fun.one [], mv 1] ⟨1⟩)
      (.leaf (.closer (.pattern 4) [0])) = some [] := by
  decide +kernel

/-- **No valid trace the criteria keep realizes two exponentiations in a row**
(`NamedCloser.check_sound` on the pattern). -/
theorem twice_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt twiceCtx := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 3) (by decide +kernel) h

end Patterns

/-! ## A search the patterns close -/

tamarin_theory DhHash
builtins: diffie-hellman, hashing
rule Gen: [Fr(~x)] --[Secret(~x)]-> [Out(h(~x))]
end

namespace Chains

open DhHash

/-! The search with the rules alone: the model's source table, which the frontend registers and
the tactics read, has the entry of a fresh name, computed with the same criteria, whose patterns
close these cases inside it; with it, the plan reads the entry and has five nodes. -/

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 22 nodes, 15 leaves, all by a reflected closer: sortedClash ×5, forbidden pattern 2 ×2, forbidden pattern 1 ×3, sortConflict ×1, freshTwiceClash ×1, irreducibleHead ×1, forbidden pattern 0 ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, solvePremise 2, chainStep 1, openExistsAction 1, substitute 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **The secrecy of a name the attacker sees only under a hash**, in a model over
Diffie–Hellman.  Without the model's table, the search solves the attacker's `KU(~x)` by the rules:
the constructions at `exp`, `mult` and `inv` conclude no fresh name (`kuOffLayer`), and the
`coerce` reads a `KD` that a chain from the received `h(~x)` supplies.  The chain's first link
is the end, which equates `h(~x)` with a fresh name, or a deconstruction: `d_exp_1`, `d_mult_0`
and `d_mult_1` have no admitted instance (`kdUnadmittedRule`), and `h(~x)` is neither an
exponentiation nor an inverse (`kdUnadmittedPremise`, for `d_exp_0` and `d_inv_0`).  Without
the patterns the chain went on through `d_exp_0`, from `h(~x)^?k`, and the search stopped at the
leaf that equates that term with the fresh name. -/
theorem exponent_secret : model.Holds (tamarinFormula
    All x #i. Secret(x) @ #i ==> not (Ex #j. K(x) @ #j)) := by
  certify

end Chains

/-! ## Constructions that cancel, then two exponentiations -/

tamarin_theory DhRestricted
builtins: diffie-hellman
rule Leak: [Fr(~w), Fr(~h), Fr(~e), Fr(~f)] --[Secret(~w)]->
  [Out((inv(~w)^~e)^~f), Out(~h), Out(~e), Out(~f)]
end

namespace Restricted

open DhRestricted

abbrev S := protocolSig
abbrev Term := S.GTerm

abbrev requirements : DeductionRequirements registry theorySymbols :=
  registryNormalDeduction

def nf (t : Term) : Term := registry.theory.normTerm t
private def w : Term := .fresh 0
def h : Term := .fresh 1
private def e : Term := .fresh 2
private def f : Term := .fresh 3
private def c : Term := .fresh 4
private def iw : Term := nf (.func Fun.inv [w])
private def B : Term := nf (.func Fun.exp [.func Fun.exp [iw, e], f])
private def ie : Term := nf (.func Fun.inv [e])
private def if' : Term := nf (.func Fun.inv [f])
private def Bf : Term := nf (.func Fun.exp [B, ie])
private def iwc : Term := nf (.func Fun.mult [iw, c])
private def y : Term := nf (.func Fun.inv [iwc])
private def hy : Term := nf (.func Fun.exp [h, y])
private def hw : Term := nf (.func Fun.exp [h, w])

/-- The attacker obtains `inv(~w)` from the output `inv(~w)^(~e*~f)` by two constructions that
cancel, `ku_exp(·, inv(~e))` and `ku_exp(·, inv(~f))`; builds `~w*inv(~c)` from it and a name
`~c` of its own; and takes `d_exp_0(~h, ~w*inv(~c))` and `d_exp_0(·, ~c)`, which conclude
`~h^~w`. -/
private def cancelling : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [w]), (TextbookAttacker.fr S, vals [h]), (TextbookAttacker.fr S, vals [e]),
   (TextbookAttacker.fr S, vals [f]), (TextbookAttacker.fr S, vals [c]),
   (Leak, vals [w, h, e, f]),
   (AttackerRules.irecv S, vals [B]), (AttackerRules.irecv S, vals [h]),
   (AttackerRules.irecv S, vals [e]), (AttackerRules.irecv S, vals [f]),
   (AttackerRules.coerce S, vals [B]), (AttackerRules.coerce S, vals [e]),
   (AttackerRules.coerce S, vals [f]), (AttackerRules.genFresh S, vals [c]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [e]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [f]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [B, ie]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [Bf, if']),
   (AttackerRules.kuApply S Fun.mult (by decide), vals [iw, c]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [iwc]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [h, y]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [hy, c]),
   (AttackerRules.coerce S, vals [hw])]

example : (registry.replayFrom initialState cancelling).isSome = true ∧
    ¬ normalDeduction requirements.tests cancelling := by decide +kernel

/-- **No second round.**  The first cancelling construction becomes `d_exp_0` of the output with
`inv(~e)`; the second reads what that concluded, so `inv(~e*~f)` is built by `ku_mult` and
`ku_inv` and one `d_exp_0` of the output with it concludes `KD(inv(~w))`.  `d_inv_0` and a
`coerce` give `~w`, the products are built from their atoms, and the two exponentiations become
`ku_exp(~h, ~w*inv(~c))` and, with the merged exponent `~w`, `ku_exp(~h, ~w)`. -/
example : names (requirements.eliminate cancelling) =
    ["fr", "fr", "fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "gen_fresh",
      "coerce", "ku_inv", "coerce", "ku_inv", "d_exp_0", "ku_mult", "ku_inv", "d_exp_0", "d_inv_0",
      "coerce", "ku_inv", "ku_mult", "ku_inv", "ku_mult", "coerce", "ku_exp", "ku_exp"] := by
  decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate cancelling)).isSome = true ∧
    (requirements.eliminate cancelling).kuFreeLabels = cancelling.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate cancelling) := by decide +kernel

/-- The two `d_exp_0` steps of the result both read the output. -/
example : ((requirements.eliminate cancelling).filter fun st =>
      decide (st.lawfulRule.rule = AttackerRules.kdTheoryRule S Fun.exp 0)).map
      (fun st => decide (GFact.KD B ∈ st.premise)) = [true, true] := by decide +kernel

end Restricted

/-! ## A destruction of a term the counterpart has only by construction -/

tamarin_theory DhDeep
builtins: diffie-hellman
functions: enc/2, dec/2, g/1
equations: dec(enc(g(x), k), k) = x
rule Leak: [Fr(~s), Fr(~k)] --[Secret(~s)]-> [Out(g(~s)), Out(~k)]
end

namespace Deep

open DhDeep

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- The model's destruction rules are Tamarin's two for the equation, `kd_dec` and
`kd_0_0_dec_enc`; the walk down the carrier of the first is closed by the second, so the
frontend's requirements exist. -/
abbrev requirements : DeductionRequirements registry theorySymbols :=
  registryNormalDeduction

def nf (t : Term) : Term := registry.theory.normTerm t
private def s : Term := .fresh 0
def k : Term := .fresh 1
private def gs : Term := .func Fun.g [s]
private def ct : Term := .func Fun.enc [gs, k]
private def ik : Term := nf (.func Fun.inv [k])

/-- A rule of the registry, by its name. -/
private def rule (n : String) : GLawfulProtocolRule S :=
  (registry.rules.find? (·.rule.name == n)).getD (AttackerRules.coerce S)

example : (rule "kd_dec").rule.toString = "kd_dec: [KD(enc(g(?0), ?1)), KU(?1)] --[]-> [KD(?0)]" ∧
    (rule "kd_0_0_dec_enc").rule.toString =
      "kd_0_0_dec_enc: [KD(g(?0)), KU(?1), KU(?1)] --[]-> [KD(?0)]" := by decide +kernel

/-- The attacker receives `g(~s)` and `~k`, builds `enc(g(~s), ~k)`, makes it deconstruction
knowledge by two rules Tamarin does not have (`d_mult_0(~k, inv(~k))` concludes `KD(one)`, and
`d_exp_1(enc(g(~s), ~k), one)` concludes `KD` of the ciphertext), and decrypts it. -/
private def deep : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [s]), (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [s, k]),
   (AttackerRules.irecv S, vals [gs]), (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [gs]), (AttackerRules.coerce S, vals [k]),
   (rule "ku_enc", vals [gs, k]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [k]),
   (AttackerRules.kdTheory S Fun.mult 0 (by decide), vals [k, ik]),
   (AttackerRules.kdTheory S Fun.exp 1 (by decide), vals [ct, .func Fun.one []]),
   (rule "kd_dec", vals [s, k]),
   (AttackerRules.coerce S, vals [s])]

example : names deep = ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "coerce", "ku_enc",
      "ku_inv", "d_mult_0", "d_exp_1", "kd_dec", "coerce"] ∧
    (registry.replayFrom initialState deep).isSome = true ∧
    ¬ normalDeduction requirements.tests deep := by decide +kernel

/-- **The destruction moves down its equation.**  The counterpart has the ciphertext only as
`KU`: it was built from `g(~s)` and `~k`, and the attacker has `g(~s)` as `KD`, so the rule one
level down, `kd_0_0_dec_enc`, concludes `KD(~s)`. -/
example : names (requirements.eliminate deep) =
    ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "coerce", "ku_enc", "ku_inv", "ku_one",
      "kd_0_0_dec_enc"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate deep)).isSome = true ∧
    (requirements.eliminate deep).kuFreeLabels = deep.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate deep) ∧
    (requirements.eliminate deep).getLast?.map (·.conclusion) = some {GFact.KD s} := by
  decide +kernel

end Deep

/-! ## Why the rules must not multiply -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Leak`
-/
#guard_msgs (substring := true) in
tamarin_theory DhProduct
builtins: diffie-hellman
rule Leak: [Fr(~a), Fr(~b), Fr(~h)] --[Secret(~a)]-> [Out(~a * ~b), Out(~b), Out(~h)]
end

namespace Product

open DhProduct

abbrev S := protocolSig
abbrev Term := S.GTerm

def nf (t : Term) : Term := registry.theory.normTerm t
def a : Term := .fresh 0
def b : Term := .fresh 1
def h : Term := .fresh 2
private def ab : Term := nf (.func Fun.mult [a, b])
private def ib : Term := nf (.func Fun.inv [b])
private def hab : Term := nf (.func Fun.exp [h, ab])
private def ha : Term := nf (.func Fun.exp [h, a])

/-- The rule publishes a product: the model fails the multiplication restriction, so it has no
`DeductionRequirements`, and, as the frontend says above, no criteria. -/
example : unrestrictedRules theorySymbols registry = ["Leak"] := by decide +kernel

/-- The attacker receives `~a*~b`, `~b` and `~h`, and takes `d_exp_0(~h, ~a*~b)` and
`d_exp_0(~h^(~a*~b), inv(~b))`, which conclude `~h^~a`. -/
private def regress : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]), (TextbookAttacker.fr S, vals [h]),
   (Leak, vals [a, b, h]),
   (AttackerRules.irecv S, vals [ab]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [h]),
   (AttackerRules.coerce S, vals [ab]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [b]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [h, ab]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [hab, ib]),
   (AttackerRules.coerce S, vals [ha])]

private theorem constructors : Constructors theorySymbols :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **The elimination's result is no trace here.**  The merged exponent is `~a`, an atom of the
received product: the attacker knows neither it nor its inverse, and its only derivation is a
deconstruction of the product (`d_mult_0`), which the criterion does not admit.  The last step,
`ku_exp(~h, ~a)`, has no `KU(~a)`. -/
example : (registry.replayFrom initialState regress).isSome = true ∧
    names (eliminateDH registry constructors registryNormalConstruction.inT regress) =
      ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "coerce", "ku_inv", "coerce", "coerce",
        "ku_exp", "ku_exp"] ∧
    (registry.replayFrom initialState
      (eliminateDH registry constructors registryNormalConstruction.inT regress)).isSome = false := by
  decide +kernel

end Product

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Leak`
-/
#guard_msgs (substring := true) in
tamarin_theory DhProductBase
builtins: diffie-hellman
rule Leak: [Fr(~a), Fr(~b), Fr(~h), Fr(~k), Fr(~l)] --[Secret(~a)]->
  [Out((~a * ~b)^(~k * ~l)), Out(~b), Out(~h), Out(~k), Out(~l)]
end

namespace ProductBase

open DhProductBase

abbrev S := protocolSig
abbrev Term := S.GTerm

def nf (t : Term) : Term := registry.theory.normTerm t
def a : Term := .fresh 0
def b : Term := .fresh 1
def h : Term := .fresh 2
def k : Term := .fresh 3
private def l : Term := .fresh 4
private def ab : Term := nf (.func Fun.mult [a, b])
private def kl : Term := nf (.func Fun.mult [k, l])
private def B : Term := nf (.func Fun.exp [ab, kl])
private def ik : Term := nf (.func Fun.inv [k])
private def il : Term := nf (.func Fun.inv [l])
private def ib : Term := nf (.func Fun.inv [b])
private def Bl : Term := nf (.func Fun.exp [B, ik])
private def hab : Term := nf (.func Fun.exp [h, ab])
private def ha : Term := nf (.func Fun.exp [h, a])

example : unrestrictedRules theorySymbols registry = ["Leak"] := by decide +kernel

/-- The attacker obtains the product `~a*~b` from the output `(~a*~b)^(~k*~l)` by two
constructions that cancel, and takes the two exponentiations of `Product.regress`. -/
private def regress : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]), (TextbookAttacker.fr S, vals [h]),
   (TextbookAttacker.fr S, vals [k]), (TextbookAttacker.fr S, vals [l]),
   (Leak, vals [a, b, h, k, l]),
   (AttackerRules.irecv S, vals [B]), (AttackerRules.irecv S, vals [b]),
   (AttackerRules.irecv S, vals [h]), (AttackerRules.irecv S, vals [k]),
   (AttackerRules.irecv S, vals [l]),
   (AttackerRules.coerce S, vals [B]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.coerce S, vals [k]), (AttackerRules.coerce S, vals [l]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [k]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [l]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [b]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [B, ik]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [Bl, il]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [h, ab]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [hab, ib]),
   (AttackerRules.coerce S, vals [ha])]

private theorem constructors : Constructors theorySymbols :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The product is obtained by normal steps (`d_exp_0` of the output with `inv(~k)`, then with
`inv(~k*~l)`), and exponentiated; the merged exponent `~a` has no derivation, as in `Product`. -/
example : (registry.replayFrom initialState regress).isSome = true ∧
    names (eliminateDH registry constructors registryNormalConstruction.inT regress) =
      ["fr", "fr", "fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "irecv", "irecv", "coerce",
        "ku_inv", "coerce", "ku_inv", "coerce", "ku_inv", "d_exp_0", "ku_mult", "ku_inv",
        "d_exp_0", "coerce", "coerce", "ku_exp", "ku_exp"] ∧
    (registry.replayFrom initialState
      (eliminateDH registry constructors registryNormalConstruction.inT regress)).isSome = false := by
  decide +kernel

end ProductBase

/-! ## The repository's models -/

section Models

open Tamalean.Test.Spthy

/-- **The requirements of `dh_exponent.spthy`**, as the frontend emits them… -/
example : DHExponent.registryNormalDeduction =
    ⟨DHExponent.registryNormalConstruction,
      ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩, by decide +kernel,
      by decide +kernel⟩ := rfl

open Tamalean.Examples.DH in
/-- …and of the signed Diffie–Hellman example, whose signature check is a ground equation: its
rule has no `KD` premise. -/
example : Dh.registryNormalDeduction =
      ⟨Dh.registryNormalConstruction, ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩,
        by decide +kernel, by decide +kernel⟩ :=
  rfl

/-- Their criteria are those with normal deduction, with deconstruction before construction and
fresh names on top. -/
example : (HasRedundancyCriteria.criteria (registry := DHExponent.registry)).patterns.map
      (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain", "forbiddenExp"] := rfl

open Tamalean.Examples.DH in
example : (HasRedundancyCriteria.criteria (registry := Dh.registry)).patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain", "forbiddenExp"] := rfl

end Models

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.NormalDeduction.eliminate_simulates,
      ``Tamalean.Metatheory.NormalDeduction.eliminate_valid,
      ``Tamalean.Metatheory.NormalDeduction.eliminate_criterion,
      ``Tamalean.Metatheory.NormalDeduction.kuFreeLabels_eliminate,
      ``Tamalean.Metatheory.NormalDeduction.Requirements.normalConstruction_of_normalDeduction,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.closure,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.groupBlock_builds,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.expBlock_extends,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.requirements,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.eliminate_valid,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.eliminate_criterion,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.kuFreeLabels_eliminate,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.normalConstruction_of_normalDeduction,
      ``Tamalean.Metatheory.NormalDeduction.rebaseOnto_spec,
      ``DhNames.registryNormalDeduction, ``DhRestricted.registryNormalDeduction,
      ``DhDeep.registryNormalDeduction, ``Tamalean.Test.Spthy.DHExponent.registryNormalDeduction,
      ``Tamalean.Examples.DH.Dh.registryNormalDeduction, ``Names.chain_valid,
      ``Tamalean.Metatheory.normalDeduction_pairingEliminate,
      ``Tamalean.Metatheory.normalDeduction_commutativeEliminate,
      ``Tamalean.Metatheory.NormalDeduction.step, ``Tamalean.Metatheory.Builtin.deductionCriteria,
      ``Tamalean.Metatheory.Builtin.deductionEvidence_sound,
      ``Tamalean.Metatheory.NormalDeduction.unadmittedRule,
      ``Tamalean.Metatheory.NormalDeduction.unadmittedPremise, ``Tamalean.Metatheory.NormalDeduction.twice,
      ``Tamalean.Metatheory.NormalDeduction.cancelling,
      ``Tamalean.Metatheory.ForbiddenPattern.ofNode, ``Tamalean.Metatheory.ForbiddenPattern.ofEdge,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.patterns,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.tower_normal,
      ``Patterns.twice_unrealized, ``Names.eliminate_chain, ``Chains.exponent_secret] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.eliminate_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.eliminate_valid

end Tamalean.Test.Redundancy.NormalDeduction
