module

public import Tamalean.Metatheory.Theories.Xor.NormalDeduction
public import Tamalean.Test.Redundancy.NormalConstruction
meta import Tamalean.Metatheory.Theories.Xor.NormalDeduction
meta import Tamalean.Test.Redundancy.NormalConstruction
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Normal deduction under xor, end to end

Every valid trace of a model over xor has a counterpart whose steps at the theory's symbols are
Tamarin's: constructions at `⊕` in normal form, xor deconstructions whose key shares a summand
with the received sum, which keeps one, and no xor deconstruction after another
(`Xor.DeductionRequirements.eliminate`, with `eliminate_valid`, `eliminate_criterion`,
`kuFreeLabels_eliminate`).  Such a model has the criterion among its redundancy criteria
(`Builtin.deductionCriteria`), right after normal construction.  What is checked here, by the
kernel:

* **the tests of the criterion** on terms: which sums are normal applications, which keys a
  deconstruction is admitted with;
* **the requirements**, which the frontend emits and the kernel decides
  (`registryNormalDeduction`), and the criterion among the model's criteria (`Names`);
* **the elimination on traces**, by `decide +kernel`: its steps, that they replay, their labels
  and the criterion, on
  - two xor deconstructions in a row, the second on what the first concluded (`Names.twice`):
    the counterpart takes both keys from the received terms, `d_xor_0(~b⊕~c, ~c)` and then
    `d_xor_0(~a⊕~b, ~b)`;
  - a deconstruction of a single name (`Names.unadmitted`), which the counterpart replaces by
    one of the received sum;
  - a construction that cancels, one to `zero`, and the deconstruction at the second argument
    (`Names.extra`);
* **the six forbidden patterns**, each on the contexts it closes and on those it must not:
  `kdUnadmittedRule`, `kdUnadmittedPremise`, `kdTwice`, `kuCancels`, `kdUnadmittedKey`, the
  last also without each of its conditions and on pairs apart by their arguments, which the
  search splits, and `kuSharedSummand`, with the fresh names the search splits for it; the plan checker at a leaf hinted to one; and that no non-redundant trace
  realizes a context one closes;
* **the normal-form condition of a construction at `⊕`** (`Reduction.constructionNormal`), which
  the checker now accepts over a carrier with a recorded group, xor's;
* **a search the patterns close** (`Chains`): the secrecy of a name the attacker sees only under
  a hash, whose chain through `d_xor_0` ran out of fuel before;
* **the one-time pad** (`Pad`): the secrecy of its message, checked by the kernel;
* the theorems on a trace, and the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NormalDeductionXor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Metatheory.Theories.Xor
  Tamalean.Engine.Theories.Xor

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A model that outputs sums -/

tamarin_theory XorNames
builtins: xor, hashing
rule Leak: [Fr(~a), Fr(~b), Fr(~c)] --[Secret(~a)]-> [Out(~a ⊕ ~b), Out(~b ⊕ ~c), Out(~c)]
end

namespace Names

open XorNames

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- **The requirements**, as the frontend emits them, each decided by the kernel but for the
carrier's laws: normal construction's, the two symbols, and the rules that read `KD`. -/
example : registryNormalDeduction =
    ⟨registryNormalConstruction, deductionCarrier_withDestructors _ _ _ _ _, by decide +kernel,
      by decide +kernel⟩ := rfl

abbrev requirements : DeductionRequirements registry .xor .zero :=
  registryNormalDeduction

def nf (t : Term) : Term := registry.theory.normTerm t
def a : Term := .fresh 0
def b : Term := .fresh 1
def c : Term := .fresh 2
def zero : Term := .func .zero []
def ab : Term := nf (.func .xor [a, b])
def bc : Term := nf (.func .xor [b, c])
def ac : Term := nf (.func .xor [a, c])

/-! ### The tests -/

/-- A sum is a normal application when neither part is `zero` and they share no summand… -/
example : xorNormal Fun.xor Fun.zero a b = true ∧ xorNormal Fun.xor Fun.zero ab c = true := by
  decide +kernel

/-- …so not `(~a⊕~b)⊕(~b⊕~c)`, which cancels `~b`, nor `x⊕x`, nor a sum with `zero`. -/
example : xorNormal Fun.xor Fun.zero ab bc = false ∧ xorNormal Fun.xor Fun.zero ab ab = false ∧
    xorNormal Fun.xor Fun.zero a zero = false := by decide +kernel

/-- **The deconstructions Tamarin has a normal instance for**: at the first argument, with a key
that shares a summand with the received sum, which keeps one.  `~b` and `~b⊕~c` on `~a⊕~b` (the
two shapes); not `~c`, which shares none, nor `~a⊕~b`, which cancels all of it; nothing of a
single name, and nothing at the second argument. -/
example : admits Fun.xor Fun.zero Fun.xor 0 ab [b] = true ∧
    admits Fun.xor Fun.zero Fun.xor 0 ab [bc] = true ∧
    admits Fun.xor Fun.zero Fun.xor 0 ab [c] = false ∧
    admits Fun.xor Fun.zero Fun.xor 0 ab [ab] = false ∧
    admits Fun.xor Fun.zero Fun.xor 0 c [bc] = false ∧
    admits Fun.xor Fun.zero Fun.xor 1 bc [ab] = false := by decide +kernel

/-! ### The traces -/

/-- The attacker receives `~a⊕~b`, `~b⊕~c` and `~c`. -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]), (TextbookAttacker.fr S, vals [c]),
   (Leak, vals [a, b, c]),
   (AttackerRules.irecv S, vals [ab]), (AttackerRules.irecv S, vals [bc]),
   (AttackerRules.irecv S, vals [c])]

/-- **Two xor deconstructions in a row**: `d_xor_0(~a⊕~b, ~b⊕~c)`, which concludes `~a⊕~c`, and
`d_xor_0(~a⊕~c, ~c)` on it; the attacker sends `~a`. -/
def twice : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.coerce S, vals [bc]),
   (AttackerRules.kdTheory S .xor 0 (by decide), vals [ab, bc]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.kdTheory S .xor 0 (by decide), vals [ac, c]),
   (AttackerRules.coerce S, vals [a]),
   (AttackerRules.isend S, vals [a])])

/-- **A deconstruction of a single name**: `d_xor_0(~c, ~b⊕~c)`, which concludes `~b`. -/
private def unadmitted : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.coerce S, vals [bc]),
   (AttackerRules.kdTheory S .xor 0 (by decide), vals [c, bc])])

/-- **The rules Tamarin does not have**: `ku_xor(~a⊕~b, ~b⊕~c)`, which cancels `~b`,
`ku_xor(~a⊕~b, ~a⊕~b)`, which cancels to `zero`, and `d_xor_1(~a⊕~b, ~b⊕~c)`. -/
private def extra : GDetailedTrace S := registry.traceOf (received ++
  [(AttackerRules.coerce S, vals [ab]), (AttackerRules.coerce S, vals [bc]),
   (AttackerRules.kuApply S .xor (by decide), vals [ab, bc]),
   (AttackerRules.kuApply S .xor (by decide), vals [ab, ab]),
   (AttackerRules.kdTheory S .xor 1 (by decide), vals [ab, bc])])

/-- The three are traces, and none meets the criterion. -/
example : (registry.replayFrom initialState twice).isSome = true ∧
    (registry.replayFrom initialState unadmitted).isSome = true ∧
    (registry.replayFrom initialState extra).isSome = true := by decide +kernel

example : ¬ normalDeduction requirements.tests twice ∧
    ¬ normalDeduction requirements.tests unadmitted ∧
    ¬ normalDeduction requirements.tests extra := by
  decide +kernel

/-- **Both keys from the received terms.**  The first deconstruction stays: it reads a received
sum, and its key shares `~b` with it.  The second reads what the first concluded; its
counterpart rebuilds `~a` from the leaves of `~a⊕~c` and `~c`, the received `~a⊕~b`, `~b⊕~c` and
`~c`: `d_xor_0(~b⊕~c, ~c)` concludes `~b`, and `d_xor_0(~a⊕~b, ~b)` concludes `~a`. -/
example : names (requirements.eliminate twice) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "coerce", "d_xor_0", "coerce",
      "d_xor_0", "coerce", "d_xor_0", "coerce", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate twice)).isSome = true ∧
    (requirements.eliminate twice).kuFreeLabels = twice.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate twice) := by decide +kernel

/-- **A deconstruction of the received sum instead**: `d_xor_0(~b⊕~c, ~c)` concludes `~b`, after
a `coerce` of `~c`.  The `coerce` of `~b⊕~c` goes: nothing reads it as `KU` now. -/
example : names (requirements.eliminate unadmitted) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "coerce", "d_xor_0"] := by
  decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate unadmitted)).isSome = true ∧
    normalDeduction requirements.tests (requirements.eliminate unadmitted) := by decide +kernel

/-- **What cancels is deconstructed, or built as `zero`**: `~a⊕~c` by `d_xor_0(~a⊕~b, ~b⊕~c)`,
after a `coerce` of the key, `zero` by `ku_zero`; the deconstruction at the second argument
concludes what is known, and the `coerce` of `~a⊕~b` goes. -/
example : names (requirements.eliminate extra) =
    ["fr", "fr", "fr", "Leak", "irecv", "irecv", "irecv", "coerce", "d_xor_0", "ku_zero"] := by
  decide +kernel

example : (registry.replayFrom initialState (requirements.eliminate extra)).isSome = true ∧
    (requirements.eliminate extra).kuFreeLabels = extra.kuFreeLabels ∧
    normalDeduction requirements.tests (requirements.eliminate extra) := by decide +kernel

/-! ### The theorems on a trace -/

theorem twice_valid : registry.ValidTrace twice :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The counterpart is a valid trace that meets the criterion, and normal construction's, with
the labels of the original: the attacker sends `~a` in both. -/
example : registry.ValidTrace (requirements.eliminate twice) ∧
    normalDeduction requirements.tests (requirements.eliminate twice) ∧
    normalConstructionCriterion requirements.normal.inT (requirements.eliminate twice) ∧
    (requirements.eliminate twice).kuFreeLabels = twice.kuFreeLabels :=
  have hv := requirements.eliminate_valid twice_valid
  ⟨hv, requirements.eliminate_criterion twice_valid,
    requirements.normalConstruction_of_normalDeduction hv.1
      (requirements.eliminate_criterion twice_valid),
    requirements.kuFreeLabels_eliminate twice_valid⟩

/-! ### The criterion among the model's criteria -/

abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- **The traces the model's criteria keep**: normal construction, normal deduction right after
it, no coerced pair, the merges, no step of the deconstruction rule at the second argument of
`⊕`, and deconstruction before construction with fresh names (`DeductionOrderXor.lean`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction requirements.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion [] dt ∧ ForbiddenDeconstruction.criterion (fun _ => false) dt :=
  Builtin.nonRedundant_iff

/-- The checker's evidence for them: eager splitting of `pair`, the merges, and the normal-form
condition up to the arrangement of the summands on the construction nodes of `⊕`. -/
example : Refutation.Checker.ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] ∧
    Refutation.Checker.ReductionEvidence.kuUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.kdUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.constructionNormal (R := criteria) = [] ∧
    Refutation.Checker.ReductionEvidence.constructionNormalAC (R := criteria) = [.xor] := by
  decide

/-- **The criteria's elimination on the three traces** has the steps of normal deduction's. -/
example : names (criteria.eliminate twice) = names (requirements.eliminate twice) ∧
    names (criteria.eliminate unadmitted) = names (requirements.eliminate unadmitted) ∧
    names (criteria.eliminate extra) = names (requirements.eliminate extra) := by decide +kernel

/-- The same from the elimination's specification: a valid trace the criteria keep, with the
labels of the original. -/
theorem eliminate_twice : registry.ValidTrace (criteria.eliminate twice) ∧
    criteria.NonRedundant (criteria.eliminate twice) ∧
    (criteria.eliminate twice).kuFreeLabels = twice.kuFreeLabels :=
  criteria.eliminate_spec twice twice_valid

end Names

/-! ## The forbidden patterns -/

namespace Patterns

open XorNames Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
def xorP (a b : S.GTermPattern) : S.GTermPattern := .func .xor [a, b]
private def hP (a : S.GTermPattern) : S.GTermPattern := .func .h [a]
private def zeroP : S.GTermPattern := .func .zero []

/-- The model's patterns: normal construction's, normal deduction's six, pairing's, the
second argument's and fresh names'. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "kdUnadmittedKey", "kuSharedSummand", "illegalCoerce", "kdSecondArgument", "kdFresh"] := rfl

/-- The patterns that close a context, by name. -/
private def closing (ctx : Ctx S) : List String :=
  (criteria.patterns.filter (·.check (.of ctx) ctx)).map (·.name)

/-- A node of the deconstruction rule of `f` at position `i`, at `#s`. -/
def dAt (f : Fun) (i : Nat) (inst : List S.GTermPattern) (s : TimeMetaId)
    (hf : S.isDestructor f = false := by decide) : Ctx S :=
  [.node s ⟨AttackerRules.kdTheory S f i hf, inst⟩]

/-- A node of the construction rule of `f`, at `#s`. -/
private def kuAt (f : Fun) (inst : List S.GTermPattern) (s : TimeMetaId)
    (hf : S.isDestructor f = false := by decide) : Ctx S :=
  [.node s ⟨AttackerRules.kuApply S f hf, inst⟩]

/-! ### `kdUnadmittedRule` -/

/-- **A step of the rule without an admitted instance**: the rule at the second argument of `⊕`
(`d_xor_1`), whatever its arguments; the second argument's own pattern closes it too. -/
example : closing (dAt .xor 1 [mv 0, mv 1] ⟨1⟩) = ["kdUnadmittedRule", "kdSecondArgument"] := by
  decide +kernel

/-- **Not `d_xor_0`**, on arguments of which the context says nothing. -/
example : closing (dAt .xor 0 [mv 0, mv 1] ⟨1⟩) = [] := by decide +kernel

/-! ### `kdUnadmittedPremise` -/

/-- **`d_xor_0` of a term with at most one summand**: a fresh name, a public name, the constant
`'c'`, a hash, a metavariable the context's equations define as a hash, and `zero`.  This is the
first link of a chain from a received nonce. -/
example : ∀ ctx ∈ [
    .termCondition (.isFresh (mv 0)) :: dAt .xor 0 [mv 0, mv 2] ⟨1⟩,
    dAt .xor 0 [hP (mv 0), mv 2] ⟨1⟩,
    Constraint.eqTerm (mv 5) (hP (mv 0)) :: dAt .xor 0 [mv 5, mv 2] ⟨1⟩],
    closing ctx = ["kdUnadmittedPremise"] := by decide +kernel

/-- Where the term has no fresh name and no variable but public ones, fresh names' `kdFresh`
closes the context too, on the step's `KD` premise; `zero`, which no key cancels part of,
`kdUnadmittedKey` too. -/
example : ∀ ctx ∈ [
    .termCondition (.isConst (mv 0)) :: dAt .xor 0 [mv 0, mv 2] ⟨1⟩,
    dAt .xor 0 [.const "c", mv 2] ⟨1⟩],
    closing ctx = ["kdUnadmittedPremise", "kdFresh"] := by decide +kernel
example : closing (dAt .xor 0 [zeroP, mv 2] ⟨1⟩) =
    ["kdUnadmittedPremise", "kdUnadmittedKey", "kdFresh"] := by decide +kernel

/-- **Not what may be a sum**: `?0⊕?1`, a sum of two names, and a metavariable without a sort. -/
example : ∀ ctx ∈ [
    dAt .xor 0 [xorP (mv 0) (mv 1), mv 2] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: .termCondition (.isFresh (mv 1)) ::
      dAt .xor 0 [xorP (mv 0) (mv 1), mv 2] ⟨1⟩,
    dAt .xor 0 [mv 0, mv 2] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-! ### `kdTwice` -/

/-- Two xor deconstructions in a row: `d_xor_0` on `?0⊕?1` at `#1`, and `d_xor_0` at `#2`. -/
def after (link : List (Constraint S)) : Ctx S :=
  dAt .xor 0 [xorP (mv 0) (mv 1), mv 2] ⟨1⟩ ++ dAt .xor 0 [mv 3, mv 4] ⟨2⟩ ++ link

/-- `d_xor_0` at `#1` supplies the `KD` premise of `d_xor_0` at `#2`. -/
def twiceCtx : Ctx S := after [.edge ⟨1⟩ 0 ⟨2⟩ 0]

/-- **An edge from the conclusion of `d_xor_0` into the `KD` premise of `d_xor_0`**: Tamarin's
`forbiddenEdge` for `d_xor`. -/
example : closing twiceCtx = ["kdTwice"] := by decide +kernel

/-- **Not two `d_xor_0` steps the context only orders.** -/
example : closing (after [Constraint.ltIdx ⟨1⟩ ⟨2⟩]) = [] := by decide +kernel

/-! ### `kuCancels` -/

/-- **A construction whose arguments cancel**: `ku_xor` with `zero`, of a term with itself, and
of a name with a sum that has it once among summands apart from it (a hash, by its head).  All but
the second `kuSharedSummand` closes too. -/
example : ∀ ctx ∈ [
    kuAt .xor [zeroP, mv 1] ⟨1⟩,
    kuAt .xor [mv 1, zeroP] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: kuAt .xor [mv 0, xorP (hP (mv 1)) (mv 0)] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: kuAt .xor [xorP (mv 0) (hP (mv 1)), mv 0] ⟨1⟩],
    closing ctx = ["kuCancels", "kuSharedSummand"] := by decide +kernel
example : closing (kuAt .xor [mv 1, mv 1] ⟨1⟩) = ["kuCancels"] := by decide +kernel

/-- **Not a construction that may be normal**: on metavariables without a sort; a name with a
sum whose other summand may be a sum that has the name (`?1 = ~?0 ⊕ ~x`); a name with a sum of
two hashes. -/
example : ∀ ctx ∈ [
    kuAt .xor [mv 0, mv 1] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: kuAt .xor [mv 0, xorP (mv 0) (mv 1)] ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: kuAt .xor [mv 0, xorP (hP (mv 1)) (hP (mv 2))] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-- A step of `ku_f` at `#s`, as a reduction that adds it records it: its node, and the `KU` of
the application it logs. -/
private def kuLog (f : Fun) (inst : List S.GTermPattern) (s : TimeMetaId)
    (hf : S.isDestructor f = false := by decide) : Ctx S :=
  kuAt f inst s hf ++ [Constraint.observed (.KU (.func f inst)) s]

/-- **A construction that concludes no sum**: `ku_xor` whose sum the context equates with
`zero`.  A normal sum has two summands; equated with a fresh name, normal construction's pattern
closes it too. -/
example : closing (Constraint.eqTerm (xorP (mv 1) (mv 2)) zeroP :: kuLog .xor [mv 1, mv 2] ⟨1⟩) =
      ["kuCancels"] ∧
    closing (.termCondition (.isFresh (mv 0)) ::
      Constraint.eqTerm (xorP (mv 1) (mv 2)) (mv 0) :: kuLog .xor [mv 1, mv 2] ⟨1⟩) =
      ["kuOffLayer", "kuCancels"] := by decide +kernel

/-- **Not a construction that may conclude a sum**: equated with a sum, or with a metavariable
without a sort. -/
example : ∀ ctx ∈ [
    Constraint.eqTerm (xorP (mv 1) (mv 2)) (xorP (mv 3) (mv 4)) :: kuLog .xor [mv 1, mv 2] ⟨1⟩,
    Constraint.eqTerm (xorP (mv 1) (mv 2)) (mv 0) :: kuLog .xor [mv 1, mv 2] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/-! ### `kdUnadmittedKey` -/

/-- `d_xor_0` on the received sum `p` and the key `k`, with the context's facts `fs`. -/
private def keyCtx (p k : S.GTermPattern) (fs : Ctx S) : Ctx S := fs ++ dAt .xor 0 [p, k] ⟨1⟩

/-- The metavariables `ms` sorted fresh. -/
private def fr (ms : List Nat) : Ctx S := ms.map fun m => .termCondition (.isFresh (mv m))

/-- `?i` and `?j` differ. -/
private def ne (i j : Nat) : Constraint S := .formula (.atom false (.mEq (mv i) (mv j)))

/-- **A key that cancels all of the received sum, or none of it**, with equal summands cancelled
and every summand of the sum equal to or apart from every summand of the key: the one-time pad's
`~m ⊕ ~k` with the key `~x ⊕ ~m ⊕ ~k`; `~a ⊕ ~b` with `~a ⊕ ~b ⊕ h(?5)`, with a third name, and
with a hash, apart by its head whether or not `~a` and `~b` are equal; and the key `zero`.  A key
that is the sum, whatever it is, too; the step then concludes `zero`, which `kdFresh` closes. -/
example : ∀ ctx ∈ [
    keyCtx (xorP (mv 4) (mv 5)) (xorP (xorP (mv 0) (mv 4)) (mv 5))
      (fr [0, 4, 5] ++ [ne 0 4, ne 0 5, ne 4 5]),
    keyCtx (xorP (mv 1) (mv 2)) (xorP (xorP (mv 1) (mv 2)) (hP (mv 5))) (fr [1, 2] ++ [ne 1 2]),
    keyCtx (xorP (mv 1) (mv 2)) (mv 3) (fr [1, 2, 3] ++ [ne 1 2, ne 1 3, ne 2 3]),
    keyCtx (xorP (mv 1) (mv 2)) (hP (mv 5)) (fr [1, 2]),
    keyCtx (xorP (mv 7) (mv 8)) zeroP []],
    closing ctx = ["kdUnadmittedKey"] := by decide +kernel
example : closing (keyCtx (mv 7) (mv 7) []) = ["kdUnadmittedKey", "kdFresh"] := by
  decide +kernel

/-- **Equal summands cancel**: `~a ⊕ ~b` with `~a ⊕ ~a ⊕ ~b`, which is `~b`, is admitted.  The
context's reading of a node already cancels them where it takes the term's normal form; the test
itself does not rely on that. -/
example : unadmittedKey Fun.xor Fun.zero Names.requirements.normal.inT registry.theory
    (fun q => [mv 1, mv 2].contains q) [(mv 1, mv 2)] (xorP (mv 1) (mv 2))
    (xorP (xorP (mv 1) (mv 1)) (mv 2)) = false := by decide +kernel

/-- **The other conditions, without each of which a key Tamarin admits would close the context**:
* every summand of the sum is equal to or apart from every one of the key: `~a ⊕ ~b` with
  `~c`, which may be `~b`;
* a negated equation parts atoms only: `~a ⊕ ~b` with `?3 ≠ ~a, ~b`, which may be `~a ⊕ ~x`, and
  `~a ⊕ ?3` with `~b ≠ ~a, ?3`, where `?3` may be `~b ⊕ ~x`;
* and the key that cancels part of the sum and keeps part of it: `~a ⊕ h(?5)` with `~a`. -/
example : ∀ ctx ∈ [
    keyCtx (xorP (mv 1) (mv 2)) (mv 3) (fr [1, 2, 3] ++ [ne 1 2, ne 1 3]),
    keyCtx (xorP (mv 1) (mv 2)) (mv 3) (fr [1, 2] ++ [ne 1 2, ne 1 3, ne 2 3]),
    keyCtx (xorP (mv 1) (mv 3)) (mv 2) (fr [1, 2] ++ [ne 1 2, ne 3 2]),
    keyCtx (xorP (mv 1) (hP (mv 5))) (mv 1) (fr [1])],
    closing ctx = [] := by decide +kernel

/-! #### Two applications of argument-wise symbols -/

/-- `<a, b>`. -/
private def pairP (a b : S.GTermPattern) : S.GTermPattern := .func .pair [a, b]
/-- `fst(a)`. -/
private def fstP (a : S.GTermPattern) : S.GTermPattern := .func .fst [a]

/-- The carrier normalizes `pair` argument-wise, and `fst` not. -/
example : registry.theory.argwise .pair = true ∧ registry.theory.argwise .fst = false := by
  decide +kernel

/-- The xor pair gap's key (`Test/Attacker/XorGap.lean`): `~m ⊕ <~s, ~t>` with
`~m ⊕ <~s, ~t> ⊕ <?5, ?6>`. -/
private def gapKey (fs : Ctx S) : Ctx S :=
  keyCtx (xorP (mv 1) (pairP (mv 2) (mv 3)))
    (xorP (xorP (mv 1) (pairP (mv 2) (mv 3))) (pairP (mv 5) (mv 6))) (fr [1, 2, 3] ++ fs)

/-- **Two pairs differ where two arguments at one position do**, by a negated equation, whatever
the arguments' shapes, or in turn as pairs: the gap's key cancels all of the sum where `?5 ≠ ~s`
or `?6 ≠ ~t`; and `<<?5, ~t>, ~u>` cancels none of `~m ⊕ <<~s, ~t>, ~u>` where `?5 ≠ ~s`. -/
example : ∀ ctx ∈ [gapKey [ne 5 2], gapKey [ne 6 3],
    keyCtx (xorP (mv 1) (pairP (pairP (mv 2) (mv 3)) (mv 4))) (pairP (pairP (mv 5) (mv 3)) (mv 4))
      (fr [1, 2, 3, 4] ++ [ne 5 2])],
    closing ctx = ["kdUnadmittedKey"] := by decide +kernel

/-- **Not without such arguments, and not under a symbol normalized otherwise**: the gap's key
alone, which is `~m` where `?5 = ~s` and `?6 = ~t`; and `~a ⊕ <<?1, ~c>, ~d>` with `<fst(?3), ~d>`
or the other way round, `?1 ≠ ?3`, where `?3 = <<~b, ~c>, ~e>` and `?1 = ~b` make the key the
sum's second summand, which it cancels, keeping `~a`. -/
example : ∀ ctx ∈ [gapKey [],
    keyCtx (xorP (mv 0) (pairP (pairP (mv 1) (mv 2)) (mv 4))) (pairP (fstP (mv 3)) (mv 4))
      (fr [0, 2, 4] ++ [ne 1 3]),
    keyCtx (xorP (mv 0) (pairP (fstP (mv 3)) (mv 4))) (pairP (pairP (mv 1) (mv 2)) (mv 4))
      (fr [0, 2, 4] ++ [ne 1 3])],
    closing ctx = [] := by decide +kernel

/- **The search splits the arguments** of the gap's two pairs, `?5 = ~s` and `?6 = ~t`, and
nothing once one pair of them is known distinct. -/
#guard (Tamalean.Engine.Refutation.Search.splitEqMoves registry (gapKey [])).length == 2
#guard (Tamalean.Engine.Refutation.Search.splitEqMoves registry (gapKey [ne 5 2])).length == 0

/-! ### `kuSharedSummand` -/

/-- **A construction whose arguments share a summand**, with equal summands cancelled, apart from
every other summand of each: `~8 ⊕ ~9` with `~1 ⊕ ~8 ⊕ ~9`, where `~8` is apart from `~1` and
`~9`, as where the attacker would build `~1` from a new session's output and its sum with `~1`;
and an argument with no summand left, `~1 ⊕ ~1`, which `kuCancels` closes too. -/
example : closing (fr [1, 8, 9] ++ [ne 8 9, ne 8 1] ++ kuAt .xor [xorP (mv 8) (mv 9),
      xorP (xorP (mv 1) (mv 8)) (mv 9)] ⟨1⟩) = ["kuSharedSummand"] := by decide +kernel
example : closing (fr [1] ++ kuAt .xor [xorP (mv 1) (mv 1), mv 2] ⟨1⟩) =
    ["kuCancels", "kuSharedSummand"] := by decide +kernel

/-- **Not where the shared name may cancel**: `~8` with `~1 ⊕ ~2 ⊕ ~8`, where `~8 = ~1` makes
them `~1` and `~2`, a normal sum; or a summand that may be anything. -/
example : ∀ ctx ∈ [
    fr [1, 2, 8] ++ [ne 1 2] ++ kuAt .xor [mv 8, xorP (xorP (mv 1) (mv 2)) (mv 8)] ⟨1⟩,
    fr [8, 9] ++ [ne 8 9] ++ kuAt .xor [xorP (mv 8) (mv 9),
      xorP (xorP (mv 1) (mv 8)) (mv 9)] ⟨1⟩],
    closing ctx = [] := by decide +kernel

/- **The search splits the shared fresh names** against the other fresh summands, here `~8` and
`~9` against each other and against `~1`, and nothing once all are known distinct. -/
#guard (Tamalean.Engine.Refutation.Search.splitEqMoves registry (fr [1, 8, 9] ++
  kuAt .xor [xorP (mv 8) (mv 9), xorP (xorP (mv 1) (mv 8)) (mv 9)] ⟨1⟩)).length == 3
#guard (Tamalean.Engine.Refutation.Search.splitEqMoves registry (fr [1, 8, 9] ++
  [ne 8 9, ne 8 1, ne 9 1] ++
  kuAt .xor [xorP (mv 8) (mv 9), xorP (xorP (mv 1) (mv 8)) (mv 9)] ⟨1⟩)).length == 0

/-! ### In a plan, and on a trace -/

/-- **The plan checker closes a leaf hinted to each of the first four**, on the context with
its nodes. -/
example : checkLeafPlan registry D (dAt .xor 1 [mv 0, mv 1] ⟨1⟩)
      (.leaf (.closer (.pattern 1) [0])) = some [] ∧
    checkLeafPlan registry D (dAt .xor 0 [hP (mv 0), mv 2] ⟨1⟩)
      (.leaf (.closer (.pattern 2) [0])) = some [] ∧
    checkLeafPlan registry D twiceCtx (.leaf (.closer (.pattern 3) [0, 1, 2])) = some [] ∧
    checkLeafPlan registry D (kuAt .xor [zeroP, mv 1] ⟨1⟩)
      (.leaf (.closer (.pattern 4) [0])) = some [] := by
  decide +kernel

/-- **No valid trace the criteria keep realizes two xor deconstructions in a row**
(`NamedCloser.check_sound` on the pattern). -/
theorem twice_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt twiceCtx := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 3) (by decide +kernel) h

/-! ### The normal-form condition of a construction at `⊕` -/

/-- The construction rule `ku_xor`'s node at `#0`. -/
private def kuXorCtx : Ctx S := kuAt .xor [mv 0, mv 1] ⟨0⟩

/-- **Accepted over xor's carrier, which records a group and has no table of variants**: one
case, with the node's conclusion in normal form up to the arrangement of its summands. -/
example : checkReductionR registry D kuXorCtx (.constructionNormal ⟨0⟩) =
    some [.irreducibleAC (xorP (mv 0) (mv 1)) :: kuXorCtx] := by decide

/-- …which closes the case where the sum is a fresh name (`irreducibleHead`). -/
example : checkLeafPlan registry D
    (.termCondition (.isFresh (mv 2)) :: Constraint.eqTerm (xorP (mv 0) (mv 1)) (mv 2) ::
      kuXorCtx)
    (.reduce (.constructionNormal ⟨0⟩) [.leaf (.closer .irreducibleHead [0, 1, 2])]) = some [] := by
  decide

end Patterns

/-! ## A search the patterns close -/

tamarin_theory XorHash
builtins: xor, hashing
rule Gen: [Fr(~x)] --[Secret(~x)]-> [Out(h(~x))]
end

namespace Chains

open XorHash

/-! The search with the rules alone: the model's source table, which the frontend registers and
the tactics read, has the entry of a fresh name, computed with the same criteria, whose patterns
close these cases inside it; with it, the plan reads the entry and has five nodes. -/

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 16 nodes, 9 leaves, all by a reflected closer: sortedClash ×4, forbidden pattern 2 ×1, forbidden pattern 1 ×1, sortConflict ×1, freshTwiceClash ×1, forbidden pattern 0 ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, solvePremise 2, chainStep 1, openExistsAction 1, substitute 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **The secrecy of a name the attacker sees only under a hash**, in a model over xor.  The
attacker's `KU(~x)` has no source, so the search solves it by the rules: `ku_xor` and `ku_zero`
conclude no fresh name (`kuOffLayer`), and the `coerce` reads a `KD` that a chain from the
received `h(~x)` supplies.  The chain's first link is its end, which equates `h(~x)` with a fresh
name, or a deconstruction: `d_xor_1` has no admitted instance (`kdUnadmittedRule`), and `h(~x)`
has one summand (`kdUnadmittedPremise`, for `d_xor_0`).  Without the patterns the chain went on
through `d_xor_0`, from `h(~x) ⊕ ?k`: the chain's end solved for the key, `h(~x) ⊕ ~x`, whose
`KD` the search took from another output, one hash larger each round, until it ran out of
fuel. -/
theorem name_secret : model.Holds (tamarinFormula
    All x #i. Secret(x) @ #i ==> not (Ex #j. K(x) @ #j)) := by
  certify

end Chains

/-! ## The one-time pad -/

tamarin_theory OneTimePad
builtins: xor
rule Send: [Fr(~k), Fr(~m)] --[Secret(~m)]-> [Out(~m ⊕ ~k)]
end

namespace Pad

open OneTimePad

/-- **The one-time pad keeps its message secret.**  The attacker's `KD(~m)` comes through
`d_xor_0` from the received `~m' ⊕ ~k'` with a key that the search solves for, `~x ⊕ ~m' ⊕ ~k'`
among others: where the names are pairwise distinct, the key cancels all of the received sum
(`kdUnadmittedKey`), and where two are equal, the fresh names' and the theory's closers close
the case.  Without the pattern and the search's splits on those names it runs out of fuel. -/
theorem secret : model.Holds (tamarinFormula
    All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify

end Pad

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.closure,
      ``Tamalean.Metatheory.Theories.Xor.Local.leaves_spec,
      ``Tamalean.Metatheory.Theories.Xor.Local.sumBlock_spec,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.requirements,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.patterns,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.eliminate_valid,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.eliminate_criterion,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.kuFreeLabels_eliminate,
      ``Tamalean.Metatheory.Theories.Xor.DeductionCarrier.normal_xor_acCanon,
      ``Tamalean.Metatheory.Theories.Xor.deductionCarrier_withDestructors,
      ``XorNames.registryNormalDeduction, ``XorHash.registryNormalDeduction,
      ``Names.twice_valid, ``Names.eliminate_twice, ``Patterns.twice_unrealized,
      ``Chains.name_secret, ``Pad.secret] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.NormalDeductionXor
