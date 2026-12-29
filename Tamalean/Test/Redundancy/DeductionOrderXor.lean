module

public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Examples.Xor.Model
meta import Tamalean.Test.Redundancy.Pairing
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Examples.Xor.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Deconstruction before construction under xor, end to end

A model over xor with normal deduction has deconstruction before construction (Tamarin's N6) on
top of its criteria, with fresh names in the same criterion, as a model over Diffie–Hellman has
(`Builtin.criteria`): no step concludes `KD t` after a step concluding `KU t`,
and a step concluding `KU t` after a step concluding `KD t` is a `coerce` unless `t` is a pair or
an application of a symbol outside the carrier's gate, as a sum is.  Its first pass answers a `d_xor_0` that reads a sum the attacker built first by xor's block
(`Xor.DeductionRequirements.orderClosure`, `FreshNamesXor.lean`); its second turns a construction
of a term deconstructed before into a `coerce`.  What is checked here, by the kernel:

* **the requirements**, which the frontend emits (`registryDeductionOrder`), and the checker's
  evidence, which orders a deconstruction before a construction;
* **the elimination on a trace**, by `decide +kernel`: a sum the attacker builds after it
  received it, which the criterion keeps and N6 does not, and which the second pass turns into a
  `coerce`;
* **a chain that waits at a message variable, closed** (`Chains`): the secrecy of a name, under a
  protocol that wraps what it receives under a key the attacker has.  The chain from the wrapped
  message ends at the message `x` the protocol received, a message variable, at which the chain
  waits, as Tamarin's chains do; the attacker sent `x`, so its `KU` was logged before the chain's
  step concluded its `KD`, and the ordering closes the leaf by a cycle.  Without the ordering
  `certify` ran out of fuel, unfolding the chains from the protocol's outputs;
* **the repository's models over xor**, which have the criterion;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.DeductionOrderXor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Metatheory.Theories.Xor
  Tamalean.Engine.Theories.Xor

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A protocol that sends sums -/

tamarin_theory XorOrder
builtins: xor
rule Two: [Fr(~a), Fr(~b)] --> [Out(~a), Out(~b), Out(~a ⊕ ~b)]
end

namespace Order

open XorOrder

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev transparent := transparentTerm registry [registryPairingHead]

/-- **The requirements**, as the frontend emits them: normal deduction's, the commutative
criterion's, and that the carrier's commutative symbols are xor's, which the kernel decides. -/
example : registryDeductionOrder =
    registryNormalDeduction.order [registryPairingHead] registryCommutative (by decide +kernel) :=
  rfl

/-- **The traces the model's criteria keep**: those with normal deduction, and deconstruction
before construction with fresh names. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst transparent registry.theory.argwise dt ∧ freshNamesCriterion dt ∧
        GroupSplit.criterion [] dt ∧ ForbiddenDeconstruction.criterion (fun _ => false) dt :=
  Builtin.nonRedundant_iff

/-- The checker's evidence: eager splitting of `pair`, the merges, the ordering, and fresh
names. -/
example : Refutation.Checker.ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] ∧
    Refutation.Checker.ReductionEvidence.kuUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.kdUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.kdBeforeKu (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.freshNames (R := criteria) = true := by decide

def nf (t : Term) : Term := registry.theory.normTerm t
def a : Term := .fresh 0
def b : Term := .fresh 1
def ab : Term := nf (.func Fun.xor [a, b])

/-- The attacker receives `~a`, `~b` and `~a ⊕ ~b`, and then builds `~a ⊕ ~b` from `~a` and `~b`,
and sends it. -/
def rebuilt : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]), (Two, vals [a, b]),
   (AttackerRules.irecv S, vals [a]), (AttackerRules.coerce S, vals [a]),
   (AttackerRules.irecv S, vals [b]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.irecv S, vals [ab]),
   (AttackerRules.kuApply S Fun.xor (by decide), vals [a, b]), (AttackerRules.isend S, vals [ab])]

/-- It is a trace that meets normal deduction and fresh names, and the criterion, but not N6:
`KU(~a ⊕ ~b)` is built after `KD(~a ⊕ ~b)`, by `ku_xor`.  `⊕` is outside the carrier's gate, where
the checker orders the two steps and adds no `coerce`, so the criterion asks for none; N6, the
criterion at the gate of every symbol, does. -/
example : (registry.replayFrom initialState rebuilt).isSome = true ∧
    normalDeduction registryNormalDeduction.tests rebuilt ∧ freshNamesCriterion rebuilt ∧
    registry.theory.argwise Fun.xor = false ∧
    DeconstructionFirst transparent registry.theory.argwise rebuilt ∧
    ¬ DeconstructionFirst transparent (fun _ => true) rebuilt := by decide +kernel

/-- **The construction becomes a `coerce`** of the received sum. -/
example : names (registryDeductionOrder.eliminateAt true rebuilt) =
    ["fr", "fr", "Two", "irecv", "coerce", "irecv", "coerce", "irecv", "coerce", "isend"] := by
  decide +kernel

/-- The model's elimination, which runs those of the criteria before it first, leaves out the
`coerce`s of the names too, whose `KU` the sum's `coerce` does not need. -/
example : names (criteria.eliminate rebuilt) =
    ["fr", "fr", "Two", "irecv", "irecv", "irecv", "coerce", "isend"] := by
  decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate rebuilt)).isSome = true ∧
    (criteria.eliminate rebuilt).kuFreeLabels = rebuilt.kuFreeLabels ∧
    DeconstructionFirst transparent registry.theory.argwise (criteria.eliminate rebuilt) ∧
    freshNamesCriterion (criteria.eliminate rebuilt) := by decide +kernel

private theorem rebuilt_valid : registry.ValidTrace rebuilt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid trace the criteria keep, with the
labels of the original. -/
theorem eliminate_rebuilt : registry.ValidTrace (criteria.eliminate rebuilt) ∧
    criteria.NonRedundant (criteria.eliminate rebuilt) ∧
    (criteria.eliminate rebuilt).kuFreeLabels = rebuilt.kuFreeLabels :=
  criteria.eliminate_spec rebuilt rebuilt_valid

end Order

/-! ## A chain that waits at a message variable -/

tamarin_theory XorWrapped
builtins: xor, symmetric-encryption
rule Setup: [Fr(~k)] --> [!Key(~k), Out(~k)]
rule Wrap: [In(x), !Key(k)] --[Wrapped(x)]-> [Out(senc(x, k))]
rule Sec: [Fr(~s)] --[Secret(~s)]-> []
end

namespace Chains

open XorWrapped

/-! The search with the rules alone: the model's source table, which the frontend registers and
the tactics read, has the entry of a fresh name, computed with the same criteria, whose ordering
closes the chain's case inside it; with it, the plan reads the entry and has six nodes. -/

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 25 nodes, 16 leaves, all by a reflected closer: freshTwiceClash ×2, sortedClash ×7, forbidden pattern 2 ×2, forbidden pattern 1 ×2, cyclicOrder ×1, sortConflict ×1, forbidden pattern 0 ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, chainStep 2, solvePremise 2, kdBeforeKu 1, openExistsAction 1, substitute 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **The secrecy of a name, under a protocol that wraps what it receives**, over xor.  The
`coerce` of `~s` reads a `KD` that a chain from `Wrap`'s output supplies; its first step,
`kd_sdec`, concludes `KD(x)` of the message `x` that `Wrap` received, a message variable, at which
the chain waits.  The attacker sent `x`, so the step that concludes `KD(x)` comes before the
logging of `KU(x)` that `Wrap`'s reception logged, which came before it: a cycle.  Tamarin 1.10.0
verifies the lemma on the model without xor (`chain_wrapped.spthy`), with the same case:
`case d_0_sdec by contradiction /* cyclic */`.  Without the ordering `certify` ran out of fuel,
unfolding the chains from the protocol's outputs. -/
theorem secret : model.Holds (tamarinFormula
    All s #i. Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify

end Chains

/-! ## The repository's models -/

/-- LAK06 and the test models over xor have the criterion. -/
example : Refutation.Checker.ReductionEvidence.kdBeforeKu
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Examples.Xor.LAK06.registry))
      = true := by decide

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.DeductionOrder.answer_spec,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_criterion,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_kept,
      ``Tamalean.Metatheory.DeductionOrder.freshStep,
      ``Tamalean.Metatheory.Builtin.criteria,
      ``Tamalean.Metatheory.Builtin.evidence_sound,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.orderClosure,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.order,
      ``XorOrder.registryDeductionOrder, ``XorOrder.registryDeductionFresh,
      ``XorWrapped.registryDeductionOrder,
      ``Tamalean.Examples.Xor.LAK06.registryDeductionOrder,
      ``Order.eliminate_rebuilt, ``Chains.secret] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.DeductionOrderXor
