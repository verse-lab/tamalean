module

public import Tamalean.Metatheory.Theories.DHGroup.DeductionOrder
public import Tamalean.Examples.DH.Model
public import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Metatheory.Theories.DHGroup.DeductionOrder
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Test.Spthy.DHExponent
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Deconstruction before construction under Diffie–Hellman, end to end

A model over Diffie–Hellman with normal deduction has deconstruction before construction
(Tamarin's N6) on top of its criteria (`Builtin.deductionOrderCriteria`): no step concludes
`KD t` after a step concluding `KU t`, and a step concluding `KU t` after a step concluding
`KD t` is a `coerce` unless `t` is a pair or an application of a symbol at which the carrier is not
argument-wise (`exp`, `mult`, `inv`).  Its elimination is no removal: a deconstruction that
reads a `KD` the attacker built first is answered by the group's block
(`DHGroup.DeductionRequirements.orderClosure`).  What is checked here, by the kernel:

* **the requirements**, which the frontend emits (`registryDeductionOrder`), for the models
  below and for two of the repository's; the criteria they keep, and the checker's evidence,
  which orders a deconstruction before a construction;
* **the elimination on traces**, by `decide +kernel`: its steps, that they replay, their labels
  and the criterion, on
  - an exponentiation the attacker built, echoed by the protocol, received and deconstructed
    with a name of his own (`Echo.echoed`): the reception is dropped, and the deconstruction
    becomes `ku_mult` and `ku_exp`;
  - the same with a key the attacker received, the inverse of a pair (`Echo.hidden`): the
    merged exponent has the pair as an atom, which the criterion's own elimination rebuilds
    from its components, projected from `d_inv_0` of the inverse, and never coerces;
* **a forbidden chain closed** (`Chains`): the secrecy of a name sent under `'g'^·` to a protocol
  that echoes what it receives; the chain from the echo ends at a message the attacker sent, so
  its `KD` comes after its `KU` (Tamarin's `hasForbiddenChain`);
* the theorems on a trace, and the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.DeductionOrder

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A protocol that echoes what it receives -/

tamarin_theory DhEcho
builtins: diffie-hellman
rule Echo: [In(y)] --[Echoed(y)]-> [Out(y)]
rule Hide: [Fr(~n), Fr(~m)] --> [Out(inv(<~n, ~m>))]
end

namespace Echo

open DhEcho

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev transparent := transparentTerm registry [registryPairingHead]

/-- **The requirements**, as the frontend emits them: normal deduction's, the commutative
criterion's, and that the carrier's commutative symbols are the group's, which the kernel
decides; with the Diffie–Hellman table of heads, whose check of the destructions the kernel
decides too, for the impossible-chain closer (`ImpossibleChain`). -/
example : registryDeductionOrder =
    (registryNormalDeduction.order registryCommutative (by decide +kernel)
      [registryPairingHead]).withChains
      (registryNormalDeduction.chainHeads (by decide +kernel)
        (Tamalean.Metatheory.Theories.DHGroup.headsLaw_withDestructors _ _ _ _)) :=
  rfl

/-- **The traces the model's criteria keep**: those with normal deduction, and deconstruction
before construction, here with fresh names in the same criterion (`DeductionFresh.lean`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst transparent registry.theory.argwise dt ∧ freshNamesCriterion dt ∧
        GroupSplit.criterion (Tamalean.Metatheory.Theories.DHGroup.splitGroups registry theorySymbols) dt ∧
        ForbiddenDeconstruction.criterion
          (Tamalean.Metatheory.Theories.DHGroup.forbiddenExp theorySymbols registryNormalDeduction.tests.inT)
          dt :=
  Builtin.nonRedundant_iff

/-- The checker's evidence: eager splitting of `pair`, the merges, and the ordering. -/
example : Refutation.Checker.ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] ∧
    Refutation.Checker.ReductionEvidence.kuUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.kdUnique (R := criteria) = true ∧
    Refutation.Checker.ReductionEvidence.kdBeforeKu (R := criteria) = true := by decide

def nf (t : Term) : Term := registry.theory.normTerm t
def a : Term := .fresh 0
def b : Term := .fresh 1
def g : Term := .const "g"
def ga : Term := nf (.func Fun.exp [g, a])
def gab : Term := nf (.func Fun.exp [ga, b])

/-! ### An exponentiation the attacker built, echoed -/

/-- The attacker builds `'g'^~a` and sends it; the protocol echoes it; he receives it, takes
`d_exp_0('g'^~a, ~b)` with a name of his own, coerces the result and sends it. -/
def echoed : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [a]), (AttackerRules.genFresh S, vals [a]),
   (AttackerRules.pub S, vals [g]), (AttackerRules.kuApply S Fun.exp (by decide), vals [g, a]),
   (AttackerRules.isend S, vals [ga]), (Echo, vals [ga]), (AttackerRules.irecv S, vals [ga]),
   (TextbookAttacker.fr S, vals [b]), (AttackerRules.genFresh S, vals [b]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [ga, b]),
   (AttackerRules.coerce S, vals [gab]), (AttackerRules.isend S, vals [gab])]

/-- It is a trace that meets normal deduction, but not the criterion: it receives `'g'^~a` after
building it. -/
example : (registry.replayFrom initialState echoed).isSome = true ∧
    normalDeduction registryNormalDeduction.tests echoed ∧
    ¬ DeconstructionFirst transparent registry.theory.argwise echoed := by decide +kernel

/-- **The reception is dropped, and the deconstruction becomes constructions**: `'g'^~a` was
built by `ku_exp('g', ~a)`, so `ku_mult(~a, ~b)` and `ku_exp('g', ~a*~b)` conclude what
`d_exp_0` did, as `KU`; the `coerce` of it is left out. -/
example : names (criteria.eliminate echoed) = ["fr", "gen_fresh", "pub", "ku_exp", "isend", "Echo", "fr", "gen_fresh", "ku_mult",
      "ku_exp", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate echoed)).isSome = true ∧
    (criteria.eliminate echoed).kuFreeLabels = echoed.kuFreeLabels ∧
    DeconstructionFirst transparent registry.theory.argwise (criteria.eliminate echoed) := by
  decide +kernel

private theorem echoed_valid : registry.ValidTrace echoed :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid trace the criteria keep, with the
labels of the original. -/
theorem eliminate_echoed : registry.ValidTrace (criteria.eliminate echoed) ∧
    criteria.NonRedundant (criteria.eliminate echoed) ∧
    (criteria.eliminate echoed).kuFreeLabels = echoed.kuFreeLabels :=
  criteria.eliminate_spec echoed echoed_valid

/-! ### An atom of the exponent the attacker knows only inside an inverse of a pair -/

private def n : Term := .fresh 2
private def m : Term := .fresh 3
private def d : Term := .fresh 4
private def inm : Term := nf (.func Fun.inv [.func Fun.pair [n, m]])
private def gd : Term := nf (.func Fun.exp [g, d])
private def r : Term := nf (.func Fun.exp [gd, inm])

/-- The attacker receives `inv(<~n, ~m>)` and coerces it, builds `'g'^~d` and sends it,
receives it back and takes `d_exp_0('g'^~d, inv(<~n, ~m>))`.  The merged exponent
`~d*inv(<~n, ~m>)` has the atom `<~n, ~m>`, which he knows only inside the inverse. -/
private def hidden : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [n]), (TextbookAttacker.fr S, vals [m]), (Hide, vals [n, m]),
   (AttackerRules.irecv S, vals [inm]), (AttackerRules.coerce S, vals [inm]),
   (TextbookAttacker.fr S, vals [d]), (AttackerRules.genFresh S, vals [d]),
   (AttackerRules.pub S, vals [g]), (AttackerRules.kuApply S Fun.exp (by decide), vals [g, d]),
   (AttackerRules.isend S, vals [gd]), (Echo, vals [gd]), (AttackerRules.irecv S, vals [gd]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [gd, inm]),
   (AttackerRules.coerce S, vals [r]), (AttackerRules.isend S, vals [r])]

/-- It is a trace that meets the criteria with normal deduction, but not this one. -/
example : (registry.replayFrom initialState hidden).isSome = true ∧
    normalDeduction registryNormalDeduction.tests hidden ∧ MergedBy GFact.isKU hidden ∧
    MergedBy GFact.isKD hidden ∧
    ¬ DeconstructionFirst transparent registry.theory.argwise hidden := by decide +kernel

/-- **The criterion's own elimination rebuilds the pair, and coerces none**: `d_inv_0` of the
received inverse gives `KD(<~n, ~m>)`, both projections and a `coerce` of each name give the
components, `ku_pair` rebuilds it; `ku_mult` builds the merged exponent (its inverse of the
pair is known), and `ku_exp('g', ·)` concludes what `d_exp_0` did.  The reception of `'g'^~d`
and the `coerce` of the result are left out. -/
example : names (registryDeductionOrder.eliminate hidden) =
    ["fr", "fr", "Hide", "irecv", "coerce", "fr", "gen_fresh", "pub", "ku_exp", "isend", "Echo",
      "d_inv_0", "kd_fst", "coerce", "kd_snd", "coerce", "ku_pair", "ku_mult", "ku_exp",
      "isend"] := by decide +kernel

example : (registry.replayFrom initialState (registryDeductionOrder.eliminate hidden)).isSome =
      true ∧
    (registryDeductionOrder.eliminate hidden).kuFreeLabels = hidden.kuFreeLabels ∧
    DeconstructionFirst transparent registry.theory.argwise
      (registryDeductionOrder.eliminate hidden) ∧
    normalDeduction registryNormalDeduction.tests (registryDeductionOrder.eliminate hidden) ∧
    (registryDeductionOrder.eliminate hidden).all
      (fun st => !transparentCoerce registry [registryPairingHead] st) = true := by
  decide +kernel

end Echo

/-! ## A chain from a message the attacker sent -/

tamarin_theory DhEchoSecret
builtins: diffie-hellman
rule Gen: [Fr(~x)] --[Secret(~x)]-> [Out('g'^~x)]
rule Echo: [In(y)] --[Echoed(y)]-> [Out(y)]
rule Wrap: [In(y), Fr(~n)] --> [Out(<y, ~n>)]
end

namespace Chains

open DhEchoSecret

/-! The search with the rules alone: the model's source table, which the frontend registers and
the tactics read, has the entry of a fresh name, computed with the same criteria, whose ordering
closes the chain's case inside it; with it, the plan reads the entry and has six nodes.  A fresh
name that a chain from `'g'^~x` ends at, an exponentiation sorted fresh, is closed at once
(`variantSortClash`: no variant of the exponentiation makes it a name), where the plan used to split
its definition on the variants (`defVariants`). -/

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 47 nodes, 35 leaves, all by a reflected closer: atomDistinctClash ×1, variantSortClash ×1, forbidden pattern 3 ×1, forbidden pattern 1 ×12, forbidden pattern 2 ×6, cyclicOrder ×2, sortedClash ×6, freshTwiceClash ×2, sortConflict ×1, irreducibleHead ×1, forbidden pattern 0 ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainStep 4, solveAction 3, kdBeforeKu 2, solvePremise 2, substitute 2, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **The secrecy of a name the attacker sees only under `'g'^·`**, with protocols that echo
what they receive, alone or paired with a name.  The `coerce` of `~x` reads a `KD` that a chain
from an echo supplies, which ends at the message `?y` the echo received: the attacker sent it,
so its `KU` was logged before the chain's end concluded its `KD`, which the ordering of
deconstruction before construction forbids (Tamarin's `hasForbiddenChain`).  Without it the
search stopped at that leaf. -/
theorem echo_secret : model.Holds (tamarinFormula
    All x #i. Secret(x) @ #i ==> not (Ex #j. K(x) @ #j)) := by
  certify

end Chains

/-! ## The repository's models -/

/-- `dh_exponent.spthy` and the signed Diffie–Hellman example have the criterion. -/
example : Refutation.Checker.ReductionEvidence.kdBeforeKu
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Spthy.DHExponent.registry))
      = true ∧
    Refutation.Checker.ReductionEvidence.kdBeforeKu
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Examples.DH.Dh.registry)) = true
      := by decide

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.DeductionOrder.answer_spec,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.simulate_spec,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_criterion,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_kept,
      ``Tamalean.Metatheory.DeductionOrder.kuFromKD_spec, ``Tamalean.Metatheory.DeductionOrder.step,
      ``Tamalean.Metatheory.Builtin.deductionOrderCriteria,
      ``Tamalean.Metatheory.Builtin.deductionOrderEvidence_sound,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.orderClosure,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.order,
      ``DhEcho.registryDeductionOrder, ``DhEchoSecret.registryDeductionOrder,
      ``Tamalean.Examples.DH.Dh.registryDeductionOrder,
      ``Tamalean.Test.Spthy.DHExponent.registryDeductionOrder,
      ``Echo.eliminate_echoed, ``Chains.echo_secret] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.DeductionOrder
