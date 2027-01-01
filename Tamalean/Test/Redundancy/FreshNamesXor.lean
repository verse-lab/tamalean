module

public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Test.Redundancy.Pairing
meta import Tamalean.Metatheory.Theories.Xor
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Fresh names under xor, end to end

A model over xor with deconstruction before construction also has Tamarin's forbidden-`KD`
condition (`hasForbiddenKD`): no step concludes `KD t` for a `t` without a fresh name.  As under
Diffie–Hellman the two are one criterion, with one elimination (`DeductionOrder.freshStep`,
`Builtin.criteria`, `DeductionOrderXor.lean`).  Fresh names' own elimination
would remove every step that reads such a `KD`, and `d_xor_0(~n ⊕ 'c', ~n)` reads one with a fresh
name and concludes `KD('c')`; the first pass builds `KU t` from public names instead, where a step
would conclude such a `KD t`.  What is checked here, by the kernel:

* **the requirements**, which the frontend emits (`registryDeductionFresh`), for the models below;
  the criteria they keep, the checker's evidence, which says that they include fresh names, and
  the forbidden patterns, which end with `kdFresh`;
* **traces**, by `decide +kernel`:
  - a public name the protocol sends in clear, received (`irecv`) and coerced, which the
    criterion does not keep;
  - the public component of a pair the protocol sends, projected (`kd_snd`), which it does not
    keep;
  - a sum the protocol sends, whose fresh summand the attacker cancels with the name, which the
    protocol sends too (`d_xor_0(~n ⊕ 'c', ~n)` concludes `KD('c')`), as `hasForbiddenKD`
    forbids the node; the criteria keep a trace with its labels (`RedundancyCriteria.eliminate`);
  - a sum the attacker built and then receives, and deconstructs with a key it received: the
    first pass drops the `KD` of the sum, whose `KU` came first, and answers the deconstruction by
    xor's block, which cancels the common summand of the key by `d_xor_0` on the key, which the
    run has as `KD`, and builds the conclusion by `ku_xor`;
* **the pattern**: a context that records a step concluding `KD` of a public name is closed by
  `kdFresh`, and by no other closer;
* **a lemma on `KU`, in Tamarin's reading**: under a model over xor that sends `h('c')`,
  `KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i` over non-redundant traces, which `certify`
  proves: the `coerce` case of `KU(h('c'))` is closed by `kdFresh`.  Without fresh names the trace
  that receives `h('c')` and coerces it is non-redundant, and it violates the lemma;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.FreshNamesXor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Metatheory.Refutation
  Tamalean.Engine.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Theories.Xor Tamalean.Engine.Theories.Xor

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A protocol that sends public names -/

tamarin_theory XorFresh
builtins: xor
rule Clear: [] --> [Out('c')]
rule Pair: [Fr(~n)] --> [Out(<~n, 'c'>)]
rule Pad: [Fr(~n)] --> [Out(~n ⊕ 'c'), Out(~n)]
rule Three: [Fr(~a), Fr(~b), Fr(~c)] --> [Out(~a), Out(~b), Out(~b ⊕ ~c), Out(~a ⊕ ~b)]
end

namespace Fresh

open XorFresh

/-- Normal deduction's requirements, as the theory gives them to the model. -/
abbrev requirements := Tamalean.Metatheory.Theories.Xor.requirements registryTheoryCriteriaOk

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- **The requirements**, as the theory gives them: fresh names' check of the rules without
the part on the rules that read `KD`, which the kernel decides, the carrier's construction laws,
and xor's law that its normal forms are normal applications. -/
example : FreshNames.constructOkB registry = true := by decide +kernel

/-- **The traces the model's criteria keep**: those with normal deduction, and deconstruction
before construction with fresh names. -/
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

/-- The checker's evidence: eager splitting of `pair`, the merges, the ordering, and fresh
names. -/
example : ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] ∧
    ReductionEvidence.kuUnique (R := criteria) = true ∧
    ReductionEvidence.kdUnique (R := criteria) = true ∧
    ReductionEvidence.kdBeforeKu (R := criteria) = true ∧
    ReductionEvidence.freshNames (R := criteria) = true := by decide

/-- The forbidden patterns: normal construction's, normal deduction's, pairing's, the commutative
criterion's, and fresh names' last. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "kdUnadmittedKey", "illegalCoerce", "kdSecondArgument", "kdFresh"] := by decide +kernel

def nf (t : Term) : Term := registry.theory.normTerm t
def c : Term := .const "c"
def n : Term := .fresh 0
def nc : Term := .func Fun.pair [n, c]
def pad : Term := nf (.func Fun.xor [n, c])
def a : Term := .fresh 1
def b : Term := .fresh 2
def cc : Term := .fresh 3
def ab : Term := nf (.func Fun.xor [a, b])
def bc : Term := nf (.func Fun.xor [b, cc])
def ac : Term := nf (.func Fun.xor [a, cc])

/-! ### A public name in clear -/

/-- The protocol sends `'c'`; the attacker receives it, coerces it and sends it. -/
private def clear : GDetailedTrace S := registry.traceOf
  [(Clear, vals []), (AttackerRules.irecv S, vals [c]), (AttackerRules.coerce S, vals [c]),
   (AttackerRules.isend S, vals [c])]

/-- It is a trace, which concludes `KD('c')`. -/
example : (registry.replayFrom initialState clear).isSome = true ∧
    ¬ freshNamesCriterion clear := by decide +kernel

/-! ### The public component of a pair -/

/-- The protocol sends `<~n, 'c'>`; the attacker receives it, projects `'c'`, coerces it and
sends it. -/
private def pair : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [n]), (Pair, vals [n]), (AttackerRules.irecv S, vals [nc]),
   (AttackerRules.kdApply S ⟨sndAxiom, rfl⟩, vals [n, c]), (AttackerRules.coerce S, vals [c]),
   (AttackerRules.isend S, vals [c])]

example : (registry.replayFrom initialState pair).isSome = true ∧
    ¬ freshNamesCriterion pair := by decide +kernel

/-! ### A pad cancelled -/

/-- The protocol sends `~n ⊕ 'c'` and `~n`; the attacker receives both, coerces the name, takes
`d_xor_0(~n ⊕ 'c', ~n)`, which concludes `KD('c')`, coerces it and sends it. -/
def dxor : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [n]), (Pad, vals [n]), (AttackerRules.irecv S, vals [pad]),
   (AttackerRules.irecv S, vals [n]), (AttackerRules.coerce S, vals [n]),
   (AttackerRules.kdTheory S Fun.xor 0 (by decide), vals [pad, n]),
   (AttackerRules.coerce S, vals [c]), (AttackerRules.isend S, vals [c])]

/-- It is a trace that meets normal deduction, but not fresh names: the deconstruction concludes
`KD('c')`. -/
example : (registry.replayFrom initialState dxor).isSome = true ∧
    normalDeduction requirements.tests dxor ∧ ¬ freshNamesCriterion dxor := by
  decide +kernel

private theorem dxor_valid : registry.ValidTrace dxor :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The criteria keep a valid trace with the labels of `dxor`. -/
theorem eliminate_dxor : ∃ dt', registry.ValidTrace dt' ∧ criteria.NonRedundant dt' ∧
    dt'.kuFreeLabels = dxor.kuFreeLabels :=
  criteria.eliminate dxor dxor_valid

/-! ### A built sum deconstructed: xor's block -/

/-- The protocol sends `~a`, `~b`, `~b ⊕ ~c` and `~a ⊕ ~b`.  The attacker builds `~a ⊕ ~b` from
`~a` and `~b`, then receives it, and receives `~b ⊕ ~c` too, which it coerces; it takes
`d_xor_0(~a ⊕ ~b, ~b ⊕ ~c)`, which concludes `KD(~a ⊕ ~c)`, coerces it and sends it. -/
def built : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [a]), (TextbookAttacker.fr S, vals [b]),
   (TextbookAttacker.fr S, vals [cc]), (Three, vals [a, b, cc]),
   (AttackerRules.irecv S, vals [a]), (AttackerRules.coerce S, vals [a]),
   (AttackerRules.irecv S, vals [b]), (AttackerRules.coerce S, vals [b]),
   (AttackerRules.kuApply S Fun.xor (by decide), vals [a, b]),
   (AttackerRules.irecv S, vals [ab]), (AttackerRules.irecv S, vals [bc]),
   (AttackerRules.coerce S, vals [bc]),
   (AttackerRules.kdTheory S Fun.xor 0 (by decide), vals [ab, bc]),
   (AttackerRules.coerce S, vals [ac]), (AttackerRules.isend S, vals [ac])]

/-- It is a trace that meets normal deduction and fresh names. -/
example : (registry.replayFrom initialState built).isSome = true ∧
    normalDeduction requirements.tests built ∧ freshNamesCriterion built := by
  decide +kernel

/-- The criterion's first pass with xor's block (`orderBlock`), from which its closure is built:
the requirements' `simulateAt` reads the block the closure's statement chooses, which the kernel
does not evaluate. -/
def simulated (dt : GDetailedTrace S) : GDetailedTrace S :=
  DeductionOrder.simulateWith registry true requirements.tests.inT
    requirements.tests.notFollows registryDeductionOrder.closure.forbidden
    (orderBlock registry [registryPairingHead] requirements.constructors) dt

/-- **The first pass drops the reception of the built sum**, whose `KU` came first, and answers
the deconstruction by xor's block: `d_xor_0(~b ⊕ ~c, ~b)` on the received key, which concludes
`KD(~c)`, its `coerce`, and `ku_xor(~c, ~a)`.  No construction gives `KU(~a ⊕ ~c)`: the run knows
`~c` only inside `~b ⊕ ~c`.  The `coerce` of `~a ⊕ ~c` is left out. -/
example : names (simulated built) =
    ["fr", "fr", "fr", "Three", "irecv", "coerce", "irecv", "coerce", "ku_xor", "irecv",
      "coerce", "d_xor_0", "coerce", "ku_xor", "isend"] := by decide +kernel

example : ((simulated built).map fun st =>
    (st.valuation ⟨0⟩, st.valuation ⟨1⟩))[11]? = some (bc, b) := by decide +kernel

/-! ### The pattern -/

abbrev D : CriteriaData S := criteria.checkerData

/-- A step of `irecv` that receives `'c'`, as a chain records it: the node and its conclusion. -/
def recvConst : Ctx S :=
  stepRecord (AttackerRules.irecv S) (fun _ => .const "c") ⟨0⟩

/-- **A step that concludes `KD` of a public name** is forbidden: `kdFresh`, the last pattern,
reads the conclusion `KD('c')`, and no other closer closes the context. -/
example : D.patterns.map (· (.of recvConst) recvConst) =
    [false, false, false, false, false, false, false, false, true] := by decide +kernel
example :
    checkCloserR registry
      { D with patterns := [] }
      recvConst = false := by
  decide +kernel

/-- No valid non-redundant trace realizes it. -/
theorem recvConst_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt recvConst := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 8) (by decide +kernel) h

end Fresh

/-! ## A lemma on `KU` -/

tamarin_theory XorPublish
builtins: xor, hashing
rule Publish: [ ] --> [ Out(h('c')) ]
end

namespace Publish

open XorPublish

/-- Normal deduction's requirements, as the theory gives them to the model. -/
abbrev requirements := Tamalean.Metatheory.Theories.Xor.requirements registryTheoryCriteriaOk

abbrev S := protocolSig

/-- `All #i. KU(h('c')) @ #i ==> Ex #j. KU('c') @ #j & #j < #i`, written as a formula term. -/
abbrev kuHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.KU (.func Fun.h [.const "c"])) ⟨0⟩)
    (.exT ⟨1⟩ (.and (.action (.KU (.const "c")) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))

/-- **`KU(h('c'))` follows `KU('c')` over the non-redundant traces of a model over xor**:
`certify` solves `KU(h('c'))` by the rules that log it, and `kdFresh` closes the `coerce` case,
whose premise `KD(h('c'))` has no fresh name. -/
theorem ku_h_c : ModuloTheory.HoldsNonRedundant registry kuHc := by
  certify

/-- The trace that receives `h('c')` and coerces it logs `KU(h('c'))` and no `KU('c')`.  It meets
normal deduction, but it concludes `KD(h('c'))`, which fresh names rule out. -/
private def received : GDetailedTrace S := registry.traceOf
  [(Publish, vals []), (AttackerRules.irecv S, vals [.func Fun.h [.const "c"]]),
   (AttackerRules.coerce S, vals [.func Fun.h [.const "c"]])]

example : (registry.replayFrom initialState received).isSome = true ∧
    normalDeduction requirements.tests received ∧
    ¬ freshNamesCriterion received := by decide +kernel

end Publish

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.DeductionOrder.answer_spec,
      ``Tamalean.Metatheory.DeductionOrder.GrowsBy.of_extends_single,
      ``Tamalean.Metatheory.DeductionOrder.kdByUnfollowed_iff,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.simulate_spec,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_freshNames,
      ``Tamalean.Metatheory.DeductionOrder.freshStep,
      ``Tamalean.Metatheory.Builtin.criteria,
      ``Tamalean.Metatheory.Builtin.evidence_sound,
      ``Tamalean.Metatheory.Theories.Xor.Local.kuOf_grows,
      ``Tamalean.Metatheory.Theories.Xor.Local.sumBlockKU_spec,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.orderClosure,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.order,
      ``Tamalean.Metatheory.Theories.Xor.CancelCarrier.normalApp_of_normal,
      ``Tamalean.Metatheory.Theories.Xor.xorTop_closed, ``Tamalean.Metatheory.Theories.Xor.xorTop_constructible,
      ``Tamalean.Metatheory.Theories.Xor.xorTop_freshFree,
      ``Tamalean.Metatheory.Theories.Xor.constructionLaws_withDestructors,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.canonical,
      ``Tamalean.Metatheory.Theories.Xor.DeductionRequirements.freshOrder,
      ``XorFresh.registryDeductionFresh, ``XorPublish.registryDeductionFresh,
      ``Fresh.eliminate_dxor, ``Fresh.recvConst_unrealized, ``Publish.ku_h_c] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.FreshNamesXor
