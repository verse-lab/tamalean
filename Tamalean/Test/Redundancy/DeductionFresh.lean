module

public import Tamalean.Metatheory.Theories.DHGroup.FreshNames
public import Tamalean.Examples.DH.Model
public import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Metatheory.Theories.DHGroup.FreshNames
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Test.Spthy.DHExponent
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Fresh names under Diffie–Hellman, end to end

A model over Diffie–Hellman with deconstruction before construction also has Tamarin's
forbidden-`KD` condition (`hasForbiddenKD`): no step concludes `KD t` for a `t` without a fresh
name.  The two are one criterion, with one elimination (`DeductionOrder.freshStep`,
`Builtin.criteria`): where a step would conclude such a `KD t` that the run
does not know, the first pass builds `KU t` from public names instead, and a later step that reads
`KD t` is answered as one whose `KD` premise the run has only as `KU`.  What is checked here, by
the kernel:

* **the requirements**, which the frontend emits (`registryDeductionFresh`), for the models below
  and for two of the repository's; the criteria they keep, the checker's evidence, which says that
  they include fresh names, and the forbidden patterns, which end with `kdFresh`;
* **traces the criterion rules out**, by `decide +kernel`:
  - a public name the protocol sends in clear, received (`irecv`) and coerced;
  - the public component of a pair the protocol sends, projected (`kd_snd`);
  - an exponentiation the protocol sends, raised by the attacker to the inverse of its exponent,
    which the protocol sends too (`d_exp_0('g'^~x, inv(~x))` concludes `KD('g')`), as
    `hasForbiddenKD` forbids the node; the criteria keep a trace with its labels
    (`RedundancyCriteria.eliminate`);
* **the pattern**: a context that records a step concluding `KD` of a public name is closed by
  `kdFresh`, and by no other closer;
* **a lemma on `KU`, in Tamarin's reading**: under a model over Diffie–Hellman that sends
  `h('c')`, `KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i` over non-redundant traces, which
  `certify` proves: the `coerce` case of `KU(h('c'))` is closed by `kdFresh`.  Without fresh names
  the trace that receives `h('c')` and coerces it is non-redundant, and it violates the lemma;
* **a model that keeps the criteria without fresh names**: its rule takes a variable from below
  `exp` alone (`[In(x^e)] --> [Out(x)]`), which Tamarin's well-formedness check reports too: an
  instance of it sends a term with a stuck destructor that no construction builds;
* **a model that has them although its rule has a variable below `exp` alone**: the rule repeats
  the premise subterm whole (`[!Pk(A, 'g'^e)] --> [Out('g'^e)]`), as Tamarin's abstraction
  accepts;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.DeductionFresh

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Metatheory.Refutation
  Tamalean.Engine.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} [Destructors S.toGTermSignature] (dt : GDetailedTrace S) : List String :=
  dt.map (·.lawfulRule.rule.name)

/-! ## A protocol that sends public names -/

tamarin_theory DhFresh
builtins: diffie-hellman
rule Clear: [] --> [Out('c')]
rule Pair: [Fr(~n)] --> [Out(<~n, 'c'>)]
rule Gen: [Fr(~x)] --> [Out('g'^~x), Out(inv(~x))]
end

namespace Fresh

open DhFresh

/-- Normal deduction's requirements, as the theory gives them to the model. -/
abbrev requirements := Tamalean.Metatheory.Theories.DHGroup.requirements registryTheoryCriteriaOk

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev transparent := transparentTerm registry [registryPairingHead]

/-- **The requirements**, as the theory gives them: fresh names' check of the rules without
the part on the rules that read `KD`, which the kernel decides, the carrier's construction laws,
and the group's law that its normal forms are normal applications. -/
example : registryDeductionFresh = fresh registryTheoryCriteriaOk registryTheoryCriteriaFull :=
  rfl

example : FreshNames.constructOkB registry = true := by decide +kernel

/-- **The traces the model's criteria keep**: those with normal deduction, and deconstruction
before construction with fresh names. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction requirements.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst transparent registry.theory.argwise dt ∧ freshNamesCriterion dt ∧
        GroupSplit.criterion (Tamalean.Metatheory.Theories.DHGroup.splitGroups registry theorySymbols) dt ∧
        ForbiddenDeconstruction.criterion
          (Tamalean.Metatheory.Theories.DHGroup.forbiddenExp theorySymbols requirements.tests.inT)
          dt :=
  Builtin.nonRedundant_iff

/-- The checker's evidence: eager splitting of `pair`, the merges, the ordering, and fresh names. -/
example : ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] ∧
    ReductionEvidence.kuUnique (R := criteria) = true ∧
    ReductionEvidence.kdUnique (R := criteria) = true ∧
    ReductionEvidence.kdBeforeKu (R := criteria) = true ∧
    ReductionEvidence.freshNames (R := criteria) = true := by decide

/-- The forbidden patterns: normal construction's, normal deduction's, pairing's, the commutative
criterion's, fresh names', and the impossible-chain closer last, with the Diffie–Hellman table
the frontend gives the model (`ImpossibleChain`). -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain",
      "forbiddenExp"] := by decide +kernel

def nf (t : Term) : Term := registry.theory.normTerm t
private def c : Term := .const "c"
def g : Term := .const "g"
private def n : Term := .fresh 0
def x : Term := .fresh 1
private def nc : Term := .func Fun.pair [n, c]
def gx : Term := nf (.func Fun.exp [g, x])
def ix : Term := nf (.func Fun.inv [x])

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

/-! ### An exponentiation raised to the inverse of its exponent -/

/-- The protocol sends `'g'^~x` and `inv(~x)`; the attacker receives both, coerces the inverse,
takes `d_exp_0('g'^~x, inv(~x))`, which concludes `KD('g')`, coerces it and sends it. -/
def dexp : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [x]), (Gen, vals [x]), (AttackerRules.irecv S, vals [gx]),
   (AttackerRules.irecv S, vals [ix]), (AttackerRules.coerce S, vals [ix]),
   (AttackerRules.kdTheory S Fun.exp 0 (by decide), vals [gx, ix]),
   (AttackerRules.coerce S, vals [g]), (AttackerRules.isend S, vals [g])]

/-- It is a trace that meets the criteria without fresh names, but not this one: the
deconstruction concludes `KD('g')`. -/
example : (registry.replayFrom initialState dexp).isSome = true ∧
    normalDeduction requirements.tests dexp ∧
    DeconstructionFirst transparent registry.theory.argwise dexp ∧
    ¬ freshNamesCriterion dexp := by decide +kernel

/-- The trace itself coerces `inv(~x)` before any `KU(~x)`: the split does not keep it. -/
example : ¬ GroupSplit.criterion (splitGroups registry theorySymbols) dexp := by decide +kernel

/-- Without fresh names the deconstruction stays (`registryDeductionOrder.eliminate`). -/
example : names (registryDeductionOrder.eliminate dexp) =
    ["fr", "Gen", "irecv", "irecv", "coerce", "d_exp_0", "coerce", "isend"] := by decide +kernel

private theorem dexp_valid : registry.ValidTrace dexp :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The criteria keep a valid trace with the labels of `dexp`. -/
theorem eliminate_dexp : ∃ dt', registry.ValidTrace dt' ∧ criteria.NonRedundant dt' ∧
    dt'.kuFreeLabels = dexp.kuFreeLabels :=
  criteria.eliminate dexp dexp_valid

/-! ### The pattern -/

abbrev D : CriteriaData S := criteria.checkerData

/-- A step of `irecv` that receives `'c'`, as a chain records it: the node and its conclusion. -/
def recvConst : Ctx S :=
  stepRecord (AttackerRules.irecv S) (fun _ => .const "c") ⟨0⟩

/-- **A step that concludes `KD` of a public name** is forbidden: `kdFresh`, the eighth pattern,
reads the conclusion `KD('c')`, and no other closer closes the context. -/
example : D.patterns.map (· (.of recvConst) recvConst) =
    [false, false, false, false, false, false, false, true, false, false] := by decide +kernel
example :
    checkCloserR registry
      { D with patterns := [] }
      recvConst = false := by
  decide +kernel

/-- No valid non-redundant trace realizes it. -/
theorem recvConst_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt recvConst := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 7) (by decide +kernel) h

end Fresh

/-! ## A lemma on `KU` -/

tamarin_theory DhPublish
builtins: diffie-hellman, hashing
rule Publish: [ ] --> [ Out(h('c')) ]
end

namespace Publish

open DhPublish

/-- Normal deduction's requirements, as the theory gives them to the model. -/
abbrev requirements := Tamalean.Metatheory.Theories.DHGroup.requirements registryTheoryCriteriaOk

abbrev S := protocolSig

/-- `All #i. KU(h('c')) @ #i ==> Ex #j. KU('c') @ #j & #j < #i`, written as a formula term. -/
abbrev kuHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.KU (.func Fun.h [.const "c"])) ⟨0⟩)
    (.exT ⟨1⟩ (.and (.action (.KU (.const "c")) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))

/-- **`KU(h('c'))` follows `KU('c')` over the non-redundant traces of a model over
Diffie–Hellman**: `certify` solves `KU(h('c'))` by the rules that log it, and `kdFresh` closes the
`coerce` case, whose premise `KD(h('c'))` has no fresh name. -/
theorem ku_h_c : ModuloTheory.HoldsNonRedundant registry kuHc := by
  certify

/-- The trace that receives `h('c')` and coerces it logs `KU(h('c'))` and no `KU('c')`.  It meets
normal deduction and deconstruction before construction, but it concludes `KD(h('c'))`, which
fresh names rule out. -/
private def received : GDetailedTrace S := registry.traceOf
  [(Publish, vals []), (AttackerRules.irecv S, vals [.func Fun.h [.const "c"]]),
   (AttackerRules.coerce S, vals [.func Fun.h [.const "c"]])]

example : (registry.replayFrom initialState received).isSome = true ∧
    normalDeduction requirements.tests received ∧
    DeconstructionFirst (transparentTerm registry [registryPairingHead]) registry.theory.argwise
      received ∧
    ¬ freshNamesCriterion received := by decide +kernel

end Publish

/-! ## A rule that takes a variable from below `exp` alone -/

/-! **It gets the criteria up to the commutative criterion**: its rule fails fresh names' check,
since `x` is at no premise position below argument-wise symbols, and an instance of it, at
`x := 'h'^fst('c')` and `e := inv(fst('c'))`, receives `'h'` and sends a term with a stuck
destructor.  The criteria before deconstruction before construction do not read the check, so the
frontend declares the model with them, and says so in an info. -/

/--
info: tamarin_theory: `registry` gets the redundancy criteria up to the commutative criterion, as it fails fresh names' requirements: these of its rules have a variable of a conclusion in no subterm that a premise has below argument-wise symbols, nor from a side condition: `Strip`.
-/
#guard_msgs (substring := true) in
tamarin_theory DhBase
builtins: diffie-hellman
rule Strip: [In(x^e)] --> [Out(x)]
end

namespace Base

open DhBase

example : FreshNames.constructOkB registry = false := by decide +kernel

end Base

/-! ## A rule that repeats a premise subterm below `exp` whole -/

tamarin_theory DhRepeat
builtins: diffie-hellman
rule Gen: [Fr(~e)] --> [!Pk($A, 'g'^~e)]
rule Leak: [!Pk(A, 'g'^e)] --> [Out('g'^e)]
end

namespace Repeat

open DhRepeat

/-- Normal deduction's requirements, as the theory gives them to the model. -/
abbrev requirements := Tamalean.Metatheory.Theories.DHGroup.requirements registryTheoryCriteriaOk

/-- **It has fresh names**: `Leak` has `e` below `exp` alone, but only in `'g'^e`, which its
conclusion repeats whole and whose value is the premise's term.  Tamarin's abstraction replaces
both occurrences by one variable and accepts the rule too. -/
example : registry.theory.argwiseAt Fun.exp = false := by decide +kernel
example : FreshNames.constructOkB registry = true := by decide +kernel

example : registryDeductionFresh = fresh registryTheoryCriteriaOk registryTheoryCriteriaFull :=
  rfl

example : ReductionEvidence.kdBeforeKu
      (R := HasRedundancyCriteria.criteria (registry := registry)) = true ∧
    ReductionEvidence.freshNames (R := HasRedundancyCriteria.criteria (registry := registry))
      = true := by decide

end Repeat

/-! ## The repository's models -/

/-- `dh_exponent.spthy` and the signed Diffie–Hellman example have fresh names. -/
example : ReductionEvidence.freshNames
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Spthy.DHExponent.registry))
      = true ∧
    ReductionEvidence.freshNames
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Examples.DH.Dh.registry)) = true
      := by decide

/-! ## What the walk behind a `KD` of a message variable reads of the criteria -/

/-- **The signed Diffie–Hellman example meets what the walk behind a `KD` of a message variable
reads of a model's rules and of its carrier** (`VariableWalk.cyclicOrder_of_kdOfVariable`): rules that keep every metavariable of a conclusion in a subterm a premise
keeps, below the symbols at which normalization is argument-wise
(`GRuleRegistry.argwiseGroundedB`, from the requirements the frontend emits), and that conclude
every `KU` they log, decided by the kernel; a carrier whose normal forms invent no name
(`GTheory.NamesKept`, which the frontend proves); and criteria data that merge two loggings of one
`KU`, order deconstruction before construction and have no unions, decided by the kernel.  The
walk reads nothing of the rules that read `KD`, whose deconstructions of `exp` and `inv` read the
`KD` of a variable. -/
example : Tamalean.Examples.DH.Dh.registry.argwiseGroundedB
      Tamalean.Examples.DH.Dh.registryDeductionFresh.construction.union = true :=
  Tamalean.Examples.DH.Dh.registryDeductionFresh.construction.argwiseGrounded

example : Tamalean.Examples.DH.Dh.registry.kuConcludedB = true := by decide

example : Tamalean.Examples.DH.Dh.registry.theory.NamesKept :=
  Tamalean.Examples.DH.Dh.registry_namesKept

example :
    let D :=
      (HasRedundancyCriteria.criteria (registry := Tamalean.Examples.DH.Dh.registry)).checkerData
    D.kuUnique = true ∧ D.kdBeforeKu = true ∧ D.unions = [] := by decide

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.DeductionOrder.answer_spec,
      ``Tamalean.Metatheory.DeductionOrder.Grows.ofConstruction,
      ``Tamalean.Metatheory.DeductionOrder.constructKU_step_facts,
      ``Tamalean.Metatheory.DeductionOrder.kuFromKD_spec,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.simulate_spec,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_freshNames,
      ``Tamalean.Metatheory.DeductionOrder.freshStep,
      ``Tamalean.Metatheory.Builtin.criteria,
      ``Tamalean.Metatheory.Builtin.evidence_sound,
      ``Tamalean.Metatheory.FreshNames.Construction.reachable,
      ``Tamalean.Metatheory.FreshNames.Requirements.reachable,
      ``Tamalean.Metatheory.DeductionOrder.kdHasFreshName_iff,
      ``Tamalean.Metatheory.DeductionOrder.freshFreeKD?_eq_none,
      ``Tamalean.Metatheory.DeductionOrder.freshFreeKD?_eq_some,
      ``Tamalean.Metatheory.DeductionOrder.Kept.kd_freshFree,
      ``Tamalean.Metatheory.DeductionOrder.FreshRequirements.facts,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_kept,
      ``Tamalean.Metatheory.Builtin.nonRedundant_iff,
      ``Tamalean.Metatheory.constructKU_runs, ``Tamalean.Metatheory.kdFresh,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.normalApp_of_normal,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.den_of_normal,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.expNormal_of_normal,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.invNormal_of_normal,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.multNormal_of_normal,
      ``Tamalean.Metatheory.Theories.DHGroup.gNF_closed, ``Tamalean.Metatheory.Theories.DHGroup.top_constructible,
      ``Tamalean.Metatheory.Theories.DHGroup.top_freshFree,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.canonical,
      ``Tamalean.Metatheory.Theories.DHGroup.top_closed,
      ``Tamalean.Metatheory.Theories.DHGroup.constructionLaws_withDestructors,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.orderClosure,
      ``Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements.freshOrder,
      ``DhFresh.registryDeductionFresh, ``DhRepeat.registryDeductionFresh,
      ``Tamalean.Examples.DH.Dh.registryDeductionFresh,
      ``Tamalean.Test.Spthy.DHExponent.registryDeductionFresh,
      ``Fresh.eliminate_dexp, ``Fresh.recvConst_unrealized, ``Publish.ku_h_c] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.DeductionFresh
