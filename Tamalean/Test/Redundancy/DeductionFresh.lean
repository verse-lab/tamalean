module

public import Tamalean.Theories.DHGroup.FreshNames
public import Tamalean.Examples.DH.Model
public import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Theories.DHGroup.FreshNames
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Test.Spthy.DHExponent
import Tamalean.Theories
meta import Tamalean.Theories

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
* **the elimination on traces**, by `decide +kernel`: its steps, that they replay, their labels
  and the criterion, on
  - a public name the protocol sends in clear, received (`irecv`): the reception becomes `pub`,
    and the `coerce` that read it is left out;
  - the public component of a pair the protocol sends, projected (`kd_snd`): the projection
    becomes `pub`;
  - an exponentiation the protocol sends, raised by the attacker to the inverse of its exponent,
    which the protocol sends too (`d_exp_0('g'^~x, inv(~x))` concludes `KD('g')`): the
    deconstruction becomes `pub`, as `hasForbiddenKD` forbids the node;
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

namespace Tamalean.Test.Redundancy.DeductionFresh

open Tamalean.Core Tamalean.Core.Frontend Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- The names of the rules of a trace's steps. -/
private def names {S : GProtocolSignature} (dt : GDetailedTrace S) : List String :=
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

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev transparent := transparentTerm registry [registryPairingHead]

/-- **The requirements**, as the frontend emits them: fresh names' check of the rules without
the part on the rules that read `KD`, which the kernel decides, the carrier's construction laws,
and the group's law that its normal forms are normal applications. -/
example : registryDeductionFresh = registryNormalDeduction.freshOrder registryFreshConstruction :=
  rfl

example : registryFreshConstruction.ok = (by decide +kernel :
    FreshNames.constructOkB registry = true) := rfl

/-- **The traces the model's criteria keep**: those with normal deduction, and deconstruction
before construction with fresh names. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst transparent dt ∧ freshNamesCriterion dt ∧
        GroupSplit.criterion (Tamalean.Theories.DHGroup.splitGroups registry theorySymbols) dt ∧
        ForbiddenDeconstruction.criterion
          (Tamalean.Theories.DHGroup.forbiddenExp theorySymbols registryNormalDeduction.tests.inT)
          dt :=
  Builtin.nonRedundant_iff

/-- The checker's evidence: eager splitting of `pair`, the merges, the ordering, and fresh names. -/
example : ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] ∧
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
private def nc : Term := .func .pair [n, c]
def gx : Term := nf (.func .exp [g, x])
def ix : Term := nf (.func .inv [x])

/-! ### A public name in clear -/

/-- The protocol sends `'c'`; the attacker receives it, coerces it and sends it. -/
private def clear : GDetailedTrace S := registry.traceOf
  [(Clear, vals []), (AttackerRules.irecv S, vals [c]), (AttackerRules.coerce S, vals [c]),
   (AttackerRules.isend S, vals [c])]

/-- It is a trace, which concludes `KD('c')`. -/
example : (registry.replayFrom initialState clear).isSome = true ∧
    ¬ freshNamesCriterion clear := by decide +kernel

/-- **The reception becomes `pub('c')`**, and the `coerce` of `'c'`, whose `KU` the run then has,
is left out. -/
example : names (criteria.eliminate clear) = ["Clear", "pub", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate clear)).isSome = true ∧
    (criteria.eliminate clear).kuFreeLabels = clear.kuFreeLabels ∧
    freshNamesCriterion (criteria.eliminate clear) ∧
    DeconstructionFirst transparent (criteria.eliminate clear) := by decide +kernel

/-! ### The public component of a pair -/

/-- The protocol sends `<~n, 'c'>`; the attacker receives it, projects `'c'`, coerces it and
sends it. -/
private def pair : GDetailedTrace S := registry.traceOf
  [(AttackerRules.fr S, vals [n]), (Pair, vals [n]), (AttackerRules.irecv S, vals [nc]),
   (AttackerRules.kdApply S sndAxiom, vals [n, c]), (AttackerRules.coerce S, vals [c]),
   (AttackerRules.isend S, vals [c])]

example : (registry.replayFrom initialState pair).isSome = true ∧
    ¬ freshNamesCriterion pair := by decide +kernel

/-- **The projection becomes `pub('c')`**: the reception of the pair stays, since it has a fresh
name. -/
example : names (criteria.eliminate pair) = ["fr", "Pair", "irecv", "pub", "isend"] := by
  decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate pair)).isSome = true ∧
    (criteria.eliminate pair).kuFreeLabels = pair.kuFreeLabels ∧
    freshNamesCriterion (criteria.eliminate pair) := by decide +kernel

/-! ### An exponentiation raised to the inverse of its exponent -/

/-- The protocol sends `'g'^~x` and `inv(~x)`; the attacker receives both, coerces the inverse,
takes `d_exp_0('g'^~x, inv(~x))`, which concludes `KD('g')`, coerces it and sends it. -/
def dexp : GDetailedTrace S := registry.traceOf
  [(AttackerRules.fr S, vals [x]), (Gen, vals [x]), (AttackerRules.irecv S, vals [gx]),
   (AttackerRules.irecv S, vals [ix]), (AttackerRules.coerce S, vals [ix]),
   (AttackerRules.kdTheory S .exp 0 (by decide), vals [gx, ix]),
   (AttackerRules.coerce S, vals [g]), (AttackerRules.isend S, vals [g])]

/-- It is a trace that meets the criteria without fresh names, but not this one: the
deconstruction concludes `KD('g')`. -/
example : (registry.replayFrom initialState dexp).isSome = true ∧
    normalDeduction registryNormalDeduction.tests dexp ∧
    DeconstructionFirst transparent dexp ∧ ¬ freshNamesCriterion dexp := by decide +kernel

/-- **The deconstruction becomes `pub('g')`**, and the `coerce` of `'g'` is left out.  Without
fresh names the deconstruction stays (`registryDeductionOrder.eliminate`).  The product split
puts `KU(~x)` before the `coerce` of `inv(~x)`: `d_inv_0` takes `~x` out of the received
inverse, and a `coerce` makes it known (Tamarin's `insertAction` on an inverse). -/
example : names (criteria.eliminate dexp) =
    ["fr", "Gen", "irecv", "irecv", "d_inv_0", "coerce", "coerce", "pub", "isend"] := by
  decide +kernel

/-- The trace itself coerces `inv(~x)` before any `KU(~x)`: the split does not keep it. -/
example : ¬ GroupSplit.criterion (splitGroups registry theorySymbols) dexp := by decide +kernel

example : names (registryDeductionOrder.eliminate dexp) =
    ["fr", "Gen", "irecv", "irecv", "coerce", "d_exp_0", "coerce", "isend"] := by decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate dexp)).isSome = true ∧
    (criteria.eliminate dexp).kuFreeLabels = dexp.kuFreeLabels ∧
    freshNamesCriterion (criteria.eliminate dexp) ∧
    normalDeduction registryNormalDeduction.tests (criteria.eliminate dexp) ∧
    DeconstructionFirst transparent (criteria.eliminate dexp) ∧
    GroupSplit.criterion (splitGroups registry theorySymbols) (criteria.eliminate dexp) := by
  decide +kernel

private theorem dexp_valid : registry.ValidTrace dexp :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid trace the criteria keep, with the
labels of the original. -/
theorem eliminate_dexp : registry.ValidTrace (criteria.eliminate dexp) ∧
    criteria.NonRedundant (criteria.eliminate dexp) ∧
    (criteria.eliminate dexp).kuFreeLabels = dexp.kuFreeLabels :=
  criteria.eliminate_spec dexp dexp_valid

/-! ### The pattern -/

abbrev D : CriteriaData S := criteria.checkerData

/-- A step of `irecv` that receives `'c'`, as a chain records it: the node and its conclusion. -/
def recvConst : Ctx S :=
  stepRecord (AttackerRules.irecv S) (fun _ => .const "c") ⟨0⟩

/-- **A step that concludes `KD` of a public name** is forbidden: `kdFresh`, the eighth pattern,
reads the conclusion `KD('c')`, and no other closer closes the context. -/
example : D.patterns.map (· recvConst) =
    [false, false, false, false, false, false, false, true, false, false] := by decide +kernel
example : checkCloserR registry { D with patterns := [] } recvConst = false := by decide +kernel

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

abbrev S := protocolSig

/-- `All #i. KU(h('c')) @ #i ==> Ex #j. KU('c') @ #j & #j < #i`, written as a formula term. -/
abbrev kuHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.KU (.func .h [.const "c"])) ⟨0⟩)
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
  [(Publish, vals []), (AttackerRules.irecv S, vals [.func .h [.const "c"]]),
   (AttackerRules.coerce S, vals [.func .h [.const "c"]])]

example : (registry.replayFrom initialState received).isSome = true ∧
    normalDeduction registryNormalDeduction.tests received ∧
    DeconstructionFirst (transparentTerm registry [registryPairingHead]) received ∧
    ¬ freshNamesCriterion received := by decide +kernel

/-- Its elimination constructs `h('c')` from `'c'` instead. -/
example : names ((HasRedundancyCriteria.criteria (registry := registry)).eliminate received) =
    ["Publish", "pub", "ku_h"] := by decide +kernel

end Publish

/-! ## A rule that takes a variable from below `exp` alone -/

/-! **It gets no criteria**: its rule fails fresh names' check, since `x` is at no premise
position below argument-wise symbols, and an instance of it, at `x := 'h'^fst('c')` and
`e := inv(fst('c'))`, receives `'h'` and sends a term with a stuck destructor.  Fresh names are
part of the one set of built-in criteria, so the frontend reports an error and declares the model
without criteria. -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: fresh names' requirements: these of its rules have a variable of a conclusion in no subterm that a premise has below argument-wise symbols, nor from a side condition: `Strip`.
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

/-- **It has fresh names**: `Leak` has `e` below `exp` alone, but only in `'g'^e`, which its
conclusion repeats whole and whose value is the premise's term.  Tamarin's abstraction replaces
both occurrences by one variable and accepts the rule too. -/
example : registry.theory.argwiseAt .exp = false := by decide +kernel
example : FreshNames.constructOkB registry = true := by decide +kernel

example : registryDeductionFresh = registryNormalDeduction.freshOrder registryFreshConstruction :=
  rfl

example : ReductionEvidence.kdBeforeKu
      (R := HasRedundancyCriteria.criteria (registry := registry)) = true ∧
    ReductionEvidence.freshNames (R := HasRedundancyCriteria.criteria (registry := registry))
      = true := by decide

end Repeat

/-! ## The repository's models -/

/-- `dh_exponent.spthy` and the signed Diffie–Hellman example have fresh names, on both of the
latter's registries. -/
example : ReductionEvidence.freshNames
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Spthy.DHExponent.registry))
      = true ∧
    ReductionEvidence.freshNames
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Examples.DH.DH.registry)) = true ∧
    ReductionEvidence.freshNames
      (R := HasRedundancyCriteria.criteria (registry := Tamalean.Examples.DH.DH.baseRegistry))
      = true := by decide

/-! ## What the walk behind a `KD` of a message variable reads of the criteria -/

/-- **The signed Diffie–Hellman example meets what the walk behind a `KD` of a message variable
reads of a model's rules and of its carrier** (`VariableWalk.cyclicOrder_of_kdOfVariable`), on both
of its registries: rules that keep every metavariable of a conclusion in a subterm a premise
keeps, below the symbols at which normalization is argument-wise
(`GRuleRegistry.argwiseGroundedB`, from the requirements the frontend emits), and that conclude
every `KU` they log, decided by the kernel; a carrier whose normal forms invent no name
(`GTheory.NamesKept`, which the frontend proves); and criteria data that merge two loggings of one
`KU`, order deconstruction before construction and have no unions, decided by the kernel.  The
walk reads nothing of the rules that read `KD`, whose deconstructions of `exp` and `inv` read the
`KD` of a variable. -/
example : Tamalean.Examples.DH.DH.registry.argwiseGroundedB
      Tamalean.Examples.DH.DH.registryFreshConstruction.union = true ∧
    Tamalean.Examples.DH.DH.baseRegistry.argwiseGroundedB
      Tamalean.Examples.DH.DH.baseRegistryFreshConstruction.union = true :=
  ⟨Tamalean.Examples.DH.DH.registryFreshConstruction.argwiseGrounded,
    Tamalean.Examples.DH.DH.baseRegistryFreshConstruction.argwiseGrounded⟩

example : Tamalean.Examples.DH.DH.registry.kuConcludedB = true ∧
    Tamalean.Examples.DH.DH.baseRegistry.kuConcludedB = true := by decide

example : Tamalean.Examples.DH.DH.registry.theory.NamesKept ∧
    Tamalean.Examples.DH.DH.baseRegistry.theory.NamesKept :=
  ⟨Tamalean.Examples.DH.DH.registry_namesKept, Tamalean.Examples.DH.DH.baseRegistry_namesKept⟩

example :
    let D :=
      (HasRedundancyCriteria.criteria (registry := Tamalean.Examples.DH.DH.registry)).checkerData
    D.kuUnique = true ∧ D.kdBeforeKu = true ∧ D.unions = [] := by decide

example :
    let D :=
      (HasRedundancyCriteria.criteria
        (registry := Tamalean.Examples.DH.DH.baseRegistry)).checkerData
    D.kuUnique = true ∧ D.kdBeforeKu = true ∧ D.unions = [] := by decide

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Core.DeductionOrder.answer_spec,
      ``Tamalean.Core.DeductionOrder.Grows.ofConstruction,
      ``Tamalean.Core.DeductionOrder.constructKU_step_facts,
      ``Tamalean.Core.DeductionOrder.kuFromKD_spec,
      ``Tamalean.Core.DeductionOrder.Requirements.simulate_spec,
      ``Tamalean.Core.DeductionOrder.Requirements.eliminate_freshNames,
      ``Tamalean.Core.DeductionOrder.freshStep,
      ``Tamalean.Core.Builtin.criteria,
      ``Tamalean.Core.Builtin.evidence_sound,
      ``Tamalean.Core.FreshNames.Construction.reachable,
      ``Tamalean.Core.FreshNames.Requirements.reachable,
      ``Tamalean.Core.DeductionOrder.kdHasFreshName_iff,
      ``Tamalean.Core.DeductionOrder.freshFreeKD?_eq_none,
      ``Tamalean.Core.DeductionOrder.freshFreeKD?_eq_some,
      ``Tamalean.Core.DeductionOrder.Kept.kd_freshFree,
      ``Tamalean.Core.DeductionOrder.FreshRequirements.facts,
      ``Tamalean.Core.DeductionOrder.Requirements.eliminate_kept,
      ``Tamalean.Core.Builtin.nonRedundant_iff,
      ``Tamalean.Core.constructKU_runs, ``Tamalean.Core.kdFresh,
      ``Tamalean.Theories.DHGroup.DHCarrier.normalApp_of_normal,
      ``Tamalean.Theories.DHGroup.DHCarrier.den_of_normal,
      ``Tamalean.Theories.DHGroup.DHCarrier.expNormal_of_normal,
      ``Tamalean.Theories.DHGroup.DHCarrier.invNormal_of_normal,
      ``Tamalean.Theories.DHGroup.DHCarrier.multNormal_of_normal,
      ``Tamalean.Theories.DHGroup.gNF_closed, ``Tamalean.Theories.DHGroup.top_constructible,
      ``Tamalean.Theories.DHGroup.top_freshFree,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.canonical,
      ``Tamalean.Theories.DHGroup.top_closed,
      ``Tamalean.Theories.DHGroup.constructionLaws_withDestructors,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.orderClosure,
      ``Tamalean.Theories.DHGroup.DeductionRequirements.freshOrder,
      ``DhFresh.registryDeductionFresh, ``DhRepeat.registryDeductionFresh,
      ``Tamalean.Examples.DH.DH.registryDeductionFresh,
      ``Tamalean.Examples.DH.DH.baseRegistryDeductionFresh,
      ``Tamalean.Test.Spthy.DHExponent.registryDeductionFresh,
      ``Fresh.eliminate_dexp, ``Fresh.recvConst_unrealized, ``Publish.ku_h_c] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

end Tamalean.Test.Redundancy.DeductionFresh
