import Tamalean.Test.Redundancy.Pairing
import Tamalean.Theories.DHGroup
import Tamalean.Theories.Xor

/-!
# Normal construction end to end

Under Diffie-Hellman or xor the attacker can construct a pair without knowing its components:
`(<'1', ~n>^~k)^(~k⁻¹)` and `(<'1', ~n> ⊕ ~k) ⊕ ~k` normalize to `<'1', ~n>`.  Tamarin's
normal dependency graphs have no such construction (their rule instances are ↓-normal, CSF'12,
N1), and the normal-construction criterion (`NormalConstruction`) is that condition for the
construction steps at a symbol of the theory: their conclusion stays on the theory's layer.  It
comes first among the built-in criteria of a model over Diffie-Hellman or xor, before pairing,
and with it such a model splits a logged `KU(<a, b>)` eagerly, as every other model does.

Two models, one per theory, each leak a pair under a key, and the key:

    rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n>^~k), Out(~k)]      (DH)
    rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n> ⊕ ~k), Out(~k)]   (xor)

What is checked here, for both:

* the models' criteria: normal construction, pairing and the merges, with the requirements the
  frontend has the kernel decide (`registryNormalConstruction`, with the theory's layer-atom
  law), with deconstruction at the first argument of a commutative symbol on top, and the
  checker's evidence the model registers for them: eager splitting of `pair`;
* the elimination on a concrete trace, by `decide`: the attacker receives and coerces the
  ciphertext and the key, and cancels the key by a construction (`ku_exp` of `inv(~k)`,
  `ku_xor` of `~k`), concluding `KU(<'1', ~n>)`.  Normal construction replaces that
  construction by the theory's deconstruction rule at the coerced ciphertext (`d_exp_0`,
  `d_xor_0`) and a `coerce` of the pair, which pairing then takes apart and rebuilds; the result
  replays, has the same labels once `KU` actions and silent steps are dropped, and has no
  construction at a theory symbol that concludes a layer atom;
* a construction whose cancelled atom the attacker built himself is dropped: its conclusion is
  known already;
* `KU(<'1', x>) @ #i ⇒ ∃ #j. KU(x) @ #j`, which Tamarin 1.10.0 verifies on both models
  (`simplify`, then "by contradiction /* from formulas */"), proved by `certify` as an explicit
  statement over non-redundant traces, in one split; over every trace it is false, with the
  concrete trace as the counterexample;
* a goal over the Diffie-Hellman model's non-redundant traces that a trace would prove, which
  `certify` refuses: the proof that the criteria keep a witness's trace does not cover normal
  construction;
* the proofs' axioms.
-/

namespace Tamalean.Test.Redundancy.NormalConstruction

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive

/-! ## The models -/

tamarin_theory DhPairLeak
builtins: diffie-hellman
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n>^~k), Out(~k)]
end

tamarin_theory XorPairLeak
builtins: xor
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n> ⊕ ~k), Out(~k)]
end

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals {S : GProtocolSignature} (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Construction steps at a symbol of the theory whose conclusion is a layer atom: what the
criterion rules out, counted. -/
private def collapsing {S : GProtocolSignature} (registry : GRuleRegistry S)
    (inT : S.FunSym → Bool) (dt : GDetailedTrace S) : Nat :=
  (dt.filter fun st => match theoryConstruction? inT st with
    | some g => !onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))
    | none => false).length

/-! ## Diffie-Hellman -/

namespace DhCase

open DhPairLeak

private abbrev S := protocolSig
private abbrev Term := S.GTerm
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev inT : Fun → Bool := registryNormalConstruction.inT

/-- The model passes the requirements, so its criteria start with normal construction, for the
symbols of the DH theory: `exp`, `mult`, `inv`, `one` and `DH_neutral`. -/
example : [Fun.exp, .mult, .inv, .one, .DH_neutral, .pair].map inT =
    [true, true, true, true, true, false] := by decide

/-- The traces they keep: no construction at a theory symbol concludes a layer atom, no pair is
coerced, the merges, and no step of the deconstruction rule at the second argument of `mult`
(`Tamalean/Test/Redundancy/CommutativeDeconstruction.lean`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion inT dt ∧ pairingCriterion registry [registryPairingHead] dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt :=
  Builtin.nonRedundant_iff_commutative

/-- The patterns are pairing's and the second argument's. -/
example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdSecondArgument"] := rfl

/-- **The checker's evidence the model registers splits `pair` eagerly**, as for a model without
an equational builtin; the merges too. -/
example : ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] := by decide
example : ReductionEvidence.kuUnique (R := criteria) = true := by decide

private def n : Term := .fresh 0
private def k : Term := .fresh 1
private def pr : Term := .func .pair [.const "1", n]
private def c : Term := .func .exp [pr, k]
private def ik : Term := .func .inv [k]

/-- The attacker receives `<'1', ~n>^~k` and `~k`, coerces both, builds `inv(~k)`, and cancels:
`ku_exp(<'1', ~n>^~k, inv(~k))` concludes `KU(<'1', ~n>)`. -/
private def cancel : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S .inv (by decide), vals [k]),
   (AttackerRules.kuApply S .exp (by decide), vals [c, ik])]

private def dt : GDetailedTrace S := registry.traceOf cancel

/-- The run is a run of the model… -/
example : (registry.replay cancel).isSome = true := by decide +kernel

/-- …whose last step concludes the pair… -/
example : (dt.getLast?.map fun st => decide (GFact.KU pr ∈ st.conclusion)) = some true := by
  decide +kernel

/-- …by a construction the criterion rules out. -/
example : collapsing registry inT dt = 1 := by decide +kernel

/-- **Normal construction replaces the cancelling construction** by `d_exp_0` at the coerced
`<'1', ~n>^~k` with the construction's own valuation (exponent `inv(~k)`), and a `coerce` of the
pair… -/
example : (normalEliminate registry inT dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "ku_inv", "d_exp_0", "coerce"] := by
  decide +kernel

/-- …and pairing, which comes next, takes the pair apart and rebuilds it. -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "ku_inv", "d_exp_0", "kd_fst",
      "coerce", "kd_snd", "coerce", "ku_pair"] := by
  decide +kernel

/-- The result replays… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by
  decide +kernel

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

/-- …and no construction the criterion rules out, nor a coerced pair. -/
example : collapsing registry inT (criteria.eliminate dt) = 0 := by decide +kernel

example : ((criteria.eliminate dt).filter
    (transparentCoerce registry [registryPairingHead])).length = 0 := by
  decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-- A cancellation of an atom the attacker built himself: `ku_exp(<'1', 'a'>^~k, inv(~k))` after
building `<'1', 'a'>^~k` from `<'1', 'a'>`.  The pair is known by construction, so the
elimination drops the cancelling step. -/
private def rebuilt : List (GLawfulProtocolRule S × S.TermValuation) :=
  let pa : Term := .func .pair [.const "1", .const "a"]
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.pub S, vals [.const "1"]),
   (AttackerRules.pub S, vals [.const "a"]),
   (AttackerRules.kuApply S .pair (by decide), vals [.const "1", .const "a"]),
   (AttackerRules.kuApply S .exp (by decide), vals [pa, k]),
   (AttackerRules.kuApply S .inv (by decide), vals [k]),
   (AttackerRules.kuApply S .exp (by decide), vals [.func .exp [pa, k], ik])]

example : (registry.replay rebuilt).isSome = true := by decide +kernel

example : (normalEliminate registry inT (registry.traceOf rebuilt)).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "pub", "pub", "ku_pair", "ku_exp", "ku_inv"] := by
  decide +kernel

/-! ### A lemma on `KU`, in Tamarin's reading -/

private abbrev kuPair : TraceFormula S :=
  tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j

set_option maxRecDepth 8000 in
/-- **`KU(<'1', x>) ⇒ KU(x)` over the non-redundant traces of a DH model**: no construction
cancels to the pair, so the logged pair splits into its components' `KU`, and the component's
contradicts the negated consequent: a plan of one step, as for MinimalPSK (`Pairing`). -/
theorem ku_pair_component : ModuloTheory.HoldsNonRedundant registry kuPair := by
  certify

set_option maxRecDepth 8000 in
example : ModuloTheory.HoldsNonRedundant registry kuPair := by
  refute_enter
  guard_plan_exactly "kuImplicit"
  certify_leaf

/-- **Over every trace the lemma is false**: on the concrete trace the attacker logs
`KU(<'1', ~n>)` at `#8`, and `KU(~n)` nowhere. -/
theorem ku_pair_component_fails : ¬ ModuloTheory.Holds registry kuPair := by
  rw [ModuloTheory.holds_iff registry kuPair]
  intro h
  have hφ := h dt dt_valid.1 dt_valid.2
  have hku : ∀ j (hj : j < dt.length), GAction.KU n ∉ dt[j].label := by decide +kernel
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  obtain ⟨j, hj, hjl⟩ := hφ n trivial 8 ⟨by decide +kernel, by decide +kernel⟩
  have hn : registry.theory.normTerm
      (((TraceFormula.dummyTV S).set ⟨0⟩ (registry.theory.normTerm n)) ⟨0⟩) = n := by
    decide +kernel
  exact hku j hj (by simpa [hn] using hjl)

/-!
A goal over this model's non-redundant traces that a trace would prove is refused by `certify`:
the proof that the criteria keep a witness's trace covers the built-in criteria without normal
construction, and this model's start with it.
-/

/--
error: certify: a trace proves a statement over non-redundant traces only with a proof that the
criteria keep it, and `certify` has one for the built-in criteria without normal construction
alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include normal construction (a
model over Diffie-Hellman or xor).
Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, `¬ ModuloTheory.Holds registry
φ`); or prove in Lean that the criteria keep the trace (`Witness.satNonRedundant_of_check`,
`Witness.not_holdsNonRedundant_of_check`).
-/
#guard_msgs in
example : ¬ ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

end DhCase

/-! ## xor -/

namespace XorCase

open XorPairLeak

private abbrev S := protocolSig
private abbrev Term := S.GTerm
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev inT : Fun → Bool := registryNormalConstruction.inT

/-- The symbols of the xor theory: `⊕` and `zero`. -/
example : [Fun.xor, .zero, .pair].map inT = [true, true, false] := by decide

example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion inT dt ∧ pairingCriterion registry [registryPairingHead] dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt :=
  Builtin.nonRedundant_iff_commutative

example : ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] := by decide

private def n : Term := .fresh 0
private def k : Term := .fresh 1
private def pr : Term := .func .pair [.const "1", n]
private def c : Term := registry.theory.normTerm (.func .xor [pr, k])

/-- The attacker receives `<'1', ~n> ⊕ ~k` and `~k`, coerces both, and cancels:
`ku_xor(<'1', ~n> ⊕ ~k, ~k)` concludes `KU(<'1', ~n>)`. -/
private def cancel : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S .xor (by decide), vals [c, k])]

private def dt : GDetailedTrace S := registry.traceOf cancel

example : (registry.replay cancel).isSome = true := by decide +kernel

example : (dt.getLast?.map fun st => decide (GFact.KU pr ∈ st.conclusion)) = some true := by
  decide +kernel

example : collapsing registry inT dt = 1 := by decide +kernel

/-- **Normal construction replaces the cancelling sum** by `d_xor_0` at the coerced
`<'1', ~n> ⊕ ~k` and a `coerce` of the pair, which pairing then takes apart and rebuilds. -/
example : (normalEliminate registry inT dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "d_xor_0", "coerce"] := by
  decide +kernel

example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "d_xor_0", "kd_fst", "coerce",
      "kd_snd", "coerce", "ku_pair"] := by
  decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by
  decide +kernel

example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

example : collapsing registry inT (criteria.eliminate dt) = 0 := by decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

private abbrev kuPair : TraceFormula S :=
  tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j

set_option maxRecDepth 8000 in
/-- **`KU(<'1', x>) ⇒ KU(x)` over the non-redundant traces of an xor model**, in one split. -/
theorem ku_pair_component : ModuloTheory.HoldsNonRedundant registry kuPair := by
  certify

set_option maxRecDepth 8000 in
example : ModuloTheory.HoldsNonRedundant registry kuPair := by
  refute_enter
  guard_plan_exactly "kuImplicit"
  certify_leaf

/-- **Over every trace the lemma is false**: the attacker logs `KU(<'1', ~n>)` at `#7`, and
`KU(~n)` nowhere. -/
theorem ku_pair_component_fails : ¬ ModuloTheory.Holds registry kuPair := by
  rw [ModuloTheory.holds_iff registry kuPair]
  intro h
  have hφ := h dt dt_valid.1 dt_valid.2
  have hku : ∀ j (hj : j < dt.length), GAction.KU n ∉ dt[j].label := by decide +kernel
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  obtain ⟨j, hj, hjl⟩ := hφ n trivial 7 ⟨by decide +kernel, by decide +kernel⟩
  have hn : registry.theory.normTerm
      (((TraceFormula.dummyTV S).set ⟨0⟩ (registry.theory.normTerm n)) ⟨0⟩) = n := by
    decide +kernel
  exact hku j hj (by simpa [hn] using hjl)

end XorCase

/-! ## Which models get the criterion -/

/-- A model with a ground equation over Diffie-Hellman, `verify(sign(m, k), pk(k)) = true`, has the
criterion too: its ground head `verify` normalizes to itself or to `true`, both off the theory's
layer (`RTheory.withGround_offLayerRoots`), and the ground layer normalizes the theory's symbols
as the theory does (`RTheory.withGround_layerAtomsLaw`).  So does its base registry, without the
ground equation. -/
example : (Tamalean.Test.Frontend.GroundEquations.GrDH.registryNormalConstruction.inT Tamalean.Test.Frontend.GroundEquations.GrDH.Fun.exp,
    Tamalean.Test.Frontend.GroundEquations.GrDH.registryNormalConstruction.inT Tamalean.Test.Frontend.GroundEquations.GrDH.Fun.verify) =
      (true, false) := by
  decide

example : ReductionEvidence.transparent (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) = [(.pair, 2)] := by decide

example : ReductionEvidence.transparent (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.baseRegistry)) = [(.pair, 2)] := by decide

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``DhCase.ku_pair_component, ``DhCase.ku_pair_component_fails, ``DhCase.eliminate_dt,
      ``XorCase.ku_pair_component, ``XorCase.ku_pair_component_fails, ``XorCase.eliminate_dt,
      ``Tamalean.Core.normalEliminate_valid, ``Tamalean.Core.normalEliminate_criterion,
      ``Tamalean.Core.kuFreeLabels_normalEliminate, ``Tamalean.Core.kdRoute_runs,
      ``Tamalean.Core.kdRoute_none, ``Tamalean.Core.normalBlock_spec,
      ``Tamalean.Core.RTheory.withDestructors_layerAtomsLaw,
      ``Tamalean.Core.RTheory.withGround_layerAtomsLaw, ``Tamalean.Core.RTheory.withGround_offLayerRoots,
      ``Tamalean.Core.GTheory.offLayerRoots_of_argwise,
      ``Tamalean.Core.normalConstructionCriterion_pairingEliminate,
      ``Tamalean.Core.normalConstructionCriterion_of_structural,
      ``Tamalean.Core.transparentSplit_normal, ``Tamalean.Core.transparentSplit_of,
      ``Tamalean.Core.Builtin.normalEvidence_sound, ``Tamalean.Core.Builtin.evidence_sound,
      ``Tamalean.Core.Builtin.nonRedundant_iff_normal] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms DhCase.ku_pair_component
#print axioms XorCase.ku_pair_component
#print axioms Tamalean.Core.normalEliminate_valid
#print axioms Tamalean.Core.transparentSplit_normal

end Tamalean.Test.Redundancy.NormalConstruction
