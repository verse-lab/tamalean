module

public import Tamalean.Test.Redundancy.FreshNames
public import Tamalean.Test.Frontend.Signature
meta import Tamalean.Test.Redundancy.FreshNames
meta import Tamalean.Test.Frontend.Signature
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Fresh names and deconstruction before construction over ground equations

Tamarin counts its builtins `signing` and `revealing-signing` as subterm-convergent, and applies
its whole normal form to their models: the forbidden-`KD` condition (`hasForbiddenKD`) and N6
(`exploitUniqueMsgOrder`) among it.  Their ground equations (`verify(sign(m, k), m, pk(k)) =
true`) make the carrier normalize an application of the constructor `verify`, so the carrier is
not structural.  The two criteria read less of it: the construction laws
(`GTheory.ConstructionLaws`) and that no construction concludes an application of another
argument-wise symbol (`GTheory.KeepsArgwiseRoots`), which the layer of a model's equations
has (`RTheory.withDestructors_constructionLaws`, `RTheory.withDestructors_keepsArgwiseRoots`).  What is
checked here:

* the models with ground equations and no equational builtin pass both requirements and get both
  criteria, with the pattern `kdFresh` and the ordering in the checker's evidence: `GrPair`,
  `GrDestr`, `FsAll` (all five subterm-convergent builtins) and the model below; a model with a
  ground equation over Diffie-Hellman does not;
* the elimination of fresh names on a concrete trace of a model with `signing`: the attacker
  receives `true`, the normal form of a valid signature check the model sends, and a signature
  under public names, and coerces both.  The elimination constructs `true` by `ku_true` and the
  signature from its public names; the result replays, has the same labels, and meets the
  criteria;
* the coerce branch of `KU(sign('m', 'k'))`, `KD(sign('m', 'k'))` in a state, which `kdFresh`
  closes over non-redundant traces of that model;
* why the check of the rules is needed (`GProtocolRule.argwiseGrounded`): the rule
  `[In(verify(s, m, p))] --> [Out(m)]` takes `m` from below `verify` alone.  The attacker sends
  `true`, the rule takes `m` to be the stuck destructor application `fst('c')`, and the attacker
  receives it, coerces it and sends it, so the valid trace logs `K(fst('c'))`.  No construction
  rule builds `fst('c')`, so fresh names' elimination has nothing to put in the place of the
  `coerce`, and its result does not replay.  More: no trace that meets the criterion logs
  `K(fst('c'))` (`Premise.no_K_c`), so no elimination keeps the trace's labels, and the model
  must not have the criterion.  The model fails the check, and keeps pairing, the merges and
  deconstruction before construction.  Tamarin's well-formedness check rejects the rule too: once
  `verify(s, m, p)` is replaced by a variable, `m` is bound by no premise
  (`multRestrictedReport'`);
* a rule that repeats the premise subterm whole, `[In(verify(s, m, p))] --> [Out(verify(s, m, p))]`,
  passes the check, as Tamarin's abstraction accepts it, and its model has fresh names;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive
open Tamalean.Spec

namespace Tamalean.Test.Redundancy.GroundCriteria

/-! ## The models that pass -/

section Pass

open Tamalean.Test.Frontend.GroundEquations

/-- A model with a ground equation and implicit pairing's destructors passes both requirements:
the check of its rules, decided by the kernel, and its carrier's laws, which the frontend proves
for the layer with the ground equation. -/
example : FreshNames.okB GrPair.registry = true := GrPair.registryFreshNames.ok
example : DeconstructionFirst.okB GrPair.registry = true := GrPair.registryDeconstructionFirst.ok

/-- So its criteria are the built-in ones, which keep the traces of pairing, fresh names, the merges and
deconstruction before construction. -/
example (dt : GDetailedTrace GrPair.protocolSig) :
    (HasRedundancyCriteria.criteria (registry := GrPair.registry)).NonRedundant dt ↔
      pairingCriterion GrPair.registry [GrPair.registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm GrPair.registry [GrPair.registryPairingHead])
          GrPair.registry.theory.argwise dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl

example : (HasRedundancyCriteria.criteria (registry := GrPair.registry)).patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] := rfl

/-- The checker's evidence orders a deconstruction before a construction, and reads fresh
names. -/
example : ReductionEvidence.kdBeforeKu
    (R := HasRedundancyCriteria.criteria (registry := GrPair.registry)) = true := by decide
example : ReductionEvidence.freshNames
    (R := HasRedundancyCriteria.criteria (registry := GrPair.registry)) = true := by decide

/-- So does a model with a destructor equation of its own, `extract(sign(m, k)) = m`… -/
example : (HasRedundancyCriteria.criteria (registry := GrDestr.registry)).patterns.map
    (·.name) = ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] := rfl
example : ReductionEvidence.kdBeforeKu
    (R := HasRedundancyCriteria.criteria (registry := GrDestr.registry)) = true := by decide

/-- …and the model with all five subterm-convergent builtins, whose ground equations are those
of `signing` and `revealing-signing`. -/
example : (HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.Signature.FsAll.registry)).patterns.map (·.name) =
      ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] := rfl
example : ReductionEvidence.kdBeforeKu (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.Signature.FsAll.registry)) = true := by decide

/-- A model with a ground equation over Diffie-Hellman does not pass fresh names' check: its
theory deconstructions (`d_exp`) conclude no subterm of their `KD` premise. -/
example : FreshNames.okB GrDH.registry = false := by decide +kernel

end Pass

/-! ## The elimination on a concrete trace -/

-- A model with `signing`, whose one rule sends a valid signature check and a signature, both
-- under public names.
tamarin_theory GroundSend
builtins: signing
rule Publish: [ ] --> [ Out(verify(sign('m', 'k'), 'm', pk('k'))), Out(sign('m', 'k')) ]
end

namespace Send

open GroundSend

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] := rfl

def m : S.GTerm := .const "m"
def k : S.GTerm := .const "k"
def sig : S.GTerm := .func Fun.sign [m, k]
def tru : S.GTerm := .func Fun.«true» []

/-- The valid signature check the rule sends normalizes to `true`. -/
example : registry.theory.normTerm (.func Fun.verify [sig, m, .func Fun.pk [k]]) = tru := by decide

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The model sends `true` and `sign('m', 'k')`; the attacker receives and coerces both. -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(Publish, vals []),
   (AttackerRules.irecv S, vals [tru]),
   (AttackerRules.coerce S, vals [tru]),
   (AttackerRules.irecv S, vals [sig]),
   (AttackerRules.coerce S, vals [sig])]

def dt : GDetailedTrace S := registry.traceOf received

/-- The run is a run of the model… -/
example : (registry.replay received).isSome = true := by decide

/-- …which deconstructs two messages without a fresh name. -/
example : (dt.filter fun st => touchesFreshFreeKD st).map (·.lawfulRule.rule.name) =
    ["irecv", "coerce", "irecv", "coerce"] := by
  decide

/-- **The elimination removes the receptions and constructs the coerced messages** from public
names: `true` by its construction rule, and the signature from `'m'` and `'k'`… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["Publish", "ku_true", "pub", "pub", "ku_sign"] := by
  decide

/-- …which still replays… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and neither reads nor concludes a `KD` without a fresh name. -/
example : ((criteria.eliminate dt).filter fun st => touchesFreshFreeKD st) = [] := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ### The `coerce` branch of `KU(sign('m', 'k'))` -/

def sigPat : S.GTermPattern := .func Fun.sign [m.toPattern, k.toPattern]

/-- A logged `KU(sign('m', 'k'))` at `#0`, from a `coerce`, with `KD(sign('m', 'k'))` in the
state before it. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [sigPat]⟩, .observed (.KU sigPat) ⟨0⟩,
    Constraint.observed (.KU sigPat) ⟨0⟩]

/-- Over every trace no closer of the search closes it… -/
example : checkPlan registry coerceCtx (.close .contra) = false := by decide

/-- …over non-redundant traces `kdFresh` does. -/
example : checkPlanR registry criteria.checkerData coerceCtx (.close .contra) = true := by
  decide

example : (criteria.patterns.filter fun p => p.check (.of coerceCtx) coerceCtx).map (·.name) = ["kdFresh"] := by
  decide

theorem coerceCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coerceCtx :=
  checkTree_sound registry criteria [] (extendsOn_nil registry fun _ => True) hv hn trivial .hint
    (.leaf (.closer (.pattern 7) [0])) _ coerceCtx [] ⟨Supply.ofCtx_bounds _, by decide⟩
    (by simp)

end Send

/-! ## Why the check of the rules is needed -/

-- A model with `signing`, whose rule takes `m` from below `verify` alone.  Fresh names, among the
-- built-in criteria, are unsound for it (below), so the frontend reports an error and declares its
-- registry, with every equation, without criteria; the registry without the ground equation keeps
-- them.
/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: fresh names' requirements: these of its rules have a variable of a conclusion in no subterm that a premise has below argument-wise symbols, nor from a side condition: `Check`.
-/
#guard_msgs (substring := true) in
tamarin_theory GroundPremise
builtins: signing
rule Check: [ In(verify(s, m, p)) ] --> [ Out(m) ]
end

namespace Premise

open GroundPremise

abbrev S := protocolSig

def c : S.GTerm := .func Fun.fst [.const "c"]
def k : S.GTerm := .const "k"
def tru : S.GTerm := .func Fun.«true» []

/-- `fst('c')` is a stuck destructor application, and a normal form. -/
example : registry.theory.normTerm c = c ∧ c.constructorOnly = false := by decide

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The attacker builds `true` and sends it; the rule receives it as the valid signature check
`verify(sign(fst('c'), 'k'), fst('c'), pk('k'))` and sends `fst('c')`; the attacker receives it,
coerces it, and sends it. -/
def leaked : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.kuApply S Fun.«true» (by decide), vals []),
   (AttackerRules.isend S, vals [tru]),
   (Check, vals [.func Fun.sign [c, k], c, .func Fun.pk [k]]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.isend S, vals [c])]

def dt : GDetailedTrace S := registry.traceOf leaked

/-- **The run is a run of the model**: a reachable state has `Out(fst('c'))`, a term with a
destructor… -/
example : (registry.replay leaked).isSome = true := by decide

example : (dt.map (·.conclusion)).any (fun C => decide (GFact.Out c ∈ C)) = true := by decide

/-- …and the attacker deconstructs `fst('c')`, without a fresh name, and logs `K(fst('c'))`. -/
example : (dt.filter fun st => touchesFreshFreeKD st).map (·.lawfulRule.rule.name) =
    ["irecv", "coerce"] := by
  decide

example : (dt.map (·.label)).any (fun l => decide (GAction.K c ∈ l)) = true := by decide

/-- **Fresh names' elimination has nothing to put in the place of the `coerce`**: no rule
constructs `fst`.  So the `isend` after it reads a `KU(fst('c'))` that nothing concludes, and the
result does not replay. -/
example : (freshEliminate registry dt).map (·.lawfulRule.rule.name) =
    ["ku_true", "isend", "Check", "isend"] := by
  decide

example : (registry.replayFrom initialState (freshEliminate registry dt)).isSome = false := by
  decide

/-- **The model fails the check of its rules**: the rule is variable-originating, but it takes
`m` from below `verify` alone, and the carrier is not argument-wise at `verify`. -/
example : decide registry.Grounded = true := by decide +kernel
example : registry.theory.argwiseAt Fun.verify = false := by decide
example : registry.argwiseGroundedB = false := by decide +kernel
example : FreshNames.okB registry = false := by decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-! ### The criterion itself, not only its elimination, fails on the model

Fresh names would keep no trace with the labels of `leaked`.  Only `isend` logs `K(fst('c'))`,
from `KU(fst('c'))`, and only a `coerce` concludes that: `pub` concludes constants, `gen_fresh`
fresh names, and a construction an application of its own constructor, or `true`.  The `coerce`
reads `KD(fst('c'))`, without a fresh name, which the criterion forbids. -/

/-- Only `isend` logs `K`. -/
private theorem only_isend_logs_K :
    registry.rules.all (fun lr => lr.rule.actions.all fun A => match A with
      | .K _ => decide (lr = AttackerRules.isend S)
      | _ => true) = true := by
  decide +kernel

/-- **No trace that meets the fresh-names criterion concludes `KU(fst('c'))`.** -/
theorem no_KU_c {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hfn : freshNamesCriterion dt) {m : Nat} (hm : m < dt.length) :
    GFact.KU c ∉ dt[m].conclusion := by
  obtain ⟨s, hs⟩ := hv.1
  intro hku
  obtain ⟨s₁, s₂, htake, htrans⟩ := hs.decompose hm
  have hth := htrans.theory_eq
  rcases DeconstructionFirst.ku_classified (registryDeconstructionFirst.ruleOk htrans.rule_mem)
      (DeconstructionFirst.concludesKU_of_mem hku) with hco | hpub | hgf | ⟨g, hg, hrule⟩
  · -- a `coerce` reads `KD(fst('c'))`, which a step before concludes, against the criterion
    have hcr : dt[m].lawfulRule.rule = (AttackerRules.coerce S).rule := by rw [hco]
    rw [DeconstructionFirst.mem_conclusion_of_eq (by rw [hcr]; rfl),
      DeconstructionFirst.evalT_KU', GFact.KU.injEq] at hku
    have hkd : GFact.KD c ∈ dt[m].premise := by
      rw [hku, GStep.premise, hcr]
      simp [AttackerRules.coerce]
    obtain ⟨k, hk, -, hck, -, -⟩ := fact_origin htake (htrans.premise_avail _ hkd)
    exact absurd (hfn _ (List.getElem_mem hk) c hck) (by decide)
  · -- `pub` concludes a public constant
    have hcr : dt[m].lawfulRule.rule = (AttackerRules.pub S).rule := by rw [hpub]
    rw [DeconstructionFirst.mem_conclusion_of_eq (by rw [hcr]; rfl),
      DeconstructionFirst.evalT_KU', GFact.KU.injEq] at hku
    have hc := htrans.side (.isConst GTermPattern.x) (by rw [hcr]; simp [AttackerRules.pub])
    simp only [GTermCondition.evalT] at hc
    rw [← hku] at hc
    exact hc
  · -- `gen_fresh` concludes a fresh name
    have hcr : dt[m].lawfulRule.rule = (AttackerRules.genFresh S).rule := by rw [hgf]
    rw [DeconstructionFirst.mem_conclusion_of_eq (by rw [hcr]; rfl),
      DeconstructionFirst.evalT_KU', GFact.KU.injEq] at hku
    have hfr : GFact.Fr c ∈ dt[m].premise := by
      rw [GStep.premise, hcr]
      simp [AttackerRules.genFresh, GFactPattern.evalT, dt[m].theory.normFact_eq,
        GFact.eval, GFact.mapTerms, hku]
    exact reachable_Fr_isFresh registry registryDeconstructionFirst.freshPayload htake
      (htrans.premise_avail _ hfr)
  · -- a construction concludes an application of its constructor, or `true`
    rw [construction_mem_conclusion hrule, GFact.KU.injEq, hth] at hku
    change c = Normalization.norm
      (destrTop (RTheory.ofAC (AC.ACSpec.empty S.toGTermSignature)) equationRules) _ at hku
    rw [Normalization.norm_func] at hku
    rcases destrTop_opaque_cases (RTheory.ofAC (AC.ACSpec.empty S.toGTermSignature)) equationRules
        (f := g) rfl
        (canon_r_of_norm (RTheory.ofAC (AC.ACSpec.empty S.toGTermSignature)) equationRules
          (AC.ofAC_composable _)
          ⟨by decide, by decide, by decide⟩ _) with h | ⟨r, hr, hrg, τ, h⟩
    · rw [h, show c = .func Fun.fst [.const "c"] from rfl] at hku
      injection hku with h1
      subst h1
      exact absurd hg (by decide)
    · rw [h] at hku
      simp only [equationRules, DestructorRules.addGround, destructors, groundRules,
        SplitAttacker.destructorsOf, SplitAttacker.groundRulesOf, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | rfl
      · -- a destructor equation's head is a destructor, and `g` is none
        rw [← hrg] at hg
        exact absurd hg (by decide)
      · rw [← hrg] at hg
        exact absurd hg (by decide)
      · -- the ground equation's result, `true`, is not `fst('c')`
        rw [show verifyGroundAxiom.rhs.eval τ = verifyGroundAxiom.rhs.eval (fun _ => .const "")
          from rfl] at hku
        exact absurd hku (by decide)

/-- **No trace that meets the fresh-names criterion logs `K(fst('c'))`**, which the valid trace
`leaked` logs: no redundancy elimination of fresh names keeps its labels, so the model must not
have the criterion. -/
theorem no_K_c {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hfn : freshNamesCriterion dt) : ∀ st ∈ dt, GAction.K c ∉ st.label := by
  obtain ⟨s, hs⟩ := hv.1
  intro st hst hK
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
  obtain ⟨s₁, s₂, htake, htrans⟩ := hs.decompose hj
  obtain ⟨A, hA, hAeq⟩ := GStep.mem_label.mp hK
  -- the step is an `isend`
  have hisend : dt[j].lawfulRule = AttackerRules.isend S := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp only_isend_logs_K _ htrans.rule_mem) A hA
    cases A with
    | K p => exact of_decide_eq_true h
    | Fresh p | KU p | ProtoAction a ps =>
        simp [GActionPattern.evalT, dt[j].theory.normAction_eq, GAction.eval,
          GAction.mapTerms] at hAeq
  have hcr : dt[j].lawfulRule.rule = (AttackerRules.isend S).rule := by rw [hisend]
  -- of `fst('c')`, whose `KU` is its premise
  have hval : dt[j].theory.normTerm (dt[j].valuation ⟨0⟩) = c := by
    rw [hcr] at hA
    simp only [AttackerRules.isend, List.mem_singleton] at hA
    subst hA
    simpa [GActionPattern.evalT, dt[j].theory.normAction_eq, GAction.eval,
      GAction.mapTerms, GTermPattern.x, GTermPattern.x_id] using hAeq
  have hku : GFact.KU c ∈ dt[j].premise := by
    rw [GStep.premise, hcr]
    simp [AttackerRules.isend, GFactPattern.evalT, dt[j].theory.normFact_eq, GFact.eval,
      GFact.mapTerms, GTermPattern.x, GTermPattern.x_id, hval]
  obtain ⟨k, hk, -, hck, -, -⟩ := fact_origin htake (htrans.premise_avail _ hku)
  exact no_KU_c hv hfn hk hck

/-- The trace is valid, and it logs `K(fst('c'))`. -/
example : ∃ st ∈ dt, GAction.K c ∈ st.label := by decide


end Premise

/-! ## A rule that repeats a premise subterm whole -/

-- The rule of `GroundPremise`, with a conclusion that repeats `verify(s, m, p)` whole.
tamarin_theory GroundRepeat
builtins: signing
rule Check: [ In(verify(s, m, p)) ] --> [ Out(verify(s, m, p)) ]
end

namespace Repeat

open GroundRepeat

/-- **The model passes the check of its rules**: `m` is below `verify` alone, as in
`GroundPremise`, but the conclusion has it only in `verify(s, m, p)`, which it repeats whole and
whose value is the received term.  Tamarin's abstraction replaces both occurrences by one variable
and accepts the rule too. -/
example : registry.theory.argwiseAt Fun.verify = false := by decide
example : registry.argwiseGroundedB = true := by decide +kernel
example : FreshNames.okB registry = true := by decide +kernel

/-- So its criteria have fresh names. -/
example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] := rfl
example : ReductionEvidence.freshNames
    (R := HasRedundancyCriteria.criteria (registry := registry)) = true := by decide

end Repeat

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Send.eliminate_dt, ``Send.coerceCtx_not_realized, ``Premise.no_KU_c,
      ``Premise.no_K_c,
      ``Tamalean.Engine.GTheory.ConstructionLaws.of_structural,
      ``Tamalean.Engine.RTheory.withDestructors_constructionLaws,
      ``Tamalean.Engine.GTheory.argwiseAt_sound,
      ``Tamalean.Engine.GTheory.KeepsArgwiseRoots.atGate,
      ``Tamalean.Spec.GTermPattern.argwiseMetas_subterm,
      ``Tamalean.Spec.GTermPattern.argwiseSubterms_subterm,
      ``Tamalean.Spec.GTermPattern.coveredBy_constructible,
      ``Tamalean.Metatheory.reachable_constructible,
      ``Tamalean.Metatheory.constructKU_runs, ``Tamalean.Metatheory.dropped_spec,
      ``Tamalean.Metatheory.freshBlock_spec, ``Tamalean.Metatheory.freshEliminate_valid,
      ``Tamalean.Metatheory.kdFresh,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_traces,
      ``Tamalean.Metatheory.DeductionOrder.Requirements.eliminate_criterion,
      ``GroundRepeat.registryFreshNames] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms Send.eliminate_dt
#print axioms Premise.no_K_c
#print axioms Tamalean.Engine.RTheory.withDestructors_constructionLaws
#print axioms Tamalean.Metatheory.reachable_constructible

end Tamalean.Test.Redundancy.GroundCriteria
