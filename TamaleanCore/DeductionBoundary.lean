import TamaleanCore.Attacker
import TamaleanCore.CyclicCover

/-!
# Generic deconstruction-knowledge extraction boundaries

The symbolic producer graph for `KD(t)` is recursive: a destructor may produce
`KD(t)` from `KD(carrier)`, and the carrier can itself have been obtained through
another destructor.  Concrete traces are nevertheless well founded because the
premises of a producing step are available in its strict trace prefix.

This module packages that argument independently of any protocol.  It is driven
by the signature's lawful subterm-convergent rewrite axioms and by a decidable
registry coverage check.  A reachable `KD(target)` is collapsed to:

* an earlier network `Out(carrier)` consumed by `irecv`;
* a generic path of instantiated rewrite axioms from `carrier` to `target`; and
* every construction-knowledge (`KU`) premise required along that path, together
  with a concrete earlier state in which it was available.

The only registry assumption is `kdSourceCoverCheck = true`.  It checks that no
registered rule outside `irecv` and the supplied generated `kdApply` rules can
conclude a non-clashing `KD` fact.  Thus protocols do not need hand-written
`kd_only_...` inversion lemmas, while registries with extra attacker rules must
explicitly extend or replace this analysis.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

namespace DeductionBoundary

/-- The open query used to conservatively identify rules that may conclude a
deconstruction-knowledge fact. -/
def kdQuery : GFactPattern Sig := .KD (.metaVar ⟨0⟩)

/-- The generated rules admitted as immediate `KD` producers. -/
def kdSourceRules (Sig : GProtocolSignature)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (GLawfulProtocolRule Sig) :=
  AttackerRules.irecv Sig :: axioms.map (AttackerRules.kdApply Sig)

/-- Decidable registry discipline for the generic extraction theorem.  Every
conclusion either clashes with the open `KD` query, or its rule is `irecv` or a
generated destructor rule for one of `axioms`. -/
def kdSourceCoverCheck (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      fp.clash kdQuery || decide (lr ∈ kdSourceRules Sig axioms)

/-- The decidable check is a covering proof for the open `KD` query. -/
theorem kdSourceCoverCheck_sound (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (hcheck : kdSourceCoverCheck registry axioms = true) :
    registry.SourcesCovered kdQuery (kdSourceRules Sig axioms) := by
  intro dt htr k hk qv hconcl
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hconcl
  have hrulemem : (dt[k]'hk).lawfulRule ∈ registry.rules :=
    registry.rule_mem_of_traces htr hk
  have hrulecheck := List.all_eq_true.mp hcheck _ hrulemem
  have hfpcheck := List.all_eq_true.mp hrulecheck _ hfpmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hfpcheck
  rcases hfpcheck with hclash | hsource
  · exact absurd hfpeval
      (GFactPattern.clash_sound hclash (dt[k]'hk).valuation qv)
  · exact hsource

/-- One ground instance of a declared rewrite axiom followed backwards.

`carrierPattern` is one axiom argument containing the right-hand side.  It is a
`KD` premise of the generated rule.  Arguments not containing the right-hand
side are the rule's `KU` premises and become `requiredKeys`. -/
structure KDRewriteInstance
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (result carrier : Sig.GTerm) where
  rewriteRule : GLawfulRewriteRule Sig.toGTermSignature
  rewriteRule_mem : rewriteRule ∈ axioms
  valuation : Sig.TermValuation
  carrierPattern : Sig.GTermPattern
  carrier_mem : carrierPattern ∈ rewriteRule.rule.args
  carriesResult : rewriteRule.rule.rhs.occursIn carrierPattern = true
  result_eq : rewriteRule.rule.rhs.eval valuation = result
  carrier_eq : carrierPattern.eval valuation = carrier

namespace KDRewriteInstance

/-- The concrete construction-knowledge arguments required by this destructor
instance.  The generated `kdApply` rule labels precisely the arguments not
containing its right-hand side as `KU` premises. -/
def requiredKeys {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {result carrier : Sig.GTerm}
    (edge : KDRewriteInstance axioms result carrier) : List Sig.GTerm :=
  (edge.rewriteRule.rule.args.filter
      (fun arg => ! edge.rewriteRule.rule.rhs.occursIn arg)).map
    (fun arg => arg.eval edge.valuation)

end KDRewriteInstance

/-- Subterm convergence guarantees at least one argument that can be followed as
the recursive `KD` carrier of a generated destructor step. -/
theorem exists_carrier
    (rewriteRule : GLawfulRewriteRule Sig.toGTermSignature) :
    ∃ arg ∈ rewriteRule.rule.args,
      rewriteRule.rule.rhs.occursIn arg = true := by
  have hv := rewriteRule.valid
  rw [GRewriteRule.valid] at hv
  simp only [Bool.and_eq_true] at hv
  exact List.any_eq_true.mp hv.2

/-- Inverting the network-receive root: a `KD(t)` conclusion determines the
`irecv` parameter. -/
theorem irecv_value_of_conclusion {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.irecv Sig)
    (hconcl : GFact.KD t ∈ step.conclusion) :
    step.valuation ⟨0⟩ = t := by
  rw [GStep.conclusion, hrule] at hconcl
  have : t = step.valuation ⟨0⟩ := by
    simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
      GFactPattern.eval] using hconcl
  exact this.symm

/-- The `Out(t)` carrier consumed by an `irecv` step concluding `KD(t)`. -/
theorem irecv_out_premise {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.irecv Sig)
    (hconcl : GFact.KD t ∈ step.conclusion) :
    GFact.Out t ∈ step.premise := by
  have ht := irecv_value_of_conclusion hrule hconcl
  rw [GStep.mem_premise]
  refine ⟨.Out AttackerRules.x, ?_, ?_⟩
  · rw [hrule]
    simp [AttackerRules.irecv]
  · simp [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, ht]

/-- Inverting a generated destructor conclusion fixes its ground right-hand
side. -/
theorem kdApply_result_of_conclusion
    (rewriteRule : GLawfulRewriteRule Sig.toGTermSignature)
    {step : GStep Sig} {t : Sig.GTerm}
    (hrule : step.lawfulRule = AttackerRules.kdApply Sig rewriteRule)
    (hconcl : GFact.KD t ∈ step.conclusion) :
    rewriteRule.rule.rhs.eval step.valuation = t := by
  rw [GStep.conclusion, hrule] at hconcl
  have : t = rewriteRule.rule.rhs.eval step.valuation := by
    simpa [AttackerRules.kdApply, AttackerRules.kdApplyRule,
      GFactPattern.eval] using hconcl
  exact this.symm

/-- An axiom argument containing the right-hand side is a `KD` premise of its
generated destructor rule. -/
theorem kdApply_carrier_premise
    (rewriteRule : GLawfulRewriteRule Sig.toGTermSignature)
    {step : GStep Sig} {arg : Sig.GTermPattern}
    (hrule : step.lawfulRule = AttackerRules.kdApply Sig rewriteRule)
    (harg : arg ∈ rewriteRule.rule.args)
    (hoccurs : rewriteRule.rule.rhs.occursIn arg = true) :
    GFact.KD (arg.eval step.valuation) ∈ step.premise := by
  rw [GStep.mem_premise]
  refine ⟨.KD arg, ?_, rfl⟩
  rw [hrule]
  simp only [AttackerRules.kdApply, AttackerRules.kdApplyRule,
    List.mem_map]
  exact ⟨arg, harg, by simp [hoccurs]⟩

/-- An axiom argument not containing the right-hand side is a `KU` premise of
its generated destructor rule. -/
theorem kdApply_required_premise
    (rewriteRule : GLawfulRewriteRule Sig.toGTermSignature)
    {step : GStep Sig} {arg : Sig.GTermPattern}
    (hrule : step.lawfulRule = AttackerRules.kdApply Sig rewriteRule)
    (harg : arg ∈ rewriteRule.rule.args)
    (hoccurs : rewriteRule.rule.rhs.occursIn arg = false) :
    GFact.KU (arg.eval step.valuation) ∈ step.premise := by
  rw [GStep.mem_premise]
  refine ⟨.KU arg, ?_, rfl⟩
  rw [hrule]
  simp only [AttackerRules.kdApply, AttackerRules.kdApplyRule,
    List.mem_map]
  exact ⟨arg, harg, by simp [hoccurs]⟩

/-- A generic destructor path extracting `result` from `carrier`.  Each edge is
an instantiated declared rewrite axiom; the accumulated list contains exactly
the concrete `KU` arguments of the generated destructor rules followed by the
path. -/
inductive KDExtractionPath
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    Sig.GTerm → Sig.GTerm → List Sig.GTerm → Prop where
  | refl (t : Sig.GTerm) : KDExtractionPath axioms t t []
  | step {result next carrier : Sig.GTerm} {keys : List Sig.GTerm}
      (edge : KDRewriteInstance axioms result next)
      (tail : KDExtractionPath axioms next carrier keys) :
      KDExtractionPath axioms result carrier (edge.requiredKeys ++ keys)

/-- A concrete state, strictly before `upper`, in which construction knowledge
of `key` was available.  This is a proposition (rather than data stored in the
path), which lets obligation proofs compose through list membership without
choosing computational witnesses. -/
def KUObligation (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (upper : Nat) (key : Sig.GTerm) : Prop :=
  ∃ (stepAt : Nat) (state : GState Sig),
    stepAt < dt.length ∧ stepAt < upper ∧
      GSteps registry initialState (dt.take stepAt) state ∧
      GFact.KU key ∈ state

/-- Result of collapsing an arbitrary generated `KD` chain. -/
structure KDExtractionBoundary (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (dt : GDetailedTrace Sig) (target : Sig.GTerm) (upper : Nat) where
  carrier : Sig.GTerm
  outAt : Nat
  outAtLt : outAt < dt.length
  outBefore : GState Sig
  outPrefix : GSteps registry initialState (dt.take outAt) outBefore
  outAvailable : GFact.Out carrier ∈ outBefore
  outIsIrecv : (dt[outAt]'outAtLt).lawfulRule = AttackerRules.irecv Sig
  outBeforeUpper : outAt < upper
  obligationKeys : List Sig.GTerm
  obligation : ∀ key, key ∈ obligationKeys → KUObligation registry dt upper key
  path : KDExtractionPath axioms target carrier obligationKeys

/-- Collapse every reachable deconstruction-knowledge fact to the network
output from which its carrier originated.

The induction is on the strict trace prefix supplied by `fact_origin`, not on
term size.  This is what admits symbolic back-edges such as extracting `x` from
`pair(x,y)` repeatedly while keeping every concrete trace finite. -/
theorem kd_extraction_boundary (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (hcover : kdSourceCoverCheck registry axioms = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {state : GState Sig},
      GSteps registry initialState (dt.take i) state →
      ∀ {target : Sig.GTerm}, GFact.KD target ∈ state →
        Nonempty (KDExtractionBoundary registry axioms dt target i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro state hpre target hKD
      obtain ⟨p, hp, hpi, hconcl, _hrulemem, _hside⟩ := fact_origin hpre hKD
      have htr' := htr
      obtain ⟨_final, hsteps⟩ := htr'
      obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
      let targetVal : Sig.TermValuation := fun _ => target
      have hsource : (dt[p]'hp).lawfulRule ∈ kdSourceRules Sig axioms := by
        apply (kdSourceCoverCheck_sound registry axioms hcover) htr hp
          (qv := targetVal)
        simpa [kdQuery, targetVal, GFactPattern.eval,
          GTermPattern.eval] using hconcl
      rcases List.mem_cons.mp hsource with hirecv | hdestructor
      · have houtPremise : GFact.Out target ∈ (dt[p]'hp).premise :=
          irecv_out_premise hirecv hconcl
        exact ⟨
          { carrier := target
            outAt := p
            outAtLt := hp
            outBefore := state0
            outPrefix := hpre0
            outAvailable := htransition.premise_avail _ houtPremise
            outIsIrecv := hirecv
            outBeforeUpper := hpi
            obligationKeys := []
            obligation := by intro key hkey; simp at hkey
            path := .refl target }⟩
      · rw [List.mem_map] at hdestructor
        obtain ⟨rewriteRule, hrewriteMem, hrewriteEq⟩ := hdestructor
        have hrule : (dt[p]'hp).lawfulRule =
            AttackerRules.kdApply Sig rewriteRule := hrewriteEq.symm
        obtain ⟨carrierPattern, hcarrierMem, hcarrierOccurs⟩ :=
          exists_carrier rewriteRule
        let next : Sig.GTerm := carrierPattern.eval (dt[p]'hp).valuation
        have hcarrierPremise : GFact.KD next ∈ (dt[p]'hp).premise := by
          exact kdApply_carrier_premise rewriteRule hrule hcarrierMem hcarrierOccurs
        have hcarrierState : GFact.KD next ∈ state0 :=
          htransition.premise_avail _ hcarrierPremise
        obtain ⟨boundary⟩ := ih p hpi hpre0 hcarrierState
        let edge : KDRewriteInstance axioms target next :=
          { rewriteRule := rewriteRule
            rewriteRule_mem := hrewriteMem
            valuation := (dt[p]'hp).valuation
            carrierPattern := carrierPattern
            carrier_mem := hcarrierMem
            carriesResult := hcarrierOccurs
            result_eq := kdApply_result_of_conclusion rewriteRule hrule hconcl
            carrier_eq := rfl }
        exact ⟨
          { carrier := boundary.carrier
            outAt := boundary.outAt
            outAtLt := boundary.outAtLt
            outBefore := boundary.outBefore
            outPrefix := boundary.outPrefix
            outAvailable := boundary.outAvailable
            outIsIrecv := boundary.outIsIrecv
            outBeforeUpper := Nat.lt_trans boundary.outBeforeUpper hpi
            obligationKeys := edge.requiredKeys ++ boundary.obligationKeys
            obligation := by
              intro key hkey
              rcases List.mem_append.mp hkey with hnew | hold
              · simp only [KDRewriteInstance.requiredKeys, List.mem_map] at hnew
                obtain ⟨arg, harg, hargEval⟩ := hnew
                obtain ⟨hargMem, hargDoesNotCarry⟩ := List.mem_filter.mp harg
                have hargOccurs : rewriteRule.rule.rhs.occursIn arg = false := by
                  simpa using hargDoesNotCarry
                have hkuPremise : GFact.KU (arg.eval (dt[p]'hp).valuation) ∈
                    (dt[p]'hp).premise :=
                  kdApply_required_premise rewriteRule hrule hargMem hargOccurs
                have hkuState : GFact.KU (arg.eval (dt[p]'hp).valuation) ∈ state0 :=
                  htransition.premise_avail _ hkuPremise
                rw [← hargEval]
                exact ⟨p, state0, hp, hpi, hpre0, hkuState⟩
              · obtain ⟨q, previousState, hq, hqp, hqpre, hqKU⟩ :=
                  boundary.obligation key hold
                exact ⟨q, previousState, hq, Nat.lt_trans hqp hpi, hqpre, hqKU⟩
            path := .step edge boundary.path }⟩

/-- A `coerce` step concluding `KU(t)` has `KD(t)` available in its strict
pre-state. -/
theorem coerce_kd_before {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {p : Nat} (hp : p < dt.length)
    (hcoerce : (dt[p]'hp).lawfulRule = AttackerRules.coerce Sig)
    {t : Sig.GTerm} (hKU : GFact.KU t ∈ (dt[p]'hp).conclusion) :
    ∃ state,
      GSteps registry initialState (dt.take p) state ∧ GFact.KD t ∈ state := by
  have ht : (dt[p]'hp).valuation ⟨0⟩ = t := by
    rw [GStep.conclusion, hcoerce] at hKU
    have heq : t = (dt[p]'hp).valuation ⟨0⟩ := by
      simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
        GFactPattern.eval] using hKU
    exact heq.symm
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
  have hKDPremise : GFact.KD t ∈ (dt[p]'hp).premise := by
    rw [GStep.mem_premise]
    refine ⟨.KD AttackerRules.x, ?_, ?_⟩
    · rw [hcoerce]
      simp [AttackerRules.coerce]
    · simp [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, ht]
  exact ⟨state0, hpre0, htransition.premise_avail _ hKDPremise⟩

/-- Generic entry point for a `KU` chase whose immediate producer is `coerce`:
compose its strict-prefix `KD` premise with `kd_extraction_boundary`. -/
theorem coerce_conclusion_extraction_boundary (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (hcover : kdSourceCoverCheck registry axioms = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {p : Nat} (hp : p < dt.length)
    (hcoerce : (dt[p]'hp).lawfulRule = AttackerRules.coerce Sig)
    {t : Sig.GTerm} (hKU : GFact.KU t ∈ (dt[p]'hp).conclusion) :
    Nonempty (KDExtractionBoundary registry axioms dt t p) := by
  obtain ⟨state, hpre, hKD⟩ := coerce_kd_before htr hp hcoerce hKU
  exact kd_extraction_boundary registry axioms hcover htr p hpre hKD

end DeductionBoundary

end TamaleanCore
