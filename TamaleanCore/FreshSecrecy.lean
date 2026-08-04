import TamaleanCore.Deduction
import TamaleanCore.DeductionBoundary

/-!
# Generic secrecy kernel for honestly consumed fresh values

This module factors the protocol-independent induction behind nonce/key secrecy.
For a fresh value consumed by an honest (non-`gen_fresh`) step, reachable
construction knowledge can originate only from:

* `pub`, which is impossible for a fresh atom;
* `gen_fresh`, which conflicts with the honest consumption by freshness
  uniqueness;
* constructor application, whose result is not a fresh atom; or
* `coerce`, whose `KD` premise is collapsed by `DeductionBoundary` to a network
  output plus the concrete `KU` arguments of every destructor edge.

Only the last boundary is protocol-sensitive.  `OutputGuardCertificate` is the
single callback: inspecting an `Out` carrier that yields a fresh target must
either establish the desired escape condition, or identify an honestly consumed
fresh key among the generic `KU` obligations.  The latter is strictly earlier
and the generic strong induction recurses on it.

All producer sets are checked from the registry.  No protocol rule names or
function symbols occur in this file.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

namespace FreshSecrecy

open DeductionBoundary

/-! ## Checked source disciplines -/

/-- Open construction-knowledge query used by the registry coverage check. -/
def kuQuery : GFactPattern Sig := .KU (.metaVar ⟨0⟩)

/-- Every generic immediate producer of `KU`: coercion, public constants,
attacker-generated freshness, and one construction rule per constructor symbol. -/
def kuSourceRules (Sig : GProtocolSignature) : List (GLawfulProtocolRule Sig) :=
  [AttackerRules.coerce Sig, AttackerRules.pub Sig, AttackerRules.genFresh Sig] ++
    AttackerRules.kuApplyRules Sig

/-- Decidable coverage of every possible `KU` conclusion in a concrete registry. -/
def kuSourceCoverCheck (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      fp.clash kuQuery || decide (lr ∈ kuSourceRules Sig)

/-- The `KU` coverage check supplies the semantic `SourcesCovered` contract. -/
theorem kuSourceCoverCheck_sound (registry : GRuleRegistry Sig)
    (hcheck : kuSourceCoverCheck registry = true) :
    registry.SourcesCovered kuQuery (kuSourceRules Sig) := by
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

/-- Check that every `Fr(p)` conclusion carries the side condition
`isFresh(p)`.  This is what turns a reachable freshness resource into a
structurally fresh ground term; it is intentionally separate from
`frFromFreshB`, which supplies uniqueness of the resource. -/
def freshPayloadCheck (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Fr p => decide (GTermCondition.isFresh p ∈ lr.rule.sideConditions)
      | _ => true

/-- A reachable `Fr(t)` has a genuinely fresh payload when the registry passes
`freshPayloadCheck`. -/
theorem reachable_Fr_isFresh (registry : GRuleRegistry Sig)
    (hcheck : freshPayloadCheck registry = true)
    {dt : GDetailedTrace Sig} {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (hFr : GFact.Fr t ∈ state) : t.IsFresh := by
  obtain ⟨p, hp, _hpi, hconcl, hrule, hside⟩ := fact_origin hpre hFr
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hconcl
  have hrulecheck := List.all_eq_true.mp hcheck _ hrule
  have hfpcheck := List.all_eq_true.mp hrulecheck _ hfpmem
  cases fp with
  | Fr pattern =>
      simp only [decide_eq_true_eq] at hfpcheck
      have hfresh := hside (.isFresh pattern) hfpcheck
      simp only [GFactPattern.eval] at hfpeval
      injection hfpeval with heq
      simpa [GTermCondition.eval, heq] using hfresh
  | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
      simp only [GFactPattern.eval] at hfpeval
      exact (GFact.noConfusion hfpeval)

/-! ## Honest fresh uses -/

/-- A freshness resource consumed by a step other than the attacker's own
`gen_fresh` rule.  Protocol-generated nonces and registered long-term keys share
this same generic representation. -/
def HonestFreshUse (dt : GDetailedTrace Sig) (t : Sig.GTerm) : Prop :=
  ∃ p, ∃ hp : p < dt.length,
    GFact.Fr t ∈ filterLinear (dt[p]'hp).premise ∧
      (dt[p]'hp).lawfulRule ≠ AttackerRules.genFresh Sig

namespace HonestFreshUse

/-- A consumed honest freshness resource was available in a reachable pre-state,
so its payload is fresh under the checked registry discipline. -/
theorem isFresh {registry : GRuleRegistry Sig}
    (hpayload : freshPayloadCheck registry = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {t : Sig.GTerm} (use : HonestFreshUse dt t) : t.IsFresh := by
  obtain ⟨p, hp, hcons, _hnotGenFresh⟩ := use
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
  apply reachable_Fr_isFresh registry hpayload hpre0
  apply htransition.premise_avail
  exact (Multiset.mem_filter.mp hcons).1

end HonestFreshUse

/-! ## Protocol output callback -/

/-- The sole protocol-specific premise of the generic induction.

For every fresh target extracted from a network output, inspecting the output
must either establish `Escape dt` (for example, some `Reveal` action), or select
one of the path's concrete `KU` obligations and show that key was itself consumed
honestly as a freshness resource.  The boundary guarantees the selected key was
known in a strict trace prefix, enabling well-founded recursion. -/
structure OutputGuardCertificate (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (Escape : GDetailedTrace Sig → Prop) where
  analyze : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    ∀ {target : Sig.GTerm} {upper : Nat},
      (boundary : KDExtractionBoundary registry axioms dt target upper) →
      target.IsFresh →
      Escape dt ∨ ∃ key, key ∈ boundary.obligationKeys ∧ HonestFreshUse dt key

/-- Membership in the automatically generated constructor-rule list exposes the
underlying function symbol and rule equation needed by the generic fresh-term
rule-out. -/
theorem kuApplyRule_of_mem {lr : GLawfulProtocolRule Sig}
    (hmem : lr ∈ AttackerRules.kuApplyRules Sig) :
    ∃ f : Sig.FunSym, lr.rule = AttackerRules.kuApplyRule Sig f := by
  rw [AttackerRules.kuApplyRules, List.mem_map] at hmem
  obtain ⟨⟨f, hf⟩, _hfiltered, heq⟩ := hmem
  refine ⟨f, ?_⟩
  have hrule := congrArg (fun lawful : GLawfulProtocolRule Sig => lawful.rule) heq
  exact hrule.symm

/-! ## The generic strong-induction kernel -/

/-- Construction knowledge of an honestly consumed fresh value forces the
protocol's escape condition.

All immediate `KU` sources and every recursive `KD` destructor step are checked
from the registry.  The only protocol-specific reasoning is `guard.analyze` at
the finite `Out` boundary. -/
theorem honestFreshUse_and_KU_implies_escape
    (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (hKD : kdSourceCoverCheck registry axioms = true)
    (hKU : kuSourceCoverCheck registry = true)
    (hPayload : freshPayloadCheck registry = true)
    (hFrFromFresh : registry.frFromFreshB = true)
    (Escape : GDetailedTrace Sig → Prop)
    (guard : OutputGuardCertificate registry axioms Escape)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) :
    ∀ (i : Nat) (state : GState Sig),
      GSteps registry initialState (dt.take i) state →
      ∀ {t : Sig.GTerm}, HonestFreshUse dt t → GFact.KU t ∈ state →
        Escape dt := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro state hpre t huse hConstructible
      have hfresh : t.IsFresh := HonestFreshUse.isFresh hPayload htr huse
      obtain ⟨p, hp, hpi, hconcl, _hrulemem, hside⟩ :=
        fact_origin hpre hConstructible
      let targetVal : Sig.TermValuation := fun _ => t
      have hsource : (dt[p]'hp).lawfulRule ∈ kuSourceRules Sig := by
        apply (kuSourceCoverCheck_sound registry hKU) htr hp (qv := targetVal)
        simpa [kuQuery, targetVal, GFactPattern.eval,
          GTermPattern.eval] using hconcl
      rcases List.mem_append.mp hsource with hbase | hconstructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
        rcases hbase with hcoerce | hpub | hgenFresh
        · obtain ⟨boundary⟩ :=
            coerce_conclusion_extraction_boundary registry axioms hKD htr hp
              hcoerce hconcl
          rcases guard.analyze htr boundary hfresh with hescape |
              ⟨key, hkey, hkeyUse⟩
          · exact hescape
          · obtain ⟨q, keyState, hq, hqp, hqpre, hqKU⟩ :=
              boundary.obligation key hkey
            exact ih q (Nat.lt_trans hqp hpi) keyState hqpre hkeyUse hqKU
        · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
        · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
          exact (AttackerRules.genFresh_not_producer
            (registry := registry) (registry.frFromFresh_of_B hFrFromFresh)
            htr hfu hp hq hgenFresh hconcl hqcons hqnotGenFresh).elim
      · obtain ⟨f, hkuApply⟩ := kuApplyRule_of_mem hconstructor
        exact (AttackerRules.kuApply_not_producer hp hkuApply hconcl hfresh).elim

end FreshSecrecy

end TamaleanCore
