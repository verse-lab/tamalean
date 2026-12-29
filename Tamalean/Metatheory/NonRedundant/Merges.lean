module

public import Tamalean.Metatheory.NonRedundant.TraceSurgery
import Tamalean.Metatheory.Normalized.Origination

/-!
# The merges: the attacker derives each piece of knowledge once

Tamarin's normal-form conditions N5↑ and N5↓ (CSF'12, §V-C, condition N5): two conclusions
`K↑(m)` of a normal dependency graph are one conclusion, and so are two conclusions `K↓(m)`.  A
second derivation of a fact the attacker already knows adds nothing, since knowledge is
persistent.  Tamarin's constraint solver enforces them in its simplifier, by merging the nodes
(`enforceNodeUniqueness` in `lib/theory/src/Theory/Constraint/Solver/Simplify.hs`, the
constraint rules `N5_u` and `N5_d`): two `KU` actions of one term (`allKUActions`), and two nodes
with a `KD` conclusion of one term (`allKDConcs`, `Theory/Constraint/System.hs`), are identified.

Here they are redundancy criteria, one per kind of knowledge, both instances of one criterion
for the facts a predicate `P` selects (`MergedBy P`):

* **the criterion**: no step *derives* a selected fact that an earlier step concluded.  A step
  derives `f` (`GStep.Derives`) when `f` is its only conclusion and it logs only `KU` actions:
  Tamalean's `coerce`, `pub`, `gen_fresh` and construction rules derive the `KU t` they log,
  `irecv` and the deconstruction rules the `KD t` they conclude, logging nothing.  For `KU`
  facts it is N5↑ (`kuMerges`), for `KD` facts N5↓ (`kdMerges`).
* **the redundancy elimination** (`mergeEliminate`, a removal): every step deriving a selected
  fact an earlier step concluded is dropped.  The first derivation of a fact is kept, so a
  dropped step's conclusion is a persistent fact the state already has, and the trace stays a
  trace (`GSteps.drop`); the dropped steps log only `KU` actions, so `kuFreeLabels` is kept.
  The result is a sublist, so every earlier criterion of the library's shapes is kept for free.

Both `KU` and `KD` facts are persistent in Tamalean's semantics (`GFact.isPersistent`, Tamarin's
`!K↑`, `!K↓`), so the two merges have the same proof.  No normalizer is involved in a fact's
identity: the terms of a trace are normal forms, equal exactly when they are equal modulo the
equations, so the merges hold for every theory.

On a registry whose rules derive the knowledge they conclude alone (`GRuleRegistry.kuDerivesB`,
`GRuleRegistry.kdDerivesB`; every registry with Tamalean's attacker rules passes both, decided
once per model) the criteria say exactly what Tamarin's conditions say: no two steps conclude one
`KU` fact, and no two one `KD` fact (`kuMerged_iff`, `kdMerged_iff`).  The checker uses them
through their evidence (`Refutation.Checker.ReductionEvidence`): on a non-redundant trace two
steps logging `KU u` are one step (`kuLogged_unique`, with `GRuleRegistry.kuLogDerivesB`), and two
steps concluding `KD u` are one step (`kdConcluded_unique`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Knowledge facts, and the steps that derive them -/

/-- A fact of the attacker's construction knowledge, `KU(t)`, of a trace or of a rule. -/
def GFact.isKU {V : Type} : GFact Sig V → Bool
  | .KU _ => true
  | _ => false

/-- A fact of the attacker's deconstruction knowledge, `KD(t)`, of a trace or of a rule. -/
def GFact.isKD {V : Type} : GFact Sig V → Bool
  | .KD _ => true
  | _ => false

theorem GFact.isPersistent_of_isKU {f : GFact Sig} (h : f.isKU = true) : f.isPersistent = true :=
  by cases f <;> simp_all [GFact.isKU]

theorem GFact.isPersistent_of_isKD {f : GFact Sig} (h : f.isKD = true) : f.isPersistent = true :=
  by cases f <;> simp_all [GFact.isKD]

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The step derives `f` alone**: `f` is its only conclusion, and it logs only `KU` actions.  It
reads only the step's conclusions and labels. -/
def GStep.Derives (st : GStep Sig) (f : GFact Sig) : Prop :=
  f ∈ st.conclusion ∧ (∀ g ∈ st.conclusion, g = f) ∧ ∀ a ∈ st.label, a.isKU = true

instance (st : GStep Sig) (f : GFact Sig) : Decidable (st.Derives f) := by
  unfold GStep.Derives
  infer_instance

/-! ## The criterion -/

/-- The step `b`, after the step `a`, derives no fact `P` selects that `a` concluded. -/
def MergedPair (P : GFact Sig → Bool) (a b : GStep Sig) : Prop :=
  ∀ f ∈ b.conclusion, P f = true → b.Derives f → f ∉ a.conclusion

instance (P : GFact Sig → Bool) : DecidableRel (MergedPair P) := fun a b => by
  unfold MergedPair
  infer_instance

/-- **The merge criterion for the facts `P` selects**: no step derives a selected fact that an
earlier step concluded.  For `KU` facts it is Tamarin's normal-form condition N5↑, for `KD` facts
its N5↓. -/
def MergedBy (P : GFact Sig → Bool) : GDetailedTrace Sig → Prop :=
  PairwiseOrdered (MergedPair P)

instance (P : GFact Sig → Bool) (dt : GDetailedTrace Sig) : Decidable (MergedBy P dt) := by
  unfold MergedBy PairwiseOrdered
  infer_instance

/-- A removal keeps the criterion. -/
theorem MergedBy.sublist {P : GFact Sig → Bool} {dt dt' : GDetailedTrace Sig}
    (h : MergedBy P dt) (hs : List.Sublist dt' dt) : MergedBy P dt' :=
  PairwiseOrdered.sublist h hs

/-- **The criterion reads only the steps' conclusions and labels**, so a pass that keeps them
keeps it. -/
theorem MergedBy.conclusionOnly (P : GFact Sig → Bool) : ConclusionOnly (MergedBy P) := by
  intro dt dt' heq h
  let R : Conclusion Sig × ActionLabel Sig → Conclusion Sig × ActionLabel Sig → Prop :=
    fun a b => ∀ f ∈ b.1, P f = true →
      (f ∈ b.1 ∧ (∀ g ∈ b.1, g = f) ∧ ∀ x ∈ b.2, x.isKU = true) → f ∉ a.1
  have key : ∀ l : GDetailedTrace Sig, MergedBy P l ↔
      (l.map fun st => (st.conclusion, st.label)).Pairwise R := by
    intro l
    rw [List.pairwise_map]
    rfl
  rw [key] at h ⊢
  rwa [← heq]

/-! ## The redundancy elimination -/

/-- A bounded existential over a multiset (`∃ f ∈ m, p f`) is decidable, by Mathlib's
`Multiset.decidableExistsMultiset`, which is not an instance. -/
local instance {α : Type} {m : Multiset α} {p : α → Prop} [DecidablePred p] :
    Decidable (∃ x ∈ m, p x) :=
  Multiset.decidableExistsMultiset

/-- **The step is redundant after the steps `pre`**, for the merges of the facts `P` selects: it
derives such a fact, which a step of `pre` concluded. -/
def mergeRedundant (P : GFact Sig → Bool) (pre : GDetailedTrace Sig) (st : GStep Sig) : Bool :=
  decide (∃ f ∈ st.conclusion, P f = true ∧ st.Derives f ∧ ∃ a ∈ pre, f ∈ a.conclusion)

/-- **The merge elimination**: every step that derives a fact `P` selects, which an earlier step
concluded, is dropped.  The first derivation of each fact stays. -/
def mergeEliminate (P : GFact Sig → Bool) (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun pre st => if !mergeRedundant P pre st then [st] else []

section Eliminate

variable (P : GFact Sig → Bool)

theorem mergeEliminate_sublist (dt : GDetailedTrace Sig) :
    List.Sublist (mergeEliminate P dt) dt :=
  GDetailedTrace.rewrite_sublist fun pre st _ => by
    by_cases h : mergeRedundant P pre st = true <;> simp [h]

theorem mergeEliminate_append_singleton (dt : GDetailedTrace Sig) (st : GStep Sig) :
    mergeEliminate P (dt ++ [st]) =
      mergeEliminate P dt ++ if !mergeRedundant P dt st then [st] else [] :=
  GDetailedTrace.rewrite_append_singleton dt st

/-- A redundant step derives a selected fact that a step before it concluded. -/
theorem of_mergeRedundant {pre : GDetailedTrace Sig} {st : GStep Sig}
    (h : mergeRedundant P pre st = true) :
    ∃ f, P f = true ∧ st.Derives f ∧ ∃ a ∈ pre, f ∈ a.conclusion := by
  simp only [mergeRedundant, decide_eq_true_eq] at h
  obtain ⟨f, -, hP, hd, ha⟩ := h
  exact ⟨f, hP, hd, ha⟩

/-- **The elimination keeps a trace a trace of the registry**, when the selected facts are
persistent: a dropped step concludes only a persistent fact that a step before it concluded,
which the state therefore has. -/
theorem mergeEliminate_traces {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hP : ∀ f, P f = true → f.isPersistent = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) : registry.DetailedTraces (mergeEliminate P dt) := by
  obtain ⟨_, hs⟩ := htr
  obtain ⟨t, ht, _⟩ := hs.drop (keep := fun pre st => !mergeRedundant P pre st)
    fun pre st s _ _ hpre _ hk => by
      have hk' : mergeRedundant P pre st = true := by simpa using hk
      obtain ⟨f, hPf, ⟨_, hall, _⟩, a, ha, hfa⟩ := of_mergeRedundant P hk'
      intro g hg
      rw [hall g hg]
      exact ⟨hP f hPf, hpre.concluded_mem ha hfa (hP f hPf)⟩
  exact ⟨t, ht⟩

/-- **The elimination keeps `kuFreeLabels`**: a dropped step logs only `KU` actions. -/
theorem kuFreeLabels_mergeEliminate (dt : GDetailedTrace Sig) :
    (mergeEliminate P dt).kuFreeLabels = dt.kuFreeLabels := by
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st _ => ?_
  by_cases h : mergeRedundant P pre st = true
  · obtain ⟨_, _, ⟨_, _, hlab⟩, _⟩ := of_mergeRedundant P h
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, GDetailedTrace.kuFreeLabels_nil]
    exact (GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab).symm
  · have h' : mergeRedundant P pre st = false := by simpa using h
    simp [h']

/-- **The elimination keeps a trace valid.** -/
theorem mergeEliminate_valid {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hP : ∀ f, P f = true → f.isPersistent = true) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) : registry.ValidTrace (mergeEliminate P dt) :=
  hv.of_kuFreeLabels (mergeEliminate_traces P hP hv.1) (kuFreeLabels_mergeEliminate P dt)

/-- **The elimination establishes the criterion**, on every list of steps: a kept step derives no
selected fact that a step before it concluded, kept or not. -/
theorem mergeEliminate_mergedBy (dt : GDetailedTrace Sig) : MergedBy P (mergeEliminate P dt) := by
  induction dt using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton dt st ih =>
      unfold MergedBy PairwiseOrdered
      rw [mergeEliminate_append_singleton, List.pairwise_append]
      refine ⟨ih, ?_, ?_⟩
      · split <;> simp
      · intro a ha b hb f hf hPf hd hfa
        by_cases hr : mergeRedundant P dt st = true
        · simp [hr] at hb
        · have hr' : mergeRedundant P dt st = false := by simpa using hr
          simp only [hr', Bool.not_false, ↓reduceIte, List.mem_singleton] at hb
          subst hb
          apply hr
          simp only [mergeRedundant, decide_eq_true_eq]
          exact ⟨f, hf, hPf, hd, a, (mergeEliminate_sublist P dt).subset ha, hfa⟩

end Eliminate

/-! ## The redundancy criteria -/

/-- **The merges of the facts `P` selects, as a redundancy criterion**, on top of earlier criteria
`Pre` that every removal keeps (`hPre`; every criterion on single steps or on ordered pairs of
steps does, `StepLocal.sublist`, `PairwiseOrdered.sublist`). -/
def mergeStep (registry : GRuleRegistry Sig) [RegistryCarrier registry] (P : GFact Sig → Bool)
    (hP : ∀ f, P f = true → f.isPersistent = true) {Pre : GDetailedTrace Sig → Prop}
    (hPre : ∀ {dt dt' : GDetailedTrace Sig}, List.Sublist dt' dt → Pre dt → Pre dt') :
    RedundancyStep registry Pre where
  criterion := MergedBy P
  eliminate := RedundancyStep.Pass.exists
    { eliminate := mergeEliminate P
      valid _ hv _ := mergeEliminate_valid P hP hv
      establishes dt _ _ := mergeEliminate_mergedBy P dt
      preserves dt _ h := hPre (mergeEliminate_sublist P dt) h
      labels dt _ _ := kuFreeLabels_mergeEliminate P dt }

/-- **Tamarin's normal-form condition N5↑**: no step derives a `KU t` that an earlier step
concluded. -/
def kuMerges (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {Pre : GDetailedTrace Sig → Prop}
    (hPre : ∀ {dt dt' : GDetailedTrace Sig}, List.Sublist dt' dt → Pre dt → Pre dt') :
    RedundancyStep registry Pre :=
  mergeStep registry GFact.isKU (fun _ => GFact.isPersistent_of_isKU) hPre

/-- **Tamarin's normal-form condition N5↓**: no step derives a `KD t` that an earlier step
concluded. -/
def kdMerges (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {Pre : GDetailedTrace Sig → Prop}
    (hPre : ∀ {dt dt' : GDetailedTrace Sig}, List.Sublist dt' dt → Pre dt → Pre dt') :
    RedundancyStep registry Pre :=
  mergeStep registry GFact.isKD (fun _ => GFact.isPersistent_of_isKD) hPre

/-! ## What the merges give: one step per piece of knowledge

The checker merges two slots logging `KU u`, or concluding `KD u`, on the traces the merges keep.
That needs the registry's rules to derive the knowledge they log or conclude, which every rule of
Tamalean's attacker does and no protocol rule contradicts (protocol rules log only protocol
actions and conclude no knowledge); a hand-built registry is checked as a model is.  On such a
registry the merges say exactly what Tamarin's N5↑ and N5↓ say: no two steps conclude one `KU`
fact, and no two one `KD` fact (`kuMerged_iff`, `kdMerged_iff`). -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
attribute [local instance] Tamalean.Metatheory.instDecidableExistsAndMemMultisetOfDecidablePred_tamalean

/-- Every rule that logs `KU p` derives `KU p` alone: its only conclusion is `KU p`, and it logs
only `KU` actions. -/
def GRuleRegistry.kuLogDerivesB (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap =>
    match ap with
    | .KU p => decide (lr.rule.conclusions = [.KU p]) && lr.rule.actions.all (·.isKU)
    | _ => true

/-- Every rule with a conclusion that `P` selects derives it alone: it has no other conclusion,
and it logs only `KU` actions. -/
def GRuleRegistry.derivesAloneB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (P : GFactPattern Sig → Bool) :
    Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    !P fp || (decide (lr.rule.conclusions = [fp]) && lr.rule.actions.all (·.isKU))

/-- Every rule with a conclusion `KU p` derives it alone. -/
abbrev GRuleRegistry.kuDerivesB (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  registry.derivesAloneB GFact.isKU

/-- Every rule with a conclusion `KD p` derives it alone. -/
abbrev GRuleRegistry.kdDerivesB (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  registry.derivesAloneB GFact.isKD

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
attribute [local instance] Tamalean.Metatheory.instDecidableExistsAndMemMultisetOfDecidablePred_tamalean

section Unique

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

private theorem actEvalT_isKU (T : GTheory Sig) (ap : GActionPattern Sig) (v : Sig.TermValuation) :
    (ap.evalT T v).isKU = ap.isKU := by
  cases ap <;> simp [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms,
    GAction.isKU]

private theorem labels_isKU {st : GStep Sig} (h : st.lawfulRule.rule.actions.all (·.isKU) = true) :
    ∀ a ∈ st.label, a.isKU = true := by
  intro a ha
  rw [GStep.label, Multiset.mem_coe, List.mem_map] at ha
  obtain ⟨ap, hap, rfl⟩ := ha
  rw [actEvalT_isKU]
  exact List.all_eq_true.mp h ap hap

/-- A step of the registry logging `KU u` derives `KU u` alone. -/
theorem GStep.derives_of_kuLogged (hB : registry.kuLogDerivesB = true) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) {u : Sig.GTerm} (h : GAction.KU u ∈ st.label) :
    st.Derives (.KU u) := by
  rw [GStep.label, Multiset.mem_coe, List.mem_map] at h
  obtain ⟨ap, hap, hev⟩ := h
  have hrule := List.all_eq_true.mp (List.all_eq_true.mp hB _ hmem) ap hap
  cases ap with
  | KU p =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨hc, hacts⟩ := hrule
      simp only [GActionPattern.evalT, st.theory.normAction_eq, GAction.eval,
        GAction.mapTerms, GAction.KU.injEq] at hev
      have hconc : st.conclusion = ↑[GFact.KU u] := by
        rw [GStep.conclusion, hc]
        simp [GFactPattern.evalT, st.theory.normFact_eq, GFact.eval, GFact.mapTerms, hev]
      refine ⟨by rw [hconc]; simp, fun g hg => by rw [hconc] at hg; simpa using hg,
        labels_isKU hacts⟩
  | Fresh _ | K _ | ProtoAction _ _ =>
      simp [GActionPattern.evalT, st.theory.normAction_eq, GAction.eval,
        GAction.mapTerms] at hev

end Unique
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Unique
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

theorem GFactPattern.evalT_isKU (T : GTheory Sig) (fp : GFactPattern Sig)
    (v : Sig.TermValuation) : (fp.evalT T v).isKU = fp.isKU := by
  cases fp <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    GFact.isKU]

theorem GFactPattern.evalT_isKD (T : GTheory Sig) (fp : GFactPattern Sig)
    (v : Sig.TermValuation) : (fp.evalT T v).isKD = fp.isKD := by
  cases fp <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    GFact.isKD]

end Unique
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Unique

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A step of the registry concluding a fact `P` selects derives it alone, when the registry's
rules derive the conclusions the pattern selector `Q` selects alone, and `Q` selects the patterns
of the facts `P` selects. -/
theorem GStep.derives_of_concluded {P : GFact Sig → Bool} {Q : GFactPattern Sig → Bool}
    (hPQ : ∀ (T : GTheory Sig) fp v, P (fp.evalT T v) = Q fp) (hB : registry.derivesAloneB Q = true)
    {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules) {f : GFact Sig} (hPf : P f = true)
    (h : f ∈ st.conclusion) : st.Derives f := by
  have h' := h
  rw [GStep.conclusion, Multiset.mem_coe, List.mem_map] at h'
  obtain ⟨fp, hfp, hev⟩ := h'
  have hev' : fp.evalT st.theory st.valuation = f := hev
  have hrule := List.all_eq_true.mp (List.all_eq_true.mp hB _ hmem) fp hfp
  have hQ : Q fp = true := by rw [← hPQ st.theory fp st.valuation, hev']; exact hPf
  simp only [hQ, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hrule
  obtain ⟨hc, hacts⟩ := hrule
  have hconc : st.conclusion = ↑[f] := by
    rw [GStep.conclusion, hc]
    simp [hev']
  exact ⟨h, fun g hg => by rw [hconc] at hg; simpa using hg, labels_isKU hacts⟩

/-- A step of the registry concluding `KD u` derives `KD u` alone. -/
theorem GStep.derives_of_kdConcluded (hB : registry.kdDerivesB = true) {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) {u : Sig.GTerm} (h : GFact.KD u ∈ st.conclusion) :
    st.Derives (.KD u) :=
  GStep.derives_of_concluded GFactPattern.evalT_isKD hB hmem rfl h

/-- Two steps of a trace meeting the merges for `P`, the later deriving a selected fact the
earlier concluded, are one step. -/
theorem MergedBy.eq_of_derives {P : GFact Sig → Bool} {dt : GDetailedTrace Sig}
    (hn : MergedBy P dt) {i j : Nat} (hi : i < dt.length) (hj : j < dt.length) {f : GFact Sig}
    (hPf : P f = true) (hfi : f ∈ (dt[i]'hi).conclusion) (hfj : f ∈ (dt[j]'hj).conclusion)
    (hdi : (dt[i]'hi).Derives f) (hdj : (dt[j]'hj).Derives f) : i = j := by
  have hpw := List.pairwise_iff_getElem.mp hn
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hfi (hpw i j hi hj hlt f hfj hPf hdj)
  · exact heq
  · exact absurd hfj (hpw j i hj hi hgt f hfi hPf hdi)

/-- **N5↑ on the trace**: on a trace of the registry meeting the merges of `KU` facts, two steps
logging `KU u` are one step. -/
theorem kuLogged_unique (hB : registry.kuLogDerivesB = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : MergedBy GFact.isKU dt) {i j : Nat}
    (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (hli : GAction.KU u ∈ (dt[i]'hi).label) (hlj : GAction.KU u ∈ (dt[j]'hj).label) : i = j := by
  have hdi := GStep.derives_of_kuLogged hB (registry.rule_mem_of_traces htr hi) hli
  have hdj := GStep.derives_of_kuLogged hB (registry.rule_mem_of_traces htr hj) hlj
  exact hn.eq_of_derives hi hj rfl hdi.1 hdj.1 hdi hdj

/-- **N5↓ on the trace**: on a trace of the registry meeting the merges of `KD` facts, two steps
concluding `KD u` are one step. -/
theorem kdConcluded_unique (hB : registry.kdDerivesB = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hn : MergedBy GFact.isKD dt) {i j : Nat}
    (hi : i < dt.length) (hj : j < dt.length) {u : Sig.GTerm}
    (hci : GFact.KD u ∈ (dt[i]'hi).conclusion) (hcj : GFact.KD u ∈ (dt[j]'hj).conclusion) :
    i = j :=
  hn.eq_of_derives hi hj rfl hci hcj
    (GStep.derives_of_kdConcluded hB (registry.rule_mem_of_traces htr hi) hci)
    (GStep.derives_of_kdConcluded hB (registry.rule_mem_of_traces htr hj) hcj)

/-- **What the merges say, on Tamalean's rules**: on a trace of a registry whose rules derive
the conclusions `Q` selects alone (every model's, for `KU` and for `KD`), the merges of the facts
`P` selects hold exactly when no two steps conclude one such fact, which is how Tamarin states
N5↑ and N5↓. -/
theorem mergedBy_iff_unique {P : GFact Sig → Bool} {Q : GFactPattern Sig → Bool}
    (hPQ : ∀ (T : GTheory Sig) fp v, P (fp.evalT T v) = Q fp) (hB : registry.derivesAloneB Q = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    MergedBy P dt ↔ ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length) (f : GFact Sig),
      P f = true → f ∈ (dt[i]'hi).conclusion → f ∈ (dt[j]'hj).conclusion → i = j := by
  constructor
  · intro hn i j hi hj f hPf hfi hfj
    exact hn.eq_of_derives hi hj hPf hfi hfj
      (GStep.derives_of_concluded hPQ hB (registry.rule_mem_of_traces htr hi) hPf hfi)
      (GStep.derives_of_concluded hPQ hB (registry.rule_mem_of_traces htr hj) hPf hfj)
  · intro hu
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij f hfj hPf _ hfi => ?_
    exact absurd (hu i j hi hj f hPf hfi hfj) (Nat.ne_of_lt hij)

/-- N5↑ in Tamarin's words: no two steps conclude one `KU` fact. -/
theorem kuMerged_iff (hB : registry.kuDerivesB = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    MergedBy GFact.isKU dt ↔ ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
      (u : Sig.GTerm), GFact.KU u ∈ (dt[i]'hi).conclusion → GFact.KU u ∈ (dt[j]'hj).conclusion →
        i = j := by
  rw [mergedBy_iff_unique GFactPattern.evalT_isKU hB htr]
  refine ⟨fun h i j hi hj u => h i j hi hj _ rfl, fun h i j hi hj f hf => ?_⟩
  cases f <;> simp [GFact.isKU] at hf
  exact h i j hi hj _

/-- N5↓ in Tamarin's words: no two steps conclude one `KD` fact. -/
theorem kdMerged_iff (hB : registry.kdDerivesB = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    MergedBy GFact.isKD dt ↔ ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
      (u : Sig.GTerm), GFact.KD u ∈ (dt[i]'hi).conclusion → GFact.KD u ∈ (dt[j]'hj).conclusion →
        i = j := by
  rw [mergedBy_iff_unique GFactPattern.evalT_isKD hB htr]
  refine ⟨fun h i j hi hj u => h i j hi hj _ rfl, fun h i j hi hj f hf => ?_⟩
  cases f <;> simp [GFact.isKD] at hf
  exact h i j hi hj _

end Unique

end Tamalean.Metatheory
