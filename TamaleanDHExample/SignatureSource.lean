import TamaleanDHExample.SignatureOrigin
import TamaleanDHExample.SourcesGroup

/-!
# The signature-origin source: this model's counterpart of Tamarin's `types [sources]`

`dh.spthy` gives Tamarin one protocol-specific sources lemma, `types`: whenever Alice
receives `y` inside the message `m`, either the attacker knew `y` before, or Bob logged
`OUT_BOB(m)` for that message.  Tamarin uses it to refine its precomputed sources for
signed messages: without it, every lemma loops on "the signature came out of a message
that contains it".

`types` cannot play that role here.  A source case can only name facts available earlier,
and `types` concludes an action (`OUT_BOB`) and a time ordering.  Even with it, Tamalean
would still loop, because Tamarin's use of it relies on a derivation normal form
(the attacker never takes apart a message it already knows) that Tamalean's trace
semantics does not impose.

This file supplies the model's sources lemma in the form the search can use:

  if the attacker knows `sign(m, k)`, then an honest step output `sign(m, k)` earlier,
  or the attacker knew `k` earlier.

It is the counterpart of `types` in that it is the one protocol-specific input to the plan
search (long-term-key and DH-key secrecy are derived generically), and like `types` it is
proved once, by induction over the trace
(`SignatureOrigin.sig_invariant`, which covers Alice's echoed `Y` and Bob's received `X`
alike).  Unlike `types`, its proof is written by hand; Tamarin proves `types` itself.

The model's sources are this refinement followed by the generic source for formatted
messages (`SourcesGroup.formatKUSources`); the generic source for signed messages is
replaced by this one.  With the generic `KU` refinement appended (the exposure analysis for an
honest fresh name, then the possibility analysis for an honest DH key), they are the default
sources for `DH.baseRegistry` (`PossibilityLaw.lean`).
-/

namespace TamaleanDHExample.SignatureSource

open TamaleanCore TamaleanCore.Refutation.Checker
open TamaleanCore.KnowledgeInvariant
open TamaleanDHExample
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory

private abbrev TP := protocolSig.GTermPattern
private abbrev Term := protocolSig.GTerm
private abbrev mv (i : Nat) : TP := .metaVar ⟨i⟩

local notation "N" => registry.theory.normTerm

/-- Normalization is argument-wise at `sign`. -/
theorem norm_sign (a b : Term) :
    N (.func Fun.sign [a, b]) = .func Fun.sign [N a, N b] := by
  simp [Types.norm_argwise (f := Fun.sign) (by decide) [a, b]]

/-! ## Steps that log `KU` -/

/-- A rule that concludes and logs one `KU pat` concludes whatever it logs. -/
theorem ku_conclusion_of_label {step : GStep protocolSig} {pat : protocolSig.GTermPattern}
    (hC : step.lawfulRule.rule.conclusions = [.KU pat])
    (hA : step.lawfulRule.rule.actions = [.KU pat]) {t : Term}
    (h : GAction.KU t ∈ step.label) : GFact.KU t ∈ step.conclusion := by
  rw [GStep.label, hA] at h
  rw [GStep.conclusion, hC]
  simp only [List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton,
    evalT_actKU, GAction.KU.injEq] at h
  simp [h]

/-- **The steps that log `KU`** are `coerce`, `pub`, `gen_fresh` and the construction rules:
protocol rules log protocol actions only, and the other attacker rules log no `KU`. -/
theorem ku_label_rule {step : GStep protocolSig} (hmem : step.lawfulRule ∈ registry.rules)
    {t : Term} (h : GAction.KU t ∈ step.label) :
    step.lawfulRule = AttackerRules.coerce protocolSig ∨
      step.lawfulRule = AttackerRules.pub protocolSig ∨
      step.lawfulRule = AttackerRules.genFresh protocolSig ∨
      ∃ f, protocolSig.isDestructor f = false ∧
        step.lawfulRule.rule = AttackerRules.kuApplyRule protocolSig f := by
  rcases rule_cases Types.registry_split hmem with hb | ⟨f, hf, hku⟩ | ⟨ax, _, hkd⟩ | hps
  · rcases hb with h' | h' | h' | h' | h' | h' | h'
    · rw [GStep.label, h'] at h
      simp [AttackerRules.fr, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rw [GStep.label, h'] at h
      simp [AttackerRules.isend, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.irecv] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.iequality] at h
  · exact .inr (.inr (.inr ⟨f, hf, hku⟩))
  · rw [GStep.label, hkd] at h; simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at h
  · rcases hps with ⟨f, -, -, i, -, hkdt⟩ | hps
    · -- a theory-deconstruction step (`d_exp`, …) logs no action at all
      obtain ⟨ap, hap, -⟩ := GStep.mem_label.mp h
      rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
    · obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
      obtain ⟨s, args, rfl⟩ := Types.registry_split.action_shape hps hap
      simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at hev

section Avail

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

/-- A step's conclusions are available after it. -/
private theorem conclusion_mem' {s s' : GState protocolSig} {ra : GStep protocolSig}
    (h : GTransition registry s ra s') {f : GFact protocolSig} (hf : f ∈ ra.conclusion) :
    f ∈ s' := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    by_cases hp : f.isPersistent = true
    · refine GState.mem_def.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
      rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hf, hp⟩
    · refine GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
      rw [filterLinear, Multiset.mem_filter]
      exact ⟨hf, by simpa using hp⟩

include htr in
/-- A fact the step at `j` concluded is available after the first `j + 1` steps. -/
theorem avail_after {j : Nat} (hj : j < dt.length) {f : GFact protocolSig}
    (hf : f ∈ (dt[j]'hj).conclusion) :
    ∃ s, GSteps registry initialState (dt.take (j + 1)) s ∧ f ∈ s := by
  obtain ⟨s0, s1, hpre0, htrans⟩ := htr.choose_spec.decompose hj
  refine ⟨s1, ?_, conclusion_mem' htrans hf⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  exact GSteps.ext hpre0 htrans

include htr in
/-- A step that logs `KU t` concludes `KU t`. -/
theorem ku_conclusion_of_ku_label {j : Nat} (hj : j < dt.length) {t : Term}
    (hlab : GAction.KU t ∈ (dt[j]'hj).label) : GFact.KU t ∈ (dt[j]'hj).conclusion := by
  rcases ku_label_rule (registry.rule_mem_of_traces htr hj) hlab with h | h | h | ⟨f, _, h⟩
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (by rw [h]; rfl) (by rw [h]; rfl) hlab

end Avail

section SigSource
variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

/-- A signature is not its own key. -/
private theorem sign_ne_arg (m k : Term) : (GTerm.func Fun.sign [m, k] : Term) ≠ k := by
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

/-- A step that logs `KU` has exactly one conclusion. -/
theorem conclusion_unique_of_ku_label {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Term} (h : GAction.KU t ∈ step.label)
    {F G : GFact protocolSig} (hF : F ∈ step.conclusion) (hG : G ∈ step.conclusion) :
    F = G := by
  rcases ku_label_rule hmem h with h' | h' | h' | ⟨f, _, h'⟩
  · simp only [GStep.conclusion, h', AttackerRules.coerce, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]
  · simp only [GStep.conclusion, h', AttackerRules.pub, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]
  · simp only [GStep.conclusion, h', AttackerRules.genFresh, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]
  · simp only [GStep.conclusion, h', AttackerRules.kuApplyRule, Multiset.mem_coe,
      List.map_cons, List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]

/-- Protocol steps conclude no attacker knowledge. -/
theorem proto_no_knowledge {r : Nat} (hr : r < dt.length)
    (hps : (dt[r]'hr).lawfulRule ∈ protocolRules) {S : Term} :
    GFact.KU S ∉ (dt[r]'hr).conclusion ∧ GFact.KD S ∉ (dt[r]'hr).conclusion := by
  constructor <;> intro h <;> obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp h <;>
    rcases Types.registry_split.conclusion_shape hps hfp with ⟨t, rfl⟩ | ⟨s, args, rfl⟩ <;>
    simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval] at hev

/-- A satisfied predicate on `Nat` has a least witness. -/
private theorem exists_min {P : Nat → Prop} :
    ∀ q, P q → ∃ q₀, q₀ ≤ q ∧ P q₀ ∧ ∀ p < q₀, ¬ P p := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    by_cases h : ∃ p < q, P p
    · obtain ⟨p, hp, hPp⟩ := h
      obtain ⟨q₀, hle, hP, hmin⟩ := ih p hp hPp
      exact ⟨q₀, by omega, hP, hmin⟩
    · exact ⟨q, Nat.le_refl _, hq, fun p hp hPp => h ⟨p, hp, hPp⟩⟩

/-- Known terms are normal forms. -/
theorem known_normal {q : Nat} {S : Term} (hK : KnownAt registry dt q S) : N S = S := by
  rcases hK with ⟨s, hpre, h⟩ | ⟨s, hpre, h⟩
  · have := Types.normFact_of_mem hpre h
    simpa [GTheory.normFact_eq, GFact.mapTerms] using this
  · have := Types.normFact_of_mem hpre h
    simpa [GTheory.normFact_eq, GFact.mapTerms] using this

include htr in
/-- **Signature origin, as a source.**  If `sign(m,k)` is attacker knowledge after `q` steps,
then before `q` either an honest output `Out(sign(m,k))` was available, or `KU(k)` was. -/
theorem sig_source (m k : Term) {q : Nat}
    (hK : KnownAt registry dt q (.func Fun.sign [m, k])) :
    ReachableFactBefore registry dt q (GFact.Out (.func Fun.sign [m, k])) ∨
      ReachableFactBefore registry dt q (GFact.KU k) := by
  classical
  have hSn := known_normal hK
  rw [norm_sign] at hSn
  simp only [GTerm.func.injEq, List.cons.injEq, true_and, and_true] at hSn
  obtain ⟨hmn, hkn⟩ := hSn
  obtain ⟨q₀, hq₀q, hq₀, hmin⟩ := exists_min (P := fun p => KnownAt registry dt p
    (.func Fun.sign [m, k])) q hK
  -- the step that created the first knowledge of `S`
  obtain ⟨j, hj, hjq₀, hC⟩ : ∃ j, ∃ hj : j < dt.length, j < q₀ ∧
      (GFact.KU (.func Fun.sign [m, k]) ∈ (dt[j]'hj).conclusion ∨
        GFact.KD (.func Fun.sign [m, k]) ∈ (dt[j]'hj).conclusion) := by
    rcases hq₀ with ⟨s, hpre, hKU⟩ | ⟨s, hpre, hKD⟩
    · obtain ⟨j, hj, hjq, hc, -, -⟩ := fact_origin hpre hKU
      exact ⟨j, hj, hjq, .inl hc⟩
    · obtain ⟨j, hj, hjq, hc, -, -⟩ := fact_origin hpre hKD
      exact ⟨j, hj, hjq, .inr hc⟩
  have hj1 : j + 1 = q₀ := by
    by_contra hne
    apply hmin (j + 1) (by omega)
    rcases hC with h | h
    · exact .inl (avail_after htr hj h)
    · exact .inr (avail_after htr hj h)
  rcases SignatureOrigin.sig_invariant htr m k q₀ _ (.refl _) hq₀ with
    ⟨r, hr, hrq₀, hps, hOut⟩ | ⟨j', hj', hj'q₀, hlab⟩
  · have hrj : r ≠ j := by
      intro hrj
      subst hrj
      rcases hC with h | h
      · exact (proto_no_knowledge hr hps).1 h
      · exact (proto_no_knowledge hr hps).2 h
    left
    obtain ⟨s, hs, hmem⟩ := avail_after htr hr hOut
    refine ⟨r + 1, by omega, s, hs, ?_⟩
    simpa [GTheory.normFact_eq, GFact.mapTerms, norm_sign, hmn, hkn] using hmem
  · have hKUk := ku_conclusion_of_ku_label htr hj' hlab
    by_cases hj'j : j' = j
    · subst hj'j
      exfalso
      have hmem := registry.rule_mem_of_traces htr hj'
      rcases hC with h | h
      · have := conclusion_unique_of_ku_label hmem hlab h hKUk
        simp only [GFact.KU.injEq] at this
        exact sign_ne_arg m k this
      · have := conclusion_unique_of_ku_label hmem hlab h hKUk
        simp at this
    · right
      obtain ⟨s, hs, hmem⟩ := avail_after htr hj' hKUk
      refine ⟨j' + 1, by omega, s, hs, ?_⟩
      simpa [GTheory.normFact_eq, GFact.mapTerms, hkn] using hmem

end SigSource

/-! ## Packaged as source refinements -/

/-- Normalized evaluation of the four fact patterns the refinement mentions. -/
theorem evalT_out_sign (m k : TP) (tv : protocolSig.TermValuation) :
    (GFactPattern.Out (.func Fun.sign [m, k])).evalT registry.theory tv =
      GFact.Out (.func Fun.sign [N (m.eval tv), N (k.eval tv)]) := by
  simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval,
    GTermPattern.eval_func]

theorem evalT_ku_sign (m k : TP) (tv : protocolSig.TermValuation) :
    (GFactPattern.KU (.func Fun.sign [m, k])).evalT registry.theory tv =
      GFact.KU (.func Fun.sign [N (m.eval tv), N (k.eval tv)]) := by
  simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval,
    GTermPattern.eval_func]

theorem evalT_kd_sign (m k : TP) (tv : protocolSig.TermValuation) :
    (GFactPattern.KD (.func Fun.sign [m, k])).evalT registry.theory tv =
      GFact.KD (.func Fun.sign [N (m.eval tv), N (k.eval tv)]) := by
  simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval,
    GTermPattern.eval_func]

theorem evalT_ku (k : TP) (tv : protocolSig.TermValuation) :
    (GFactPattern.KU k).evalT registry.theory tv = GFact.KU (N (k.eval tv)) := by
  simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval]

/-- The two cases: an honest output of the signature, or the signing key known. -/
def sigCases (m k : TP) : List (FactSourceCase protocolSig) :=
  [{ description := "sent by an honest role",
     ingredientFacts := [.Out (.func Fun.sign [m, k])] },
   { description := "signing key known", ingredientFacts := [.KU k] }]

/-- The cases do not depend on the context. -/
def sigAlts (m k : TP) (_ctx : Ctx protocolSig) : Option (List (FactSourceCase protocolSig)) :=
  some (sigCases m k)

/-- The shared soundness core: a realized context in which `sign(m,k)` is known at
`querySlot`. -/
theorem sigAlts_realize (m k : TP) {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {ctx : Ctx protocolSig} {querySlot : TimeMetaId}
    (tv : protocolSig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) (hq : querySlot.val < ctxSlotCeil ctx)
    (hK : KnownAt registry dt (iv querySlot) (.func Fun.sign [N (m.eval tv), N (k.eval tv)])) :
    ∃ sourceCase ∈ sigCases m k,
      CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  rcases sig_source htr _ _ hK with h | h
  · refine ⟨_, List.mem_cons_self .., ?_⟩
    apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
    intro F hF
    simp only [List.mem_singleton] at hF
    subst F
    rw [evalT_out_sign]; exact h
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
    intro F hF
    simp only [List.mem_singleton] at hF
    subst F
    rw [evalT_ku]; exact h

/-- The refined sources of `KU(sign(m, k))`. -/
def sigRefinedKU (m k : TP) : RefinedSources registry (.KU (.func Fun.sign [m, k])) where
  alternatives := sigAlts m k
  sound := by
    intro dt htr _hfu ctx cases hcases querySlot hknow hreal
    simp only [sigAlts, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hF⟩ := henv _ hknow
    have hq : querySlot.val < ctxSlotCeil ctx :=
      slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
    rw [evalT_ku_sign] at hF
    exact sigAlts_realize m k htr tv iv henv hq (.inl ⟨state, hpre, hF⟩)

/-- The refined sources of `KD(sign(m, k))`. -/
def sigRefinedKD (m k : TP) : RefinedSources registry (.KD (.func Fun.sign [m, k])) where
  alternatives := sigAlts m k
  sound := by
    intro dt htr _hfu ctx cases hcases querySlot hknow hreal
    simp only [sigAlts, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hF⟩ := henv _ hknow
    have hq : querySlot.val < ctxSlotCeil ctx :=
      slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
    rw [evalT_kd_sign] at hF
    exact sigAlts_realize m k htr tv iv henv hq (.inr ⟨state, hpre, hF⟩)

/-- The refinement schema for `KU(sign(?0, ?1))`. -/
def sigOriginKU : SourceRefinement registry where
  pattern := .KU (.func Fun.sign [mv 0, mv 1])
  sourcesFor := fun σ =>
    let m := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let q := GFactPattern.KU (.func Fun.sign [m, k])
    let result : Sources registry q :=
      { registry.rawSources q with refined := some (sigRefinedKU m k) }
    by simpa [q, m, k, GFactPattern.subst, GTermPattern.subst] using result

/-- The refinement schema for `KD(sign(?0, ?1))`. -/
def sigOriginKD : SourceRefinement registry where
  pattern := .KD (.func Fun.sign [mv 0, mv 1])
  sourcesFor := fun σ =>
    let m := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let q := GFactPattern.KD (.func Fun.sign [m, k])
    let result : Sources registry q :=
      { registry.rawSources q with refined := some (sigRefinedKD m k) }
    by simpa [q, m, k, GFactPattern.subst, GTermPattern.subst] using result

/-- The model's sources: the signature-origin refinement, then the generic source for
formatted messages.  (`SourcesGroup.signatureKUSources` has the same pattern as
`sigOriginKU` and would never be consulted after it.) -/
def sources : List (SourceRefinement registry) :=
  [sigOriginKU, sigOriginKD, SourcesGroup.formatKUSources]

end TamaleanDHExample.SignatureSource
