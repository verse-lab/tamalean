import Tamalean.Theories.DHGroup.Factors
import Tamalean.Theories.DHGroup.MultRestricted
import Tamalean.Core.Normalized.DestructorFreeSound

/-!
# The factor invariant: the attacker knows the factors of every exposed product

For a registry over the DH group whose rules pass the multiplication restriction
(`multRestrictedB`), every valid trace has this property (CSF'12, extended version, Lemma 13):

    for every fact a step concludes and every product at an accessible position of one of its
    terms, every atom of the product's signed bag is known, itself or its inverse, as `KU` or as
    `KD`, in the state before the step.

It is `factor_invariant`, a theorem of every run from the initial state.  No redundancy criterion
is involved, and nothing is asked of the attacker's rule list beyond the check: the rules Tamarin's
attacker does not have (a deconstruction rule at the exponent, at either argument of `mult`, at
`inv` of any term, constructions that cancel) are covered because they pass it.

The proof follows the paper's.

* **A restricted rule makes no factor** (`FactorCarrier.rule_afactor`; the paper's Lemma 6, that a
  `*`-restricted rule is factor-restricted, with the instantiation Lemma 12).  A factor of an
  instance of a conclusion is a factor of an instance of a premise: a conclusion without `mult`
  gets its factors from its variables (the carrier's accessible-factor law, at every symbol on the
  way), and a variable or a term that a premise exposes sits at an accessible position of the
  premise's instance (`FactorCarrier.accessible_of_exposed`), since the carrier normalizes
  argument-wise above it.  For a rule that multiplies two known terms, a factor is an atom of the
  bag of one of the two, or one of their factors (`afactor_gmul`).
* **Along a run** (`FactorRestricted.transition`, `FactorRestricted.factorsKnown`), by
  induction: the premises of a step are in the state before it, where their factors are known;
  an atom of the bag of a known normal form is that term, its inverse's argument, or a factor of
  it (`DHCarrier.factor_cases`); and what is known stays known.

`FactorRestricted registry S` is what a registry must satisfy: its carrier has the
accessible-factor law (`FactorCarrier`, which holds of every carrier the frontend builds over
Diffie–Hellman), and the kernel evaluates the check to `true`.
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization
open Tamalean.Theories.DHMonoid (expTop_one)

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## The checks, unfolded -/

@[simp] theorem multFreeList_eq (mult : TSig.FunSym) (ts : List (GTerm TSig)) :
    multFreeList mult ts = ts.all (multFree mult) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [multFreeList, ih]

@[simp] theorem multFreePList_eq (mult : TSig.FunSym) (ps : List (GTermPattern TSig)) :
    multFreePList mult ps = ps.all (multFreeP mult) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [multFreePList, ih]

@[simp] theorem exposedList_eq (argwise : TSig.FunSym → Bool) (ps : List (GTermPattern TSig)) :
    exposedList argwise ps = ps.flatMap (exposed argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [exposedList, ih]

@[simp] theorem coveredList_eq (bound : List (GTermPattern TSig)) (sorted : List TermMetaId)
    (ps : List (GTermPattern TSig)) :
    coveredList bound sorted ps = ps.all (covered bound sorted) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [coveredList, ih]

/-- The terms of an evaluated fact pattern: its arguments, evaluated and normalized. -/
theorem terms_evalT (T : GTheory Sig) (F : GFactPattern Sig) (ρ : Sig.TermValuation) :
    (F.evalT T ρ).terms = F.termArgs.map fun p => T.normTerm (p.eval ρ) := by
  simp [GFactPattern.evalT, T.normFact_eq, List.map_map, Function.comp_def]

/-! ## A restricted rule makes no factor -/

namespace FactorCarrier

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}

/-- The carrier does not normalize argument-wise at `exp`: `exp(~x, one)` is `~x`. -/
theorem argwise_ne_exp (hT : FactorCarrier T S) {f : Sig.FunSym} (hf : T.argwise f = true) :
    f ≠ S.exp := by
  rintro rfl
  have h := T.argwise_sound S.exp hf [.fresh 0, .func S.one []]
  rw [hT.dh.exp_eq, hT.dh.one, hT.dh.fresh, expTop_one] at h
  cases h

/-- A term without `mult` has no factor: no symbol on the way makes one. -/
theorem not_afactor_of_multFree (hT : FactorCarrier T S) {u : Sig.GTerm} :
    ∀ t : Sig.GTerm, multFree S.mult t = true → ¬ AFactor S u (T.normTerm t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rw [hT.dh.fresh]; exact not_afactor_fresh _ _
  | const c => intro _; rw [hT.dh.const]; exact not_afactor_const _ _
  | func f args ih =>
      intro hmf hu
      simp only [multFree, multFreeList_eq, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hmf
      obtain ⟨a, ha, hua⟩ := hT.closed f args u (fun h => hmf.1 h.1) hu
      exact ih a ha (hmf.2 a ha) hua

/-- **What a premise term exposes sits at an accessible position of its instance**: above it the
carrier normalizes argument-wise, so the symbols on the way stay, and none is `exp`. -/
theorem accessible_of_exposed (hT : FactorCarrier T S) (ρ : Sig.TermValuation) {w : Sig.GTerm} :
    ∀ (p : Sig.GTermPattern) {q : Sig.GTermPattern}, q ∈ exposed T.argwise p →
      Accessible S.exp w (T.normTerm (q.eval ρ)) → Accessible S.exp w (T.normTerm (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro q hq h; rw [List.mem_singleton.mp hq] at h; exact h
  | concrete t => intro q hq h; rw [List.mem_singleton.mp hq] at h; exact h
  | func f args ih =>
      intro q hq h
      rw [exposed, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h
      · split at hq
        · rename_i hf
          rw [exposedList_eq, List.mem_flatMap] at hq
          obtain ⟨a, ha, hqa⟩ := hq
          rw [GTermPattern.eval_func, T.argwise_sound f hf]
          refine .arg ?_ (ih a ha hqa h)
          rw [accArgs_of_ne (hT.argwise_ne_exp hf), List.map_map]
          exact List.mem_map_of_mem (f := T.normTerm ∘ fun p => p.eval ρ) ha
        · simp at hq

/-- **The factors of an instance of a covered term without `mult` are factors of instances of the
exposed terms** (the paper's Lemma 12, for a term without a product). -/
theorem afactor_of_covered (hT : FactorCarrier T S) {bound : List Sig.GTermPattern}
    {sorted : List TermMetaId} {ρ : Sig.TermValuation} {u : Sig.GTerm}
    (hsorted : ∀ x ∈ sorted, ¬ AFactor S u (T.normTerm (ρ x))) :
    ∀ p : Sig.GTermPattern, multFreeP S.mult p = true → covered bound sorted p = true →
      AFactor S u (T.normTerm (p.eval ρ)) →
      ∃ q ∈ bound, AFactor S u (T.normTerm (q.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro _ hc hu
      simp only [covered, Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · exact ⟨_, hc, hu⟩
      · exact absurd hu (hsorted x hc)
  | concrete t =>
      intro hmf _ hu
      exact absurd hu (hT.not_afactor_of_multFree t hmf)
  | func f args ih =>
      intro hmf hc hu
      simp only [covered, coveredList_eq, Bool.or_eq_true, List.contains_iff_mem,
        List.all_eq_true] at hc
      rcases hc with hc | hc
      · exact ⟨_, hc, hu⟩
      · simp only [multFreeP, multFreePList_eq, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true] at hmf
        rw [GTermPattern.eval_func] at hu
        obtain ⟨a', ha', hua⟩ := hT.closed f _ u (fun h => hmf.1 h.1) hu
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        exact ih a ha (hmf.2 a ha) (hc a ha) hua

/-- A variable of sort public or fresh has an atom for a value, which has no factor. -/
theorem not_afactor_pinned (_hT : FactorCarrier T S) {r : GProtocolRule Sig}
    {ρ : Sig.TermValuation} (hside : ∀ c ∈ r.sideConditions, c.evalT T ρ) {x : TermMetaId}
    (hx : x ∈ r.pinnedMetas) (u : Sig.GTerm) : ¬ AFactor S u (T.normTerm (ρ x)) := by
  intro hu
  rcases GProtocolRule.mem_pinnedMetas hx with hc | hc
  · have h := hside _ hc
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    cases hv : T.normTerm (ρ x) with
    | fresh n => rw [hv] at hu; exact not_afactor_fresh _ _ hu
    | const c => rw [hv] at h; exact h
    | func f args => rw [hv] at h; exact h
  · have h := hside _ hc
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    cases hv : T.normTerm (ρ x) with
    | fresh n => rw [hv] at h; exact h
    | const c => rw [hv] at hu; exact not_afactor_const _ _ hu
    | func f args => rw [hv] at h; exact h

/-- **A rule that passes the check makes no factor** (the paper's Lemma 6, and the multiplication
case of its Lemma 13).  A factor of a term the rule concludes is a factor of a term of a premise,
or an atom of the signed bag of the term of a `KU` or `KD` premise. -/
theorem rule_afactor (hT : FactorCarrier T S) {r : GProtocolRule Sig}
    (hr : (multRestricted S.mult T.argwise r || multipliesKnown S.mult r) = true)
    {ρ : Sig.TermValuation} (hside : ∀ c ∈ r.sideConditions, c.evalT T ρ)
    {F : GFactPattern Sig} (hF : F ∈ r.conclusions) {t : Sig.GTerm}
    (ht : t ∈ (F.evalT T ρ).terms) {u : Sig.GTerm} (hu : AFactor S u t) :
    (∃ G ∈ r.premises, ∃ t' ∈ (G.evalT T ρ).terms, AFactor S u t') ∨
      ∃ G ∈ r.premises, ∃ t', (G.evalT T ρ = .KU t' ∨ G.evalT T ρ = .KD t') ∧
        InBag u (gflat S.mult S.inv S.one t') := by
  rw [terms_evalT, List.mem_map] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  have hpc : p ∈ r.conclusions.flatMap GFactPattern.termArgs := List.mem_flatMap.mpr ⟨F, hF, hp⟩
  rcases Bool.or_eq_true _ _ ▸ hr with hr | hr
  · -- multiplication restricted: the factor comes from an exposed term of a premise
    have hp' := List.all_eq_true.mp hr p hpc
    rw [Bool.and_eq_true] at hp'
    obtain ⟨q, hq, hqu⟩ := hT.afactor_of_covered
      (fun x hx => hT.not_afactor_pinned hside hx u) p hp'.1 hp'.2 hu
    rw [exposedTerms, exposedList_eq, List.mem_flatMap] at hq
    obtain ⟨p', hp'mem, hqp'⟩ := hq
    obtain ⟨G, hG, hp'G⟩ := List.mem_flatMap.mp hp'mem
    refine .inl ⟨G, hG, T.normTerm (p'.eval ρ), ?_, ?_⟩
    · rw [terms_evalT]; exact List.mem_map_of_mem hp'G
    · obtain ⟨a, b, hacc, hab⟩ := hqu
      exact ⟨a, b, hT.accessible_of_exposed ρ p' hqp' hacc, hab⟩
  · -- a product of two known terms
    have hp' := List.all_eq_true.mp hr p hpc
    match p, hp', hu with
    | .func f [p₁, p₂], hp', hu =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
        obtain ⟨⟨rfl, h₁⟩, h₂⟩ := hp'
        have known : ∀ {q : Sig.GTermPattern}, knownPremise r.premises q = true →
            InBag u (gflat S.mult S.inv S.one (T.normTerm (q.eval ρ))) →
            ∃ G ∈ r.premises, ∃ t', (G.evalT T ρ = .KU t' ∨ G.evalT T ρ = .KD t') ∧
              InBag u (gflat S.mult S.inv S.one t') := by
          intro q hq hb
          simp only [knownPremise, Bool.or_eq_true, List.contains_iff_mem] at hq
          rcases hq with hq | hq
          · exact ⟨_, hq, _, .inl (by simp [GFactPattern.evalT, T.normFact_eq,
              GFactPattern.eval, GFact.mapTerms]), hb⟩
          · exact ⟨_, hq, _, .inr (by simp [GFactPattern.evalT, T.normFact_eq,
              GFactPattern.eval, GFact.mapTerms]), hb⟩
        have factor : ∀ {q : Sig.GTermPattern}, knownPremise r.premises q = true →
            AFactor S u (T.normTerm (q.eval ρ)) →
            ∃ G ∈ r.premises, ∃ t' ∈ (G.evalT T ρ).terms, AFactor S u t' := by
          intro q hq hb
          simp only [knownPremise, Bool.or_eq_true, List.contains_iff_mem] at hq
          rcases hq with hq | hq
          · refine ⟨_, hq, _, ?_, hb⟩
            rw [terms_evalT]
            exact List.mem_map_of_mem (List.mem_singleton_self q)
          · refine ⟨_, hq, _, ?_, hb⟩
            rw [terms_evalT]
            exact List.mem_map_of_mem (List.mem_singleton_self q)
        have hu' : AFactor S u
            (gmul S.mult S.inv S.one (T.normTerm (p₁.eval ρ)) (T.normTerm (p₂.eval ρ))) := by
          simpa [hT.dh.mul_eq] using hu
        rcases afactor_gmul hu' with h | h | h | h
        · exact .inr (known h₁ h)
        · exact .inr (known h₂ h)
        · exact .inl (factor h₁ h)
        · exact .inl (factor h₂ h)

end FactorCarrier

/-! ## Along a run -/

/-- The term is **known** in the state: the state has `KU` of it or `KD` of it. -/
def Known (s : GState Sig) (u : Sig.GTerm) : Prop :=
  GFact.KU u ∈ s.persistent ∨ GFact.KD u ∈ s.persistent

/-- The term is **known up to inverse**: it is known, or its inverse is. -/
def KnownUpToInverse (S : Symbols Sig.toGTermSignature) (s : GState Sig) (u : Sig.GTerm) : Prop :=
  Known s u ∨ Known s (.func S.inv [u])

/-- **The factors of a state are known**: every accessible factor of every term of every fact of
the state is known in it, up to inverse. -/
def FactorsKnown (S : Symbols Sig.toGTermSignature) (s : GState Sig) : Prop :=
  ∀ f ∈ s, ∀ t ∈ f.terms, ∀ u, AFactor S u t → KnownUpToInverse S s u

instance (s : GState Sig) (u : Sig.GTerm) : Decidable (Known s u) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (S : Symbols Sig.toGTermSignature) (s : GState Sig) (u : Sig.GTerm) :
    Decidable (KnownUpToInverse S s u) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem Known.mono {s s' : GState Sig} (h : s.persistent ⊆ s'.persistent) {u : Sig.GTerm}
    (hu : Known s u) : Known s' u :=
  hu.imp (fun hu => h hu) (fun hu => h hu)

theorem KnownUpToInverse.mono {S : Symbols Sig.toGTermSignature} {s s' : GState Sig}
    (h : s.persistent ⊆ s'.persistent) {u : Sig.GTerm} (hu : KnownUpToInverse S s u) :
    KnownUpToInverse S s' u :=
  hu.imp (Known.mono h) (Known.mono h)

/-- **What the factor invariant asks of a registry** over the DH group at `S`: its carrier has
the accessible-factor law, and its rules pass the multiplication restriction, which the kernel
decides. -/
structure FactorRestricted (registry : GRuleRegistry Sig) (S : Symbols Sig.toGTermSignature) :
    Prop where
  /-- the carrier is one of the DH group, with the accessible-factor law -/
  carrier : FactorCarrier registry.theory S
  /-- every rule is multiplication restricted, or multiplies two terms it knows -/
  rules : multRestrictedB S registry = true

namespace FactorRestricted

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}

/-- A persistent premise of a step is in the persistent part of the state before it. -/
private theorem persistent_premise {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.premise)
    (hp : f.isPersistent = true) : f ∈ s.persistent := by
  cases h with
  | mk _ frame _ _ _ hpers =>
      exact hpers (by rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
                      exact ⟨hf, hp⟩)

private theorem persistent_subset {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') : s.persistent ⊆ s'.persistent := by
  cases h
  exact fun _ hf => Finset.mem_union_left _ hf

/-- **A step concludes no factor that is not known before it**, in a state whose factors are
known. -/
theorem conclusion (h : FactorRestricted registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : FactorsKnown S s) :
    ∀ f ∈ st.conclusion, ∀ t ∈ f.terms, ∀ u, AFactor S u t → KnownUpToInverse S s u := by
  intro f hf t ht u hu
  have hT : st.theory = registry.theory := hst.theory_eq
  have hrule : ruleRestricted S registry st.lawfulRule.rule = true :=
    List.all_eq_true.mp h.rules _ hst.rule_mem
  rw [GStep.conclusion, Multiset.mem_coe, List.mem_map] at hf
  obtain ⟨F, hF, rfl⟩ := hf
  rw [hT] at ht
  have hside : ∀ c ∈ st.lawfulRule.rule.sideConditions, c.evalT registry.theory st.valuation := by
    have := hst.side
    rwa [GStep.sideConditionsHold, hT] at this
  have hprem : ∀ G ∈ st.lawfulRule.rule.premises,
      G.evalT registry.theory st.valuation ∈ st.premise := by
    intro G hG
    rw [GStep.premise, Multiset.mem_coe, hT]
    exact List.mem_map_of_mem hG
  rcases h.carrier.rule_afactor hrule hside hF ht hu with ⟨G, hG, t', ht', hu'⟩ |
      ⟨G, hG, t', hk, hb⟩
  · exact hs _ (hst.premise_mem (hprem G hG)) t' ht' u hu'
  · -- an atom of the bag of a known normal form
    have hmem := hprem G hG
    have hnorm : registry.theory.normTerm t' = t' := by
      have hn : (G.evalT registry.theory st.valuation).terms.all
          (fun x => decide (registry.theory.normTerm x = x)) = true := by
        rw [terms_evalT]
        simp [registry.theory.normTerm_idempotent]
      rcases hk with hk | hk <;> rw [hk] at hn <;> simpa [GFact.terms] using hn
    have hknown : Known s t' := by
      rcases hk with hk | hk
      · exact .inl (persistent_premise hst (hk ▸ hmem) rfl)
      · exact .inr (persistent_premise hst (hk ▸ hmem) rfl)
    have hfact : ∀ w, AFactor S w t' → KnownUpToInverse S s w := by
      intro w hw
      rcases hk with hk | hk
      · exact hs _ (hst.premise_mem (hk ▸ hmem)) t' (by simp [GFact.terms]) w hw
      · exact hs _ (hst.premise_mem (hk ▸ hmem)) t' (by simp [GFact.terms]) w hw
    rcases h.carrier.dh.factor_cases hnorm hb with rfl | rfl | hw
    · exact .inl hknown
    · exact .inr hknown
    · exact hfact u hw

/-- **A transition keeps the factors known.** -/
theorem transition (h : FactorRestricted registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : FactorsKnown S s) : FactorsKnown S s' := by
  have hconcl := h.conclusion hst hs
  have hsub := persistent_subset hst
  cases hst with
  | mk st frame hmem htheory hside hpers =>
      intro f hf t ht u hu
      rcases GState.mem_def.mp hf with hlin | hper
      · rcases Multiset.mem_add.mp hlin with h1 | h2
        · exact (hs f (GState.mem_def.mpr (.inl (Multiset.mem_add.mpr (.inl h1)))) t ht u hu).mono
            hsub
        · exact (hconcl f (Multiset.mem_filter.mp h2).1 t ht u hu).mono hsub
      · rcases Finset.mem_union.mp hper with h1 | h2
        · exact (hs f (GState.mem_def.mpr (.inr h1)) t ht u hu).mono hsub
        · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
          exact (hconcl f h2.1 t ht u hu).mono hsub

/-- **Every state of a run from the initial state has its factors known.** -/
theorem factorsKnown (h : FactorRestricted registry S) {dt : GDetailedTrace Sig} {s : GState Sig}
    (hsteps : GSteps registry initialState dt s) : FactorsKnown S s := by
  induction hsteps with
  | refl => intro f hf; simp at hf
  | ext _ hlast ih => exact h.transition hlast ih

/-- **Every signed atom of a known term is known up to inverse**, in every state of a run: the
term is the atom or its inverse, or a product whose factors are known.  This is what makes the
known terms closed under multiplication (the paper's Lemmas 16 and 17). -/
theorem atoms_known (h : FactorRestricted registry S) {dt : GDetailedTrace Sig} {s : GState Sig}
    (hsteps : GSteps registry initialState dt s) {t : Sig.GTerm} (ht : Known s t)
    {u : Sig.GTerm} (hu : InBag u (gflat S.mult S.inv S.one t)) : KnownUpToInverse S s u := by
  have hnormal := (hsteps.state_normalized (initialState_normalized _)).2
  have hfact := h.factorsKnown hsteps
  have key : ∀ f ∈ s.persistent, f.terms = [t] → KnownUpToInverse S s u := by
    intro f hf hterms
    have hn : registry.theory.normTerm t = t := by
      have := congrArg GFact.terms (hnormal f hf)
      rw [registry.theory.normFact_eq, GFact.terms_mapTerms, hterms] at this
      simpa using this
    rcases h.carrier.dh.factor_cases hn hu with rfl | rfl | hw
    · exact .inl ht
    · exact .inr ht
    · exact hfact f (GState.mem_def.mpr (.inr hf)) t (by rw [hterms]; simp) u hw
  rcases ht with ht' | ht'
  · exact key _ ht' rfl
  · exact key _ ht' rfl

end FactorRestricted

/-- **The factor invariant** (CSF'12, extended version, Lemma 13), for a registry that passes the
multiplication restriction.  For every fact a step concludes and every product `mult(a, b)` at an
accessible position of one of its terms, every atom of the product's signed bag is known, itself
or its inverse, as `KU` or as `KD`, in the state before the step.  It holds of every run of the
registry from the initial state, with no redundancy criterion. -/
theorem factor_invariant {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
    (h : FactorRestricted registry S) {pre : GDetailedTrace Sig} {s s' : GState Sig}
    {st : GStep Sig} (hpre : GSteps registry initialState pre s)
    (hst : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.conclusion)
    {t : Sig.GTerm} (ht : t ∈ f.terms) {a b : Sig.GTerm}
    (hacc : Accessible S.exp (.func S.mult [a, b]) t) {u : Sig.GTerm}
    (hu : InBag u (gflat S.mult S.inv S.one (.func S.mult [a, b]))) :
    Known s u ∨ Known s (.func S.inv [u]) :=
  h.conclusion hst (h.factorsKnown hpre) f hf t ht u ⟨a, b, hacc, hu⟩

/-- The factor invariant at a step of a trace: some state before the step, reached by the steps
before it, knows the factors of what the step concludes. -/
theorem factor_invariant_at {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
    (h : FactorRestricted registry S) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} (hi : i < dt.length) :
    ∃ s, GSteps registry initialState (dt.take i) s ∧
      ∀ f ∈ dt[i].conclusion, ∀ t ∈ f.terms, ∀ u, AFactor S u t → KnownUpToInverse S s u := by
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s, s', hpre, hst⟩ := hsteps.decompose hi
  exact ⟨s, hpre, h.conclusion hst (h.factorsKnown hpre)⟩

end Tamalean.Theories.DHGroup
