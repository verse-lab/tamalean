import TamaleanTheories.DHGroup.Theory
import TamaleanCore.TheorySources

/-!
# `KU` sources over the full DH theory

The one-step source analysis `ku_opaque_sources` ("`KU(f args)` was learned via `KD` or
built from `KU` of the arguments") is **false** for this theory, because it has collapse
rules: from `KU(h(a)^x)` and `KU(inv(x))` the attacker concludes `KU(h(a))` by one
`kuApply[exp]` step, and `exp(h(a), one)` collapses to `h(a)` outright.

What survives is the alien-head law `NormOpaqueOccurs`: a DH symbol applied to normal
arguments yields a term headed by a *non*-DH symbol only if that term already sat inside an
argument.  Proved here from the normal-form structure (`gNF` is a comb of atoms; an
alien-headed result is a single atom of the bag, hence a subterm of an argument — the
same argument as the weak freshness law, with "fresh atom" replaced by "alien-headed
term").  With it, the theory-generic `ku_opaque_sources_weak` gives the three-way source
analysis for every constructor outside the five DH symbols (`ku_opaque_sources`).
-/

namespace TamaleanTheories.DHGroup

open TamaleanCore TamaleanCore.Normalization TamaleanCore.Sorted

variable {TSig : GTermSignature}

/-! ## An alien-headed encoding is one of its atoms -/

section AlienHead

variable {mult inv one : TSig.FunSym}

/-- A Lankford normal form headed by an alien symbol is one of its numerator atoms. -/
theorem genc_eq_alien {P Q : List (GTerm TSig)} {g : TSig.FunSym} {bs : List (GTerm TSig)}
    (hm : g ≠ mult) (hi : g ≠ inv) (hu : g ≠ one)
    (h : genc mult inv one P Q = .func g bs) : GTerm.func g bs ∈ P := by
  have hl := ACU.encode_eq_alien hm hu h
  match Q, hl with
  | [], hl => rw [gList_nil] at hl; exact hl
  | q :: qs, hl =>
      have hmem : GTerm.func g bs ∈ sortedInsert (.func inv [Xor.encode mult one (q :: qs)]) P := by
        rw [← gList_cons]; exact hl
      rcases sortedInsert_mem hmem with h' | h'
      · injection h' with h1
        exact (hi h1).elim
      · exact h'

/-- …and hence a numerator atom of the bag it normalizes. -/
theorem gNF_eq_alien {X : SBag TSig} {g : TSig.FunSym} {bs : List (GTerm TSig)}
    (hm : g ≠ mult) (hi : g ≠ inv) (hu : g ≠ one)
    (h : gNF mult inv one X = .func g bs) : GTerm.func g bs ∈ X.1 := by
  rw [gNF_def] at h
  have h1 := genc_eq_alien hm hi hu h
  obtain ⟨c1, _⟩ := count_nfPair (GTerm.func g bs) X
  have := List.count_pos_iff.mpr h1
  exact List.count_pos_iff.mp (by omega)

end AlienHead

/-- The exponent layer yields an alien-headed result only from its base: `exp(b, one) = b`,
or `exp(exp(b', e'), e) = b'` when the exponents cancel. -/
theorem expTop_alien {exp one neutral : TSig.FunSym}
    {mul : GTerm TSig → GTerm TSig → GTerm TSig} {b e : GTerm TSig}
    {g : TSig.FunSym} {bs : List (GTerm TSig)} (hg : g ≠ exp) (hn : g ≠ neutral)
    (h : DHMonoid.expTop exp one neutral mul b e = .func g bs) :
    (GTerm.func g bs).IsSubterm b := by
  by_cases he : e = .func one []
  · subst he; rw [DHMonoid.expTop_one] at h; rw [h]; exact .refl _
  by_cases hb : b = .func neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he] at h
    injection h with h1
    exact (hn h1.symm).elim
  by_cases hna : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [DHMonoid.expTop_exp he] at h
    split at h
    · rw [h]; exact .func (by simp) (.refl _)
    · injection h with h1
      exact (hg h1.symm).elim
  · rw [DHMonoid.expTop_other he hb hna] at h
    injection h with h1
    exact (hg h1.symm).elim

variable (S : Symbols TSig)

/-- Unpacking `opaqueGate`: an opaque symbol is none of the five DH symbols. -/
theorem opaqueGate_ne {g : TSig.FunSym} (hg : opaqueGate S g = true) :
    g ≠ S.exp ∧ g ≠ S.mult ∧ g ≠ S.inv ∧ g ≠ S.one ∧ g ≠ S.neutral := by
  simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hg
  exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2, hg.2⟩

/-- **`top` yields an alien-headed term only by exposing it**: applied at a DH symbol, an
alien-headed result is a subterm of an argument. -/
theorem top_alien {f : TSig.FunSym} {args : List (GTerm TSig)} {g : TSig.FunSym}
    {bs : List (GTerm TSig)} (hf : opaqueGate S f = false) (hg : opaqueGate S g = true)
    (h : top S f args = .func g bs) : ∃ a ∈ args, (GTerm.func g bs).IsSubterm a := by
  obtain ⟨hge, hgm, hgi, hgu, hgn⟩ := opaqueGate_ne S hg
  by_cases hf₂ : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf₂, hl⟩ := hf₂
    match args, hl with
    | [a, b], _ =>
        rcases hf₂ with rfl | rfl
        · rw [top_mult, gmul] at h
          have hm := gNF_eq_alien hgm hgi hgu h
          rcases List.mem_append.mp hm with h' | h'
          · exact ⟨a, by simp, (gflat_atoms a _ (Or.inl h')).2⟩
          · exact ⟨b, by simp, (gflat_atoms b _ (Or.inl h')).2⟩
        · rw [top_exp] at h
          exact ⟨a, by simp, expTop_alien hge hgn h⟩
  · by_cases hf₁ : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := hf₁
      match args, hl with
      | [a], _ =>
          rw [top_inv, ginv] at h
          exact ⟨a, by simp, (gflat_atoms a _ (Or.inr (gNF_eq_alien hgm hgi hgu h))).2⟩
    · rw [top_id S f args hf₂ hf₁] at h
      injection h with h1
      subst h1
      rw [hf] at hg; cases hg

/-- **The alien-head law** for the DH group normalizer, with "in the theory" read off the
clash gate: the DH symbols are exactly the non-opaque ones. -/
theorem top_opaque_occurs : NormOpaqueOccurs (norm (top S)) (fun f => !opaqueGate S f) := by
  intro f args hf g bs h hg
  rw [norm_func] at h
  have hf' : opaqueGate S f = false := by simpa using hf
  have hg' : opaqueGate S g = true := by simpa using hg
  obtain ⟨a', ha', hsub⟩ := top_alien S hf' hg' h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, hsub⟩

/-! ## The carrier-level source lemma -/

variable {Sig : GProtocolSignature}

theorem theory_opaque_occurs (syms : Symbols Sig.toGTermSignature) :
    NormOpaqueOccurs (theory Sig syms).normTerm (fun f => !opaqueGate syms f) :=
  top_opaque_occurs syms

/-- **`KU` sources at any non-DH constructor, over Tamarin's full DH theory.**  A reachable
`KU(f args)` was coerced from `KD(f args)`, or built from `KU` of every argument, or
*collapsed out of* an earlier-known term `u` that contains `f args` — e.g. `u = f(args)^x`
together with `inv(x)`. -/
theorem ku_opaque_sources
    {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    {syms : Symbols Sig.toGTermSignature} (hth : registry.theory = theory Sig syms)
    (f : Sig.FunSym) (hf : opaqueGate syms f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine TamaleanCore.ku_opaque_sources_weak hstd (fun g => !opaqueGate syms g) ?_ ?_ f
    (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact theory_opaque_occurs syms
  · intro g hg as
    rw [hth]
    exact (rtheory syms).gated.argwise g (by simpa using hg) as

end TamaleanTheories.DHGroup
