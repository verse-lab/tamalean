module

public import Tamalean.Metatheory.Theories.DHModule.ClosureBuilt
public import Tamalean.Metatheory.Theories.DHModule.SumRestricted
public import Tamalean.Metatheory.Theories.TableCriteria
import Tamalean.Metatheory.Theories.DHModule.ZMod
import Tamalean.Metatheory.Theories.DHGroup.FactorInvariant
import Tamalean.Metatheory.Normalized.ArgwiseBound

/-!
# The sum invariant of additive Diffie–Hellman

The invariant of runs at a registry over additive Diffie–Hellman whose rules pass the sum
restriction (`sumRestrictedB`): `SumInv`, proved as `sum_invariant`, with `sum_invariant_at` at a
step of a trace.  `SumInvRequirements` is what it asks of the registry.

* **Terms**: terms without a fresh name, known terms, and the ring lemma
  (`MonomialsMultiplied.norm_add`, `norm_neg`, `norm_mult`).
* **Ring-given patterns**: `ringGiven_multiplied`.
* **Monomial-only patterns**: no instance is a sum or a negation
  (`not_isSumOrNeg_of_monomialOnly`, read in the denotation of group elements `gden`), and neither
  is a product of such factors (`not_isSumOrNeg_of_multFactors`, through its normal form).
* **Covered patterns**: `sumCovered_multiplied`.
* **Along a run**: the step (`SumInvRequirements.conclusion`, `SumInvRequirements.transition`),
  with the terms the attacker sent where it alone sends (`SentMultiplied`), and the induction.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom Accessible knownTerms accArgs_of_ne
  accArgs_subset accessible_func)
open Tamalean.Metatheory.Theories.ExpRing (den expo)
open Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Engine.Theories.ExpRing (rmul)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The invariant -/

section Invariant

/-- Every monomial of `x` is multiplied in `s`. -/
@[expose] def MonomialsMultiplied (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (s : GState Sig) (x : Sig.GTerm) : Prop :=
  ∀ e ∈ monomials S.toRing x, Multiplied T S.toRing s e

/-- Every sum or negation at an accessible position of `x` has its monomials multiplied in `s`. -/
@[expose] def SumsMultiplied (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (s : GState Sig) (x : Sig.GTerm) : Prop :=
  ∀ u, IsSumOrNeg S.add S.neg u → Accessible S.exp u x → MonomialsMultiplied T S s u

/-- **The sum invariant**: every sum or negation at an accessible position of a term of a fact of
`s` has its monomials multiplied in `s`. -/
@[expose] def SumInv (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) (s : GState Sig) :
    Prop :=
  ∀ f ∈ s, ∀ t ∈ f.terms, SumsMultiplied T S s t

/-- **What the attacker sent it can build**: every monomial of the term of an `In` fact of `s` is
multiplied in `s`.  It is asked where the attacker alone sends (`sendsKnownSum`). -/
@[expose] def SentMultiplied (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) (sent : Bool)
    (s : GState Sig) : Prop :=
  sent = true → ∀ t, GFact.In t ∈ s → MonomialsMultiplied T S s t

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} {s : GState Sig}

theorem MonomialsMultiplied.mono {s' : GState Sig} (h : s.persistent ⊆ s'.persistent)
    {x : Sig.GTerm} (hx : MonomialsMultiplied T S s x) : MonomialsMultiplied T S s' x :=
  fun e he => (hx e he).mono h

theorem SumsMultiplied.mono {s' : GState Sig} (h : s.persistent ⊆ s'.persistent)
    {x : Sig.GTerm} (hx : SumsMultiplied T S s x) : SumsMultiplied T S s' x :=
  fun u hu ha => (hx u hu ha).mono h

/-- A term at an accessible position of `x` has its sums among `x`'s. -/
theorem SumsMultiplied.of_accessible {x y : Sig.GTerm} (h : SumsMultiplied T S s x)
    (hy : Accessible S.exp y x) : SumsMultiplied T S s y :=
  fun u hu ha => h u hu (ha.trans hy)

end Invariant

/-! ## Terms -/

section Terms

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} {s : GState Sig}

private theorem multiplied_single {a : Sig.GTerm}
    (ha : Multiplied T S.toRing s (Finsupp.single a 1)) :
    ∀ n : ℕ, Multiplied T S.toRing s (Finsupp.single a n)
  | 0 => by rw [Finsupp.single_zero]; exact .zero
  | n + 1 => by rw [Finsupp.single_add]; exact .add (multiplied_single ha n) ha

/-- An exponent vector whose atoms are each multiplied is multiplied. -/
theorem multiplied_of_atoms {e : Sig.GTerm →₀ ℕ}
    (h : ∀ a ∈ e.support, Multiplied T S.toRing s (Finsupp.single a 1)) :
    Multiplied T S.toRing s e := by
  induction e using Finsupp.induction with
  | zero => exact .zero
  | single_add a n f haf hn ih =>
      have hfa : f a = 0 := Finsupp.notMem_support_iff.mp haf
      have ha : a ∈ (Finsupp.single a n + f).support := by simpa [hfa] using hn
      have hf : ∀ x ∈ f.support, x ∈ (Finsupp.single a n + f).support := by
        intro x hx
        have hxa : x ≠ a := fun h => haf (h ▸ hx)
        simpa [Finsupp.single_apply, hxa, Ne.symm hxa] using hx
      exact .add (multiplied_single (h a ha) n) (ih fun x hx => h x (hf x hx))

/-- **A normal term without a fresh name that has a construction has its monomials multiplied**:
their atoms are subterms of it (`Multiplied.atom`). -/
theorem multiplied_of_freshFree (h : FullCarrier T S) {x : Sig.GTerm} (hn : T.normTerm x = x)
    (hf : x.freshFree = true) (hc : x.Constructible) : MonomialsMultiplied T S s x := by
  intro e he
  refine multiplied_of_atoms fun a ha => ?_
  obtain ⟨han, hra, hacc⟩ := atom_of_mem_monomials h hn he ha
  have hsub := isSubterm_of_accessible hacc
  exact .atom han hra (GTerm.freshFree_of_subterm hsub hf) (hc.of_subterm hsub)

/-- The sums at accessible positions of such a term have their monomials multiplied too. -/
theorem sumsMultiplied_of_freshFree (h : FullCarrier T S) {x : Sig.GTerm}
    (hn : T.normTerm x = x) (hf : x.freshFree = true) (hc : x.Constructible) :
    SumsMultiplied T S s x := by
  intro u _ hacc
  have hsub := isSubterm_of_accessible hacc
  exact multiplied_of_freshFree h (T.subtermNormal _ _ hn hsub)
    (GTerm.freshFree_of_subterm hsub hf) (hc.of_subterm hsub)

/-- **A known normal term has its monomials multiplied**, in a state with the invariant: a sum or a
negation by the invariant, an atom of the sum as a known monomial (`Multiplied.known`). -/
theorem monomials_known (hs : SumInv T S s) {x : Sig.GTerm} (hn : T.normTerm x = x)
    (hk : Known s x) : MonomialsMultiplied T S s x := by
  by_cases hsum : IsSumOrNeg S.add S.neg x
  · rcases hk with hk | hk
    · exact hs _ (GState.mem_def.mpr (.inr hk)) x (List.mem_singleton_self x) x hsum (.refl x)
    · exact hs _ (GState.mem_def.mpr (.inr hk)) x (List.mem_singleton_self x) x hsum (.refl x)
  by_cases hz : x = .func S.zero []
  · subst hz
    intro e he
    have h0 : den S.toRing (.func S.zero [] : Sig.GTerm) = 0 := ExpRing.den_zero
    rw [monomials, h0] at he
    simp at he
  have ha : IsGAtom S.toRing.add S.toRing.neg S.toRing.zero x :=
    ⟨fun h => hsum (.inl h), fun a h => hsum (.inr ⟨a, h⟩), hz⟩
  intro e he
  rw [monomials_of_gatom ha, Finset.mem_singleton] at he
  subst he
  exact .known hn ha hk

/-- The ring lemma at `add`, for multiplied monomials. -/
theorem MonomialsMultiplied.norm_add (hr : NormalForm.RingCarrier T S.toRing) {a b : Sig.GTerm}
    (ha : MonomialsMultiplied T S s (T.normTerm a))
    (hb : MonomialsMultiplied T S s (T.normTerm b)) :
    MonomialsMultiplied T S s (T.normTerm (.func S.add [a, b])) := fun e he =>
  (Finset.mem_union.mp (monomials_norm_add hr a b he)).elim (ha e) (hb e)

/-- The ring lemma at `neg`, for multiplied monomials. -/
theorem MonomialsMultiplied.norm_neg (hr : NormalForm.RingCarrier T S.toRing) {a : Sig.GTerm}
    (ha : MonomialsMultiplied T S s (T.normTerm a)) :
    MonomialsMultiplied T S s (T.normTerm (.func S.neg [a])) := fun e he =>
  ha e (by rw [← monomials_norm_neg hr a]; exact he)

/-- The ring lemma at `mult`, for multiplied monomials. -/
theorem MonomialsMultiplied.norm_mult (hr : NormalForm.RingCarrier T S.toRing) {a b : Sig.GTerm}
    (ha : MonomialsMultiplied T S s (T.normTerm a))
    (hb : MonomialsMultiplied T S s (T.normTerm b)) :
    MonomialsMultiplied T S s (T.normTerm (.func S.mult [a, b])) := fun e he => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := monomials_norm_mult hr a b he
  exact .add (ha e₁ h₁) (hb e₂ h₂)

end Terms

/-! ## Ring-given patterns -/

section RingGiven

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} {s : GState Sig}

omit [Destructors Sig.toGTermSignature] in
/-- What a ring-given pattern is: a known term, a pattern without a fresh name in any instance, or
a sum, a product or a negation of ring-given patterns. -/
theorem ringGiven_cases {known : List Sig.GTermPattern} {pub : List TermMetaId}
    {p : Sig.GTermPattern} (h : ringGiven S known pub p = true) :
    p ∈ known ∨ freshFreeAt pub p = true ∨
      (∃ f a b, p = .func f [a, b] ∧ (f = S.add ∨ f = S.mult) ∧
        ringGiven S known pub a = true ∧ ringGiven S known pub b = true) ∨
      ∃ a, p = .func S.neg [a] ∧ ringGiven S known pub a = true := by
  unfold ringGiven at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  right; right
  rcases p with m | n | c | ⟨f, _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .inr ⟨a, rfl, h⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact .inl ⟨f, a, b, rfl, h.1.1, h.1.2, h.2⟩
  · simp at h

/-- **An instance of a ring-given pattern, and every sum at an accessible position of it, has its
monomials multiplied**, where the known terms' instances do and the public variables are public
names. -/
theorem ringGiven_multiplied (h : FullCarrier T S) (laws : T.ConstructionLaws)
    {known : List Sig.GTermPattern} {pub : List TermMetaId} {ρ : Sig.TermValuation}
    (hpub : ∀ m ∈ pub, (T.normTerm (ρ m)).IsConst)
    (hknown : ∀ k ∈ known, MonomialsMultiplied T S s (T.normTerm (k.eval ρ)) ∧
      SumsMultiplied T S s (T.normTerm (k.eval ρ))) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → p.wellFormed = true →
      ringGiven S known pub p = true →
      MonomialsMultiplied T S s (T.normTerm (p.eval ρ)) ∧
        SumsMultiplied T S s (T.normTerm (p.eval ρ)) := by
  have leaf : ∀ {p : Sig.GTermPattern}, p.constructorOnly = true → p.wellFormed = true →
      freshFreeAt pub p = true → MonomialsMultiplied T S s (T.normTerm (p.eval ρ)) ∧
        SumsMultiplied T S s (T.normTerm (p.eval ρ)) := by
    intro p hco hwf hf
    simp only [freshFreeAt, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hf
    have hconst : ∀ m ∈ p.metas, (T.normTerm (ρ m)).IsConst := fun m hm => hpub m (hf.2 m hm)
    rw [GTermPattern.evalT_normalize_valuation T p ρ]
    have hco' := GTermPattern.destructorFree_eval p hco fun m hm =>
      GTerm.DestructorFree.of_isConst (hconst m hm)
    have hwf' := GTermPattern.wellFormed_eval p hwf fun m hm =>
      GTerm.wellFormed_of_isConst (hconst m hm)
    have hff := GTermPattern.freshFree_eval p hf.1 fun m hm =>
      GTerm.freshFree_of_isConst (hconst m hm)
    have hc := laws.constructible _ hco' hwf'
    have hff' := laws.freshFree _ hco' hff
    exact ⟨multiplied_of_freshFree h (T.normTerm_idempotent _) hff' hc,
      sumsMultiplied_of_freshFree h (T.normTerm_idempotent _) hff' hc⟩
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro hco hwf hp
      rcases ringGiven_cases hp with hk | hf | ⟨f, a, b, he, -⟩ | ⟨a, he, -⟩
      · exact hknown _ hk
      · exact leaf hco hwf hf
      · cases he
      · cases he
  | func f args ih =>
      intro hco hwf hp
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hwf
      have sub : ∀ q ∈ args, ringGiven S known pub q = true →
          MonomialsMultiplied T S s (T.normTerm (q.eval ρ)) ∧
            SumsMultiplied T S s (T.normTerm (q.eval ρ)) :=
        fun q hq => ih q hq (hco.2 q hq) (hwf.2 q hq)
      rcases ringGiven_cases hp with hk | hf | ⟨g, a, b, he, hg, ha, hb⟩ | ⟨a, he, ha⟩
      · exact hknown _ hk
      · exact leaf (by simpa using hco) (by rw [GTermPattern.wellFormed_func]; simpa using hwf) hf
      · obtain ⟨rfl, rfl⟩ := GTerm.func.inj he
        obtain ⟨ma, sa⟩ := sub a (by simp) ha
        obtain ⟨mb, sb⟩ := sub b (by simp) hb
        rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil]
        have hmon : MonomialsMultiplied T S s
            (T.normTerm (.func f [a.eval ρ, b.eval ρ])) := by
          rcases hg with rfl | rfl
          · exact ma.norm_add h.toRing mb
          · exact ma.norm_mult h.toRing mb
        refine ⟨hmon, fun u hu hacc => ?_⟩
        rcases accessible_norm_ring h (.inl ⟨hg, rfl⟩) hu hacc with
          ⟨-, hsub⟩ | ⟨x, hx, e, he, c, hc, huc⟩
        · exact fun e he => hmon e (hsub he)
        · have hcx := (atom_of_mem_monomials h (T.normTerm_idempotent _) he hc).2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact sa u hu (huc.trans hcx)
          · exact sb u hu (huc.trans hcx)
      · obtain ⟨rfl, rfl⟩ := GTerm.func.inj he
        obtain ⟨ma, sa⟩ := sub a (by simp) ha
        rw [GTermPattern.eval_func, List.map_cons, List.map_nil]
        have hmon : MonomialsMultiplied T S s (T.normTerm (.func S.neg [a.eval ρ])) :=
          ma.norm_neg h.toRing
        refine ⟨hmon, fun u hu hacc => ?_⟩
        rcases accessible_norm_ring h (.inr ⟨rfl, rfl⟩) hu hacc with
          ⟨-, hsub⟩ | ⟨x, hx, e, he, c, hc, huc⟩
        · exact fun e he => hmon e (hsub he)
        · rw [List.mem_singleton] at hx
          subst hx
          exact sa u hu (huc.trans (atom_of_mem_monomials h (T.normTerm_idempotent _) he hc).2.2)

end RingGiven

/-! ## Monomial-only patterns -/

section MonomialOnly

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
  {D : DestructorRules Sig.toGTermSignature}
  {hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)}

omit [Destructors Sig.toGTermSignature] in
/-- The unfolding of `monomialOnly` at an application. -/
theorem monomialOnly_func {argwise : Sig.FunSym → Bool} {pinned : List TermMetaId}
    {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : monomialOnly S argwise pinned (.func f args) = true) :
    (args = [] ∧ (f = S.one ∨ f = S.zero ∨ f = S.neutral)) ∨
      (∃ b e, args = [b, e] ∧ f = S.exp ∧ monomialOnly S argwise pinned b = true) ∨
      (∃ b e, args = [b, e] ∧ (f = S.gmult ∨ f = S.mult) ∧
        monomialOnly S argwise pinned b = true ∧ monomialOnly S argwise pinned e = true) ∨
      (opaqueGate S f = true ∧ argwise f = true) := by
  match args, h with
  | [], h =>
      simp only [monomialOnly, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ((h | h) | h) | h
      · exact .inl ⟨rfl, .inl h⟩
      · exact .inl ⟨rfl, .inr (.inl h)⟩
      · exact .inl ⟨rfl, .inr (.inr h)⟩
      · exact .inr (.inr (.inr h))
  | [b, e], h =>
      simp only [monomialOnly, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact .inr (.inl ⟨b, e, rfl, h.1, h.2⟩)
      · exact .inr (.inr (.inl ⟨b, e, rfl, h.1.1, h.1.2, h.2⟩))
      · exact .inr (.inr (.inr h))
  | [_], h =>
      simp only [monomialOnly, Bool.and_eq_true] at h
      exact .inr (.inr (.inr h))
  | _ :: _ :: _ :: _, h =>
      simp only [monomialOnly, Bool.and_eq_true] at h
      exact .inr (.inr (.inr h))

omit [Destructors Sig.toGTermSignature] in
/-- A term with a sub-sum that is a sum or a negation is one too. -/
theorem SubSum.isSumOrNeg {add neg : Sig.FunSym} {u t : Sig.GTerm} (h : SubSum add neg u t)
    (hu : IsSumOrNeg add neg u) : IsSumOrNeg add neg t := by
  cases h with
  | refl => exact hu
  | addLeft _ _ => exact .inl ⟨_, _, rfl⟩
  | addRight _ _ => exact .inl ⟨_, _, rfl⟩
  | negArg _ => exact .inr ⟨_, rfl⟩

omit [Destructors Sig.toGTermSignature] in
/-- An application of a symbol other than `add` and `neg` is no sum or negation. -/
theorem not_isSumOrNeg_func {f : Sig.FunSym} {args : List Sig.GTerm} (ha : f ≠ S.add)
    (hn : f ≠ S.neg) : ¬ IsSumOrNeg S.add S.neg (.func f args) := by
  rintro (⟨x, y, h⟩ | ⟨x, h⟩)
  · exact ha (GTerm.func.inj h).1
  · exact hn (GTerm.func.inj h).1

/-- **The normal form of a product of terms whose normal forms are no sums or negations** is
`DH_zero`, one of the two, or a product. -/
theorem norm_mult_cases (h : FullCarrier T S) {a b : Sig.GTerm}
    (ha : ¬ IsSumOrNeg S.add S.neg (T.normTerm a))
    (hb : ¬ IsSumOrNeg S.add S.neg (T.normTerm b)) :
    T.normTerm (.func S.mult [a, b]) = .func S.zero [] ∨
      T.normTerm (.func S.mult [a, b]) = T.normTerm a ∨
      T.normTerm (.func S.mult [a, b]) = T.normTerm b ∨
      Spine.IsApp S.mult (T.normTerm (.func S.mult [a, b])) := by
  have hN : T.normTerm (.func S.mult [a, b]) = rmul S.toRing (T.normTerm a) (T.normTerm b) := by
    rw [T.normFunc_congr S.mult [a, b] [T.normTerm a, T.normTerm b]
      (by simp [T.normTerm_idempotent]),
      h.normTerm_mod (f := S.mult) (.inl (.inr (.inr (.inr (.inl rfl)))))
        (by simp [T.normTerm_idempotent]), top_mult]
  have hpa := h.isPoly (T.normTerm_idempotent a)
  have hpb := h.isPoly (T.normTerm_idempotent b)
  rw [hN]
  by_cases hza : T.normTerm a = .func S.zero []
  · rw [hza]
    exact .inl (ExpRing.rmul_zero_left hpb)
  by_cases hzb : T.normTerm b = .func S.zero []
  · rw [hzb]
    exact .inl (ExpRing.rmul_zero_right hpa)
  by_cases h1a : T.normTerm a = .func S.one []
  · rw [h1a]
    exact .inr (.inr (.inl (ExpRing.rmul_one_left hpb)))
  by_cases h1b : T.normTerm b = .func S.one []
  · rw [h1b]
    exact .inr (.inl (ExpRing.rmul_one_right hpa))
  refine .inr (.inr (.inr ?_))
  have hga : IsGAtom S.toRing.add S.toRing.neg S.toRing.zero (T.normTerm a) :=
    ⟨fun h => ha (.inl h), fun x h => ha (.inr ⟨x, h⟩), hza⟩
  have hgb : IsGAtom S.toRing.add S.toRing.neg S.toRing.zero (T.normTerm b) :=
    ⟨fun h => hb (.inl h), fun x h => hb (.inr ⟨x, h⟩), hzb⟩
  have hM : T.normTerm (.func S.mult [T.normTerm a, T.normTerm b]) =
      mulN S.mult S.one (T.normTerm a) (T.normTerm b) :=
    normTerm_mult_monomials h.toRing (T.normTerm_idempotent a) (T.normTerm_idempotent b) hga
      hgb
  rw [← hN, T.normFunc_congr S.mult [a, b] [T.normTerm a, T.normTerm b]
    (by simp [T.normTerm_idempotent]), hM]
  -- the product has the atoms of both monomials, at least two
  obtain ⟨La, -, hLa, hea⟩ := isMono_of_gatom hpa hga
  obtain ⟨Lb, -, hLb, heb⟩ := isMono_of_gatom hpb hgb
  have hna : La ≠ [] := by rintro rfl; exact h1a hea
  have hnb : Lb ≠ [] := by rintro rfl; exact h1b heb
  have hxa : xflat S.mult S.one (T.normTerm a) = La := by
    rw [hea]; exact ExpRing.xflat_encode_rAtoms hLa
  have hxb : xflat S.mult S.one (T.normTerm b) = Lb := by
    rw [heb]; exact ExpRing.xflat_encode_rAtoms hLb
  have hlen : 2 ≤ (xflat S.mult S.one
      (mulN S.mult S.one (T.normTerm a) (T.normTerm b))).length := by
    rw [DHMonoid.xflat_mulN, hxa, hxb, (perm_insertAll_nil (La ++ Lb)).length_eq,
      List.length_append]
    have := List.length_pos_of_ne_nil hna
    have := List.length_pos_of_ne_nil hnb
    omega
  by_contra hN
  by_cases h1 : mulN S.mult S.one (T.normTerm a) (T.normTerm b) = .func S.one []
  · rw [h1, ACU.xflat_unit] at hlen
    simp at hlen
  · rw [ACU.xflat_atom ⟨hN, h1⟩] at hlen
    simp at hlen

/-- A product of terms whose normal forms are no sums or negations is none. -/
theorem not_isSumOrNeg_norm_mult (h : FullCarrier T S) {a b : Sig.GTerm}
    (ha : ¬ IsSumOrNeg S.add S.neg (T.normTerm a))
    (hb : ¬ IsSumOrNeg S.add S.neg (T.normTerm b)) :
    ¬ IsSumOrNeg S.add S.neg (T.normTerm (.func S.mult [a, b])) := by
  rcases norm_mult_cases h ha hb with h0 | h1 | h2 | ⟨x, y, hxy⟩
  · rw [h0]
    exact not_isSumOrNeg_func S.toRing.add_ne_zero.symm S.toRing.neg_ne_zero.symm
  · rw [h1]; exact ha
  · rw [h2]; exact hb
  · rw [hxy]
    exact not_isSumOrNeg_func S.toRing.add_ne_mult.symm S.toRing.neg_ne_mult.symm

/-- A product of factors that are no sums or negations is none, whichever way it is bracketed. -/
theorem not_isSumOrNeg_of_multFactors (h : FullCarrier T S) {ρ : Sig.TermValuation} :
    ∀ p : Sig.GTermPattern,
      (∀ q ∈ multFactors S p, ¬ IsSumOrNeg S.add S.neg (T.normTerm (q.eval ρ))) →
      ¬ IsSumOrNeg S.add S.neg (T.normTerm (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro hq; exact hq _ (by simp [multFactors])
  | func f args ih =>
      intro hq
      match args, ih, hq with
      | [a, b], ih, hq =>
          by_cases hf : f = S.mult
          · subst hf
            simp only [multFactors, ↓reduceIte, List.mem_append] at hq
            rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil]
            exact not_isSumOrNeg_norm_mult h (ih a (by simp) fun q hq' => hq q (.inl hq'))
              (ih b (by simp) fun q hq' => hq q (.inr hq'))
          · simp only [multFactors, hf, ↓reduceIte, List.mem_singleton] at hq
            exact hq _ rfl
      | [], _, hq => exact hq _ (by simp [multFactors])
      | [_], _, hq => exact hq _ (by simp [multFactors])
      | _ :: _ :: _ :: _, _, hq => exact hq _ (by simp [multFactors])

/-- No base of `t` in the denotation of group elements is a sum or a negation. -/
private def NoSumBase (S : Symbols Sig.toGTermSignature) (t : Sig.GTerm) : Prop :=
  ∀ B ∈ (gden S t).support, ¬ IsSumOrNeg S.add S.neg B

omit [Destructors Sig.toGTermSignature] in
/-- A base is its own one base. -/
private theorem noSumBase_base {t : Sig.GTerm} (hg : ¬ Spine.IsApp S.gmult t)
    (hn : t ≠ .func S.neutral []) (he : ¬ Spine.IsApp S.exp t)
    (hs : ¬ IsSumOrNeg S.add S.neg t) : NoSumBase S t := by
  intro B hB
  rw [gden_base ⟨hg, hn⟩ he, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hB
  exact hB ▸ hs

omit [Destructors Sig.toGTermSignature] in
/-- A term that is no application is its own one base. -/
private theorem noSumBase_of_not_func {t : Sig.GTerm} (ht : ∀ f args, t ≠ .func f args) :
    NoSumBase S t :=
  noSumBase_base (fun ⟨_, _, h⟩ => ht _ _ h) (ht _ _) (fun ⟨_, _, h⟩ => ht _ _ h)
    (fun h => h.elim (fun ⟨_, _, h⟩ => ht _ _ h) (fun ⟨_, h⟩ => ht _ _ h))

omit [Destructors Sig.toGTermSignature] in
/-- An application of a symbol other than `gmult`, `exp`, `DH_neutral`, `add` and `neg` is its
own one base. -/
private theorem noSumBase_func {f : Sig.FunSym} {args : List Sig.GTerm} (hg : f ≠ S.gmult)
    (he : f ≠ S.exp) (hne : f ≠ S.neutral) (ha : f ≠ S.add) (hn : f ≠ S.neg) :
    NoSumBase S (.func f args) :=
  noSumBase_base (fun ⟨_, _, h⟩ => hg (GTerm.func.inj h).1) (fun h => hne (GTerm.func.inj h).1)
    (fun ⟨_, _, h⟩ => he (GTerm.func.inj h).1) (not_isSumOrNeg_func ha hn)

private theorem NoSumBase.not_isSumOrNeg {t : Sig.GTerm} (h : NoSumBase S t) :
    ¬ IsSumOrNeg S.add S.neg t := by
  intro hs
  refine h t ?_ hs
  rw [gden_base ⟨hs.not_isApp S.gmult_ne_add, hs.ne_nullary⟩
    (hs.not_isApp (DHRing.Symbols.exp_ne_add S.toDHRing)), Finsupp.support_single _ one_ne_zero]
  exact Finset.mem_singleton_self t

private theorem noSumBase_norm_exp (hT : T = NormalizedEquationalTheory.carrier S D hd)
    (b e : Sig.GTerm) (hb : NoSumBase S (T.normTerm b)) :
    NoSumBase S (T.normTerm (.func S.exp [b, e])) := by
  have h : FullCarrier T S := .of_carrier hT
  intro B hB
  rw [T.normFunc_congr S.exp [b, e] [T.normTerm b, T.normTerm e]
    (by simp [T.normTerm_idempotent]),
    h.normTerm_mod (.inr (.inl rfl)) (by simp [T.normTerm_idempotent]), top_exp] at hB
  subst hT
  rw [gden_expTop (isGrp_of_canon S (h.canon (GTheory.normTerm_idempotent _ b)))
    (h.isPoly (GTheory.normTerm_idempotent _ e))] at hB
  exact hb B (Finsupp.support_smul hB)

private theorem noSumBase_norm_gmult (hT : T = NormalizedEquationalTheory.carrier S D hd)
    (a b : Sig.GTerm) (ha : NoSumBase S (T.normTerm a)) (hb : NoSumBase S (T.normTerm b)) :
    NoSumBase S (T.normTerm (.func S.gmult [a, b])) := by
  have h : FullCarrier T S := .of_carrier hT
  intro B hB
  rw [T.normFunc_congr S.gmult [a, b] [T.normTerm a, T.normTerm b]
    (by simp [T.normTerm_idempotent]),
    h.normTerm_mod (.inr (.inr (.inr rfl))) (by simp [T.normTerm_idempotent]), top_gmult] at hB
  subst hT
  rw [gden_gmultTop (isGrp_of_canon S (h.canon (GTheory.normTerm_idempotent _ a)))
    (isGrp_of_canon S (h.canon (GTheory.normTerm_idempotent _ b)))] at hB
  rcases Finset.mem_union.mp (Finsupp.support_add hB) with hB | hB
  · exact ha B hB
  · exact hb B hB

private theorem noSumBase_norm_mult (h : FullCarrier T S) (a b : Sig.GTerm)
    (ha : NoSumBase S (T.normTerm a)) (hb : NoSumBase S (T.normTerm b)) :
    NoSumBase S (T.normTerm (.func S.mult [a, b])) := by
  rcases norm_mult_cases h ha.not_isSumOrNeg hb.not_isSumOrNeg with h0 | h1 | h2 | ⟨x, y, hxy⟩
  · rw [h0]
    exact noSumBase_func S.gmult_ne_zero.symm S.toDHRing.exp_ne_zero.symm
      S.toDHRing.neutral_ne_zero.symm S.toRing.add_ne_zero.symm S.toRing.neg_ne_zero.symm
  · rw [h1]; exact ha
  · rw [h2]; exact hb
  · rw [hxy]
    exact noSumBase_func S.gmult_ne_mult.symm S.toDHRing.exp_ne_mult.symm
      S.toDHRing.neutral_ne_mult.symm S.toRing.add_ne_mult.symm S.toRing.neg_ne_mult.symm

private theorem noSumBase_of_monomialOnly (hT : T = NormalizedEquationalTheory.carrier S D hd)
    {pinned : List TermMetaId} {ρ : Sig.TermValuation}
    (hpinned : ∀ m ∈ pinned, (T.normTerm (ρ m)).IsFresh ∨ (T.normTerm (ρ m)).IsConst) :
    ∀ p : Sig.GTermPattern, monomialOnly S T.argwiseAt pinned p = true →
      NoSumBase S (T.normTerm (p.eval ρ)) := by
  have h : FullCarrier T S := .of_carrier hT
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro hp
      simp only [monomialOnly, List.contains_iff_mem] at hp
      rw [GTermPattern.eval_metaVar]
      refine noSumBase_of_not_func fun f args he => ?_
      rcases hpinned m hp with hc | hc <;> rw [he] at hc <;> exact hc
  | fresh n =>
      intro _
      rw [GTermPattern.eval_fresh, T.atomsFixed.1]
      exact noSumBase_of_not_func fun _ _ h => by cases h
  | const c =>
      intro _
      rw [GTermPattern.eval_const, T.atomsFixed.2]
      exact noSumBase_of_not_func fun _ _ h => by cases h
  | func f args ih =>
      intro hp
      rcases monomialOnly_func hp with ⟨rfl, hf⟩ | ⟨b, e, rfl, rfl, hb⟩ |
        ⟨b, e, rfl, hf, hb, he⟩ | ⟨hop, harg⟩
      · rw [GTermPattern.eval_func, List.map_nil]
        rcases hf with rfl | rfl | rfl
        · rw [h.normTerm_one]
          exact noSumBase_func S.gmult_ne_one.symm S.toDHRing.exp_ne_one.symm
            S.toDHRing.neutral_ne_one.symm S.toRing.add_ne_one.symm S.toRing.neg_ne_one.symm
        · rw [h.normTerm_mod (f := S.zero) (.inl (.inr (.inr (.inl rfl)))) (by simp), top_nil]
          exact noSumBase_func S.gmult_ne_zero.symm S.toDHRing.exp_ne_zero.symm
            S.toDHRing.neutral_ne_zero.symm S.toRing.add_ne_zero.symm S.toRing.neg_ne_zero.symm
        · rw [h.normTerm_neutral]
          intro B hB
          rw [gden_neutral] at hB
          simp at hB
      · rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil]
        exact noSumBase_norm_exp hT _ _ (ih b (by simp) hb)
      · rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil]
        rcases hf with rfl | rfl
        · exact noSumBase_norm_gmult hT _ _ (ih b (by simp) hb) (ih e (by simp) he)
        · exact noSumBase_norm_mult h _ _ (ih b (by simp) hb) (ih e (by simp) he)
      · rw [GTermPattern.eval_func, T.argwiseAt_sound harg]
        simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hop
        exact noSumBase_func hop.2 hop.1.1.2 hop.1.2 hop.1.1.1.1.1.1.1 hop.1.1.1.1.1.1.2

/-- **No instance of a monomial-only pattern is a sum or a negation**, where the pinned variables
are names: no base of it in the denotation of group elements is one. -/
theorem not_isSumOrNeg_of_monomialOnly (hT : T = NormalizedEquationalTheory.carrier S D hd)
    {pinned : List TermMetaId} {ρ : Sig.TermValuation}
    (hpinned : ∀ m ∈ pinned, (T.normTerm (ρ m)).IsFresh ∨ (T.normTerm (ρ m)).IsConst)
    {p : Sig.GTermPattern} (hp : monomialOnly S T.argwiseAt pinned p = true) :
    ¬ IsSumOrNeg S.add S.neg (T.normTerm (p.eval ρ)) :=
  (noSumBase_of_monomialOnly hT hpinned p hp).not_isSumOrNeg

end MonomialOnly

/-! ## Covered patterns -/

section Covered

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
  {D : DestructorRules Sig.toGTermSignature}
  {hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)}

/-- A carrier that computes additive Diffie–Hellman gates none of its symbols. -/
theorem FullCarrier.argwiseAt_mod (h : FullCarrier T S) {f : Sig.FunSym} (hf : ModSym S f) :
    T.argwiseAt f = false := by
  obtain ⟨R, rfl, hR⟩ := h
  show ((GTheory.ofRTheory R).constructorStructural && !Sig.isDestructor f || R.isOpaque f) = false
  rw [hR.inTheory f hf]
  rfl

/-- **A subterm a premise keeps below gated symbols has its normal form at an accessible position
of the premise's**, where the carrier does not gate `exp`. -/
theorem argwiseSubterms_accessible {exp : Sig.FunSym} (hexp : T.argwiseAt exp = false)
    (tv : Sig.TermValuation) {q : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, q ∈ p.argwiseSubterms T.argwiseAt →
      Accessible exp (T.normTerm (q.eval tv)) (T.normTerm (p.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro hq
      simp only [GTermPattern.argwiseSubterms, List.mem_singleton] at hq
      subst hq
      exact .refl _
  | func f args ih =>
      intro hq
      rw [GTermPattern.argwiseSubterms_func, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact .refl _
      split at hq
      · rename_i hf
        obtain ⟨a, ha, hqa⟩ := List.mem_flatMap.mp hq
        have hne : f ≠ exp := fun h => by rw [h, hexp] at hf; cases hf
        rw [GTermPattern.eval_func, T.argwiseAt_sound hf, List.map_map]
        exact .arg (by rw [accArgs_of_ne hne]; exact List.mem_map.mpr ⟨a, ha, rfl⟩)
          (ih a ha hqa)
      · simp at hq

/-- **A sum at an accessible position of the normal form of an application** lies in an
argument's, at a symbol other than `add`, `neg`, `mult` and a binary `exp`. -/
theorem accessible_norm_args (hT : T = NormalizedEquationalTheory.carrier S D hd)
    {f : Sig.FunSym} {args : List Sig.GTerm} (hf : ¬ (f = S.add ∨ f = S.neg ∨ f = S.mult))
    (hexp : ¬ (f = S.exp ∧ args.length = 2)) {u : Sig.GTerm} (hu : IsSumOrNeg S.add S.neg u)
    (ha : Accessible S.exp u (T.normTerm (.func f args))) :
    ∃ x ∈ args, Accessible S.exp u (T.normTerm x) := by
  have h : FullCarrier T S := .of_carrier hT
  by_cases hg : f = S.gmult ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hg
    match args, hl with
    | [a, b], _ =>
        rcases accessible_norm_gmult h hu ha with h' | h'
        · exact ⟨a, by simp, h'⟩
        · exact ⟨b, by simp, h'⟩
  by_cases hm : ModSym S f
  · have h₁ : ¬ ((f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧
        (args.map T.normTerm).length = 2) := by
      rw [List.length_map]
      rintro ⟨h' | h' | h' | h', hl⟩
      · exact hf (.inl h')
      · exact hf (.inr (.inr h'))
      · exact hexp ⟨h', hl⟩
      · exact hg ⟨h', hl⟩
    have hn : T.normTerm (.func f args) = .func f (args.map T.normTerm) := by
      rw [T.normFunc_congr f args (args.map T.normTerm) (by simp [T.normTerm_idempotent]),
        h.normTerm_mod hm (by simp [T.normTerm_idempotent]),
        top_id S f _ h₁ (fun h' => hf (.inr (.inl h'.1)))]
    rw [hn] at ha
    rcases accessible_func ha with he | ⟨y, hy, huy⟩
    · exact absurd (he ▸ hu) (not_isSumOrNeg_func (fun h' => hf (.inl h'))
        (fun h' => hf (.inr (.inl h'))))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (accArgs_subset hy)
      exact ⟨x, hx, huy⟩
  · subst hT
    exact accessible_norm_layer hm hu ha

/-- The unfolding of `sumCovered` at an application. -/
theorem sumCovered_func {argwise : Sig.FunSym → Bool} {known : List Sig.GTermPattern}
    {r : GProtocolRule Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : sumCovered S argwise known r (.func f args) = true) :
    r.argwiseKept argwise (.func f args) = true ∨
      ((f = S.add ∨ f = S.neg ∨ f = S.mult) ∧
        ringGiven S known r.publicMetas (.func f args) = true) ∨
      (∃ b e, args = [b, e] ∧ f = S.exp ∧ sumCovered S argwise known r b = true) ∨
      (∃ a b, args = [a, b] ∧ f = S.mult ∧
        (multFactors S a ++ multFactors S b).all (monomialOnly S argwise r.pinnedMetas) = true ∧
        sumCovered S argwise known r a = true ∧ sumCovered S argwise known r b = true) ∨
      (¬ (f = S.add ∨ f = S.neg ∨ f = S.mult) ∧ ¬ (f = S.exp ∧ args.length = 2) ∧
        ∀ a ∈ args, sumCovered S argwise known r a = true) := by
  have hexp : S.exp ≠ S.add ∧ S.exp ≠ S.neg ∧ S.exp ≠ S.mult :=
    ⟨DHRing.Symbols.exp_ne_add S.toDHRing, DHRing.Symbols.exp_ne_neg S.toDHRing,
      DHRing.Symbols.exp_ne_mult S.toDHRing⟩
  match args, h with
  | [a, b], h =>
      simp only [sumCovered, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      split_ifs at h with he hr hm
      · exact .inr (.inr (.inl ⟨a, b, rfl, he, h⟩))
      · exact .inr (.inl ⟨hr.elim .inl (.inr ∘ .inl), h⟩)
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inr (.inl ⟨.inr (.inr hm), h⟩)
        · simp only [Bool.and_eq_true] at h
          exact .inr (.inr (.inr (.inl ⟨a, b, rfl, hm, h.1.1, h.1.2, h.2⟩)))
      · simp only [Bool.and_eq_true] at h
        refine .inr (.inr (.inr (.inr ⟨fun h' => ?_, fun h' => he h'.1, ?_⟩)))
        · rcases h' with h' | h' | h'
          · exact hr (.inl h')
          · exact hr (.inr h')
          · exact hm h'
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact h.1
          · exact h.2
  | [], h =>
      simp only [sumCovered, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      split_ifs at h with hr
      · exact .inr (.inl ⟨hr, h⟩)
      · exact .inr (.inr (.inr (.inr ⟨hr, by simp, by simp⟩)))
  | [a], h =>
      simp only [sumCovered, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      split_ifs at h with hr
      · exact .inr (.inl ⟨hr, h⟩)
      · simp only [sumCoveredList_eq, List.all_eq_true] at h
        exact .inr (.inr (.inr (.inr ⟨hr, by simp, h⟩)))
  | a :: b :: c :: cs, h =>
      simp only [sumCovered, Bool.or_eq_true] at h
      rcases h with h | h
      · exact .inl h
      split_ifs at h with hr
      · exact .inr (.inl ⟨hr, h⟩)
      · simp only [sumCoveredList_eq, List.all_eq_true] at h
        exact .inr (.inr (.inr (.inr ⟨hr, by simp, h⟩)))

/-- **A sum at an accessible position of an instance of a covered pattern has its monomials
multiplied**, where the sums of the kept subterms' and the ring-given patterns' instances do. -/
theorem sumCovered_multiplied (hT : T = NormalizedEquationalTheory.carrier S D hd)
    {r : GProtocolRule Sig} {known : List Sig.GTermPattern} {ρ : Sig.TermValuation}
    {s : GState Sig}
    (hpinned : ∀ m ∈ r.pinnedMetas, (T.normTerm (ρ m)).IsFresh ∨ (T.normTerm (ρ m)).IsConst)
    (hkept : ∀ q, r.argwiseKept T.argwiseAt q = true →
      SumsMultiplied T S s (T.normTerm (q.eval ρ)))
    (hring : ∀ p : Sig.GTermPattern, p.constructorOnly = true → p.wellFormed = true →
      ringGiven S known r.publicMetas p = true → SumsMultiplied T S s (T.normTerm (p.eval ρ))) :
    ∀ q : Sig.GTermPattern, q.constructorOnly = true → q.wellFormed = true →
      sumCovered S T.argwiseAt known r q = true →
        SumsMultiplied T S s (T.normTerm (q.eval ρ)) := by
  have h : FullCarrier T S := .of_carrier hT
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar m =>
      intro _ _ hq
      exact hkept _ (by simpa [sumCovered] using hq)
  | fresh n =>
      intro _ _ _ u hu hacc
      rw [GTermPattern.eval_fresh, T.atomsFixed.1] at hacc
      cases hacc with
      | refl => rcases hu with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | const c =>
      intro _ _ _ u hu hacc
      rw [GTermPattern.eval_const, T.atomsFixed.2] at hacc
      exact absurd hacc (hu.not_accessible_const c)
  | func f args ih =>
      intro hco hwf hq
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hwf
      have sub : ∀ a ∈ args, sumCovered S T.argwiseAt known r a = true →
          SumsMultiplied T S s (T.normTerm (a.eval ρ)) :=
        fun a ha => ih a ha (hco.2 a ha) (hwf.2 a ha)
      rcases sumCovered_func hq with hk | ⟨-, hr⟩ | ⟨b, e, rfl, rfl, hb⟩ |
        ⟨a, b, rfl, rfl, hmo, ha, hb⟩ | ⟨hf, hexp, hargs⟩
      · exact hkept _ hk
      · exact hring _ (by simpa using hco)
          (by rw [GTermPattern.wellFormed_func]; simpa using hwf) hr
      · intro u hu hacc
        rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil] at hacc
        exact sub b (by simp) hb u hu (accessible_norm_exp h hu hacc)
      · intro u hu hacc
        rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil] at hacc
        rw [List.all_eq_true] at hmo
        have factor : ∀ q, monomialOnly S T.argwiseAt r.pinnedMetas q = true →
            ¬ IsSumOrNeg S.add S.neg (T.normTerm (q.eval ρ)) :=
          fun q hq => not_isSumOrNeg_of_monomialOnly hT hpinned hq
        have hns : ¬ IsSumOrNeg S.add S.neg (T.normTerm (.func S.mult [a.eval ρ, b.eval ρ])) :=
          not_isSumOrNeg_norm_mult h
            (not_isSumOrNeg_of_multFactors h a fun q hq =>
              factor q (hmo q (List.mem_append_left _ hq)))
            (not_isSumOrNeg_of_multFactors h b fun q hq =>
              factor q (hmo q (List.mem_append_right _ hq)))
        rcases accessible_norm_ring h (.inl ⟨.inr rfl, rfl⟩) hu hacc with
          ⟨hsub, -⟩ | ⟨x, hx, e, he, c, hc, huc⟩
        · exact absurd (hsub.isSumOrNeg hu) hns
        · have hcx := (atom_of_mem_monomials h (T.normTerm_idempotent _) he hc).2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact sub a (by simp) ha u hu (huc.trans hcx)
          · exact sub b (by simp) hb u hu (huc.trans hcx)
      · intro u hu hacc
        rw [GTermPattern.eval_func] at hacc
        obtain ⟨x, hx, hux⟩ := accessible_norm_args hT hf (by simpa using hexp) hu hacc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact sub a ha (hargs a ha) u hu hux

end Covered

/-! ## Along a run -/

/-- **What the sum invariant asks of a registry**: additive Diffie–Hellman's carrier with its
construction laws, rules without destructors, and the sum restriction. -/
structure SumInvRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Prop where
  /-- the carrier is additive Diffie–Hellman's, with a layer of the model's equations -/
  carrier : ∃ (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)),
    registry.theory = NormalizedEquationalTheory.carrier S D hd
  /-- the carrier's construction laws -/
  laws : registry.theory.ConstructionLaws
  /-- no rule has a destructor -/
  constructorOnly : registry.ConstructorOnly
  /-- every rule is sum restricted -/
  rules : sumRestrictedB S registry = true

/-- The requirement at a model over additive Diffie–Hellman that passes the check of all of the
built-in criteria its table's parts `Q` enable (`TableCriteria.fullB`) and the sum restriction. -/
theorem SumInvRequirements.ofModel {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (M : OverTheory Spec.Theories.DHModule.theory registry S)
    {Q : TableCriteria.Parts S} (hf : TableCriteria.fullB M Q = true)
    (hs : sumRestrictedB S registry = true) : SumInvRequirements registry S :=
  ⟨⟨M.layer, M.disjoint, M.carrier⟩, (TableCriteria.construction M Q hf).laws,
    (TableCriteria.construction M Q hf).grounded.constructorOnly, hs⟩

namespace SumInvRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature}

/-- The registry's carrier computes additive Diffie–Hellman. -/
theorem fullCarrier (h : SumInvRequirements registry S) : FullCarrier registry.theory S :=
  let ⟨_, _, hT⟩ := h.carrier
  .of_carrier hT

/-- **The terms a step knows from its premises** (`KU`, `KD`, and `In` where the attacker alone
sends) have their monomials and sums multiplied, in a state with the invariant. -/
theorem known_premise {sent : Bool} {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : SumInv registry.theory S s)
    (hsent : SentMultiplied registry.theory S sent s) {k : Sig.GTermPattern}
    (hk : k ∈ knownTerms sent st.lawfulRule.rule.premises) :
    MonomialsMultiplied registry.theory S s (registry.theory.normTerm (k.eval st.valuation)) ∧
      SumsMultiplied registry.theory S s (registry.theory.normTerm (k.eval st.valuation)) := by
  have inst : ∀ {G : GFactPattern Sig}, G ∈ st.lawfulRule.rule.premises →
      G.evalT registry.theory st.valuation ∈ st.premise := fun hG => by
    have h := GStep.mem_premise.mpr ⟨_, hG, rfl⟩
    rwa [hst.theory_eq] at h
  have eval : ∀ G : GFactPattern Sig, G.evalT registry.theory st.valuation =
      (G.eval st.valuation).mapTerms registry.theory.normTerm := fun G => by
    rw [GFactPattern.evalT, registry.theory.normFact_eq]
  have sums : ∀ {G : GFactPattern Sig}, G ∈ st.lawfulRule.rule.premises → G.termArgs = [k] →
      SumsMultiplied registry.theory S s (registry.theory.normTerm (k.eval st.valuation)) := by
    intro G hG hterms
    refine hs _ (hst.premise_mem (inst hG)) _ ?_
    rw [GFactPattern.terms_evalT, hterms]
    exact List.mem_singleton_self _
  have hn := registry.theory.normTerm_idempotent (k.eval st.valuation)
  rcases DHGroup.FactorCarrier.mem_knownTerms hk with hG | hG | ⟨hs', hG⟩
  · have hmem := inst hG
    rw [eval] at hmem
    exact ⟨monomials_known hs hn (.inl (GTransition.persistent_premise hst hmem rfl)),
      sums hG rfl⟩
  · have hmem := inst hG
    rw [eval] at hmem
    exact ⟨monomials_known hs hn (.inr (GTransition.persistent_premise hst hmem rfl)),
      sums hG rfl⟩
  · have hmem := inst hG
    rw [eval] at hmem
    exact ⟨hsent hs' _ (hst.premise_mem hmem), sums hG rfl⟩

/-- The pinned and public variables of a step's rule are valued by names. -/
private theorem side_values {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') :
    (∀ m ∈ st.lawfulRule.rule.pinnedMetas,
      (registry.theory.normTerm (st.valuation m)).IsFresh ∨
        (registry.theory.normTerm (st.valuation m)).IsConst) ∧
      ∀ m ∈ st.lawfulRule.rule.publicMetas,
        (registry.theory.normTerm (st.valuation m)).IsConst := by
  have hside :
      ∀ c ∈ st.lawfulRule.rule.sideConditions, c.evalT registry.theory st.valuation := by
    have := hst.side
    rwa [GStep.sideConditionsHold, hst.theory_eq] at this
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rcases GProtocolRule.mem_pinnedMetas hm with hc | hc
    · have h := hside _ hc
      simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
      exact .inl h
    · have h := hside _ hc
      simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
      exact .inr h
  · have h := hside _ (GProtocolRule.mem_publicMetas hm)
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    exact h

/-- The terms of a step's rule are constructor-only and well-formed. -/
private theorem rule_terms (h : SumInvRequirements registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') {F : GFactPattern Sig}
    (hF : F ∈ st.lawfulRule.rule.conclusions) {q : Sig.GTermPattern} (hq : q ∈ F.termArgs) :
    q.constructorOnly = true ∧ q.wellFormed = true := by
  have hrco := h.constructorOnly st.lawfulRule hst.rule_mem
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hrco
  have hwfr := GProtocolRule.wellFormed_of_valid st.lawfulRule.valid
  simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwfr
  have hco := hrco.2 F hF
  rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hco
  exact ⟨hco q hq, F.wellFormed_eq_termArgs (hwfr.1.2 F hF) q hq⟩

/-- **A step concludes facts whose sums have their monomials multiplied before it**, from a state
with the invariant. -/
theorem conclusion (h : SumInvRequirements registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : SumInv registry.theory S s)
    (hsent : SentMultiplied registry.theory S (sendsKnownSum S registry) s) :
    ∀ f ∈ st.conclusion, ∀ t ∈ f.terms, SumsMultiplied registry.theory S s t := by
  obtain ⟨D, hd, hT⟩ := h.carrier
  have hfull := h.fullCarrier
  obtain ⟨hpinned, hpub⟩ := side_values hst
  have hrule : sumRestricted S registry.theory.argwiseAt (sendsKnownSum S registry)
      st.lawfulRule.rule = true := List.all_eq_true.mp h.rules _ hst.rule_mem
  intro f hf t ht
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  rw [hst.theory_eq, GFactPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  obtain ⟨hqco, hqwf⟩ := h.rule_terms hst hC hq
  refine sumCovered_multiplied hT hpinned (fun q' hk => ?_)
    (fun p hco hwf hp => (ringGiven_multiplied hfull h.laws hpub
      (fun k hk => known_premise hst hs hsent hk) p hco hwf hp).2)
    q hqco hqwf (List.all_eq_true.mp (List.all_eq_true.mp hrule C hC) q hq)
  rcases GProtocolRule.argwiseKept_cases hk with ⟨P, hP, p, hp, hpq⟩ | ⟨m, rfl, hm⟩
  · have hmem : P.evalT registry.theory st.valuation ∈ st.premise := by
      have h' := GStep.mem_premise.mpr ⟨_, hP, rfl⟩
      rwa [hst.theory_eq] at h'
    have hterm : registry.theory.normTerm (p.eval st.valuation) ∈
        (P.evalT registry.theory st.valuation).terms := by
      rw [GFactPattern.terms_evalT]
      exact List.mem_map_of_mem hp
    exact (hs _ (hst.premise_mem hmem) _ hterm).of_accessible
      (argwiseSubterms_accessible (hfull.argwiseAt_mod (.inr (.inl rfl))) _ p hpq)
  · intro u hu hacc
    rw [GTermPattern.eval_metaVar] at hacc
    exfalso
    rcases hpinned m hm with hc | hc <;>
      generalize registry.theory.normTerm (st.valuation m) = w at hc hacc <;>
      cases w <;> simp only [GTerm.IsFresh, GTerm.IsConst] at hc
    · cases hacc with
      | refl => rcases hu with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
    · exact hu.not_accessible_const _ hacc

/-- **A transition keeps the sum invariant.** -/
theorem transition (h : SumInvRequirements registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : SumInv registry.theory S s)
    (hsent : SentMultiplied registry.theory S (sendsKnownSum S registry) s) :
    SumInv registry.theory S s' := by
  have hconcl := h.conclusion hst hs hsent
  have hsub := GTransition.persistent_subset hst
  cases hst with
  | mk st frame hmem htheory hside hpers =>
      intro f hf t ht
      rcases GState.mem_def.mp hf with hlin | hper
      · rcases Multiset.mem_add.mp hlin with h1 | h2
        · exact (hs f (GState.mem_def.mpr (.inl (Multiset.mem_add.mpr (.inl h1)))) t ht).mono hsub
        · exact (hconcl f (Multiset.mem_filter.mp h2).1 t ht).mono hsub
      · rcases Finset.mem_union.mp hper with h1 | h2
        · exact (hs f (GState.mem_def.mpr (.inr h1)) t ht).mono hsub
        · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
          exact (hconcl f h2.1 t ht).mono hsub

/-- **A transition keeps what the attacker sent buildable**: a rule that concludes `In(p)` has `p`
ring-given from the terms it knows. -/
theorem sentMultiplied_transition (h : SumInvRequirements registry S) {s s' : GState Sig}
    {st : GStep Sig} (hst : GTransition registry s st s') (hs : SumInv registry.theory S s)
    (hsent : SentMultiplied registry.theory S (sendsKnownSum S registry) s) :
    SentMultiplied registry.theory S (sendsKnownSum S registry) s' := by
  intro hall t ht
  have hsub := GTransition.persistent_subset hst
  have old : GFact.In t ∈ s → MonomialsMultiplied registry.theory S s' t :=
    fun hmem => (hsent hall t hmem).mono hsub
  have new : GFact.In t ∈ st.conclusion → MonomialsMultiplied registry.theory S s' t := by
    intro hmem
    have hfull := h.fullCarrier
    obtain ⟨-, hpub⟩ := side_values hst
    obtain ⟨F, hF, hFt⟩ := GStep.mem_conclusion.mp hmem
    rw [hst.theory_eq] at hFt
    have hrule := List.all_eq_true.mp (List.all_eq_true.mp hall _ hst.rule_mem) F hF
    cases F with
    | In p =>
        obtain rfl : registry.theory.normTerm (p.eval st.valuation) = t := by
          simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
            GFact.mapTerms] using hFt
        obtain ⟨hpco, hpwf⟩ := h.rule_terms hst hF (List.mem_singleton_self p)
        exact ((ringGiven_multiplied hfull h.laws hpub
          (fun k hk => known_premise hst hs (fun _ => hsent hall) hk) p hpco hpwf hrule).1).mono
          hsub
    | Out p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | Fr p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | KD p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | KU p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | K p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | ProtoFact sym args => simp [GFactPattern.evalT, registry.theory.normFact_eq,
        GFact.eval, GFact.mapTerms] at hFt
  cases hst with
  | mk st frame hmem htheory hside hpers =>
      rcases GState.mem_def.mp ht with hlin | hper
      · rcases Multiset.mem_add.mp hlin with h1 | h2
        · exact old (GState.mem_def.mpr (.inl (Multiset.mem_add.mpr (.inl h1))))
        · exact new (Multiset.mem_filter.mp h2).1
      · rcases Finset.mem_union.mp hper with h1 | h2
        · exact old (GState.mem_def.mpr (.inr h1))
        · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
          exact new h2.1

/-- Every state of a run from the initial state has the sum invariant, and has what the attacker
sent buildable. -/
theorem invariant (h : SumInvRequirements registry S) {dt : GDetailedTrace Sig} {s : GState Sig}
    (hsteps : GSteps registry initialState dt s) :
    SumInv registry.theory S s ∧
      SentMultiplied registry.theory S (sendsKnownSum S registry) s := by
  induction hsteps with
  | refl => exact ⟨fun f hf => by simp at hf, fun _ t ht => by simp at ht⟩
  | ext _ hlast ih =>
      exact ⟨h.transition hlast ih.1 ih.2, h.sentMultiplied_transition hlast ih.1 ih.2⟩

end SumInvRequirements

/-- **The sum invariant**: at a registry that passes the sum restriction, every state of a run
from the initial state has it. -/
theorem sum_invariant {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (h : SumInvRequirements registry S) {dt : GDetailedTrace Sig}
    {s : GState Sig} (hsteps : GSteps registry initialState dt s) : SumInv registry.theory S s :=
  (h.invariant hsteps).1

/-- The sum invariant at a step of a trace: the state the earlier steps reach has multiplied the
monomials of every sum at an accessible position of what the step concludes. -/
theorem sum_invariant_at {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (h : SumInvRequirements registry S) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} (hi : i < dt.length) :
    ∃ s, GSteps registry initialState (dt.take i) s ∧
      ∀ f ∈ dt[i].conclusion, ∀ t ∈ f.terms, SumsMultiplied registry.theory S s t := by
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s, s', hpre, hst⟩ := hsteps.decompose hi
  exact ⟨s, hpre, h.conclusion hst (h.invariant hpre).1 (h.invariant hpre).2⟩

end Tamalean.Metatheory.Theories.DHModule
