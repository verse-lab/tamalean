module

public import Tamalean.Theories.DHModule.RTheory
public import Tamalean.Theories.DHModule.Polynomial
public import Tamalean.Core.Textbook.DestructorConstructions.Requirements
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The module's law for the swap of stuck terms

The swap of stuck terms, the internal step of the bridge from the textbook attacker, renames normal
forms by swapping a trace's stuck terms with stand-ins and normalizing (`GTheory.SwapLaw.renaming`).
That is a renaming of normal forms when normalizing at each symbol of the model's builtin theory
commutes, up to normalization, with every map of terms that commutes with the theory's symbols
(`GTheory.SwapLaw.theory`).  For the module of group elements over the ring of exponents (`add`,
`neg`, `zero`, `mult`, `one`, `exp`, `DH-neutral`, `gmult`), write `N` for the normalizer and `β`
for such a map.  A normal form is read in two ways (`Polynomial.lean`): as a polynomial over its
ring atoms (`ExpRing.den`), and as an element of the free module over the ring of polynomials, one
coordinate per base (`gden`).  Both readings determine the normal form (`ExpRing.den_injective`,
`gden_injective`).

* **The ring layer** (`Swap.den_map`).  The polynomial of `N (β t)` is the polynomial of `t` with
  each ring atom `a` replaced by the polynomial of `N (β a)` (`MvPolynomial.aeval`): the map goes
  through `add`, `neg`, `zero`, `mult` and `one`, and `N` computes the ring's operations on
  polynomials.
* **The module layer** (`Swap.gden_map`).  The module element of `N (β t)` is the image of that of
  `t` under the map `Swap.modMap`, which sends the coordinate `p` at the base `b` to the polynomial
  `p` with its atoms replaced as above, times the module element of `N (β b)`.  It is additive and
  semilinear over the ring layer's substitution (`Swap.modMap_add`, `Swap.modMap_smul`), and `N`
  computes the module's operations: `gmult` is the sum, `exp` the scalar action, `DH-neutral` is
  zero (`gden_gmultTop`, `gden_expTop`).
* **The theory's law** (`Swap.swap_theory`): at a ring symbol both sides have the same polynomial,
  at `gmult` and `exp` the same module element, and at the others normalizing is the identity.
* **The carrier's law** (`Swap.swapLaw`): the frontend's carrier for a model over
  `diffie-hellman-additive`, the destructor layer over the module, meets `GTheory.SwapLaw` with the
  eight symbols as its theory; and it reads its destructor equations (`Swap.destructorNormal`, and
  `Swap.destructorNormal_addGround` with ground equations in the layer too).

The module cancels (`a + neg(a) = zero`), so the carrier has no `GTheory.TheoryRoots`: where the
attacker's knowledge comes from is the model's normal-construction evidence
(`DestructorConstructions.KUOrigin.of_normalConstruction`).

Importing this module puts Mathlib's `MvPolynomial` notation in scope, as `Polynomial.lean` does,
so the root `Tamalean.Theories.DHModule` imports it privately.
-/

public section

namespace Tamalean.Theories.DHModule

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted
open Tamalean.Theories.Xor (xflat encode)
open Tamalean.Theories.ExpRing (IsPoly den rmul)
open Tamalean.Theories.DHGroup (gmul ginv IsGAtom)
open MvPolynomial

namespace Swap

variable {TSig : GTermSignature}

/-! ## The combined normalizer -/

section Combined

variable (S : Symbols TSig) (D : DestructorRules TSig) (hd : D.DisjointFrom (rtheory S))

/-- The combined normalizer (what `GTheory.ofRTheory` of the destructor layer normalizes with). -/
abbrev Nm : GTerm TSig → GTerm TSig := norm (destrTop (rtheory S) D)

include hd in
/-- Every combined normal form is canonical for the module. -/
theorem canon_Nm (t : GTerm TSig) : Canon (top S) (Nm S D t) :=
  canon_c_to_r (rtheory S) D hd
    (Normalization.canon_norm (destrTop_topCanon (rtheory S) D (rtheory_composable S) hd) t)

include hd in
/-- At a symbol of the module the combined normalizer is the module's on the normalized
arguments. -/
theorem Nm_theory {f : TSig.FunSym} (hf : (rtheory S).isOpaque f = false)
    (args : List (GTerm TSig)) :
    Nm S D (.func f args) = top S f (args.map (Nm S D)) := by
  show norm (destrTop (rtheory S) D) (.func f args) = _
  rw [norm_func, destrTop_of_none (rtheory S) D (ruleFor_of_inTheory (rtheory S) D hd hf)]
  rfl

end Combined

/-! ## The eight symbols are the theory's -/

section Symbols

variable (S : Symbols TSig)

theorem add_inT : (rtheory S).isOpaque S.add = false := by simp [rtheory, opaqueGate]
theorem neg_inT : (rtheory S).isOpaque S.neg = false := by simp [rtheory, opaqueGate]
theorem zero_inT : (rtheory S).isOpaque S.zero = false := by simp [rtheory, opaqueGate]
theorem mult_inT : (rtheory S).isOpaque S.mult = false := by simp [rtheory, opaqueGate]
theorem one_inT : (rtheory S).isOpaque S.one = false := by simp [rtheory, opaqueGate]
theorem exp_inT : (rtheory S).isOpaque S.exp = false := by simp [rtheory, opaqueGate]
theorem neutral_inT : (rtheory S).isOpaque S.neutral = false := by simp [rtheory, opaqueGate]
theorem gmult_inT : (rtheory S).isOpaque S.gmult = false := by simp [rtheory, opaqueGate]

end Symbols

/-! ## Atoms

A ring atom denotes its variable; a term headed by none of `gmult`, `exp` and `DH-neutral` is one
factor, over itself, with exponent `one`. -/

section Atoms

variable {S : Symbols TSig}

/-- `neg` negates the polynomial (`ExpRing.den_ginv`, with the module's symbols). -/
theorem den_ginv' (a : GTerm TSig) :
    den S.toRing (ginv S.add S.neg S.zero a) = - den S.toRing a :=
  ExpRing.den_ginv a

/-- **A ring atom denotes its variable.** -/
theorem den_atom {t : GTerm TSig} (hg : IsGAtom S.add S.neg S.zero t)
    (hm : ACU.IsAtom S.mult S.one t) : den S.toRing t = X t := by
  have h1 : DHGroup.gflat S.toRing.add S.toRing.neg S.toRing.zero t = ([t], []) :=
    DHGroup.gflat_atom hg
  have h2 : xflat S.toRing.mult S.toRing.one t = [t] := ACU.xflat_atom hm
  simp only [den, h1, ExpRing.bagD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, sub_zero, ExpRing.monoD, ExpRing.expo, h2, Multiset.coe_singleton,
    Multiset.toFinsupp_singleton]
  rfl

/-- **A term headed by none of `gmult`, `exp` and `DH-neutral` denotes itself at coordinate
`1`.** -/
theorem gden_atom {t : GTerm TSig} (hg : ACU.IsAtom S.gmult S.neutral t)
    (he : ¬ Spine.IsApp S.exp t) : gden S t = Finsupp.single t 1 := by
  rw [gden, ACU.xflat_atom hg, List.map_singleton, List.sum_singleton, fden, fbase_of_not he,
    fexp_of_not he, den_one']

/-- A ring atom by its head. -/
theorem isRingAtom_func {f : TSig.FunSym} {args : List (GTerm TSig)}
    (hadd : ¬ (f = S.add ∧ args.length = 2)) (hneg : ¬ (f = S.neg ∧ args.length = 1))
    (hmult : ¬ (f = S.mult ∧ args.length = 2)) (hzero : ¬ (f = S.zero ∧ args = []))
    (hone : ¬ (f = S.one ∧ args = [])) :
    IsGAtom S.add S.neg S.zero (.func f args) ∧ ACU.IsAtom S.mult S.one (.func f args) :=
  ⟨DHGroup.isGAtom_func hadd hneg hzero,
    Spine.not_expApp_func _ _ _ hmult,
    fun h => hone (by injection h with h1 h2; exact ⟨h1, h2⟩)⟩

end Atoms

/-! ## The ring layer -/

variable {S : Symbols TSig} {N : GTerm TSig → GTerm TSig} (hN : ∀ t, Canon (top S) (N t))
  (hT : ∀ f, (rtheory S).isOpaque f = false → ∀ args, N (.func f args) = top S f (args.map N))
  {β : GTerm TSig → GTerm TSig}
  (hβ : ∀ g, (rtheory S).isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β))

variable (S N β) in
/-- **The substitution of the ring layer**: a ring atom `a` goes to the polynomial of
`N (β a)`. -/
noncomputable def ringMap (a : GTerm TSig) : MvPolynomial (GTerm TSig) ℤ :=
  den S.toRing (N (β a))

include hN hT hβ

omit hN in
/-- Normalizing the image of an application at a symbol of the module is the module's step on the
normalized images of the arguments. -/
theorem map_func {f : TSig.FunSym} (hf : (rtheory S).isOpaque f = false)
    (args : List (GTerm TSig)) :
    N (β (.func f args)) = top S f (args.map (N ∘ β)) := by
  rw [hβ f hf, hT f hf, List.map_map]

/-- **The polynomial of a normalized image** of a canonical term is the term's polynomial with
each ring atom `a` replaced by the polynomial of `N (β a)`. -/
theorem den_map : ∀ t : GTerm TSig, Canon (top S) t →
    den S.toRing (N (β t)) = aeval (ringMap S N β) (den S.toRing t) := by
  have hatom : ∀ {t : GTerm TSig}, IsGAtom S.add S.neg S.zero t → ACU.IsAtom S.mult S.one t →
      den S.toRing (N (β t)) = aeval (ringMap S N β) (den S.toRing t) := fun hg hm => by
    rw [den_atom hg hm, aeval_X]; rfl
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro _
      exact hatom (DHGroup.isGAtom_fresh n) ⟨Spine.not_expApp_fresh n, by simp⟩
  | const s =>
      intro _
      exact hatom (DHGroup.isGAtom_const s) ⟨Spine.not_expApp_const s, by simp⟩
  | func f args ih =>
      intro h
      have hc := canon_args h
      have hfix := (canon_func.mp h).2
      have hp : ∀ u, Canon (top S) u → IsPoly S.toRing (top S) u :=
        fun u hu => isPoly_of_canon S hu
      by_cases hadd : f = S.add ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := hadd
        match args, hl, ih, hc, hfix with
        | [a, b], _, ih, hc, hfix =>
            rw [map_func hT hβ (add_inT S)]
            simp only [List.map_cons, List.map_nil, Function.comp_apply, top_add] at hfix ⊢
            rw [den_gmul', ← hfix, den_gmul', map_add, ih a (by simp) (hc a (by simp)),
              ih b (by simp) (hc b (by simp))]
      by_cases hneg : f = S.neg ∧ args.length = 1
      · obtain ⟨rfl, hl⟩ := hneg
        match args, hl, ih, hc, hfix with
        | [a], _, ih, hc, hfix =>
            rw [map_func hT hβ (neg_inT S)]
            simp only [List.map_cons, List.map_nil, Function.comp_apply, top_neg] at hfix ⊢
            rw [den_ginv', ← hfix, den_ginv', map_neg, ih a (by simp) (hc a (by simp))]
      by_cases hmult : f = S.mult ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := hmult
        match args, hl, ih, hc, hfix with
        | [a, b], _, ih, hc, hfix =>
            rw [map_func hT hβ (mult_inT S)]
            simp only [List.map_cons, List.map_nil, Function.comp_apply, top_mult] at hfix ⊢
            rw [ExpRing.den_rmul (hp _ (hN _)) (hp _ (hN _)), ← hfix,
              ExpRing.den_rmul (hp _ (hc a (by simp))) (hp _ (hc b (by simp))), map_mul,
              ih a (by simp) (hc a (by simp)), ih b (by simp) (hc b (by simp))]
      by_cases hzero : f = S.zero ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hzero
        rw [map_func hT hβ (zero_inT S), List.map_nil, top_nil, den_zero', map_zero]
      by_cases hone : f = S.one ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hone
        rw [map_func hT hβ (one_inT S), List.map_nil, top_nil, den_one', map_one]
      obtain ⟨hg, hm⟩ := isRingAtom_func hadd hneg hmult hzero hone
      exact hatom hg hm

/-! ## The module layer -/

variable (S N β) in
/-- **The map of the module layer**: the coordinate `p` at the base `b` goes to `p` with its atoms
substituted (`ringMap`), times the module element of `N (β b)`. -/
noncomputable def modMap (m : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) :
    GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ :=
  m.sum fun b p => aeval (ringMap S N β) p • gden S (N (β b))

omit hN hT hβ in
theorem modMap_zero : modMap S N β 0 = 0 := Finsupp.sum_zero_index

omit hN hT hβ in
theorem modMap_add (m m' : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) :
    modMap S N β (m + m') = modMap S N β m + modMap S N β m' :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])

omit hN hT hβ in
theorem modMap_single (b : GTerm TSig) (p : MvPolynomial (GTerm TSig) ℤ) :
    modMap S N β (Finsupp.single b p) = aeval (ringMap S N β) p • gden S (N (β b)) :=
  Finsupp.sum_single_index (by simp)

omit hN hT hβ in
/-- **The map is semilinear** over the ring layer's substitution. -/
theorem modMap_smul (q : MvPolynomial (GTerm TSig) ℤ)
    (m : GTerm TSig →₀ MvPolynomial (GTerm TSig) ℤ) :
    modMap S N β (q • m) = aeval (ringMap S N β) q • modMap S N β m := by
  unfold modMap
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [smul_eq_mul, map_mul, mul_smul]

/-- **The module element of a normalized image** of a canonical term is the image of the term's
module element under `modMap`. -/
theorem gden_map : ∀ t : GTerm TSig, Canon (top S) t →
    gden S (N (β t)) = modMap S N β (gden S t) := by
  have hatom : ∀ {t : GTerm TSig}, ACU.IsAtom S.gmult S.neutral t → ¬ Spine.IsApp S.exp t →
      gden S (N (β t)) = modMap S N β (gden S t) := fun hg he => by
    rw [gden_atom hg he, modMap_single, map_one, one_smul]
  have hg : ∀ u, Canon (top S) u → IsGrp S u := fun u hu => isGrp_of_canon S hu
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro _
      exact hatom ⟨Spine.not_expApp_fresh n, by simp⟩ (Spine.not_expApp_fresh n)
  | const s =>
      intro _
      exact hatom ⟨Spine.not_expApp_const s, by simp⟩ (Spine.not_expApp_const s)
  | func f args ih =>
      intro h
      have hc := canon_args h
      have hfix := (canon_func.mp h).2
      by_cases hgm : f = S.gmult ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := hgm
        match args, hl, ih, hc, hfix with
        | [a, b], _, ih, hc, hfix =>
            rw [map_func hT hβ (gmult_inT S)]
            simp only [List.map_cons, List.map_nil, Function.comp_apply, top_gmult] at hfix ⊢
            rw [gden_gmultTop (hg _ (hN _)) (hg _ (hN _)), ← hfix,
              gden_gmultTop (hg _ (hc a (by simp))) (hg _ (hc b (by simp))), modMap_add,
              ih a (by simp) (hc a (by simp)), ih b (by simp) (hc b (by simp))]
      by_cases hex : f = S.exp ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := hex
        match args, hl, ih, hc, hfix with
        | [b, e], _, ih, hc, hfix =>
            rw [map_func hT hβ (exp_inT S)]
            simp only [List.map_cons, List.map_nil, Function.comp_apply, top_exp] at hfix ⊢
            rw [gden_expTop (hg _ (hN _)) (isPoly_of_canon S (hN _)), ← hfix,
              gden_expTop (hg _ (hc b (by simp))) (isPoly_of_canon S (hc e (by simp))),
              modMap_smul, ih b (by simp) (hc b (by simp)),
              den_map hN hT hβ e (hc e (by simp))]
      by_cases hne : f = S.neutral ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hne
        rw [map_func hT hβ (neutral_inT S), List.map_nil, top_nil, gden_neutral, modMap_zero]
      exact hatom ⟨Spine.not_expApp_func _ _ _ hgm,
        fun h' => hne (by injection h' with h1 h2; exact ⟨h1, h2⟩)⟩
        (Spine.not_expApp_func _ _ _ hex)

/-! ## The theory's law -/

omit hβ in
/-- **The module's law**: at each of the eight symbols, normalizing commutes, up to normalization,
with every map that commutes with them, on normal arguments. -/
theorem swap_theory (hβ : ∀ g, (rtheory S).isOpaque g = false →
      ∀ args, β (.func g args) = .func g (args.map β))
    {f : TSig.FunSym} (hf : (rtheory S).isOpaque f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, N a = a) :
    N (β (N (.func f args))) = N (.func f (args.map β)) := by
  have hc : ∀ a ∈ args, Canon (top S) a := fun a ha => hargs a ha ▸ hN a
  have hmap : args.map N = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  rw [hT _ hf, hmap, hT _ hf, List.map_map]
  -- both sides are canonical, so the polynomial, or the module element, decides
  have hct : Canon (top S) (top S f args) := top_topCanon S f args (canonList_iff.mpr hc)
  have hcr : Canon (top S) (top S f (args.map (N ∘ β))) :=
    top_topCanon S f _ (canonList_iff.mpr fun u hu => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hu
      exact hN _)
  have hring :
      den S.toRing (N (β (top S f args))) = den S.toRing (top S f (args.map (N ∘ β))) →
      N (β (top S f args)) = top S f (args.map (N ∘ β)) := fun h =>
    ExpRing.den_injective (isPoly_of_canon S (hN _)) (isPoly_of_canon S hcr) h
  have hgrp : gden S (N (β (top S f args))) = gden S (top S f (args.map (N ∘ β))) →
      N (β (top S f args)) = top S f (args.map (N ∘ β)) := fun h =>
    gden_injective (isGrp_of_canon S (hN _)) (isGrp_of_canon S hcr) h
  -- where the module's normalizer is the identity, the map goes through
  have hid : top S f args = .func f args →
      N (β (top S f args)) = top S f (args.map (N ∘ β)) := by
    intro h
    rw [h, map_func hT hβ hf]
  have hden := den_map hN hT hβ _ hct
  have hgden := gden_map hN hT hβ _ hct
  have hd : ∀ a ∈ args, den S.toRing (N (β a)) = aeval (ringMap S N β) (den S.toRing a) :=
    fun a ha => den_map hN hT hβ a (hc a ha)
  have hg : ∀ a ∈ args, gden S (N (β a)) = modMap S N β (gden S a) :=
    fun a ha => gden_map hN hT hβ a (hc a ha)
  have hP : ∀ u, Canon (top S) u → IsPoly S.toRing (top S) u := fun u hu => isPoly_of_canon S hu
  have hG : ∀ u, Canon (top S) u → IsGrp S u := fun u hu => isGrp_of_canon S hu
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hid rfl
  · by_cases hfn : f = S.neg
    · subst hfn
      apply hring
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_neg] at hden ⊢
      rw [hden, den_ginv', den_ginv', map_neg, hd a (by simp)]
    · exact hid (top_id S f [a] (by simp) (by simp [hfn]))
  · by_cases hfa : f = S.add
    · subst hfa
      apply hring
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_add] at hden ⊢
      rw [hden, den_gmul', den_gmul', map_add, hd a (by simp), hd b (by simp)]
    by_cases hfm : f = S.mult
    · subst hfm
      apply hring
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_mult] at hden ⊢
      rw [hden, ExpRing.den_rmul (hP _ (hc a (by simp))) (hP _ (hc b (by simp))),
        ExpRing.den_rmul (hP _ (hN _)) (hP _ (hN _)), map_mul, hd a (by simp), hd b (by simp)]
    by_cases hfg : f = S.gmult
    · subst hfg
      apply hgrp
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_gmult] at hgden ⊢
      rw [hgden, gden_gmultTop (hG _ (hc a (by simp))) (hG _ (hc b (by simp))),
        gden_gmultTop (hG _ (hN _)) (hG _ (hN _)), modMap_add, hg a (by simp), hg b (by simp)]
    by_cases hfe : f = S.exp
    · subst hfe
      apply hgrp
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_exp] at hgden ⊢
      rw [hgden, gden_expTop (hG _ (hc a (by simp))) (hP _ (hc b (by simp))),
        gden_expTop (hG _ (hN _)) (hP _ (hN _)), modMap_smul, hg a (by simp), hd b (by simp)]
    · exact hid (top_id S f [a, b] (by simp [hfa, hfm, hfe, hfg]) (by simp))
  · exact hid (top_id S f _ (by simp) (by simp))

end Swap

/-! ## The carrier's law -/

variable {Sig : GProtocolSignature} (S : Symbols Sig.toGTermSignature)
  (D : DestructorRules Sig.toGTermSignature) (hd : D.DisjointFrom (rtheory S))

/-- **The frontend's carrier for a model over `diffie-hellman-additive` meets the swap's law**,
with the module's eight symbols as its theory and no ground equation. -/
theorem Swap.swapLaw
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)).SwapLaw
      (fun f => !(rtheory S).isOpaque f) [] where
  fresh _ := rfl
  const _ := rfl
  sub _ _ h _ ha := isNormalized_of_subterm
    (destrTop_topCanon _ D (rtheory_composable S) hd) (.func ha (.refl _)) h
  shape := by simp
  theory_ctor f hf := hTh f (by simpa using hf)
  ctor f hf hth args hargs := by
    left
    have hop : (rtheory S).isOpaque f = true := by simpa using hth
    have hDc : D.ruleFor f = none := by
      cases h : D.ruleFor f with
      | none => rfl
      | some r =>
          obtain ⟨hr, rfl⟩ := D.ruleFor_some h
          rw [(List.all_eq_true.mp hDd) r hr] at hf
          cases hf
    have hmap : args.map (norm (destrTop (rtheory S) D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop (rtheory S) D) (.func f args) = _
    rw [norm_func, hmap, destrTop_of_none (rtheory S) D hDc]
    exact top_opaque_id (rtheory S) hop fun a ha =>
      canon_c_to_r (rtheory S) D hd ((hargs a ha : norm (destrTop (rtheory S) D) a = a) ▸
        Normalization.canon_norm (destrTop_topCanon _ D (rtheory_composable S) hd) a)
  complete := by simp
  theory f hf β hβ args hargs :=
    Swap.swap_theory (Swap.canon_Nm S D hd) (fun _ hg => Swap.Nm_theory S D hd hg)
      (fun g hg => hβ g (by simpa using hg)) (by simpa using hf) args hargs

/-- **The frontend's carrier for a model over `diffie-hellman-additive` reads its destructor
equations, and its only equations at constructors are the module's**
(`GTheory.DestructorNormal`). -/
theorem Swap.destructorNormal
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)).DestructorNormal
      D :=
  GTheory.destructorNormal_withDestructors _ D _ hd
    (fun f hf => by
      cases h : (rtheory S).isOpaque f with
      | true => rfl
      | false => rw [hTh f h] at hf; cases hf)
    ⟨_, _, Swap.swapLaw S D hd hTh hDd⟩

/-- **The frontend's carrier for a model over `diffie-hellman-additive` with ground equations**
(the layer of its destructor equations `D` and its ground equations `G` over the module) reads its
destructor equations, and its only equations at constructors are its ground ones and the module's
(`GTheory.swapLaw_addGround`, with the module's law at the layer, `Swap.swap_theory`). -/
theorem Swap.destructorNormal_addGround
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hdE : (D.addGround G hnd).DisjointFrom (rtheory S))
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) (D.addGround G hnd)
      (rtheory_composable S) hdE)).DestructorNormal D :=
  have hRd : ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true := fun f hf => by
    cases h : (rtheory S).isOpaque f with
    | true => rfl
    | false => rw [hTh f h] at hf; cases hf
  have h := GTheory.swapLaw_addGround (rtheory S) D G hnd (rtheory_composable S) hdE hDd
    hshape hRd (fun f hf β hβ args hargs =>
      Swap.swap_theory (Swap.canon_Nm S _ hdE) (fun _ hg => Swap.Nm_theory S _ hdE hg)
        (fun g hg => hβ g (by simpa using hg)) (by simpa using hf) args hargs)
  ⟨h.1, _, _, h.2⟩

end Tamalean.Theories.DHModule
