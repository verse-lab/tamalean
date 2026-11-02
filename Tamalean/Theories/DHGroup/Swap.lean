module

public import Tamalean.Theories.DHGroup.Composable
public import Tamalean.Core.FullAttacker.Requirements
import Tamalean.Theories.DHMonoid.NormalizeSpec

/-!
# The Diffie-Hellman group's law for the swap of the bridge to the full attacker

The bridge to the full attacker renames normal forms by swapping a trace's stuck terms with
stand-ins and normalizing (`GTheory.SwapLaw.renaming`).  That is a renaming of normal forms when
normalizing at each symbol of the model's builtin theory commutes, up to normalization, with every
map of terms that commutes with the theory's symbols (`GTheory.SwapLaw.theory`).  For the
Diffie-Hellman group (`exp`, `mult`, `inv`, `one`, `DH-neutral`), write `Φ t` for the normal form
of the image of `t` under such a map:

* **The group layer** (`Swap.coef_map`).  A canonical group expression is determined by the
  integer coefficients of its atoms (`canon_ext_coef`).  The coefficient of `x` in `Φ t` is the
  signed sum, over the atoms of `t`'s signed bag, of their coefficients in `Φ` of the atom: the
  map goes through `mult`, `inv` and `one`, and normalizing adds, negates and drops coefficients.
  A signed sum reads only the bag's coefficients (`ssum_nfPair`), so normalizing a product before
  or after the map gives the same coefficients (`Swap.map_gmul`, `Swap.map_ginv`).
* **The exponent layer** (`Swap.map_expTop`).  The normal form of `exp(b, e)` is `b` when
  `e` is `one`, `DH-neutral` when `b` is, `b'` or `exp(b', e' · e)` when `b` is `exp(b', e')`,
  and `exp(b, e)` otherwise.  The image of each case is the normal form of the images by the tower
  rule (`expTop_tower_canon`) and the group layer's law at `e' · e`.
* **The carrier's law** (`Swap.swapLaw`): the frontend's carrier for a model over Diffie-Hellman,
  the destructor layer over the group, meets `GTheory.SwapLaw` with the five symbols as its theory;
  and it reads its destructor equations (`Swap.destructorNormal`).

The group cancels (`(g^a)^(a⁻¹) = g`), so the carrier has no `GTheory.TheoryRoots`: where the
attacker's knowledge comes from is the normal-construction evidence the frontend emits for a model
over Diffie-Hellman (`DestructorConstructions.KUOrigin.of_normalConstruction`).
-/

public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted
open Tamalean.Theories.DHMonoid (expTop expTop_one expTop_neutral expTop_exp expTop_other)

namespace Swap

variable {TSig : GTermSignature}

/-! ## Signed sums read only the coefficients -/

theorem perm_sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- The signed sum of `F` over a signed bag: over the numerator, minus over the denominator. -/
def ssum (F : GTerm TSig → Int) (X : SBag TSig) : Int := (X.1.map F).sum - (X.2.map F).sum

theorem ssum_gadd (F : GTerm TSig → Int) (X Y : SBag TSig) :
    ssum F (gadd X Y) = ssum F X + ssum F Y := by
  simp only [ssum, gadd_fst, gadd_snd, List.map_append, List.sum_append]
  omega

theorem ssum_swap (F : GTerm TSig → Int) (X : SBag TSig) : ssum F X.swap = - ssum F X := by
  simp only [ssum, Prod.fst_swap, Prod.snd_swap]
  omega

theorem ssum_cancelCommon (F : GTerm TSig → Int) :
    ∀ P Q : List (GTerm TSig), ssum F (cancelCommon P Q) = ssum F (P, Q)
  | [], qs => by simp [cancelCommon, ssum]
  | p :: ps, qs => by
      by_cases hp : p ∈ qs
      · have ih := ssum_cancelCommon F ps (qs.erase p)
        have hs : (qs.map F).sum = F p + ((qs.erase p).map F).sum := by
          rw [perm_sum_int ((List.perm_cons_erase hp).map F)]
          simp
        simp only [cancelCommon, hp, ↓reduceIte]
        rw [ih]
        simp only [ssum, List.map_cons, List.sum_cons] at hs ⊢
        omega
      · have ih := ssum_cancelCommon F ps qs
        simp only [cancelCommon, hp, ↓reduceIte]
        simp only [ssum, List.map_cons, List.sum_cons] at ih ⊢
        omega

/-- **Cancelling and sorting keep a signed sum.** -/
theorem ssum_nfPair (F : GTerm TSig → Int) (X : SBag TSig) : ssum F (nfPair X) = ssum F X := by
  have h1 := perm_sum_int ((insertAll_perm (cancelCommon X.1 X.2).1 []).map F)
  have h2 := perm_sum_int ((insertAll_perm (cancelCommon X.1 X.2).2 []).map F)
  have h := ssum_cancelCommon F X.1 X.2
  simp only [List.append_nil] at h1 h2
  simp only [ssum, nfPair] at h ⊢
  rw [h1, h2, h]

/-! ## The combined normalizer -/

variable (S : Symbols TSig) (D : DestructorRules TSig) (hd : D.DisjointFrom (rtheory S))

/-- The combined normalizer (what `GTheory.ofRTheory` of the destructor layer normalizes with). -/
abbrev Nm : GTerm TSig → GTerm TSig := norm (destrTop (rtheory S) D)

include hd in
/-- Every combined normal form is canonical for the group. -/
theorem canon_Nm (t : GTerm TSig) : Canon S (Nm S D t) :=
  (canon_iff S _).mpr (canon_c_to_r (rtheory S) D
    (Normalization.canon_norm (destrTop_topCanon (rtheory S) D (rtheory_composable S) hd) t))

include hd in
/-- At a symbol of the group the combined normalizer is the group's on the normalized
arguments. -/
theorem Nm_theory {f : TSig.FunSym} (hf : (rtheory S).isOpaque f = false)
    (args : List (GTerm TSig)) :
    Nm S D (.func f args) = top S f (args.map (Nm S D)) := by
  show norm (destrTop (rtheory S) D) (.func f args) = _
  rw [norm_func, destrTop_of_none (rtheory S) D (ruleFor_of_inTheory (rtheory S) D hd hf)]
  rfl

/-! ## A normalizer that is the group's at its symbols

The law holds for every normalizer `N` whose normal forms are canonical for the group and which,
at the group's symbols, is the group's normalizing step on the normalized arguments: the
destructor layer over the group (`canon_Nm`, `Nm_theory`), and a ground layer over that. -/

theorem exp_inT : (rtheory S).isOpaque S.exp = false := by simp [rtheory, opaqueGate]
theorem mult_inT : (rtheory S).isOpaque S.mult = false := by simp [rtheory, opaqueGate]
theorem inv_inT : (rtheory S).isOpaque S.inv = false := by simp [rtheory, opaqueGate]
theorem one_inT : (rtheory S).isOpaque S.one = false := by simp [rtheory, opaqueGate]
theorem neutral_inT : (rtheory S).isOpaque S.neutral = false := by simp [rtheory, opaqueGate]

/-! ## The group layer -/

variable {S} {N : GTerm TSig → GTerm TSig} (hN : ∀ t, Canon S (N t))
  (hT : ∀ f, (rtheory S).isOpaque f = false → ∀ args, N (.func f args) = top S f (args.map N))
  {β : GTerm TSig → GTerm TSig}
  (hβ : ∀ g, (rtheory S).isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β))

include hN hT hβ

omit hN in
theorem map_one : N (β (.func S.one [])) = .func S.one [] := by
  rw [hβ _ (one_inT S), List.map_nil, hT _ (one_inT S), List.map_nil, top_nil]

omit hN in
theorem map_neutral : N (β (.func S.neutral [])) = .func S.neutral [] := by
  rw [hβ _ (neutral_inT S), List.map_nil, hT _ (neutral_inT S), List.map_nil, top_nil]

omit hN in
/-- **The coefficients of the normalized image of a canonical term**: the coefficient of `x` is
the signed sum, over the atoms of the term's signed bag, of its coefficient in the normalized
image of the atom. -/
theorem coef_map (x : GTerm TSig) : ∀ t : GTerm TSig, Canon S t →
    coef S.mult S.inv S.one x (N (β t)) =
      ssum (fun p => coef S.mult S.inv S.one x (N (β p))) (gflat S.mult S.inv S.one t) := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro h
      have hargs := ((canon_func S _ _).mp h).1
      rw [hβ _ (mult_inT S), List.map_cons, List.map_cons, List.map_nil,
        hT _ (mult_inT S), List.map_cons, List.map_cons, List.map_nil, top_mult,
        coef_gmul, iha (hargs a (by simp)), ihb (hargs b (by simp)), gflat_mult, ssum_gadd]
  | neg a iha =>
      intro h
      have hargs := ((canon_func S _ _).mp h).1
      rw [hβ _ (inv_inT S), List.map_cons, List.map_nil, hT _ (inv_inT S),
        List.map_cons, List.map_nil, top_inv, coef_ginv, iha (hargs a (by simp)), gflat_inv,
        ssum_swap]
  | unit =>
      intro _
      rw [map_one hT hβ, coef_one, gflat_one]
      simp [ssum]
  | atom t ht =>
      intro _
      rw [gflat_atom ht]
      simp [ssum]

/-- **The law at `mult`**: normalizing a product before or after the map gives the same normal
form. -/
theorem map_gmul {a b : GTerm TSig} (ha : Canon S a) (hb : Canon S b) :
    N (β (gmul S.mult S.inv S.one a b)) =
      gmul S.mult S.inv S.one (N (β a)) (N (β b)) := by
  apply canon_ext_coef S (hN _)
    (canon_gmul S (hN _) (hN _))
  intro x
  rw [coef_map hT hβ x _ (canon_gmul S ha hb), coef_gmul, coef_map hT hβ x a ha,
    coef_map hT hβ x b hb, gmul, gflat_gNF (atoms_gadd_gflat a b), ssum_nfPair, ssum_gadd]

/-- **The law at `inv`.** -/
theorem map_ginv {a : GTerm TSig} (ha : Canon S a) :
    N (β (ginv S.mult S.inv S.one a)) = ginv S.mult S.inv S.one (N (β a)) := by
  apply canon_ext_coef S (hN _) (canon_ginv S (hN _))
  intro x
  rw [coef_map hT hβ x _ (canon_ginv S ha), coef_ginv, coef_map hT hβ x a ha, ginv,
    gflat_gNF (atoms_swap_gflat a), ssum_nfPair, ssum_swap]

/-! ## The exponent layer -/

omit hN in
theorem map_exp (u v : GTerm TSig) :
    N (β (.func S.exp [u, v])) =
      expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) (N (β u)) (N (β v)) := by
  rw [hβ _ (exp_inT S), List.map_cons, List.map_cons, List.map_nil,
    hT _ (exp_inT S), List.map_cons, List.map_cons, List.map_nil, top_exp]

/-- **The law at `exp`**, on canonical arguments. -/
theorem map_expTop {b e : GTerm TSig} (hb : Canon S b) (he : Canon S e) :
    N (β (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)) =
      expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) (N (β b)) (N (β e)) := by
  by_cases he1 : e = .func S.one []
  · subst he1
    rw [expTop_one, map_one hT hβ, expTop_one]
  by_cases hbn : b = .func S.neutral []
  · subst hbn
    rw [expTop_neutral he1, map_neutral hT hβ]
    by_cases h1 : N (β e) = .func S.one []
    · rw [h1, expTop_one]
    · rw [expTop_neutral h1]
  by_cases hba : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨-, he', -, -, -⟩ := (canon_exp S).mp hb
    rw [map_exp hT hβ b' e',
      expTop_tower_canon S (hN _) (hN _) (hN _),
      ← map_gmul hN hT hβ he' he, expTop_exp he1]
    split
    · rename_i hm
      rw [hm, map_one hT hβ, expTop_one]
    · rw [map_exp hT hβ]
  · rw [expTop_other he1 hbn hba, map_exp hT hβ]

omit hβ in
/-- **The group's law**: at each of the five symbols, normalizing commutes, up to normalization,
with every map that commutes with them, on normal arguments. -/
theorem swap_theory (hβ : ∀ g, (rtheory S).isOpaque g = false →
      ∀ args, β (.func g args) = .func g (args.map β))
    {f : TSig.FunSym} (hf : (rtheory S).isOpaque f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, N a = a) :
    N (β (N (.func f args))) = N (.func f (args.map β)) := by
  have hc : ∀ a ∈ args, Canon S a := fun a ha => hargs a ha ▸ hN a
  have hmap : args.map N = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  rw [hT _ hf, hmap, hT _ hf, List.map_map]
  -- where the group's normalizer is the identity, the map goes through
  have hid : top S f args = .func f args →
      N (β (top S f args)) = top S f (args.map (N ∘ β)) := by
    intro h
    rw [h, hβ f hf, hT _ hf, List.map_map]
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hid rfl
  · by_cases hfi : f = S.inv
    · subst hfi
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_inv]
      exact map_ginv hN hT hβ (hc a (by simp))
    · exact hid (top_id S f [a] (by simp) (by simp [hfi]))
  · by_cases hfm : f = S.mult
    · subst hfm
      simp only [List.map_cons, List.map_nil, Function.comp_apply, top_mult]
      exact map_gmul hN hT hβ (hc a (by simp)) (hc b (by simp))
    · by_cases hfe : f = S.exp
      · subst hfe
        simp only [List.map_cons, List.map_nil, Function.comp_apply, top_exp]
        exact map_expTop hN hT hβ (hc a (by simp)) (hc b (by simp))
      · exact hid (top_id S f [a, b] (by simp [hfm, hfe]) (by simp))
  · exact hid (top_id S f _ (by simp) (by simp))

end Swap

/-! ## The carrier's law -/

variable {Sig : GProtocolSignature} (S : Symbols Sig.toGTermSignature)
  (D : DestructorRules Sig.toGTermSignature) (hd : D.DisjointFrom (rtheory S))

/-- **The frontend's carrier for a model over Diffie-Hellman meets the swap's law**, with the
group's five symbols as its theory and no ground equation. -/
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
      canon_c_to_r (rtheory S) D ((hargs a ha : norm (destrTop (rtheory S) D) a = a) ▸
        Normalization.canon_norm (destrTop_topCanon _ D (rtheory_composable S) hd) a)
  complete := by simp
  theory f hf β hβ args hargs :=
    Swap.swap_theory (Swap.canon_Nm S D hd) (fun _ hg => Swap.Nm_theory S D hd hg)
      (fun g hg => hβ g (by simpa using hg)) (by simpa using hf) args hargs

/-- **The frontend's carrier for a model over Diffie-Hellman reads its destructor equations, and
its only equations at constructors are the group's** (`GTheory.DestructorNormal`). -/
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

/-- **The ground layer over the destructor layer over the group is the group's at its symbols**,
on normalized arguments: a symbol of the group is no ground head, nor a destructor. -/
theorem Swap.groundNorm_theory (G : GroundRules Sig.toGTermSignature)
    (hG : G.DisjointFrom (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd))
    {f : Sig.FunSym} (hf : (rtheory S).isOpaque f = false) (args : List Sig.GTerm) :
    norm (groundTop (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd) G)
        (.func f args) =
      top S f (args.map
        (norm (groundTop (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd) G))) := by
  have hBop : (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd).isOpaque f =
      false := by
    show destrOpaque (rtheory S) D f = false
    simp [destrOpaque, hf]
  rw [norm_func, groundTop_of_none _ G (ruleFor_of_not_opaque _ G hG hBop)]
  exact destrTop_of_none (rtheory S) D (ruleFor_of_inTheory (rtheory S) D hd hf) _

/-- **The frontend's carrier for a model over Diffie-Hellman with ground equations** (the ground
layer over the destructor layer over the group) reads its destructor equations, and its only
equations at constructors are its ground ones and the group's (`GTheory.swapLaw_withGround`, with
the group's law at the ground layer, `Swap.swap_theory`). -/
theorem Swap.destructorNormal_withGround
    (hTh : ∀ f, (rtheory S).isOpaque f = false → Sig.isDestructor f = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hB : (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd))
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withGround
      (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd) G hB hG)).DestructorNormal
      D :=
  have hRd : ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true := fun f hf => by
    cases h : (rtheory S).isOpaque f with
    | true => rfl
    | false => rw [hTh f h] at hf; cases hf
  have hN : ∀ t, Canon S (norm (groundTop
      (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd) G) t) := fun t =>
    (canon_iff S _).mpr (canon_c_to_r (rtheory S) D (canon_g_to_b _ G hG
      (Normalization.canon_norm (groundTop_topCanon _ G hB hG) t)))
  have h := GTheory.swapLaw_withGround (rtheory S) D (rtheory_composable S) hd G hB hG hDd
    hshape hRd (fun f hf β hβ args hargs =>
      Swap.swap_theory hN (fun _ hg => Swap.groundNorm_theory S D hd G hG hg)
        (fun g hg => hβ g (by simpa using hg)) (by simpa using hf) args hargs)
  ⟨h.1, _, _, h.2⟩

end Tamalean.Theories.DHGroup
