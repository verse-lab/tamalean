import Tamalean.Theories.Xor.Bag
import Tamalean.Core.FullAttacker.Requirements

/-!
# xor's law for the swap of the bridge to the full attacker

The bridge to the full attacker renames normal forms by swapping a trace's stuck terms with
stand-ins and normalizing (`GTheory.SwapLaw.renaming`).  That is a renaming of normal forms when
normalizing at each symbol of the model's builtin theory commutes, up to normalization, with every
map of terms that commutes with the theory's symbols (`GTheory.SwapLaw.theory`).  For xor:

* **The xor law** (`Xor.Swap.swap_theory`).  The normal form of `a ⊕ b` is determined by the
  parities of its summands' counts (`Bag.Nm_eq_of_count_eq`).  A map that commutes with `⊕` and
  `0` sends a normal sum to the sum of the images of its summands, whose normal form has, for each
  `u`, the parity of the number of summands whose image's normal form has `u` as a summand
  (`count_Nm_map`); and that number has the same parity whether it is counted over the summands
  of `a ⊕ b`'s normal form or over those of `a` and `b`, since the two lists have the same parity
  vector (`sum_mod_two_of_count`).
* **The carrier's law** (`Xor.Swap.swapLaw`): the frontend's carrier for a model over xor, the
  destructor layer over xor, meets `GTheory.SwapLaw` with xor's two symbols as its theory.

* **The carrier reads its destructor equations** (`Xor.Swap.destructorNormal`), and its only
  equations at constructors are xor's: `GTheory.DestructorNormal`, the normalizer's part of the
  bridge's requirements.

xor cancels (`x ⊕ x = 0`), so the carrier has no `GTheory.TheoryRoots`: the attacker can know a term
without knowing its arguments or having received it.  Where his knowledge comes from then is the
other part of the requirements, which the normal-construction evidence the frontend emits for a
model over xor gives (`DestructorConstructions.KUOrigin.of_normalConstruction`).
-/

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted Tamalean.Core.Spine

namespace Swap

variable {TSig : GTermSignature}

/-! ## Sums modulo two read only the parity vector -/

theorem sum_mod_two_cancelPairs (F : GTerm TSig → Nat) :
    ∀ l : List (GTerm TSig), ((cancelPairs l).map F).sum % 2 = (l.map F).sum % 2 := by
  intro l
  induction l using cancelPairs_induction with
  | nil => rfl
  | single x => rfl
  | step x y rest ih₁ ih₂ =>
      rw [cancelPairs_cons_cons]
      split
      · rename_i hxy
        subst hxy
        simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.map_cons, List.sum_cons] at ih₂ ⊢
        omega

theorem sum_mod_two_parity (F : GTerm TSig → Nat) (l : List (GTerm TSig)) :
    ((parity l).map F).sum % 2 = (l.map F).sum % 2 := by
  rw [parity, sum_mod_two_cancelPairs, ((perm_insertAll_nil l).map F).sum_nat]

/-- **A sum modulo two over a list reads only the parities of the list's counts.** -/
theorem sum_mod_two_of_count (F : GTerm TSig → Nat) {l₁ l₂ : List (GTerm TSig)}
    (h : ∀ x, List.count x l₁ % 2 = List.count x l₂ % 2) :
    (l₁.map F).sum % 2 = (l₂.map F).sum % 2 := by
  rw [← sum_mod_two_parity F l₁, ← sum_mod_two_parity F l₂, parity_eq h]

variable (xr zr : TSig.FunSym)

/-- A map that commutes with `⊕` and `0` sends a sum to the sum of the images. -/
theorem map_encode {β : GTerm TSig → GTerm TSig}
    (hxr : ∀ args, β (.func xr args) = .func xr (args.map β)) (hzr : β (zeroT zr) = zeroT zr) :
    ∀ l : List (GTerm TSig), β (encode xr zr l) = encode xr zr (l.map β)
  | [] => hzr
  | c :: cs => by
      show β (rebuild xr c cs) = rebuild xr (β c) (cs.map β)
      induction cs using Spine.snocRec with
      | nil => rfl
      | snoc cs e ih => simp [Spine.rebuild_append_one, hxr, ih]

variable (D : DestructorRules TSig) (hd : D.DisjointFrom (xorTheory xr zr))
include hd

theorem Nm_zero : Bag.Nm xr zr D (zeroT zr) = zeroT zr := by
  show norm (destrTop (xorTheory xr zr) D) (.func zr []) = _
  rw [norm_func, destrTop_of_none (xorTheory xr zr) D
    (ruleFor_of_inTheory (xorTheory xr zr) D hd (by simp [xorTheory]))]
  rfl

/-- The summand counts of a normalized comb are the sums of its elements', modulo two. -/
theorem count_Nm_rebuild (u c : GTerm TSig) :
    ∀ cs : List (GTerm TSig), List.count u (xflat xr zr (Bag.Nm xr zr D (rebuild xr c cs))) =
      ((c :: cs).map fun s => List.count u (xflat xr zr (Bag.Nm xr zr D s))).sum % 2 := by
  intro cs
  induction cs using Spine.snocRec with
  | nil =>
      simp only [Spine.rebuild, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Bag.count_xflat_Nm_le_one xr zr D hd c u))).symm
  | snoc cs e ih =>
      rw [Spine.rebuild_append_one, Bag.count_xflat_Nm_xor xr zr D hd, ih, ← List.cons_append,
        List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

theorem count_Nm_encode (u : GTerm TSig) :
    ∀ l : List (GTerm TSig), List.count u (xflat xr zr (Bag.Nm xr zr D (encode xr zr l))) =
      (l.map fun s => List.count u (xflat xr zr (Bag.Nm xr zr D s))).sum % 2
  | [] => by
      show List.count u (xflat xr zr (Bag.Nm xr zr D (zeroT zr))) = 0
      rw [Nm_zero xr zr D hd, xflat_zero]
      rfl
  | c :: cs => count_Nm_rebuild xr zr D hd u c cs

/-- **The summands of the normalized image of a normal form**: for each `u`, the parity of the
number of its summands whose image's normal form has `u` as a summand. -/
theorem count_Nm_map {β : GTerm TSig → GTerm TSig}
    (hxr : ∀ args, β (.func xr args) = .func xr (args.map β)) (hzr : β (zeroT zr) = zeroT zr)
    {t : GTerm TSig} (ht : Bag.Nm xr zr D t = t) (u : GTerm TSig) :
    List.count u (xflat xr zr (Bag.Nm xr zr D (β t))) =
      ((xflat xr zr t).map fun s => List.count u (xflat xr zr (Bag.Nm xr zr D (β s)))).sum % 2 := by
  have hcanon : Canon xr zr t := ht ▸ Bag.canon_Nm xr zr D hd t
  conv_lhs => rw [← encode_xflat t hcanon, map_encode xr zr hxr hzr]
  rw [count_Nm_encode xr zr D hd, List.map_map]
  rfl

theorem Nm_idem (t : GTerm TSig) : Bag.Nm xr zr D (Bag.Nm xr zr D t) = Bag.Nm xr zr D t :=
  norm_idempotent_of_topCanon (destrTop_topCanon _ D (xorTheory_composable xr zr) hd) t

/-- At a symbol of the theory, on normal arguments, the normalizer is xor's own. -/
theorem Nm_theory {f : TSig.FunSym} (hf : f = xr ∨ f = zr) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Bag.Nm xr zr D a = a) :
    Bag.Nm xr zr D (.func f args) = xorTop xr zr f args := by
  have hmap : args.map (Bag.Nm xr zr D) = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  show norm (destrTop (xorTheory xr zr) D) (.func f args) = _
  rw [norm_func]
  change destrTop (xorTheory xr zr) D f (args.map (Bag.Nm xr zr D)) = _
  rw [hmap, destrTop_of_none (xorTheory xr zr) D
    (ruleFor_of_inTheory (xorTheory xr zr) D hd (by rcases hf with rfl | rfl <;> simp [xorTheory]))]
  rfl

/-- **Normalizing at a symbol of xor commutes, up to normalization, with every map that commutes
with `⊕` and `0`**, on normal arguments. -/
theorem swap_theory {β : GTerm TSig → GTerm TSig}
    (hβ : ∀ g, (g = xr ∨ g = zr) → ∀ args, β (.func g args) = .func g (args.map β))
    (f : TSig.FunSym) (hf : f = xr ∨ f = zr) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, Bag.Nm xr zr D a = a) :
    Bag.Nm xr zr D (β (Bag.Nm xr zr D (.func f args))) =
      Bag.Nm xr zr D (.func f (args.map β)) := by
  have hxr := hβ xr (.inl rfl)
  have hzr : β (zeroT zr) = zeroT zr := hβ zr (.inr rfl) []
  by_cases h2 : f = xr ∧ args.length = 2
  · obtain ⟨hfx, hlen⟩ := h2
    rw [hfx]
    match args, hlen, hargs with
    | [a, b], _, hargs =>
        have ha : Bag.Nm xr zr D a = a := hargs a (by simp)
        have hb : Bag.Nm xr zr D b = b := hargs b (by simp)
        apply Bag.Nm_eq_of_count_eq xr zr D hd
        intro u
        rw [count_Nm_map xr zr D hd hxr hzr (Nm_idem xr zr D hd _) u, List.map_cons,
          List.map_cons, List.map_nil, Bag.count_xflat_Nm_xor xr zr D hd,
          count_Nm_map xr zr D hd hxr hzr ha u, count_Nm_map xr zr D hd hxr hzr hb u]
        have hcount : ∀ x, List.count x (xflat xr zr (Bag.Nm xr zr D (.func xr [a, b]))) % 2 =
            List.count x (xflat xr zr a ++ xflat xr zr b) % 2 := by
          intro x
          rw [Bag.count_xflat_Nm_xor xr zr D hd, ha, hb, List.count_append, Nat.mod_mod]
        rw [sum_mod_two_of_count (fun s => List.count u (xflat xr zr (Bag.Nm xr zr D (β s))))
          hcount, List.map_append, List.sum_append]
        omega
  · rw [Nm_theory xr zr D hd hf hargs, xorTop_id f args h2, hβ f hf]

end Swap

/-! ## The carrier's law -/

variable {Sig : GProtocolSignature} (xr zr : Sig.FunSym) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (xorTheory xr zr))

/-- **The frontend's carrier for a model over xor meets the swap's law**, with xor's two symbols
as its theory and no ground equation. -/
theorem Swap.swapLaw (hxd : Sig.isDestructor xr = false) (hzd : Sig.isDestructor zr = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (xorTheory xr zr) D
      (xorTheory_composable xr zr) hd)).SwapLaw (fun f => !(xorTheory xr zr).isOpaque f) [] where
  fresh _ := rfl
  const _ := rfl
  sub _ _ h _ ha := isNormalized_of_subterm (destrTop_topCanon _ D (xorTheory_composable xr zr) hd)
    (.func ha (.refl _)) h
  shape := by simp
  theory_ctor f hf := by
    have : f = xr ∨ f = zr := by simpa [xorTheory] using hf
    rcases this with rfl | rfl
    · exact hxd
    · exact hzd
  ctor f hf hth args hargs := by
    left
    have hop : (xorTheory xr zr).isOpaque f = true := by simpa using hth
    have hDc : D.ruleFor f = none := by
      cases h : D.ruleFor f with
      | none => rfl
      | some r =>
          obtain ⟨hr, rfl⟩ := D.ruleFor_some h
          rw [(List.all_eq_true.mp hDd) r hr] at hf
          cases hf
    have hmap : args.map (norm (destrTop (xorTheory xr zr) D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop (xorTheory xr zr) D) (.func f args) = _
    rw [norm_func, hmap, destrTop_of_none (xorTheory xr zr) D hDc]
    exact top_opaque_id (xorTheory xr zr) hop fun a ha =>
      canon_c_to_r (xorTheory xr zr) D ((hargs a ha : norm (destrTop (xorTheory xr zr) D) a = a) ▸
        Normalization.canon_norm (destrTop_topCanon _ D (xorTheory_composable xr zr) hd) a)
  complete := by simp
  theory f hf β hβ args hargs := by
    have hTh : ∀ g, (g = xr ∨ g = zr) → (!(xorTheory xr zr).isOpaque g) = true := by
      rintro g (rfl | rfl) <;> simp [xorTheory]
    exact Swap.swap_theory xr zr D hd (fun g hg => hβ g (hTh g hg)) f
      (by simpa [xorTheory] using hf) args hargs

/-- **The frontend's carrier for a model over xor reads its destructor equations, and its only
equations at constructors are xor's** (`GTheory.DestructorNormal`): the destructor layer reads the
equations (`GTheory.dest_withDestructors`; xor is opaque at every destructor), and xor meets the
swap's law (`Swap.swapLaw`). -/
theorem Swap.destructorNormal (hxd : Sig.isDestructor xr = false)
    (hzd : Sig.isDestructor zr = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (xorTheory xr zr) D
      (xorTheory_composable xr zr) hd)).DestructorNormal D :=
  GTheory.destructorNormal_withDestructors _ D _ hd
    (fun f hf => by
      cases h : (xorTheory xr zr).isOpaque f with
      | true => rfl
      | false =>
          have : f = xr ∨ f = zr := by
            have h' : (!(xorTheory xr zr).isOpaque f) = true := by rw [h]; rfl
            simpa [xorTheory] using h'
          rcases this with rfl | rfl
          · rw [hxd] at hf; cases hf
          · rw [hzd] at hf; cases hf)
    ⟨_, _, Swap.swapLaw xr zr D hd hxd hzd hDd⟩

end Tamalean.Theories.Xor
