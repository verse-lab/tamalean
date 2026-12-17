module

public import Tamalean.Metatheory.Theories.Xor.Bag
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Theories.Xor.Composable
import Tamalean.Metatheory.Theory.BagCountSound
public import Tamalean.Metatheory.Theory.LocalSwap

/-!
# xor's law for the swap of the bridge to the split attacker with destructor constructions

The bridge to the split attacker with destructor constructions renames normal forms by swapping a
trace's stuck terms with stand-ins and normalizing (`GTheory.SwapLaw.renaming`).  That is a renaming
of normal forms when normalizing at each symbol of the model's builtin theory commutes, up to
normalization, with every map of terms that commutes with the theory's symbols
(`GTheory.SwapLaw.theory`).  For xor:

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
  bridge's requirements.  With ground equations in the layer (`builtins: xor, signing`) it does
  too, with its ground equations as well (`Xor.Swap.destructorNormal_addGround`): the law is
  stated for every normalizer that is xor's at `⊕` and `0`.

xor cancels (`x ⊕ x = 0`), so the carrier has no `GTheory.TheoryRoots`: the attacker can know a term
without knowing its arguments or having received it.  Where his knowledge comes from then is the
other part of the requirements, which the normal-construction evidence the frontend emits for a
model over xor gives (`DestructorConstructions.KUOrigin.of_normalConstruction`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine

namespace Swap

variable {TSig : GTermSignature} [Destructors TSig]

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

/-! ## A normalizer that is xor's at its symbols

The law holds for every normalizer `N` whose normal forms are canonical for xor, which is
idempotent, and which, at `⊕` and `0`, is xor's normalizing step on the normalized arguments: the
layer of a model's equations over xor (`Bag.Nm`), with ground equations or without. -/

variable {N : GTerm TSig → GTerm TSig} (hN : ∀ t, Canon xr zr (N t))
  (hT : ∀ f, (f = xr ∨ f = zr) → ∀ args, N (.func f args) = xorTop xr zr f (args.map N))

omit hN in
include hT in
theorem N_zero : N (zeroT zr) = zeroT zr := by
  rw [zeroT, hT zr (.inr rfl), List.map_nil]
  rfl

include hN hT in
/-- **The bag law**: summand multiplicities add modulo 2. -/
theorem count_xflat_N_xor (a b u : GTerm TSig) :
    List.count u (xflat xr zr (N (.func xr [a, b]))) =
      (List.count u (xflat xr zr (N a)) + List.count u (xflat xr zr (N b))) % 2 := by
  rw [hT xr (.inl rfl), List.map_cons, List.map_cons, List.map_nil]
  exact count_xflat_xorTop (hN a) (hN b) u

include hN in
/-- Summand counts of a normal form are `0` or `1`. -/
theorem count_xflat_N_le_one (t u : GTerm TSig) : List.count u (xflat xr zr (N t)) ≤ 1 :=
  List.nodup_iff_count.mp (canon_xflat _ (hN t)).2.1 u

include hN in
/-- A normal form is determined by its summand counts. -/
theorem N_eq_of_count_eq {s t : GTerm TSig}
    (h : ∀ u, List.count u (xflat xr zr (N s)) = List.count u (xflat xr zr (N t))) :
    N s = N t := by
  have hs := canon_xflat _ (hN s)
  have ht := canon_xflat _ (hN t)
  rw [← encode_xflat _ (hN s), ← encode_xflat _ (hN t),
    Tamalean.Metatheory.Sorted.sorted_eq_of_perm hs.1 ht.1
      ((List.perm_ext_iff_of_nodup hs.2.1 ht.2.1).mpr fun u => by
        rw [← List.count_pos_iff, ← List.count_pos_iff, h u])]

include hN hT

/-- The summand counts of a normalized comb are the sums of its elements', modulo two. -/
theorem count_N_rebuild (u c : GTerm TSig) :
    ∀ cs : List (GTerm TSig), List.count u (xflat xr zr (N (rebuild xr c cs))) =
      ((c :: cs).map fun s => List.count u (xflat xr zr (N s))).sum % 2 := by
  intro cs
  induction cs using Spine.snocRec with
  | nil =>
      simp only [Spine.rebuild, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (count_xflat_N_le_one xr zr hN c u))).symm
  | snoc cs e ih =>
      rw [Spine.rebuild_append_one, count_xflat_N_xor xr zr hN hT, ih, ← List.cons_append,
        List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega

theorem count_N_encode (u : GTerm TSig) :
    ∀ l : List (GTerm TSig), List.count u (xflat xr zr (N (encode xr zr l))) =
      (l.map fun s => List.count u (xflat xr zr (N s))).sum % 2
  | [] => by
      show List.count u (xflat xr zr (N (zeroT zr))) = 0
      rw [N_zero xr zr hT, xflat_zero]
      rfl
  | c :: cs => count_N_rebuild xr zr hN hT u c cs

/-- **The summands of the normalized image of a normal form**: for each `u`, the parity of the
number of its summands whose image's normal form has `u` as a summand. -/
theorem count_N_map {β : GTerm TSig → GTerm TSig}
    (hxr : ∀ args, β (.func xr args) = .func xr (args.map β)) (hzr : β (zeroT zr) = zeroT zr)
    {t : GTerm TSig} (ht : N t = t) (u : GTerm TSig) :
    List.count u (xflat xr zr (N (β t))) =
      ((xflat xr zr t).map fun s => List.count u (xflat xr zr (N (β s)))).sum % 2 := by
  have hcanon : Canon xr zr t := ht ▸ hN t
  conv_lhs => rw [← encode_xflat t hcanon, map_encode xr zr hxr hzr]
  rw [count_N_encode xr zr hN hT, List.map_map]
  rfl

/-- **Normalizing at a symbol of xor commutes, up to normalization, with every map that commutes
with `⊕` and `0`**, on normal arguments. -/
theorem swap_theory (hI : ∀ t, N (N t) = N t) {β : GTerm TSig → GTerm TSig}
    (hβ : ∀ g, (g = xr ∨ g = zr) → ∀ args, β (.func g args) = .func g (args.map β))
    (f : TSig.FunSym) (hf : f = xr ∨ f = zr) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, N a = a) :
    N (β (N (.func f args))) = N (.func f (args.map β)) := by
  have hxr := hβ xr (.inl rfl)
  have hzr : β (zeroT zr) = zeroT zr := hβ zr (.inr rfl) []
  have hmap : args.map N = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  by_cases h2 : f = xr ∧ args.length = 2
  · obtain ⟨hfx, hlen⟩ := h2
    rw [hfx]
    match args, hlen, hargs with
    | [a, b], _, hargs =>
        have ha : N a = a := hargs a (by simp)
        have hb : N b = b := hargs b (by simp)
        apply N_eq_of_count_eq xr zr hN
        intro u
        rw [count_N_map xr zr hN hT hxr hzr (hI _) u, List.map_cons,
          List.map_cons, List.map_nil, count_xflat_N_xor xr zr hN hT,
          count_N_map xr zr hN hT hxr hzr ha u, count_N_map xr zr hN hT hxr hzr hb u]
        have hcount : ∀ x, List.count x (xflat xr zr (N (.func xr [a, b]))) % 2 =
            List.count x (xflat xr zr a ++ xflat xr zr b) % 2 := by
          intro x
          rw [count_xflat_N_xor xr zr hN hT, ha, hb, List.count_append, Nat.mod_mod]
        rw [sum_mod_two_of_count (fun s => List.count u (xflat xr zr (N (β s))))
          hcount, List.map_append, List.sum_append]
        omega
  · rw [hT f hf, hmap, xorTop_id f args h2, hβ f hf]

omit hN hT

/-! ## The destructor layer over xor -/

variable (D : DestructorRules TSig) (hd : D.DisjointFrom (rtheory xr zr))
include hd

/-- At a symbol of xor the destructor layer is xor's normalizer on the normalized arguments. -/
theorem Nm_theory {f : TSig.FunSym} (hf : f = xr ∨ f = zr) (args : List (GTerm TSig)) :
    Bag.Nm xr zr D (.func f args) = xorTop xr zr f (args.map (Bag.Nm xr zr D)) := by
  show norm (destrTop (rtheory xr zr) D) (.func f args) = _
  rw [norm_func, destrTop_of_none (rtheory xr zr) D
    (ruleFor_of_inTheory (rtheory xr zr) D hd (by rcases hf with rfl | rfl <;> simp [rtheory]))]
  rfl

theorem Nm_idem (t : GTerm TSig) : Bag.Nm xr zr D (Bag.Nm xr zr D t) = Bag.Nm xr zr D t :=
  norm_idempotent_of_topCanon (destrTop_topCanon _ D (rtheory_composable xr zr) hd) t

end Swap

/-! ## The law in local form -/

/-- **xor's swap law in local form** at each of its symbols: for every normalizer that agrees with
xor there, not only xor's own.  A union of builtins reads it (`Join.swapAtEach`). -/
theorem rtheory_swapAtEach {TSig : GTermSignature} [Destructors TSig] (xr zr : TSig.FunSym) :
    (rtheory xr zr).SwapAtEach := by
  intro f hf
  left
  have hx : ∀ g, (rtheory xr zr).isOpaque g = false ↔ (g = xr ∨ g = zr) := by
    intro g; simp [rtheory]; tauto
  intro N hN hT hI β hβ args hargs
  exact Swap.swap_theory xr zr (fun t => (canon_iff xr zr _).mpr (hN t))
    (fun g hg args => hT g ((hx g).mpr hg) args) hI (fun g hg => hβ g ((hx g).mpr hg)) f
    ((hx f).mp hf) args hargs

/-! ## The carrier's law -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (xr zr : Sig.FunSym) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (rtheory xr zr))

/-- **The frontend's carrier for a model over xor meets the swap's law**, with xor's two symbols
as its theory and no ground equation. -/
theorem Swap.swapLaw (hxd : Sig.isDestructor xr = false) (hzd : Sig.isDestructor zr = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory xr zr) D
      (rtheory_composable xr zr) hd)).SwapLaw (fun f => !(rtheory xr zr).isOpaque f) [] where
  fresh _ := rfl
  const _ := rfl
  sub _ _ h _ ha := isNormalized_of_subterm (destrTop_topCanon _ D (rtheory_composable xr zr) hd)
    (.func ha (.refl _)) h
  shape := by simp
  theory_ctor f hf := by
    have : f = xr ∨ f = zr := by simpa [rtheory] using hf
    rcases this with rfl | rfl
    · exact hxd
    · exact hzd
  ctor f hf hth args hargs := by
    left
    have hop : (rtheory xr zr).isOpaque f = true := by simpa using hth
    have hDc : D.ruleFor f = none := by
      cases h : D.ruleFor f with
      | none => rfl
      | some r =>
          obtain ⟨hr, rfl⟩ := D.ruleFor_some h
          rw [(List.all_eq_true.mp hDd) r hr] at hf
          cases hf
    have hmap : args.map (norm (destrTop (rtheory xr zr) D)) = args := by
      conv_rhs => rw [← List.map_id args]
      exact List.map_congr_left hargs
    show norm (destrTop (rtheory xr zr) D) (.func f args) = _
    rw [norm_func, hmap, destrTop_of_none (rtheory xr zr) D hDc]
    exact top_opaque_id (rtheory xr zr) hop fun a ha =>
      canon_c_to_r (rtheory xr zr) D hd ((hargs a ha : norm (destrTop (rtheory xr zr) D) a = a) ▸
        Normalization.canon_norm (destrTop_topCanon _ D (rtheory_composable xr zr) hd) a)
  complete := by simp
  theory f hf β hβ args hargs := by
    have hTh : ∀ g, (g = xr ∨ g = zr) → (!(rtheory xr zr).isOpaque g) = true := by
      rintro g (rfl | rfl) <;> simp [rtheory]
    exact Swap.swap_theory xr zr (Bag.canon_Nm xr zr D hd)
      (fun _ hg => Swap.Nm_theory xr zr D hd hg) (Swap.Nm_idem xr zr D hd)
      (fun g hg => hβ g (hTh g hg)) f
      (by simpa [rtheory] using hf) args hargs

omit hd in
/-- A destructor is opaque to xor: xor's two symbols are constructors. -/
theorem Swap.opaque_of_destructor (hxd : Sig.isDestructor xr = false)
    (hzd : Sig.isDestructor zr = false) {f : Sig.FunSym} (hf : Sig.isDestructor f = true) :
    (rtheory xr zr).isOpaque f = true := by
  cases h : (rtheory xr zr).isOpaque f with
  | true => rfl
  | false =>
      have : f = xr ∨ f = zr := by
        have h' : (!(rtheory xr zr).isOpaque f) = true := by rw [h]; rfl
        simpa [rtheory] using h'
      rcases this with rfl | rfl
      · rw [hxd] at hf; cases hf
      · rw [hzd] at hf; cases hf

/-- **The frontend's carrier for a model over xor reads its destructor equations, and its only
equations at constructors are xor's** (`GTheory.DestructorNormal`): the destructor layer reads the
equations (`GTheory.dest_withDestructors`; xor is opaque at every destructor), and xor meets the
swap's law (`Swap.swapLaw`). -/
theorem Swap.destructorNormal (hxd : Sig.isDestructor xr = false)
    (hzd : Sig.isDestructor zr = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory xr zr) D
      (rtheory_composable xr zr) hd)).DestructorNormal D :=
  GTheory.destructorNormal_withDestructors _ D _ hd
    (fun _ hf => Swap.opaque_of_destructor xr zr hxd hzd hf)
    ⟨_, _, Swap.swapLaw xr zr D hd hxd hzd hDd⟩

/-- **The frontend's carrier for a model over xor with ground equations** (the layer of its
destructor equations `D` and its ground equations `G` over xor, as for `builtins: xor, signing`)
reads its destructor equations, and its only equations at constructors are its ground ones and
xor's (`GTheory.swapLaw_addGround`, with xor's law at the layer, `Swap.swap_theory`). -/
theorem Swap.destructorNormal_addGround (hxd : Sig.isDestructor xr = false)
    (hzd : Sig.isDestructor zr = false)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hdE : (D.addGround G hnd).DisjointFrom (rtheory xr zr))
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory xr zr) (D.addGround G hnd)
      (rtheory_composable xr zr) hdE)).DestructorNormal D :=
  have hTh : ∀ g, (!(rtheory xr zr).isOpaque g) = true → (g = xr ∨ g = zr) := fun g hg => by
    simpa [rtheory] using hg
  have hTh' : ∀ g, (g = xr ∨ g = zr) → (!(rtheory xr zr).isOpaque g) = true := by
    rintro g (rfl | rfl) <;> simp [rtheory]
  have h := GTheory.swapLaw_addGround (rtheory xr zr) D G hnd (rtheory_composable xr zr) hdE
    hDd hshape (fun _ hf => Swap.opaque_of_destructor xr zr hxd hzd hf)
    (fun f hf β hβ args hargs =>
      Swap.swap_theory xr zr (Bag.canon_Nm xr zr _ hdE) (fun _ hg => Swap.Nm_theory xr zr _ hdE hg)
        (Swap.Nm_idem xr zr _ hdE) (fun g hg => hβ g (hTh' g hg)) f (hTh f hf) args hargs)
  ⟨h.1, _, _, h.2⟩

end Tamalean.Metatheory.Theories.Xor
