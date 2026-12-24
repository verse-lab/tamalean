module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theory.LayerAtomsSound
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theory.SortedInsertSound

/-!
# The module's layer atoms: normalization rearranges and cancels them, never invents one

The layer of the module is its eight symbols, the heads at which its normalizer is not
argument-wise (`modLayer S = !opaqueGate S`).  The layer-atom law (`top_layerAtomsClosed`):

    at one of the eight symbols f, every layer atom of  top f args  is a layer atom of some argument.

It is the one law of the carrier that the exposure analysis reads
(`Exposure.graphSource_extendsOn_theoryOpen`): with it, the source of a fresh name applies to a
model over the module.  It strengthens the alien-head law of `RTheory.lean`
(`top_alien_subterm`) from "a subterm of an argument" to "a layer atom of an argument": the atom
keeps its position under the eight symbols.

The proof follows the normalizer's parts, each of which returns atoms of its inputs only:

* the additive group (`gmul`, `ginv` at `add`, `neg`, `zero`): a group normal form is a comb over
  the signed bag's elements, which are layer atoms' carriers of the arguments
  (`atoms_gNF`, `atoms_of_gflat`), stated for any binary, unary and nullary layer symbols;
* the ring's product (`rmul`): every monomial of the product is the product of a monomial of each
  factor (`atoms_mulN`, `atoms_rmul`);
* exponentiation over the ring (`DHRing.expTop`): its base, its exponent, `DH_neutral`, or an
  `exp` node over the base's base and a product of exponents (`atoms_dhrExpTop`);
* the product of group elements (`gmultTop`) and the scalar action (`expTop`): a sorted comb of
  factors, each over the base of an argument's factor with a sum (or a power) of the arguments'
  exponents (`atoms_ins`, `atoms_gmultTop`, `atoms_expTop`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv)
open Tamalean.Metatheory.Theories.DHGroup (InBag)
open Tamalean.Engine.Theories.ExpRing (rmul)

variable {TSig : GTermSignature}

/-! ## Combs and signed bags, over any layer -/

section Generic

variable {inT : TSig.FunSym → Bool}

/-- The layer atoms of a rebuilt spine of a layer symbol are those of its base and elements. -/
theorem atoms_rebuild {op : TSig.FunSym} (hop : inT op = true) :
    ∀ (es : List (GTerm TSig)) (base u : GTerm TSig),
      u ∈ layerAtoms inT (Spine.rebuild op base es) →
        u ∈ layerAtoms inT base ∨ ∃ e ∈ es, u ∈ layerAtoms inT e
  | [], base, u, h => Or.inl (by simpa using h)
  | e :: es, base, u, h => by
      rw [Spine.rebuild_cons] at h
      rcases atoms_rebuild hop es _ u h with h' | ⟨e', he', hu⟩
      · obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in hop).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr ⟨a, by simp, hu⟩
      · exact Or.inr ⟨e', by simp [he'], hu⟩

/-- The layer atoms of a comb of layer symbols are those of its elements. -/
theorem atoms_encode {op unit : TSig.FunSym} (hop : inT op = true) (hunit : inT unit = true)
    (l : List (GTerm TSig)) (u : GTerm TSig) (h : u ∈ layerAtoms inT (encode op unit l)) :
    ∃ e ∈ l, u ∈ layerAtoms inT e := by
  match l with
  | [] =>
      simp only [encode, Xor.zeroT] at h
      rw [layerAtoms_func_in hunit] at h
      simp at h
  | c :: cs =>
      simp only [encode] at h
      rcases atoms_rebuild hop cs c u h with h' | ⟨e, he, hu⟩
      · exact ⟨c, by simp, h'⟩
      · exact ⟨e, by simp [he], hu⟩

/-- A layer atom of an element of the flattened comb of a layer symbol is one of the comb. -/
theorem atoms_of_xflat {op unit : TSig.FunSym} (hop : inT op = true) :
    ∀ (t v u : GTerm TSig), v ∈ xflat op unit t → u ∈ layerAtoms inT v → u ∈ layerAtoms inT t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro v u hv hu; simp only [xflat, List.mem_singleton] at hv; subst hv; exact hu
  | const c => intro v u hv hu; simp only [xflat, List.mem_singleton] at hv; subst hv; exact hu
  | func f args ih =>
      intro v u hv hu
      match args, ih with
      | [], _ =>
          by_cases hf : f = unit
          · simp [xflat, hf] at hv
          · simp only [xflat, hf, ite_false, List.mem_singleton] at hv; subst hv; exact hu
      | [a], _ => simp only [xflat, List.mem_singleton] at hv; subst hv; exact hu
      | [a, b], ih =>
          by_cases hf : f = op
          · subst hf
            simp only [xflat, ite_true, List.mem_append] at hv
            refine (mem_layerAtoms_func_in hop).mpr ?_
            rcases hv with hv | hv
            · exact ⟨a, by simp, ih a (by simp) v u hv hu⟩
            · exact ⟨b, by simp, ih b (by simp) v u hv hu⟩
          · simp only [xflat, hf, ite_false, List.mem_singleton] at hv; subst hv; exact hu
      | _ :: _ :: _ :: _, _ => simp only [xflat, List.mem_singleton] at hv; subst hv; exact hu

variable {mult inv one : TSig.FunSym}

/-- The layer atoms of a group normal form `genc P Q` are those of the bag's elements. -/
theorem atoms_genc (hm : inT mult = true) (hi : inT inv = true) (ho : inT one = true)
    (P Q : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ layerAtoms inT (DHGroup.genc mult inv one P Q)) :
    ∃ v, InBag v (P, Q) ∧ u ∈ layerAtoms inT v := by
  rw [DHGroup.genc_def] at h
  obtain ⟨e, he, hu⟩ := atoms_encode hm ho _ u h
  match Q, he with
  | [], he => exact ⟨e, Or.inl (by simpa using he), hu⟩
  | q :: qs, he =>
      rw [DHGroup.gList_cons] at he
      rcases sortedInsert_mem he with rfl | he'
      · obtain ⟨a, ha, hu'⟩ := (mem_layerAtoms_func_in hi).mp hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        obtain ⟨e', he', hue'⟩ := atoms_encode hm ho _ u hu'
        exact ⟨e', Or.inr he', hue'⟩
      · exact ⟨e, Or.inl he', hu⟩

/-- …and of the normal form of a signed bag: cancellation only removes elements. -/
theorem atoms_gNF (hm : inT mult = true) (hi : inT inv = true) (ho : inT one = true)
    (X : SBag TSig) (u : GTerm TSig) (h : u ∈ layerAtoms inT (gNF mult inv one X)) :
    ∃ v, InBag v X ∧ u ∈ layerAtoms inT v := by
  rw [DHGroup.gNF_def] at h
  obtain ⟨v, hv, hu⟩ := atoms_genc hm hi ho _ _ u h
  exact ⟨v, DHGroup.mem_nfPair hv, hu⟩

/-- A layer atom of an element of a term's signed bag is a layer atom of the term. -/
theorem atoms_of_gflat (hm : inT mult = true) (hi : inT inv = true) :
    ∀ (t v u : GTerm TSig), InBag v (gflat mult inv one t) →
      u ∈ layerAtoms inT v → u ∈ layerAtoms inT t := by
  intro t
  induction t using DHGroup.gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      intro v u hv hu
      rw [DHGroup.gflat_mult] at hv
      refine (mem_layerAtoms_func_in hm).mpr ?_
      rcases DHGroup.inBag_gadd hv with h | h
      · exact ⟨a, by simp, iha v u h hu⟩
      · exact ⟨b, by simp, ihb v u h hu⟩
  | neg a iha =>
      intro v u hv hu
      rw [DHGroup.gflat_inv] at hv
      refine (mem_layerAtoms_func_in hi).mpr ?_
      exact ⟨a, by simp, iha v u hv.symm hu⟩
  | unit => intro v u hv; rw [DHGroup.gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v u hv hu
      rw [DHGroup.gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv] at hu; exact hu
      · simp at hv

/-- The group product never invents a layer atom. -/
theorem atoms_gmul (hm : inT mult = true) (hi : inT inv = true) (ho : inT one = true)
    {a b u : GTerm TSig} (h : u ∈ layerAtoms inT (gmul mult inv one a b)) :
    u ∈ layerAtoms inT a ∨ u ∈ layerAtoms inT b := by
  unfold gmul at h
  obtain ⟨v, hv, hu⟩ := atoms_gNF hm hi ho _ u h
  rcases DHGroup.inBag_gadd hv with hv | hv
  · exact Or.inl (atoms_of_gflat hm hi a v u hv hu)
  · exact Or.inr (atoms_of_gflat hm hi b v u hv hu)

/-- The group inverse never invents a layer atom. -/
theorem atoms_ginv (hm : inT mult = true) (hi : inT inv = true) (ho : inT one = true)
    {a u : GTerm TSig} (h : u ∈ layerAtoms inT (ginv mult inv one a)) :
    u ∈ layerAtoms inT a := by
  unfold ginv at h
  obtain ⟨v, hv, hu⟩ := atoms_gNF hm hi ho _ u h
  exact atoms_of_gflat hm hi a v u hv.symm hu

end Generic

/-! ## The module's layer -/

variable (S : Symbols TSig)

/-- **The module's layer**: its eight symbols, the heads at which the normalizer is not
argument-wise. -/
def modLayer (f : TSig.FunSym) : Bool := !opaqueGate S f

/-- The module's layer atoms of a term. -/
abbrev modAtoms : GTerm TSig → List (GTerm TSig) := layerAtoms (modLayer S)

variable {S}

private theorem in_add : modLayer S S.add = true := by simp [modLayer, opaqueGate]
private theorem in_neg : modLayer S S.neg = true := by simp [modLayer, opaqueGate]
private theorem in_zero : modLayer S S.zero = true := by simp [modLayer, opaqueGate]
private theorem in_mult : modLayer S S.mult = true := by simp [modLayer, opaqueGate]
private theorem in_one : modLayer S S.one = true := by simp [modLayer, opaqueGate]
private theorem in_exp : modLayer S S.exp = true := by simp [modLayer, opaqueGate]
private theorem in_neutral : modLayer S S.neutral = true := by simp [modLayer, opaqueGate]
private theorem in_gmult : modLayer S S.gmult = true := by simp [modLayer, opaqueGate]

/-- A nullary layer symbol has no layer atoms. -/
private theorem atoms_nil {f : TSig.FunSym} (hf : modLayer S f = true) :
    modAtoms S (.func f []) = [] := by
  rw [modAtoms, layerAtoms_func_in hf]; rfl

/-- The layer atoms of `exp(b, p)` are those of `b` and of `p`. -/
private theorem mem_atoms_exp {b p u : GTerm TSig} :
    u ∈ modAtoms S (.func S.exp [b, p]) ↔ u ∈ modAtoms S b ∨ u ∈ modAtoms S p := by
  rw [modAtoms, mem_layerAtoms_func_in in_exp]
  simp

/-! ### The ring -/

/-- A product of two monomials has the layer atoms of the two. -/
theorem atoms_mulN {a b u : GTerm TSig}
    (h : u ∈ modAtoms S (DHMonoid.mulN S.mult S.one a b)) :
    u ∈ modAtoms S a ∨ u ∈ modAtoms S b := by
  obtain ⟨e, he, hu⟩ := atoms_encode in_mult in_one _ u h
  rcases mem_insertAll.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact Or.inl (atoms_of_xflat in_mult a e u he hu)
    · exact Or.inr (atoms_of_xflat in_mult b e u he hu)
  · simp at he

/-- **The ring's product never invents a layer atom**: each monomial of the product is the product
of a monomial of each factor. -/
theorem atoms_rmul {a b u : GTerm TSig} (h : u ∈ modAtoms S (rmul S.toRing a b)) :
    u ∈ modAtoms S a ∨ u ∈ modAtoms S b := by
  obtain ⟨v, hv, hu⟩ := atoms_gNF in_add in_neg in_zero _ u h
  have key : ∀ {P Q : List (GTerm TSig)}, (∀ m ∈ P, InBag m (gflat S.add S.neg S.zero a)) →
      (∀ k ∈ Q, InBag k (gflat S.add S.neg S.zero b)) → v ∈ ExpRing.pairs S.mult S.one P Q →
      u ∈ modAtoms S a ∨ u ∈ modAtoms S b := by
    intro P Q hP hQ hv'
    obtain ⟨m, hm, k, hk, rfl⟩ := ExpRing.mem_pairs (S := S.toRing) hv'
    rcases atoms_mulN hu with h' | h'
    · exact Or.inl (atoms_of_gflat in_add in_neg a m u (hP m hm) h')
    · exact Or.inr (atoms_of_gflat in_add in_neg b k u (hQ k hk) h')
  rcases hv with hv | hv <;> rcases List.mem_append.mp hv with h' | h'
  · exact key (fun m hm => Or.inl hm) (fun k hk => Or.inl hk) h'
  · exact key (fun m hm => Or.inr hm) (fun k hk => Or.inr hk) h'
  · exact key (fun m hm => Or.inl hm) (fun k hk => Or.inr hk) h'
  · exact key (fun m hm => Or.inr hm) (fun k hk => Or.inl hk) h'

/-! ### Exponentiation over the ring -/

/-- **Exponentiation over the ring never invents a layer atom**: it returns its base,
`DH_neutral`, or an `exp` node over the base (or the base's base) and a product of exponents. -/
theorem atoms_dhrExpTop {b e u : GTerm TSig}
    (h : u ∈ modAtoms S (DHRing.expTop S.toDHRing b e)) :
    u ∈ modAtoms S b ∨ u ∈ modAtoms S e := by
  by_cases h0 : e = .func S.zero []
  · rw [h0, DHRing.expTop_zero, atoms_nil in_neutral] at h; simp at h
  rw [DHRing.expTop_of_ne S.toDHRing h0] at h
  by_cases he : e = .func S.one []
  · subst he; rw [DHMonoid.expTop_one] at h; exact Or.inl h
  by_cases hb : b = .func S.neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he, atoms_nil in_neutral] at h; simp at h
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [DHMonoid.expTop_exp he] at h
    split at h
    · exact Or.inl (mem_atoms_exp.mpr (Or.inl h))
    · rcases mem_atoms_exp.mp h with h | h
      · exact Or.inl (mem_atoms_exp.mpr (Or.inl h))
      · rcases atoms_rmul h with h | h
        · exact Or.inl (mem_atoms_exp.mpr (Or.inr h))
        · exact Or.inr h
  · rw [DHMonoid.expTop_other he hb hna] at h
    exact mem_atoms_exp.mp h

/-! ### Factors and the product of group elements -/

private theorem atoms_fbase {t u : GTerm TSig} (h : u ∈ modAtoms S (fbase S.exp t)) :
    u ∈ modAtoms S t := by
  by_cases ht : Spine.IsApp S.exp t
  · obtain ⟨b, p, rfl⟩ := ht; rw [fbase_exp] at h; exact mem_atoms_exp.mpr (Or.inl h)
  · rwa [fbase_of_not ht] at h

private theorem atoms_fexp {t u : GTerm TSig} (h : u ∈ modAtoms S (fexp S.exp S.one t)) :
    u ∈ modAtoms S t := by
  by_cases ht : Spine.IsApp S.exp t
  · obtain ⟨b, p, rfl⟩ := ht; rw [fexp_exp] at h; exact mem_atoms_exp.mpr (Or.inr h)
  · rw [fexp_of_not ht, atoms_nil in_one] at h; simp at h

private theorem atoms_mkF {b p u : GTerm TSig} (h : u ∈ modAtoms S (mkF S.exp S.one b p)) :
    u ∈ modAtoms S b ∨ u ∈ modAtoms S p := by
  unfold mkF at h
  split at h
  · exact Or.inl h
  · exact mem_atoms_exp.mp h

/-- Inserting a factor gives factors with the layer atoms of the factor or of the list only. -/
private theorem atoms_ins {f u : GTerm TSig} : ∀ {L : List (GTerm TSig)} {v : GTerm TSig},
    v ∈ ins S f L → u ∈ modAtoms S v → u ∈ modAtoms S f ∨ ∃ w ∈ L, u ∈ modAtoms S w
  | [], v, hv, hu => by
      rw [ins, List.mem_singleton] at hv; subst hv; exact Or.inl hu
  | g :: gs, v, hv, hu => by
      by_cases hb : fbase S.exp f = fbase S.exp g
      · simp only [ins, ite_eq_left hb] at hv
        split at hv
        · exact Or.inr ⟨v, List.mem_cons_of_mem g hv, hu⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · rcases atoms_mkF hu with h | h
          · exact Or.inr ⟨g, by simp, atoms_fbase h⟩
          · rcases atoms_gmul in_add in_neg in_zero h with h | h
            · exact Or.inl (atoms_fexp h)
            · exact Or.inr ⟨g, by simp, atoms_fexp h⟩
        · exact Or.inr ⟨v, List.mem_cons_of_mem g hv, hu⟩
      · simp only [ins, ite_eq_right hb] at hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inr ⟨_, by simp, hu⟩
        · rcases atoms_ins hv hu with h | ⟨w, hw, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨w, List.mem_cons_of_mem g hw, h⟩

private theorem atoms_foldr {u : GTerm TSig} (L : List (GTerm TSig)) :
    ∀ {M : List (GTerm TSig)} {v : GTerm TSig}, v ∈ M.foldr (ins S) L → u ∈ modAtoms S v →
      (∃ w ∈ L, u ∈ modAtoms S w) ∨ ∃ w ∈ M, u ∈ modAtoms S w
  | [], v, hv, hu => Or.inl ⟨v, hv, hu⟩
  | m :: ms, v, hv, hu => by
      rw [List.foldr_cons] at hv
      rcases atoms_ins hv hu with h | ⟨w, hw, h⟩
      · exact Or.inr ⟨m, by simp, h⟩
      · rcases atoms_foldr L hw h with h' | ⟨w', hw', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨w', List.mem_cons_of_mem m hw', h'⟩

/-- The layer atoms of a sorted comb of factors are those of the factors. -/
private theorem atoms_comb {L : List (GTerm TSig)} {u : GTerm TSig}
    (h : u ∈ modAtoms S (encode S.gmult S.neutral (insertAll L []))) :
    ∃ e ∈ L, u ∈ modAtoms S e := by
  obtain ⟨e, he, hu⟩ := atoms_encode in_gmult in_neutral _ u h
  rcases mem_insertAll.mp he with he | he
  · exact ⟨e, he, hu⟩
  · simp at he

/-- **The product of group elements never invents a layer atom.** -/
theorem atoms_gmultTop {a b u : GTerm TSig} (h : u ∈ modAtoms S (gmultTop S a b)) :
    u ∈ modAtoms S a ∨ u ∈ modAtoms S b := by
  obtain ⟨e, he, hue⟩ := atoms_comb h
  rcases atoms_foldr _ he hue with ⟨w, hw, h'⟩ | ⟨w, hw, h'⟩
  · exact Or.inl (atoms_of_xflat in_gmult a w u hw h')
  · exact Or.inr (atoms_of_xflat in_gmult b w u hw h')

/-- **The scalar action never invents a layer atom.** -/
theorem atoms_expTop {b e u : GTerm TSig} (h : u ∈ modAtoms S (expTop S b e)) :
    u ∈ modAtoms S b ∨ u ∈ modAtoms S e := by
  unfold expTop at h
  split at h
  · rw [atoms_nil in_neutral] at h; simp at h
  obtain ⟨v, hv, huv⟩ := atoms_comb h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
  rcases atoms_dhrExpTop huv with h' | h'
  · exact Or.inl (atoms_of_xflat in_gmult b c u hc h')
  · exact Or.inr h'

/-! ## The law -/

variable (S)

/-- **The module's layer-atom law**: at one of the eight symbols, every layer atom of
`top S f args` is a layer atom of some argument, whatever the arguments. -/
theorem top_layerAtomsClosed : LayerAtomsClosed (modLayer S) (top S) := by
  intro f hf args u hu
  by_cases h₁ : (f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h₁
    match args, hl with
    | [a, b], _ =>
        have key : u ∈ modAtoms S a ∨ u ∈ modAtoms S b →
            ∃ c ∈ [a, b], u ∈ layerAtoms (modLayer S) c := fun h =>
          h.elim (fun h => ⟨a, by simp, h⟩) (fun h => ⟨b, by simp, h⟩)
        rcases hf' with rfl | rfl | rfl | rfl
        · rw [top_add] at hu; exact key (atoms_gmul in_add in_neg in_zero hu)
        · rw [top_mult] at hu; exact key (atoms_rmul hu)
        · rw [top_exp] at hu; exact key (atoms_expTop hu)
        · rw [top_gmult] at hu; exact key (atoms_gmultTop hu)
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl with
    | [a], _ =>
        rw [top_neg] at hu
        exact ⟨a, by simp, atoms_ginv in_add in_neg in_zero hu⟩
  rw [top_id S f args h₁ h₂] at hu
  exact (mem_layerAtoms_func_in hf).mp hu

/-- **The law, as the exposure analysis reads it**, with the carrier's own gate. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  top_layerAtomsClosed S

end Tamalean.Metatheory.Theories.DHModule
