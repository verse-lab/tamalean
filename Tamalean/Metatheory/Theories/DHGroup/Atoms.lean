module

import Tamalean.Metatheory.Theories.DHGroup.Composable
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theories.DHGroup.NormalizeSpec
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# DH-layer atoms: normalization rearranges and cancels them, never invents one

A term over a signature with a builtin theory has a **layer**: the part reachable from the
root through the theory's own symbols.  For Tamarin's `diffie-hellman` that layer is made of
`exp`, `mult`, `inv`, `one` and `DH-neutral`; everything it bottoms out in (fresh names,
public constants, and applications of *foreign* symbols such as `sign`, `pk`, `format`) is a
**layer atom**.  `exp('g', mult(~x, inv(~y)))` has the three layer atoms `'g'`, `~x`, `~y`;
`exp(pk(~k), ~x)` has `pk(~k)` and `~x` — but not `~k`, which sits *inside* an atom.

The layer-atom law (`top_layerAtomsClosed`) is the statement a secrecy argument needs from the
theory:

    at a DH symbol f, every layer atom of  top f args  is a layer atom of some argument.

Normalization rearranges the atoms (AC), and cancels them (`x · x⁻¹ = 1`,
`exp(exp(g, x), inv(x)) = g`), but never manufactures one.  It strengthens the composability
obligation `Composable.alien_subterm` — "every foreign-headed subterm of the result is a
*subterm* of an argument" — to "every layer atom of the result is a *layer atom* of an
argument": the atom keeps its **position** (it stays reachable through theory symbols only),
not merely its presence.  That is the difference between "`~k` occurs in an argument" (true of
`pk(~k)`) and "`~k` is exposed in an argument" (false of `pk(~k)`).  The strengthening implies
the old law (`LayerAtomsClosed.alien_subterm`, re-deriving `rtheory_alien_subterm` below).

The generic layer-atom machinery (`layerAtoms`, `LayerAtomsClosed`, the normalized form
`LayerAtomsClosed.norm_func`, the alien-subterm consequence, and the lift through a destructor
layer `destrTop_layerAtomsClosed`) is in `Tamalean.Engine.Theory.LayerAtoms`.  This file proves the law
for the DH group: the layer is `dhLayer S = !opaqueGate S`, and the law follows from the
normalizer's structure — a Lankford normal form `genc P Q` is a `mult`/`inv` comb over the
bag's atoms (`atoms_genc`), those atoms are layer-reachable in the arguments
(`atoms_of_gflat`), and the exponent layer only ever returns its base, its exponent, or an
`exp` node over them (`atoms_expTop`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine
open Tamalean.Engine.Theories.Xor (encode)

variable {TSig : GTermSignature}

/-! ## The DH group -/

variable (S : Symbols TSig)

/-- **The DH layer**: the five DH symbols — exactly the heads at which the normalizer is not
argument-wise (`opaqueGate` is the complement). -/
def dhLayer (f : TSig.FunSym) : Bool := !opaqueGate S f

/-- **The DH-layer atoms** of a term. -/
abbrev dhAtoms : GTerm TSig → List (GTerm TSig) := layerAtoms (dhLayer S)

theorem dhLayer_iff {f : TSig.FunSym} :
    dhLayer S f = true ↔ f = S.exp ∨ f = S.mult ∨ f = S.inv ∨ f = S.one ∨ f = S.neutral := by
  by_cases h1 : f = S.exp <;> by_cases h2 : f = S.mult <;> by_cases h3 : f = S.inv <;>
    by_cases h4 : f = S.one <;> by_cases h5 : f = S.neutral <;>
    simp [dhLayer, opaqueGate, h1, h2, h3, h4, h5]

theorem dhLayer_exp : dhLayer S S.exp = true := (dhLayer_iff S).mpr (Or.inl rfl)
theorem dhLayer_mult : dhLayer S S.mult = true := (dhLayer_iff S).mpr (Or.inr (Or.inl rfl))
theorem dhLayer_inv : dhLayer S S.inv = true :=
  (dhLayer_iff S).mpr (Or.inr (Or.inr (Or.inl rfl)))
theorem dhLayer_one : dhLayer S S.one = true :=
  (dhLayer_iff S).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
theorem dhLayer_neutral : dhLayer S S.neutral = true :=
  (dhLayer_iff S).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- The unit has no atoms. -/
@[simp] theorem dhAtoms_one : dhAtoms S (.func S.one []) = [] := by
  rw [dhAtoms, layerAtoms_func_in (dhLayer_one S)]; rfl

/-- `DH-neutral` has no atoms. -/
@[simp] theorem dhAtoms_neutral : dhAtoms S (.func S.neutral []) = [] := by
  rw [dhAtoms, layerAtoms_func_in (dhLayer_neutral S)]; rfl

/-! ### The group layer -/

/-- The atoms of a `mult`-comb are the atoms of its base and elements. -/
theorem atoms_rebuild : ∀ (es : List (GTerm TSig)) (base u : GTerm TSig),
    u ∈ dhAtoms S (rebuild S.mult base es) →
      u ∈ dhAtoms S base ∨ ∃ e ∈ es, u ∈ dhAtoms S e
  | [], base, u, h => Or.inl (by simpa using h)
  | e :: es, base, u, h => by
      rw [rebuild_cons] at h
      rcases atoms_rebuild es _ u h with h' | ⟨e', he', hu⟩
      · obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in (dhLayer_mult S)).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr ⟨a, by simp, hu⟩
      · exact Or.inr ⟨e', by simp [he'], hu⟩

/-- The atoms of an encoding are the atoms of its elements. -/
theorem atoms_encode (l : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ dhAtoms S (encode S.mult S.one l)) : ∃ e ∈ l, u ∈ dhAtoms S e := by
  match l with
  | [] =>
      simp only [encode, Xor.zeroT] at h
      rw [dhAtoms_one] at h
      simp at h
  | c :: cs =>
      simp only [encode] at h
      rcases atoms_rebuild S cs c u h with h' | ⟨e, he, hu⟩
      · exact ⟨c, by simp, h'⟩
      · exact ⟨e, by simp [he], hu⟩

/-- **The atoms of a Lankford normal form are atoms of the bag's elements**: through the
numerator comb, and through `inv` of the denominator comb. -/
theorem atoms_genc (P Q : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ dhAtoms S (genc S.mult S.inv S.one P Q)) :
    ∃ v, InBag v (P, Q) ∧ u ∈ dhAtoms S v := by
  rw [genc_def] at h
  obtain ⟨e, he, hu⟩ := atoms_encode S _ u h
  match Q, he with
  | [], he => exact ⟨e, Or.inl (by simpa using he), hu⟩
  | q :: qs, he =>
      rw [gList_cons] at he
      rcases sortedInsert_mem he with rfl | he'
      · obtain ⟨a, ha, hu'⟩ := (mem_layerAtoms_func_in (dhLayer_inv S)).mp hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        obtain ⟨e', he', hue'⟩ := atoms_encode S _ u hu'
        exact ⟨e', Or.inr he', hue'⟩
      · exact ⟨e, Or.inl he', hu⟩

/-- …and of the normal form of a signed bag: cancellation only removes atoms. -/
theorem atoms_gNF (X : SBag TSig) (u : GTerm TSig)
    (h : u ∈ dhAtoms S (gNF S.mult S.inv S.one X)) : ∃ v, InBag v X ∧ u ∈ dhAtoms S v := by
  rw [gNF_def] at h
  obtain ⟨v, hv, hu⟩ := atoms_genc S _ _ u h
  exact ⟨v, mem_nfPair hv, hu⟩

/-- **The signed atoms of a term keep their layer position**: a layer atom of a signed atom
of `t` is a layer atom of `t` (the path to a signed atom runs through `mult` and `inv`). -/
theorem atoms_of_gflat : ∀ (t v u : GTerm TSig), InBag v (gflat S.mult S.inv S.one t) →
    u ∈ dhAtoms S v → u ∈ dhAtoms S t := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro v u hv hu
      rw [gflat_mult] at hv
      refine (mem_layerAtoms_func_in (dhLayer_mult S)).mpr ?_
      rcases inBag_gadd hv with h | h
      · exact ⟨a, by simp, iha v u h hu⟩
      · exact ⟨b, by simp, ihb v u h hu⟩
  | neg a iha =>
      intro v u hv hu
      rw [gflat_inv] at hv
      refine (mem_layerAtoms_func_in (dhLayer_inv S)).mpr ?_
      exact ⟨a, by simp, iha v u hv.symm hu⟩
  | unit => intro v u hv; rw [gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v u hv hu
      rw [gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv] at hu; exact hu
      · simp at hv

/-- The group product never invents an atom. -/
theorem atoms_gmul {a b u : GTerm TSig} (h : u ∈ dhAtoms S (gmul S.mult S.inv S.one a b)) :
    u ∈ dhAtoms S a ∨ u ∈ dhAtoms S b := by
  unfold gmul at h
  obtain ⟨v, hv, hu⟩ := atoms_gNF S _ u h
  rcases inBag_gadd hv with hv | hv
  · exact Or.inl (atoms_of_gflat S a v u hv hu)
  · exact Or.inr (atoms_of_gflat S b v u hv hu)

/-- The group inverse never invents an atom. -/
theorem atoms_ginv {a u : GTerm TSig} (h : u ∈ dhAtoms S (ginv S.mult S.inv S.one a)) :
    u ∈ dhAtoms S a := by
  unfold ginv at h
  obtain ⟨v, hv, hu⟩ := atoms_gNF S _ u h
  exact atoms_of_gflat S a v u hv.symm hu

/-! ### The exponent layer -/

/-- **The exponent layer never invents an atom**: it returns its base (`exp(b, one) = b`, and
`exp(exp(b', e'), e) = b'` when the exponents cancel), `DH-neutral`, or an `exp` node over the
base (or the base's base) and a product of exponents. -/
theorem atoms_expTop {b e u : GTerm TSig}
    (h : u ∈ dhAtoms S (DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)) :
    u ∈ dhAtoms S b ∨ u ∈ dhAtoms S e := by
  by_cases he : e = .func S.one []
  · subst he; rw [DHMonoid.expTop_one] at h; exact Or.inl h
  by_cases hb : b = .func S.neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he, dhAtoms_neutral] at h; simp at h
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    have hlift : ∀ w, (w ∈ dhAtoms S b' ∨ w ∈ dhAtoms S e') →
        w ∈ dhAtoms S (.func S.exp [b', e']) := by
      intro w hw
      refine (mem_layerAtoms_func_in (dhLayer_exp S)).mpr ?_
      rcases hw with hw | hw
      · exact ⟨b', by simp, hw⟩
      · exact ⟨e', by simp, hw⟩
    rw [DHMonoid.expTop_exp he] at h
    split at h
    · exact Or.inl (hlift u (Or.inl h))
    · obtain ⟨x, hx, hu⟩ := (mem_layerAtoms_func_in (dhLayer_exp S)).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (hlift u (Or.inl hu))
      · rcases atoms_gmul S hu with h' | h'
        · exact Or.inl (hlift u (Or.inr h'))
        · exact Or.inr h'
  · rw [DHMonoid.expTop_other he hb hna] at h
    obtain ⟨x, hx, hu⟩ := (mem_layerAtoms_func_in (dhLayer_exp S)).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu

/-! ### The law -/

/-- **THE KEY LEMMA: the DH normalizer never invents a DH-layer atom.**  At a DH symbol `f`,
every DH-layer atom of `top S f args` is a DH-layer atom of some argument.  No hypothesis on
the arguments: `top` rearranges and cancels the atoms it is given, whatever they are. -/
theorem top_layerAtomsClosed : LayerAtomsClosed (dhLayer S) (top S) := by
  intro f hf args u hu
  by_cases h₂ : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf₂, hl⟩ := h₂
    match args, hl with
    | [a, b], _ =>
        rcases hf₂ with rfl | rfl
        · rw [top_mult] at hu
          rcases atoms_gmul S hu with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
        · rw [top_exp] at hu
          rcases atoms_expTop S hu with h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
  · by_cases h₁ : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₁
      match args, hl with
      | [a], _ =>
          rw [top_inv] at hu
          exact ⟨a, by simp, atoms_ginv S hu⟩
    · rw [top_id S f args h₂ h₁] at hu
      exact (mem_layerAtoms_func_in hf).mp hu

/-- The key lemma, for the normalizer: a DH-layer atom of `dhgNorm (f args)` at a DH symbol is
a DH-layer atom of the normal form of some argument. -/
theorem dhgNorm_atoms_func {f : TSig.FunSym} (hf : dhLayer S f = true)
    (args : List (GTerm TSig)) {u : GTerm TSig}
    (hu : u ∈ dhAtoms S (dhgNorm S (.func f args))) :
    ∃ a ∈ args, u ∈ dhAtoms S (dhgNorm S a) :=
  (top_layerAtomsClosed S).norm_func hf args hu

/-- …and with normalized arguments, literally a DH-layer atom of an argument. -/
theorem dhgNorm_atoms_func_of_normal {f : TSig.FunSym} (hf : dhLayer S f = true)
    {args : List (GTerm TSig)} (hargs : ∀ a ∈ args, dhgNorm S a = a) {u : GTerm TSig}
    (hu : u ∈ dhAtoms S (dhgNorm S (.func f args))) : ∃ a ∈ args, u ∈ dhAtoms S a := by
  obtain ⟨a, ha, hua⟩ := dhgNorm_atoms_func S hf args hu
  exact ⟨a, ha, by rwa [hargs a ha] at hua⟩

/-- **An alien-headed DH normal form is a DH-layer atom of an argument** — the prior
`top_alien` ("a subterm of an argument"), with the position kept. -/
theorem top_alien_atom {f : TSig.FunSym} (hf : dhLayer S f = true) {args : List (GTerm TSig)}
    {g : TSig.FunSym} {bs : List (GTerm TSig)} (hg : dhLayer S g = false)
    (h : top S f args = .func g bs) : ∃ a ∈ args, GTerm.func g bs ∈ dhAtoms S a := by
  refine top_layerAtomsClosed S f hf args _ ?_
  show GTerm.func g bs ∈ layerAtoms (dhLayer S) (top S f args)
  rw [h, layerAtoms_func_out hg]
  exact List.mem_singleton_self _

/-- The certificate's `rtheory` reads the same: its gate is the DH layer's complement. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  top_layerAtomsClosed S

/-- **Sanity: the layer-atom law re-derives the composability obligation**
`Composable.alien_subterm` of `rtheory_composable`, so it is a strengthening of it. -/
theorem rtheory_alien_subterm_of_layer :
    ∀ f, (rtheory S).isOpaque f = false → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
      u.IsSubterm ((rtheory S).top f args) →
      (∀ g bs, u = .func g bs → (rtheory S).isOpaque g = true) →
      ∃ a ∈ args, u.IsSubterm a := by
  intro f hf args u hsub hu
  exact (rtheory_layerAtomsClosed S).alien_subterm f (by simp [hf]) args u hsub
    (fun g bs h => by simp [hu g bs h])

end Tamalean.Metatheory.Theories.DHGroup
