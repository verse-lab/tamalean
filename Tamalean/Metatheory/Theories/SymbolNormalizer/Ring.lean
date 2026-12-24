module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Laws
public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
public import Tamalean.Metatheory.Theories.ExpRing.Steps
import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Mathlib.Tactic.Ring
import Tamalean.Metatheory.ModuloE.EquationsSound

/-!
# A commutative ring's product, proved once

A table's entry `SymbolNorm.ring a n z o` at `f`: `f` is the product, with the unit `o`, of a
commutative ring whose sum is the table's abelian group at `a` (inverse `n`, unit `z`).  Normal
forms are the exponent ring's polynomial normal forms (`ExpRing.IsPoly`), whose proofs hold for any
constructor computing the ring's operations (`ExpRing.RingOps`), as the table's `top` does
(`ringOps`):

* products of normal forms are normal (`canon_ring`) and AC-normal (`ring_acCanon`);
* the product brings in no layer atom (`layerAtoms_ring`);
* the product equals its application, by the ring's equations (`eq_ring`);
* AC of `f` and the ring's equations have one normal form on both sides (`agree_ringAC`,
  `agree_ring`), by the polynomials normal forms denote (`ExpRing.den`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Engine.Theories.DHGroup (gflat gmul)
open Tamalean.Metatheory.Theories.DHGroup (InBag)
open Tamalean.Engine.Theories.ExpRing (rmul eqs)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly RingOps)
open GTermPattern (x y z)

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {E : Equations TSig}

/-- The ring's five symbols, for the exponent ring's proofs. -/
abbrev ringSyms {a n z f o : TSig.FunSym} (hd : [a, n, z, f, o].Nodup)
    (har : [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]) :
    Spec.Theories.DHModule.ExpRing.Symbols TSig :=
  ⟨a, n, z, f, o, hd, har⟩

section Ring

variable {f a n z o : TSig.FunSym} {hd : [a, n, z, f, o].Nodup}
  {har : [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]}

/-- `top` computes the ring's operations. -/
theorem ringOps (hf : P.lookup f = some (.ring a n z o))
    (ha : P.lookup a = some (.group n z none)) (hn : P.lookup n = some (.inverse a z))
    (hz : P.lookup z = some .kept) (ho : P.lookup o = some .kept) :
    RingOps (ringSyms hd har) P.top where
  add := top_group ha
  neg := top_inverse hn ha
  mult := top_ring hf
  zero := top_kept hz []
  one := top_kept ho []

variable (hR : RingOps (ringSyms hd har) P.top)
include hR

/-- Products of normal forms are normal. -/
theorem canon_ring {u v : GTerm TSig} (hu : Canon P.top u) (hv : Canon P.top v) :
    Canon P.top (P.top f [u, v]) := by
  rw [hR.mult]
  exact ExpRing.canon_of_isPoly hR
    (ExpRing.isPoly_rmul (ExpRing.isPoly_of_canon hR hu) (ExpRing.isPoly_of_canon hR hv))

/-- Normal forms are AC-canonical for `f`: one headed by `f` is a monomial, the comb of a sorted
list of atoms. -/
theorem ring_acCanon (t : GTerm TSig) (h : Canon P.top t) : AC.Canon (AC.acSpec₁ f) t := by
  have key : ∀ t, Canon P.top t → Sorted (xflat f o t) ∧ encode f o (xflat f o t) = t := by
    intro t ht
    rcases (ExpRing.isPoly_of_canon hR ht).mono_or_atom with ⟨L, hs, hL, rfl⟩ | hat
    · rw [ExpRing.xflat_encode_rAtoms (S := ringSyms hd har) hL]; exact ⟨hs, rfl⟩
    · rw [ACU.xflat_atom hat]; exact ⟨by simp [Sorted], rfl⟩
  exact (ACU.canon_ac (op := f) (u := o) (C := Canon P.top) (fun _ _ hc => canon_args hc)
    (fun t ht => (key t ht).1) (fun t ht => (key t ht).2) t h).1

/-- The product's denotation, on polynomial normal forms. -/
private theorem den_top {u v : GTerm TSig} (hu : IsPoly (ringSyms hd har) P.top u)
    (hv : IsPoly (ringSyms hd har) P.top v) :
    ExpRing.den (ringSyms hd har) (P.top f [u, v]) =
      ExpRing.den (ringSyms hd har) u * ExpRing.den (ringSyms hd har) v := by
  rw [hR.mult]; exact ExpRing.den_rmul hu hv

/-- **AC of the product has one normal form on both sides**, on normal values. -/
theorem agree_ringAC {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ (⟨f⟩ : AC.SpineDecl TSig).equations) (σ : TermValuation TSig)
    (hσ : ∀ w, Canon P.top (σ w)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  have hp : ∀ w, IsPoly (ringSyms hd har) P.top (σ w) :=
    fun w => ExpRing.isPoly_of_canon hR (hσ w)
  have hc : ∀ {u v}, IsPoly (ringSyms hd har) P.top u → IsPoly (ringSyms hd har) P.top v →
      IsPoly (ringSyms hd har) P.top (P.top f [u, v]) := fun hu hv => by
    rw [hR.mult]; exact ExpRing.isPoly_rmul hu hv
  simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, canon_norm_eq (hσ _)]
  · refine ExpRing.den_injective (hc (hc (hp _) (hp _)) (hp _)) (hc (hc (hp _) (hp _)) (hp _)) ?_
    rw [den_top hR (hc (hp _) (hp _)) (hp _), den_top hR (hc (hp _) (hp _)) (hp _),
      den_top hR (hp _) (hp _), den_top hR (hp _) (hp _)]
    ring
  · refine ExpRing.den_injective (hc (hp _) (hp _)) (hc (hp _) (hp _)) ?_
    rw [den_top hR (hp _) (hp _), den_top hR (hp _) (hp _)]
    ring

/-- **The ring's equations have one normal form on both sides**, on normal values. -/
theorem agree_ring {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ SymbolNorm.ringEquations f a o) (σ : TermValuation TSig)
    (hσ : ∀ w, Canon P.top (σ w)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  have hp : ∀ w, IsPoly (ringSyms hd har) P.top (σ w) :=
    fun w => ExpRing.isPoly_of_canon hR (hσ w)
  have hc : ∀ {u v}, IsPoly (ringSyms hd har) P.top u → IsPoly (ringSyms hd har) P.top v →
      IsPoly (ringSyms hd har) P.top (P.top f [u, v]) := fun hu hv => by
    rw [hR.mult]; exact ExpRing.isPoly_rmul hu hv
  have hs : ∀ {u v}, IsPoly (ringSyms hd har) P.top u → IsPoly (ringSyms hd har) P.top v →
      IsPoly (ringSyms hd har) P.top (P.top a [u, v]) := fun hu hv => by
    rw [hR.add]; exact ExpRing.isPoly_gmul hu hv
  have hsd : ∀ u v, ExpRing.den (ringSyms hd har) (P.top a [u, v]) =
      ExpRing.den (ringSyms hd har) u + ExpRing.den (ringSyms hd har) v := fun u v => by
    rw [hR.add]; exact ExpRing.den_gmul u v
  simp only [SymbolNorm.ringEquations, SymbolNorm.unitEquation, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, canon_norm_eq (hσ _), hR.one]
  · have h1 : IsPoly (ringSyms hd har) P.top (.func o []) := ExpRing.isPoly_one
    refine ExpRing.den_injective (hc (hp _) h1) (hp _) ?_
    rw [den_top hR (hp _) h1]
    erw [ExpRing.den_one (S := ringSyms hd har)]
    ring
  · refine ExpRing.den_injective (hc (hp _) (hs (hp _) (hp _)))
      (hs (hc (hp _) (hp _)) (hc (hp _) (hp _))) ?_
    rw [den_top hR (hp _) (hs (hp _) (hp _)), hsd, hsd, den_top hR (hp _) (hp _),
      den_top hR (hp _) (hp _)]
    ring

end Ring

/-- **The product equals its application**, by the ring's equations among `E`. -/
theorem eq_ring {f a n z o : TSig.FunSym} {hd : [a, n, z, f, o].Nodup}
    {har : [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]}
    (hf : P.lookup f = some (.ring a n z o)) (hE : eqs (ringSyms hd har) ⊆ E)
    (u v : GTerm TSig) : EquationalEq E (.func f [u, v]) (P.top f [u, v]) := by
  rw [top_ring hf]
  exact EquationalEq.mono hE (ExpRing.eq_rmul (ringSyms hd har) u v)

/-- **The product brings in no layer atom**: every monomial of the product is a product of a
monomial of each factor. -/
theorem layerAtoms_ring {inT : TSig.FunSym → Bool} {f a n z o : TSig.FunSym}
    (hf : P.lookup f = some (.ring a n z o)) (haT : inT a = true) (hnT : inT n = true)
    (hzT : inT z = true) (hfT : inT f = true) (hoT : inT o = true) {u v w : GTerm TSig}
    (h : w ∈ layerAtoms inT (P.top f [u, v])) :
    w ∈ layerAtoms inT u ∨ w ∈ layerAtoms inT v := by
  rw [top_ring hf] at h
  obtain ⟨m, hm, hw⟩ := layerAtoms_gNF haT hnT hzT _ w h
  have hmul : ∀ p q, w ∈ layerAtoms inT (mulN f o p q) →
      w ∈ layerAtoms inT p ∨ w ∈ layerAtoms inT q := fun p q h' => by
    rw [mulN_eq_sum] at h'
    exact layerAtoms_sum hfT hoT (noKeys_laws (E := []) (Q := fun _ => True)) h'
  have key : ∀ {L R : List (GTerm TSig)}, (∀ p ∈ L, InBag p (gflat a n z u)) →
      (∀ q ∈ R, InBag q (gflat a n z v)) → m ∈ Theories.ExpRing.pairs f o L R →
      w ∈ layerAtoms inT u ∨ w ∈ layerAtoms inT v := by
    intro L R hL hR hm'
    obtain ⟨p, hp, hpq⟩ := List.mem_flatMap.mp hm'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpq
    rcases hmul p q hw with h' | h'
    · exact Or.inl (layerAtoms_of_gflat haT hnT u p w (hL p hp) h')
    · exact Or.inr (layerAtoms_of_gflat haT hnT v q w (hR q hq) h')
  rcases hm with hm | hm <;> rcases List.mem_append.mp hm with h' | h'
  · exact key (fun p hp => Or.inl hp) (fun q hq => Or.inl hq) h'
  · exact key (fun p hp => Or.inr hp) (fun q hq => Or.inr hq) h'
  · exact key (fun p hp => Or.inl hp) (fun q hq => Or.inr hq) h'
  · exact key (fun p hp => Or.inr hp) (fun q hq => Or.inl hq) h'

end Tamalean.Metatheory.Theories.SymbolNormalizer
