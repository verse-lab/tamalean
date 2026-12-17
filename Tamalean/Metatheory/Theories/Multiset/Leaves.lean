module

import Tamalean.Metatheory.Theories.Multiset.NormalForm
import Tamalean.Metatheory.Theories.Multiset.LeafAttr
import Tamalean.Metatheory.Proof.Leaves.Lemmas
import Tamalean.Metatheory.Theory.BagCountSound
public import Tamalean.Metatheory.Theory.UnionNormalForm
public import Tamalean.Metatheory.Proof.Leaves.ACOp
public import Tamalean.Metatheory.Proof.Leaves.Theory
public import Mathlib.Data.List.GetD

/-!
# Multiset union's lemmas for the leaf tactics

A realized leaf mentions a union as `T.normTerm (.func u [a, b])`, which `grind` sees as an
uninterpreted function.  The union is associative and commutative and has no other equation, so:

* two unions are **equal** when their elements are, in any association and order:
  `(a ++ b) ++ c` and `a ++ (c ++ b)`.  `grind`'s AC module decides it on the union's normal form
  (`Leaf.opN`, `Leaf.ACAt`);
* a union is **distinct** from what has other elements, or another number of them: from a
  fresh name, a public name or another constructor's application (`headOf`: its normal form is
  an application of the union), from `a ++ c` when it is `a ++ b` with `b` and `c` distinct
  names (`mcount`, the multiplicity of an element, adds up over a union: cancellation), and from
  `a` when it is `a ++ b` (`msize`, the number of elements, adds up too).

Everything reads the carrier through one fact, `MsetCarrier T u`, which every carrier the
frontend builds over the union satisfies (`msetCarrier`, from `RTheory.UnionAt`, through the
layer of the model's equations).  `leafTheory` packages it, with `ACAt` and the instances of
`opN`, as the `Leaf.LeafTheory` instance the frontend emits for a model over `multiset`.  Each
lemma starts its pattern with the fact, so it fires only on such a leaf.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Multiset
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Multiset

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Refutation.Leaf

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The carrier's facts -/

/-- **A carrier with the union `u`**, as the leaf lemmas read it: it is sound for AC at `u`, the
elements of the normal form of `u(x, y)` (`AC.bag u`) are those of `x`'s and `y`'s, with their
multiplicities, that normal form is an application of `u`, and atoms are fixed. -/
structure MsetCarrier (T : GTheory Sig) (u : Sig.FunSym) : Prop where
  ac : ACAt T u
  bag : ∀ x y : Sig.GTerm, (AC.bag u (T.normTerm (.func u [x, y]))).Perm
    (AC.bag u (T.normTerm x) ++ AC.bag u (T.normTerm y))
  isApp : ∀ x y : Sig.GTerm, Spine.IsApp u (T.normTerm (.func u [x, y]))
  fresh : ∀ k, T.normTerm (.fresh k) = .fresh k
  const : ∀ c, T.normTerm (.const c) = .const c

/-- **Every carrier over a union** (the multiset theory, with a model's destructor and ground
equations layered on) is a carrier with that union. -/
theorem msetCarrier {R : RTheory Sig.toGTermSignature} {u : Sig.FunSym} (h : R.UnionAt u) :
    MsetCarrier (GTheory.ofRTheory (Sig := Sig) R) u where
  ac := by
    obtain ⟨d, hd⟩ := h.decl
    have hhead : d.head = u := AC.declFor_head R.ac hd
    have hmem : d ∈ R.ac.decls := AC.declFor_mem R.ac hd
    refine ACAt.of_sound (E := R.equations) ?_
      (fun s t hst => (R.rNorm_isNormalizingFor s t).mp hst)
    intro e he
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hmem, ?_⟩)
    obtain ⟨head⟩ := d
    subst hhead
    simpa [AC.acSpec₁, AC.ACSpec.equations] using he
  bag x y := by
    obtain ⟨d, hd⟩ := h.decl
    show (AC.bag u (norm R.top (.func u [x, y]))).Perm _
    rw [h.norm_eq, AC.bag_acTop_ac R.ac hd (RTheory.UnionAt.canon R x)
      (RTheory.UnionAt.canon R y)]
    exact Sorted.perm_insertAll_nil _
  isApp x y := h.isApp x y
  fresh _ := rfl
  const _ := rfl

/-- **Multiset union's facts for the leaf tactics**, for a registry whose carrier has the union
`u`: the carrier fact, `ACAt` at `u` and the AC instances of the union's normal form, with this
lemma set and `tamalean_ac`.  The frontend emits it for every model over `multiset`. -/
@[expose, instance_reducible] def leafTheory (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (u : Sig.FunSym)
    (h : MsetCarrier registry.theory u) : LeafTheory registry where
  fact := MsetCarrier registry.theory u ∧ ACAt registry.theory u ∧
    Std.Associative (opN registry.theory u) ∧ Std.Commutative (opN registry.theory u)
  proof := ⟨h, h.ac, opN_assoc h.ac, opN_comm h.ac⟩
  attrs := ["tamalean_mset", "tamalean_ac"]

/-! ## What the lemmas count -/

/-- The multiplicity of `e` among the elements of `t` at the union `u`. -/
@[expose] def mcount (u : Sig.FunSym) (e t : Sig.GTerm) : Nat := (AC.bag u t).count e

/-- The number of elements of `t` at the union `u`. -/
def msize (u : Sig.FunSym) (t : Sig.GTerm) : Nat := (AC.bag u t).length

/-- The head symbol of a term; an atom has none. -/
@[expose] def headOf : Sig.GTerm → Option Sig.FunSym
  | .func g _ => some g
  | _ => none

section Lemmas

variable {T : GTheory Sig} {u : Sig.FunSym}

/-! ## A union is a union -/

/-- A union's normal form is an application of the union. -/
theorem ms_union_head (h : MsetCarrier T u) (a b : Sig.GTerm) :
    headOf (T.normTerm (.func u [a, b])) = some u := by
  obtain ⟨x, y, hxy⟩ := h.isApp a b
  rw [hxy]
  rfl

grind_pattern [tamalean_mset] ms_union_head => MsetCarrier T u, T.normTerm (GTerm.func u [a, b])

theorem headOf_func (g : Sig.FunSym) (bs : List Sig.GTerm) :
    headOf (GTerm.func g bs) = some g := rfl

theorem headOf_fresh {t : Sig.GTerm} (h : t.IsFresh) : headOf t = none := by
  rcases t with e | _ | _ | _
  · exact e.elim
  · rfl
  · rfl
  · exact h.elim

theorem headOf_const {t : Sig.GTerm} (h : t.IsConst) : headOf t = none := by
  rcases t with e | _ | _ | _
  · exact e.elim
  · rfl
  · rfl
  · exact h.elim

grind_pattern [tamalean_mset] headOf_func => headOf (GTerm.func g bs)
grind_pattern [tamalean_mset] headOf_fresh => headOf t, t.IsFresh
grind_pattern [tamalean_mset] headOf_const => headOf t, t.IsConst

/-! ## Multiplicities and sizes -/

/-- The multiplicity of an element in a union is the sum of its multiplicities in the parts. -/
theorem ms_count_union (h : MsetCarrier T u) (e a b : Sig.GTerm) :
    mcount u e (T.normTerm (.func u [a, b])) =
      mcount u e (T.normTerm a) + mcount u e (T.normTerm b) := by
  unfold mcount
  rw [(h.bag a b).count_eq, List.count_append]

grind_pattern [tamalean_mset] ms_count_union =>
  MsetCarrier T u, mcount u e (T.normTerm (GTerm.func u [a, b]))

/-- Where the multiplicities start: a union's, at its left part… -/
theorem ms_count_seed_l (h : MsetCarrier T u) (a b : Sig.GTerm) :
    mcount u a (T.normTerm (.func u [a, b])) =
      mcount u a (T.normTerm a) + mcount u a (T.normTerm b) :=
  ms_count_union h a a b

/-- …and at its right part. -/
theorem ms_count_seed_r (h : MsetCarrier T u) (a b : Sig.GTerm) :
    mcount u b (T.normTerm (.func u [a, b])) =
      mcount u b (T.normTerm a) + mcount u b (T.normTerm b) :=
  ms_count_union h b a b

grind_pattern [tamalean_mset] ms_count_seed_l => MsetCarrier T u, T.normTerm (GTerm.func u [a, b])
grind_pattern [tamalean_mset] ms_count_seed_r => MsetCarrier T u, T.normTerm (GTerm.func u [a, b])

/-- A fresh name is one element: once itself… -/
theorem ms_count_fresh_self (_h : MsetCarrier T u) {a : Sig.GTerm} (ha : a.IsFresh) :
    mcount u a a = 1 := by
  rcases a with e | k | _ | _
  · exact e.elim
  · simp [mcount, AC.bag_of_not_app u (Spine.not_expApp_fresh (exp := u) k)]
  · exact ha.elim
  · exact ha.elim

/-- …no other element known to be different… -/
theorem ms_count_fresh_ne (_h : MsetCarrier T u) {a e : Sig.GTerm} (ha : a.IsFresh)
    (hne : a ≠ e) : mcount u e a = 0 := by
  rcases a with e | k | _ | _
  · exact e.elim
  · simp [mcount, AC.bag_of_not_app u (Spine.not_expApp_fresh (exp := u) k), hne]
  · exact ha.elim
  · exact ha.elim

/-- …and any element at most once (no case split on whether two names are one). -/
theorem ms_count_fresh_le (_h : MsetCarrier T u) {a : Sig.GTerm} (ha : a.IsFresh)
    (e : Sig.GTerm) : mcount u e a ≤ 1 := by
  rcases a with e | k | _ | _
  · exact e.elim
  · simp only [mcount, AC.bag_of_not_app u (Spine.not_expApp_fresh (exp := u) k),
      List.count_singleton]
    split <;> omega
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_mset] ms_count_fresh_self => MsetCarrier T u, mcount u a a, a.IsFresh
grind_pattern [tamalean_mset] ms_count_fresh_ne => MsetCarrier T u, mcount u e a, a.IsFresh
grind_pattern [tamalean_mset] ms_count_fresh_le => MsetCarrier T u, mcount u e a, a.IsFresh

/-- A public constant is one element. -/
theorem ms_count_const (_h : MsetCarrier T u) (c : String) (e : Sig.GTerm) :
    mcount u e (.const c) = if GTerm.const c = e then 1 else 0 := by
  simp [mcount, AC.bag_of_not_app u (Spine.not_expApp_const (exp := u) c), List.count_singleton]

grind_pattern [tamalean_mset] ms_count_const => MsetCarrier T u, mcount u e (GTerm.const c)

/-- Another constructor's application is one element. -/
theorem ms_count_func (_h : MsetCarrier T u) {g : Sig.FunSym} (hg : g ≠ u) (bs : List Sig.GTerm)
    (e : Sig.GTerm) : mcount u e (.func g bs) = if GTerm.func g bs = e then 1 else 0 := by
  have hna : ¬ Spine.IsApp u (GTerm.func g bs) :=
    Spine.not_expApp_func u g bs (fun h => hg h.1)
  simp [mcount, AC.bag_of_not_app u hna, List.count_singleton]

grind_pattern [tamalean_mset] ms_count_func => MsetCarrier T u, mcount u e (GTerm.func g bs)

/-- The size of a union is the sum of its parts' sizes. -/
theorem ms_size_union (h : MsetCarrier T u) (a b : Sig.GTerm) :
    msize u (T.normTerm (.func u [a, b])) = msize u (T.normTerm a) + msize u (T.normTerm b) := by
  unfold msize
  rw [(h.bag a b).length_eq, List.length_append]

grind_pattern [tamalean_mset] ms_size_union => MsetCarrier T u, T.normTerm (GTerm.func u [a, b])

/-- Every term has an element. -/
theorem ms_size_pos (_h : MsetCarrier T u) (t : Sig.GTerm) : 1 ≤ msize u t := by
  simp [msize, AC.bag]

grind_pattern [tamalean_mset] ms_size_pos => MsetCarrier T u, msize u t

end Lemmas

end Tamalean.Metatheory.Theories.Multiset
