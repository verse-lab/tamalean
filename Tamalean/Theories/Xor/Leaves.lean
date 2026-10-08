import Tamalean.Theories.Xor.Bag
import Tamalean.Theories.Xor.LeafAttr
import Tamalean.Core.Proof.Leaves.Lemmas

/-!
# xor's lemmas for the leaf tactics

A realized leaf mentions an xor-sum as `T.normTerm (.func xr [a, b])`, which `grind` sees as an
uninterpreted function.  The sum is associative and commutative, with the unit `zero` and
`x ⊕ x = zero`, so a normal form is a *set* of summands (`xflat`), and:

* two sums are **distinct** when a summand's multiplicity differs: the multiplicity of `u` in
  `a ⊕ b` is the sum of its multiplicities in `a` and in `b` modulo 2 (`xcount`, from the bag law
  `Bag.count_xflat_Nm_xor`), a fresh name is one summand, `zero` none.  So `~a ⊕ ~b` is not
  `~a ⊕ ~c`, not `zero`, and not a third name `~c`, by `grind`'s arithmetic;
* two sums are **equal** by association and order: `grind`'s AC module, on the normal form of `⊕`
  (`Leaf.opN`, `Leaf.ACAt`).  An equality that needs nilpotence or the unit, such as
  `(a ⊕ b) ⊕ b` against `a`, is not decided here.

Everything reads the carrier through one fact, `XorCarrier T xr zr`, which the carrier the
frontend builds for an xor model satisfies (`xorCarrier_withDestructors`).  `leafTheory`
packages it, with `ACAt` and the instances of `opN`, as the `Leaf.LeafTheory` instance the
frontend emits for a model over `xor`.  Each lemma starts its pattern with the fact.
-/

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Refutation.Leaf

variable {Sig : GProtocolSignature}

/-! ## The carrier's facts -/

/-- **A carrier with xor at `xr`, `zr`**, as the leaf lemmas read it: it is sound for AC at
`xr`, the multiplicity of a summand in the normal form of `xr(a, b)` is the sum of its
multiplicities in the normal forms of `a` and `b` modulo 2, a normal form has every summand at
most once, and atoms are fixed. -/
structure XorCarrier (T : GTheory Sig) (xr zr : Sig.FunSym) : Prop where
  ac : ACAt T xr
  count : ∀ a b u : Sig.GTerm,
    (xflat xr zr (T.normTerm (.func xr [a, b]))).count u =
      ((xflat xr zr (T.normTerm a)).count u + (xflat xr zr (T.normTerm b)).count u) % 2
  le_one : ∀ t u : Sig.GTerm, (xflat xr zr (T.normTerm t)).count u ≤ 1
  fresh : ∀ k, T.normTerm (.fresh k) = .fresh k
  const : ∀ c, T.normTerm (.const c) = .const c

/-- **The carrier of an xor model** (xor with the model's destructor equations layered on). -/
theorem xorCarrier_withDestructors (xr zr : Sig.FunSym) (D : DestructorRules Sig.toGTermSignature)
    (hc : (xorTheory xr zr).Composable) (hd : D.DisjointFrom (xorTheory xr zr)) :
    XorCarrier (GTheory.ofRTheory (Sig := Sig) (RTheory.withDestructors (xorTheory xr zr) D hc hd))
      xr zr where
  ac := ACAt.of_sound (E := (RTheory.withDestructors (xorTheory xr zr) D hc hd).equations)
    (by
      rw [withDestructors_equations]
      exact fun _ he => List.mem_append_left _ (List.mem_append_left _ he))
    (fun s t hst => (RTheory.rNorm_isNormalizingFor _ s t).mp hst)
  count a b u := Bag.count_xflat_Nm_xor xr zr D hd a b u
  le_one t u := Bag.count_xflat_Nm_le_one xr zr D hd t u
  fresh _ := rfl
  const _ := rfl

/-- **xor's facts for the leaf tactics**, for a registry whose carrier has xor at `xr`, `zr`: the
carrier fact, `ACAt` at `xr` and the AC instances of `⊕`'s normal form, with this lemma set and
`tamalean_ac`.  The frontend emits it for every model over `xor`. -/
@[instance_reducible] def leafTheory (registry : GRuleRegistry Sig) (xr zr : Sig.FunSym)
    (h : XorCarrier registry.theory xr zr) : LeafTheory registry where
  fact := XorCarrier registry.theory xr zr ∧ ACAt registry.theory xr ∧
    Std.Associative (opN registry.theory xr) ∧ Std.Commutative (opN registry.theory xr)
  proof := ⟨h, h.ac, opN_assoc h.ac, opN_comm h.ac⟩
  attrs := ["tamalean_xor", "tamalean_ac"]

/-- The multiplicity of the summand `u` in `t`. -/
def xcount (xr zr : Sig.FunSym) (u t : Sig.GTerm) : Nat := (xflat xr zr t).count u

section Lemmas

variable {T : GTheory Sig} {xr zr : Sig.FunSym}

/-- The multiplicity of a summand in an xor-sum is the sum of its multiplicities, modulo 2. -/
theorem xor_count (h : XorCarrier T xr zr) (u a b : Sig.GTerm) :
    xcount xr zr u (T.normTerm (.func xr [a, b])) =
      (xcount xr zr u (T.normTerm a) + xcount xr zr u (T.normTerm b)) % 2 :=
  h.count a b u

grind_pattern [tamalean_xor] xor_count =>
  XorCarrier T xr zr, xcount xr zr u (T.normTerm (GTerm.func xr [a, b]))

/-- Where the multiplicities start: a sum's, at its left part… -/
theorem xor_count_seed_l (h : XorCarrier T xr zr) (a b : Sig.GTerm) :
    xcount xr zr a (T.normTerm (.func xr [a, b])) =
      (xcount xr zr a (T.normTerm a) + xcount xr zr a (T.normTerm b)) % 2 :=
  h.count a b a

/-- …and at its right part. -/
theorem xor_count_seed_r (h : XorCarrier T xr zr) (a b : Sig.GTerm) :
    xcount xr zr b (T.normTerm (.func xr [a, b])) =
      (xcount xr zr b (T.normTerm a) + xcount xr zr b (T.normTerm b)) % 2 :=
  h.count a b b

grind_pattern [tamalean_xor] xor_count_seed_l =>
  XorCarrier T xr zr, T.normTerm (GTerm.func xr [a, b])
grind_pattern [tamalean_xor] xor_count_seed_r =>
  XorCarrier T xr zr, T.normTerm (GTerm.func xr [a, b])

/-- A normal form has each summand at most once. -/
theorem xor_count_le (h : XorCarrier T xr zr) (u t : Sig.GTerm) :
    xcount xr zr u (T.normTerm t) ≤ 1 :=
  h.le_one t u

grind_pattern [tamalean_xor] xor_count_le => XorCarrier T xr zr, xcount xr zr u (T.normTerm t)

/-- A fresh name is one summand: itself… -/
theorem xor_count_fresh_self (_h : XorCarrier T xr zr) {a : Sig.GTerm} (ha : a.IsFresh) :
    xcount xr zr a a = 1 := by
  rcases a with k | _ | _
  · simp [xcount, xflat]
  · exact ha.elim
  · exact ha.elim

/-- …and no summand known to be another one. -/
theorem xor_count_fresh_ne (_h : XorCarrier T xr zr) {a u : Sig.GTerm} (ha : a.IsFresh)
    (hne : a ≠ u) : xcount xr zr u a = 0 := by
  rcases a with k | _ | _
  · simp [xcount, xflat, hne]
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_xor] xor_count_fresh_self => XorCarrier T xr zr, xcount xr zr a a, a.IsFresh
grind_pattern [tamalean_xor] xor_count_fresh_ne => XorCarrier T xr zr, xcount xr zr u a, a.IsFresh

/-- A public constant is one summand. -/
theorem xor_count_const (_h : XorCarrier T xr zr) (c : String) (u : Sig.GTerm) :
    xcount xr zr u (.const c) = if GTerm.const c = u then 1 else 0 := by
  simp [xcount, xflat, List.count_singleton]

grind_pattern [tamalean_xor] xor_count_const => XorCarrier T xr zr, xcount xr zr u (GTerm.const c)

/-- `zero` has no summand. -/
theorem xor_count_zero (_h : XorCarrier T xr zr) (u : Sig.GTerm) :
    xcount xr zr u (.func zr []) = 0 := by
  simp [xcount, xflat]

grind_pattern [tamalean_xor] xor_count_zero => XorCarrier T xr zr, xcount xr zr u (GTerm.func zr [])

/-- Another constructor's application is one summand. -/
theorem xor_count_func (_h : XorCarrier T xr zr) {g : Sig.FunSym} (hx : g ≠ xr) (hz : g ≠ zr)
    (bs : List Sig.GTerm) (u : Sig.GTerm) :
    xcount xr zr u (.func g bs) = if GTerm.func g bs = u then 1 else 0 := by
  have hflat : xflat xr zr (.func g bs) = [.func g bs] := by
    match bs with
    | [] => simp [xflat, hz]
    | [_] => rfl
    | [_, _] => simp [xflat, hx]
    | _ :: _ :: _ :: _ => rfl
  simp [xcount, hflat, List.count_singleton]

grind_pattern [tamalean_xor] xor_count_func => XorCarrier T xr zr, xcount xr zr u (GTerm.func g bs)

end Lemmas

end Tamalean.Theories.Xor
