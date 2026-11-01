module

import Tamalean.Theories.Xor.Bag
import Tamalean.Theories.Xor.LeafAttr
import Tamalean.Core.Proof.Leaves.Lemmas
public import Tamalean.Core.Theory.DestructorLayerSound
public import Tamalean.Theories.Xor.NormalizeSpec
public import Tamalean.Core.Proof.Leaves.ACOp
public import Tamalean.Core.Proof.Leaves.Theory
public import Mathlib.Data.List.GetD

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
  (`Leaf.opN`, `Leaf.ACAt`); and by nilpotence or the unit, such as `(a ⊕ b) ⊕ b` against `a`:
  a sum's summands as a polynomial over `BitVec 1` (`xpoly`, in the commutative ring of
  characteristic 2 `XPoly`, where `x + x = 0`) is the sum of its parts' polynomials
  (`xor_xpoly`), and a normal form is determined by its polynomial (`xor_xpoly_inj`), so
  `grind`'s ring solver decides the equality.

Everything reads the carrier through one fact, `XorCarrier T xr zr`, which the carrier the
frontend builds for an xor model satisfies (`xorCarrier_withDestructors`).  `leafTheory`
packages it, with `ACAt` and the instances of `opN`, as the `Leaf.LeafTheory` instance the
frontend emits for a model over `xor`.  Each lemma starts its pattern with the fact.
-/

public section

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
  ext : ∀ s t : Sig.GTerm,
    (∀ u, (xflat xr zr (T.normTerm s)).count u = (xflat xr zr (T.normTerm t)).count u) →
      T.normTerm s = T.normTerm t
  zero : T.normTerm (.func zr []) = .func zr []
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
  ext _ _ h := Bag.Nm_eq_of_count_eq xr zr D hd h
  zero := by
    show norm (destrTop (xorTheory xr zr) D) (.func zr []) = _
    rw [norm_func, destrTop_of_none _ _ (ruleFor_of_inTheory _ _ hd (by simp [xorTheory]))]
    simp [xorTheory, xorTop]
  fresh _ := rfl
  const _ := rfl

/-- **xor's facts for the leaf tactics**, for a registry whose carrier has xor at `xr`, `zr`: the
carrier fact, `ACAt` at `xr` and the AC instances of `⊕`'s normal form, with this lemma set and
`tamalean_ac`, and the degrees (`tamalean_xor_degree`) for a leaf the search judged closed by
them.  The frontend emits it for every model over `xor`. -/
@[expose, instance_reducible] def leafTheory (registry : GRuleRegistry Sig) (xr zr : Sig.FunSym)
    (h : XorCarrier registry.theory xr zr) : LeafTheory registry where
  fact := XorCarrier registry.theory xr zr ∧ ACAt registry.theory xr ∧
    Std.Associative (opN registry.theory xr) ∧ Std.Commutative (opN registry.theory xr)
  proof := ⟨h, h.ac, opN_assoc h.ac, opN_comm h.ac⟩
  attrs := ["tamalean_xor", "tamalean_ac"]
  groupAttrs := ["tamalean_xor_degree"]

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

/-! ### Degrees

The number of a sum's summands of a kind, modulo 2 (the group's `SymbolGroup.degree`), is
additive on normal forms (`XorCarrier.degreeLaw`): the summands two parts have in common cancel
in pairs.  Of all summands (`xdeg`), an atom has degree `1`, so a sum of two atoms, `~x ⊕ h(m)` or
`<a, b> ⊕ ~c`, is no fresh name, no pair and no hash, whatever its atoms are.  At one head
(`xhdeg`), an application has degree `1` and a name `0`, so a hash is no sum of names.  The lemmas
count at the head of every symbol the carrier normalizes argument-wise, which the prelude states
(`T.argwise f = true`). -/

/-- The summands with the head `f`. -/
@[expose] def headed (f : Sig.FunSym) : Sig.GTerm → Bool
  | .func g _ => decide (g = f)
  | _ => false

/-- The degree of `t` in the group of xor at `xr`, `zr`: the number of its summands. -/
@[expose] def xdeg (xr zr : Sig.FunSym) (t : Sig.GTerm) : Int :=
  (SymbolGroup.mk xr none zr).degree (fun _ => true) t

/-- The degree of `t` at the head `f`: the number of its summands with that head. -/
@[expose] def xhdeg (xr zr f : Sig.FunSym) (t : Sig.GTerm) : Int :=
  (SymbolGroup.mk xr none zr).degree (headed f) t

theorem degree_eq_countP (q : Sig.GTerm → Bool) :
    ∀ t : Sig.GTerm, (SymbolGroup.mk xr none zr).degree q t = (xflat xr zr t).countP q
  | .func f [a, b] => by
      have ha := degree_eq_countP q a
      have hb := degree_eq_countP q b
      by_cases hf : f = xr
      · simp [SymbolGroup.degree, xflat, hf, ha, hb, List.countP_append]
      · cases hq : q (.func f [a, b]) <;> simp [SymbolGroup.degree, xflat, hf, hq]
  | .func f [a] => by cases hq : q (.func f [a]) <;> simp [SymbolGroup.degree, xflat, hq]
  | .func f [] => by
      by_cases hf : f = zr
      · simp [SymbolGroup.degree, xflat, hf]
      · cases hq : q (.func f []) <;> simp [SymbolGroup.degree, xflat, hf, hq]
  | .func f (a :: b :: c :: d) => by
      cases hq : q (.func f (a :: b :: c :: d)) <;> simp [SymbolGroup.degree, xflat, hq]
  | .fresh k => by cases hq : q (.fresh k) <;> simp [SymbolGroup.degree, xflat, hq]
  | .const c => by cases hq : q (.const c) <;> simp [SymbolGroup.degree, xflat, hq]

theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ S : List α, (S.map fun u => f u + g u).sum = (S.map f).sum + (S.map g).sum
  | [] => rfl
  | y :: S => by
      simp only [List.map_cons, List.sum_cons, sum_map_add f g S]
      omega

/-- A list counts each of its elements in a list without repetitions that holds them all. -/
theorem length_eq_sum_count {α : Type} [DecidableEq α] {S : List α} (hS : S.Nodup) :
    ∀ {M : List α}, (∀ x ∈ M, x ∈ S) → M.length = (S.map (M.count ·)).sum
  | [], _ => by
      induction S with
      | nil => rfl
      | cons _ S ih => simp [ih (List.nodup_cons.mp hS).2]
  | x :: M, hM => by
      have ih := length_eq_sum_count hS (M := M) fun y hy => hM y (List.mem_cons_of_mem _ hy)
      have hind : ∀ S : List α, (S.map fun u => if x = u then 1 else 0).sum = S.count x := by
        intro S
        induction S with
        | nil => rfl
        | cons y S ihS =>
            simp only [List.map_cons, List.sum_cons, List.count_cons, ihS, beq_iff_eq]
            by_cases h : x = y
            · subst h; simp; omega
            · simp [h, Ne.symm h]
      have hsplit : (S.map ((x :: M).count ·)).sum =
          (S.map (M.count ·)).sum + (S.map fun u => if x = u then 1 else 0).sum := by
        rw [← sum_map_add]
        congr 1
        refine List.map_congr_left fun u _ => ?_
        rw [List.count_cons]
        by_cases h : x = u <;> simp [h]
      rw [hsplit, hind, List.count_eq_one_of_mem hS (hM x List.mem_cons_self), ← ih,
        List.length_cons]

/-- Multiplicities that add modulo 2 give lengths that do. -/
theorem length_mod_two_of_count {α : Type} [DecidableEq α] {L A B : List α}
    (h : ∀ u, L.count u = (A.count u + B.count u) % 2) :
    L.length % 2 = (A.length + B.length) % 2 := by
  have hS : (L ++ A ++ B).dedup.Nodup := List.nodup_dedup _
  have hin : ∀ M : List α, (∀ x ∈ M, x ∈ L ++ A ++ B) → ∀ x ∈ M, x ∈ (L ++ A ++ B).dedup :=
    fun _ hM x hx => List.mem_dedup.mpr (hM x hx)
  rw [length_eq_sum_count hS (hin L fun x hx => by simp [hx]),
    length_eq_sum_count hS (hin A fun x hx => by simp [hx]),
    length_eq_sum_count hS (hin B fun x hx => by simp [hx])]
  simp only [h]
  generalize (L ++ A ++ B).dedup = S
  induction S with
  | nil => rfl
  | cons y S ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- …and so do the numbers of the elements of a kind. -/
theorem countP_mod_two_of_count {α : Type} [DecidableEq α] (q : α → Bool) {L A B : List α}
    (h : ∀ u, L.count u = (A.count u + B.count u) % 2) :
    L.countP q % 2 = (A.countP q + B.countP q) % 2 := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
  refine length_mod_two_of_count fun u => ?_
  cases hu : q u
  · have h0 : ∀ M : List α, (M.filter q).count u = 0 := fun M =>
      List.count_eq_zero.mpr (by simp [hu])
    simp [h0]
  · rw [List.count_filter hu, List.count_filter hu, List.count_filter hu, h u]

/-- **The degree law of the group of xor**, for every carrier with xor. -/
theorem XorCarrier.degreeLaw (h : XorCarrier T xr zr) :
    (SymbolGroup.mk xr none zr).DegreeLaw T.normTerm where
  mul q a b := by
    show (SymbolGroup.mk xr none zr).degree q (T.normTerm (.func xr [a, b])) % 2 =
      (_ + _) % 2
    rw [degree_eq_countP, degree_eq_countP, degree_eq_countP]
    have := countP_mod_two_of_count q (h.count a b)
    omega
  inv _ _ := by
    show _ % 2 = _ % 2
    simp only [SymbolGroup.invT]
    omega
  unit q := by
    show (SymbolGroup.mk xr none zr).degree q (T.normTerm (.func zr [])) % 2 = 0
    rw [h.zero]
    simp [SymbolGroup.degree]

/-- The degree of a sum is the sum of its parts', modulo 2… -/
theorem xor_xdeg (h : XorCarrier T xr zr) (a b : Sig.GTerm) :
    xdeg xr zr (T.normTerm (.func xr [a, b])) % 2 =
      (xdeg xr zr (T.normTerm a) + xdeg xr zr (T.normTerm b)) % 2 :=
  h.degreeLaw.mul _ a b

grind_pattern [tamalean_xor_degree] xor_xdeg =>
  XorCarrier T xr zr, T.normTerm (GTerm.func xr [a, b])

/-- …and so at the head of a symbol the carrier normalizes argument-wise. -/
theorem xor_xhdeg (h : XorCarrier T xr zr) {f : Sig.FunSym} (_hf : T.argwise f = true)
    (a b : Sig.GTerm) :
    xhdeg xr zr f (T.normTerm (.func xr [a, b])) % 2 =
      (xhdeg xr zr f (T.normTerm a) + xhdeg xr zr f (T.normTerm b)) % 2 :=
  h.degreeLaw.mul _ a b

grind_pattern [tamalean_xor_degree] xor_xhdeg =>
  XorCarrier T xr zr, T.argwise f, T.normTerm (GTerm.func xr [a, b])

/-- `zero` has degree `0`… -/
theorem xor_xdeg_zero (_h : XorCarrier T xr zr) : xdeg xr zr (.func zr []) = 0 := by
  simp [xdeg, SymbolGroup.degree]

grind_pattern [tamalean_xor_degree] xor_xdeg_zero =>
  XorCarrier T xr zr, xdeg xr zr (GTerm.func zr [])

theorem xor_xhdeg_zero (_h : XorCarrier T xr zr) (f : Sig.FunSym) :
    xhdeg xr zr f (.func zr []) = 0 := by
  simp [xhdeg, SymbolGroup.degree]

grind_pattern [tamalean_xor_degree] xor_xhdeg_zero =>
  XorCarrier T xr zr, xhdeg xr zr f (GTerm.func zr [])

/-- …and a name `1`, and `0` at every head: a fresh name… -/
theorem xor_xdeg_fresh (_h : XorCarrier T xr zr) {a : Sig.GTerm} (ha : a.IsFresh) :
    xdeg xr zr a = 1 := by
  rcases a with _ | _ | _
  · rfl
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_xor_degree] xor_xdeg_fresh => XorCarrier T xr zr, xdeg xr zr a, a.IsFresh

theorem xor_xhdeg_fresh (_h : XorCarrier T xr zr) {a : Sig.GTerm} (ha : a.IsFresh)
    (f : Sig.FunSym) : xhdeg xr zr f a = 0 := by
  rcases a with _ | _ | _
  · rfl
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_xor_degree] xor_xhdeg_fresh =>
  XorCarrier T xr zr, xhdeg xr zr f a, a.IsFresh

/-- …a public name… -/
theorem xor_xdeg_public (_h : XorCarrier T xr zr) {a : Sig.GTerm} (ha : a.IsConst) :
    xdeg xr zr a = 1 := by
  rcases a with _ | _ | _
  · exact ha.elim
  · rfl
  · exact ha.elim

grind_pattern [tamalean_xor_degree] xor_xdeg_public => XorCarrier T xr zr, xdeg xr zr a, a.IsConst

theorem xor_xhdeg_public (_h : XorCarrier T xr zr) {a : Sig.GTerm} (ha : a.IsConst)
    (f : Sig.FunSym) : xhdeg xr zr f a = 0 := by
  rcases a with _ | _ | _
  · exact ha.elim
  · rfl
  · exact ha.elim

grind_pattern [tamalean_xor_degree] xor_xhdeg_public =>
  XorCarrier T xr zr, xhdeg xr zr f a, a.IsConst

/-- …a quoted constant… -/
theorem xor_xdeg_const (_h : XorCarrier T xr zr) (c : String) : xdeg xr zr (.const c) = 1 := rfl

grind_pattern [tamalean_xor_degree] xor_xdeg_const => XorCarrier T xr zr, xdeg xr zr (GTerm.const c)

theorem xor_xhdeg_const (_h : XorCarrier T xr zr) (f : Sig.FunSym) (c : String) :
    xhdeg xr zr f (.const c) = 0 := rfl

grind_pattern [tamalean_xor_degree] xor_xhdeg_const =>
  XorCarrier T xr zr, xhdeg xr zr f (GTerm.const c)

/-- An application of another symbol is an atom, of degree `1`, and `1` at its own head. -/
theorem xor_xdeg_func (_h : XorCarrier T xr zr) {g : Sig.FunSym} (hx : g ≠ xr) (hz : g ≠ zr)
    (bs : List Sig.GTerm) : xdeg xr zr (.func g bs) = 1 := by
  match bs with
  | [] => simp [xdeg, SymbolGroup.degree, hz]
  | [_] => simp [xdeg, SymbolGroup.degree]
  | [_, _] => simp [xdeg, SymbolGroup.degree, hx]
  | _ :: _ :: _ :: _ => simp [xdeg, SymbolGroup.degree]

grind_pattern [tamalean_xor_degree] xor_xdeg_func =>
  XorCarrier T xr zr, xdeg xr zr (GTerm.func g bs)

theorem xor_xhdeg_func (_h : XorCarrier T xr zr) {g : Sig.FunSym} (hx : g ≠ xr) (hz : g ≠ zr)
    (f : Sig.FunSym) (bs : List Sig.GTerm) :
    xhdeg xr zr f (.func g bs) = if g = f then 1 else 0 := by
  match bs with
  | [] =>
      by_cases h : g = f
      · subst h; simp [xhdeg, SymbolGroup.degree, hz, headed]
      · simp [xhdeg, SymbolGroup.degree, hz, headed, h]
  | [_] =>
      by_cases h : g = f
      · subst h; simp [xhdeg, SymbolGroup.degree, headed]
      · simp [xhdeg, SymbolGroup.degree, headed, h]
  | [_, _] =>
      by_cases h : g = f
      · subst h; simp [xhdeg, SymbolGroup.degree, hx, headed]
      · simp [xhdeg, SymbolGroup.degree, hx, headed, h]
  | _ :: _ :: _ :: _ =>
      by_cases h : g = f
      · subst h; simp [xhdeg, SymbolGroup.degree, headed]
      · simp [xhdeg, SymbolGroup.degree, headed, h]

grind_pattern [tamalean_xor_degree] xor_xhdeg_func =>
  XorCarrier T xr zr, xhdeg xr zr f (GTerm.func g bs)

end Lemmas

/-! ## A ring of characteristic 2 for equalities by nilpotence and the unit -/

/-- **A sum's summands as a polynomial over `BitVec 1`**, pointwise: the coefficient of `u` is its
multiplicity modulo 2.  A commutative ring of characteristic 2 (`Lean.Grind.CommRing`,
`Lean.Grind.IsCharP`), so `grind`'s ring solver computes in it: `x + x = 0`. -/
structure XPoly (Sig : GProtocolSignature) where
  coeff : Sig.GTerm → BitVec 1

namespace XPoly

theorem ext {p q : XPoly Sig} (h : ∀ u, p.coeff u = q.coeff u) : p = q := by
  cases p; cases q; congr; funext u; exact h u

instance : Add (XPoly Sig) := ⟨fun p q => ⟨fun u => p.coeff u + q.coeff u⟩⟩
instance : Mul (XPoly Sig) := ⟨fun p q => ⟨fun u => p.coeff u * q.coeff u⟩⟩
instance : Neg (XPoly Sig) := ⟨fun p => ⟨fun u => - p.coeff u⟩⟩
instance : Sub (XPoly Sig) := ⟨fun p q => ⟨fun u => p.coeff u - q.coeff u⟩⟩
instance (n : Nat) : OfNat (XPoly Sig) n := ⟨⟨fun _ => OfNat.ofNat n⟩⟩
instance : NatCast (XPoly Sig) := ⟨fun n => ⟨fun _ => n⟩⟩
instance : IntCast (XPoly Sig) := ⟨fun i => ⟨fun _ => BitVec.ofInt 1 i⟩⟩
instance : SMul Nat (XPoly Sig) := ⟨fun n p => ⟨fun u => (n : BitVec 1) * p.coeff u⟩⟩
instance : SMul Int (XPoly Sig) := ⟨fun i p => ⟨fun u => BitVec.ofInt 1 i * p.coeff u⟩⟩
instance : HPow (XPoly Sig) Nat (XPoly Sig) := ⟨fun p n => ⟨fun u => p.coeff u ^ n⟩⟩

instance : Lean.Grind.CommRing (XPoly Sig) where
  add_zero _ := ext fun _ => BitVec.add_zero _
  add_comm _ _ := ext fun _ => BitVec.add_comm _ _
  add_assoc _ _ _ := ext fun _ => BitVec.add_assoc _ _ _
  mul_assoc _ _ _ := ext fun _ => BitVec.mul_assoc _ _ _
  mul_one _ := ext fun _ => BitVec.mul_one _
  one_mul _ := ext fun _ => BitVec.one_mul _
  left_distrib _ _ _ := ext fun _ => BitVec.mul_add
  right_distrib _ _ _ := ext fun _ => BitVec.add_mul
  zero_mul _ := ext fun _ => BitVec.zero_mul
  mul_zero _ := ext fun _ => BitVec.mul_zero
  pow_zero _ := ext fun _ => BitVec.pow_zero
  pow_succ _ _ := ext fun _ => BitVec.pow_succ
  ofNat_succ n := ext fun _ => BitVec.ofNat_add n 1
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel _ := ext fun _ => BitVec.add_left_neg _
  sub_eq_add_neg _ _ := ext fun _ => BitVec.sub_eq_add_neg _ _
  neg_zsmul i _ := ext fun _ => by
    show BitVec.ofInt 1 (-i) * _ = -(BitVec.ofInt 1 i * _)
    rw [BitVec.ofInt_neg, BitVec.neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg _ := ext fun _ => BitVec.ofInt_neg
  mul_comm _ _ := ext fun _ => BitVec.mul_comm _ _

instance : Lean.Grind.IsCharP (XPoly Sig) 2 where
  ofNat_ext_iff {x y} := by
    constructor
    · intro h
      have := congrArg (fun p : XPoly Sig => (p.coeff (.const "")).toNat) h
      simpa [OfNat.ofNat, BitVec.toNat_ofNat] using this
    · intro h
      refine ext fun u => BitVec.eq_of_toNat_eq ?_
      simpa [OfNat.ofNat, BitVec.toNat_ofNat] using h

end XPoly

/-- The summands of `t` as a polynomial over `BitVec 1`. -/
@[expose] def xpoly (xr zr : Sig.FunSym) (t : Sig.GTerm) : XPoly Sig :=
  ⟨fun u => BitVec.ofNat 1 ((xflat xr zr t).count u)⟩

section Ring

variable {T : GTheory Sig} {xr zr : Sig.FunSym}

/-- A sum's polynomial is the sum of its parts' (the bag law, modulo 2 being characteristic 2). -/
theorem xor_xpoly (h : XorCarrier T xr zr) (a b : Sig.GTerm) :
    xpoly xr zr (T.normTerm (.func xr [a, b])) =
      xpoly xr zr (T.normTerm a) + xpoly xr zr (T.normTerm b) := by
  refine XPoly.ext fun u => ?_
  show BitVec.ofNat 1 _ = BitVec.ofNat 1 _ + BitVec.ofNat 1 _
  rw [h.count a b u]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_mod]

grind_pattern [tamalean_xor] xor_xpoly => XorCarrier T xr zr, T.normTerm (GTerm.func xr [a, b])

/-- `zero` is its own normal form, and its polynomial is zero. -/
theorem xor_norm_zero (h : XorCarrier T xr zr) : T.normTerm (.func zr []) = .func zr [] := h.zero

theorem xor_xpoly_zero (_h : XorCarrier T xr zr) : xpoly xr zr (.func zr []) = 0 :=
  XPoly.ext fun u => by simp [xpoly, xflat]; rfl

grind_pattern [tamalean_xor] xor_norm_zero => XorCarrier T xr zr, T.normTerm (GTerm.func zr [])
grind_pattern [tamalean_xor] xor_xpoly_zero => XorCarrier T xr zr, xpoly xr zr (GTerm.func zr [])

/-- **Normal forms are determined by their polynomials**: a summand's multiplicity is at most
one, so it is its coefficient. -/
theorem xor_xpoly_inj (h : XorCarrier T xr zr) {s t : Sig.GTerm}
    (hst : xpoly xr zr (T.normTerm s) = xpoly xr zr (T.normTerm t)) :
    T.normTerm s = T.normTerm t := by
  refine h.ext s t fun u => ?_
  have hu := congrArg (fun p : XPoly Sig => (p.coeff u).toNat) hst
  simp only [xpoly, BitVec.toNat_ofNat] at hu
  have h1 := h.le_one s u
  have h2 := h.le_one t u
  omega

grind_pattern [tamalean_xor] xor_xpoly_inj =>
  XorCarrier T xr zr, xpoly xr zr (T.normTerm s), xpoly xr zr (T.normTerm t)

end Ring

end Tamalean.Theories.Xor
