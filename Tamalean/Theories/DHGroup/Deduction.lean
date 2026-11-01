module

import Tamalean.Theories.DHGroup.FactorInvariant
public import Tamalean.Core.Proof.Checker.RedundancyDeduction
public import Tamalean.Theories.DHGroup.Leaves
import Tamalean.Theories.DHMonoid.NormalizeSpec

/-!
# Normal deduction under Diffie–Hellman: the tests, and the normal forms they read

Tamarin's attacker under `builtins: diffie-hellman` constructs with `c_exp`, `c_mult`, `c_inv`,
`c_one` and `c_DH_neutral`, each instance in normal form (CSF'12, §V-C, N1), and deconstructs
with the variants of `[KD x, KU y] --> [KD x^y]` and of `[KD x] --> [KD inv(x)]`: every one reads
`KD` of an exponentiation, or of an inverse (`dhIntruderRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`).  No exponentiation reads what another concluded
(`forbiddenEdge`).  As the tests of the criterion of normal deduction (`deduction`,
`TheoryDeduction`):

* **`exp`**: a construction's base is no exponentiation and not `DH-neutral`, its exponent not
  `one` (`expNormal`); a deconstruction reads `KD` of an exponentiation at the base, and there
  is none at the exponent; no deconstruction follows another.
* **`mult`**: neither argument of a construction is `one`, at most one has a denominator, and no
  atom of one's numerator is in the other's denominator (`multNormal`): the product is then its
  own normal form up to the arrangement of its factors, and nothing cancels
  (`DHCarrier.gflat_mul_perm`).  There is no deconstruction.
* **`inv`**: the argument of a construction has a numerator and no denominator (`invNormal`); a
  deconstruction reads `KD` of an inverse.

The rest of the file is what the criterion's elimination reads of a carrier's normal forms
(`DHCarrier`): a normal form is the group normal form of its own reduced signed bag
(`DHCarrier.normal_bag`), so two normal forms with the same bags are one (`ext_perm`); the
inverse of a numerator is an `inv` node (`inv_of_numerator`), and a normal `inv` node has no
numerator (`inv_numerator_nil`); what a normal application at each symbol is
(`normal_mult`, `normal_inv`, `normal_exp`), and that it lies on the theory's layer
(`onLayer_of_normalApp`).
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Theories.Xor (encode)
open Tamalean.Theories.DHMonoid (expTop expTop_other)

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## The tests -/

section Tests

variable (S : Symbols TSig)

/-- A binary application of `exp`. -/
def isExp (t : GTerm TSig) : Bool :=
  match t with
  | .func g [_, _] => decide (g = S.exp)
  | _ => false

/-- A unary application of `inv`. -/
def isInv (t : GTerm TSig) : Bool :=
  match t with
  | .func g [_] => decide (g = S.inv)
  | _ => false

/-- **The product of two normal forms is normal up to the arrangement of its factors**: neither
is `one`, at most one has a denominator, and no atom of one's numerator is in the other's
denominator. -/
def multNormal (a b : GTerm TSig) : Bool :=
  decide (a ≠ .func S.one []) && decide (b ≠ .func S.one []) &&
    ((gflat S.mult S.inv S.one a).2.isEmpty || (gflat S.mult S.inv S.one b).2.isEmpty) &&
    (gflat S.mult S.inv S.one a).1.all (fun x => !(gflat S.mult S.inv S.one b).2.contains x) &&
    (gflat S.mult S.inv S.one b).1.all (fun x => !(gflat S.mult S.inv S.one a).2.contains x)

/-- **The inverse of a normal form is an `inv` node**: it has a numerator and no denominator. -/
def invNormal (a : GTerm TSig) : Bool :=
  !(gflat S.mult S.inv S.one a).1.isEmpty && (gflat S.mult S.inv S.one a).2.isEmpty

/-- **The exponentiation of two normal forms is an `exp` node**: the base is no exponentiation
and not `DH-neutral`, the exponent is not `one`. -/
def expNormal (b x : GTerm TSig) : Bool :=
  !isExp S b && decide (b ≠ .func S.neutral []) && decide (x ≠ .func S.one [])

/-- Tamarin's ↓-normal instances of the construction rules of the DH group. -/
def normalApp (g : TSig.FunSym) (args : List (GTerm TSig)) : Bool :=
  match args with
  | [a, b] => if g = S.mult then multNormal S a b else if g = S.exp then expNormal S a b else true
  | [a] => if g = S.inv then invNormal S a else true
  | _ => true

/-- The deconstruction rules Tamarin has a variant for: at the base of `exp`, of an
exponentiation; at `inv`, of an inverse. -/
def admits (g : TSig.FunSym) (i : Nat) (t : GTerm TSig) (_keys : List (GTerm TSig)) : Bool :=
  i == 0 && ((decide (g = S.exp) && isExp S t) || (decide (g = S.inv) && isInv S t))

variable {S}

theorem isExp_iff {t : GTerm TSig} : isExp S t = true ↔ Spine.IsApp S.exp t := by
  constructor
  · intro h
    match t, h with
    | .func g [b, x], h =>
        simp only [isExp, decide_eq_true_eq] at h
        exact ⟨b, x, by rw [h]⟩
  · rintro ⟨b, x, rfl⟩
    simp [isExp]

theorem isInv_iff {t : GTerm TSig} : isInv S t = true ↔ ∃ a, t = .func S.inv [a] := by
  constructor
  · intro h
    match t, h with
    | .func g [a], h =>
        simp only [isInv, decide_eq_true_eq] at h
        exact ⟨a, by rw [h]⟩
  · rintro ⟨a, rfl⟩
    simp [isInv]

end Tests

/-- **The tests of normal deduction under Diffie–Hellman**, for the theory symbols `inT`. -/
def deduction (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) :
    TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp S
  admits := admits S
  single := [S.exp]

/-! ## Reduced bags -/

section Bags

variable {mult inv one : TSig.FunSym}

theorem Reduced.swap {X : SBag TSig} (h : Reduced X) : Reduced X.swap :=
  ⟨h.sorted₂, h.sorted₁, fun x => (h.disjoint x).symm⟩

theorem reduced_singleton (t : GTerm TSig) : Reduced (([t], []) : SBag TSig) :=
  reduced_of_sorted_nil (List.pairwise_singleton _ _)

theorem reduced_nil : Reduced (([], []) : SBag TSig) := reduced_of_sorted_nil sorted_nil

/-- The group normal form of the bag of one atom is the atom. -/
theorem gNF_singleton (t : GTerm TSig) : gNF mult inv one ([t], []) = t := by
  rw [gNF_of_reduced (reduced_singleton t)]
  rfl

/-- The group normal form of the empty bag is `one`. -/
theorem gNF_nil : gNF mult inv one (([], []) : SBag TSig) = .func one [] := by
  rw [gNF_of_reduced reduced_nil]
  rfl

/-- The bag of the group normal form of a bag of atoms is reduced, and it is the group normal
form of its own bag. -/
theorem bag_gNF {X : SBag TSig} (hX : ∀ v, InBag v X → IsGAtom mult inv one v) :
    Reduced (gflat mult inv one (gNF mult inv one X)) ∧
      gNF mult inv one (gflat mult inv one (gNF mult inv one X)) = gNF mult inv one X := by
  rw [gflat_gNF hX]
  exact ⟨reduced_nfPair X, gNF_congr fun x => gcoef_nfPair x X⟩

/-- A term is a binary `mult`, a unary `inv`, `one`, or a group atom. -/
theorem group_cases (mult inv one : TSig.FunSym) (t : GTerm TSig) :
    (∃ a b, t = .func mult [a, b]) ∨ (∃ a, t = .func inv [a]) ∨ t = .func one [] ∨
      IsGAtom mult inv one t :=
  gInduction (mult := mult) (inv := inv) (one := one)
    (motive := fun t => (∃ a b, t = .func mult [a, b]) ∨ (∃ a, t = .func inv [a]) ∨
      t = .func one [] ∨ IsGAtom mult inv one t)
    (fun a b _ _ => .inl ⟨a, b, rfl⟩) (fun a _ => .inr (.inl ⟨a, rfl⟩)) (.inr (.inr (.inl rfl)))
    (fun _ ht => .inr (.inr (.inr ht))) t

/-- A comb of two or more elements is a `mult` node. -/
theorem encode_isApp {L : List (GTerm TSig)} (h : 2 ≤ L.length) :
    Spine.IsApp mult (encode mult one L) := by
  match L, h with
  | c :: d :: ds, _ =>
      have hne : d :: ds ≠ [] := by simp
      rw [ACU.encode_cons, ← List.dropLast_append_getLast hne, Spine.rebuild_append_one]
      exact ⟨_, _, rfl⟩

/-- **The comb list of a product in which at most one factor has a denominator**: where the
numerators and the denominators of the factors add up to the product's, and one of the factors
has no denominator, the list the product's Lankford normal form combs (`gList`) is a permutation
of the two lists the factors' combs are.  With two denominators it would not be: the product has
one inverse, `inv(y₁·y₂)`, where the factors have `inv(y₁)` and `inv(y₂)`. -/
theorem gList_perm_of_add {P Q Pa Qa Pb Qb : List (GTerm TSig)} (hP : P.Perm (Pa ++ Pb))
    (hQ : Q.Perm (Qa ++ Qb)) (hden : Qa = [] ∨ Qb = []) (hsQ : Sorted Q) (hsQa : Sorted Qa)
    (hsQb : Sorted Qb) :
    (gList mult inv one P Q).Perm (gList mult inv one Pa Qa ++ gList mult inv one Pb Qb) := by
  rcases hden with rfl | rfl
  · -- the first factor has no denominator: the product's is the second's
    rw [List.nil_append] at hQ
    rw [sorted_eq_of_perm hsQ hsQb hQ, gList_nil]
    cases Qb with
    | nil => simpa using hP
    | cons q qs =>
        rw [gList_cons, gList_cons]
        exact (perm_sortedInsert _ P).trans ((hP.cons _).trans
          (List.perm_middle.symm.trans ((perm_sortedInsert _ Pb).symm.append_left Pa)))
  · -- the second factor has no denominator: the product's is the first's
    rw [List.append_nil] at hQ
    rw [sorted_eq_of_perm hsQ hsQa hQ, gList_nil]
    cases Qa with
    | nil => simpa using hP
    | cons q qs =>
        rw [gList_cons, gList_cons]
        exact (perm_sortedInsert _ P).trans ((hP.cons _).trans
          ((perm_sortedInsert _ Pa).symm.append_right Pb))

end Bags

/-! ## The normal forms of a carrier -/

namespace DHCarrier

variable {T : GTheory Sig} {e m i o n : Sig.FunSym}

theorem mult_ne_inv (h : DHCarrier T e m i o n) : m ≠ i := h.syms.mult_ne_inv
theorem exp_ne_mult (h : DHCarrier T e m i o n) : e ≠ m := h.syms.exp_ne_mult
theorem exp_ne_inv (h : DHCarrier T e m i o n) : e ≠ i := h.syms.exp_ne_inv
theorem exp_ne_one (h : DHCarrier T e m i o n) : e ≠ o := h.syms.exp_ne_one
theorem inv_ne_one (h : DHCarrier T e m i o n) : i ≠ o := h.syms.inv_ne_one

/-- **A normal form is the group normal form of its own signed bag, which is reduced.** -/
theorem normal_bag (h : DHCarrier T e m i o n) {t : Sig.GTerm} (ht : T.normTerm t = t) :
    Reduced (gflat m i o t) ∧ gNF m i o (gflat m i o t) = t := by
  rcases group_cases m i o t with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | rfl | hat
  · have heq : (.func m [a, b] : Sig.GTerm) =
        gNF m i o (gadd (gflat m i o (T.normTerm a)) (gflat m i o (T.normTerm b))) := by
      rw [← ht, h.mul_eq]; rfl
    rw [heq]
    exact bag_gNF (atoms_gadd_gflat _ _)
  · have heq : (.func i [a] : Sig.GTerm) = gNF m i o (gflat m i o (T.normTerm a)).swap := by
      rw [← ht, h.inv_eq]; rfl
    rw [heq]
    exact bag_gNF (atoms_swap_gflat _)
  · rw [gflat_one]
    exact ⟨reduced_nil, gNF_nil⟩
  · rw [gflat_atom hat]
    exact ⟨reduced_singleton t, gNF_singleton t⟩

/-- **Two normal forms with the same signed bags, up to arrangement, are one.** -/
theorem ext_perm (h : DHCarrier T e m i o n) {s t : Sig.GTerm} (hs : T.normTerm s = s)
    (ht : T.normTerm t = t) (h₁ : (gflat m i o s).1.Perm (gflat m i o t).1)
    (h₂ : (gflat m i o s).2.Perm (gflat m i o t).2) : s = t := by
  rw [← (h.normal_bag hs).2, ← (h.normal_bag ht).2]
  exact gNF_congr fun x => by rw [gcoef, gcoef, h₁.count_eq, h₂.count_eq]

/-- A normal form with the empty bag is `one`. -/
theorem eq_one_of_bag (h : DHCarrier T e m i o n) {t : Sig.GTerm} (ht : T.normTerm t = t)
    (hb : gflat m i o t = ([], [])) : t = .func o [] := by
  rw [← (h.normal_bag ht).2, hb]
  exact gNF_nil

/-- The product of two normal forms is the group product. -/
theorem mul_normal (h : DHCarrier T e m i o n) {a b : Sig.GTerm} (ha : T.normTerm a = a)
    (hb : T.normTerm b = b) : T.normTerm (.func m [a, b]) = gmul m i o a b := by
  rw [h.mul_eq, ha, hb]

/-- The inverse of a normal form is the group inverse. -/
theorem inv_normal (h : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : T.normTerm a = a) :
    T.normTerm (.func i [a]) = ginv m i o a := by
  rw [h.inv_eq, ha]

/-- **In a product in which nothing cancels, the bags add up.** -/
theorem gflat_mul_perm (h : DHCarrier T e m i o n) {a b : Sig.GTerm} (ha : T.normTerm a = a)
    (hb : T.normTerm b = b)
    (h₁ : ∀ x ∈ (gflat m i o a).1, x ∉ (gflat m i o b).2)
    (h₂ : ∀ x ∈ (gflat m i o b).1, x ∉ (gflat m i o a).2) :
    (gflat m i o (gmul m i o a b)).1.Perm ((gflat m i o a).1 ++ (gflat m i o b).1) ∧
      (gflat m i o (gmul m i o a b)).2.Perm ((gflat m i o a).2 ++ (gflat m i o b).2) := by
  have hA := (h.normal_bag ha).1
  have hB := (h.normal_bag hb).1
  rw [gmul, gflat_gNF (atoms_gadd_gflat a b)]
  have key : ∀ x, List.count x (nfPair (gadd (gflat m i o a) (gflat m i o b))).1 =
        List.count x ((gflat m i o a).1 ++ (gflat m i o b).1) ∧
      List.count x (nfPair (gadd (gflat m i o a) (gflat m i o b))).2 =
        List.count x ((gflat m i o a).2 ++ (gflat m i o b).2) := by
    intro x
    obtain ⟨c₁, c₂⟩ := count_nfPair x (gadd (gflat m i o a) (gflat m i o b))
    rw [c₁, c₂]
    simp only [gadd_fst, gadd_snd, List.count_append]
    have d₁ := hA.disjoint x
    have d₂ := hB.disjoint x
    have d₃ : List.count x (gflat m i o a).1 = 0 ∨ List.count x (gflat m i o b).2 = 0 := by
      by_cases hx : x ∈ (gflat m i o a).1
      · exact .inr (List.count_eq_zero.mpr (h₁ x hx))
      · exact .inl (List.count_eq_zero.mpr hx)
    have d₄ : List.count x (gflat m i o b).1 = 0 ∨ List.count x (gflat m i o a).2 = 0 := by
      by_cases hx : x ∈ (gflat m i o b).1
      · exact .inr (List.count_eq_zero.mpr (h₂ x hx))
      · exact .inl (List.count_eq_zero.mpr hx)
    omega
  exact ⟨List.perm_iff_count.mpr fun x => (key x).1, List.perm_iff_count.mpr fun x => (key x).2⟩

/-- The bag of the inverse of a normal form is its bag, swapped. -/
theorem gflat_inv_normal (h : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : T.normTerm a = a) :
    gflat m i o (ginv m i o a) = (gflat m i o a).swap := by
  rw [ginv, gflat_gNF (atoms_swap_gflat a), nfPair_of_reduced (h.normal_bag ha).1.swap]

/-- **The inverse of a normal form with a numerator and no denominator is an `inv` node.** -/
theorem inv_of_numerator (h : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : T.normTerm a = a)
    (h₁ : (gflat m i o a).1 ≠ []) (h₂ : (gflat m i o a).2 = []) :
    ginv m i o a = .func i [a] := by
  obtain ⟨hred, hnf⟩ := h.normal_bag ha
  rw [ginv]
  generalize gflat m i o a = X at hred hnf h₁ h₂
  obtain ⟨P, Q⟩ := X
  simp only at h₁ h₂
  subst h₂
  have ha' : a = encode m o P := by
    rw [← hnf, gNF_of_reduced hred]
    rfl
  rw [gNF_of_reduced hred.swap]
  match P, h₁ with
  | p :: ps, _ =>
      rw [ha']
      rfl

/-- **A normal `inv` node has no numerator**: a Lankford normal form with a numerator and a
denominator is a product. -/
theorem inv_numerator_nil (h : DHCarrier T e m i o n) {x : Sig.GTerm}
    (ht : T.normTerm (.func i [x]) = .func i [x]) : (gflat m i o (.func i [x])).1 = [] := by
  have hg := h.eq_genc_gflat (f := i) (args := [x]) (.inr ⟨rfl, rfl⟩) ht
  have hatoms : ∀ v ∈ (gflat m i o (.func i [x])).1, IsGAtom m i o v :=
    fun v hv => isGAtom_of_inBag (.inl hv)
  generalize gflat m i o (.func i [x]) = X at hg hatoms
  obtain ⟨P, Q⟩ := X
  simp only at hg hatoms ⊢
  -- the comb of the normal form has one element, the `inv` node
  have hlen : (gList m i o P Q).length < 2 := by
    by_contra hge
    obtain ⟨a, b, hab⟩ := encode_isApp (mult := m) (one := o) (Nat.le_of_not_lt hge)
    rw [genc_def, hab] at hg
    simp only [GTerm.func.injEq] at hg
    exact h.mult_ne_inv hg.1.symm
  match Q, hlen, hg with
  | [], hlen, hg =>
      match P, hlen, hg, hatoms with
      | [], _, _, _ => rfl
      | [p], _, hg, hatoms =>
          have hp : p = .func i [x] := by
            rw [hg]; rfl
          exact absurd hp.symm ((hatoms p (by simp)).2.1 x).symm
  | q :: qs, hlen, _ =>
      rw [gList_cons, sortedInsert_length] at hlen
      match P, hlen with
      | [], _ => rfl

/-- **What a normal product is**: the bags of its factors add up, and it is a `mult` node. -/
theorem normal_mult (h : DHCarrier T e m i o n) {a b : Sig.GTerm} (ha : T.normTerm a = a)
    (hb : T.normTerm b = b) (hn : multNormal h.syms a b = true) :
    ((gflat m i o (gmul m i o a b)).1.Perm ((gflat m i o a).1 ++ (gflat m i o b).1) ∧
      (gflat m i o (gmul m i o a b)).2.Perm ((gflat m i o a).2 ++ (gflat m i o b).2)) ∧
      Spine.IsApp m (gmul m i o a b) := by
  simp only [multNormal, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
    List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
  obtain ⟨⟨⟨⟨ha1, hb1⟩, hden⟩, hc₁⟩, hc₂⟩ := hn
  have hperm := h.gflat_mul_perm ha hb hc₁ hc₂
  refine ⟨hperm, ?_⟩
  have hnorm : T.normTerm (gmul m i o a b) = gmul m i o a b := by
    rw [← h.mul_normal ha hb, T.normTerm_idempotent]
  -- neither factor has the empty bag
  have hA : gflat m i o a ≠ ([], []) := fun hA => ha1 (h.eq_one_of_bag ha hA)
  have hB : gflat m i o b ≠ ([], []) := fun hB => hb1 (h.eq_one_of_bag hb hB)
  generalize gflat m i o a = A at hperm hden hA
  generalize gflat m i o b = B at hperm hden hB
  obtain ⟨A₁, A₂⟩ := A
  obtain ⟨B₁, B₂⟩ := B
  simp only at hperm hden
  rcases group_cases m i o (gmul m i o a b) with ⟨x, y, hxy⟩ | ⟨x, hx⟩ | hone | hat
  · exact ⟨x, y, hxy⟩
  · -- an `inv` node has no numerator: both factors would have a denominator
    exfalso
    rw [hx] at hnorm hperm
    rw [h.inv_numerator_nil hnorm] at hperm
    have h1 := hperm.1.symm.eq_nil
    simp only [List.append_eq_nil_iff] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases hden with rfl | rfl
    · exact hA rfl
    · exact hB rfl
  · exfalso
    rw [hone, gflat_one] at hperm
    have h1 := hperm.1.symm.eq_nil
    have h2 := hperm.2.symm.eq_nil
    simp only [List.append_eq_nil_iff] at h1 h2
    exact hA (by rw [h1.1, h2.1])
  · -- an atom has one atom: one of the factors would have none
    exfalso
    rw [gflat_atom hat] at hperm
    have h2 := hperm.2.symm.eq_nil
    simp only [List.append_eq_nil_iff] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hl := hperm.1.length_eq
    match A₁, B₁, hl with
    | [], _, _ => exact hA rfl
    | _ :: _, [], _ => exact hB rfl
    | _ :: _, _ :: _, hl =>
        simp only [List.length_cons, List.length_nil, List.length_append] at hl
        omega

/-- **The bag of a normal form at `mult` is the list its Lankford normal form combs**
(`gList`): the numerator's atoms, with the inverse of the comb of the denominator inserted where
it sorts.  A normal form other than `one` is the comb of that list, and no element of the list is
a product, so the AC engine reads it back as the bag (`AC.bag`). -/
theorem bag_normal (h : DHCarrier T e m i o n) {t : Sig.GTerm} (ht : T.normTerm t = t)
    (h1 : t ≠ .func o []) : AC.bag m t = gList m i o (gflat m i o t).1 (gflat m i o t).2 := by
  obtain ⟨hred, hnf⟩ := h.normal_bag ht
  have hP : ∀ v ∈ (gflat m i o t).1, IsGAtom m i o v := fun v hv => isGAtom_of_inBag (.inl hv)
  have henc : encode m o (gList m i o (gflat m i o t).1 (gflat m i o t).2) = t := by
    rw [← genc_def, ← gNF_of_reduced hred]
    exact hnf
  have hatoms := gList_acuAtoms (Q := (gflat m i o t).2) hP
  generalize gList m i o (gflat m i o t).1 (gflat m i o t).2 = L at henc hatoms ⊢
  match L, henc, hatoms with
  | [], henc, _ => exact absurd (henc.symm.trans ACU.encode_nil) h1
  | c :: cs, henc, hatoms =>
      subst henc
      rw [AC.bag, ACU.encode_cons, Spine.spineOf_rebuild m (hatoms c (by simp)).1]

/-- **A normal product is its own normal form up to the arrangement of its factors**: where the
carrier's AC canonicalization is the AC engine at `mult` (`hac`), and the normal forms `a` and `b`
meet `multNormal` (neither is `one`, at most one has a denominator, nothing cancels), the normal
form of `mult(a, b)` is the canonical arrangement of `mult(a, b)`.  Both are combs of the sorted
bag of the factors of `a` and `b`: the normal form's bags add up (`normal_mult`), so its comb list
is a permutation of the factors' (`gList_perm_of_add`, `bag_normal`), and it is AC-canonical, as
every normal form is (`ACCanonical.normal`); so the AC engine sorts both alike
(`AC.acTop_ac_congr`).  Under the DH monoid's terms the same holds without the condition on
denominators. -/
theorem normal_mult_acCanon (h : DHCarrier T e m i o n)
    (hac : ∀ t, T.acCanon t = AC.acNorm (AC.acSpec₁ m) t) {a b : Sig.GTerm}
    (ha : T.normTerm a = a) (hb : T.normTerm b = b) (hn : multNormal h.syms a b = true) :
    T.normTerm (.func m [a, b]) = T.acCanon (.func m [a, b]) := by
  have hd : (AC.acSpec₁ m : AC.ACSpec Sig.toGTermSignature).declFor m = some ⟨m⟩ := by
    rw [AC.declFor_acSpec₁]
    simp
  -- every normal form is AC-canonical
  have hcanon : ∀ t, T.normTerm t = t → AC.Canon (AC.acSpec₁ m) t := fun t ht => by
    have hn := T.acCanon_law.normal t
    rw [ht, hac] at hn
    exact AC.canon_of_isNormalized _ hn
  obtain ⟨⟨hp₁, hp₂⟩, x, y, hxy⟩ := h.normal_mult ha hb hn
  have hmul := h.mul_normal ha hb
  have hg : T.normTerm (gmul m i o a b) = gmul m i o a b := by
    rw [← hmul, T.normTerm_idempotent]
  simp only [multNormal, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
    List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hn
  obtain ⟨⟨⟨⟨ha1, hb1⟩, hden⟩, -⟩, -⟩ := hn
  -- the bags at `mult` of the two factors and of the product
  have hga := h.bag_normal ha ha1
  have hgb := h.bag_normal hb hb1
  have hgg := h.bag_normal hg (by
    rw [hxy]
    intro heq
    injection heq with h1
    exact h.syms.mult_ne_one h1)
  have hperm := gList_perm_of_add (mult := m) (inv := i) (one := o) hp₁ hp₂ hden
    (h.normal_bag hg).1.sorted₂ (h.normal_bag ha).1.sorted₂ (h.normal_bag hb).1.sorted₂
  have hperm' : (AC.bag m (gmul m i o a b)).Perm (AC.bag m a ++ AC.bag m b) := by
    rw [hgg, hga, hgb]
    exact hperm
  -- the canonical arrangement of `mult(a, b)`, at canonical arguments
  rw [hmul, hac, AC.acNorm_func]
  simp only [List.map_cons, List.map_nil]
  rw [AC.canon_norm_eq _ a (hcanon a ha), AC.canon_norm_eq _ b (hcanon b hb)]
  -- the normal form is an application of `mult`, which the AC engine fixes
  have hcg := hcanon _ hg
  rw [hxy] at hcg hperm'
  obtain ⟨hargs, hfix⟩ := (AC.canon_func _ _ _).mp hcg
  have hbag := AC.bag_acTop_ac _ hd (hargs x (by simp)) (hargs y (by simp))
  rw [hfix] at hbag
  rw [hxy, ← hfix]
  refine AC.acTop_ac_congr _ hd (insertAll_canon ?_)
  have h0 := (insertAll_perm (AC.bag m x ++ AC.bag m y) []).symm
  rw [List.append_nil, ← hbag] at h0
  exact h0.trans hperm'

/-- **What a normal inverse is**: the `inv` node of its argument. -/
theorem normal_inv (h : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : T.normTerm a = a)
    (hn : invNormal h.syms a = true) : ginv m i o a = .func i [a] := by
  simp only [invNormal, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.isEmpty_iff] at hn
  exact h.inv_of_numerator ha hn.1 hn.2

/-- **What a normal exponentiation is**: the `exp` node of its arguments. -/
theorem normal_exp (h : DHCarrier T e m i o n) {b x : Sig.GTerm} (hb : T.normTerm b = b)
    (hx : T.normTerm x = x) (hn : expNormal h.syms b x = true) :
    T.normTerm (.func e [b, x]) = .func e [b, x] := by
  simp only [expNormal, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hn
  obtain ⟨⟨hne, hbn⟩, hx1⟩ := hn
  rw [h.exp_eq, hb, hx]
  refine expTop_other hx1 hbn fun happ => ?_
  rw [← isExp_iff (S := h.syms), hne] at happ
  cases happ

end DHCarrier

/-! ## A normal application lies on the theory's layer -/

/-- **What the criterion asks of the theory symbols** `inT` of a registry over the DH group at
`S`: they are the five symbols, with their arities.  Decided by the kernel. -/
def symbolsOkB (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) : Bool :=
  decide (Sig.funArity S.exp = 2) && decide (Sig.funArity S.mult = 2) &&
    decide (Sig.funArity S.inv = 1) && decide (Sig.funArity S.one = 0) &&
    decide (Sig.funArity S.neutral = 0) &&
    inT S.exp && inT S.mult && inT S.inv && inT S.one && inT S.neutral &&
    Sig.funSymbols.all fun g => !inT g || decide (g ∈ [S.exp, S.mult, S.inv, S.one, S.neutral])

/-- `symbolsOkB`, as facts. -/
structure SymbolsOk (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) : Prop where
  arity_exp : Sig.funArity S.exp = 2
  arity_mult : Sig.funArity S.mult = 2
  arity_inv : Sig.funArity S.inv = 1
  arity_one : Sig.funArity S.one = 0
  arity_neutral : Sig.funArity S.neutral = 0
  exp : inT S.exp = true
  mult : inT S.mult = true
  inv : inT S.inv = true
  one : inT S.one = true
  neutral : inT S.neutral = true
  only : ∀ g, inT g = true → g = S.exp ∨ g = S.mult ∨ g = S.inv ∨ g = S.one ∨ g = S.neutral

theorem symbolsOk_of {S : Symbols Sig.toGTermSignature} {inT : Sig.FunSym → Bool}
    (h : symbolsOkB S inT = true) : SymbolsOk S inT := by
  simp only [symbolsOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun g hg => ?_⟩
  rcases h11 g (Sig.funSymbols_complete g) with h | h
  · rw [hg] at h; cases h
  · exact h

/-- **A normal application at a symbol of the DH group lies on the theory's layer**: it is an
application of `mult`, `inv` or `exp`, or one of the two constants. -/
theorem onLayer_of_normalApp {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
    (hT : DHCarrier T S.exp S.mult S.inv S.one S.neutral) {inT : Sig.FunSym → Bool}
    (hok : SymbolsOk S inT) (g : Sig.FunSym) (args : List Sig.GTerm) (hg : inT g = true)
    (hlen : args.length = Sig.funArity g) (hargs : ∀ a ∈ args, T.normTerm a = a)
    (hn : normalApp S g args = true) : onLayer inT (T.normTerm (.func g args)) = true := by
  rcases hok.only g hg with rfl | rfl | rfl | rfl | rfl
  · rw [hok.arity_exp] at hlen
    match args, hlen with
    | [b, x], _ =>
        have hn' : expNormal S b x = true := by
          simpa [normalApp, S.exp_ne_mult] using hn
        rw [hT.normal_exp (hargs b (by simp)) (hargs x (by simp)) hn']
        exact hok.exp
  · rw [hok.arity_mult] at hlen
    match args, hlen with
    | [a, b], _ =>
        have hn' : multNormal S a b = true := by simpa [normalApp] using hn
        rw [hT.mul_normal (hargs a (by simp)) (hargs b (by simp))]
        obtain ⟨x, y, hxy⟩ := (hT.normal_mult (hargs a (by simp)) (hargs b (by simp)) hn').2
        rw [hxy]
        exact hok.mult
  · rw [hok.arity_inv] at hlen
    match args, hlen with
    | [a], _ =>
        have hn' : invNormal S a = true := by simpa [normalApp] using hn
        rw [hT.inv_normal (hargs a (by simp)), hT.normal_inv (hargs a (by simp)) hn']
        exact hok.inv
  · rw [hok.arity_one] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [hT.one]
    exact hok.one
  · rw [hok.arity_neutral] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [hT.neutral]
    exact hok.neutral

end Tamalean.Theories.DHGroup
