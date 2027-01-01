module

public import Tamalean.Engine.Theory.GroupShapes
public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Proof.Checker.RedundancySlices
public import Tamalean.Metatheory.Theory.SpineSpec
public import Tamalean.Metatheory.Theory.SortedInsertSound
import Mathlib.Tactic.Linarith

/-!
# A carrier with an abelian group, as its closures read it

A carrier with an abelian group at the product `op`, the inverse `i` and the unit `u`
(`GroupCarrier`): at the three symbols its normalizer is the group's (`DHGroup.gmul`, `ginv`), and
its normal forms are the Lankford normal forms of reduced signed bags of atoms.  All of it is about
the three symbols, so a carrier with other theories next to the group has it too.  What follows:

* a normal form's integer coefficients (`DHGroup.coef`) add in a product, change sign in an
  inverse, and determine it (`ext`);
* a normal application at a symbol of the group lands on the group's layer
  (`onLayer_of_normalApp`), and an application that is its own normal form is a normal one
  (`normalApp_of_normal`): the tests of `GroupShapes.lean` accept exactly enough.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (encode)

variable {TSig : GTermSignature} {op i u : TSig.FunSym}

theorem gcoefT_eq (x t : GTerm TSig) : gcoefT op i u x t = coef op i u x t := rfl

/-! ## The factors of a normal form -/

/-- A factor of a Lankford normal form: an atom, or an inverse. -/
def Factor (op i u : TSig.FunSym) (e : GTerm TSig) : Prop :=
  IsGAtom op i u e ∨ ∃ a, e = .func i [a]

theorem gList_factor {P : List (GTerm TSig)} (hP : ∀ v ∈ P, IsGAtom op i u v) :
    ∀ (Q : List (GTerm TSig)), ∀ e ∈ gList op i u P Q, Factor op i u e
  | [], e, he => .inl (hP e he)
  | _ :: _, e, he => by
      rcases sortedInsert_mem he with rfl | h
      · exact .inr ⟨_, rfl⟩
      · exact .inl (hP e h)

theorem Factor.ne_one {e : GTerm TSig} (h : Factor op i u e) : e ≠ .func u [] := by
  rcases h with h | ⟨a, rfl⟩
  · exact h.2.2
  · intro h'; cases h'

theorem Factor.ne_op {e a b : GTerm TSig} (h : Factor op i u e) : e ≠ .func op [a, b] := by
  rcases h with h | ⟨c, rfl⟩
  · exact fun he => h.1 ⟨a, b, he⟩
  · intro h'; cases h'

/-- **A product of factors has no unit for an argument.** -/
theorem encode_eq_op {L : List (GTerm TSig)} (hL : ∀ e ∈ L, Factor op i u e) {a b : GTerm TSig}
    (h : encode op u L = .func op [a, b]) : a ≠ .func u [] ∧ b ≠ .func u [] := by
  induction L using List.reverseRecOn with
  | nil => cases h
  | append_singleton L' x _ =>
      have hx := hL x (by simp)
      cases L' with
      | nil => exact absurd h (hx.ne_op)
      | cons c cs =>
          change Spine.rebuild op c (cs ++ [x]) = _ at h
          rw [Spine.rebuild_append_one] at h
          obtain ⟨-, ha, hb⟩ : op = op ∧ Spine.rebuild op c cs = a ∧ x = b := by
            simpa using h
          refine ⟨?_, hb ▸ hx.ne_one⟩
          rw [← ha]
          induction cs using List.reverseRecOn with
          | nil => exact (hL c (by simp)).ne_one
          | append_singleton ds y _ =>
              rw [Spine.rebuild_append_one]
              intro h'; cases h'

/-- **An inverse written as a product of factors** is that one factor. -/
theorem encode_eq_inv {L : List (GTerm TSig)} {a : GTerm TSig}
    (h : encode op u L = .func i [a]) : L = [.func i [a]] := by
  induction L using List.reverseRecOn with
  | nil => cases h
  | append_singleton L' x _ =>
      cases L' with
      | nil => exact congrArg (·::[]) h
      | cons c cs =>
          change Spine.rebuild op c (cs ++ [x]) = _ at h
          rw [Spine.rebuild_append_one] at h
          cases h

/-- **A normal form that is an inverse** is the inverse of a product of atoms, without a
numerator. -/
theorem genc_eq_inv {P Q : List (GTerm TSig)} (hP : ∀ v ∈ P, IsGAtom op i u v) {a : GTerm TSig}
    (h : genc op i u P Q = .func i [a]) : P = [] ∧ Q ≠ [] ∧ a = encode op u Q := by
  have hL := encode_eq_inv h
  match Q, hL with
  | [], hL =>
      exact absurd (hP _ (by simp [gList] at hL; rw [hL]; simp)) fun hv => hv.2.1 a rfl
  | q :: qs, hL =>
      simp only [gList] at hL
      have hlen := congrArg List.length hL
      rw [sortedInsert_length] at hlen
      obtain rfl : P = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      simp only [sortedInsert_nil, List.cons.injEq, GTerm.func.injEq, true_and, and_true] at hL
      exact ⟨rfl, List.cons_ne_nil _ _, hL.symm⟩

/-! ## The carrier -/

/-- **A carrier with an abelian group** at `op`, `i`, `u`: its normalizer is the group's at the
three symbols, and its normal forms are the Lankford normal forms of reduced signed bags. -/
structure GroupCarrier {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (T : GTheory Sig) (op i u : Sig.FunSym) : Prop where
  mul : ∀ a b, T.normTerm (.func op [a, b]) = gmul op i u (T.normTerm a) (T.normTerm b)
  inv : ∀ a, T.normTerm (.func i [a]) = ginv op i u (T.normTerm a)
  one : T.normTerm (.func u []) = .func u []
  canon : ∀ t, Reduced (gflat op i u (T.normTerm t)) ∧
    genc op i u (gflat op i u (T.normTerm t)).1 (gflat op i u (T.normTerm t)).2 = T.normTerm t

namespace GroupCarrier

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}
  {op i u : Sig.FunSym} (h : GroupCarrier T op i u)
include h

theorem canon_of {t : Sig.GTerm} (ht : T.normTerm t = t) :
    Reduced (gflat op i u t) ∧ genc op i u (gflat op i u t).1 (gflat op i u t).2 = t := by
  have := h.canon t
  rwa [ht] at this

theorem coef_mul {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (x : Sig.GTerm) :
    coef op i u x (T.normTerm (.func op [a, b])) = coef op i u x a + coef op i u x b := by
  rw [h.mul, ha, hb, coef_gmul]

theorem coef_inv {a : Sig.GTerm} (ha : T.normTerm a = a) (x : Sig.GTerm) :
    coef op i u x (T.normTerm (.func i [a])) = - coef op i u x a := by
  rw [h.inv, ha, coef_ginv]

/-- **Two normal forms with the same coefficients are one.** -/
theorem ext {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hc : ∀ x, coef op i u x s = coef op i u x t) : s = t := by
  obtain ⟨rs, es⟩ := h.canon_of hs
  obtain ⟨rt, et⟩ := h.canon_of ht
  rw [← es, ← et, rs.ext rt hc]

/-- A normal form with no coefficient is the unit. -/
theorem eq_one {s : Sig.GTerm} (hs : T.normTerm s = s) (hc : ∀ x, coef op i u x s = 0) :
    s = .func u [] :=
  h.ext hs h.one fun x => by rw [hc, coef_one]

/-- An atom of a normal form has a coefficient. -/
theorem coef_ne_zero {s x : Sig.GTerm} (hs : T.normTerm s = s) (hx : x ∈ gatoms op i u s) :
    coef op i u x s ≠ 0 := by
  have hd := (h.canon_of hs).1.disjoint x
  simp only [gatoms, List.mem_append] at hx
  simp only [coef, gcoef]
  rcases hx with hx | hx <;> rcases hd with hd | hd
  · exact absurd hd (List.count_pos_iff.mpr hx).ne'
  · have := List.count_pos_iff.mpr hx; omega
  · have := List.count_pos_iff.mpr hx; omega
  · exact absurd hd (List.count_pos_iff.mpr hx).ne'

/-- A normal form other than the unit has an atom. -/
theorem gatoms_ne_nil {s : Sig.GTerm} (hs : T.normTerm s = s) (hne : s ≠ .func u []) :
    gatoms op i u s ≠ [] := by
  intro hn
  apply hne
  refine h.eq_one hs fun x => ?_
  simp only [gatoms, List.append_eq_nil_iff] at hn
  simp [coef, gcoef, hn.1, hn.2]

/-- A normal form with a nonzero coefficient at `x` has `x` for an atom. -/
theorem mem_gatoms {s x : Sig.GTerm} (hc : coef op i u x s ≠ 0) : x ∈ gatoms op i u s := by
  simp only [coef, gcoef] at hc
  simp only [gatoms, List.mem_append]
  by_cases h1 : x ∈ (gflat op i u s).1
  · exact .inl h1
  · right
    rw [List.count_eq_zero.mpr h1] at hc
    exact List.count_pos_iff.mp (by omega)

end GroupCarrier

/-- Two integers whose product is not negative have one sign. -/
theorem sign_cases {a b : Int} (h : 0 ≤ a * b) : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  all_goals first
    | (left; constructor <;> omega)
    | (right; constructor <;> omega)
    | (exfalso; nlinarith)

/-- The coefficients of an atom: one at itself. -/
theorem coef_atom {a : GTerm TSig} (ha : IsGAtom op i u a) (x : GTerm TSig) :
    coef op i u x a = if x = a then 1 else 0 := by
  simp only [coef, gcoef, gflat_atom ha, List.count_singleton, List.count_nil]
  by_cases hx : x = a
  · subst hx; simp
  · simp [hx, Ne.symm hx]

/-- A term off the layer of the group is an atom. -/
theorem isGAtom_of_offLayer {Sig : GProtocolSignature} {op i u : Sig.FunSym} {t : Sig.GTerm}
    (h : onLayer (groupSymbols op i u) t = false) : IsGAtom op i u t := by
  cases t with
  | metaVar e => exact e.elim
  | fresh n => exact isGAtom_fresh n
  | const c => exact isGAtom_const c
  | func f args =>
      simp only [onLayer, groupSymbols, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨fun ⟨a, b, he⟩ => h1 (by cases he; rfl), fun a he => h2 (by cases he; rfl),
        fun he => h3 (by cases he; rfl)⟩

namespace GroupCarrier

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}
  {op i u : Sig.FunSym} (h : GroupCarrier T op i u)
include h

/-- **A normal application at a symbol of the group lands on its layer.** -/
theorem onLayer_of_normalApp (hop : Sig.funArity op = 2) (hi : Sig.funArity i = 1)
    (hu : Sig.funArity u = 0) (g : Sig.FunSym) (args : List Sig.GTerm)
    (hg : groupSymbols op i u g = true) (hlen : args.length = Sig.funArity g)
    (hargs : ∀ a ∈ args, T.normTerm a = a) (hn : normalApp op i u g args = true) :
    onLayer (groupSymbols op i u) (T.normTerm (.func g args)) = true := by
  have hiop : i ≠ op := fun he => by rw [he, hop] at hi; cases hi
  have huop : u ≠ op := fun he => by rw [he, hop] at hu; cases hu
  have hui : u ≠ i := fun he => by rw [he, hi] at hu; cases hu
  have hr := T.normTerm_idempotent (.func g args)
  by_contra hoff
  simp only [Bool.not_eq_true] at hoff
  have hat := isGAtom_of_offLayer hoff
  have hself := coef_atom hat
  simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
  rcases hg with (hg | hg) | hg <;> subst g
  · rw [hop] at hlen
    match args, hlen with
    | [a, b], _ =>
        have ha := hargs a (by simp)
        have hb := hargs b (by simp)
        simp only [normalApp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, noCancel, List.all_eq_true, decide_eq_true_eq] at hn
        obtain ⟨⟨hau, hbu⟩, hnc⟩ := hn
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (h.gatoms_ne_nil ha hau)
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (h.gatoms_ne_nil hb hbu)
        have cx := h.coef_ne_zero ha hx
        have cy := h.coef_ne_zero hb hy
        -- no cancellation: an atom of `a` or of `b` has its coefficient in the product
        have keep : ∀ z, coef op i u z a * coef op i u z b ≥ 0 := by
          intro z
          by_cases hz : z ∈ gatoms op i u a
          · exact hnc z hz
          · have : coef op i u z a = 0 := by
              by_contra hne; exact hz (h.mem_gatoms hne)
            simp [this]
        have px := h.coef_mul ha hb x
        have py := h.coef_mul ha hb y
        rw [hself] at px py
        rcases sign_cases (keep x) with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
          rcases sign_cases (keep y) with ⟨k3, k4⟩ | ⟨k3, k4⟩ <;>
          · by_cases h1 : x = T.normTerm (.func op [a, b])
            · by_cases h2 : y = T.normTerm (.func op [a, b])
              · have hxy : x = y := h1.trans h2.symm
                subst hxy
                rw [ite_eq_left h1] at px
                omega
              · rw [ite_eq_right h2] at py
                omega
            · rw [ite_eq_right h1] at px
              omega
  · rw [hi] at hlen
    match args, hlen with
    | [a], _ =>
        have ha := hargs a (by simp)
        simp only [normalApp, ↓reduceIte, positive, Bool.and_eq_true, List.isEmpty_iff,
          Bool.not_eq_true', List.isEmpty_eq_false_iff] at hn
        obtain ⟨h2, h1⟩ := hn
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h1
        have px := h.coef_inv ha (T.normTerm (.func i [a]))
        rw [hself, ite_eq_left rfl] at px
        have : coef op i u (T.normTerm (.func i [a])) a ≥ 0 := by
          simp [coef, gcoef, h2]
        omega
  · rw [hu] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [h.one] at hoff
    simp [onLayer, groupSymbols] at hoff

/-- **An application of a symbol of the group that is its own normal form is a normal
application.** -/
theorem normalApp_of_normal (hop : Sig.funArity op = 2) (hi : Sig.funArity i = 1)
    (hu : Sig.funArity u = 0) (g : Sig.FunSym) (args : List Sig.GTerm)
    (hg : groupSymbols op i u g = true)
    (ht : T.normTerm (.func g args) = .func g args) : normalApp op i u g args = true := by
  have hiop : i ≠ op := fun he => by rw [he, hop] at hi; cases hi
  have huop : u ≠ op := fun he => by rw [he, hop] at hu; cases hu
  have hui : u ≠ i := fun he => by rw [he, hi] at hu; cases hu
  obtain ⟨hred, henc⟩ := h.canon_of ht
  have hatP : ∀ v ∈ (gflat op i u (.func g args)).1, IsGAtom op i u v :=
    fun v hv => isGAtom_of_inBag (.inl hv)
  have hatQ : ∀ v ∈ (gflat op i u (.func g args)).2, IsGAtom op i u v :=
    fun v hv => isGAtom_of_inBag (.inr hv)
  simp only [groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
  rcases hg with (hg | hg) | hg <;> subst g
  · match args with
    | [a, b] =>
        simp only [normalApp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, noCancel, List.all_eq_true, decide_eq_true_eq]
        have hne := encode_eq_op (gList_factor hatP _) henc
        refine ⟨hne, fun x _ => ?_⟩
        have hd := hred.disjoint x
        simp only [gflat_mult, gadd_fst, gadd_snd, List.count_append] at hd
        simp only [gcoefT_eq, coef, gcoef]
        rcases hd with hd | hd
        · have h1 : (gflat op i u a).1.count x = 0 := by omega
          have h2 : (gflat op i u b).1.count x = 0 := by omega
          rw [h1, h2]; push_cast; nlinarith [Nat.zero_le ((gflat op i u a).2.count x),
            Nat.zero_le ((gflat op i u b).2.count x)]
        · have h1 : (gflat op i u a).2.count x = 0 := by omega
          have h2 : (gflat op i u b).2.count x = 0 := by omega
          rw [h1, h2]; push_cast; nlinarith [Nat.zero_le ((gflat op i u a).1.count x),
            Nat.zero_le ((gflat op i u b).1.count x)]
    | [] => simp [normalApp]
    | [_] => simp [normalApp, hiop.symm]
    | _ :: _ :: _ :: _ => simp [normalApp]
  · match args with
    | [a] =>
        simp only [normalApp, ↓reduceIte, positive, Bool.and_eq_true, List.isEmpty_iff,
          Bool.not_eq_true', List.isEmpty_eq_false_iff]
        obtain ⟨hP, hQ, ha⟩ := genc_eq_inv hatP henc
        have hQat : ∀ v ∈ (gflat op i u (.func i [a])).2, IsGAtom op i u v := hatQ
        rw [ha, gflat_encode_atoms hQat]
        exact ⟨rfl, hQ⟩
    | [] => simp [normalApp]
    | [_, _] => simp [normalApp, hiop]
    | _ :: _ :: _ :: _ => simp [normalApp]
  · match args with
    | [] => simp [normalApp]
    | [_] => simp [normalApp, hui]
    | [_, _] => simp [normalApp, huop]
    | _ :: _ :: _ :: _ => simp [normalApp]

/-- **A normal inverse is its own normal form**: the inverse of a normal product of atoms without
an inverse. -/
theorem normal_inv {a : Sig.GTerm} (ha : T.normTerm a = a) (hn : positive op i u a = true) :
    T.normTerm (.func i [a]) = .func i [a] := by
  simp only [positive, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hn
  obtain ⟨hred, hnf⟩ := h.canon_of ha
  rw [h.inv, ha, ginv]
  generalize gflat op i u a = X at hred hnf hn
  obtain ⟨P, Q⟩ := X
  obtain ⟨hQ, hP⟩ := hn
  simp only at hP hQ
  subst hQ
  have ha' : a = encode op u P := by rw [← hnf]; rfl
  rw [gNF_of_reduced ⟨hred.sorted₂, hred.sorted₁, fun x => (hred.disjoint x).symm⟩]
  match P, hP with
  | p :: ps, _ => rw [ha']; rfl

end GroupCarrier

end Tamalean.Metatheory.Theories.Group
