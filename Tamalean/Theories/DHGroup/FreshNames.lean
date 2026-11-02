module

import Tamalean.Theories.DHGroup.DeductionOrder
public import Tamalean.Theories.DHGroup.Composable
public import Tamalean.Theories.DHGroup.DeductionClosure
public import Tamalean.Core.Proof.Checker.RedundancyDeductionOrder
import Tamalean.Theories.DHMonoid.NormalizeSpec

/-!
# Fresh names under Diffie–Hellman

What the Diffie–Hellman group supplies for deconstruction before construction with fresh names
(`DeductionOrder.FreshRequirements`, `RedundancyDeductionOrder.lean`), where the first pass builds
a term without a fresh name from public names instead of concluding its `KD`:

* **an application of a symbol of the group that is its own normal form is a normal
  application** (`DHCarrier.normalApp_of_normal`), so the construction of a normal form, one
  application at a time, meets normal deduction: an exponentiation's base is no exponentiation
  and not `DH-neutral`, and its exponent is not `one` (`dh_irreducible_args`,
  `dh_tower_reducible`); an inverse's argument has a numerator and no denominator
  (`DHCarrier.inv_numerator_nil`); and a product's factors are not `one`, nothing cancels
  between them, and at most one has a denominator, since the comb of a normal form has the
  inverse of its denominator as one element (`DHCarrier.den_of_normal`);
* **the construction laws of the frontend's carriers** (`constructionLaws_withDestructors`,
  `constructionLaws_withGround`): normalizing a destructor-free, well-formed term gives one,
  without a fresh name when the term has none.  At a constructor the destructor layer is the
  group's normalizer, and the ground layer that or a right-hand side that is a public constant
  or a nullary constructor; the group's normalizer builds applications of its five symbols, at
  their arities, over the atoms of its arguments' bags, which are their subterms
  (`top_closed`).

`DeductionRequirements.freshOrder` assembles the requirements from these, the check of the rules
and the carrier's laws (`FreshNames.Construction`).  The frontend emits them for a model over
`diffie-hellman` with deconstruction before construction (`{registry}DeductionFresh`).
-/

public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization
open Tamalean.Core.Refutation.Leaf (size_arg2_1 size_arg2_2)
open Tamalean.Theories.Xor (encode)
open Tamalean.Theories.DHMonoid (expTop expTop_one expTop_neutral expTop_exp expTop_other)

variable {Sig : GProtocolSignature}

/-! ## A normal form at a symbol of the group is a normal application -/

namespace DHCarrier

variable {T : GTheory Sig} {e m i o n : Sig.FunSym}

/-- **An exponentiation that is its own normal form is a normal exponentiation**: its exponent is
not `one` and its base not `DH-neutral` (`dh_irreducible_args`), and its base is no
exponentiation, which the tower law would merge (`dh_tower_reducible`). -/
theorem expNormal_of_normal (h : DHCarrier T e m i o n) {b x : Sig.GTerm}
    (ht : T.normTerm (.func e [b, x]) = .func e [b, x]) : expNormal h.syms b x = true := by
  have hb : T.normTerm b = b := T.subtermNormal _ b ht (.func (by simp) (.refl b))
  have hx : T.normTerm x = x := T.subtermNormal _ x ht (.func (by simp) (.refl x))
  obtain ⟨hx1, hbn⟩ := dh_irreducible_args h hb hx ht
  have hne : isExp h.syms b = false := by
    cases hbe : isExp h.syms b with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨q, w, rfl⟩ := isExp_iff.mp hbe
        exact dh_tower_reducible h hb hx ht
  simp only [expNormal, hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hbn, hx1⟩

/-- **An inverse that is its own normal form is a normal inverse**: its argument has no
denominator, since a normal `inv` node has no numerator (`inv_numerator_nil`), and has a
numerator, since the inverse of `one` is `one`. -/
theorem invNormal_of_normal (h : DHCarrier T e m i o n) {a : Sig.GTerm}
    (ht : T.normTerm (.func i [a]) = .func i [a]) : invNormal h.syms a = true := by
  have ha : T.normTerm a = a := T.subtermNormal _ a ht (.func (by simp) (.refl a))
  have h2 : (gflat m i o a).2 = [] := by
    have := h.inv_numerator_nil ht
    simpa [gflat_inv] using this
  have h1 : (gflat m i o a).1 ≠ [] := by
    intro h1
    have hone : a = .func o [] := h.eq_one_of_bag ha (Prod.ext h1 h2)
    subst hone
    rw [h.inv_normal ha, ginv, gflat_one] at ht
    have : gNF m i o (([], []) : SBag Sig.toGTermSignature) = .func o [] := gNF_nil
    rw [show (([], []) : SBag Sig.toGTermSignature).swap = ([], []) from rfl, this] at ht
    simp at ht
  simp only [invNormal, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.isEmpty_iff]
  exact ⟨h1, h2⟩

/-- **At most one factor of a product that is its own normal form has a denominator**: the
normal form is the comb of its bag's list (`eq_genc_gflat`), whose one element that is no atom is
the inverse of the denominator; the product's second factor is the comb's last element, and its
first the comb of the others. -/
theorem den_of_normal (h : DHCarrier T e m i o n) {a b : Sig.GTerm}
    (ht : T.normTerm (.func m [a, b]) = .func m [a, b]) :
    (gflat m i o a).2 = [] ∨ (gflat m i o b).2 = [] := by
  have heq := h.eq_genc_gflat (f := m) (args := [a, b]) (.inl ⟨rfl, rfl⟩) ht
  have hflat := gflat_mult (mult := m) (inv := i) (one := o) a b
  generalize hX : gflat m i o (.func m [a, b]) = X at heq hflat
  obtain ⟨P, Q⟩ := X
  have hP : ∀ v ∈ P, IsGAtom m i o v := fun v hv =>
    isGAtom_of_inBag (t := .func m [a, b]) (by rw [hX]; exact .inl hv)
  simp only at heq
  rw [genc_def] at heq
  cases Q with
  | nil =>
      left
      have := congrArg Prod.snd hflat
      simp only [gadd_snd] at this
      exact (List.append_eq_nil_iff.mp this.symm).1
  | cons q qs =>
      rw [gList_cons] at heq
      obtain ⟨P₁, P₂, hP12, hins⟩ :=
        sortedInsert_split (.func i [encode m o (q :: qs)]) P
      rw [hins] at heq
      rcases List.eq_nil_or_concat P₂ with rfl | ⟨L, z, rfl⟩
      · -- the inverse of the denominator is the last element: the first factor has none
        left
        cases P₁ with
        | nil =>
            have : encode m o [GTerm.func i [encode m o (q :: qs)]] =
                .func i [encode m o (q :: qs)] := rfl
            rw [List.nil_append, this] at heq
            exact absurd (GTerm.func.inj heq).1 h.mult_ne_inv
        | cons c cs =>
            rw [encode_append_one (L := c :: cs) (List.cons_ne_nil c cs)] at heq
            obtain ⟨ha', -⟩ := List.cons.inj (GTerm.func.inj heq).2
            rw [ha', gflat_encode_atoms fun v hv => hP v (by rw [hP12, List.append_nil]; exact hv)]
      · -- an atom of the numerator is the last element: the second factor has none
        right
        simp only [List.concat_eq_append] at hP12 heq
        rw [show P₁ ++ GTerm.func i [encode m o (q :: qs)] :: (L ++ [z]) =
            (P₁ ++ GTerm.func i [encode m o (q :: qs)] :: L) ++ [z] by simp,
          encode_append_one (L := P₁ ++ GTerm.func i [encode m o (q :: qs)] :: L) (by simp)] at heq
        obtain ⟨-, hb'⟩ := List.cons.inj (GTerm.func.inj heq).2
        obtain ⟨hb', -⟩ := List.cons.inj hb'
        have hz : IsGAtom m i o z := hP z (by rw [hP12]; simp)
        rw [hb', gflat_atom hz]

/-- **A product that is its own normal form is a normal product**: neither factor is `one`, since
the product would be the other factor; nothing cancels, since its bag is reduced; and at most one
factor has a denominator (`den_of_normal`). -/
theorem multNormal_of_normal (h : DHCarrier T e m i o n) {a b : Sig.GTerm}
    (ht : T.normTerm (.func m [a, b]) = .func m [a, b]) : multNormal h.syms a b = true := by
  have ha : T.normTerm a = a := T.subtermNormal _ a ht (.func (by simp) (.refl a))
  have hb : T.normTerm b = b := T.subtermNormal _ b ht (.func (by simp) (.refl b))
  have hred : Reduced (gadd (gflat m i o a) (gflat m i o b)) := by
    have := h.reduced_gflat ht
    rwa [gflat_mult] at this
  have ha1 : a ≠ .func o [] := by
    rintro rfl
    have hp : T.normTerm (.func m [.func o [], b]) = b := by
      rw [h.mul_normal ha hb, gmul, gflat_one, gadd_nil_left, (h.normal_bag hb).2]
    rw [ht] at hp
    have h1 := congrArg sizeOf hp
    have h2 := size_arg2_2 m (GTerm.func o []) b
    omega
  have hb1 : b ≠ .func o [] := by
    rintro rfl
    have hp : T.normTerm (.func m [a, .func o []]) = a := by
      rw [h.mul_normal ha hb, gmul, gflat_one, gadd_nil_right, (h.normal_bag ha).2]
    rw [ht] at hp
    have h1 := congrArg sizeOf hp
    have h2 := size_arg2_1 m a (GTerm.func o [])
    omega
  have hc : ∀ x, x ∈ (gflat m i o a).1 → x ∉ (gflat m i o b).2 := by
    intro x hx hx'
    have h1 := List.count_pos_iff.mpr hx
    have h2 := List.count_pos_iff.mpr hx'
    rcases hred.disjoint x with h0 | h0
    · simp only [gadd_fst, List.count_append] at h0; omega
    · simp only [gadd_snd, List.count_append] at h0; omega
  have hc' : ∀ x, x ∈ (gflat m i o b).1 → x ∉ (gflat m i o a).2 := by
    intro x hx hx'
    have h1 := List.count_pos_iff.mpr hx
    have h2 := List.count_pos_iff.mpr hx'
    rcases hred.disjoint x with h0 | h0
    · simp only [gadd_fst, List.count_append] at h0; omega
    · simp only [gadd_snd, List.count_append] at h0; omega
  have hden := h.den_of_normal ht
  simp only [multNormal, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
    List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨ha1, hb1⟩, hden⟩, hc⟩, hc'⟩

/-- **An application of a symbol of the group that is its own normal form is a normal
application**: at `exp`, `mult` and `inv` by the lemmas above; the test asks nothing of any other
application. -/
theorem normalApp_of_normal (h : DHCarrier T e m i o n) (g : Sig.FunSym) (args : List Sig.GTerm)
    (ht : T.normTerm (.func g args) = .func g args) : normalApp h.syms g args = true := by
  match args, ht with
  | [a], ht =>
      simp only [normalApp]
      split
      · rename_i hg
        subst hg
        exact h.invNormal_of_normal ht
      · rfl
  | [a, b], ht =>
      simp only [normalApp]
      split
      · rename_i hg
        subst hg
        exact h.multNormal_of_normal ht
      · split
        · rename_i _ hg
          subst hg
          exact h.expNormal_of_normal ht
        · rfl
  | [], _ => rfl
  | _ :: _ :: _ :: _, _ => rfl

end DHCarrier

/-! ## The construction laws of the frontend's carriers -/

section Closure

variable {TSig : GTermSignature} (Q : GTerm TSig → Prop) {mult inv one : TSig.FunSym}

/-- A comb of terms with the property has it, when a product of two such terms has it. -/
theorem rebuild_closed (hmul : ∀ a b, Q a → Q b → Q (.func mult [a, b])) :
    ∀ (cs : List (GTerm TSig)) (c : GTerm TSig), Q c → (∀ d ∈ cs, Q d) →
      Q (Spine.rebuild mult c cs)
  | [], _, hc, _ => hc
  | d :: ds, c, hc, h =>
      rebuild_closed hmul ds (.func mult [c, d]) (hmul c d hc (h d (by simp)))
        fun x hx => h x (by simp [hx])

/-- **The group normal form of a bag of atoms with a property has it**, for a property `one`,
the products and the inverses of terms with it have: it is the comb of the bag's atoms and the
inverse of the comb of its denominator. -/
theorem gNF_closed (hone : Q (.func one [])) (hmul : ∀ a b, Q a → Q b → Q (.func mult [a, b]))
    (hinv : ∀ a, Q a → Q (.func inv [a])) (X : SBag TSig) (h : ∀ v, InBag v X → Q v) :
    Q (gNF mult inv one X) := by
  have encode_closed : ∀ L : List (GTerm TSig), (∀ c ∈ L, Q c) → Q (encode mult one L) := by
    intro L hL
    cases L with
    | nil => exact hone
    | cons c cs => exact rebuild_closed Q hmul cs c (hL c (by simp)) fun d hd => hL d (by simp [hd])
  have hX : ∀ v, InBag v (nfPair X) → Q v := fun v hv => h v (mem_nfPair hv)
  show Q (encode mult one (gList mult inv one (nfPair X).1 (nfPair X).2))
  apply encode_closed
  intro c hc
  generalize hQ : (nfPair X).2 = qs at hc
  cases qs with
  | nil => exact hX c (.inl hc)
  | cons q qs =>
      rw [gList_cons] at hc
      rcases sortedInsert_mem hc with rfl | hc
      · exact hinv _ (encode_closed _ fun d hd => hX d (.inr (by rw [hQ]; exact hd)))
      · exact hX c (.inl hc)

/-- **The group's normalizing constructor keeps a property closed under subterms**, which its
five symbols' applications to terms with it have: it applies them to its arguments, to subterms
of them and to the atoms of their bags, which are subterms too.  Any other application is the
application itself (`hdef`). -/
theorem top_closed (S : Symbols TSig) (hsub : ∀ {u t : GTerm TSig}, u.IsSubterm t → Q t → Q u)
    (hone : Q (.func S.one [])) (hneutral : Q (.func S.neutral []))
    (hmul : ∀ a b, Q a → Q b → Q (.func S.mult [a, b])) (hinv : ∀ a, Q a → Q (.func S.inv [a]))
    (hexp : ∀ a b, Q a → Q b → Q (.func S.exp [a, b]))
    (f : TSig.FunSym) (args : List (GTerm TSig)) (hargs : ∀ a ∈ args, Q a)
    (hdef : Q (.func f args)) : Q (top S f args) := by
  have hbag : ∀ a, Q a → ∀ v, InBag v (gflat S.mult S.inv S.one a) → Q v :=
    fun a ha v hv => hsub (gflat_atoms a v hv).2 ha
  have hmulN : ∀ a b, Q a → Q b → Q (gmul S.mult S.inv S.one a b) := fun a b ha hb =>
    gNF_closed Q hone hmul hinv _ fun v hv => by
      rcases hv with hv | hv <;> rcases List.mem_append.mp hv with hv | hv
      · exact hbag a ha v (.inl hv)
      · exact hbag b hb v (.inl hv)
      · exact hbag a ha v (.inr hv)
      · exact hbag b hb v (.inr hv)
  match args, hargs, hdef with
  | [a], hargs, hdef =>
      have ha := hargs a (by simp)
      simp only [top]
      split
      · exact gNF_closed Q hone hmul hinv _ fun v hv => hbag a ha v (by
          rcases hv with hv | hv
          · exact .inr hv
          · exact .inl hv)
      · exact hdef
  | [a, b], hargs, hdef =>
      have ha := hargs a (by simp)
      have hb := hargs b (by simp)
      simp only [top]
      split
      · exact hmulN a b ha hb
      · split
        · by_cases hb1 : b = .func S.one []
          · rw [hb1, expTop_one]
            exact ha
          by_cases han : a = .func S.neutral []
          · rw [han, expTop_neutral hb1]
            exact hneutral
          by_cases hae : Spine.IsApp S.exp a
          · obtain ⟨a', e', rfl⟩ := hae
            rw [expTop_exp hb1]
            have ha' := hsub (.func (by simp) (.refl a')) ha
            have he' := hsub (.func (by simp) (.refl e')) ha
            split
            · exact ha'
            · exact hexp _ _ ha' (hmulN e' b he' hb)
          · rw [expTop_other hb1 han hae]
            exact hexp _ _ ha hb
        · exact hdef
  | [], _, hdef => exact hdef
  | _ :: _ :: _ :: _, _, hdef => exact hdef

end Closure

/-- **The five symbols of the group are constructors, at their arities**: decidable. -/
@[expose] def groupSymbolsB (S : Symbols Sig.toGTermSignature) : Bool :=
  [S.exp, S.mult, S.inv, S.one, S.neutral].all (fun f => !Sig.isDestructor f) &&
    decide (Sig.funArity S.exp = 2) && decide (Sig.funArity S.mult = 2) &&
    decide (Sig.funArity S.inv = 1) && decide (Sig.funArity S.one = 0) &&
    decide (Sig.funArity S.neutral = 0)

/-- `groupSymbolsB`, as facts. -/
theorem groupSymbolsB_spec {S : Symbols Sig.toGTermSignature} (h : groupSymbolsB S = true) :
    (Sig.isDestructor S.exp = false ∧ Sig.isDestructor S.mult = false ∧
      Sig.isDestructor S.inv = false ∧ Sig.isDestructor S.one = false ∧
      Sig.isDestructor S.neutral = false) ∧
    Sig.funArity S.exp = 2 ∧ Sig.funArity S.mult = 2 ∧ Sig.funArity S.inv = 1 ∧
      Sig.funArity S.one = 0 ∧ Sig.funArity S.neutral = 0 := by
  simp only [groupSymbolsB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨hd, h1, h2, h3, h4, h5⟩

/-- An application of a constructor at its arity to constructible terms is constructible. -/
private theorem constructible_func {f : Sig.FunSym} {args : List Sig.GTerm}
    (hf : Sig.isDestructor f = false) (hlen : args.length = Sig.funArity f)
    (h : ∀ a ∈ args, a.Constructible) : (GTerm.func f args).Constructible := by
  refine ⟨?_, ?_⟩
  · rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
    exact ⟨by simpa using hf, fun a ha => (h a ha).1⟩
  · rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    exact ⟨hlen, fun a ha => (h a ha).2⟩

/-- An application to terms without a fresh name has none. -/
private theorem freshFree_func {f : Sig.FunSym} {args : List Sig.GTerm}
    (h : ∀ a ∈ args, a.freshFree = true) : (GTerm.func f args).freshFree = true := by
  rw [GTerm.freshFree_func, List.all_eq_true]
  exact h

/-- Every element of a list of two has what both have. -/
private theorem forall_mem_pair {P : Sig.GTerm → Prop} {a b : Sig.GTerm} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ha
  · exact hb

section Laws

variable (S : Symbols Sig.toGTermSignature) (hS : groupSymbolsB S = true)
include hS

/-- **The group's normalizing constructor keeps terms constructible**, at a constructor applied
at its arity to constructible terms. -/
theorem top_constructible (f : Sig.FunSym) (args : List Sig.GTerm)
    (hf : Sig.isDestructor f = false) (hlen : args.length = Sig.funArity f)
    (h : ∀ a ∈ args, a.Constructible) : (top S f args).Constructible := by
  obtain ⟨⟨he, hm, hi, ho, hn⟩, hae, ham, hai, hao, han⟩ := groupSymbolsB_spec hS
  exact top_closed GTerm.Constructible S (fun hs ht => ht.of_subterm hs)
    (constructible_func ho (by simp [hao]) (by simp))
    (constructible_func hn (by simp [han]) (by simp))
    (fun a b ha hb => constructible_func hm (by simp [ham]) (forall_mem_pair ha hb))
    (fun a ha => constructible_func hi (by simp [hai]) (by simpa using ha))
    (fun a b ha hb => constructible_func he (by simp [hae]) (forall_mem_pair ha hb))
    f args h (constructible_func hf hlen h)

omit hS in
/-- **The group's normalizing constructor keeps terms without a fresh name without one.** -/
theorem top_freshFree (f : Sig.FunSym) (args : List Sig.GTerm)
    (h : ∀ a ∈ args, a.freshFree = true) : (top S f args).freshFree = true :=
  top_closed (fun t : Sig.GTerm => t.freshFree = true) S
    (fun hs ht => GTerm.freshFree_of_subterm hs ht) rfl rfl
    (fun a b ha hb => freshFree_func (forall_mem_pair (P := fun t => t.freshFree = true) ha hb))
    (fun a ha => freshFree_func (by simpa using ha))
    (fun a b ha hb => freshFree_func (forall_mem_pair (P := fun t => t.freshFree = true) ha hb))
    f args h (freshFree_func h)

omit hS in
/-- At a constructor, the destructor layer over the group is the group's normalizing
constructor: the destructor equations' heads are destructors. -/
theorem destrTop_of_constructor (D : DestructorRules Sig.toGTermSignature)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) {f : Sig.FunSym}
    (hf : Sig.isDestructor f = false) (args : List Sig.GTerm) :
    destrTop (rtheory S) D f args = top S f args := by
  have hDc : D.ruleFor f = none := by
    cases h : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hr, rfl⟩ := D.ruleFor_some h
        rw [(List.all_eq_true.mp hDd) r hr] at hf
        cases hf
  exact destrTop_of_none (rtheory S) D hDc args

/-- **The carrier of a model over Diffie–Hellman has the construction laws**
(`GTheory.ConstructionLaws`): the group with the model's destructor equations layered on it,
whose heads are destructors (`hDd`), over the five symbols as constructors at their arities
(`hS`).  A destructor-free term normalizes, one application at a time, by the group's
normalizing constructor, which keeps terms constructible and without fresh names. -/
theorem constructionLaws_withDestructors (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (rtheory S))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (Sig := Sig)
      (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)).ConstructionLaws := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change t.constructorOnly = true → t.wellFormed = true →
      (norm (destrTop (rtheory S) D) t).constructorOnly = true ∧
        (norm (destrTop (rtheory S) D) t).wellFormed = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro hco hwf; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func, destrTop_of_constructor S D hDd hf]
        refine top_constructible S hS f _ hf (by simpa using hwf.1) fun a ha => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ih b hb (hco.2 b hb) (hwf.2 b hb)
  · change t.constructorOnly = true → t.freshFree = true →
      (norm (destrTop (rtheory S) D) t).freshFree = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro _ hff; exact hff
    | func f args ih =>
        intro hco hff
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func, destrTop_of_constructor S D hDd hf]
        refine top_freshFree S f _ fun a ha => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ih b hb (hco.2 b hb) (hff b hb)

/-- **The carrier of a model over Diffie–Hellman with ground equations has the construction
laws**: the ground layer over the destructor layer over the group, whose right-hand sides are
public constants or nullary constructors (`hrhs`).  At a constructor the ground layer gives such
a right-hand side, or the destructor layer's, which is the group's. -/
theorem constructionLaws_withGround (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (rtheory S))
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (G : GroundRules Sig.toGTermSignature)
    (hB : (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd).AlienSubterm)
    (hG : G.DisjointFrom (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd))
    (hrhs : G.rhsConstructorB = true) :
    (GTheory.ofRTheory (Sig := Sig) (RTheory.withGround
      (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd) G hB hG)).ConstructionLaws := by
  -- at a constructor: a ground right-hand side, or the group's normalizing constructor
  have hnode : ∀ (f : Sig.FunSym) (args : List Sig.GTerm), Sig.isDestructor f = false →
      (∃ r ∈ G.rules, groundTop (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd)
          G f args = r.rhs.eval (fun _ => .const "")) ∨
        groundTop (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd) G f args =
          top S f args := by
    intro f args hf
    have hB' : (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd).top f args =
        top S f args := destrTop_of_constructor S D hDd hf args
    cases hr : G.ruleFor f with
    | none => exact .inr ((groundTop_of_none _ G hr args).trans hB')
    | some r =>
        cases hm : dmatchList r.args args [] with
        | none => exact .inr ((groundTop_of_nomatch _ G hr hm).trans hB')
        | some σ => exact .inl ⟨r, (G.ruleFor_some hr).1, groundTop_of_match _ G hr hm⟩
  refine ⟨fun t => ?_, fun t => ?_⟩
  · change t.constructorOnly = true → t.wellFormed = true →
      (norm (groundTop _ G) t).constructorOnly = true ∧ (norm (groundTop _ G) t).wellFormed = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro hco hwf; exact ⟨hco, hwf⟩
    | func f args ih =>
        intro hco hwf
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func]
        rcases hnode f (args.map (norm (groundTop _ G))) hf with ⟨r, hr, h⟩ | h
        · rw [h]
          obtain ⟨h1, h2, -⟩ := GroundRules.rhsConstructorB_spec hrhs hr
          exact ⟨h1, h2⟩
        · rw [h]
          refine top_constructible S hS f _ hf (by simpa using hwf.1) fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hco.2 b hb) (hwf.2 b hb)
  · change t.constructorOnly = true → t.freshFree = true →
      (norm (groundTop _ G) t).freshFree = true
    induction t using GTerm.inductionOn with
    | fresh _ | const _ => intro _ hff; exact hff
    | func f args ih =>
        intro hco hff
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
        rw [GTerm.freshFree_func, List.all_eq_true] at hff
        have hf : Sig.isDestructor f = false := by simpa using hco.1
        rw [norm_func]
        rcases hnode f (args.map (norm (groundTop _ G))) hf with ⟨r, hr, h⟩ | h
        · rw [h]
          exact (GroundRules.rhsConstructorB_spec hrhs hr).2.2
        · rw [h]
          refine top_freshFree S f _ fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact ih b hb (hco.2 b hb) (hff b hb)

end Laws

/-! ## The requirements -/

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)

/-- **An application of a symbol of the group that is its own normal form is a normal
application** of the registry's tests. -/
theorem canonical : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), C.tests.inT g = true →
    registry.theory.normTerm (.func g args) = .func g args → C.tests.normalApp g args = true :=
  fun g args _ ht => C.dh.normalApp_of_normal g args ht

/-- **The requirements of deconstruction before construction with fresh names for a registry
over the DH group**: what building a term without a fresh name from public names needs
(`FreshNames.Construction`: the check of the rules, which the kernel decides, and the carrier's
construction laws, `constructionLaws_withDestructors` or `constructionLaws_withGround`), and the
group's law that its normal forms are normal applications (`canonical`). -/
def freshOrder (F : FreshNames.Construction registry) :
    DeductionOrder.FreshRequirements registry C.tests :=
  ⟨F, C.canonical⟩

end DeductionRequirements

end Tamalean.Theories.DHGroup
