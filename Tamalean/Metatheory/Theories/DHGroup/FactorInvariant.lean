module

public import Tamalean.Metatheory.Theories.DHGroup.Factors
public import Tamalean.Metatheory.Theories.DHGroup.MultRestricted
import Tamalean.Metatheory.Normalized.DestructorFreeSound
public import Tamalean.Metatheory.NonRedundant.Known
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec

/-!
# The factor invariant: the attacker knows the factors of every exposed product

For a registry over the DH group whose rules pass the multiplication restriction
(`multRestrictedB`), every valid trace has this property (CSF'12, extended version, Lemma 13):

    for every fact a step concludes and every product at an accessible position of one of its
    terms, every atom of the product's signed bag is known, itself or its inverse, as `KU` or as
    `KD`, in the state before the step.

It is `factor_invariant`, a theorem of every run from the initial state.  No redundancy criterion
is involved, and nothing is asked of the attacker's rule list beyond the check: the rules Tamarin's
attacker does not have (a deconstruction rule at the exponent, at either argument of `mult`, at
`inv` of any term, constructions that cancel) are covered because they pass it.

The proof follows the paper's, for a check that asks less than the paper's definition.

* **A restricted rule makes no factor** (`FactorCarrier.rule_afactor`; the paper's Lemma 6, that a
  `*`-restricted rule is factor-restricted, with the instantiation Lemma 12).  A factor of an
  instance of a conclusion is a factor of an instance of a premise, or an atom of the signed bag
  of a term the attacker knows before the step.  At an accessible position of a conclusion that
  is no product, the factors come from the arguments that are no exponents
  (`FactorCarrier.afactor_arg`: the carrier's accessible-factor law, and an exponentiation has
  the factors of its base), down to the terms given to the rule (`FactorCarrier.afactor_of_covered`,
  `FactorCarrier.afactor_of_given`).  A term that a premise exposes has its factors kept by an
  instance of the premise (`FactorCarrier.afactor_of_exposed`).  A term the attacker can make by
  multiplying has, for a factor, an atom of the bag of one of the known terms it is made of, or
  one of their factors (`FactorCarrier.multipliable_atoms`, by `afactor_gmul`).  And these two are
  read modulo the group laws: two patterns with the same signed bag have the same instances, up
  to the carrier (`FactorCarrier.sameProduct_sound`), and an atom of a normal form has a non-zero
  exponent in it, hence in a power of it (`FactorCarrier.rooted_atoms`).
* **Along a run** (`FactorRestricted.transition`, `FactorRestricted.factorsKnown`), by
  induction: the premises of a step are in the state before it, where their factors are known;
  an atom of the bag of a known normal form is that term, its inverse's argument, or a factor of
  it (`DHCarrier.factor_cases`); and what is known stays known.  Where the attacker alone sends
  (`sendsKnown`), the signed atoms of the term of an `In` fact of a state are known in it
  (`SentKnown`), which is carried along the run with the factors.

`FactorRestricted registry S` is what a registry must satisfy: its carrier has the
accessible-factor law (`FactorCarrier`, which holds of every carrier the frontend builds over
Diffie–Hellman), and the kernel evaluates the check to `true`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one)

variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The checks, unfolded -/

@[simp] theorem multFreeList_eq (exp mult : TSig.FunSym) (ts : List (GTerm TSig)) :
    multFreeList exp mult ts = ts.all (multFree exp mult) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [multFreeList, ih]

@[simp] theorem exposedList_eq (S : Symbols TSig) (argwise : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    exposedList S argwise ps = ps.flatMap (exposed S argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [exposedList, ih]

@[simp] theorem coveredList_eq (S : Symbols TSig) (given : GTermPattern TSig → Bool)
    (sorted : List TermMetaId) (ps : List (GTermPattern TSig)) :
    coveredList S given sorted ps = ps.all (covered S given sorted) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [coveredList, ih]

/-- A term without a product at an accessible position: an application that is no product, whose
arguments that are no exponents are such terms. -/
theorem multFree_func {exp mult f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : multFree exp mult (.func f args) = true) :
    ¬ (f = mult ∧ args.length = 2) ∧ ∀ a ∈ accArgs exp f args, multFree exp mult a = true := by
  match args, h with
  | [b, e], h =>
      simp only [multFree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hf, hb⟩, he⟩ := h
      refine ⟨fun h => hf h.1, fun a ha => ?_⟩
      rcases he with rfl | he
      · rw [accArgs_exp, List.mem_singleton] at ha
        exact ha ▸ hb
      · rcases List.mem_cons.mp (accArgs_subset ha) with rfl | ha
        · exact hb
        · exact List.mem_singleton.mp ha ▸ he
  | [], _ => exact ⟨by simp, by simp [accArgs]⟩
  | [_], h => exact ⟨by simp, by simpa [multFree, accArgs] using h⟩
  | _ :: _ :: _ :: _, h => exact ⟨by simp, by simpa [multFree, accArgs] using h⟩

/-- A covered application: given to the rule, or no product, with covered arguments where they
are no exponents. -/
theorem covered_func {S : Symbols TSig} {given : GTermPattern TSig → Bool}
    {sorted : List TermMetaId} {f : TSig.FunSym} {args : List (GTermPattern TSig)}
    (h : covered S given sorted (.func f args) = true) :
    given (.func f args) = true ∨ (¬ (f = S.mult ∧ args.length = 2) ∧
      ∀ a ∈ accArgs S.exp f args, covered S given sorted a = true) := by
  match args, h with
  | [b, e], h =>
      simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hf, hb⟩, he⟩ | h
      · refine .inr ⟨fun h => hf h.1, fun a ha => ?_⟩
        rcases he with rfl | he
        · rw [accArgs_exp, List.mem_singleton] at ha
          exact ha ▸ hb
        · rcases List.mem_cons.mp (accArgs_subset ha) with rfl | ha
          · exact hb
          · exact List.mem_singleton.mp ha ▸ he
      · exact .inl h
  | [], h =>
      simp only [covered, Bool.or_eq_true] at h
      exact h.symm.imp id fun _ => ⟨by simp, by simp [accArgs]⟩
  | [_], h =>
      simp only [covered, Bool.or_eq_true] at h
      exact h.symm.imp id fun h => ⟨by simp, by simpa [accArgs] using h⟩
  | _ :: _ :: _ :: _, h =>
      simp only [covered, Bool.or_eq_true] at h
      exact h.symm.imp id fun h => ⟨by simp, by simpa [accArgs] using h⟩

/-- What an application in a premise exposes: itself, and what an argument exposes, any argument
where the carrier normalizes argument-wise, the first of an inverse or an exponentiation. -/
theorem mem_exposed_func {S : Symbols TSig} {argwise : TSig.FunSym → Bool} {f : TSig.FunSym}
    {args : List (GTermPattern TSig)} {q : GTermPattern TSig}
    (h : q ∈ exposed S argwise (.func f args)) :
    q = .func f args ∨ (argwise f = true ∧ ∃ a ∈ args, q ∈ exposed S argwise a) ∨
      (∃ a, args = [a] ∧ f = S.inv ∧ q ∈ exposed S argwise a) ∨
      ∃ b e, args = [b, e] ∧ f = S.exp ∧ q ∈ exposed S argwise b := by
  match args, h with
  | [], h => exact .inl (by simpa [exposed] using h)
  | a :: as, h =>
      rw [exposed, List.mem_cons] at h
      rcases h with h | h
      · exact .inl h
      · by_cases hf : argwise f = true
        · rw [ite_eq_left hf, exposedList_eq, ← List.flatMap_cons, List.mem_flatMap] at h
          exact .inr (.inl ⟨hf, h⟩)
        · rw [ite_eq_right hf] at h
          by_cases hk : keepsFirst S f as.length = true
          · rw [ite_eq_left hk] at h
            simp only [keepsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq, List.length_eq_zero_iff] at hk
            rcases hk with ⟨hi, hl⟩ | ⟨he, hl⟩
            · exact .inr (.inr (.inl ⟨a, by rw [hl], hi, h⟩))
            · match as, hl with
              | [e], _ => exact .inr (.inr (.inr ⟨a, e, rfl, he, h⟩))
          · rw [ite_eq_right hk] at h
            simp at h

/-- The instance of a pattern's signed bag. -/
def pbag (S : Symbols TSig) (ρ : TermValuation TSig) (p : GTermPattern TSig) : SBag TSig :=
  ((pflat S p).1.map (·.eval ρ), (pflat S p).2.map (·.eval ρ))

/-- **An instance of a pattern equals the signed encoding of the instance of its signed bag**, in
every theory with the group laws (`eq_senc_gflat`, for a pattern). -/
theorem eq_senc_pflat {S : Symbols TSig} {E : Equations TSig}
    (h : HasGroup E S.mult S.inv S.one) (ρ : TermValuation TSig) :
    ∀ p : GTermPattern TSig,
      EquationalEq E (p.eval ρ) (senc S.mult S.inv S.one (pbag S ρ p)) := by
  have atom : ∀ x : GTerm TSig, EquationalEq E x (senc S.mult S.inv S.one ([x], [])) := fun x =>
    ((ACU.congr2 S.mult (.refl _) h.inv_one).trans (ACU.eq_unit h.acu _)).symm
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => exact atom _
  | fresh _ | const _ => exact atom _
  | func f args ih =>
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = S.mult
          · subst hf
            have hb : pbag S ρ (.func S.mult [a, b]) = gadd (pbag S ρ a) (pbag S ρ b) := by
              simp [pbag, pflat, gadd]
            rw [hb]
            exact (ACU.congr2 S.mult (ih a (by simp)) (ih b (by simp))).trans
              (eq_senc_gadd h _ _)
          · have hb : pbag S ρ (.func f [a, b]) =
                ([(GTermPattern.func f [a, b]).eval ρ], []) := by
              simp [pbag, pflat, hf]
            rw [hb]
            exact atom _
      | [a], ih =>
          by_cases hf : f = S.inv
          · subst hf
            have hb : pbag S ρ (.func S.inv [a]) = (pbag S ρ a).swap := by
              simp [pbag, pflat]
            rw [hb]
            exact (congr1 S.inv (ih a (by simp))).trans (eq_senc_swap h _)
          · have hb : pbag S ρ (.func f [a]) = ([(GTermPattern.func f [a]).eval ρ], []) := by
              simp [pbag, pflat, hf]
            rw [hb]
            exact atom _
      | [], _ =>
          by_cases hf : f = S.one
          · subst hf
            have hb : pbag S ρ (.func S.one []) = ([], []) := by simp [pbag, pflat]
            rw [hb]
            exact atom _
          · have hb : pbag S ρ (.func f []) = ([(GTermPattern.func f []).eval ρ], []) := by
              simp [pbag, pflat, hf]
            rw [hb]
            exact atom _
      | _ :: _ :: _ :: _, _ => exact atom _

/-- The terms of an evaluated fact pattern: its arguments, evaluated and normalized. -/
theorem terms_evalT (T : GTheory Sig) (F : GFactPattern Sig) (ρ : Sig.TermValuation) :
    (F.evalT T ρ).terms = F.termArgs.map fun p => T.normTerm (p.eval ρ) := by
  simp [GFactPattern.evalT, T.normFact_eq, List.map_map, Function.comp_def]

/-! ## A restricted rule makes no factor -/

namespace FactorCarrier

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}

/-- The carrier does not normalize argument-wise at `exp`: `exp(~x, one)` is `~x`. -/
theorem argwise_ne_exp (hT : FactorCarrier T S) {f : Sig.FunSym} (hf : T.argwise f = true) :
    f ≠ S.exp := by
  rintro rfl
  have h := T.argwise_sound S.exp hf [.fresh 0, .func S.one []]
  rw [hT.dh.exp_eq, hT.dh.one, hT.dh.fresh, expTop_one] at h
  cases h

/-- **Away from a product, a factor of an application is a factor of an argument that is no
exponent**: the carrier's law, and an exponentiation has the factors of its base. -/
theorem afactor_arg (hT : FactorCarrier T S) {f : Sig.FunSym} {args : List Sig.GTerm}
    {u : Sig.GTerm} (hf : ¬ (f = S.mult ∧ args.length = 2))
    (hu : AFactor S u (T.normTerm (.func f args))) :
    ∃ a ∈ accArgs S.exp f args, AFactor S u (T.normTerm a) := by
  match args, hf, hu with
  | [b, e], hf, hu =>
      by_cases he : f = S.exp
      · subst he
        rw [hT.dh.exp_eq] at hu
        exact ⟨b, by simp, afactor_expTop hu⟩
      · rw [accArgs_of_ne he]
        exact hT.closed f _ u hf hu
  | [], hf, hu => exact hT.closed f _ u hf hu
  | [_], hf, hu => exact hT.closed f _ u hf hu
  | _ :: _ :: _ :: _, hf, hu => exact hT.closed f _ u hf hu

/-- A term without a product at an accessible position has no factor: no symbol on the way makes
one. -/
theorem not_afactor_of_multFree (hT : FactorCarrier T S) {u : Sig.GTerm} :
    ∀ t : Sig.GTerm, multFree S.exp S.mult t = true → ¬ AFactor S u (T.normTerm t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rw [hT.dh.fresh]; exact not_afactor_fresh _ _
  | const c => intro _; rw [hT.dh.const]; exact not_afactor_const _ _
  | func f args ih =>
      intro hmf hu
      obtain ⟨hf, hargs⟩ := multFree_func hmf
      obtain ⟨a, ha, hua⟩ := hT.afactor_arg hf hu
      exact ih a (accArgs_subset ha) (hargs a ha) hua

/-- **An inverse keeps the factors of its argument**: the argument is the inverse of the
inverse. -/
theorem afactor_inv_arg (hT : FactorCarrier T S) {u : Sig.GTerm} (a : Sig.GTerm)
    (hu : AFactor S u (T.normTerm a)) : AFactor S u (T.normTerm (.func S.inv [a])) := by
  have h := hT.dh.sound _ _ ((hasGroup hT.dh.syms).inv_inv a)
  rw [hT.dh.inv_eq, hT.dh.inv_eq] at h
  rw [hT.dh.inv_eq]
  rw [← h] at hu
  exact afactor_ginv hu

/-- **An exponentiation keeps the factors of its base.** -/
theorem afactor_exp_base (hT : FactorCarrier T S) {u : Sig.GTerm} (b e : Sig.GTerm)
    (hu : AFactor S u (T.normTerm b)) : AFactor S u (T.normTerm (.func S.exp [b, e])) := by
  rw [hT.dh.exp_eq]
  exact afactor_expTop_base _ hu

/-- **An instance of a premise term keeps the factors of what it exposes**: above an exposed
term the carrier normalizes argument-wise, so the symbols on the way stay, and none is `exp`; or
the way runs through the argument of an inverse or the base of an exponentiation. -/
theorem afactor_of_exposed (hT : FactorCarrier T S) (ρ : Sig.TermValuation) {u : Sig.GTerm} :
    ∀ (p : Sig.GTermPattern) {q : Sig.GTermPattern}, q ∈ exposed S T.argwise p →
      AFactor S u (T.normTerm (q.eval ρ)) → AFactor S u (T.normTerm (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro q hq h; rw [List.mem_singleton.mp hq] at h; exact h
  | fresh _ | const _ => intro q hq h; rw [List.mem_singleton.mp hq] at h; exact h
  | func f args ih =>
      intro q hq h
      rcases mem_exposed_func hq with rfl | ⟨hf, a, ha, hqa⟩ | ⟨a, rfl, rfl, hqa⟩ |
          ⟨b, e, rfl, rfl, hqb⟩
      · exact h
      · rw [GTermPattern.eval_func, T.argwise_sound f hf]
        refine (ih a ha hqa h).arg ?_
        rw [accArgs_of_ne (hT.argwise_ne_exp hf), List.map_map]
        exact List.mem_map_of_mem (f := T.normTerm ∘ fun p => p.eval ρ) ha
      · exact hT.afactor_inv_arg _ (ih a (by simp) hqa h)
      · exact hT.afactor_exp_base _ _ (ih b (by simp) hqb h)

/-- **The atoms and the factors of a term the attacker can make by multiplying** are atoms of the
signed bags of the terms it knows, or factors of them (the multiplication case of the paper's
Lemma 13, for a product at any depth). -/
theorem multipliable_atoms (hT : FactorCarrier T S) {known : List Sig.GTermPattern}
    {ρ : Sig.TermValuation} {u : Sig.GTerm} :
    ∀ p : Sig.GTermPattern, multipliable S known p = true →
      InBag u (gflat S.mult S.inv S.one (T.normTerm (p.eval ρ))) ∨
        AFactor S u (T.normTerm (p.eval ρ)) →
      ∃ k ∈ known, InBag u (gflat S.mult S.inv S.one (T.normTerm (k.eval ρ))) ∨
        AFactor S u (T.normTerm (k.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => exact fun hm hu => ⟨_, by simpa [multipliable] using hm, hu⟩
  | fresh _ | const _ => exact fun hm hu => ⟨_, by simpa [multipliable] using hm, hu⟩
  | func f args ih =>
      intro hm hu
      match args, ih, hm, hu with
      | [a, b], ih, hm, hu =>
          simp only [multipliable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            List.contains_iff_mem] at hm
          rcases hm with hm | ⟨⟨rfl, ha⟩, hb⟩
          · exact ⟨_, hm, hu⟩
          · rw [GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil,
              hT.dh.mul_eq] at hu
            rcases hu with hu | hu
            · rcases inBag_gflat_gmul hu with hu | hu
              · exact ih a (by simp) ha (.inl hu)
              · exact ih b (by simp) hb (.inl hu)
            · rcases afactor_gmul hu with hu | hu | hu | hu
              · exact ih a (by simp) ha (.inl hu)
              · exact ih b (by simp) hb (.inl hu)
              · exact ih a (by simp) ha (.inr hu)
              · exact ih b (by simp) hb (.inr hu)
      | [a], ih, hm, hu =>
          simp only [multipliable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            List.contains_iff_mem] at hm
          rcases hm with hm | ⟨rfl, ha⟩
          · exact ⟨_, hm, hu⟩
          · rw [GTermPattern.eval_func, List.map_cons, List.map_nil, hT.dh.inv_eq] at hu
            exact ih a (by simp) ha (hu.imp inBag_gflat_ginv afactor_ginv)
      | [], _, hm, hu =>
          simp only [multipliable, Bool.or_eq_true, decide_eq_true_eq,
            List.contains_iff_mem] at hm
          rcases hm with hm | rfl
          · exact ⟨_, hm, hu⟩
          · rw [GTermPattern.eval_func, List.map_nil, hT.dh.one, gflat_one] at hu
            rcases hu with hu | hu
            · simp [InBag] at hu
            · exact absurd hu (not_afactor_nil _ _)
      | _ :: _ :: _ :: _, _, hm, hu => exact ⟨_, by simpa [multipliable] using hm, hu⟩

/-- **Patterns equal modulo the group laws have the same instances**, up to the carrier: both
equal the signed encoding of one bag, and the carrier is sound for the group laws. -/
theorem sameProduct_sound (hT : FactorCarrier T S) {p q : Sig.GTermPattern}
    (h : sameProduct S p q = true) (ρ : Sig.TermValuation) :
    T.normTerm (p.eval ρ) = T.normTerm (q.eval ρ) := by
  have hg := hasGroup hT.dh.syms
  have hp := (List.isPerm_iff.mp h).map (·.eval ρ)
  rw [List.map_append, List.map_append] at hp
  exact hT.dh.sound _ _ ((eq_senc_pflat hg ρ p).trans
    ((eq_senc_of_cross hg (X := pbag S ρ p) (Y := pbag S ρ q) hp).trans
      (eq_senc_pflat hg ρ q).symm))

/-- The exponents of a power. -/
theorem coef_ppow (hT : FactorCarrier T S) (ρ : Sig.TermValuation) (x : Sig.GTerm)
    (p : Sig.GTermPattern) : ∀ n : Nat,
    coef S.mult S.inv S.one x (T.normTerm ((ppow S p n).eval ρ)) =
      n * coef S.mult S.inv S.one x (T.normTerm (p.eval ρ))
  | 0 => by simp [ppow, hT.dh.one]
  | n + 1 => by
      rw [ppow, GTermPattern.eval_func, List.map_cons, List.map_cons, List.map_nil, hT.dh.mul_eq,
        coef_gmul, coef_ppow hT ρ x p n]
      push_cast
      rw [Int.add_mul, Int.one_mul, Int.add_comm]

/-- **The atoms and the factors of a root of a product of known terms** are atoms and factors of
the known terms.  An atom of the root's bag has a non-zero exponent in it, a normal form, hence
in its power, which is the product. -/
theorem rooted_atoms (hT : FactorCarrier T S) {known : List Sig.GTermPattern}
    {ρ : Sig.TermValuation} {u : Sig.GTerm} {p : Sig.GTermPattern}
    (hp : rooted S known p = true)
    (hu : InBag u (gflat S.mult S.inv S.one (T.normTerm (p.eval ρ))) ∨
      AFactor S u (T.normTerm (p.eval ρ))) :
    ∃ k ∈ known, InBag u (gflat S.mult S.inv S.one (T.normTerm (k.eval ρ))) ∨
      AFactor S u (T.normTerm (k.eval ρ)) := by
  simp only [rooted, Option.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  obtain ⟨⟨n, m⟩, -, ⟨hn, hw⟩, he⟩ := hp
  generalize powers S known (m.map (- ·)) = w at hw he
  have key : ∀ v, InBag v (gflat S.mult S.inv S.one (T.normTerm (p.eval ρ))) →
      InBag v (gflat S.mult S.inv S.one (T.normTerm (w.eval ρ))) := by
    intro v hv
    refine inBag_of_gcoef ?_
    have h : coef S.mult S.inv S.one v (T.normTerm (w.eval ρ)) =
        n * coef S.mult S.inv S.one v (T.normTerm (p.eval ρ)) := by
      rw [← hT.sameProduct_sound he ρ, hT.coef_ppow]
    rw [coef, coef] at h
    rw [h]
    exact Int.mul_ne_zero (by exact_mod_cast hn)
      (gcoef_ne_zero (hT.dh.reduced_gflat (T.normTerm_idempotent _)) hv)
  rcases hu with hu | hu
  · exact hT.multipliable_atoms w hw (.inl (key u hu))
  · rcases afactor_gflat _ hu with hu | ⟨v, hv, hvu⟩
    · exact hT.multipliable_atoms w hw (.inl (key u hu))
    · exact hT.multipliable_atoms w hw (.inr (afactor_of_gflat _ (key v hv) hvu))

/-- **The factors of an instance of a term given to the rule** are factors of instances of the
exposed terms, or atoms and factors of the terms the attacker knows. -/
theorem afactor_of_given (hT : FactorCarrier T S) {bound known : List Sig.GTermPattern}
    {ρ : Sig.TermValuation} {u : Sig.GTerm} {p : Sig.GTermPattern}
    (hp : given S bound known p = true) (hu : AFactor S u (T.normTerm (p.eval ρ))) :
    (∃ q ∈ bound, AFactor S u (T.normTerm (q.eval ρ))) ∨
      ∃ k ∈ known, InBag u (gflat S.mult S.inv S.one (T.normTerm (k.eval ρ))) ∨
        AFactor S u (T.normTerm (k.eval ρ)) := by
  simp only [given, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hp
  rcases hp with ((hp | hp) | ⟨q, hq, hp | hp⟩) | hp
  · exact .inl ⟨p, hp, hu⟩
  · exact .inr (hT.multipliable_atoms p hp (.inr hu))
  · exact .inl ⟨q, hq, hT.sameProduct_sound hp ρ ▸ hu⟩
  · rw [hT.sameProduct_sound hp ρ, GTermPattern.eval_func, List.map_cons, List.map_nil,
      hT.dh.inv_eq] at hu
    exact .inl ⟨q, hq, afactor_ginv hu⟩
  · exact .inr (hT.rooted_atoms hp (.inr hu))

/-- **The factors of an instance of a covered term** are factors of instances of the terms given
to the rule (the paper's Lemma 12, read at the accessible positions): on the way down to them no
symbol makes a factor, and a variable of sort public or fresh has none. -/
theorem afactor_of_covered (hT : FactorCarrier T S) {given : Sig.GTermPattern → Bool}
    {sorted : List TermMetaId} {ρ : Sig.TermValuation} {u : Sig.GTerm} {P : Prop}
    (hsorted : ∀ x ∈ sorted, ¬ AFactor S u (T.normTerm (ρ x)))
    (hgiven : ∀ p, given p = true → AFactor S u (T.normTerm (p.eval ρ)) → P) :
    ∀ p : Sig.GTermPattern, covered S given sorted p = true →
      AFactor S u (T.normTerm (p.eval ρ)) → P := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro hc hu
      simp only [covered, Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · exact absurd hu (hsorted x hc)
      · exact hgiven _ hc hu
  | fresh n => intro _ hu; exact absurd hu (hT.not_afactor_of_multFree (.fresh n) rfl)
  | const c => intro _ hu; exact absurd hu (hT.not_afactor_of_multFree (.const c) rfl)
  | func f args ih =>
      intro hc hu
      rcases covered_func hc with hc | ⟨hf, hargs⟩
      · exact hgiven _ hc hu
      · rw [GTermPattern.eval_func] at hu
        obtain ⟨a', ha', hua⟩ := hT.afactor_arg (by simpa using hf) hu
        rw [accArgs_map, List.mem_map] at ha'
        obtain ⟨a, ha, rfl⟩ := ha'
        exact ih a (accArgs_subset ha) (hargs a ha) hua

/-- A variable of sort public or fresh has an atom for a value, which has no factor. -/
theorem not_afactor_pinned (_hT : FactorCarrier T S) {r : GProtocolRule Sig}
    {ρ : Sig.TermValuation} (hside : ∀ c ∈ r.sideConditions, c.evalT T ρ) {x : TermMetaId}
    (hx : x ∈ r.pinnedMetas) (u : Sig.GTerm) : ¬ AFactor S u (T.normTerm (ρ x)) := by
  intro hu
  rcases GProtocolRule.mem_pinnedMetas hx with hc | hc
  · have h := hside _ hc
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    cases hv : T.normTerm (ρ x) with
    | metaVar e => exact e.elim
    | fresh n => rw [hv] at hu; exact not_afactor_fresh _ _ hu
    | const c => rw [hv] at h; exact h
    | func f args => rw [hv] at h; exact h
  · have h := hside _ hc
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    cases hv : T.normTerm (ρ x) with
    | metaVar e => exact e.elim
    | fresh n => rw [hv] at h; exact h
    | const c => rw [hv] at hu; exact not_afactor_const _ _ hu
    | func f args => rw [hv] at h; exact h

/-- A term the attacker knows before the step is the term of a premise. -/
theorem mem_knownTerms {sent : Bool} {prems : List (GFactPattern Sig)} {p : Sig.GTermPattern}
    (h : p ∈ knownTerms sent prems) :
    GFactPattern.KU p ∈ prems ∨ GFactPattern.KD p ∈ prems ∨
      (sent = true ∧ GFactPattern.In p ∈ prems) := by
  obtain ⟨G, hG, hp⟩ := List.mem_filterMap.mp h
  cases G with
  | KU q =>
      obtain rfl : q = p := by simpa using hp
      exact .inl hG
  | KD q =>
      obtain rfl : q = p := by simpa using hp
      exact .inr (.inl hG)
  | In q =>
      cases sent with
      | true =>
          obtain rfl : q = p := by simpa using hp
          exact .inr (.inr ⟨rfl, hG⟩)
      | false => simp at hp
  | Out q => simp at hp
  | Fr q => simp at hp
  | K q => simp at hp
  | ProtoFact sym args => simp at hp

/-- **A rule that passes the check makes no factor** (the paper's Lemma 6, and the multiplication
case of its Lemma 13).  A factor of a term the rule concludes is a factor of a term of a premise,
or an atom of the signed bag of a term the attacker knows before the step. -/
theorem rule_afactor (hT : FactorCarrier T S) {sent : Bool} {r : GProtocolRule Sig}
    (hr : multRestricted S T.argwise sent r = true)
    {ρ : Sig.TermValuation} (hside : ∀ c ∈ r.sideConditions, c.evalT T ρ)
    {F : GFactPattern Sig} (hF : F ∈ r.conclusions) {t : Sig.GTerm}
    (ht : t ∈ (F.evalT T ρ).terms) {u : Sig.GTerm} (hu : AFactor S u t) :
    (∃ G ∈ r.premises, ∃ t' ∈ (G.evalT T ρ).terms, AFactor S u t') ∨
      ∃ p ∈ knownTerms sent r.premises,
        InBag u (gflat S.mult S.inv S.one (T.normTerm (p.eval ρ))) := by
  rw [terms_evalT, List.mem_map] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  have hpc : p ∈ r.conclusions.flatMap GFactPattern.termArgs := List.mem_flatMap.mpr ⟨F, hF, hp⟩
  have premise : ∀ {G : GFactPattern Sig} {q : Sig.GTermPattern}, G ∈ r.premises →
      q ∈ G.termArgs → AFactor S u (T.normTerm (q.eval ρ)) →
      ∃ G ∈ r.premises, ∃ t' ∈ (G.evalT T ρ).terms, AFactor S u t' := by
    intro G q hG hq h
    exact ⟨G, hG, _, by rw [terms_evalT]; exact List.mem_map_of_mem hq, h⟩
  rcases hT.afactor_of_covered (fun x hx => hT.not_afactor_pinned hside hx u)
      (fun _ hq hqu => hT.afactor_of_given hq hqu) p (List.all_eq_true.mp hr p hpc) hu with
    ⟨q, hq, hqu⟩ | ⟨k, hk, hku | hku⟩
  · -- the factor comes from an exposed term of a premise
    rw [exposedTerms, exposedList_eq, List.mem_flatMap] at hq
    obtain ⟨p', hp'mem, hqp'⟩ := hq
    obtain ⟨G, hG, hp'G⟩ := List.mem_flatMap.mp hp'mem
    exact .inl (premise hG hp'G (hT.afactor_of_exposed ρ p' hqp' hqu))
  · -- an atom of a known term
    exact .inr ⟨k, hk, hku⟩
  · -- a factor of a known term, which is the term of a premise
    rcases mem_knownTerms hk with hk | hk | ⟨-, hk⟩
    · exact .inl (premise hk (List.mem_singleton_self k) hku)
    · exact .inl (premise hk (List.mem_singleton_self k) hku)
    · exact .inl (premise hk (List.mem_singleton_self k) hku)

end FactorCarrier

/-! ## Along a run -/

/-- The term is **known up to inverse**: it is known, or its inverse is. -/
@[expose] def KnownUpToInverse (S : Symbols Sig.toGTermSignature) (s : GState Sig) (u : Sig.GTerm) : Prop :=
  Known s u ∨ Known s (.func S.inv [u])

/-- **The factors of a state are known**: every accessible factor of every term of every fact of
the state is known in it, up to inverse. -/
def FactorsKnown (S : Symbols Sig.toGTermSignature) (s : GState Sig) : Prop :=
  ∀ f ∈ s, ∀ t ∈ f.terms, ∀ u, AFactor S u t → KnownUpToInverse S s u

instance (S : Symbols Sig.toGTermSignature) (s : GState Sig) (u : Sig.GTerm) :
    Decidable (KnownUpToInverse S s u) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem KnownUpToInverse.mono {S : Symbols Sig.toGTermSignature} {s s' : GState Sig}
    (h : s.persistent ⊆ s'.persistent) {u : Sig.GTerm} (hu : KnownUpToInverse S s u) :
    KnownUpToInverse S s' u :=
  hu.imp (Known.mono h) (Known.mono h)

/-- **What the attacker sent it knows**: every signed atom of the term of an `In` fact of the
state is known in it, up to inverse.  It holds along a run where the attacker alone sends
(`sendsKnown`), and is asked only there. -/
def SentKnown (S : Symbols Sig.toGTermSignature) (sent : Bool) (s : GState Sig) : Prop :=
  sent = true → ∀ t, GFact.In t ∈ s →
    ∀ u, InBag u (gflat S.mult S.inv S.one t) → KnownUpToInverse S s u

/-- **What the factor invariant asks of a registry** over the DH group at `S`: its carrier has
the accessible-factor law, and its rules pass the multiplication restriction, which the kernel
decides. -/
structure FactorRestricted (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) :
    Prop where
  /-- the carrier is one of the DH group, with the accessible-factor law -/
  carrier : FactorCarrier registry.theory S
  /-- every rule is multiplication restricted -/
  rules : multRestrictedB S registry = true

namespace FactorRestricted

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}

/-- A persistent premise of a step is in the persistent part of the state before it. -/
private theorem persistent_premise {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.premise)
    (hp : f.isPersistent = true) : f ∈ s.persistent := by
  cases h with
  | mk _ frame _ _ _ hpers =>
      exact hpers (by rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
                      exact ⟨hf, hp⟩)

private theorem persistent_subset {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') : s.persistent ⊆ s'.persistent := by
  cases h
  exact fun _ hf => Finset.mem_union_left _ hf

/-- The premises of a step, as instances of the rule's premises. -/
private theorem premise_inst {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') {G : GFactPattern Sig}
    (hG : G ∈ st.lawfulRule.rule.premises) :
    G.evalT registry.theory st.valuation ∈ st.premise := by
  rw [GStep.premise, Multiset.mem_coe, hst.theory_eq]
  exact List.mem_map_of_mem hG

/-- **The signed atoms and the factors of a term the attacker knows before a step are known in
the state before it**, up to inverse: of the term of a `KU` or `KD` premise, a known normal form,
which is the atom, its inverse, or has it as a factor (`DHCarrier.factor_cases`); and of the term
of an `In` premise where the attacker alone sends. -/
theorem known_premise (hT : FactorCarrier registry.theory S) {sent : Bool} {s s' : GState Sig}
    {st : GStep Sig} (hst : GTransition registry s st s') (hs : FactorsKnown S s)
    (hsent : SentKnown S sent s) {p : Sig.GTermPattern}
    (hp : p ∈ knownTerms sent st.lawfulRule.rule.premises) {u : Sig.GTerm}
    (hu : InBag u (gflat S.mult S.inv S.one (registry.theory.normTerm (p.eval st.valuation))) ∨
      AFactor S u (registry.theory.normTerm (p.eval st.valuation))) :
    KnownUpToInverse S s u := by
  have factors : ∀ {G : GFactPattern Sig}, G ∈ st.lawfulRule.rule.premises → G.termArgs = [p] →
      ∀ w, AFactor S w (registry.theory.normTerm (p.eval st.valuation)) →
        KnownUpToInverse S s w := by
    intro G hG hterms w hw
    refine hs _ (hst.premise_mem (premise_inst hst hG)) _ ?_ w hw
    rw [terms_evalT, hterms]
    exact List.mem_singleton_self _
  have eval : ∀ G : GFactPattern Sig, G.evalT registry.theory st.valuation =
      (G.eval st.valuation).mapTerms registry.theory.normTerm := fun G => by
    rw [GFactPattern.evalT, registry.theory.normFact_eq]
  have known : Known s (registry.theory.normTerm (p.eval st.valuation)) →
      (∀ w, AFactor S w (registry.theory.normTerm (p.eval st.valuation)) →
        KnownUpToInverse S s w) → KnownUpToInverse S s u := by
    intro hk hf
    rcases hu with hu | hu
    · rcases hT.dh.factor_cases (registry.theory.normTerm_idempotent _) hu with heq | heq | hw
      · exact .inl (heq ▸ hk)
      · exact .inr (heq ▸ hk)
      · exact hf u hw
    · exact hf u hu
  rcases FactorCarrier.mem_knownTerms hp with hk | hk | ⟨hsent', hk⟩
  · have hmem := premise_inst hst hk
    rw [eval] at hmem
    exact known (.inl (persistent_premise hst hmem rfl)) (factors hk rfl)
  · have hmem := premise_inst hst hk
    rw [eval] at hmem
    exact known (.inr (persistent_premise hst hmem rfl)) (factors hk rfl)
  · have hmem := premise_inst hst hk
    rw [eval] at hmem
    exact hu.elim (hsent hsent' _ (hst.premise_mem hmem) u) (factors hk rfl u)

/-- **A step concludes no factor that is not known before it**, in a state whose factors are
known, and whose `In` facts are where the attacker alone sends. -/
theorem conclusion (h : FactorRestricted registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : FactorsKnown S s)
    (hsent : SentKnown S (sendsKnown S registry) s) :
    ∀ f ∈ st.conclusion, ∀ t ∈ f.terms, ∀ u, AFactor S u t → KnownUpToInverse S s u := by
  intro f hf t ht u hu
  have hT : st.theory = registry.theory := hst.theory_eq
  have hrule : ruleRestricted S registry st.lawfulRule.rule = true :=
    List.all_eq_true.mp h.rules _ hst.rule_mem
  rw [GStep.conclusion, Multiset.mem_coe, List.mem_map] at hf
  obtain ⟨F, hF, rfl⟩ := hf
  rw [hT] at ht
  have hside : ∀ c ∈ st.lawfulRule.rule.sideConditions, c.evalT registry.theory st.valuation := by
    have := hst.side
    rwa [GStep.sideConditionsHold, hT] at this
  rcases h.carrier.rule_afactor hrule hside hF ht hu with ⟨G, hG, t', ht', hu'⟩ | ⟨p, hp, hb⟩
  · exact hs _ (hst.premise_mem (premise_inst hst hG)) t' ht' u hu'
  · exact known_premise h.carrier hst hs hsent hp (.inl hb)

/-- **A transition keeps the factors known.** -/
theorem transition (h : FactorRestricted registry S) {s s' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hs : FactorsKnown S s)
    (hsent : SentKnown S (sendsKnown S registry) s) : FactorsKnown S s' := by
  have hconcl := h.conclusion hst hs hsent
  have hsub := persistent_subset hst
  cases hst with
  | mk st frame hmem htheory hside hpers =>
      intro f hf t ht u hu
      rcases GState.mem_def.mp hf with hlin | hper
      · rcases Multiset.mem_add.mp hlin with h1 | h2
        · exact (hs f (GState.mem_def.mpr (.inl (Multiset.mem_add.mpr (.inl h1)))) t ht u hu).mono
            hsub
        · exact (hconcl f (Multiset.mem_filter.mp h2).1 t ht u hu).mono hsub
      · rcases Finset.mem_union.mp hper with h1 | h2
        · exact (hs f (GState.mem_def.mpr (.inr h1)) t ht u hu).mono hsub
        · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
          exact (hconcl f h2.1 t ht u hu).mono hsub

/-- **A transition keeps what the attacker sent known**: a rule that concludes an `In` fact
has made its term from terms the attacker knows. -/
theorem sentKnown_transition (hT : FactorCarrier registry.theory S) {s s' : GState Sig}
    {st : GStep Sig} (hst : GTransition registry s st s') (hs : FactorsKnown S s)
    (hsent : SentKnown S (sendsKnown S registry) s) :
    SentKnown S (sendsKnown S registry) s' := by
  intro hall t ht u hu
  have hsub := persistent_subset hst
  have old : GFact.In t ∈ s → KnownUpToInverse S s' u :=
    fun hmem => (hsent hall t hmem u hu).mono hsub
  have new : GFact.In t ∈ st.conclusion → KnownUpToInverse S s' u := by
    intro hmem
    rw [GStep.conclusion, Multiset.mem_coe, List.mem_map, hst.theory_eq] at hmem
    obtain ⟨F, hF, hFt⟩ := hmem
    have hrule := List.all_eq_true.mp (List.all_eq_true.mp hall _ hst.rule_mem) F hF
    cases F with
    | In p =>
        obtain rfl : registry.theory.normTerm (p.eval st.valuation) = t := by
          simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
            GFact.mapTerms] using hFt
        obtain ⟨k, hk, hku⟩ := hT.multipliable_atoms p hrule (.inl hu)
        exact (known_premise hT hst hs (fun _ => hsent hall) hk hku).mono hsub
    | Out p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | Fr p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | KD p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | KU p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | K p => simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms] at hFt
    | ProtoFact sym args => simp [GFactPattern.evalT, registry.theory.normFact_eq,
        GFact.eval, GFact.mapTerms] at hFt
  cases hst with
  | mk st frame hmem htheory hside hpers =>
      rcases GState.mem_def.mp ht with hlin | hper
      · rcases Multiset.mem_add.mp hlin with h1 | h2
        · exact old (GState.mem_def.mpr (.inl (Multiset.mem_add.mpr (.inl h1))))
        · exact new (Multiset.mem_filter.mp h2).1
      · rcases Finset.mem_union.mp hper with h1 | h2
        · exact old (GState.mem_def.mpr (.inr h1))
        · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
          exact new h2.1

/-- Every state of a run from the initial state has its factors known, and knows what the
attacker sent. -/
theorem invariant (h : FactorRestricted registry S) {dt : GDetailedTrace Sig} {s : GState Sig}
    (hsteps : GSteps registry initialState dt s) :
    FactorsKnown S s ∧ SentKnown S (sendsKnown S registry) s := by
  induction hsteps with
  | refl => exact ⟨fun f hf => by simp at hf, fun _ t ht => by simp at ht⟩
  | ext _ hlast ih =>
      exact ⟨h.transition hlast ih.1 ih.2, sentKnown_transition h.carrier hlast ih.1 ih.2⟩

/-- **Every state of a run from the initial state has its factors known.** -/
theorem factorsKnown (h : FactorRestricted registry S) {dt : GDetailedTrace Sig} {s : GState Sig}
    (hsteps : GSteps registry initialState dt s) : FactorsKnown S s :=
  (h.invariant hsteps).1

/-- **Every signed atom of a known term is known up to inverse**, in every state of a run: the
term is the atom or its inverse, or a product whose factors are known.  This is what makes the
known terms closed under multiplication (the paper's Lemmas 16 and 17). -/
theorem atoms_known (h : FactorRestricted registry S) {dt : GDetailedTrace Sig} {s : GState Sig}
    (hsteps : GSteps registry initialState dt s) {t : Sig.GTerm} (ht : Known s t)
    {u : Sig.GTerm} (hu : InBag u (gflat S.mult S.inv S.one t)) : KnownUpToInverse S s u := by
  have hnormal := (hsteps.state_normalized (initialState_normalized _)).2
  have hfact := h.factorsKnown hsteps
  have key : ∀ f ∈ s.persistent, f.terms = [t] → KnownUpToInverse S s u := by
    intro f hf hterms
    have hn : registry.theory.normTerm t = t := by
      have := congrArg GFact.terms (hnormal f hf)
      rw [registry.theory.normFact_eq, GFact.terms_mapTerms, hterms] at this
      simpa using this
    rcases h.carrier.dh.factor_cases hn hu with rfl | rfl | hw
    · exact .inl ht
    · exact .inr ht
    · exact hfact f (GState.mem_def.mpr (.inr hf)) t (by rw [hterms]; simp) u hw
  rcases ht with ht' | ht'
  · exact key _ ht' rfl
  · exact key _ ht' rfl

end FactorRestricted

/-- **The factor invariant** (CSF'12, extended version, Lemma 13), for a registry that passes the
multiplication restriction.  For every fact a step concludes and every product `mult(a, b)` at an
accessible position of one of its terms, every atom of the product's signed bag is known, itself
or its inverse, as `KU` or as `KD`, in the state before the step.  It holds of every run of the
registry from the initial state, with no redundancy criterion. -/
theorem factor_invariant {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
    (h : FactorRestricted registry S) {pre : GDetailedTrace Sig} {s s' : GState Sig}
    {st : GStep Sig} (hpre : GSteps registry initialState pre s)
    (hst : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.conclusion)
    {t : Sig.GTerm} (ht : t ∈ f.terms) {a b : Sig.GTerm}
    (hacc : Accessible S.exp (.func S.mult [a, b]) t) {u : Sig.GTerm}
    (hu : InBag u (gflat S.mult S.inv S.one (.func S.mult [a, b]))) :
    Known s u ∨ Known s (.func S.inv [u]) :=
  h.conclusion hst (h.invariant hpre).1 (h.invariant hpre).2 f hf t ht u ⟨a, b, hacc, hu⟩

/-- The factor invariant at a step of a trace: some state before the step, reached by the steps
before it, knows the factors of what the step concludes. -/
theorem factor_invariant_at {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
    (h : FactorRestricted registry S) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} (hi : i < dt.length) :
    ∃ s, GSteps registry initialState (dt.take i) s ∧
      ∀ f ∈ dt[i].conclusion, ∀ t ∈ f.terms, ∀ u, AFactor S u t → KnownUpToInverse S s u := by
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s, s', hpre, hst⟩ := hsteps.decompose hi
  exact ⟨s, hpre, h.conclusion hst (h.invariant hpre).1 (h.invariant hpre).2⟩

end Tamalean.Metatheory.Theories.DHGroup
