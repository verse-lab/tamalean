module

public import Tamalean.Metatheory.Theories.Group.Merged
public import Tamalean.Metatheory.Theories.Group.Slice
public import Tamalean.Metatheory.Theories.Group.Run
public import Tamalean.Metatheory.Theories.NonCancelling
import Mathlib.Tactic.Linarith

/-!
# The slice of a group whose atoms merge

What a group whose atoms `C(…v…)` merge gives a model over several theories (`MergedLocal.slice`):
its tests at the group's three symbols and at `C` (`MergedShapes.lean`), the group's closures read
through the merged view (`MergedCarrier.view`), with the closure at `C` (`MergedLocal.cClosure`:
the unit where the value is `e`, the construction otherwise), and its order closure.  It reads the
carrier's facts (`MergedCarrier`) and checks the kernel decides (`MergedLocal.ofCheck`).

* A normal application lands on the layer (`onLayer_of_normalAppM`): a product in which nothing
  cancels keeps a coefficient of each factor, so it is neither the unit nor an atom without a key.
* An application that is its own normal form is a normal one (`normalAppM_of_normal`): its signed
  bag is reduced and has one atom per key.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn ku_mem_iff)
open Tamalean.Metatheory.DeductionOrder (Kept Grows GrowsBy)
open Tamalean.Metatheory.Theories.Xor (kuOf)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The layer and the canonical applications -/

namespace MergedCarrier

variable {T : GTheory Sig} {op i u C : Sig.FunSym} {n j : Nat} {h hi e : Sig.FunSym}
  (hM : MergedCarrier T op i u C n j h hi e)
include hM

/-- **A product in which nothing cancels keeps a coefficient of each index of a factor**: the
same one where it has no key, one at its key otherwise. -/
theorem keeps_of_noCancel {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (hn : noCancelM op i u C n j h hi e a b = true) {σ : MIdx Sig.toGTermSignature}
    (hσ : coefM op i u C n j h hi e σ a ≠ 0) :
    match σ with
    | .inl x => coefM op i u C n j h hi e (.inl x) (T.normTerm (.func op [a, b])) ≠ 0
    | .inr (k, _) => ∃ y, coefM op i u C n j h hi e (.inr (k, y))
        (T.normTerm (.func op [a, b])) ≠ 0 := by
  obtain ⟨H₁, H₂⟩ := (hM.noCancelM_iff ha).mp hn
  rcases σ with x | ⟨k, y⟩
  · show coefM op i u C n j h hi e (.inl x) (T.normTerm (.func op [a, b])) ≠ 0
    rw [hM.coef_mul ha hb]
    have := H₁ x
    intro h0
    have hb' : coefM op i u C n j h hi e (.inl x) b = - coefM op i u C n j h hi e (.inl x) a := by
      omega
    rw [hb', Int.mul_neg] at this
    have hpos := mul_self_pos.mpr hσ
    linarith
  · obtain ⟨y', hy'⟩ := H₂ k y hσ
    exact ⟨y', by rw [hM.coef_mul ha hb]; exact hy'⟩

/-- A normal form with coefficients somewhere other than at one atom without a key, read off the
index of a factor of a product in which nothing cancels. -/
theorem not_unkeyedAtom {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (hau : a ≠ .func u []) (hbu : b ≠ .func u [])
    (hn : noCancelM op i u C n j h hi e a b = true) {r : Sig.GTerm}
    (hr : r = T.normTerm (.func op [a, b]))
    (hc : ∀ x, coefM op i u C n j h hi e x r = if x = .inl r then 1 else 0) : False := by
  have hn' : noCancelM op i u C n j h hi e b a = true := by
    rw [hM.noCancelM_iff' hb]
    obtain ⟨H₁, H₂⟩ := (hM.noCancelM_iff' ha).mp hn
    exact ⟨fun x => by rw [Int.mul_comm]; exact H₁ x, fun k hb' ha' => by
      obtain ⟨y, hy⟩ := H₂ k ha' hb'
      exact ⟨y, by rw [Int.add_comm]; exact hy⟩⟩
  have hrba : r = T.normTerm (.func op [b, a]) :=
    hM.ext (by rw [hr]; exact T.normTerm_idempotent _) (T.normTerm_idempotent _) fun x => by
      rw [hr, hM.coef_mul ha hb, hM.coef_mul hb ha, Int.add_comm]
  -- an index where a term other than the unit has a coefficient
  have hidx : ∀ {s : Sig.GTerm}, T.normTerm s = s → s ≠ .func u [] →
      ∃ σ, coefM op i u C n j h hi e σ s ≠ 0 := fun hs hsu => by
    by_contra hno
    simp only [not_exists, not_not] at hno
    exact hsu (hM.ext hs hM.one fun x => by rw [hno x, hM.coefM_one])
  obtain ⟨σ, hσ⟩ := hidx ha hau
  obtain ⟨σ', hσ'⟩ := hidx hb hbu
  have k₁ := hM.keeps_of_noCancel ha hb hn hσ
  have k₂ := hM.keeps_of_noCancel hb ha hn' hσ'
  rcases σ with x | ⟨k, y⟩ <;> rcases σ' with x' | ⟨k', y'⟩
  · simp only [← hr] at k₁
    simp only [← hrba] at k₂
    rw [hc] at k₁ k₂
    have hx : x = r := by by_contra hne; exact k₁ (by simp [hne])
    have hx' : x' = r := by by_contra hne; exact k₂ (by simp [hne])
    rw [hx] at hσ
    rw [hx'] at hσ'
    have h1 : coefM op i u C n j h hi e (.inl r) (T.normTerm (.func op [a, b])) = 1 := by
      rw [← hr]; have := hc (.inl r); rwa [ite_eq_left rfl] at this
    rw [hM.coef_mul ha hb] at h1
    obtain ⟨H₁, -⟩ := (hM.noCancelM_iff ha).mp hn
    rcases sign_cases (H₁ r) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
  all_goals first
    | (obtain ⟨y₀, hy₀⟩ := k₁; simp only [← hr] at hy₀; rw [hc] at hy₀; simp at hy₀)
    | (obtain ⟨y₀, hy₀⟩ := k₂; simp only [← hrba] at hy₀; rw [hc] at hy₀; simp at hy₀)

/-- **A normal application at the group's symbols or at `C` lands on their layer.** -/
theorem onLayer_of_normalAppM (hopA : Sig.funArity op = 2) (hiA : Sig.funArity i = 1)
    (huA : Sig.funArity u = 0) (hio : i ≠ op) (hCo : C ≠ op) (hCi : C ≠ i)
    (hCn : Sig.funArity C = n) :
    (deductionM op i u C n j h hi e).NormalOnLayer T := by
  intro g args hg hlen hargs hn
  have hr := T.normTerm_idempotent (.func g args)
  -- off the layer: an atom without a key
  have hatom : ∀ {r : Sig.GTerm}, T.normTerm r = r → onLayer (mergedSymbols op i u C) r = false →
      ∀ x, coefM op i u C n j h hi e x r = if x = .inl r then 1 else 0 := fun {r} _ hoff => by
    have hoff' : onLayer (groupSymbols op i u) r = false := by
      cases r with
      | func f _ =>
          simp only [onLayer, mergedSymbols, Bool.or_eq_false_iff] at hoff ⊢
          exact hoff.1
      | _ => rfl
    have hk : keyOf C n j r = none := by
      cases r with
      | func f args' =>
          simp only [onLayer, mergedSymbols, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hoff
          simp [keyOf, gSplit, hoff.2]
      | _ => simp [keyOf, gSplit]
    exact hM.coefM_atom_unkeyed (isGAtom_of_offLayer hoff') hk
  simp only [deductionM, mergedSymbols, groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
  show onLayer (mergedSymbols op i u C) _ = true
  rcases hg with ((hg | hg) | hg) | hg <;> subst g
  · rw [hopA] at hlen
    match args, hlen with
    | [a, b], _ =>
        have ha := hargs a (by simp)
        have hb := hargs b (by simp)
        simp only [deductionM, normalAppM, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hn
        obtain ⟨⟨hau, hbu⟩, hnc⟩ := hn
        by_contra hoff
        rw [Bool.not_eq_true] at hoff
        exact hM.not_unkeyedAtom ha hb hau hbu hnc rfl (hatom hr hoff)
  · rw [hiA] at hlen
    match args, hlen with
    | [a], _ =>
        have ha := hargs a (by simp)
        simp only [deductionM, normalAppM, hio, ↓reduceIte, positive, Bool.and_eq_true,
          List.isEmpty_iff] at hn
        by_contra hoff
        rw [Bool.not_eq_true] at hoff
        have hc := hatom hr hoff
        have h1 := hc (.inl (T.normTerm (.func i [a])))
        rw [ite_eq_left rfl, hM.coef_inv ha] at h1
        have : 0 ≤ coefM op i u C n j h hi e (.inl (T.normTerm (.func i [a]))) a := by
          simp only [coefM]
          split <;> simp [gcoefT, hn.1]
        omega
  · rw [huA] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [hM.one]
    simp [onLayer, mergedSymbols, groupSymbols]
  · simp only [deductionM, normalAppM, hCo, hCi, ↓reduceIte, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
    have hl := hlen.trans hCn
    rw [hM.app args hl hargs (hn.resolve_left (not_not.mpr hl))]
    simp [onLayer, mergedSymbols]

/-- **An application at the group's symbols or at `C` that is its own normal form is a normal
one.** -/
theorem normalAppM_of_normal (hio : i ≠ op) (huo : u ≠ op) (hui : u ≠ i) (hCo : C ≠ op)
    (hCi : C ≠ i) (hCu : C ≠ u) (g : Sig.FunSym) (args : List Sig.GTerm)
    (hg : mergedSymbols op i u C g = true)
    (ht : T.normTerm (.func g args) = .func g args) :
    normalAppM op i u C n j h hi e g args = true := by
  obtain ⟨hred, henc⟩ := hM.canon ht
  have hatP : ∀ v ∈ (gflat op i u (.func g args)).1, IsGAtom op i u v :=
    fun v hv => isGAtom_of_inBag (.inl hv)
  have hatQ : ∀ v ∈ (gflat op i u (.func g args)).2, IsGAtom op i u v :=
    fun v hv => isGAtom_of_inBag (.inr hv)
  simp only [mergedSymbols, groupSymbols, Bool.or_eq_true, decide_eq_true_eq] at hg
  rcases hg with ((hg | hg) | hg) | hg <;> subst g
  · match args with
    | [a, b] =>
        simp only [normalAppM, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        refine ⟨encode_eq_op (gList_factor hatP _) henc, ?_⟩
        refine List.all_eq_true.mpr fun σ hσ => ?_
        rcases σ with x | ⟨k, y⟩
        · -- an atom without a key: one sign
          refine decide_eq_true ?_
          simp only [coefM]
          split
          · have hd := hred.disjoint x
            simp only [gflat_mult, gadd_fst, gadd_snd, List.count_append] at hd
            simp only [gcoefT]
            rcases hd with hd | hd
            · have h1 : (gflat op i u a).1.count x = 0 := by omega
              have h2 : (gflat op i u b).1.count x = 0 := by omega
              rw [h1, h2]; push_cast; nlinarith [Nat.zero_le ((gflat op i u a).2.count x),
                Nat.zero_le ((gflat op i u b).2.count x)]
            · have h1 : (gflat op i u a).2.count x = 0 := by omega
              have h2 : (gflat op i u b).2.count x = 0 := by omega
              rw [h1, h2]; push_cast; nlinarith [Nat.zero_le ((gflat op i u a).1.count x),
                Nat.zero_le ((gflat op i u b).1.count x)]
          · simp
        · -- a key of `a`: no atom of `b` has it, and `a`'s value keeps a coefficient
          unfold suppM at hσ
          rcases List.mem_append.mp hσ with hσ | hσ
          · simp at hσ
          obtain ⟨⟨k', w⟩, hp, hy⟩ := List.mem_flatMap.mp hσ
          simp only [List.mem_map, Sum.inr.injEq, Prod.mk.injEq] at hy
          obtain ⟨y', hy', rfl, rfl⟩ := hy
          obtain ⟨w', hw', hkw⟩ := List.mem_filterMap.mp hp
          cases hk : keyOf C n j w' with
          | none => rw [hk] at hkw; cases hkw
          | some k'' =>
          rw [hk] at hkw
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkw
          obtain ⟨hk1, hw1⟩ := hkw
          subst hk1 hw1
          have hwT : w' ∈ (gflat op i u (.func op [a, b])).1 := by
            simp only [gflat_mult, gadd_fst]; exact List.mem_append_left _ hw'
          have hone := hM.oneKey ht k''
          simp only [gflat_mult, gadd_fst, List.filter_append, List.length_append] at hone
          have ha1 : ((gflat op i u a).1.filter fun w => keyOf C n j w == some k'').length ≥ 1 :=
            List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hw', by simp [hk]⟩))
          have hb0 : atomAt op i u C n j k'' b = none := by
            unfold atomAt
            rw [List.find?_eq_none]
            intro w hw hwk
            have : ((gflat op i u b).1.filter fun w => keyOf C n j w == some k'').length ≥ 1 :=
              List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hw, hwk⟩))
            omega
          have ha0 : atomAt op i u C n j k'' a = some w' := by
            unfold atomAt
            rw [← List.head?_filter]
            match hl : ((gflat op i u a).1.filter fun w => keyOf C n j w == some k''),
              (List.mem_filter.mpr ⟨hw', by simp [hk]⟩ :
                w' ∈ (gflat op i u a).1.filter fun w => keyOf C n j w == some k'') with
            | [x], hm => rw [List.mem_singleton.mp hm]; rfl
            | [], hm => cases hm
            | _ :: _ :: _, _ => rw [hl] at ha1 hone; simp at hone; omega
          simp only [blockNZ, List.any_eq_true]
          refine ⟨.inr (k'', y'),
            List.mem_append_left _ (by unfold suppM; exact List.mem_append_right _ hσ), ?_⟩
          simp only [coefM, ha0, hb0, decide_true, Bool.true_and, Int.add_zero, gcoefT_eq,
            decide_eq_true_eq]
          exact (hM.keyed ht w' hwT k'' hk).1.coef_ne_zero hy'
    | [] => simp [normalAppM]
    | [_] => simp [normalAppM]
    | _ :: _ :: _ :: _ => simp [normalAppM]
  · match args with
    | [a] =>
        simp only [normalAppM, hio, ↓reduceIte, positive, Bool.and_eq_true, List.isEmpty_iff,
          Bool.not_eq_true', List.isEmpty_eq_false_iff]
        obtain ⟨hP, hQ, ha⟩ := genc_eq_inv hatP henc
        have hQat : ∀ v ∈ (gflat op i u (.func i [a])).2, IsGAtom op i u v := hatQ
        rw [ha, gflat_encode_atoms hQat]
        exact ⟨rfl, hQ⟩
    | [] => simp [normalAppM, hio]
    | [_, _] => simp [normalAppM, hio]
    | _ :: _ :: _ :: _ => simp [normalAppM, hio]
  · simp [normalAppM, huo, hui, hCu.symm]
  · simp only [normalAppM, hCo, hCi, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    by_contra hno
    simp only [not_or, not_not] at hno
    have := hM.unit args hno.1 (hM.sub C args ht) hno.2
    rw [ht] at this
    exact hCu (GTerm.func.inj this).1

end MergedCarrier

/-! ## The slice -/

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {op i u C : Sig.FunSym}
  {n j : Nat} {h hi e : Sig.FunSym}

/-- **The plain group's closure on any run.** -/
def PlainLocal.runClosure (C : PlainLocal registry op i u)
    (heads : List (TransparentHead registry)) : RunClosure registry (deduction op i u) heads :=
  C.loc.runClosure heads (.none fun _ hg => hg) (.none fun _ hg => hg)

/-- **What a merged group's slice reads of a registry**: the carrier's merged group, the group's
facts through its view, and `C`: a constructor of arity `n`, other than the three symbols. -/
structure MergedLocal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (op i u C : Sig.FunSym) (n j : Nat) (h hi e : Sig.FunSym) : Prop where
  carrier : MergedCarrier registry.theory op i u C n j h hi e
  loc : Local registry op i u carrier.view (deductionM op i u C n j h hi e)
  constructorC : Sig.isDestructor C = false
  arity_C : Sig.funArity C = n
  C_ne_op : C ≠ op
  C_ne_inv : C ≠ i
  C_ne_one : C ≠ u

/-- **A merged group's facts**, from the carrier's and the checks the kernel decides: normal
construction's check of the four symbols, the registry's shape, the arities, and that `C` is none
of the three. -/
theorem MergedLocal.ofCheck (carrier : MergedCarrier registry.theory op i u C n j h hi e)
    (hok : NormalConstruction.okB registry (mergedSymbols op i u C) = true)
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (hop : Sig.funArity op = 2) (hi1 : Sig.funArity i = 1) (hu : Sig.funArity u = 0)
    (hCn : Sig.funArity C = n) (hCo : C ≠ op) (hCi : C ≠ i) (hCu : C ≠ u) :
    MergedLocal registry op i u C n j h hi e where
  carrier := carrier
  loc :=
    { tests := carrier.tests (fun he => by rw [he, hop] at hi1; cases hi1)
        (fun he => by rw [he, hop] at hu; cases hu) (fun he => by rw [he, hi1] at hu; cases hu)
        hCo hCi hCu hCn
      split := hsplit
      payload := (NormalConstruction.okB_parts hok).2.1
      coerce := (NormalConstruction.okB_parts hok).1
      constructors :=
        ⟨NormalConstruction.okB_not_destructor hok (by simp [mergedSymbols, groupSymbols]),
          NormalConstruction.okB_not_destructor hok (by simp [mergedSymbols, groupSymbols]),
          NormalConstruction.okB_not_destructor hok (by simp [mergedSymbols, groupSymbols])⟩
      arity_op := hop
      arity_inv := hi1
      arity_one := hu
      kdOp := NormalConstruction.okB_kdTheory_mem hok (by simp [mergedSymbols, groupSymbols]) _
        (by rw [hop]; decide)
      kdInv := NormalConstruction.okB_kdTheory_mem hok (by simp [mergedSymbols, groupSymbols]) _
        (by rw [hi1]; decide) }
  constructorC := NormalConstruction.okB_not_destructor hok (by simp [mergedSymbols])
  arity_C := hCn
  C_ne_op := hCo
  C_ne_inv := hCi
  C_ne_one := hCu

namespace MergedLocal

variable (M : MergedLocal registry op i u C n j h hi e)

/-- **The closure at `C`**: the unit where the value is `e`; otherwise `coerce` the arguments
where needed, then `C`'s construction. -/
def cClosure : OtherClosure registry (deductionM op i u C n j h hi e) op i u where
  exists_block := ⟨fun acc _ args =>
      if args.length = n ∧ args[j]? = some (.func e []) then [kuOne registry M.loc.constructors]
      else args.flatMap (coerceTo registry acc) ++ [kuStep registry C M.constructorC args], by
    intro D hD _ acc t g args hacc hnd hg hgX hlen hargs
    dsimp only
    have hgC : g = C := by
      simp only [deductionM, mergedSymbols, hgX, Bool.false_or, decide_eq_true_eq] at hg
      exact hg
    subst g
    have hl : args.length = n := hlen.trans M.arity_C
    have hargsN : ∀ a ∈ args, registry.theory.normTerm a = a := fun a ha => (hargs a ha).1
    by_cases hf : args.length = n ∧ args[j]? = some (.func e [])
    · rw [ite_eq_left hf]
      obtain ⟨t', ext, hKU⟩ := M.loc.kuOne_extends hD hnd (t := t)
      refine ⟨t', ext, .inl ?_⟩
      rw [M.carrier.unit args hl hargsN hf.2]
      exact hKU
    · rw [ite_eq_right hf]
      have hne : args[j]? ≠ some (.func e []) := fun h' => hf ⟨hl, h'⟩
      obtain ⟨t₁, h₁, hKU⟩ := NonCancelling.coerceAll_extends (D := D)
        M.loc.coerce hacc args (fun v hv => (hargs v hv).2) hnd (fun _ h => h)
      obtain ⟨_, _, _, _, hs⟩ := M.loc.split
      have hmap : args.map registry.theory.normTerm = args :=
        (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
      obtain ⟨t₂, h₂, hres⟩ := Extends.construction (D := D)
        (kuApply_mem_of_split hs M.constructorC) h₁.criterion hlen (t := t₁)
        (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
        (fun _ => by
          rw [hD.normalApp C hg, hmap]
          simp [deductionM, normalAppM, M.C_ne_op, M.C_ne_inv, hne])
      exact ⟨t₂, h₁.trans h₂, .inl hres⟩⟩

/-- `KU` of each of a list of known terms, one after the other. -/
def kuOfAll (heads : List (TransparentHead registry)) (fresh : Bool) :
    GDetailedTrace Sig → List Sig.GTerm → GDetailedTrace Sig
  | _, [] => []
  | cur, v :: vs => kuOf registry heads fresh cur v ++
      kuOfAll heads fresh (cur ++ kuOf registry heads fresh cur v) vs

include M in
theorem kuOfAll_grows (heads : List (TransparentHead registry)) {D : TheoryDeduction Sig}
    (hsing : NotFollowsOk D)
    (harg : ∀ g, D.inT g = true → registry.theory.argwise g = false) {fresh : Bool}
    (hF : fresh = true → DeductionOrder.FreshFacts registry D) :
    ∀ (vs : List Sig.GTerm) {cur : GDetailedTrace Sig} {t : GState Sig},
    GSteps registry initialState cur t → Kept registry D heads fresh cur → (∀ v ∈ vs, Known t v) →
    ∃ t', Grows registry D heads fresh cur t (kuOfAll heads fresh cur vs) t' ∧
      ∀ v ∈ vs, GFact.KU v ∈ t'.persistent
  | [], _, t, _, hk, _ => ⟨t, Grows.refl hk t, fun _ h => absurd h List.not_mem_nil⟩
  | v :: vs, cur, t, hcur, hk, hK => by
      obtain ⟨t₁, g₁, hv⟩ := M.loc.kuOf_grows heads hsing harg hF hcur hk (hK v (by simp))
      obtain ⟨t₂, g₂, hvs⟩ := kuOfAll_grows heads hsing harg hF vs (g₁.steps hcur) g₁.kept
        fun w hw => (hK w (by simp [hw])).mono g₁.le.2
      refine ⟨t₂, g₁.trans g₂, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact g₂.le.2 hv
      · exact hvs w hw

/-- **`KU` at `C`**: the unit where the value is `e`; otherwise `KU` of the arguments, then `C`'s
construction. -/
def cKUClosure (heads : List (TransparentHead registry)) :
    OtherKUClosure registry (deductionM op i u C n j h hi e) op i u heads where
  exists_block := ⟨fun fresh acc _ args =>
      if args.length = n ∧ args[j]? = some (.func e []) then
        (if kuConcludedIn acc (.func u []) then [] else [kuOne registry M.loc.constructors])
      else kuOfAll heads fresh acc args ++ [kuStep registry C M.constructorC args], by
    intro D hD hl hsg hna fresh acc t g args hF hacc hk hg hgX hlen hargs
    dsimp only
    have hgC : g = C := by
      simp only [deductionM, mergedSymbols, hgX, Bool.false_or, decide_eq_true_eq] at hg
      exact hg
    subst g
    have hl' : args.length = n := hlen.trans M.arity_C
    have hargsN : ∀ a ∈ args, registry.theory.normTerm a = a := fun a ha => (hargs a ha).1
    by_cases hf : args.length = n ∧ args[j]? = some (.func e [])
    · rw [ite_eq_left hf, M.carrier.unit args hl' hargsN hf.2]
      by_cases hku : kuConcludedIn acc (.func u []) = true
      · rw [ite_eq_left hku]
        exact ⟨t, (Grows.refl hk t).toBy constFalse, (ku_mem_iff hacc).mpr hku⟩
      · rw [ite_eq_right hku]
        obtain ⟨t', ext, hKU⟩ := M.loc.kuOne_extends hD (t := t) hk.deduction
        exact ⟨t', (Grows.of_extends hk ext fun st hst => by
          rw [List.mem_singleton.mp hst]
          exact DeductionOrder.construction_plain (g := u) rfl).toBy constFalse, hKU⟩
    · rw [ite_eq_right hf]
      have hne : args[j]? ≠ some (.func e []) := fun h' => hf ⟨hl', h'⟩
      obtain ⟨t₁, g₁, hKU⟩ := M.kuOfAll_grows heads hsg hna hF args hacc hk
        fun v hv => (hargs v hv).2
      obtain ⟨_, _, _, _, hs⟩ := M.loc.split
      have hmap : args.map registry.theory.normTerm = args :=
        (List.map_congr_left fun a ha => (hargs a ha).1).trans (List.map_id _)
      obtain ⟨t₂, e₂, hres⟩ := Extends.construction (D := D)
        (kuApply_mem_of_split hs M.constructorC) g₁.kept.deduction hlen (t := t₁)
        (fun a ha => by rw [(hargs a ha).1]; exact hKU a ha)
        (fun _ => by
          rw [hD.normalApp C hg, hmap]
          simp [deductionM, normalAppM, M.C_ne_op, M.C_ne_inv, hne])
      have g₂ := Grows.of_extends g₁.kept e₂ fun st hst => by
        rw [List.mem_singleton.mp hst]
        exact DeductionOrder.construction_plain (g := C) rfl
      exact ⟨t₂, (g₁.trans g₂).toBy constFalse, hres⟩⟩

/-- **The merged group's closure on any run.** -/
def runClosure (heads : List (TransparentHead registry)) :
    RunClosure registry (deductionM op i u C n j h hi e) heads :=
  M.loc.runClosure heads M.cClosure (M.cKUClosure heads)

/-- **The tests on the patterns of a context**: the deconstruction rules at the second argument of
the product and at `C` have no admitted instance. -/
def patterns : NormalDeduction.PatternTests registry (deductionM op i u C n j h hi e) where
  never := neverAdmitsM op C
  unadmitted := constFalse₄
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound {g idx} hn t keys := by
    simp only [neverAdmitsM, neverAdmits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at hn
    rcases hn with ⟨rfl, hidx⟩ | rfl
    · simp [deductionM, admitsM, hidx]
    · simp [deductionM, admitsM, M.C_ne_op, M.C_ne_inv]
  unadmitted_sound _ h := absurd h Bool.false_ne_true
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-- **A merged group's slice**, with its order closure. -/
def slice (heads : List (TransparentHead registry)) : Slice registry heads where
  tests := deductionM op i u C n j h hi e
  onLayer := M.carrier.onLayer_of_normalAppM M.loc.arity_op M.loc.arity_inv M.loc.arity_one
    M.loc.inv_ne_op M.C_ne_op M.C_ne_inv M.arity_C
  notFollows p hp := absurd hp List.not_mem_nil
  commutative g _ _ t keys := by
    simp only [deductionM, admitsM]
    split_ifs <;> simp
  canonical g args hg ht :=
    M.carrier.normalAppM_of_normal M.loc.inv_ne_op M.loc.one_ne_op M.loc.one_ne_inv M.C_ne_op
      M.C_ne_inv M.C_ne_one g args hg ht
  closure := M.loc.localClosure M.cClosure
  patterns := M.patterns
  order := some (M.loc.localOrderClosure heads)
  rewrites := mergedRewrites op C
  rewrites_sound g hg _ idx t keys _ ha := by
    simp only [mergedRewrites, Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with rfl | rfl
    · simp only [deductionM, admitsM, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨rfl, ha⟩ := ha
      match keys, ha with
      | [k], ha =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
          simp [deductionM, normalAppM, ha.1]
    · simp [deductionM, admitsM, M.C_ne_op, M.C_ne_inv] at ha
  onePart := Refutation.Checker.groupIs op (some i) u [C]
  onePart_sound G hG := by
    simp only [Refutation.Checker.groupIs, Bool.and_eq_true, decide_eq_true_eq] at hG
    exact mergedOnePart M.loc.inv_ne_op hG.1.1.1 hG.1.1.2 hG.1.2 hG.2

end MergedLocal

end Tamalean.Metatheory.Theories.Group
