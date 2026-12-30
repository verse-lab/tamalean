module

public import Tamalean.Engine.Proof.Constraints.GroupSplit
public import Tamalean.Metatheory.Proof.Constraints.GroupConflictSound
public import Tamalean.Metatheory.Theory.GroupAtoms
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound

/-!
# The atoms the product split reads off a pattern: the proofs

What the checker reads off a pattern for the product split (`splitPatternAtoms`) is, in every
instance that realizes the context, an atom the split reads off the instance's normal form
(`splitPatternAtoms_sound`): the normal form is a product or an inverse, and the atom's
coefficient in it is not `0`.

By the coefficient law (`SymbolGroup.CoeffLaw`, of a group with an inverse, whose modulus is `0`),
the coefficient of `U` in the normal form of a pattern whose atoms are all atoms
(`groupAtom`, `DegreeAtom`) is the sum of the counts of the written atoms that normalize to `U`
(`coeff_eq_sum`).  A surviving atom's count and the counts of every written atom that may
normalize to the same term have one sign, so the sum has that sign and is not `0`.  Were the
normal form no product and no inverse, it would be the one term with a non-zero coefficient, with
coefficient `1`: the survivors would all normalize to it, which a survivor counted negatively, or
survivors weighing two or more, rule out.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Arithmetic -/

/-- A list without its repetitions has none. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | a :: as => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_eraseDups _⟩
      simp [List.mem_eraseDups, List.mem_filter] at h
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_add_one_of_le (List.length_filter_le _ as)

theorem int_mul_self_nonneg (c : Int) : 0 ≤ c * c := by
  by_cases h : 0 ≤ c
  · exact Int.mul_nonneg h h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (Int.lt_of_not_ge h) (Int.lt_of_not_ge h))

theorem int_eq_zero_of_mul_self_nonpos {c : Int} (h : c * c ≤ 0) : c = 0 := by
  rcases Int.lt_trichotomy c 0 with h' | h' | h'
  · have := Int.mul_pos_of_neg_of_neg h' h'; omega
  · exact h'
  · have := Int.mul_pos h' h'; omega

theorem filter_eq_self_singleton {α : Type} [DecidableEq α] {v : α} :
    ∀ {l : List α}, l.Nodup → v ∈ l → l.filter (fun q => decide (q = v)) = [v]
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, hnd, h => by
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      by_cases hxv : x = v
      · subst hxv
        have : l.filter (fun q => decide (q = x)) = [] :=
          List.filter_eq_nil_iff.mpr fun q hq hqx => hx (by simp at hqx; exact hqx ▸ hq)
        simp [this]
      · have hv : v ∈ l := by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hxv
          · exact h
        simp [hxv, filter_eq_self_singleton hnd' hv]

theorem cast_sum {α : Type} (f : α → Nat) :
    ∀ l : List α, ((l.map fun q => (f q : Int)).sum) = (((l.map f).sum : Nat) : Int)
  | [] => by simp
  | x :: l => by simp [cast_sum f l]

theorem sum_map_mul_left' {α : Type} (a : Int) (f : α → Int) :
    ∀ l : List α, (l.map fun q => a * f q).sum = a * (l.map f).sum
  | [] => by simp
  | x :: l => by simp [sum_map_mul_left' a f l, Int.mul_add]

/-! ## Sums over a pattern's atoms -/

/-- **A sum over a pattern's atoms, atom by atom**: for a list of distinct atoms that contains
every atom of the pattern, the sum is the sum over the list of each atom's count times `w`. -/
theorem patSum_eq_sum (G : SymbolGroup Sig.toGTermSignature) (p : Sig.GTermPattern) :
    ∀ (F : List Sig.GTermPattern) (w : Sig.GTermPattern → Int), F.Nodup →
      patSum G w p = patSum G (fun x => if x ∈ F then 0 else w x) p +
        (F.map fun q => patCoeff G q p * w q).sum
  | [], w, _ => by simp
  | q :: F, w, hnd => by
      obtain ⟨hq, hnd'⟩ := List.nodup_cons.mp hnd
      have ih := patSum_eq_sum G p F (fun y => if y = q then 0 else w y) hnd'
      have hw : (fun x => if x ∈ F then 0 else (fun y => if y = q then 0 else w y) x) =
          (fun x => if x ∈ q :: F then 0 else w x) := by
        funext x
        by_cases h₁ : x = q <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
      have hF : (F.map fun x => patCoeff G x p * (if x = q then 0 else w x)) =
          F.map fun x => patCoeff G x p * w x :=
        List.map_congr_left fun x hx => by
          have : x ≠ q := fun h => hq (h ▸ hx)
          simp [this]
      rw [patSum_split G w q p, ih, hw, hF]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- **The coefficient in a pattern's normal form, atom by atom**, in a group with an inverse: for
a list of distinct atoms containing the pattern's, all of them atoms, the coefficient of `U` is the
sum of the counts of those that normalize to `U`. -/
theorem coeff_eq_sum (T : GTheory Sig) {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.CoeffLaw T.normTerm) {i : Sig.FunSym} (hi : G.inv = some i)
    (tv : Sig.TermValuation) (p : Sig.GTermPattern) (F : List Sig.GTermPattern) (hnd : F.Nodup)
    (hF : ∀ x ∈ G.atomsP p, x ∈ F) (hatom : ∀ x ∈ F, DegreeAtom T G tv x) (U : Sig.GTerm) :
    G.coeff U (T.normTerm (p.eval tv)) =
      (F.map fun q => patCoeff G q p * if T.normTerm (q.eval tv) = U then 1 else 0).sum := by
  have h := patSum_coeff T hlaw tv U p
  rw [SymbolGroup.modulus_of_inv hi, Int.emod_zero, Int.emod_zero] at h
  rw [h, patSum_eq_sum G p F _ hnd]
  have hz : patSum G (fun x => if x ∈ F then 0 else
      G.coeff U (T.normTerm (x.eval tv))) p = 0 := by
    rw [patSum_congr G p (w' := fun _ => 0) fun x hx => by simp [hF x hx]]
    exact patSum_zero G p
  rw [hz, Int.zero_add]
  congr 1
  exact List.map_congr_left fun q hq => by rw [degreeAtom_coeff (hatom q hq)]

/-- A sum over a sublist chosen by a filter is at most the sum, where every term is at least `0`. -/
theorem sum_filter_le {α : Type} (f : α → Int) (P : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → ((l.filter P).map f).sum ≤ (l.map f).sum
  | [], _ => by simp
  | x :: l, h => by
      have ih := sum_filter_le f P l fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hx := h x List.mem_cons_self
      by_cases hp : P x = true
      · simp [hp]; omega
      · simp [hp]; omega

/-- A term not headed by the group has coefficient `0` or `1` at itself. -/
theorem coeff_self_of_not_headed {G : SymbolGroup Sig.toGTermSignature} {x : Sig.GTerm}
    (h : G.headedT x = false) : G.coeff x x = 0 ∨ G.coeff x x = 1 := by
  match x, h with
  | .fresh _, _ => simp [SymbolGroup.coeff, SymbolGroup.degree]
  | .const _, _ => simp [SymbolGroup.coeff, SymbolGroup.degree]
  | .func f [a, b], h =>
      have hf : f ≠ G.op := by simpa [SymbolGroup.headedT] using h
      simp [SymbolGroup.coeff, SymbolGroup.degree, hf, em]
  | .func f [a], h =>
      have hf : G.inv ≠ some f := by simpa [SymbolGroup.headedT] using h
      simp [SymbolGroup.coeff, SymbolGroup.degree, hf, em]
  | .func f [], _ =>
      by_cases hu : f = G.unit <;> simp [SymbolGroup.coeff, SymbolGroup.degree, hu, em]
  | .func f (_ :: _ :: _ :: _), _ => simp [SymbolGroup.coeff, SymbolGroup.degree, em]

/-! ## The atoms the split reads -/

/-- **What the checker reads off a pattern for the product split is sound**: at a valuation that
realizes the context, in a group with an inverse and the coefficient law, the normal form of an
atom it reads off `t` is an atom the split reads off the normal form of `t`. -/
theorem splitPatternAtoms_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {G : SymbolGroup Sig.toGTermSignature} (hlaw : G.CoeffLaw registry.theory.normTerm)
    {i : Sig.FunSym} (hi : G.inv = some i) {t u : Sig.GTermPattern}
    (hu : u ∈ splitPatternAtoms registry G ctx t) :
    registry.theory.normTerm (u.eval tv) ∈
      G.splitAtoms (registry.theory.normTerm (t.eval tv)) := by
  have hres := resolveN_sound registry.theory tv (ctxDefs_sound registry henv)
    ((ctxDefs registry.theory ctx).length + 1)
  have hneqs : ∀ e ∈ (negEqs ctx).map fun (a, b) =>
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a,
        resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b),
      registry.theory.normTerm (e.1.eval tv) ≠ registry.theory.normTerm (e.2.eval tv) := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
    dsimp only
    rw [hres, hres]
    exact negEqs_sound registry henv _ hxy
  unfold splitPatternAtoms at hu
  dsimp only at hu
  generalize hrt : t = rt at hu ⊢
  split at hu
  · cases hu
  rename_i hall
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hall
  split at hu
  rotate_left
  · cases hu
  rename_i hweight
  generalize hus : (G.atomsP rt).eraseDups = us at hall hu hweight
  have hnd : us.Nodup := hus ▸ nodup_eraseDups _
  have hF : ∀ x ∈ G.atomsP rt, x ∈ us := fun x hx => hus ▸ List.mem_eraseDups.mpr hx
  have hatom : ∀ x ∈ us, DegreeAtom registry.theory G tv x :=
    fun x hx => groupAtom_degreeAtom registry henv G x (hall x hx)
  have hsum := coeff_eq_sum registry.theory hlaw hi tv rt us hnd hF hatom
  generalize hsurvdef : us.filter _ = surv at hu hweight
  obtain ⟨P, hP⟩ : ∃ P, us.filter P = surv := ⟨_, hsurvdef⟩
  -- the count of an atom that normalizes to a survivor's normal form has the survivor's sign
  have hsurv : ∀ v ∈ surv, v ∈ us ∧ patCoeff G v rt ≠ 0 ∧ ∀ q ∈ us,
      0 ≤ patCoeff G v rt * (patCoeff G q rt *
        if registry.theory.normTerm (q.eval tv) = registry.theory.normTerm (v.eval tv)
        then 1 else 0) := by
    intro v hv
    rw [← hsurvdef] at hv
    obtain ⟨hvu, hc⟩ := List.mem_filter.mp hv
    simp only [Bool.and_eq_true, ne_eq, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    refine ⟨hvu, hc.1, fun q hq => ?_⟩
    rcases hc.2 q hq with (rfl | h) | h
    · split <;> simp [int_mul_self_nonneg]
    · split
      · rw [Int.mul_one, Int.mul_comm]; exact h
      · simp
    · have := atomsApart_sound registry henv hneqs (sortConds_resCond registry henv hres) h
      simp [this]
  -- a survivor has a non-zero coefficient, of its count's sign
  have hcoeff : ∀ v ∈ surv, patCoeff G v rt * patCoeff G v rt ≤ patCoeff G v rt *
      G.coeff (registry.theory.normTerm (v.eval tv)) (registry.theory.normTerm (rt.eval tv)) := by
    intro v hv
    obtain ⟨hvu, -, hnn⟩ := hsurv v hv
    rw [hsum, ← sum_map_mul_left']
    have hle := sum_filter_le (fun q => patCoeff G v rt * (patCoeff G q rt *
      if registry.theory.normTerm (q.eval tv) = registry.theory.normTerm (v.eval tv) then 1 else 0))
      (fun q => decide (q = v)) us hnn
    have hone : us.filter (fun q => decide (q = v)) = [v] := filter_eq_self_singleton hnd hvu
    rw [hone] at hle
    simpa using hle
  have hne0 : ∀ v ∈ surv, ∀ X, patCoeff G v rt * patCoeff G v rt ≤ patCoeff G v rt * X →
      X ≠ 0 := by
    intro v hv X h h0
    rw [h0, Int.mul_zero] at h
    exact (hsurv v hv).2.1 (int_eq_zero_of_mul_self_nonpos h)
  refine SymbolGroup.mem_splitAtoms.mpr ⟨?_, hne0 u hu _ (hcoeff u hu)⟩
  -- the normal form is a product or an inverse
  cases hhead : G.headedT (registry.theory.normTerm (rt.eval tv)) with
  | true => rfl
  | false =>
    exfalso
    generalize hXX : registry.theory.normTerm (rt.eval tv) = X at hhead hcoeff hsum
    -- every survivor normalizes to the normal form
    have hto : ∀ v ∈ surv, registry.theory.normTerm (v.eval tv) = X ∧
        patCoeff G v rt * patCoeff G v rt ≤ patCoeff G v rt * G.coeff X X := by
      intro v hv
      have hc := hcoeff v hv
      rcases SymbolGroup.coeff_ne_zero_cases (hne0 v hv _ hc) with h | h
      · rw [hhead] at h; cases h
      · exact ⟨h.symm, by rw [← h] at hc; exact hc⟩
    have hself := coeff_self_of_not_headed hhead
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hweight
    by_cases hneg : ∃ v ∈ surv, patCoeff G v rt < 0
    · -- a survivor counted negatively: the coefficient would be negative
      obtain ⟨v, hv, hlt⟩ := hneg
      have := (hto v hv).2
      have hsq : 0 < patCoeff G v rt * patCoeff G v rt := Int.mul_pos_of_neg_of_neg hlt hlt
      rcases hself with h | h <;> rw [h] at this
      · rw [Int.mul_zero] at this; omega
      · rw [Int.mul_one] at this; omega
    · -- survivors weighing two or more, none counted negatively
      simp only [not_exists, not_and, Int.not_lt] at hneg
      have hw : 2 ≤ (surv.map fun u => (patCoeff G u rt).natAbs).sum := by
        rcases hweight with hw | ⟨v, hv, hlt⟩
        · exact hw
        · exact absurd (hneg v hv) (by omega)
      have hpos : ∀ q ∈ us, 0 ≤ patCoeff G q rt *
          if registry.theory.normTerm (q.eval tv) = X then 1 else 0 := by
        intro q hq
        split
        · rename_i hqX
          rw [Int.mul_one]
          have h1 := (hsurv u hu).2.2 q hq
          rw [(hto u hu).1] at h1
          simp only [hqX, ite_true, Int.mul_one] at h1
          have hcu : 0 < patCoeff G u rt := by
            have := hneg u hu
            have := (hsurv u hu).2.1
            omega
          by_contra hq'
          have := Int.mul_neg_of_pos_of_neg hcu (Int.lt_of_not_ge hq')
          omega
        · simp
      rw [← hP] at hw hto hneg
      have hge := sum_filter_le _ P us hpos
      rw [← hsum X] at hge
      have hsv : ∀ v ∈ us.filter P, (patCoeff G v rt *
          if registry.theory.normTerm (v.eval tv) = X then 1 else 0) =
            ((patCoeff G v rt).natAbs : Int) := by
        intro v hv
        simp only [(hto v hv).1, ite_true, Int.mul_one]
        exact (Int.natAbs_of_nonneg (hneg v hv)).symm
      rw [List.map_congr_left hsv] at hge
      have hcast : (((us.filter P).map fun v => ((patCoeff G v rt).natAbs : Int)).sum) =
          (((us.filter P).map fun v => (patCoeff G v rt).natAbs).sum : Nat) :=
        cast_sum _ _
      rw [hcast] at hge
      rcases hself with h | h <;> rw [h] at hge <;> omega

/-- A sum of zeros is zero. -/
theorem sum_eq_zero_of_all : ∀ l : List Int, (∀ y ∈ l, y = 0) → l.sum = 0
  | [], _ => rfl
  | y :: l, h => by
      rw [List.sum_cons, h y List.mem_cons_self,
        sum_eq_zero_of_all l fun z hz => h z (List.mem_cons_of_mem _ hz)]
      rfl

/-- **Every atom of an instance comes from a written atom**: where every atom written in `t` is
an atom (`patternAtomsOk`), a term with a non-zero coefficient in the normal form of an instance
that realizes the context is the normal form of an atom written in `t` with a non-zero count. -/
theorem patternAtoms_cover (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {G : SymbolGroup Sig.toGTermSignature} (hlaw : G.CoeffLaw registry.theory.normTerm)
    {i : Sig.FunSym} (hi : G.inv = some i) {t : Sig.GTermPattern}
    (hok : patternAtomsOk registry G ctx t = true) {U : Sig.GTerm}
    (hU : G.coeff U (registry.theory.normTerm (t.eval tv)) ≠ 0) :
    ∃ q ∈ G.atomsP t, patCoeff G q t ≠ 0 ∧ registry.theory.normTerm (q.eval tv) = U := by
  unfold patternAtomsOk at hok
  dsimp only at hok
  simp only [List.all_eq_true] at hok
  generalize hus : (G.atomsP t).eraseDups = us at hok
  have hnd : us.Nodup := hus ▸ nodup_eraseDups _
  have hF : ∀ x ∈ G.atomsP t, x ∈ us := fun x hx => hus ▸ List.mem_eraseDups.mpr hx
  have hatom : ∀ x ∈ us, DegreeAtom registry.theory G tv x :=
    fun x hx => groupAtom_degreeAtom registry henv G x (hok x hx)
  rw [coeff_eq_sum registry.theory hlaw hi tv t us hnd hF hatom U] at hU
  by_contra hno
  apply hU
  refine sum_eq_zero_of_all _ fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  have hq' : q ∈ G.atomsP t := List.mem_eraseDups.mp (hus ▸ hq)
  by_cases hc : patCoeff G q t = 0
  · simp [hc]
  · by_cases he : registry.theory.normTerm (q.eval tv) = U
    · exact absurd ⟨q, hq', hc, he⟩ hno
    · simp [he]

end Tamalean.Metatheory.Refutation.Checker
