module

public import Tamalean.Engine.Proof.Constraints.SlotClasses
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound

/-!
# The classes of slots: the proofs

The soundness of the classes of slots the context's equalities identify, which the merge of two
nodes (`NodeEqSound.lean`), edge uniqueness (`EdgesSound.lean`), the open-equality closer
(`OpenEqualitySound.lean`) and the instance of a universal (`InstantiateSound.lean`) read: two
slots of one class are one time point (`sameSlot_sound`); and the soundness of the cycle and
slot-equality closers built on them.  The code is in `SlotClasses.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The classes of the slots -/

/-- A slot and its class in a table whose entries hold are one time point. -/
theorem classRep_sound {iv : TimeValuation} {cls : List (Nat × Nat)}
    (hcls : ∀ p ∈ cls, iv ⟨p.1⟩ = iv ⟨p.2⟩) (s : Nat) : iv ⟨classRep cls s⟩ = iv ⟨s⟩ := by
  unfold classRep
  cases hf : cls.find? (·.1 == s) with
  | none => rfl
  | some p =>
      have hs : p.1 = s := by simpa using List.find?_some hf
      simp only [Option.map_some, Option.getD_some]
      rw [← hs]
      exact (hcls p (List.mem_of_find?_eq_some hf)).symm

/-- Entering a slot with a slot of its time point keeps a table whose entries hold. -/
private theorem enter_sound {iv : TimeValuation} {cls : List (Nat × Nat)}
    (hcls : ∀ p ∈ cls, iv ⟨p.1⟩ = iv ⟨p.2⟩) (x r : Nat) (hxr : iv ⟨x⟩ = iv ⟨r⟩) :
    ∀ p ∈ (if cls.any (·.1 == x) then cls else (x, r) :: cls), iv ⟨p.1⟩ = iv ⟨p.2⟩ := by
  intro p hp
  split at hp
  · exact hcls p hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hxr
    · exact hcls p hp

theorem mergeClass_sound {iv : TimeValuation} {cls : List (Nat × Nat)}
    (hcls : ∀ p ∈ cls, iv ⟨p.1⟩ = iv ⟨p.2⟩) {s t : Nat} (hst : iv ⟨s⟩ = iv ⟨t⟩) :
    ∀ p ∈ mergeClass cls s t, iv ⟨p.1⟩ = iv ⟨p.2⟩ := by
  have hs := classRep_sound hcls s
  have ht := classRep_sound hcls t
  -- the two representatives are one time point, whichever is the greater
  have hrep : iv ⟨max (classRep cls s) (classRep cls t)⟩
      = iv ⟨min (classRep cls s) (classRep cls t)⟩ := by
    rcases Nat.le_total (classRep cls s) (classRep cls t) with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, hs, ht, hst]
    · rw [Nat.max_eq_left h, Nat.min_eq_right h, hs, ht, hst]
  intro p hp
  simp only [mergeClass] at hp
  by_cases hrr : (classRep cls s == classRep cls t) = true
  · rw [ite_eq_left hrr] at hp
    exact hcls p hp
  · rw [ite_eq_right hrr, List.mem_map] at hp
    obtain ⟨⟨x, r⟩, hq, rfl⟩ := hp
    have hxr : iv ⟨x⟩ = iv ⟨r⟩ :=
      enter_sound (enter_sound hcls s _ hs.symm) t _ ht.symm _ hq
    dsimp only
    split
    · rename_i hr
      have hr' : r = max (classRep cls s) (classRep cls t) := by simpa using hr
      dsimp only
      rw [hxr, hr', hrep]
    · exact hxr

theorem slotClasses_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ p ∈ slotClasses ctx, iv ⟨p.1⟩ = iv ⟨p.2⟩ := by
  have hfold : ∀ (l : Ctx Sig) (cls : List (Nat × Nat)),
      (∀ c ∈ l, c.holds registry dt tv iv π) → (∀ p ∈ cls, iv ⟨p.1⟩ = iv ⟨p.2⟩) →
      ∀ p ∈ l.foldl (fun cls c => match c with
        | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
        | _ => cls) cls, iv ⟨p.1⟩ = iv ⟨p.2⟩ := by
    intro l
    induction l with
    | nil => intro cls _ hcls; exact hcls
    | cons c l ih =>
        intro cls hl hcls
        simp only [List.foldl_cons]
        apply ih _ (fun d hd => hl d (List.mem_cons_of_mem _ hd))
        split
        · rename_i s t
          have hst := hl _ (List.mem_cons_self ..)
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hst
          exact mergeClass_sound hcls hst
        · exact hcls
  exact hfold ctx [] henv (by simp)

/-- **Two slots `sameSlot` relates are one time point.** -/
theorem sameSlot_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s t : TimeMetaId}
    (h : sameSlot ctx s t = true) : iv s = iv t := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · have hcls := slotClasses_sound registry henv
    have hs := classRep_sound hcls s.val
    have ht := classRep_sound hcls t.val
    rw [h] at hs
    exact hs.symm.trans ht

/-- Every ordering between classes holds between their time points. -/
theorem classOrderings_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ e ∈ classOrderings ctx, iv ⟨e.1⟩ < iv ⟨e.2⟩ := by
  intro e he
  simp only [classOrderings, List.mem_filterMap] at he
  obtain ⟨c, hc, hce⟩ := he
  split at hce
  · rename_i s t
    cases hce
    have hlt := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hlt
    have hcls := slotClasses_sound registry henv
    simp only [classRep_sound hcls]
    exact hlt
  · simp at hce

/-! ## A cycle of orderings -/

theorem cycleCore_subset : ∀ (n : Nat) (es : List (Nat × Nat)), ∀ e ∈ cycleCore n es, e ∈ es := by
  intro n
  induction n with
  | zero => intro es e he; exact he
  | succ n ih =>
      intro es e he
      simp only [cycleCore] at he
      split at he
      · exact he
      · exact (List.mem_filter.mp (ih _ e he)).1

/-- A non-empty list has an element whose earlier side is least. -/
private theorem exists_least_source (f : Nat → Nat) :
    ∀ es : List (Nat × Nat), es ≠ [] → ∃ e ∈ es, ∀ d ∈ es, f e.1 ≤ f d.1
  | [], h => absurd rfl h
  | [e], _ => ⟨e, by simp, by simp⟩
  | e :: e' :: es, _ => by
      obtain ⟨m, hm, hmin⟩ := exists_least_source f (e' :: es) (by simp)
      by_cases h : f e.1 ≤ f m.1
      · refine ⟨e, by simp, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_trans h (hmin d hd)
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact hmin d hd

/-- **Soundness of the cycle closer.**  A context it accepts has no realization. -/
theorem cyclicOrder_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : cyclicOrder ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [cyclicOrder, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true, beq_iff_eq] at hchk
  obtain ⟨hne, hpred⟩ := hchk
  have hlt : ∀ e ∈ cycleCore (classOrderings ctx).length (classOrderings ctx),
      iv ⟨e.1⟩ < iv ⟨e.2⟩ :=
    fun e he => classOrderings_sound registry henv e (cycleCore_subset _ _ e he)
  -- the ordering left with the least earlier side has one before it
  obtain ⟨e, he, hmin⟩ := exists_least_source (fun n => iv ⟨n⟩) _ hne
  obtain ⟨d, hd, hde⟩ := hpred e he
  have h1 := hlt d hd
  have h2 : iv ⟨e.1⟩ ≤ iv ⟨d.1⟩ := hmin d hd
  rw [hde] at h1
  omega

/-! ## A negated equality inside one class -/

/-- **Soundness of the slot-equality closer.**  A context it accepts has no realization. -/
theorem slotEqClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : slotEqClash ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [slotEqClash, List.any_eq_true] at hchk
  obtain ⟨c, hc, hcc⟩ := hchk
  split at hcc
  · rename_i a b
    have hneg := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hneg
    have hcls := slotClasses_sound registry henv
    have ha : iv ⟨classRep (slotClasses ctx) a.val⟩ = iv a := classRep_sound hcls a.val
    have hb : iv ⟨classRep (slotClasses ctx) b.val⟩ = iv b := classRep_sound hcls b.val
    rw [beq_iff_eq] at hcc
    rw [hcc] at ha
    exact hneg (ha.symm.trans hb)
  · simp at hcc

end Tamalean.Metatheory.Refutation.Checker
