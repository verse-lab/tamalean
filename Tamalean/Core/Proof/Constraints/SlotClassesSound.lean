module

public import Tamalean.Engine.Proof.Constraints.SlotClasses
public import Tamalean.Core.Proof.Constraints.ConstraintSound

/-!
# The classes of slots: the proofs

The soundness of the classes of slots the context's equalities identify, which the merge of two
nodes (`NodeEqSound.lean`), edge uniqueness (`EdgesSound.lean`), the open-equality closer
(`OpenEqualitySound.lean`) and the instance of a universal (`InstantiateSound.lean`) read: two
slots of one class are one time point (`sameSlot_sound`).
The cycle and slot-equality closers of `SlotClasses.lean` are the search's judgement, and no proof
reads them.  The code is in `SlotClasses.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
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

theorem slotClasses_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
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
theorem sameSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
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

end Tamalean.Core.Refutation.Checker
