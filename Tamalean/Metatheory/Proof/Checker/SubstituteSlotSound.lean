module

public import Tamalean.Engine.Proof.Checker.SubstituteSlot
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Normalized.FormulaInstSound
import Tamalean.Metatheory.Proof.Checker.InstantiateSound

/-!
# Substituting a slot: the proof

Under a valuation with `iv s = iv t`, a constraint and its renaming of `t` to `s` mean the same
(`Constraint.holds_renameSlot`): the renaming reads `iv ∘ slotTo s t`, which is `iv`; a formula
is renamed only where the renaming is capture-free (`NNFFormula.evalT_subst`).  The copies the
case drops leave its set of constraints as it was (`mem_dropFlaggedCopies`), so the renamed
context holds exactly where the context does, under the same valuations and provider assignment
(`substituteSlotCtx_iff`).  The case is that context, less the equation of `s` and `t` where no
other constraint names `t` (`dropSlotEquation`): the step is sound by weakening, and a realization
of the case realizes the context once `t` is given the time point of `s`
(`dropSlotEquation_realizes`), which no other constraint reads.  The code it is about is in
`SubstituteSlot.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The renaming -/

/-- The renaming moves no time point where `s` and `t` are one. -/
theorem slotTo_comp {s t : TimeMetaId} {iv : TimeValuation} (h : iv s = iv t) :
    (fun u => iv (slotTo s t u)) = iv := funext fun u => by
  unfold slotTo
  split
  · rename_i hu
    rw [hu, h]
  · rfl

/-- The renaming gives `s` or the slot itself. -/
theorem slotTo_eq_or (s t u : TimeMetaId) : slotTo s t u = s ∨ slotTo s t u = u := by
  unfold slotTo
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **A formula and its renaming mean the same** where `s` and `t` are one time point. -/
theorem renameSlotFormula_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) {s t : TimeMetaId}
    {tv : Sig.TermValuation} {iv : TimeValuation} (h : iv s = iv t) (φ : NNFFormula Sig) :
    (renameSlotFormula s t φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  unfold renameSlotFormula
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [NNFFormula.evalT_subst T dt φ _ _ tv iv hc.2, slotTo_comp h]
    simp only [GTermPattern.eval_metaVar]
    exact (NNFFormula.evalT_normalizeTv T dt φ tv iv).symm
  · exact Iff.rfl

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint and its renaming mean the same** where `s` and `t` are one time point: the
renaming of a slot reads `iv ∘ slotTo s t`, which is `iv`. -/
theorem Constraint.holds_renameSlot (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {s t : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation} (h : iv s = iv t)
    (c : Constraint Sig) :
    (c.renameSlot s t).holds registry dt tv iv π ↔ c.holds registry dt tv iv π := by
  cases c with
  | formula φ | solved φ => exact renameSlotFormula_evalT registry.theory dt h φ
  | termCondition _ | irreducible _ | irreducibleAC _ => exact Iff.rfl
  | node u n =>
      show (Constraint.node u n).holds registry dt tv (fun j => iv (slotTo s t j)) π ↔ _
      rw [slotTo_comp h]
  | edge u k v l =>
      show (Constraint.edge u k v l).holds registry dt tv (fun j => iv (slotTo s t j)) π ↔ _
      rw [slotTo_comp h]
  | chain u k v l =>
      show (Constraint.chain u k v l).holds registry dt tv (fun j => iv (slotTo s t j)) π ↔ _
      rw [slotTo_comp h]
  | last u =>
      show (Constraint.last u).holds registry dt tv (fun j => iv (slotTo s t j)) π ↔ _
      rw [slotTo_comp h]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The constraint as the case writes it is the constraint or its renaming. -/
theorem renameSlotTagged_fst (s t : TimeMetaId) (c : Constraint Sig) :
    (renameSlotTagged s t c).1 = c ∨ (renameSlotTagged s t c).1 = c.renameSlot s t := by
  unfold renameSlotTagged
  split
  · exact .inl rfl
  · exact .inr rfl

/-- An equation of `s` and `t` is written as it is. -/
theorem renameSlotTagged_of_eq {s t : TimeMetaId} {c : Constraint Sig}
    (h : isSlotEquation s t c = true) : renameSlotTagged s t c = (c, false) := by
  unfold renameSlotTagged
  rw [h, Bool.true_or]; rfl

/-- A constraint that does not name `t` is written as it is. -/
theorem renameSlotTagged_of_not_mentions {s t : TimeMetaId} {c : Constraint Sig}
    (h : c.mentionsSlot t = false) : renameSlotTagged s t c = (c, false) := by
  unfold renameSlotTagged
  rw [h, Bool.not_false, Bool.or_true]; rfl

/-- **The constraint as the case writes it means what the constraint means** where `s` and `t`
are one time point. -/
theorem holds_renameSlotTagged (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {s t : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation} (h : iv s = iv t)
    (c : Constraint Sig) :
    (renameSlotTagged s t c).1.holds registry dt tv iv π ↔ c.holds registry dt tv iv π := by
  rcases renameSlotTagged_fst s t c with he | he <;> rw [he]
  exact Constraint.holds_renameSlot registry dt h c

/-! ## The copies dropped -/

/-- **Dropping the flagged copies keeps every constraint**: what is left is what was there, each
at least once. -/
theorem mem_dropFlaggedCopies {x : Constraint Sig} :
    ∀ {L : List (Constraint Sig × Bool)}, x ∈ dropFlaggedCopies L ↔ x ∈ L.map Prod.fst
  | [] => by simp [dropFlaggedCopies]
  | (c, b) :: rest => by
      have ih := mem_dropFlaggedCopies (x := x) (L := rest)
      unfold dropFlaggedCopies
      split
      · rename_i hb
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hb
        obtain ⟨-, p, hp, hpc⟩ := hb
        rw [ih, List.map_cons, List.mem_cons]
        constructor
        · exact .inr
        · rintro (rfl | hx)
          · exact List.mem_map.mpr ⟨p, hp, hpc⟩
          · exact hx
      · rw [List.mem_cons, ih, List.map_cons, List.mem_cons]

/-- **Dropping the flagged copies keeps the order**: what is left is a sublist. -/
theorem dropFlaggedCopies_sublist :
    ∀ L : List (Constraint Sig × Bool), (dropFlaggedCopies L).Sublist (L.map Prod.fst)
  | [] => List.Sublist.slnil
  | (c, b) :: rest => by
      unfold dropFlaggedCopies
      split
      · exact (dropFlaggedCopies_sublist rest).cons _
      · exact (dropFlaggedCopies_sublist rest).cons_cons _

/-- **A constraint of the case is one of the context as the case writes it.** -/
theorem mem_substituteSlotCtx {s t : TimeMetaId} {ctx : Ctx Sig} {x : Constraint Sig} :
    x ∈ substituteSlotCtx s t ctx ↔ ∃ c ∈ ctx, (renameSlotTagged s t c).1 = x := by
  unfold substituteSlotCtx
  rw [mem_dropFlaggedCopies, List.map_map]
  simp only [List.mem_map, Function.comp_apply]

/-- An equation of `s` and `t` of the context is one of the case. -/
theorem eq_mem_substituteSlotCtx {s t : TimeMetaId} {ctx : Ctx Sig} {c : Constraint Sig}
    (hc : c ∈ ctx) (h : isSlotEquation s t c = true) : c ∈ substituteSlotCtx s t ctx :=
  mem_substituteSlotCtx.mpr ⟨c, hc, by rw [renameSlotTagged_of_eq h]⟩

/-! ## The map of constraints

The case is the context with each constraint as the case writes it (`slotMap`), the copies
dropped: the two have the same constraints (`mem_substituteSlotCtx_iff`).  What the map does to
each kind of constraint is what the invariants of the completeness statements read. -/

/-- **The constraint as the case writes it**: an equation of `s` and `t` as it is, every other
constraint renamed (`Constraint.renameSlot`). -/
@[expose] def slotMap (s t : TimeMetaId) (c : Constraint Sig) : Constraint Sig :=
  (renameSlotTagged s t c).1

theorem slotTo_of_ne {s t u : TimeMetaId} (h : u ≠ t) : slotTo s t u = u := by
  simp [slotTo, h]

theorem slotTo_self (s t : TimeMetaId) : slotTo s t t = s := by
  simp [slotTo]

/-- The renaming keeps the slot it renames to. -/
theorem slotTo_left (s t : TimeMetaId) : slotTo s t s = s := by
  unfold slotTo
  split <;> rfl

/-- **A formula that does not name `t` is renamed to itself.** -/
theorem renameSlotFormula_of_not_mem {s t : TimeMetaId} {φ : NNFFormula Sig}
    (h : t ∉ φ.timeMetas) : renameSlotFormula s t φ = φ := by
  unfold renameSlotFormula
  split
  · rename_i h'
    rw [Bool.and_eq_true, List.contains_iff_mem] at h'
    exact absurd h'.1 h
  · rfl

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint that does not name `t` is renamed to itself.** -/
theorem Constraint.renameSlot_of_not_mentions {s t : TimeMetaId} {c : Constraint Sig}
    (h : c.mentionsSlot t = false) : c.renameSlot s t = c := by
  have hm : t ∉ c.timeMetas := fun h' => by
    rw [Constraint.mentionsSlot, List.contains_iff_mem.mpr h'] at h
    cases h
  cases c with
  | formula φ =>
      exact congrArg Constraint.formula (renameSlotFormula_of_not_mem hm)
  | solved φ =>
      exact congrArg Constraint.solved (renameSlotFormula_of_not_mem hm)
  | node u n =>
      simp only [Constraint.timeMetas, List.mem_singleton] at hm
      simp only [Constraint.renameSlot, slotTo_of_ne (Ne.symm hm)]
  | last u =>
      simp only [Constraint.timeMetas, List.mem_singleton] at hm
      simp only [Constraint.renameSlot, slotTo_of_ne (Ne.symm hm)]
  | edge u k v l | chain u k v l =>
      simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hm
      simp only [Constraint.renameSlot, slotTo_of_ne (Ne.symm hm.1), slotTo_of_ne (Ne.symm hm.2)]
  | termCondition _ | irreducible _ | irreducibleAC _ => rfl

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The map renames a constraint that is no equation of `s` and `t`. -/
theorem slotMap_of_not_eq {s t : TimeMetaId} {c : Constraint Sig}
    (h : isSlotEquation s t c = false) : slotMap s t c = c.renameSlot s t := by
  unfold slotMap renameSlotTagged
  by_cases hm : c.mentionsSlot t = true
  · simp [h, hm]
  · simp only [Bool.not_eq_true] at hm
    simp [h, hm, Constraint.renameSlot_of_not_mentions hm]

/-- **The map is the renaming, but at an equation of `s` and `t`.** -/
theorem slotMap_eq (s t : TimeMetaId) (c : Constraint Sig) :
    slotMap s t c = if isSlotEquation s t c = true then c else c.renameSlot s t := by
  unfold slotMap renameSlotTagged
  by_cases he : isSlotEquation s t c = true
  · simp [he]
  · by_cases hm : c.mentionsSlot t = true
    · simp [he, hm]
    · simp only [Bool.not_eq_true] at hm
      simp [he, hm, Constraint.renameSlot_of_not_mentions hm]

@[simp] theorem slotMap_node (s t u : TimeMetaId) (n : Node Sig) :
    slotMap s t (.node u n) = .node (slotTo s t u) n := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

@[simp] theorem slotMap_edge (s t u : TimeMetaId) (k : Nat) (v : TimeMetaId) (l : Nat) :
    slotMap s t (.edge u k v l : Constraint Sig) = .edge (slotTo s t u) k (slotTo s t v) l := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

@[simp] theorem slotMap_chain (s t u : TimeMetaId) (k : Nat) (v : TimeMetaId) (l : Nat) :
    slotMap s t (.chain u k v l : Constraint Sig) = .chain (slotTo s t u) k (slotTo s t v) l := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

@[simp] theorem slotMap_termCondition (s t : TimeMetaId) (c : GTermCondition Sig.toGTermSignature) :
    slotMap s t (.termCondition c : Constraint Sig) = .termCondition c := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

@[simp] theorem slotMap_irreducible (s t : TimeMetaId) (p : Sig.GTermPattern) :
    slotMap s t (.irreducible p : Constraint Sig) = .irreducible p := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

@[simp] theorem slotMap_irreducibleAC (s t : TimeMetaId) (p : Sig.GTermPattern) :
    slotMap s t (.irreducibleAC p : Constraint Sig) = .irreducibleAC p := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

@[simp] theorem slotMap_last (s t u : TimeMetaId) :
    slotMap s t (.last u : Constraint Sig) = .last (slotTo s t u) := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

/-- The record of an opened existential as the case writes it: renamed (`renameSlotFormula`). -/
@[simp] theorem slotMap_solved (s t : TimeMetaId) (φ : NNFFormula Sig) :
    slotMap s t (.solved φ) = .solved (renameSlotFormula s t φ) := by
  simp [slotMap_eq, isSlotEquation, Constraint.renameSlot]

/-- A formula as the case writes it: as it is, or renamed (`renameSlotFormula`). -/
theorem slotMap_formula (s t : TimeMetaId) (φ : NNFFormula Sig) :
    slotMap s t (.formula φ) = .formula φ ∨
      slotMap s t (.formula φ) = .formula (renameSlotFormula s t φ) := by
  rw [slotMap_eq]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- Substituting every metavariable by itself leaves an action as it is. -/
theorem GActionPattern.subst_metaVar_id (A : GActionPattern Sig) :
    A.subst (fun y => .metaVar y) = A := by
  cases A <;> simp [GAction.subst, GTermPattern.subst_metaVar_self]

/-- **An atom renamed**: its slots renamed, its patterns as they are. -/
theorem renameSlotFormula_atom (s t : TimeMetaId) (b : Bool) (a : FormulaAtom Sig) :
    renameSlotFormula s t (.atom b a) = .atom b (a.subst (fun y => .metaVar y) (slotTo s t)) := by
  unfold renameSlotFormula
  split
  · rfl
  · rename_i hc
    simp only [NNFFormula.captureFree, Bool.and_true, List.contains_iff_mem,
      NNFFormula.timeMetas] at hc
    have ht : t ∉ a.toTrace.timeMetas := by
      cases b <;> simpa [NNFFormula.toTrace, TraceFormula.timeMetas] using hc
    cases a with
    | action A i =>
        simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_singleton] at ht
        simp [FormulaAtom.subst, GActionPattern.subst_metaVar_id, slotTo_of_ne (Ne.symm ht)]
    | tLt i j | tEq i j =>
        simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil,
          or_false, not_or] at ht
        simp [FormulaAtom.subst, slotTo_of_ne (Ne.symm ht.1), slotTo_of_ne (Ne.symm ht.2)]
    | mEq p q => simp [FormulaAtom.subst, GTermPattern.subst_metaVar_self]

/-- **An action as the case writes it**: at its slot renamed. -/
@[simp] theorem slotMap_action (s t : TimeMetaId) (b : Bool) (A : GActionPattern Sig)
    (i : TimeMetaId) :
    slotMap s t (.formula (.atom b (.action A i))) = .formula (.atom b (.action A (slotTo s t i))) := by
  rw [slotMap_of_not_eq (by simp [isSlotEquation]), Constraint.renameSlot, renameSlotFormula_atom]
  simp [FormulaAtom.subst, GActionPattern.subst_metaVar_id]

/-- **An ordering as the case writes it**: at its slots renamed. -/
@[simp] theorem slotMap_tLt (s t : TimeMetaId) (b : Bool) (i j : TimeMetaId) :
    slotMap s t (.formula (.atom b (.tLt i j)) : Constraint Sig) =
      .formula (.atom b (.tLt (slotTo s t i) (slotTo s t j))) := by
  rw [slotMap_of_not_eq (by simp [isSlotEquation]), Constraint.renameSlot, renameSlotFormula_atom]
  rfl

/-- **An observed action as the case writes it**: at its slot renamed. -/
@[simp] theorem slotMap_observed (s t : TimeMetaId) (A : GActionPattern Sig) (i : TimeMetaId) :
    slotMap s t (Constraint.observed A i) = Constraint.observed A (slotTo s t i) :=
  slotMap_action s t true A i

/-- **An ordering as the case writes it**: at its slots renamed. -/
@[simp] theorem slotMap_ltIdx (s t : TimeMetaId) (i j : TimeMetaId) :
    slotMap s t (Constraint.ltIdx i j : Constraint Sig) = Constraint.ltIdx (slotTo s t i) (slotTo s t j) :=
  slotMap_tLt s t true i j

/-- **An equation of terms as the case writes it**: as it is. -/
@[simp] theorem slotMap_mEq (s t : TimeMetaId) (b : Bool) (p q : Sig.GTermPattern) :
    slotMap s t (.formula (.atom b (.mEq p q)) : Constraint Sig) = .formula (.atom b (.mEq p q)) := by
  rw [slotMap_of_not_eq (by simp [isSlotEquation]), Constraint.renameSlot, renameSlotFormula_atom]
  simp [FormulaAtom.subst, GTermPattern.subst_metaVar_self]

/-- **A time equation as the case writes it**: as it is, or at its slots renamed. -/
theorem slotMap_tEq (s t : TimeMetaId) (b : Bool) (i j : TimeMetaId) :
    slotMap s t (.formula (.atom b (.tEq i j)) : Constraint Sig) = .formula (.atom b (.tEq i j)) ∨
      slotMap s t (.formula (.atom b (.tEq i j)) : Constraint Sig) =
        .formula (.atom b (.tEq (slotTo s t i) (slotTo s t j))) := by
  rw [slotMap_eq]
  split
  · exact .inl rfl
  · exact .inr (by rw [Constraint.renameSlot, renameSlotFormula_atom]; rfl)

/-- A formula that is no atom as the case writes it: as it is, or with its slots substituted
where no binder captures `s`. -/
theorem slotMap_formula_cases (s t : TimeMetaId) (φ : NNFFormula Sig) :
    slotMap s t (.formula φ) = .formula φ ∨
      (φ.captureFree (fun y => .metaVar y) (slotTo s t) = true ∧
        slotMap s t (.formula φ) = .formula (φ.subst (fun y => .metaVar y) (slotTo s t))) := by
  rcases slotMap_formula s t φ with h | h
  · exact .inl h
  · rw [h]
    unfold renameSlotFormula
    split
    · rename_i hc
      exact .inr ⟨(Bool.and_eq_true _ _ ▸ hc).2, rfl⟩
    · exact .inl rfl

/-- The map makes a node only of a node, at the slot renamed, with its instance. -/
theorem slotMap_eq_node {s t u : TimeMetaId} {n : Node Sig} {c : Constraint Sig}
    (h : slotMap s t c = .node u n) : ∃ u', c = .node u' n ∧ slotTo s t u' = u := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | node u' n' =>
      simp only [slotMap_node, Constraint.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨u', rfl, rfl⟩
  | _ => simp at h

/-- The map makes an edge only of an edge, at its ends renamed. -/
theorem slotMap_eq_edge {s t u v : TimeMetaId} {k l : Nat} {c : Constraint Sig}
    (h : slotMap s t c = .edge u k v l) :
    ∃ u' v', c = .edge u' k v' l ∧ slotTo s t u' = u ∧ slotTo s t v' = v := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | edge u' k' v' l' =>
      simp only [slotMap_edge, Constraint.edge.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨u', v', rfl, rfl, rfl⟩
  | _ => simp at h

/-- The map makes a chain only of a chain, at its ends renamed. -/
theorem slotMap_eq_chain {s t u v : TimeMetaId} {k l : Nat} {c : Constraint Sig}
    (h : slotMap s t c = .chain u k v l) :
    ∃ u' v', c = .chain u' k v' l ∧ slotTo s t u' = u ∧ slotTo s t v' = v := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | chain u' k' v' l' =>
      simp only [slotMap_chain, Constraint.chain.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨u', v', rfl, rfl, rfl⟩
  | _ => simp at h

/-- The map makes a formula only of a formula. -/
theorem slotMap_eq_formula {s t : TimeMetaId} {ψ : NNFFormula Sig} {c : Constraint Sig}
    (h : slotMap s t c = .formula ψ) : ∃ φ, c = .formula φ := by
  cases c with
  | formula φ => exact ⟨φ, rfl⟩
  | _ => simp at h

/-- The map makes a record of an opened existential only of a record, renamed. -/
theorem slotMap_eq_solved {s t : TimeMetaId} {φ' : NNFFormula Sig} {c : Constraint Sig}
    (h : slotMap s t c = .solved φ') : ∃ φ, c = .solved φ ∧ φ' = renameSlotFormula s t φ := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | solved φ =>
      simp only [slotMap_solved, Constraint.solved.injEq] at h
      exact ⟨φ, rfl, h.symm⟩
  | _ => simp at h

/-- The map makes a sort condition only of itself. -/
theorem slotMap_eq_termCondition {s t : TimeMetaId} {d : GTermCondition Sig.toGTermSignature}
    {c : Constraint Sig} (h : slotMap s t c = .termCondition d) : c = .termCondition d := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | termCondition _ => simpa using h
  | _ => simp at h

/-- The map makes a normal-form condition only of itself. -/
theorem slotMap_eq_irreducible {s t : TimeMetaId} {p : Sig.GTermPattern} {c : Constraint Sig}
    (h : slotMap s t c = .irreducible p) : c = .irreducible p := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | irreducible _ => simpa using h
  | _ => simp at h

/-- The map makes a normal-form condition up to AC only of itself. -/
theorem slotMap_eq_irreducibleAC {s t : TimeMetaId} {p : Sig.GTermPattern} {c : Constraint Sig}
    (h : slotMap s t c = .irreducibleAC p) : c = .irreducibleAC p := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | irreducibleAC _ => simpa using h
  | _ => simp at h

/-- The map makes a last position only of a last position, renamed. -/
theorem slotMap_eq_last {s t u : TimeMetaId} {c : Constraint Sig}
    (h : slotMap s t c = .last u) : ∃ u', c = .last u' ∧ slotTo s t u' = u := by
  cases c with
  | formula φ => rcases slotMap_formula s t φ with h' | h' <;> rw [h'] at h <;> cases h
  | last u' =>
      simp only [slotMap_last, Constraint.last.injEq] at h
      exact ⟨u', rfl, h⟩
  | _ => simp at h

/-- **The map keeps an equation of terms, and makes one only of itself.** -/
theorem slotMap_eq_mEq {s t : TimeMetaId} {b : Bool} {p q : Sig.GTermPattern} {c : Constraint Sig}
    (h : slotMap s t c = .formula (.atom b (.mEq p q))) : c = .formula (.atom b (.mEq p q)) := by
  obtain ⟨φ, rfl⟩ := slotMap_eq_formula h
  rcases slotMap_formula_cases s t φ with h' | ⟨-, h'⟩ <;> rw [h'] at h
  · exact h
  · cases φ with
    | atom b' a =>
        cases a <;> simp [NNFFormula.subst, FormulaAtom.subst, GTermPattern.subst_metaVar_self] at h ⊢
        exact h
    | _ => simp [NNFFormula.subst] at h

/-- **The constraints of the case are the context's as the case writes them.** -/
theorem mem_substituteSlotCtx_iff {s t : TimeMetaId} {ctx : Ctx Sig} {x : Constraint Sig} :
    x ∈ substituteSlotCtx s t ctx ↔ x ∈ ctx.map (slotMap s t) := by
  rw [mem_substituteSlotCtx, List.mem_map]
  rfl

/-- **The case and the context with each constraint as the case writes it contain each other.** -/
theorem substituteSlotCtx_subset {s t : TimeMetaId} {ctx : Ctx Sig} :
    substituteSlotCtx s t ctx ⊆ ctx.map (slotMap s t) ∧
      ctx.map (slotMap s t) ⊆ substituteSlotCtx s t ctx :=
  ⟨fun _ h => mem_substituteSlotCtx_iff.mp h, fun _ h => mem_substituteSlotCtx_iff.mpr h⟩

/-! ## The equation dropped -/

/-- What the drop keeps is the context's. -/
theorem mem_of_mem_dropSlotEquation {s t : TimeMetaId} {C : Ctx Sig} {c : Constraint Sig}
    (h : c ∈ dropSlotEquation s t C) : c ∈ C := by
  unfold dropSlotEquation at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

/-- The drop keeps every constraint but the equation of `s` and `t`. -/
theorem mem_dropSlotEquation {s t : TimeMetaId} {C : Ctx Sig} {c : Constraint Sig}
    (hc : c ∈ C) (hne : isSlotEquation s t c = false) : c ∈ dropSlotEquation s t C := by
  unfold dropSlotEquation
  split
  · exact hc
  · exact List.mem_filter.mpr ⟨hc, by simp [hne]⟩

/-- **The two outcomes of the drop**: the context as it is, or the context without the equation
of `s` and `t`, where no other constraint names `t`. -/
theorem dropSlotEquation_cases (s t : TimeMetaId) (C : Ctx Sig) :
    dropSlotEquation s t C = C ∨
      (dropSlotEquation s t C = C.filter (fun c => !isSlotEquation s t c) ∧
        ∀ c ∈ C, isSlotEquation s t c = false → c.mentionsSlot t = false) := by
  unfold dropSlotEquation
  split
  · exact .inl rfl
  · rename_i h
    refine .inr ⟨rfl, fun c hc hne => ?_⟩
    have := (List.any_eq_false.mp (Bool.eq_false_iff.mpr h)) c hc
    simpa [hne] using this

/-- **The case as the checker computes it is the renamed context less the equation where nothing
else names `t`**: a constraint the renaming leaves as it is is the equation or names no `t`, so
only a renamed one can name `t` beside the equation, and the copies dropped leave the same
constraints (`mem_substituteSlotCtx`). -/
theorem substituteSlotCase_eq (s t : TimeMetaId) (ctx : Ctx Sig) :
    substituteSlotCase s t ctx = dropSlotEquation s t (substituteSlotCtx s t ctx) := by
  have hany : (ctx.map (renameSlotTagged s t)).any
        (fun p => p.2 && p.1.mentionsSlot t && !isSlotEquation s t p.1) =
      (substituteSlotCtx s t ctx).any (fun c => !isSlotEquation s t c && c.mentionsSlot t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩
      refine ⟨_, mem_substituteSlotCtx.mpr ⟨c, hc, rfl⟩, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
      exact ⟨h.2, h.1.2⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨c, hc, rfl⟩ := mem_substituteSlotCtx.mp hx
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h ⊢
      by_cases hcond : (isSlotEquation s t c || !c.mentionsSlot t) = true
      · have he : renameSlotTagged s t c = (c, false) := by
          unfold renameSlotTagged; simp [hcond]
        rw [he] at h
        simp [h.1, h.2] at hcond
      · have he : renameSlotTagged s t c = (c.renameSlot s t, true) := by
          unfold renameSlotTagged; simp [hcond]
        rw [he] at h ⊢
        exact ⟨⟨rfl, h.2⟩, h.1⟩
  unfold substituteSlotCase dropSlotEquation substituteSlotCtx
  dsimp only
  rw [hany]
  rfl

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint that names no `t` means the same once `t` has the time point of `s`.** -/
theorem Constraint.holds_slotTo_of_not_mentions (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (dt : GDetailedTrace Sig) {s t : TimeMetaId} {c : Constraint Sig}
    (h : c.mentionsSlot t = false) (tv : Sig.TermValuation) (iv : TimeValuation) :
    c.holds registry dt tv (fun u => iv (slotTo s t u)) π ↔ c.holds registry dt tv iv π :=
  Constraint.holds_congr_iv registry dt tv c fun u hu => by
    have hut : u ≠ t := fun he => by
      subst he
      rw [Constraint.mentionsSlot, List.contains_iff_mem.mpr hu] at h
      cases h
    rw [slotTo_of_ne hut]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The equation of `s` and `t` holds once `t` has the time point of `s`.** -/
theorem isSlotEquation_holds_slotTo (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) {s t : TimeMetaId} {c : Constraint Sig}
    (hc : isSlotEquation s t c = true) (tv : Sig.TermValuation) (iv : TimeValuation) :
    c.holds registry dt tv (fun u => iv (slotTo s t u)) π := by
  have hs : iv (slotTo s t s) = iv (slotTo s t t) := by
    rw [slotTo_self]
    by_cases h : s = t
    · rw [h, slotTo_self]
    · rw [slotTo_of_ne h]
  simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with rfl | rfl
  · simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hs
  · simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hs.symm

/-- **The drop keeps the supply's bound**: what it keeps is the context's. -/
theorem dropSlotEquation_bounds {next : Supply} {s t : TimeMetaId} {C : Ctx Sig}
    (h : next.Bounds C) : next.Bounds (dropSlotEquation s t C) :=
  .of_lt (fun _ hx _ hm => h.term_lt (mem_of_mem_dropSlotEquation hx) hm)
    fun _ hx _ hy => h.slot_lt (mem_of_mem_dropSlotEquation hx) hy

/-! ## The step -/

/-- **An equation of `s` and `t` that holds makes them one time point.** -/
theorem iv_eq_of_isSlotEquation (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {s t : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation} {c : Constraint Sig}
    (h : isSlotEquation s t c = true) (hc : c.holds registry dt tv iv π) : iv s = iv t := by
  simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hc
  · simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hc.symm

/-- **A realization of what the drop keeps realizes the context, with `t` given the time point of
`s`** (`fun u => iv (slotTo s t u)`): where the equation goes, it then holds
(`isSlotEquation_holds_slotTo`), and every other constraint, which names no `t`, holds as it did;
where the equation stays, it makes `s` and `t` one time point, and the valuation is the same
(`slotTo_comp`).  Stated for the constraints that pass a test `Q` that the equation passes, so
that it serves for a realization with the last positions aside. -/
theorem dropSlotEquation_realizes (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) {s t : TimeMetaId} {C : Ctx Sig}
    (he : C.any (isSlotEquation s t) = true)
    {Q : Constraint Sig → Prop} (hQ : ∀ e, isSlotEquation s t e = true → Q e)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∀ c ∈ dropSlotEquation s t C, Q c → c.holds registry dt tv iv π) :
    ∀ c ∈ C, Q c → c.holds registry dt tv (fun u => iv (slotTo s t u)) π := by
  rcases dropSlotEquation_cases s t C with hd | ⟨hd, hrest⟩
  · obtain ⟨e, heC, hee⟩ := List.any_eq_true.mp he
    have hiv : iv s = iv t :=
      iv_eq_of_isSlotEquation registry dt hee (h e (by rw [hd]; exact heC) (hQ e hee))
    rw [slotTo_comp hiv]
    exact fun c hc => h c (by rw [hd]; exact hc)
  · intro c hc hq
    cases hs : isSlotEquation s t c
    · exact (Constraint.holds_slotTo_of_not_mentions registry dt (hrest c hc hs) tv iv).mpr
        (h c (mem_dropSlotEquation hc hs) hq)
    · exact isSlotEquation_holds_slotTo registry dt hs tv iv

/-- **The case holds exactly where the context does**, under the same valuations and provider
assignment: each holds where `s` and `t` are one time point, which the equation both have says,
and there each of the case's constraints means what one of the context's does, and the case drops
only copies. -/
theorem substituteSlotCtx_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {s t : TimeMetaId} {ctx : Ctx Sig} (heq : ctx.any (isSlotEquation s t) = true)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (∀ x ∈ substituteSlotCtx s t ctx, x.holds registry dt tv iv π) ↔
      ∀ c ∈ ctx, c.holds registry dt tv iv π := by
  obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
  constructor
  · intro h c hc
    have hiv := iv_eq_of_isSlotEquation registry dt hee (h e (eq_mem_substituteSlotCtx he hee))
    exact (holds_renameSlotTagged registry dt hiv c).mp
      (h _ (mem_substituteSlotCtx.mpr ⟨c, hc, rfl⟩))
  · intro h x hx
    have hiv := iv_eq_of_isSlotEquation registry dt hee (h e he)
    obtain ⟨c, hc, rfl⟩ := mem_substituteSlotCtx.mp hx
    exact (holds_renameSlotTagged registry dt hiv c).mpr (h c hc)

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A metavariable of a renamed constraint is one of the constraint. -/
theorem Constraint.mem_termMetas_renameSlot {s t : TimeMetaId} {c : Constraint Sig}
    {m : TermMetaId} (hm : m ∈ (c.renameSlot s t).termMetas) : m ∈ c.termMetas := by
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.renameSlot, Constraint.termMetas, renameSlotFormula] at hm ⊢
      split at hm
      · obtain ⟨y, hy, hmy | rfl⟩ := formula_mem_termMetas_subst φ _ _ hm
        · simp only [GTerm.metas, List.mem_singleton] at hmy
          exact hmy ▸ hy
        · exact hy
      · exact hm
  | _ => exact hm

/-- A slot of a renamed constraint is one of the constraint, or `s`. -/
theorem Constraint.mem_timeMetas_renameSlot {s t : TimeMetaId} {c : Constraint Sig}
    {y : TimeMetaId} (hy : y ∈ (c.renameSlot s t).timeMetas) : y ∈ c.timeMetas ∨ y = s := by
  have hρ : ∀ u, slotTo s t u = s ∨ slotTo s t u = u := slotTo_eq_or s t
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.renameSlot, Constraint.timeMetas, renameSlotFormula] at hy ⊢
      split at hy
      · obtain ⟨z, hz, rfl | rfl⟩ := formula_mem_timeMetas_subst φ _ _ hy
        · rcases hρ z with h | h <;> rw [h]
          · exact .inr rfl
          · exact .inl hz
        · exact .inl hz
      · exact .inl hy
  | termCondition _ | irreducible _ | irreducibleAC _ => exact .inl hy
  | node u n =>
      simp only [Constraint.renameSlot, Constraint.timeMetas, List.mem_singleton] at hy ⊢
      rcases hρ u with h | h <;> rw [h] at hy
      · exact .inr hy
      · exact .inl hy
  | last u =>
      simp only [Constraint.renameSlot, Constraint.timeMetas, List.mem_singleton] at hy ⊢
      rcases hρ u with h | h <;> rw [h] at hy
      · exact .inr hy
      · exact .inl hy
  | edge u k v l | chain u k v l =>
      simp only [Constraint.renameSlot, Constraint.timeMetas, List.mem_cons, List.not_mem_nil,
        or_false] at hy ⊢
      rcases hy with rfl | rfl
      · rcases hρ u with h | h <;> rw [h]
        · exact .inr rfl
        · exact .inl (.inl rfl)
      · rcases hρ v with h | h <;> rw [h]
        · exact .inr rfl
        · exact .inl (.inr rfl)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The case's supply bounds it**: it is the context's, and a renamed constraint has the
metavariables of the constraint and its slots or `s`, a slot of the context's equation. -/
theorem substituteSlotCtx_bounds {next : Supply} {s t : TimeMetaId} {ctx : Ctx Sig}
    (hnext : next.Bounds ctx) (heq : ctx.any (isSlotEquation s t) = true) :
    next.Bounds (substituteSlotCtx s t ctx) := by
  obtain ⟨e, he, hee⟩ := List.any_eq_true.mp heq
  have hs : s.val < next.slot := hnext.slot_lt he (by
    simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at hee
    rcases hee with rfl | rfl <;>
      simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.timeMetas])
  refine .of_lt (fun x hx m hm => ?_) fun x hx y hy => ?_
  · obtain ⟨c, hc, rfl⟩ := mem_substituteSlotCtx.mp hx
    rcases renameSlotTagged_fst s t c with h | h <;> rw [h] at hm
    · exact hnext.term_lt hc hm
    · exact hnext.term_lt hc (Constraint.mem_termMetas_renameSlot hm)
  · obtain ⟨c, hc, rfl⟩ := mem_substituteSlotCtx.mp hx
    rcases renameSlotTagged_fst s t c with h | h <;> rw [h] at hy
    · exact hnext.slot_lt hc hy
    · rcases Constraint.mem_timeMetas_renameSlot hy with hy | rfl
      · exact hnext.slot_lt hc hy
      · exact hs

/-- **The one case of `substituteSlot s t`**: the context as the step writes it, with the
context's supply. -/
theorem checkSubstituteSlotReduction_cases {next : Supply} {ctx : Ctx Sig} {s t : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkSubstituteSlotReduction next ctx s t = some cases) :
    ctx.any (isSlotEquation s t) = true ∧
      cases = [(next, dropSlotEquation s t (substituteSlotCtx s t ctx))] := by
  unfold checkSubstituteSlotReduction at hred
  split at hred
  · rename_i h
    exact ⟨h, by rw [← substituteSlotCase_eq]; exact (Option.some.inj hred).symm⟩
  · cases hred

/-- **`substituteSlot`, extending the valuation**: the valuations under which the context holds
are those under which the renamed context does (`substituteSlotCtx_iff`), and the case is that
context or less, by weakening; the case's supply is the context's, which bounds it
(`substituteSlotCtx_bounds`, `dropSlotEquation_bounds`). -/
theorem substituteSlot_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {s t : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkSubstituteSlotReduction next ctx s t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨heq, rfl⟩ := checkSubstituteSlotReduction_cases hred
  exact ⟨_, List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _,
    dropSlotEquation_bounds (substituteSlotCtx_bounds hnext heq), tv, iv, fun _ _ => rfl,
    fun _ _ => rfl, fun x hx => (substituteSlotCtx_iff registry dt heq tv iv).mpr henv x
      (mem_of_mem_dropSlotEquation hx)⟩

/-- **`substituteSlot` soundness**: a realized context has a realized case
(`substituteSlot_extends`). -/
theorem checkSubstituteSlotReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig) (hnext : next.Bounds ctx)
    (s t : TimeMetaId) (cases : List (Supply × Ctx Sig))
    (hred : checkSubstituteSlotReduction next ctx s t = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (substituteSlot_extends registry hnext hred henv)

/-- **A realization of the case of `substituteSlot s t` realizes the context, with `t` given the
time point of `s`** (`fun u => iv (slotTo s t u)`): that valuation realizes the renamed context
(`dropSlotEquation_realizes`), whose equation makes `s` and `t` one time point, and there a
constraint means what its renaming means (`holds_renameSlotTagged`).  Stated for the constraints
that pass a test `Q` that the renaming keeps and the equation passes, so that it serves for a
realization with the last positions aside. -/
theorem substituteSlot_realizes (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) {s t : TimeMetaId} {ctx : Ctx Sig}
    (he : ctx.any (isSlotEquation s t) = true) {Q : Constraint Sig → Prop}
    (hQ : ∀ d, Q (slotMap s t d) ↔ Q d) (hQe : ∀ e, isSlotEquation s t e = true → Q e)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∀ c ∈ dropSlotEquation s t (substituteSlotCtx s t ctx), Q c →
      c.holds registry dt tv iv π) :
    ∀ c ∈ ctx, Q c → c.holds registry dt tv (fun u => iv (slotTo s t u)) π := by
  obtain ⟨e, he', hee⟩ := List.any_eq_true.mp he
  have heS := eq_mem_substituteSlotCtx he' hee
  have hS := dropSlotEquation_realizes registry dt (List.any_eq_true.mpr ⟨e, heS, hee⟩) hQe h
  have hiv : (fun u => iv (slotTo s t u)) s = (fun u => iv (slotTo s t u)) t :=
    iv_eq_of_isSlotEquation (s := s) (t := t) (iv := fun u => iv (slotTo s t u)) registry dt hee
      (hS e heS (hQe e hee))
  intro c hc hq
  exact (holds_renameSlotTagged (s := s) (t := t) registry dt hiv c).mp
    (hS _ (mem_substituteSlotCtx.mpr ⟨c, hc, rfl⟩) ((hQ c).mpr hq))

end Tamalean.Metatheory.Refutation.Checker
