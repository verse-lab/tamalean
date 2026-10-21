import Tamalean.Core.Search.QuietSlots
import Tamalean.Core.Search.Invariant.DecidedFormulas

/-!
# The slots of a formula with an action are covered on the search's paths

The solved check reports a negated action `¬A@#s` whose slot's class has neither a node nor an
observed action (`negatedLogged`).  At a leaf that has opened all its formulas, this module shows
that no leaf the search reaches without a source table has such a negated action, where the seed
has none (`SearchReachable.slotsCovered`, `SlotsCovered.anchored`).

**Covered slots** (`Covered`).  A slot is *anchored* when its class has a node or an observed
action (`Anchored`).  A formula *guards* a slot (`Guards`) when every way of opening it gives the
slot an action, or an equality with a slot that is covered already: an action at the slot, an
equality with such a slot, `⊥`, a conjunction one of whose parts guards it, a disjunction both of
whose parts do, and an existential whose body guards it, directly or through the bound slot, which
the body guards in turn.  A universal guards nothing: it can have no instance.  A slot is covered
when it is anchored, or a formula of the context guards it with equalities to covered slots,
by rank (`CoveredN`).

**The invariant** (`SlotsCovered`): every free slot of a formula of the context with an action is
covered.  At a leaf that has opened all its formulas, a covered slot is anchored
(`SlotsCovered.anchored`): the opening of a conjunction adds both parts, of a disjunction one, of
an existential an instance, and a formula with `⊥` is not opened.

**On the search's paths** (`SearchReachable.slotsCovered`).  The invariant holds at a seed that
has it, and every move of the search keeps it:
* an opening adds parts of a formula, whose free slots are its own, and an instance of an
  existential at a fresh slot, which the body guards: every formula of a context the checker
  reaches is one the witness evaluator decides (`Reached.decided`), whose existentials have
  positive guards (`TraceEval.posTimeGuards`), and those are guards here (`Guards.of_posTimeGuards`);
* the search instantiates a universal only at the slots of observations its guards match, and of
  the free slots of its equation guards (`CoverWalk.instanceObs_of_mem_rankedMoves`), as the
  check's saturation does;
* every other reduction adds formulas without an action, or observed actions, which anchor their
  slots (`Constraint.plain`), and constraints in front of the context, which keep every class
  (`sameSlot_append`); a substitution or a rewriting changes no slot.

The checker instantiates a universal at any slot, so the invariant does not hold of every
context it reaches: `Reached` is the wrong induction.  Nor does it hold on a path through a case of
a source table, whose leaves are any checked plan's.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature}

/-! ## The classes of the slots grow with the context -/

/-- The step of the fold that computes the classes of a context's slots (`slotClasses`). -/
def classStep (cls : List (Nat × Nat)) (c : Constraint Sig) : List (Nat × Nat) :=
  match c with
  | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
  | _ => cls

theorem slotClasses_eq_foldl (L : Ctx Sig) : slotClasses L = L.foldl classStep [] := rfl

/-- **A table refines another**: two slots of one class in the first are of one class in the
second. -/
def ClassRefines (c₁ c₂ : List (Nat × Nat)) : Prop :=
  ∀ a b, classRep c₁ a = classRep c₁ b → classRep c₂ a = classRep c₂ b

/-- The renaming of a merge identifies two classes exactly where they are the two it merges. -/
theorem renameClass_eq_iff {x y u v : Nat} :
    renameClass x y u = renameClass x y v ↔ u = v ∨ ((u = x ∨ u = y) ∧ (v = x ∨ v = y)) := by
  unfold renameClass
  constructor
  · intro h
    split at h <;> split at h <;> omega
  · rintro (rfl | ⟨hu, hv⟩)
    · rfl
    · split <;> split <;> omega

/-- **Two slots of one class after a merge**: of one class before, or both in one of the two
classes the merge joins. -/
theorem classRep_mergeClass_eq_iff {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t a b : Nat) :
    classRep (mergeClass cls s t) a = classRep (mergeClass cls s t) b ↔
      classRep cls a = classRep cls b ∨
        ((classRep cls a = classRep cls s ∨ classRep cls a = classRep cls t) ∧
          (classRep cls b = classRep cls s ∨ classRep cls b = classRep cls t)) := by
  rw [classRep_mergeClass hw, classRep_mergeClass hw]
  split
  · rename_i h
    constructor
    · exact .inl
    · rintro (h' | ⟨ha | ha, hb | hb⟩) <;> first | exact h' | omega
  · exact renameClass_eq_iff

theorem ClassRefines.refl (c : List (Nat × Nat)) : ClassRefines c c := fun _ _ h => h

/-- The empty table refines every table: its classes are single slots. -/
theorem ClassRefines.nil (c : List (Nat × Nat)) : ClassRefines [] c := fun a b h => by
  have : a = b := by simpa [classRep] using h
  rw [this]

/-- A merge refines the table it merges into. -/
theorem ClassRefines.mergeClass {cls : List (Nat × Nat)} (hw : ClassTable cls) (s t : Nat) :
    ClassRefines cls (Checker.mergeClass cls s t) := fun a b h =>
  (classRep_mergeClass_eq_iff hw s t a b).mpr (.inl h)

/-- **Merging two slots in two tables keeps the refinement.** -/
theorem ClassRefines.merge {c₁ c₂ : List (Nat × Nat)} (hw₁ : ClassTable c₁) (hw₂ : ClassTable c₂)
    (h : ClassRefines c₁ c₂) (s t : Nat) :
    ClassRefines (Checker.mergeClass c₁ s t) (Checker.mergeClass c₂ s t) := fun a b hab => by
  rw [classRep_mergeClass_eq_iff hw₁] at hab
  rw [classRep_mergeClass_eq_iff hw₂]
  rcases hab with hab | ⟨ha, hb⟩
  · exact .inl (h a b hab)
  · exact .inr ⟨ha.imp (h a s) (h a t), hb.imp (h b s) (h b t)⟩

theorem classTable_classStep {cls : List (Nat × Nat)} (hw : ClassTable cls) (c : Constraint Sig) :
    ClassTable (classStep cls c) := by
  unfold classStep
  split
  · exact classTable_mergeClass hw _ _
  · exact hw

theorem classTable_foldl : ∀ (L : Ctx Sig) {cls : List (Nat × Nat)}, ClassTable cls →
    ClassTable (L.foldl classStep cls)
  | [], _, hw => hw
  | c :: L, _, hw => classTable_foldl L (classTable_classStep hw c)

/-- **The fold keeps a refinement**: from a table that refines another, it reaches a table that
refines what it reaches from the other. -/
theorem ClassRefines.foldl : ∀ (L : Ctx Sig) {c₁ c₂ : List (Nat × Nat)}, ClassTable c₁ →
    ClassTable c₂ → ClassRefines c₁ c₂ →
    ClassRefines (L.foldl classStep c₁) (L.foldl classStep c₂)
  | [], _, _, _, _, h => h
  | c :: L, c₁, c₂, hw₁, hw₂, h => by
      refine ClassRefines.foldl L (classTable_classStep hw₁ c) (classTable_classStep hw₂ c) ?_
      unfold classStep
      split
      · exact h.merge hw₁ hw₂ _ _
      · exact h

/-- The fold refines the table it starts from. -/
theorem ClassRefines.self_foldl : ∀ (L : Ctx Sig) {cls : List (Nat × Nat)}, ClassTable cls →
    ClassRefines cls (L.foldl classStep cls)
  | [], cls, _ => ClassRefines.refl cls
  | c :: L, cls, hw => fun a b h => by
      refine ClassRefines.self_foldl L (classTable_classStep hw c) a b ?_
      unfold classStep
      split
      · exact ClassRefines.mergeClass hw _ _ a b h
      · exact h

theorem ClassRefines.trans {c₁ c₂ c₃ : List (Nat × Nat)} (h₁ : ClassRefines c₁ c₂)
    (h₂ : ClassRefines c₂ c₃) : ClassRefines c₁ c₃ := fun a b h => h₂ a b (h₁ a b h)

/-- **Constraints in front of a context keep its classes.** -/
theorem sameSlot_append {X ctx : Ctx Sig} {a b : TimeMetaId} (h : sameSlot ctx a b = true) :
    sameSlot (X ++ ctx) a b = true := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  refine h.imp id fun h => ?_
  rw [slotClasses_eq_foldl, List.foldl_append]
  rw [slotClasses_eq_foldl] at h
  exact ClassRefines.foldl ctx (fun _ h => by cases h) (classTable_foldl X fun _ h => by cases h)
    (ClassRefines.nil _) _ _ h

/-- A context with more constraints keeps the classes of a context it extends at the front. -/
theorem sameSlot_cons {c : Constraint Sig} {ctx : Ctx Sig} {a b : TimeMetaId}
    (h : sameSlot ctx a b = true) : sameSlot (c :: ctx) a b = true :=
  sameSlot_append (X := [c]) h

/-- **An equality of two slots of the context puts them in one class.** -/
theorem sameSlot_of_tEq {ctx : Ctx Sig} {a b : TimeMetaId}
    (h : Constraint.formula (.atom true (.tEq a b)) ∈ ctx) : sameSlot ctx a b = true := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem h
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  right
  rw [slotClasses_eq_foldl, List.foldl_append, List.foldl_cons]
  have hw := classTable_foldl L₁ (cls := []) fun _ h => by cases h
  refine ClassRefines.self_foldl L₂ (classTable_classStep hw _) _ _ ?_
  show classRep (mergeClass _ a.val b.val) a.val = classRep (mergeClass _ a.val b.val) b.val
  exact (classRep_mergeClass_eq_iff hw a.val b.val a.val b.val).mpr (.inr ⟨.inl rfl, .inr rfl⟩)

theorem sameSlot_refl (ctx : Ctx Sig) (a : TimeMetaId) : sameSlot ctx a a = true := by
  simp [sameSlot]

theorem sameSlot_symm {ctx : Ctx Sig} {a b : TimeMetaId} (h : sameSlot ctx a b = true) :
    sameSlot ctx b a = true := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  exact h.imp Eq.symm Eq.symm

theorem sameSlot_trans {ctx : Ctx Sig} {a b c : TimeMetaId} (h₁ : sameSlot ctx a b = true)
    (h₂ : sameSlot ctx b c = true) : sameSlot ctx a c = true := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h₁ h₂ ⊢
  right
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · rfl
  · exact h₂
  · exact h₁
  · exact h₁.trans h₂

/-- A constraint that is no equality of slots leaves the classes as they are. -/
theorem classStep_of_not_tEq {d : Constraint Sig}
    (h : ∀ a b, d ≠ .formula (.atom true (.tEq a b))) (cls : List (Nat × Nat)) :
    classStep cls d = cls := by
  unfold classStep
  split
  · rename_i a b
    exact absurd rfl (h a b)
  · rfl

/-- **A map of the constraints that keeps every equality of slots, and makes none, keeps the
classes.** -/
theorem slotClasses_map {f : Constraint Sig → Constraint Sig}
    (hf : ∀ a b, f (.formula (.atom true (.tEq a b))) = .formula (.atom true (.tEq a b)))
    (hg : ∀ c a b, f c = .formula (.atom true (.tEq a b)) → c = .formula (.atom true (.tEq a b))) :
    ∀ (L : Ctx Sig) (cls : List (Nat × Nat)),
      (L.map f).foldl classStep cls = L.foldl classStep cls
  | [], _ => rfl
  | c :: L, cls => by
      simp only [List.map_cons, List.foldl_cons]
      have : classStep cls (f c) = classStep cls c := by
        by_cases hc : ∃ a b, c = .formula (.atom true (.tEq a b))
        · obtain ⟨a, b, rfl⟩ := hc
          rw [hf]
        · have hc' : ∀ a b, c ≠ .formula (.atom true (.tEq a b)) := fun a b h => hc ⟨a, b, h⟩
          rw [classStep_of_not_tEq hc', classStep_of_not_tEq fun a b h => hc' a b (hg c a b h)]
      rw [this]
      exact slotClasses_map hf hg L _


/-! ## Formulas that guard a slot -/

/-- **`⊥` is reached by opening the formula**: `⊥` itself, a conjunction one of whose parts
reaches it, a disjunction both of whose parts do, and an existential whose body does.  Such a
formula has no opening without `⊥`, which is never opened. -/
inductive FfReach : NNFFormula Sig → Prop where
  | ff : FfReach .ff
  | andL {l r : NNFFormula Sig} : FfReach l → FfReach (.and l r)
  | andR {l r : NNFFormula Sig} : FfReach r → FfReach (.and l r)
  | or {l r : NNFFormula Sig} : FfReach l → FfReach r → FfReach (.or l r)
  | exM {srt : VarSort} {x : TermMetaId} {body : NNFFormula Sig} :
      FfReach body → FfReach (.exM srt x body)
  | exT {j : TimeMetaId} {body : NNFFormula Sig} : FfReach body → FfReach (.exT j body)

/-- **The formula guards the slot `s`**, with equalities to slots `ok` admits: every way of
opening it gives `s` an action, or an equality with a slot `ok` admits, or reaches `⊥`.  An
action at `s`; an equality of `s` with such a slot; a formula that reaches `⊥` (`FfReach`); a
conjunction one of whose parts guards it; a disjunction both of whose parts do; an existential of
a message whose body does; and an existential of a slot `#j` other than `s` whose body guards it
with equalities to slots other than `#j`, or through `#j`, where the body guards `#j` in turn.
A universal guards nothing: it can have no instance. -/
inductive Guards : (TimeMetaId → Prop) → NNFFormula Sig → TimeMetaId → Prop where
  | action {ok : TimeMetaId → Prop} (A : GActionPattern Sig) (s : TimeMetaId) :
      Guards ok (.atom true (.action A s)) s
  | eqL {ok : TimeMetaId → Prop} {s b : TimeMetaId} : ok b → Guards ok (.atom true (.tEq s b)) s
  | eqR {ok : TimeMetaId → Prop} {s b : TimeMetaId} : ok b → Guards ok (.atom true (.tEq b s)) s
  | ff {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} (s : TimeMetaId) : FfReach φ → Guards ok φ s
  | andL {ok : TimeMetaId → Prop} {l r : NNFFormula Sig} {s : TimeMetaId} :
      Guards ok l s → Guards ok (.and l r) s
  | andR {ok : TimeMetaId → Prop} {l r : NNFFormula Sig} {s : TimeMetaId} :
      Guards ok r s → Guards ok (.and l r) s
  | or {ok : TimeMetaId → Prop} {l r : NNFFormula Sig} {s : TimeMetaId} :
      Guards ok l s → Guards ok r s → Guards ok (.or l r) s
  | exM {ok : TimeMetaId → Prop} {srt : VarSort} {x : TermMetaId} {body : NNFFormula Sig}
      {s : TimeMetaId} : Guards ok body s → Guards ok (.exM srt x body) s
  | exT {ok : TimeMetaId → Prop} {j : TimeMetaId} {body : NNFFormula Sig} {s : TimeMetaId} :
      j ≠ s → Guards (fun b => b ≠ j ∧ ok b) body s → Guards ok (.exT j body) s
  | exTVia {ok : TimeMetaId → Prop} {j : TimeMetaId} {body : NNFFormula Sig} {s : TimeMetaId} :
      j ≠ s → Guards (fun b => b = j ∨ ok b) body s → Guards (fun b => b ≠ j ∧ ok b) body j →
      Guards ok (.exT j body) s

/-- A guard with fewer slots to equal is one with more. -/
theorem Guards.mono {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok φ s) : ∀ {ok' : TimeMetaId → Prop}, (∀ b, ok b → ok' b) → Guards ok' φ s := by
  induction h with
  | action A s => intro _ _; exact .action A s
  | eqL hb => intro _ hok; exact .eqL (hok _ hb)
  | eqR hb => intro _ hok; exact .eqR (hok _ hb)
  | ff s hf => intro _ _; exact .ff s hf
  | andL _ ih => intro _ hok; exact .andL (ih hok)
  | andR _ ih => intro _ hok; exact .andR (ih hok)
  | or _ _ ihl ihr => intro _ hok; exact .or (ihl hok) (ihr hok)
  | exM _ ih => intro _ hok; exact .exM (ih hok)
  | exT hj _ ih => intro _ hok; exact .exT hj (ih fun b hb => ⟨hb.1, hok b hb.2⟩)
  | exTVia hj _ _ ih₁ ih₂ =>
      intro _ hok
      exact .exTVia hj (ih₁ fun b hb => hb.imp_right (hok b)) (ih₂ fun b hb => ⟨hb.1, hok b hb.2⟩)

/-- **A guarded slot is free in the formula**, unless the formula reaches `⊥`. -/
theorem Guards.free_or_ff {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok φ s) : s ∈ φ.freeTimeMetas ∨ FfReach φ := by
  induction h with
  | action A s => left; simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | eqL _ | eqR _ =>
      left; simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | ff s hf => exact .inr hf
  | andL _ ih =>
      rcases ih with h | h
      · exact .inl (by simp [NNFFormula.freeTimeMetas, h])
      · exact .inr (.andL h)
  | andR _ ih =>
      rcases ih with h | h
      · exact .inl (by simp [NNFFormula.freeTimeMetas, h])
      · exact .inr (.andR h)
  | or _ _ ihl ihr =>
      rcases ihl with h | h
      · exact .inl (by simp [NNFFormula.freeTimeMetas, h])
      · rcases ihr with h' | h'
        · exact .inl (by simp [NNFFormula.freeTimeMetas, h'])
        · exact .inr (.or h h')
  | exM _ ih =>
      rcases ih with h | h
      · exact .inl (by simpa [NNFFormula.freeTimeMetas] using h)
      · exact .inr (.exM h)
  | exT hj _ ih | exTVia hj _ _ ih _ =>
      rcases ih with h | h
      · exact .inl (by simp [NNFFormula.freeTimeMetas, h, Ne.symm hj])
      · exact .inr (.exT h)

/-! ### Substitutions -/

/-- A substitution keeps a formula reaching `⊥`. -/
theorem FfReach.subst {φ : NNFFormula Sig} (h : FfReach φ) :
    ∀ (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId), FfReach (φ.subst σ ρ) := by
  induction h with
  | ff => intro _ _; exact .ff
  | andL _ ih => intro σ ρ; exact .andL (ih σ ρ)
  | andR _ ih => intro σ ρ; exact .andR (ih σ ρ)
  | or _ _ ihl ihr => intro σ ρ; exact .or (ihl σ ρ) (ihr σ ρ)
  | exM _ ih => intro σ ρ; exact .exM (ih _ ρ)
  | exT _ ih => intro σ ρ; exact .exT (ih σ _)

/-- **A capture-free substitution keeps a guard**: of the slot it maps the guarded slot to, with
equalities to the slots it maps the free slots `ok` admits to. -/
theorem Guards.subst {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok φ s) : ∀ {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId},
      φ.captureFree σ ρ = true →
      Guards (fun b => ∃ a, ok a ∧ a ∈ φ.freeTimeMetas ∧ ρ a = b) (φ.subst σ ρ) (ρ s) := by
  induction h with
  | action A s => intro σ ρ _; exact .action _ _
  | eqL hb =>
      intro σ ρ _
      exact .eqL ⟨_, hb, by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
        TraceFormula.timeMetas], rfl⟩
  | eqR hb =>
      intro σ ρ _
      exact .eqR ⟨_, hb, by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
        TraceFormula.timeMetas], rfl⟩
  | ff s hf => intro σ ρ _; exact .ff _ (hf.subst σ ρ)
  | andL _ ih =>
      intro σ ρ hc
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      refine .andL ((ih hc.1).mono fun b ⟨a, ha, hfa, hb⟩ => ⟨a, ha, ?_, hb⟩)
      simp [NNFFormula.freeTimeMetas, hfa]
  | andR _ ih =>
      intro σ ρ hc
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      refine .andR ((ih hc.2).mono fun b ⟨a, ha, hfa, hb⟩ => ⟨a, ha, ?_, hb⟩)
      simp [NNFFormula.freeTimeMetas, hfa]
  | or _ _ ihl ihr =>
      intro σ ρ hc
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      refine .or ((ihl hc.1).mono fun b ⟨a, ha, hfa, hb⟩ => ⟨a, ha, ?_, hb⟩)
        ((ihr hc.2).mono fun b ⟨a, ha, hfa, hb⟩ => ⟨a, ha, ?_, hb⟩)
      · simp [NNFFormula.freeTimeMetas, hfa]
      · simp [NNFFormula.freeTimeMetas, hfa]
  | exM _ ih =>
      intro σ ρ hc
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .exM ((ih hc.2).mono fun b ⟨a, ha, hfa, hb⟩ =>
        ⟨a, ha, by simpa [NNFFormula.freeTimeMetas] using hfa, hb⟩)
  | @exT ok j body s hj hg ih =>
      intro σ ρ hc
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      have hcap : ∀ a ∈ body.freeTimeMetas, a ≠ j → ρ a ≠ j := fun a ha haj =>
        (hc.1 a ha).resolve_left haj
      have hρs : shadowI ρ j s = ρ s := by simp [shadowI, Ne.symm hj]
      have hg' := ih hc.2
      rw [hρs] at hg'
      show Guards _ (NNFFormula.exT j (body.subst σ (shadowI ρ j))) (ρ s)
      rcases hg.free_or_ff with hs | hf
      · refine .exT (Ne.symm (hcap s hs (Ne.symm hj))) (hg'.mono fun b ⟨a, ⟨haj, ha⟩, hfa, hb⟩ => ?_)
        have hra : shadowI ρ j a = ρ a := by simp [shadowI, haj]
        rw [hra] at hb
        subst hb
        exact ⟨hcap a hfa haj, a, ha, by simp [NNFFormula.freeTimeMetas, hfa, haj], rfl⟩
      · exact .ff _ (.exT (hf.subst σ _))
  | @exTVia ok j body s hj hg₁ hg₂ ih₁ ih₂ =>
      intro σ ρ hc
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      have hcap : ∀ a ∈ body.freeTimeMetas, a ≠ j → ρ a ≠ j := fun a ha haj =>
        (hc.1 a ha).resolve_left haj
      have hρs : shadowI ρ j s = ρ s := by simp [shadowI, Ne.symm hj]
      have hρj : shadowI ρ j j = j := by simp [shadowI]
      have h₁ := ih₁ hc.2
      have h₂ := ih₂ hc.2
      rw [hρs] at h₁
      rw [hρj] at h₂
      show Guards _ (NNFFormula.exT j (body.subst σ (shadowI ρ j))) (ρ s)
      rcases hg₁.free_or_ff with hs | hf
      · refine .exTVia (Ne.symm (hcap s hs (Ne.symm hj)))
          (h₁.mono fun b ⟨a, ha, hfa, hb⟩ => ?_) (h₂.mono fun b ⟨a, ⟨haj, ha⟩, hfa, hb⟩ => ?_)
        · by_cases haj : a = j
          · subst haj
            exact .inl (hb.symm.trans hρj)
          · have hra : shadowI ρ j a = ρ a := by simp [shadowI, haj]
            rw [hra] at hb
            exact .inr ⟨a, ha.resolve_left haj, by simp [NNFFormula.freeTimeMetas, hfa, haj], hb⟩
        · have hra : shadowI ρ j a = ρ a := by simp [shadowI, haj]
          rw [hra] at hb
          subst hb
          exact ⟨hcap a hfa haj, a, ha, by simp [NNFFormula.freeTimeMetas, hfa, haj], rfl⟩
      · exact .ff _ (.exT (hf.subst σ _))

/-! ### The evaluator's positive guards are guards -/

theorem isSome_of_preferGuards {G : Type} {cost : G → Nat} {x y : Option (List G)}
    (h : (preferGuards cost x y).isSome = true) : x.isSome = true ∨ y.isSome = true := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp_all [preferGuards]

theorem isSome_of_bindAppend {G : Type} {x y : Option (List G)}
    (h : (do let gs ← x; let hs ← y; pure (gs ++ hs) : Option (List G)).isSome = true) :
    x.isSome = true ∧ y.isSome = true := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp_all

theorem isSome_of_guardsUnder {V G : Type} [DecidableEq V] {subst : V → List G → List G → List G}
    {guards : V → List V → Option (List G)} {x y : V} {bound : List V}
    (h : (guardsUnder subst guards x y bound).isSome = true) :
    y ≠ x ∧ ((guards x (y :: bound)).isSome = true ∨
      ((guards x bound).isSome = true ∧ (guards y (x :: bound)).isSome = true)) := by
  unfold guardsUnder at h
  split at h
  · cases h
  · rename_i hyx
    refine ⟨hyx, ?_⟩
    cases hg : guards x (y :: bound) with
    | some _ => exact .inl rfl
    | none =>
        rw [hg] at h
        right
        cases h1 : guards x bound <;> cases h2 : guards y (x :: bound) <;> simp_all

/-- **No formula has positive guards of one slot and negative guards of another**: the atoms with
positive guards are positive or `⊥`, those with negative guards negative or `⊤`, and the
connectives and quantifiers ask the two duals. -/
theorem not_posTime_negTime : ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (b : List TimeMetaId)
    (k : TimeMetaId) (b' : List TimeMetaId), (posTimeGuards i b φ).isSome = true →
    (negTimeGuards k b' φ).isSome = true → False
  | .tt, i, b, _, _, h, _ => by simp [posTimeGuards] at h
  | .ff, _, _, k, b', _, h => by simp [negTimeGuards] at h
  | .atom true a, _, _, k, b', _, h => by cases a <;> simp [negTimeGuards] at h
  | .atom false a, i, b, _, _, h, _ => by cases a <;> simp [posTimeGuards] at h
  | .and l r, i, b, k, b', h, h' => by
      simp only [posTimeGuards] at h
      simp only [negTimeGuards] at h'
      obtain ⟨hl', hr'⟩ := isSome_of_bindAppend h'
      rcases isSome_of_preferGuards h with hl | hr
      · exact not_posTime_negTime l i b k b' hl hl'
      · exact not_posTime_negTime r i b k b' hr hr'
  | .or l r, i, b, k, b', h, h' => by
      simp only [posTimeGuards] at h
      simp only [negTimeGuards] at h'
      obtain ⟨hl, hr⟩ := isSome_of_bindAppend h
      rcases isSome_of_preferGuards h' with hl' | hr'
      · exact not_posTime_negTime l i b k b' hl hl'
      · exact not_posTime_negTime r i b k b' hr hr'
  | .allM s x body, i, b, k, b', h, h' => by
      cases s <;> simp only [posTimeGuards, negTimeGuards] at h h' <;> first
        | exact not_posTime_negTime body i b k b' h h'
        | simp at h
  | .exM s x body, i, b, k, b', h, h' => by simp [negTimeGuards] at h'
  | .allT j body, i, b, k, b', h, h' => by
      simp only [posTimeGuards] at h
      split at h
      · cases h
      simp only [negTimeGuards] at h'
      obtain ⟨-, h' | ⟨h', -⟩⟩ := isSome_of_guardsUnder h'
      · exact not_posTime_negTime body i _ k _ h h'
      · exact not_posTime_negTime body i _ k _ h h'
  | .exT j body, i, b, k, b', h, h' => by
      simp only [negTimeGuards] at h'
      split at h'
      · cases h'
      simp only [posTimeGuards] at h
      obtain ⟨-, h | ⟨h, -⟩⟩ := isSome_of_guardsUnder h
      · exact not_posTime_negTime body i _ k _ h h'
      · exact not_posTime_negTime body i _ k _ h h'

/-- **No formula has positive guards of a slot and negative guards of a message variable**, as
`not_posTime_negTime`. -/
theorem not_posTime_neg (T : GTheory Sig) : ∀ (φ : NNFFormula Sig) (i : TimeMetaId)
    (b : List TimeMetaId) (x : TermMetaId) (b' : List TermMetaId),
    (posTimeGuards i b φ).isSome = true → (negGuards T x b' φ).isSome = true → False
  | .tt, i, b, _, _, h, _ => by simp [posTimeGuards] at h
  | .ff, _, _, x, b', _, h => by simp [negGuards] at h
  | .atom true a, _, _, x, b', _, h => by cases a <;> simp [negGuards] at h
  | .atom false a, i, b, _, _, h, _ => by cases a <;> simp [posTimeGuards] at h
  | .and l r, i, b, x, b', h, h' => by
      simp only [posTimeGuards] at h
      simp only [negGuards] at h'
      obtain ⟨hl', hr'⟩ := isSome_of_bindAppend h'
      rcases isSome_of_preferGuards h with hl | hr
      · exact not_posTime_neg T l i b x b' hl hl'
      · exact not_posTime_neg T r i b x b' hr hr'
  | .or l r, i, b, x, b', h, h' => by
      simp only [posTimeGuards] at h
      simp only [negGuards] at h'
      obtain ⟨hl, hr⟩ := isSome_of_bindAppend h
      rcases isSome_of_preferGuards h' with hl' | hr'
      · exact not_posTime_neg T l i b x b' hl hl'
      · exact not_posTime_neg T r i b x b' hr hr'
  | .allM s y body, i, b, x, b', h, h' => by
      cases s
      · simp only [posTimeGuards] at h
        simp only [negGuards] at h'
        obtain ⟨-, h' | ⟨h', -⟩⟩ := isSome_of_guardsUnder h'
        · exact not_posTime_neg T body i b x _ h h'
        · exact not_posTime_neg T body i b x _ h h'
      all_goals simp [posTimeGuards] at h
  | .exM s y body, i, b, x, b', h, h' => by simp [negGuards] at h'
  | .allT j body, i, b, x, b', h, h' => by
      simp only [posTimeGuards] at h
      split at h
      · cases h
      simp only [negGuards] at h'
      exact not_posTime_neg T body i _ x b' h h'
  | .exT j body, i, b, x, b', h, h' => by simp [negGuards] at h'

/-- **A slot with the evaluator's positive guards in a formula it decides is guarded there**, with
equalities to slots other than itself and outside `bound`.  A universal has the evaluator's
negative guards of its binder, so it has no positive guards of the slot
(`not_posTime_negTime`, `not_posTime_neg`). -/
theorem Guards.of_posTimeGuards (T : GTheory Sig) : ∀ (φ : NNFFormula Sig) (i : TimeMetaId)
    (bound : List TimeMetaId), decidesB T φ = true → (posTimeGuards i bound φ).isSome = true →
    Guards (fun b => b ∉ bound ∧ b ≠ i) φ i
  | .tt, _, _, _, h => by simp [posTimeGuards] at h
  | .ff, i, _, _, _ => .ff i .ff
  | .atom false a, _, _, _, h => by cases a <;> simp [posTimeGuards] at h
  | .atom true (.action A j), i, _, _, h => by
      simp only [posTimeGuards] at h
      split at h
      · rename_i hj; subst hj; exact .action A j
      · cases h
  | .atom true (.tEq a c), i, bound, _, h => by
      simp only [posTimeGuards, tEqGuard] at h
      split at h
      · rename_i h'
        obtain ⟨rfl, hc, hcb⟩ := h'
        exact .eqL ⟨hcb, hc⟩
      · split at h
        · rename_i _ h'
          obtain ⟨rfl, ha, hab⟩ := h'
          exact .eqR ⟨hab, ha⟩
        · cases h
  | .atom true (.tLt _ _), _, _, _, h | .atom true (.mEq _ _), _, _, _, h => by
      simp [posTimeGuards] at h
  | .and l r, i, bound, hd, h => by
      simp only [decidesB, Bool.and_eq_true] at hd
      simp only [posTimeGuards] at h
      rcases isSome_of_preferGuards h with h | h
      · exact .andL (Guards.of_posTimeGuards T l i bound hd.1 h)
      · exact .andR (Guards.of_posTimeGuards T r i bound hd.2 h)
  | .or l r, i, bound, hd, h => by
      simp only [decidesB, Bool.and_eq_true] at hd
      simp only [posTimeGuards] at h
      obtain ⟨hl, hr⟩ := isSome_of_bindAppend h
      exact .or (Guards.of_posTimeGuards T l i bound hd.1 hl)
        (Guards.of_posTimeGuards T r i bound hd.2 hr)
  | .exM s x body, i, bound, hd, h => by
      simp only [decidesB, Bool.and_eq_true] at hd
      simp only [posTimeGuards] at h
      exact .exM (Guards.of_posTimeGuards T body i bound hd.2 h)
  | .allM s x body, i, bound, hd, h => by
      simp only [decidesB, Bool.and_eq_true] at hd
      cases s
      · simp only [posTimeGuards] at h
        exact (not_posTime_neg T body i bound x [] h hd.1).elim
      all_goals simp [posTimeGuards] at h
  | .allT j body, i, bound, hd, h => by
      simp only [decidesB, Bool.and_eq_true] at hd
      simp only [posTimeGuards] at h
      split at h
      · cases h
      exact (not_posTime_negTime body i _ j [] h hd.1).elim
  | .exT j body, i, bound, hd, h => by
      simp only [decidesB, Bool.and_eq_true] at hd
      simp only [posTimeGuards] at h
      obtain ⟨hji, h | ⟨h₁, h₂⟩⟩ := isSome_of_guardsUnder h
      · refine .exT hji ((Guards.of_posTimeGuards T body i _ hd.2 h).mono fun b hb => ?_)
        simp only [List.mem_cons, not_or] at hb
        exact ⟨hb.1.1, hb.1.2, hb.2⟩
      · refine .exTVia hji ((Guards.of_posTimeGuards T body i _ hd.2 h₁).mono fun b hb => .inr hb)
          ((Guards.of_posTimeGuards T body j _ hd.2 h₂).mono fun b hb => ?_)
        simp only [List.mem_cons, not_or] at hb
        exact ⟨hb.2, hb.1.2, hb.1.1⟩

/-! ## Covered slots -/

/-- **The slot is anchored**: its class has a node or an observed action. -/
def Anchored (ctx : Ctx Sig) (s : TimeMetaId) : Prop :=
  (∃ t N, Constraint.node t N ∈ ctx ∧ sameSlot ctx t s = true) ∨
    ∃ B t, Constraint.observed B t ∈ ctx ∧ sameSlot ctx t s = true

/-- **The slot is covered at rank `n`**: anchored, or guarded by a formula of the context with
equalities to slots covered at a lower rank. -/
def CoveredN (ctx : Ctx Sig) : Nat → TimeMetaId → Prop
  | 0, s => Anchored ctx s
  | n + 1, s => CoveredN ctx n s ∨ ∃ ψ, Constraint.formula ψ ∈ ctx ∧ Guards (CoveredN ctx n) ψ s

/-- **The slot is covered**: at some rank (`CoveredN`). -/
def Covered (ctx : Ctx Sig) (s : TimeMetaId) : Prop := ∃ n, CoveredN ctx n s

theorem CoveredN.succ {ctx : Ctx Sig} {n : Nat} {s : TimeMetaId} (h : CoveredN ctx n s) :
    CoveredN ctx (n + 1) s := .inl h

theorem CoveredN.mono {ctx : Ctx Sig} {n m : Nat} (hnm : n ≤ m) {s : TimeMetaId}
    (h : CoveredN ctx n s) : CoveredN ctx m s := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Anchored.covered {ctx : Ctx Sig} {s : TimeMetaId} (h : Anchored ctx s) : Covered ctx s :=
  ⟨0, h⟩

theorem Anchored.observed {ctx : Ctx Sig} {B : GActionPattern Sig} {s : TimeMetaId}
    (h : Constraint.observed B s ∈ ctx) : Anchored ctx s :=
  .inr ⟨B, s, h, sameSlot_refl ctx s⟩

theorem Anchored.append {X ctx : Ctx Sig} {s : TimeMetaId} (h : Anchored ctx s) :
    Anchored (X ++ ctx) s := by
  rcases h with ⟨t, N, hN, ht⟩ | ⟨B, t, hB, ht⟩
  · exact .inl ⟨t, N, List.mem_append_right _ hN, sameSlot_append ht⟩
  · exact .inr ⟨B, t, List.mem_append_right _ hB, sameSlot_append ht⟩

theorem CoveredN.append {X ctx : Ctx Sig} :
    ∀ {n : Nat} {s : TimeMetaId}, CoveredN ctx n s → CoveredN (X ++ ctx) n s
  | 0, _, h => Anchored.append h
  | _ + 1, _, .inl h => .inl (CoveredN.append h)
  | _ + 1, _, .inr ⟨ψ, hψ, hg⟩ =>
      .inr ⟨ψ, List.mem_append_right _ hψ, hg.mono fun _ hb => CoveredN.append hb⟩

theorem Covered.append {X ctx : Ctx Sig} {s : TimeMetaId} (h : Covered ctx s) :
    Covered (X ++ ctx) s :=
  let ⟨n, hn⟩ := h
  ⟨n, hn.append⟩

/-- **A guard with equalities to slots each covered at some rank has them all covered at one
rank.** -/
theorem Guards.uniform {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok φ s) : ∀ {P : Nat → TimeMetaId → Prop},
      (∀ n m b, n ≤ m → P n b → P m b) → (∀ b, ok b → ∃ n, P n b) → ∃ n, Guards (P n) φ s := by
  induction h with
  | action A s => intro _ _ _; exact ⟨0, .action A s⟩
  | eqL hb => intro _ _ hok; obtain ⟨n, hn⟩ := hok _ hb; exact ⟨n, .eqL hn⟩
  | eqR hb => intro _ _ hok; obtain ⟨n, hn⟩ := hok _ hb; exact ⟨n, .eqR hn⟩
  | ff s hf => intro _ _ _; exact ⟨0, .ff s hf⟩
  | andL _ ih => intro _ hP hok; obtain ⟨n, hn⟩ := ih hP hok; exact ⟨n, .andL hn⟩
  | andR _ ih => intro _ hP hok; obtain ⟨n, hn⟩ := ih hP hok; exact ⟨n, .andR hn⟩
  | or _ _ ihl ihr =>
      intro P hP hok
      obtain ⟨n, hn⟩ := ihl hP hok
      obtain ⟨m, hm⟩ := ihr hP hok
      exact ⟨max n m, .or (hn.mono fun b => hP n _ b (Nat.le_max_left n m))
        (hm.mono fun b => hP m _ b (Nat.le_max_right n m))⟩
  | exM _ ih => intro _ hP hok; obtain ⟨n, hn⟩ := ih hP hok; exact ⟨n, .exM hn⟩
  | @exT ok j body s hj _ ih =>
      intro P hP hok
      obtain ⟨n, hn⟩ := ih (P := fun n b => b ≠ j ∧ P n b)
        (fun n m b hnm h => ⟨h.1, hP n m b hnm h.2⟩)
        (fun b hb => let ⟨n, hn⟩ := hok b hb.2; ⟨n, hb.1, hn⟩)
      exact ⟨n, .exT hj hn⟩
  | @exTVia ok j body s hj _ _ ih₁ ih₂ =>
      intro P hP hok
      obtain ⟨n, hn⟩ := ih₁ (P := fun n b => b = j ∨ P n b)
        (fun n m b hnm h => h.imp_right (hP n m b hnm))
        (fun b hb => hb.elim (fun h => ⟨0, .inl h⟩) fun hb => let ⟨n, hn⟩ := hok b hb; ⟨n, .inr hn⟩)
      obtain ⟨m, hm⟩ := ih₂ (P := fun n b => b ≠ j ∧ P n b)
        (fun n m b hnm h => ⟨h.1, hP n m b hnm h.2⟩)
        (fun b hb => let ⟨n, hn⟩ := hok b hb.2; ⟨n, hb.1, hn⟩)
      exact ⟨max n m, .exTVia hj
        (hn.mono fun b hb => hb.imp_right (hP n _ b (Nat.le_max_left n m)))
        (hm.mono fun b hb => ⟨hb.1, hP m _ b (Nat.le_max_right n m) hb.2⟩)⟩

/-- **A formula of the context that guards a slot with equalities to covered slots covers it.** -/
theorem Covered.of_guards {ctx : Ctx Sig} {ψ : NNFFormula Sig} {s : TimeMetaId}
    (hψ : Constraint.formula ψ ∈ ctx) (h : Guards (Covered ctx) ψ s) : Covered ctx s := by
  obtain ⟨n, hn⟩ := h.uniform (P := CoveredN ctx) (fun _ _ _ hnm h => h.mono hnm) fun _ hb => hb
  exact ⟨n + 1, .inr ⟨ψ, hψ, hn⟩⟩


/-! ## A covered slot of a leaf that has opened its formulas is anchored -/

/-- The number of connectives and quantifiers of a formula, and of its atoms: what a substitution
keeps. -/
def formulaShape : NNFFormula Sig → Nat
  | .and l r | .or l r => formulaShape l + formulaShape r + 1
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => formulaShape b + 1
  | _ => 1

theorem formulaShape_subst : ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId), formulaShape (φ.subst σ ρ) = formulaShape φ
  | .tt, _, _ | .ff, _, _ | .atom _ _, _, _ => rfl
  | .and l r, σ, ρ | .or l r, σ, ρ => by
      simp only [NNFFormula.subst, formulaShape, formulaShape_subst l, formulaShape_subst r]
  | .allM _ _ b, σ, ρ | .exM _ _ b, σ, ρ | .allT _ b, σ, ρ | .exT _ b, σ, ρ => by
      simp only [NNFFormula.subst, formulaShape, formulaShape_subst b]

/-- **The formula is in the context, or is a conjunction of formulas that are**: what the
opening of a time existential over a conjunction of atoms leaves of its instance. -/
inductive Present (rc : Ctx Sig) : NNFFormula Sig → Prop where
  | mem {ψ : NNFFormula Sig} : Constraint.formula ψ ∈ rc → Present rc ψ
  | and {l r : NNFFormula Sig} : Present rc l → Present rc r → Present rc (.and l r)

theorem GActionPattern.subst_metaVar_self (A : GActionPattern Sig) :
    A.subst (fun y => .metaVar y) = A := by
  cases A <;> simp [GActionPattern.subst, GTermPattern.subst_metaVar_self]

/-- Renaming one slot of an atom is substituting it. -/
theorem FormulaAtom.subst_renameSlot (a : FormulaAtom Sig) (j p : TimeMetaId) :
    a.subst (fun y => .metaVar y) (fun i => if i = j then p else i) = a.renameSlot j p := by
  cases a <;>
    simp [FormulaAtom.subst, FormulaAtom.renameSlot, GActionPattern.subst_metaVar_self,
      GTermPattern.subst_metaVar_self]

/-- A conjunction of atoms has no binder to capture. -/
theorem captureFree_of_conjSignedAtoms : ∀ {body : NNFFormula Sig}
    {atoms : List (Bool × FormulaAtom Sig)}, conjSignedAtoms body = some atoms →
    ∀ (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      body.captureFree σ ρ = true
  | .atom _ _, _, _, _, _ => rfl
  | .and l r, atoms, h, σ, ρ => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp only [NNFFormula.captureFree, Bool.and_eq_true]
        exact ⟨captureFree_of_conjSignedAtoms hl σ ρ, captureFree_of_conjSignedAtoms hr σ ρ⟩
      · cases h
  | .tt, _, h, _, _ | .ff, _, h, _, _ | .or _ _, _, h, _, _ | .allM _ _ _, _, h, _, _
  | .exM _ _ _, _, h, _, _ | .allT _ _, _, h, _, _ | .exT _ _, _, h, _, _ => by
      simp [conjSignedAtoms] at h

/-- **The instance of a conjunction of atoms whose renamed atoms are in the context is
present.** -/
theorem present_of_conjSignedAtoms {rc : Ctx Sig} {j p : TimeMetaId} : ∀ {body : NNFFormula Sig}
    {atoms : List (Bool × FormulaAtom Sig)}, conjSignedAtoms body = some atoms →
    (∀ sa ∈ atoms, Constraint.formula (.atom sa.1 (sa.2.renameSlot j p)) ∈ rc) →
    Present rc (body.subst (fun y => .metaVar y) (fun i => if i = j then p else i))
  | .atom b a, atoms, h, hm => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [NNFFormula.subst, FormulaAtom.subst_renameSlot]
      exact .mem (hm (b, a) List.mem_cons_self)
  | .and l r, atoms, h, hm => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp only [Option.some.injEq] at h
        subst h
        exact .and (present_of_conjSignedAtoms hl fun sa hsa => hm sa (List.mem_append_left _ hsa))
          (present_of_conjSignedAtoms hr fun sa hsa => hm sa (List.mem_append_right _ hsa))
      · cases h
  | .tt, _, h, _ | .ff, _, h, _ | .or _ _, _, h, _ | .allM _ _ _, _, h, _
  | .exM _ _ _, _, h, _ | .allT _ _, _, h, _ | .exT _ _, _, h, _ => by
      simp [conjSignedAtoms] at h

/-- **An opened existential of a slot has a capture-free instance present.** -/
theorem instance_of_openedIn_exT {rc : Ctx Sig} {slots : List TimeMetaId} {j : TimeMetaId}
    {body : NNFFormula Sig} (h : openedIn rc slots (.exT j body) = true) :
    ∃ p, Present rc (body.subst (fun y => .metaVar y) (fun i => if i = j then p else i)) ∧
      body.captureFree (fun y => .metaVar y) (fun i => if i = j then p else i) = true := by
  simp only [openedIn] at h
  cases hca : conjSignedAtoms body with
  | some atoms =>
      rw [hca] at h
      simp only [List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨p, -, hp⟩ := h
      exact ⟨p, present_of_conjSignedAtoms hca hp, captureFree_of_conjSignedAtoms hca _ _⟩
  | none =>
      rw [hca] at h
      simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨p, -, hp, hcf⟩ := h
      exact ⟨p, .mem hp, hcf⟩

/-- **An opened existential of a message has a capture-free instance in the context.** -/
theorem instance_of_openedIn_exM {rc : Ctx Sig} {slots : List TimeMetaId} {srt : VarSort}
    {x : TermMetaId} {body : NNFFormula Sig} (h : openedIn rc slots (.exM srt x body) = true) :
    ∃ σ, Constraint.formula (body.subst σ id) ∈ rc ∧ body.captureFree σ id = true := by
  simp only [openedIn, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] at h
  rcases h with ⟨k, -, ⟨hm, -⟩, hcf⟩ | h
  · exact ⟨_, hm, hcf⟩
  · cases srt with
    | msg =>
        simp only [List.any_eq_true] at h
        obtain ⟨c, -, hc⟩ := h
        split at hc
        · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
            Bool.and_eq_true, List.contains_iff_mem] at hc
          rcases hc with ⟨hm, hcf⟩ | ⟨hm, hcf⟩
          · exact ⟨_, hm, hcf⟩
          · exact ⟨_, hm, hcf⟩
        · cases hc
    | fresh | pub => cases h

section Opened

variable {ctx : Ctx Sig} {slots : List TimeMetaId}
  (hall : ∀ φ, Constraint.formula φ ∈ readCtx ctx → openedIn (readCtx ctx) slots φ = true)
include hall

/-- A formula present in a leaf that has opened all its formulas has its parts, or one of them,
present. -/
theorem present_and {l r : NNFFormula Sig} (h : Present (readCtx ctx) (.and l r)) :
    Present (readCtx ctx) l ∧ Present (readCtx ctx) r := by
  cases h with
  | mem hm =>
      have ho := hall _ hm
      simp only [openedIn, Bool.and_eq_true, List.contains_iff_mem] at ho
      exact ⟨.mem ho.1, .mem ho.2⟩
  | and hl hr => exact ⟨hl, hr⟩

/-- **No formula present in a leaf that has opened all its formulas reaches `⊥`**: `⊥` is never
opened. -/
theorem not_ffReach : ∀ (n : Nat) (ψ : NNFFormula Sig), formulaShape ψ ≤ n →
    Present (readCtx ctx) ψ → FfReach ψ → False := by
  intro n
  induction n with
  | zero => intro ψ hn; cases ψ <;> simp [formulaShape] at hn
  | succ n ih =>
      intro ψ hn hp hf
      cases hf with
      | ff =>
          cases hp with
          | mem hm => simpa [openedIn] using hall _ hm
      | andL hl =>
          exact ih _ (by simp only [formulaShape] at hn; omega) (present_and hall hp).1 hl
      | andR hr =>
          exact ih _ (by simp only [formulaShape] at hn; omega) (present_and hall hp).2 hr
      | or hl hr =>
          cases hp with
          | mem hm =>
              have ho := hall _ hm
              simp only [openedIn, Bool.or_eq_true, List.contains_iff_mem] at ho
              simp only [formulaShape] at hn
              rcases ho with ho | ho
              · exact ih _ (by omega) (.mem ho) hl
              · exact ih _ (by omega) (.mem ho) hr
      | exM hb =>
          cases hp with
          | mem hm =>
              obtain ⟨σ, hi, -⟩ := instance_of_openedIn_exM (hall _ hm)
              simp only [formulaShape] at hn
              exact ih _ (by rw [formulaShape_subst]; omega) (.mem hi) (hb.subst _ _)
      | exT hb =>
          cases hp with
          | mem hm =>
              obtain ⟨p, hi, -⟩ := instance_of_openedIn_exT (hall _ hm)
              simp only [formulaShape] at hn
              exact ih _ (by rw [formulaShape_subst]; omega) hi (hb.subst _ _)

omit hall in
/-- The class of a slot equal to an anchored slot is anchored. -/
theorem Anchored.of_sameSlot' {ctx : Ctx Sig} {s t : TimeMetaId} (h : Anchored ctx t)
    (hst : sameSlot ctx t s = true) : Anchored ctx s := by
  rcases h with ⟨u, N, hN, hu⟩ | ⟨B, u, hB, hu⟩
  · exact .inl ⟨u, N, hN, sameSlot_trans hu hst⟩
  · exact .inr ⟨B, u, hB, sameSlot_trans hu hst⟩

/-- **A slot that a formula present in a leaf that has opened all its formulas guards, with
equalities to anchored slots, is anchored.** -/
theorem anchored_of_guards : ∀ (n : Nat) (ψ : NNFFormula Sig), formulaShape ψ ≤ n →
    ∀ {ok : TimeMetaId → Prop} {t : TimeMetaId}, (∀ b, ok b → Anchored ctx b) →
    Guards ok ψ t → Present (readCtx ctx) ψ → Anchored ctx t := by
  intro n
  induction n with
  | zero => intro ψ hn; cases ψ <;> simp [formulaShape] at hn
  | succ n ih =>
      intro ψ hn ok t hok hg hp
      cases hg with
      | action A t =>
          cases hp with
          | mem hm => exact Anchored.observed (observed_of_mem_expand hm)
      | eqL hb =>
          cases hp with
          | mem hm =>
              exact (hok _ hb).of_sameSlot' (sameSlot_symm (sameSlot_of_tEq
                (tEq_mem_of_mem_readCtx hm)))
      | eqR hb =>
          cases hp with
          | mem hm => exact (hok _ hb).of_sameSlot' (sameSlot_of_tEq (tEq_mem_of_mem_readCtx hm))
      | ff _ hf => exact (not_ffReach hall _ ψ hn hp hf).elim
      | andL hl =>
          exact ih _ (by simp only [formulaShape] at hn; omega) hok hl (present_and hall hp).1
      | andR hr =>
          exact ih _ (by simp only [formulaShape] at hn; omega) hok hr (present_and hall hp).2
      | or hl hr =>
          cases hp with
          | mem hm =>
              have ho := hall _ hm
              simp only [openedIn, Bool.or_eq_true, List.contains_iff_mem] at ho
              simp only [formulaShape] at hn
              rcases ho with ho | ho
              · exact ih _ (by omega) hok hl (.mem ho)
              · exact ih _ (by omega) hok hr (.mem ho)
      | exM hb =>
          cases hp with
          | mem hm =>
              obtain ⟨σ, hi, hcf⟩ := instance_of_openedIn_exM (hall _ hm)
              simp only [formulaShape] at hn
              have := ih _ (by rw [formulaShape_subst]; omega)
                (fun b ⟨a, ha, _, hab⟩ => hab ▸ hok a ha) (hb.subst hcf) (.mem hi)
              simpa using this
      | @exT _ j body _ hj hb =>
          cases hp with
          | mem hm =>
              obtain ⟨p, hi, hcf⟩ := instance_of_openedIn_exT (hall _ hm)
              simp only [formulaShape] at hn
              have := ih _ (by rw [formulaShape_subst]; omega)
                (fun b ⟨a, ⟨haj, ha⟩, _, hab⟩ => by
                  simp only [haj, ite_false] at hab
                  exact hab ▸ hok a ha) (hb.subst hcf) hi
              simpa [Ne.symm hj] using this
      | @exTVia _ j body _ hj hb₁ hb₂ =>
          cases hp with
          | mem hm =>
              obtain ⟨p, hi, hcf⟩ := instance_of_openedIn_exT (hall _ hm)
              simp only [formulaShape] at hn
              have hpa : Anchored ctx p := by
                have := ih _ (by rw [formulaShape_subst]; omega)
                  (fun b ⟨a, ⟨haj, ha⟩, _, hab⟩ => by
                    simp only [haj, ite_false] at hab
                    exact hab ▸ hok a ha) (hb₂.subst hcf) hi
                simpa using this
              have := ih _ (by rw [formulaShape_subst]; omega)
                (fun b ⟨a, ha, _, hab⟩ => by
                  by_cases haj : a = j
                  · simp only [haj, ite_true] at hab
                    exact hab ▸ hpa
                  · simp only [haj, ite_false] at hab
                    exact hab ▸ hok a (ha.resolve_left haj)) (hb₁.subst hcf) hi
              simpa [Ne.symm hj] using this

/-- **A covered slot of a leaf that has opened all its formulas is anchored.** -/
theorem CoveredN.anchored : ∀ {n : Nat} {s : TimeMetaId}, CoveredN ctx n s → Anchored ctx s
  | 0, _, h => h
  | _ + 1, _, .inl h => h.anchored
  | _ + 1, _, .inr ⟨ψ, hψ, hg⟩ =>
      anchored_of_guards hall _ ψ le_rfl (fun _ hb => hb.anchored) hg
        (.mem (Ctx.mem_expand_of_mem hψ rfl))

end Opened

/-! ## The invariant -/

/-- The formula has an action, positive or negated. -/
def _root_.Tamalean.Core.NNFFormula.hasAction : NNFFormula Sig → Bool
  | .atom _ (.action _ _) => true
  | .and l r | .or l r => l.hasAction || r.hasAction
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.hasAction
  | _ => false

/-- **Every free slot of a formula with an action is covered** (`Covered`). -/
def SlotsCovered (ctx : Ctx Sig) : Prop :=
  ∀ φ, Constraint.formula φ ∈ ctx → φ.hasAction = true → ∀ s ∈ φ.freeTimeMetas, Covered ctx s

/-- **At a leaf with the invariant that has opened all its formulas, the slot of a negated action
is anchored**: its class has a node or an observed action. -/
theorem SlotsCovered.anchored {ctx : Ctx Sig} {slots : List TimeMetaId} (hc : SlotsCovered ctx)
    (hall : ∀ φ, Constraint.formula φ ∈ readCtx ctx → openedIn (readCtx ctx) slots φ = true)
    {A : GActionPattern Sig} {s : TimeMetaId}
    (hA : Constraint.formula (.atom false (.action A s)) ∈ readCtx ctx) : Anchored ctx s := by
  have hm : Constraint.formula (.atom false (.action A s)) ∈ ctx := by
    rcases formula_mem_of_mem_readCtx hA with h | ⟨_, _, h⟩
    · exact h
    · cases h
  obtain ⟨n, hn⟩ := hc _ hm rfl s (by
    simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
  exact hn.anchored hall

end Tamalean.Core.Refutation.Search
