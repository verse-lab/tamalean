module

public import Tamalean.Metatheory.Search.SearchInstances
import Tamalean.Metatheory.Proof.Uniqueness.InjectiveMonoSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Search.GuardsMatch
public import Tamalean.Metatheory.Search.Invariant.DecidedFormulas
public import Tamalean.Metatheory.Search.Invariant.GuardSim
import Tamalean.Metatheory.Search.Invariant.InstanceSim
import Tamalean.Metatheory.Search.Invariant.Respelled
public import Tamalean.Metatheory.Search.ProgressMoves
public import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Proof.Checker.KdChainsSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound

/-!
# The slots of a formula with an action are covered on the search's paths

A negated action `¬A@#s` whose slot's class has neither a node nor an observed action holds on
the trace read off a solved leaf (the class's step is a dummy `fr`), and no statement takes this
module's invariant as a hypothesis.  It shows that, at a leaf that has opened all its formulas, no
leaf the search reaches without a source table has such a negated action, where the seed has none
(`SearchReachable.slotsCovered`, `SlotsCovered.anchored`).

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
  reaches is one the witness evaluator decides (`Invariant.decidedFormulas`), whose existentials have
  positive guards (`TraceEval.posTimeGuards`), and those are guards here (`Guards.of_posTimeGuards`);
* the search instantiates a universal only at the slots of observations its guards match, and of
  the free slots of its equation guards (`CoverWalk.instanceObs_of_mem_rankedMoves`), as the
  check's saturation does;
* every other reduction adds formulas without an action, or observed actions, which anchor their
  slots (`Constraint.plain`), and constraints in front of the context, which keep every class
  (`sameSlot_append`); a substitution changes no slot.

The checker instantiates a universal at any slot, so the invariant does not hold of every
context it reaches: `Reached` is the wrong induction.  Nor does it hold on a path through a case of
a source table, whose leaves are any checked plan's.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The classes of the slots grow with the context -/

/-- The step of the fold that computes the classes of a context's slots (`slotClasses`). -/
@[expose] def classStep (cls : List (Nat × Nat)) (c : Constraint Sig) : List (Nat × Nat) :=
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

/-- **A merge of two slots one class of a table holds refines it.** -/
theorem ClassRefines.mergeClass_into {c₁ c₂ : List (Nat × Nat)} (hw : ClassTable c₁)
    (h : ClassRefines c₁ c₂) {s t : Nat} (hst : classRep c₂ s = classRep c₂ t) :
    ClassRefines (Checker.mergeClass c₁ s t) c₂ := fun a b hab => by
  rw [classRep_mergeClass_eq_iff hw] at hab
  rcases hab with hab | ⟨ha, hb⟩
  · exact h a b hab
  · have ha' := ha.imp (h a s) (h a t)
    have hb' := hb.imp (h b s) (h b t)
    omega

/-- **The fold refines a table where each equality of slots it merges holds there.** -/
theorem ClassRefines.foldl_into {c₂ : List (Nat × Nat)} : ∀ (L : Ctx Sig) {c₁ : List (Nat × Nat)},
    ClassTable c₁ → ClassRefines c₁ c₂ →
    (∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ L → classRep c₂ a.val = classRep c₂ b.val) →
    ClassRefines (L.foldl classStep c₁) c₂
  | [], _, _, h, _ => h
  | c :: L, c₁, hw, h, hL => by
      refine ClassRefines.foldl_into L (classTable_classStep hw c) ?_
        fun a b hab => hL a b (List.mem_cons_of_mem _ hab)
      unfold classStep
      split
      · rename_i a b
        exact h.mergeClass_into hw (hL a b List.mem_cons_self)
      · exact h

/-- **A table refines another through a map of slots**: two slots of one class in the first map to
two slots of one class in the second. -/
def ClassRefinesVia (ρ : Nat → Nat) (c₁ c₂ : List (Nat × Nat)) : Prop :=
  ∀ a b, classRep c₁ a = classRep c₁ b → classRep c₂ (ρ a) = classRep c₂ (ρ b)

/-- The empty table refines every table through every map: its classes are single slots. -/
theorem ClassRefinesVia.nil (ρ : Nat → Nat) (c : List (Nat × Nat)) : ClassRefinesVia ρ [] c :=
  fun a b h => by
    have : a = b := by simpa [classRep] using h
    rw [this]

/-- **A merge of two slots whose images are of one class keeps the refinement through a map.** -/
theorem ClassRefinesVia.mergeClass_into {ρ : Nat → Nat} {c₁ c₂ : List (Nat × Nat)}
    (hw : ClassTable c₁) (h : ClassRefinesVia ρ c₁ c₂) {s t : Nat}
    (hst : classRep c₂ (ρ s) = classRep c₂ (ρ t)) :
    ClassRefinesVia ρ (Checker.mergeClass c₁ s t) c₂ := fun a b hab => by
  rw [classRep_mergeClass_eq_iff hw] at hab
  rcases hab with hab | ⟨ha, hb⟩
  · exact h a b hab
  · have ha' := ha.imp (h a s) (h a t)
    have hb' := hb.imp (h b s) (h b t)
    omega

/-- **The fold refines a table through a map where the images of each equality of slots it merges
are of one class there.** -/
theorem ClassRefinesVia.foldl_into {ρ : Nat → Nat} {c₂ : List (Nat × Nat)} :
    ∀ (L : Ctx Sig) {c₁ : List (Nat × Nat)}, ClassTable c₁ → ClassRefinesVia ρ c₁ c₂ →
    (∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ L →
      classRep c₂ (ρ a.val) = classRep c₂ (ρ b.val)) →
    ClassRefinesVia ρ (L.foldl classStep c₁) c₂
  | [], _, _, h, _ => h
  | c :: L, c₁, hw, h, hL => by
      refine ClassRefinesVia.foldl_into L (classTable_classStep hw c) ?_
        fun a b hab => hL a b (List.mem_cons_of_mem _ hab)
      unfold classStep
      split
      · rename_i a b
        exact h.mergeClass_into hw (hL a b List.mem_cons_self)
      · exact h

/-- **Two slots of one class of `A` map to two of one class of `B`, where each equality of slots
of `A` maps to two slots of one class of `B`.** -/
theorem sameSlot_of_tEqs_map {A B : Ctx Sig} {ρ : TimeMetaId → TimeMetaId}
    (hAB : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ A → sameSlot B (ρ a) (ρ b) = true)
    {x y : TimeMetaId} (h : sameSlot A x y = true) : sameSlot B (ρ x) (ρ y) = true := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  right
  rcases h with rfl | h
  · rfl
  rw [slotClasses_eq_foldl] at h
  refine ClassRefinesVia.foldl_into (ρ := fun n => (ρ ⟨n⟩).val) (c₂ := slotClasses B) A
    (fun _ h => by cases h) (ClassRefinesVia.nil _ _) (fun a b hab => ?_) x.val y.val h
  have := hAB a b hab
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rcases this with h' | h'
  · show classRep _ (ρ a).val = classRep _ (ρ b).val
    rw [h']
  · exact h'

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

/-- **Two slots of one class of `A` are of one class of `B`, where each equality of slots of `A` is
of slots of one class of `B`.** -/
theorem sameSlot_of_tEqs {A B : Ctx Sig}
    (hAB : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ A → sameSlot B a b = true)
    {x y : TimeMetaId} (h : sameSlot A x y = true) : sameSlot B x y = true := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  refine h.imp id fun h => ?_
  rw [slotClasses_eq_foldl] at h ⊢
  refine ClassRefines.foldl_into A (fun _ h => by cases h) (ClassRefines.nil _)
    (fun a b hab => ?_) _ _ h
  have := hAB a b hab
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, slotClasses_eq_foldl] at this
  rcases this with rfl | h
  · rfl
  · exact h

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

section TimeMetas

variable {b : TimeMetaId}

private theorem mem_timeMetas_and_left {l r : NNFFormula Sig} (h : b ∈ l.timeMetas) :
    b ∈ (NNFFormula.and l r).timeMetas := by
  simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
    List.mem_append] at h ⊢
  exact .inl h

private theorem mem_timeMetas_and_right {l r : NNFFormula Sig} (h : b ∈ r.timeMetas) :
    b ∈ (NNFFormula.and l r).timeMetas := by
  simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
    List.mem_append] at h ⊢
  exact .inr h

private theorem mem_timeMetas_or_left {l r : NNFFormula Sig} (h : b ∈ l.timeMetas) :
    b ∈ (NNFFormula.or l r).timeMetas := by
  simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
    List.mem_append] at h ⊢
  exact .inl h

private theorem mem_timeMetas_or_right {l r : NNFFormula Sig} (h : b ∈ r.timeMetas) :
    b ∈ (NNFFormula.or l r).timeMetas := by
  simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
    List.mem_append] at h ⊢
  exact .inr h

private theorem mem_timeMetas_exM {srt : VarSort} {x : TermMetaId} {body : NNFFormula Sig}
    (h : b ∈ body.timeMetas) : b ∈ (NNFFormula.exM srt x body).timeMetas := by
  simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] at h ⊢
  exact h

private theorem mem_timeMetas_exT {j : TimeMetaId} {body : NNFFormula Sig}
    (h : b ∈ body.timeMetas) : b ∈ (NNFFormula.exT j body).timeMetas := by
  simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] at h ⊢
  exact h

private theorem mem_timeMetas_tEq_left {a : TimeMetaId} :
    a ∈ (NNFFormula.atom true (.tEq a b) : NNFFormula Sig).timeMetas := by
  simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas, FormulaAtom.toTrace]

private theorem mem_timeMetas_tEq_right {a : TimeMetaId} :
    b ∈ (NNFFormula.atom true (.tEq a b) : NNFFormula Sig).timeMetas := by
  simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas, FormulaAtom.toTrace]

end TimeMetas

/-- **A guard with fewer slots to equal is one with more**, where the more need only admit the
slots of the formula. -/
theorem Guards.mono_mem {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok φ s) :
    ∀ {ok' : TimeMetaId → Prop}, (∀ b ∈ φ.timeMetas, ok b → ok' b) → Guards ok' φ s := by
  induction h with
  | action A s => intro _ _; exact .action A s
  | eqL hb => intro _ hok; exact .eqL (hok _ mem_timeMetas_tEq_right hb)
  | eqR hb => intro _ hok; exact .eqR (hok _ mem_timeMetas_tEq_left hb)
  | ff s hf => intro _ _; exact .ff s hf
  | andL _ ih => intro _ hok; exact .andL (ih fun b hb => hok b (mem_timeMetas_and_left hb))
  | andR _ ih => intro _ hok; exact .andR (ih fun b hb => hok b (mem_timeMetas_and_right hb))
  | or _ _ ihl ihr =>
      intro _ hok
      exact .or (ihl fun b hb => hok b (mem_timeMetas_or_left hb))
        (ihr fun b hb => hok b (mem_timeMetas_or_right hb))
  | exM _ ih => intro _ hok; exact .exM (ih fun b hb => hok b (mem_timeMetas_exM hb))
  | exT hj _ ih =>
      intro _ hok
      exact .exT hj (ih fun b hb hb' => ⟨hb'.1, hok b (mem_timeMetas_exT hb) hb'.2⟩)
  | exTVia hj _ _ ih₁ ih₂ =>
      intro _ hok
      exact .exTVia hj (ih₁ fun b hb hb' => hb'.imp_right (hok b (mem_timeMetas_exT hb)))
        (ih₂ fun b hb hb' => ⟨hb'.1, hok b (mem_timeMetas_exT hb) hb'.2⟩)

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
@[expose] def Anchored (ctx : Ctx Sig) (s : TimeMetaId) : Prop :=
  (∃ t N, Constraint.node t N ∈ ctx ∧ sameSlot ctx t s = true) ∨
    ∃ B t, Constraint.observed B t ∈ ctx ∧ sameSlot ctx t s = true

/-- **The slot is covered at rank `n`**: anchored, or guarded by a formula of the context with
equalities to slots covered at a lower rank. -/
@[expose] def CoveredN (ctx : Ctx Sig) : Nat → TimeMetaId → Prop
  | 0, s => Anchored ctx s
  | n + 1, s => CoveredN ctx n s ∨ ∃ ψ, Constraint.formula ψ ∈ ctx ∧ Guards (CoveredN ctx n) ψ s

/-- **The slot is covered**: at some rank (`CoveredN`). -/
@[expose] def Covered (ctx : Ctx Sig) (s : TimeMetaId) : Prop := ∃ n, CoveredN ctx n s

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

/-! The checker writes the instance of an existential it opens in normal form, and the normal
form of a formula has the formula's skeleton, its atoms agreeing on the bound variables and slots
(`Sim`, `sim_toNormal`).  Over a list of slots that has every free slot of the formula, the atoms
agree on those too; that is all a guard, a reach of `⊥` and the shape read. -/

/-- **A formula the context has, as given or in normal form** (`Ctx.containsNormal`), **is in it
with the formula's skeleton**, its atoms agreeing on the bound variables and on every list of
slots (`sim_toNormal`). -/
theorem sim_of_containsNormal {T : GTheory Sig} {rc : Ctx Sig} {ψ : NNFFormula Sig}
    (h : rc.containsNormal T (.formula ψ) = true) :
    ∃ ψ', Constraint.formula ψ' ∈ rc ∧ ∀ Tm, Sim [] Tm ψ ψ' := by
  obtain ⟨ψ', hψ', rfl | rfl⟩ := Ctx.mem_of_containsNormal h
  · exact ⟨_, hψ', Sim.refl _ _⟩
  · exact ⟨_, hψ', sim_toNormal T _ []⟩

theorem Sim.formulaShape_eq {E : List TermMetaId} {Tm : List TimeMetaId} {ψ ψ' : NNFFormula Sig}
    (h : Sim E Tm ψ ψ') : formulaShape ψ' = formulaShape ψ := by
  induction h <;> simp_all [formulaShape]

theorem FfReach.sim {ψ ψ' : NNFFormula Sig} (h : FfReach ψ) {E : List TermMetaId}
    {Tm : List TimeMetaId} (hs : Sim E Tm ψ ψ') : FfReach ψ' := by
  induction h generalizing ψ' E Tm with
  | ff => cases hs; exact .ff
  | andL _ ih => cases hs with | and hl _ => exact .andL (ih hl)
  | andR _ ih => cases hs with | and _ hr => exact .andR (ih hr)
  | or _ _ ihl ihr => cases hs with | or hl hr => exact .or (ihl hl) (ihr hr)
  | exM _ ih => cases hs with | exM _ _ hb => exact .exM (ih hb)
  | exT _ ih => cases hs with | exT _ hb => exact .exT (ih hb)

/-- **A formula of the formula's skeleton guards what the formula guards**, where their atoms
agree on every free slot of the formula: a guard reads of an atom its sign, its kind and its
slots. -/
theorem Guards.sim {ok : TimeMetaId → Prop} {ψ ψ' : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok ψ s) {E : List TermMetaId} {Tm : List TimeMetaId} (hs : Sim E Tm ψ ψ')
    (hT : ∀ u ∈ ψ.freeTimeMetas, u ∈ Tm) : Guards ok ψ' s := by
  induction h generalizing ψ' E Tm with
  | action A s =>
      cases hs with
      | atom _ ha =>
          rename_i a'
          cases a' <;> simp only [AtomAgree] at ha
          obtain rfl := ha.2.2.eq_of_mem (hT s (by
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]))
          exact .action _ _
  | @eqL ok s b hb =>
      cases hs with
      | atom _ ha =>
          rename_i a'
          cases a' <;> simp only [AtomAgree] at ha
          have hs : s ∈ Tm := hT s (by
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
          have hb' : b ∈ Tm := hT b (by
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
          rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rw [h₁.eq_of_mem hs, h₂.eq_of_mem hb']; exact .eqL hb
          · rw [h₁.eq_of_mem hs, h₂.eq_of_mem hb']; exact .eqR hb
  | @eqR ok s b hb =>
      cases hs with
      | atom _ ha =>
          rename_i a'
          cases a' <;> simp only [AtomAgree] at ha
          have hs : s ∈ Tm := hT s (by
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
          have hb' : b ∈ Tm := hT b (by
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
          rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rw [h₁.eq_of_mem hb', h₂.eq_of_mem hs]; exact .eqR hb
          · rw [h₁.eq_of_mem hb', h₂.eq_of_mem hs]; exact .eqL hb
  | ff s hf => exact .ff s (hf.sim hs)
  | andL _ ih =>
      cases hs with
      | and hl _ => exact .andL (ih hl fun u hu => hT u (by simp [NNFFormula.freeTimeMetas, hu]))
  | andR _ ih =>
      cases hs with
      | and _ hr => exact .andR (ih hr fun u hu => hT u (by simp [NNFFormula.freeTimeMetas, hu]))
  | or _ _ ihl ihr =>
      cases hs with
      | or hl hr =>
          exact .or (ihl hl fun u hu => hT u (by simp [NNFFormula.freeTimeMetas, hu]))
            (ihr hr fun u hu => hT u (by simp [NNFFormula.freeTimeMetas, hu]))
  | exM _ ih =>
      cases hs with
      | exM _ _ hb =>
          exact .exM (ih hb fun u hu => hT u (by simpa [NNFFormula.freeTimeMetas] using hu))
  | @exT ok j body s hj _ ih =>
      cases hs with
      | exT _ hb =>
          refine .exT hj (ih hb fun u hu => ?_)
          by_cases huj : u = j
          · exact huj ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hT u (by simp [NNFFormula.freeTimeMetas, hu, huj]))
  | @exTVia ok j body s hj _ _ ih₁ ih₂ =>
      cases hs with
      | exT _ hb =>
          have hT' : ∀ u ∈ body.freeTimeMetas, u ∈ j :: Tm := fun u hu => by
            by_cases huj : u = j
            · exact huj ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hT u (by simp [NNFFormula.freeTimeMetas, hu, huj]))
          exact .exTVia hj (ih₁ hb hT') (ih₂ hb hT')

theorem GActionPattern.subst_metaVar_self (A : GActionPattern Sig) :
    A.subst (fun y => .metaVar y) = A := by
  cases A <;> simp [GAction.subst, GTermPattern.subst_metaVar_self]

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

/-- **The instance of a conjunction of atoms whose renamed atoms the context has, as given or in
normal form, is present with the instance's skeleton.** -/
theorem present_of_conjSignedAtoms_normal {T : GTheory Sig} {rc : Ctx Sig} {j p : TimeMetaId} :
    ∀ {body : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
    conjSignedAtoms body = some atoms →
    (∀ sa ∈ atoms, rc.containsNormal T (.formula (.atom sa.1 (sa.2.renameSlot j p))) = true) →
    ∃ ψ, Present rc ψ ∧
      ∀ Tm, Sim [] Tm (body.subst (fun y => .metaVar y) (fun i => if i = j then p else i)) ψ
  | .atom b a, atoms, h, hm => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [NNFFormula.subst, FormulaAtom.subst_renameSlot]
      obtain ⟨ψ, hψ, hr⟩ := sim_of_containsNormal (hm (b, a) List.mem_cons_self)
      exact ⟨ψ, .mem hψ, hr⟩
  | .and l r, atoms, h, hm => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨ψl, hpl, hrl⟩ := present_of_conjSignedAtoms_normal hl fun sa hsa =>
          hm sa (List.mem_append_left _ hsa)
        obtain ⟨ψr, hpr, hrr⟩ := present_of_conjSignedAtoms_normal hr fun sa hsa =>
          hm sa (List.mem_append_right _ hsa)
        exact ⟨_, .and hpl hpr, fun Tm => .and (hrl Tm) (hrr Tm)⟩
      · cases h
  | .tt, _, h, _ | .ff, _, h, _ | .or _ _, _, h, _ | .allM _ _ _, _, h, _
  | .exM _ _ _, _, h, _ | .allT _ _, _, h, _ | .exT _ _, _, h, _ => by
      simp [conjSignedAtoms] at h

/-- **An opened existential of a slot has a capture-free instance present**, as given or in
normal form. -/
theorem instance_of_openedByInstance_exT {T : GTheory Sig} {rc : Ctx Sig} {slots : List TimeMetaId}
    {j : TimeMetaId} {body : NNFFormula Sig} (h : openedByInstance T rc slots (.exT j body) = true) :
    ∃ p ψ, Present rc ψ ∧
      (∀ Tm,
        Sim [] Tm (body.subst (fun y => .metaVar y) (fun i => if i = j then p else i)) ψ) ∧
      body.captureFree (fun y => .metaVar y) (fun i => if i = j then p else i) = true := by
  simp only [openedByInstance] at h
  cases hca : conjSignedAtoms body with
  | some atoms =>
      rw [hca] at h
      simp only [List.any_eq_true, List.all_eq_true] at h
      obtain ⟨p, -, hp⟩ := h
      obtain ⟨ψ, hψ, hr⟩ := present_of_conjSignedAtoms_normal hca hp
      exact ⟨p, ψ, hψ, hr, captureFree_of_conjSignedAtoms hca _ _⟩
  | none =>
      rw [hca] at h
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨p, -, hp, hcf⟩ := h
      obtain ⟨ψ, hψ, hr⟩ := sim_of_containsNormal hp
      exact ⟨p, ψ, .mem hψ, hr, hcf⟩

/-- **An opened existential of a message has a capture-free instance in the context**, as given
or in normal form. -/
theorem instance_of_openedByInstance_exM {T : GTheory Sig} {rc : Ctx Sig} {slots : List TimeMetaId}
    {srt : VarSort} {x : TermMetaId} {body : NNFFormula Sig}
    (h : openedByInstance T rc slots (.exM srt x body) = true) :
    ∃ σ ψ, Constraint.formula ψ ∈ rc ∧ (∀ Tm, Sim [] Tm (body.subst σ id) ψ) ∧
      body.captureFree σ id = true := by
  have key : ∀ σ, rc.containsNormal T (.formula (body.subst σ id)) = true →
      body.captureFree σ id = true → ∃ σ ψ, Constraint.formula ψ ∈ rc ∧
        (∀ Tm, Sim [] Tm (body.subst σ id) ψ) ∧ body.captureFree σ id = true :=
    fun σ hm hcf =>
      let ⟨ψ, hψ, hr⟩ := sim_of_containsNormal hm
      ⟨σ, ψ, hψ, hr, hcf⟩
  simp only [openedByInstance, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨k, -, ⟨hm, -⟩, hcf⟩ | h
  · exact key _ hm hcf
  · cases srt with
    | msg =>
        simp only [List.any_eq_true] at h
        obtain ⟨c, -, hc⟩ := h
        split at hc
        · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
            Bool.and_eq_true] at hc
          rcases hc with ⟨hm, hcf⟩ | ⟨hm, hcf⟩
          · exact key _ hm hcf
          · exact key _ hm hcf
        · cases hc
    | fresh | pub => cases h

section Opened

variable {T : GTheory Sig} {ctx : Ctx Sig} {slots : List TimeMetaId}
  (hall : ∀ φ, Constraint.formula φ ∈ readCtx ctx → openedByInstance T (readCtx ctx) slots φ = true)
include hall

/-- A formula present in a leaf that has opened all its formulas has its parts, or one of them,
present. -/
theorem present_and {l r : NNFFormula Sig} (h : Present (readCtx ctx) (.and l r)) :
    Present (readCtx ctx) l ∧ Present (readCtx ctx) r := by
  cases h with
  | mem hm =>
      have ho := hall _ hm
      simp only [openedByInstance, Bool.and_eq_true, List.contains_iff_mem] at ho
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
          | mem hm => simpa [openedByInstance] using hall _ hm
      | andL hl =>
          exact ih _ (by simp only [formulaShape] at hn; omega) (present_and hall hp).1 hl
      | andR hr =>
          exact ih _ (by simp only [formulaShape] at hn; omega) (present_and hall hp).2 hr
      | or hl hr =>
          cases hp with
          | mem hm =>
              have ho := hall _ hm
              simp only [openedByInstance, Bool.or_eq_true, List.contains_iff_mem] at ho
              simp only [formulaShape] at hn
              rcases ho with ho | ho
              · exact ih _ (by omega) (.mem ho) hl
              · exact ih _ (by omega) (.mem ho) hr
      | exM hb =>
          cases hp with
          | mem hm =>
              obtain ⟨σ, ψ', hi, hr, -⟩ := instance_of_openedByInstance_exM (hall _ hm)
              simp only [formulaShape] at hn
              exact ih _ (by rw [(hr []).formulaShape_eq, formulaShape_subst]; omega) (.mem hi)
                ((hb.subst _ _).sim (hr []))
      | exT hb =>
          cases hp with
          | mem hm =>
              obtain ⟨p, ψ', hi, hr, -⟩ := instance_of_openedByInstance_exT (hall _ hm)
              simp only [formulaShape] at hn
              exact ih _ (by rw [(hr []).formulaShape_eq, formulaShape_subst]; omega) hi
                ((hb.subst _ _).sim (hr []))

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
              simp only [openedByInstance, Bool.or_eq_true, List.contains_iff_mem] at ho
              simp only [formulaShape] at hn
              rcases ho with ho | ho
              · exact ih _ (by omega) hok hl (.mem ho)
              · exact ih _ (by omega) hok hr (.mem ho)
      | exM hb =>
          cases hp with
          | mem hm =>
              obtain ⟨σ, ψ', hi, hr, hcf⟩ := instance_of_openedByInstance_exM (hall _ hm)
              simp only [formulaShape] at hn
              have := ih _ (by rw [(hr []).formulaShape_eq, formulaShape_subst]; omega)
                (fun b ⟨a, ha, _, hab⟩ => hab ▸ hok a ha) ((hb.subst hcf).sim (hr _) fun _ h => h)
                (.mem hi)
              simpa using this
      | @exT _ j body _ hj hb =>
          cases hp with
          | mem hm =>
              obtain ⟨p, ψ', hi, hr, hcf⟩ := instance_of_openedByInstance_exT (hall _ hm)
              simp only [formulaShape] at hn
              have := ih _ (by rw [(hr []).formulaShape_eq, formulaShape_subst]; omega)
                (fun b ⟨a, ⟨haj, ha⟩, _, hab⟩ => by
                  simp only [haj, ite_false] at hab
                  exact hab ▸ hok a ha) ((hb.subst hcf).sim (hr _) fun _ h => h) hi
              simpa [Ne.symm hj] using this
      | @exTVia _ j body _ hj hb₁ hb₂ =>
          cases hp with
          | mem hm =>
              obtain ⟨p, ψ', hi, hr, hcf⟩ := instance_of_openedByInstance_exT (hall _ hm)
              simp only [formulaShape] at hn
              have hpa : Anchored ctx p := by
                have := ih _ (by rw [(hr []).formulaShape_eq, formulaShape_subst]; omega)
                  (fun b ⟨a, ⟨haj, ha⟩, _, hab⟩ => by
                    simp only [haj, ite_false] at hab
                    exact hab ▸ hok a ha) ((hb₂.subst hcf).sim (hr _) fun _ h => h) hi
                simpa using this
              have := ih _ (by rw [(hr []).formulaShape_eq, formulaShape_subst]; omega)
                (fun b ⟨a, ha, _, hab⟩ => by
                  by_cases haj : a = j
                  · simp only [haj, ite_true] at hab
                    exact hab ▸ hpa
                  · simp only [haj, ite_false] at hab
                    exact hab ▸ hok a (ha.resolve_left haj))
                ((hb₁.subst hcf).sim (hr _) fun _ h => h) hi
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
@[expose] def _root_.Tamalean.Engine.NNFFormula.hasAction : NNFFormula Sig → Bool
  | .atom _ (.action _ _) => true
  | .and l r | .or l r => l.hasAction || r.hasAction
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.hasAction
  | _ => false

/-- **Every free slot of a formula with an action is covered** (`Covered`). -/
@[expose] def SlotsCovered (ctx : Ctx Sig) : Prop :=
  ∀ φ, Constraint.formula φ ∈ ctx → φ.hasAction = true → ∀ s ∈ φ.freeTimeMetas, Covered ctx s

/-- **At a leaf with the invariant that has opened all its formulas, the slot of a negated action
is anchored**: its class has a node or an observed action. -/
theorem SlotsCovered.anchored {T : GTheory Sig} {ctx : Ctx Sig} {slots : List TimeMetaId}
    (hc : SlotsCovered ctx)
    (hall : ∀ φ, Constraint.formula φ ∈ readCtx ctx → openedByInstance T (readCtx ctx) slots φ = true)
    {A : GActionPattern Sig} {s : TimeMetaId}
    (hA : Constraint.formula (.atom false (.action A s)) ∈ readCtx ctx) : Anchored ctx s := by
  have hm : Constraint.formula (.atom false (.action A s)) ∈ ctx := by
    rcases formula_mem_of_mem_readCtx hA with h | ⟨_, _, h⟩
    · exact h
    · cases h
  obtain ⟨n, hn⟩ := hc _ hm rfl s (by
    simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
  exact hn.anchored hall

/-! ## Every move of the search keeps the invariant -/

/-- The formula needs nothing of the invariant, or anchors what it needs: an observed action, or a
formula without an action. -/
@[expose] def _root_.Tamalean.Engine.NNFFormula.plainF : NNFFormula Sig → Bool
  | .atom true (.action _ _) => true
  | φ => !φ.hasAction

/-- **The constraint needs nothing of the invariant, or anchors what it needs**: no formula, a
formula without an action, or an observed action, whose slot it anchors. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.Constraint.plain : Constraint Sig → Bool
  | .formula φ => φ.plainF
  | _ => true

/-- **Every constraint of `X` is plain** (`Constraint.plain`). -/
def PlainIn (X : Ctx Sig) : Prop := ∀ c ∈ X, c.plain = true

/-- A plain formula with an action is an observed action. -/
theorem eq_observed_of_plainF {φ : NNFFormula Sig} (hp : φ.plainF = true)
    (ha : φ.hasAction = true) : ∃ A t, φ = .atom true (.action A t) := by
  cases φ with
  | atom b a =>
      cases b <;> cases a <;> simp_all [NNFFormula.plainF, NNFFormula.hasAction]
  | _ => simp_all [NNFFormula.plainF, NNFFormula.hasAction]

section

@[simp] theorem Constraint.plain_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).plain = true := rfl

@[simp] theorem Constraint.plain_tEq (b : Bool) (s t : TimeMetaId) :
    (Constraint.formula (.atom b (.tEq s t)) : Constraint Sig).plain = true := by
  cases b <;> rfl

@[simp] theorem Constraint.plain_tLt (b : Bool) (s t : TimeMetaId) :
    (Constraint.formula (.atom b (.tLt s t)) : Constraint Sig).plain = true := by
  cases b <;> rfl

@[simp] theorem Constraint.plain_mEq (b : Bool) (p q : Sig.GTermPattern) :
    (Constraint.formula (.atom b (.mEq p q)) : Constraint Sig).plain = true := by
  cases b <;> rfl

@[simp] theorem Constraint.plain_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).plain = true := rfl

@[simp] theorem Constraint.plain_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).plain = true := rfl

@[simp] theorem Constraint.plain_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).plain = true := by
  unfold Constraint.eqIdx; split <;> rfl

@[simp] theorem Constraint.plain_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx s t : Constraint Sig).plain = true := by
  unfold Constraint.neIdx; split <;> rfl

@[simp] theorem Constraint.plain_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).plain = true := rfl

@[simp] theorem Constraint.plain_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).plain = true := rfl

@[simp] theorem Constraint.plain_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).plain = true := rfl

@[simp] theorem Constraint.plain_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).plain = true := rfl

@[simp] theorem Constraint.plain_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).plain = true := rfl

@[simp] theorem Constraint.plain_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).plain = true := rfl

end

@[simp] theorem plainIn_nil : PlainIn ([] : Ctx Sig) := nofun

@[simp] theorem plainIn_cons {c : Constraint Sig} {X : Ctx Sig} :
    PlainIn (c :: X) ↔ c.plain = true ∧ PlainIn X :=
  List.forall_mem_cons

@[simp] theorem plainIn_append {X Y : Ctx Sig} : PlainIn (X ++ Y) ↔ PlainIn X ∧ PlainIn Y :=
  List.forall_mem_append

@[simp] theorem plainIn_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    PlainIn (L.map f) ↔ ∀ a ∈ L, (f a).plain = true :=
  List.forall_mem_map

theorem plainIn_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.plain = true) : PlainIn (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem plainIn_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, PlainIn (f a)) : PlainIn (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem plainIn_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : PlainIn A)
    (hB : PlainIn B) : PlainIn (if c then A else B) := by
  split <;> assumption

/-- **Formulas in front of a context with the invariant keep it**, where each with an action has
its free slots covered. -/
theorem SlotsCovered.append {ctx X : Ctx Sig} (hctx : SlotsCovered ctx)
    (hX : ∀ φ, Constraint.formula φ ∈ X → φ.hasAction = true →
      ∀ s ∈ φ.freeTimeMetas, Covered (X ++ ctx) s) : SlotsCovered (X ++ ctx) := by
  intro φ hφ ha s hs
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hX φ hφ ha s hs
  · exact (hctx φ hφ ha s hs).append

/-- **Plain constraints in front of a context with the invariant keep it**: an observed action
anchors its slot. -/
theorem SlotsCovered.append_plain {ctx X : Ctx Sig} (hctx : SlotsCovered ctx) (hX : PlainIn X) :
    SlotsCovered (X ++ ctx) :=
  hctx.append fun φ hφ ha s hs => by
    obtain ⟨A, t, rfl⟩ := eq_observed_of_plainF (hX _ hφ) ha
    have : s = t := by
      simpa [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas] using hs
    subst this
    exact (Anchored.observed (List.mem_append_left ctx hφ)).covered

/-! ### The constraints the reductions add -/

theorem plainIn_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : PlainIn (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem plainIn_unifiedEquations (u : Unified Sig) (off : Nat) :
    PlainIn (u.equations off) :=
  plainIn_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem plainIn_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : PlainIn (unifiedRuleBody lr u off p) :=
  plainIn_append.mpr ⟨plainIn_matchedRuleBody _ _ _ _,
    plainIn_unifiedEquations _ _⟩

theorem plainIn_exploitPremises (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    PlainIn (exploitPremises registry n s base) := by
  refine plainIn_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine plainIn_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem plainIn_withExploit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {body : Ctx Sig} (h : PlainIn body) (base : Nat) :
    PlainIn (withExploit registry body base) := by
  unfold withExploit
  split
  · exact plainIn_append.mpr ⟨h, plainIn_exploitPremises _ _ _ _⟩
  · exact h

theorem plainIn_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) : PlainIn (stepRecord lr σ d) := by
  simp [stepRecord]

theorem plainIn_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), PlainIn (kuImplicitAdded c j k as)
  | _, [] => plainIn_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, plainIn_cons, Constraint.plain_observed,
        Constraint.plain_ltIdx, true_and]
      exact plainIn_kuImplicitAdded c j (k + 1) as

theorem plainIn_coerceAtSlot (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    PlainIn (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

/-! ### Each reduction keeps the invariant -/

/-- A formula in normal form has an action exactly when the formula has. -/
theorem _root_.Tamalean.Engine.NNFFormula.hasAction_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId),
      (φ.toNormal T bound).hasAction = φ.hasAction
  | .atom b a, bound => by
      cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> rfl
  | .and l r, bound | .or l r, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.hasAction, l.hasAction_toNormal T bound,
        r.hasAction_toNormal T bound]
  | .allM _ x b, bound | .exM _ x b, bound => b.hasAction_toNormal T (x :: bound)
  | .allT _ b, bound | .exT _ b, bound => b.hasAction_toNormal T bound
  | .tt, _ | .ff, _ => rfl

/-- A formula in normal form is plain exactly when the formula is. -/
theorem _root_.Tamalean.Engine.NNFFormula.plainF_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), (φ.toNormal T bound).plainF = φ.plainF
  | .atom b a, bound => by
      cases b <;> cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> rfl
  | .and l r, bound =>
      congrArg (fun b => !b) (NNFFormula.hasAction_toNormal T (.and l r) bound)
  | .or l r, bound =>
      congrArg (fun b => !b) (NNFFormula.hasAction_toNormal T (.or l r) bound)
  | .allM k x b, bound =>
      congrArg (fun b => !b) (NNFFormula.hasAction_toNormal T (.allM k x b) bound)
  | .exM k x b, bound =>
      congrArg (fun b => !b) (NNFFormula.hasAction_toNormal T (.exM k x b) bound)
  | .allT i b, bound =>
      congrArg (fun b => !b) (NNFFormula.hasAction_toNormal T (.allT i b) bound)
  | .exT i b, bound =>
      congrArg (fun b => !b) (NNFFormula.hasAction_toNormal T (.exT i b) bound)
  | .tt, _ | .ff, _ => rfl

/-- **A constraint in normal form is plain exactly when the constraint is.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.plain_toNormal (T : GTheory Sig)
    (c : Constraint Sig) : (c.toNormal T).plain = c.plain := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c with
    | formula φ => exact NNFFormula.plainF_toNormal T φ []
    | _ => rfl

theorem plainIn_map_toNormal (T : GTheory Sig) {X : Ctx Sig} (h : PlainIn X) :
    PlainIn (X.map (Constraint.toNormal T)) :=
  plainIn_map.mpr fun c hc => (Constraint.plain_toNormal T c).trans (h c hc)

/-- **Every case puts plain constraints in front of the context**, in normal form under the
carrier `T`. -/
def AddsPlain (T : GTheory Sig) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X.map (Constraint.toNormal T) ++ ctx ∧ PlainIn X

theorem AddsPlain.case {T : GTheory Sig} {ctx X : Ctx Sig} {next : Supply} (h : PlainIn X) :
    AddsPlain T ctx [next.case T X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsPlain.nil {T : GTheory Sig} {ctx : Ctx Sig} : AddsPlain T ctx [] := nofun

theorem AddsPlain.append {T : GTheory Sig} {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsPlain T ctx A) (hB : AddsPlain T ctx B) :
    AddsPlain T ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a reduction keeps the invariant.** -/
def CasesCovered (cases : List (Supply × Ctx Sig)) : Prop := ∀ c ∈ cases, SlotsCovered c.2

theorem AddsPlain.cases {T : GTheory Sig} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsPlain T ctx cases) (hctx : SlotsCovered ctx) : CasesCovered cases :=
  fun c hc => by
    obtain ⟨X, hX, hp⟩ := h c hc
    rw [hX]
    exact hctx.append_plain (plainIn_map_toNormal T hp)

section Checkers

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_plain [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsPlain registry.theory ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, plainIn_withExploit _ (plainIn_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_plain (n : Node Sig) (A : GActionPattern Sig) :
    AddsPlain registry.theory ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem solvePremiseBranches_plain [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsPlain registry.theory ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, plainIn_cons.mpr
        ⟨rfl, plainIn_withExploit _ (plainIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem freshUnique_plain [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (by simp)

theorem splitEq_plain {a b : TermMetaId}
    (h : checkSplitEqReduction registry.theory next ctx a b = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, by simp⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_plain [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (by simp)

theorem splitAtoms_plain {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      intro c hc
      obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, ?_⟩
      simp only [plainIn_append]
      exact ⟨by simp, plainIn_flatMap fun _ _ => by simp⟩
    · obtain ⟨Es, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨E, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl, by simp⟩
  · cases h

theorem openExistsAction_plain {φ : NNFFormula Sig}
    (h : checkOpenExistsAction registry.theory next ctx φ = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  exact AddsPlain.case (by simp [PlainIn, Constraint.plain, Constraint.observed, NNFFormula.plainF])

theorem rewriteObserved_plain {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction registry.theory next ctx A src dst = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (by simp)

theorem decomposeTermEq_plain {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  all_goals exact AddsPlain.case (by simp)

theorem chainUnique_plain [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (by simp)

theorem nodeEq_plain {s t : TimeMetaId}
    (h : checkNodeEqReduction registry.theory next ctx s t = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals cases h
  · exact AddsPlain.case (by simp)
  · exact AddsPlain.nil

theorem solvePremise_plain [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals cases h
  · exact AddsPlain.case (plainIn_append.mpr ⟨plainIn_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_plain registry _ _ _

theorem edgeUnique_plain {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction registry.theory next ctx e₁ e₂ = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact AddsPlain.nil | exact AddsPlain.case (by simp)

theorem solveAction_plain [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals cases h
  · exact nodeActionBranches_plain registry _ _
  · exact actionOriginBranches_plain registry _ _

theorem splitNotBefore_plain {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction registry.theory next ctx i j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact AddsPlain.nil
    | exact AddsPlain.case (by simp)
    | exact AddsPlain.append (AddsPlain.case (by simp)) (AddsPlain.case (by simp))

theorem injectiveEdge_plain [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {j : TimeMetaId}
    (h : checkInjectiveEdgeReduction registry next ctx s k t l j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkInjectiveEdgeReduction at h
  split at h
  · cases h
    refine AddsPlain.append (AddsPlain.append (AddsPlain.append ?_ (AddsPlain.case (by simp)))
      ?_) (AddsPlain.case (by simp)) <;>
      split <;> first | exact AddsPlain.nil | exact AddsPlain.case (by simp)
  · cases h

theorem injectiveMono_plain [RegistryEvidence registry] {i : TimeMetaId} {l : Nat}
    {j : TimeMetaId} {l' p : Nat}
    (h : checkInjectiveMonoReduction registry next ctx i l j l' p = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkInjectiveMonoReduction at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, _, _, _, _, _, _, _, s, t, _, _, _, _, hcase⟩ := injectiveMonoCase_spec hc
    rcases hcase with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · exact AddsPlain.case (by simp [Constraint.eqTerm])
    · exact AddsPlain.case (by simp)
    · exact AddsPlain.case (by simp)
  · cases h

theorem chainStep_plain [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals cases h
  unfold chainStepAtBranches
  refine AddsPlain.append ?_ ?_
  · split
    · exact AddsPlain.case (by simp)
    · exact AddsPlain.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, plainIn_cons.mpr ⟨rfl, plainIn_append.mpr ⟨plainIn_append.mpr
            ⟨plainIn_withExploit _ (plainIn_stepRecord _ _ _) _,
              plainIn_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hlr

theorem chainStepR_plain [RegistryEvidence registry] {unions : List Sig.FunSym} {s : TimeMetaId}
    {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepR registry unions next ctx s k t l = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkChainStepR at h
  repeat' split at h
  all_goals cases h
  intro c hc
  rcases mem_chainStepAtBranchesR hc with ⟨eqs, -, rfl⟩ |
      ⟨lr, -, kd, carrier, found, -, -, -, -, rfl⟩
  · exact AddsPlain.case (by simp) _ (List.mem_singleton_self _)
  · exact ⟨_, rfl, plainIn_cons.mpr ⟨rfl, plainIn_append.mpr ⟨plainIn_append.mpr
      ⟨plainIn_withExploit _ (plainIn_stepRecord _ _ _) _, plainIn_unifiedEquations _ _⟩,
      by simp⟩⟩⟩

theorem irreducibleEq_plain {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  exact AddsPlain.case (by simp)

theorem kuImplicit_plain {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (plainIn_kuImplicitAdded _ _ _ _)

theorem kuUnion_plain {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (plainIn_kuImplicitAdded _ _ _ _)

theorem kuGroup_plain {groups : List (SymbolGroup Sig.toGTermSignature)} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : checkKuGroupReduction registry groups next ctx t j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkKuGroupReduction at h
  repeat' split at h
  all_goals cases h
  exact AddsPlain.case (plainIn_kuImplicitAdded _ _ _ _)

theorem kuUnique_plain {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsPlain.case (by simp)
  · cases h

theorem kdUnique_plain {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsPlain.case (by simp)
  · cases h

theorem kdBeforeKu_plain {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsPlain registry.theory ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  all_goals first
    | exact AddsPlain.case (plainIn_cons.mpr ⟨by simp, plainIn_coerceAtSlot _ _ _ _⟩)
    | exact AddsPlain.case (plainIn_coerceAtSlot _ _ _ _)

end Checkers

/-! ### Free slots and actions under substitutions -/

theorem hasAction_subst : ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId), (φ.subst σ ρ).hasAction = φ.hasAction
  | .tt, _, _ | .ff, _, _ => rfl
  | .atom b a, σ, ρ => by cases a <;> rfl
  | .and l r, σ, ρ | .or l r, σ, ρ => by
      simp only [NNFFormula.subst, NNFFormula.hasAction, hasAction_subst l, hasAction_subst r]
  | .allM _ _ b, σ, ρ | .exM _ _ b, σ, ρ | .allT _ b, σ, ρ | .exT _ b, σ, ρ => by
      simp only [NNFFormula.subst, NNFFormula.hasAction, hasAction_subst b]

theorem hasAction_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).hasAction = φ.hasAction
  | .tt | .ff => rfl
  | .atom b a => by cases a <;> rfl
  | .and l r | .or l r => by
      simp only [NNFFormula.mapVars, NNFFormula.hasAction, hasAction_mapVars f g l,
        hasAction_mapVars f g r]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.mapVars, NNFFormula.hasAction, hasAction_mapVars f g b]

theorem hasAction_substApart (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (φ : NNFFormula Sig) : (φ.substApart σ ρ).hasAction = φ.hasAction := by
  unfold NNFFormula.substApart
  split
  · exact hasAction_subst φ σ ρ
  · rw [hasAction_subst, hasAction_mapVars]

theorem hasAction_canonTEqAll : ∀ φ : NNFFormula Sig, (canonTEqAll φ).hasAction = φ.hasAction
  | .tt | .ff => rfl
  | .atom b a => by
      cases a with
      | tEq i j => simp only [canonTEqAll, canonTEq]; split <;> rfl
      | _ => rfl
  | .and l r | .or l r => by
      simp only [canonTEqAll, NNFFormula.hasAction, hasAction_canonTEqAll l,
        hasAction_canonTEqAll r]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [canonTEqAll, NNFFormula.hasAction, hasAction_canonTEqAll b]

theorem orList_parts : ∀ {L : List (NNFFormula Sig)},
    ((orList L).hasAction = true → ∃ d ∈ L, d.hasAction = true) ∧
      ∀ {y : TimeMetaId}, y ∈ (orList L).freeTimeMetas → ∃ d ∈ L, y ∈ d.freeTimeMetas
  | [] => ⟨fun h => by simp [orList, NNFFormula.hasAction] at h,
      fun h => by simp [orList, NNFFormula.freeTimeMetas] at h⟩
  | [d] => ⟨fun h => ⟨d, List.mem_singleton_self _, h⟩, fun h => ⟨d, List.mem_singleton_self _, h⟩⟩
  | d :: e :: ds => by
      have ih := orList_parts (L := e :: ds)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [orList, NNFFormula.hasAction, Bool.or_eq_true] at h
        rcases h with h | h
        · exact ⟨d, List.mem_cons_self, h⟩
        · obtain ⟨d', hd', h⟩ := ih.1 h
          exact ⟨d', List.mem_cons_of_mem _ hd', h⟩
      · simp only [orList, NNFFormula.freeTimeMetas, List.mem_append] at h
        rcases h with h | h
        · exact ⟨d, List.mem_cons_self, h⟩
        · obtain ⟨d', hd', h⟩ := ih.2 h
          exact ⟨d', List.mem_cons_of_mem _ hd', h⟩

theorem hasAction_of_mem_disjuncts : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    d.hasAction = true → φ.hasAction = true
  | .or l r, d, hd, h => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.hasAction, Bool.or_eq_true]
      exact hd.imp (fun hd => hasAction_of_mem_disjuncts hd h)
        (fun hd => hasAction_of_mem_disjuncts hd h)
  | .tt, d, hd, h | .ff, d, hd, h | .atom _ _, d, hd, h | .and _ _, d, hd, h
  | .allM _ _ _, d, hd, h | .exM _ _ _, d, hd, h | .allT _ _, d, hd, h | .exT _ _, d, hd, h => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

theorem hasAction_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId), (φ.peelAllAux xs is).2.2.hasAction = true → φ.hasAction = true
  | .allM .msg x b, xs, is, h => by
      simp only [NNFFormula.peelAllAux] at h
      exact hasAction_peelAllAux b _ _ h
  | .allT i b, xs, is, h => by
      simp only [NNFFormula.peelAllAux] at h
      exact hasAction_peelAllAux b _ _ h
  | .allM .fresh _ _, _, _, h | .allM .pub _ _, _, _, h | .tt, _, _, h
  | .ff, _, _, h | .atom _ _, _, _, h | .and _ _, _, _, h | .or _ _, _, _, h
  | .exM _ _ _, _, _, h | .exT _ _, _, _, h => by simpa [NNFFormula.peelAllAux] using h

/-- **The residual of an instance**: it has an action only where the universal has, and each of
its free slots is a free slot of the universal or the slot a binder of its prefix is bound to. -/
theorem instantiateE_free {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {c : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n c φ σb ρb = some ψ) :
    (ψ.hasAction = true → φ.hasAction = true) ∧
      ∀ y ∈ ψ.freeTimeMetas, y ∈ φ.freeTimeMetas ∨ ∃ i ∈ φ.peelAll.2.1, y = lookupSlot ρb i := by
  refine ⟨fun ha => ?_, fun y hy => mem_freeTimeMetas_instantiateE registry h hy⟩
  unfold instantiateE at h
  cases h
  obtain ⟨d', hd', ha⟩ := orList_parts.1 ha
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  simp only [Function.comp, hasAction_canonTEqAll, hasAction_substApart] at ha
  exact hasAction_peelAllAux φ [] [] (hasAction_of_mem_disjuncts (List.mem_filter.mp hd).1 ha)

/-! ### The openings and the instances -/

/-- **A slot that a present formula guards, with equalities to covered slots, is covered.** -/
theorem Covered.of_present {ctx : Ctx Sig} {ψ : NNFFormula Sig} (hp : Present ctx ψ) :
    ∀ {s : TimeMetaId}, Guards (Covered ctx) ψ s → Covered ctx s := by
  induction hp with
  | mem hm => exact fun hg => Covered.of_guards hm hg
  | and _ _ ihl ihr =>
      intro s hg
      cases hg with
      | andL h => exact ihl h
      | andR h => exact ihr h
      | ff _ hf =>
          cases hf with
          | andL hf => exact ihl (.ff _ hf)
          | andR hf => exact ihr (.ff _ hf)

/-- The atoms of a conjunction of atoms are parts of it: their free slots are its, and so are
their actions. -/
theorem atom_part_of_conjSignedAtoms : ∀ {body : NNFFormula Sig}
    {atoms : List (Bool × FormulaAtom Sig)}, conjSignedAtoms body = some atoms →
    ∀ sa ∈ atoms, (∀ y ∈ (NNFFormula.atom sa.1 sa.2).freeTimeMetas, y ∈ body.freeTimeMetas) ∧
      ((NNFFormula.atom sa.1 sa.2).hasAction = true → body.hasAction = true)
  | .atom b a, atoms, h, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      rw [List.mem_singleton.mp hsa]
      exact ⟨fun _ h => h, id⟩
  | .and l r, atoms, h, sa, hsa => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp only [Option.some.injEq] at h
        subst h
        rcases List.mem_append.mp hsa with hsa | hsa
        · obtain ⟨h1, h2⟩ := atom_part_of_conjSignedAtoms hl sa hsa
          exact ⟨fun y hy => by simp [NNFFormula.freeTimeMetas, h1 y hy],
            fun ha => by simp [NNFFormula.hasAction, h2 ha]⟩
        · obtain ⟨h1, h2⟩ := atom_part_of_conjSignedAtoms hr sa hsa
          exact ⟨fun y hy => by simp [NNFFormula.freeTimeMetas, h1 y hy],
            fun ha => by simp [NNFFormula.hasAction, h2 ha]⟩
      · cases h
  | .tt, _, h, _, _ | .ff, _, h, _, _ | .or _ _, _, h, _, _ | .allM _ _ _, _, h, _, _
  | .exM _ _ _, _, h, _, _ | .allT _ _, _, h, _, _ | .exT _ _, _, h, _, _ => by
      simp [conjSignedAtoms] at h

section Checkers

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem decomposeFormula_covered (hs : registry.theory.constructorStructural = true)
    (hctx : SlotsCovered ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula registry.theory next ctx φ = some cases) : CasesCovered cases := by
  unfold checkDecomposeFormula at h
  simp only [Supply.case_of_structural hs] at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    have part : ∀ ψ, (ψ.hasAction = true → φ.hasAction = true) →
        (∀ y ∈ ψ.freeTimeMetas, y ∈ φ.freeTimeMetas) → ∀ X, Constraint.formula ψ ∈ X →
        ψ.hasAction = true → ∀ s ∈ ψ.freeTimeMetas, Covered (X ++ ctx) s :=
      fun ψ ha hf X _ hψ s hs => (hctx φ hφ (ha hψ) s (hf s hs)).append
    split at h
    · rename_i l r
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      refine hctx.append fun ψ hψ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Constraint.formula.injEq] at hψ
      rcases hψ with rfl | rfl
      · exact part _ (fun h => by simp [NNFFormula.hasAction, h])
          (fun y hy => by simp [NNFFormula.freeTimeMetas, hy]) _ (by simp)
      · exact part _ (fun h => by simp [NNFFormula.hasAction, h])
          (fun y hy => by simp [NNFFormula.freeTimeMetas, hy]) _ (by simp)
    · rename_i l r
      cases h
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine hctx.append fun ψ hψ => ?_
        simp only [List.mem_singleton, Constraint.formula.injEq] at hψ
        subst hψ
        exact part _ (fun h => by simp [NNFFormula.hasAction, h])
          (fun y hy => by simp [NNFFormula.freeTimeMetas, hy]) _ (by simp)
      · refine hctx.append fun ψ hψ => ?_
        simp only [List.mem_singleton, Constraint.formula.injEq] at hψ
        subst hψ
        exact part _ (fun h => by simp [NNFFormula.hasAction, h])
          (fun y hy => by simp [NNFFormula.freeTimeMetas, hy]) _ (by simp)
    · cases h
  · cases h

theorem openExistsMsg_covered (hs : registry.theory.constructorStructural = true)
    (hctx : SlotsCovered ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg registry.theory next ctx φ = some cases) : CasesCovered cases := by
  unfold checkOpenExistsMsg at h
  simp only [Supply.case_of_structural hs] at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    cases φ with
    | exM srt x body =>
        dsimp only at h
        split at h
        · cases h
          intro c hc
          rw [List.mem_singleton.mp hc]
          refine hctx.append fun ψ hψ ha s hs => ?_
          rcases List.mem_cons.mp hψ with hψ | hψ
          · simp only [Constraint.formula.injEq] at hψ
            subst hψ
            rw [hasAction_subst] at ha
            obtain ⟨a, haf, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst body _ _ hs
            exact (hctx _ hφ ha a haf).append
          · unfold sortConditions at hψ
            split at hψ <;> simp at hψ
        · cases h
    | _ => simp at h
  · cases h

/-- **The opening of a time existential keeps the invariant**: its instance's free slots are the
existential's and the fresh slot, which the body guards (`Guards.of_posTimeGuards`), the
existential being one the witness evaluator decides. -/
theorem openExistsFormula_covered (hs : registry.theory.constructorStructural = true)
    (hctx : SlotsCovered ctx) (hdec : DecidedIn registry.theory true ctx)
    {φ : NNFFormula Sig} (h : checkOpenExistsFormula registry.theory next ctx φ = some cases) :
    CasesCovered cases := by
  unfold checkOpenExistsFormula at h
  simp only [openExistsGeneral, Supply.case_of_structural hs] at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    cases φ with
    | exT j body =>
      dsimp only at h
      -- what both cases add: instances of parts of the body at the fresh slot
      have key : ∀ (X : Ctx Sig), Present (X ++ ctx)
          (body.subst (fun y => .metaVar y) (fun i => if i = j then ⟨next.slot⟩ else i)) →
          body.captureFree (fun y => .metaVar y) (fun i => if i = j then ⟨next.slot⟩ else i) =
            true →
          (∀ ψ, Constraint.formula ψ ∈ X → ∃ χ : NNFFormula Sig, ψ = χ.subst (fun y => .metaVar y)
            (fun i => if i = j then ⟨next.slot⟩ else i) ∧
            (∀ y ∈ χ.freeTimeMetas, y ∈ body.freeTimeMetas) ∧
            (χ.hasAction = true → body.hasAction = true)) →
          SlotsCovered (X ++ ctx) := by
        intro X hpres hcf hX
        refine hctx.append fun ψ hψ ha s hs => ?_
        obtain ⟨χ, rfl, hχf, hχa⟩ := hX ψ hψ
        rw [hasAction_subst] at ha
        have hbody := hχa ha
        have hexT : (NNFFormula.exT j body).hasAction = true := hbody
        have hfree : ∀ a ∈ body.freeTimeMetas, a ≠ j → Covered (X ++ ctx) a := fun a ha haj =>
          (hctx _ hφ hexT a (by simp [NNFFormula.freeTimeMetas, ha, haj])).append
        obtain ⟨a, haf, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst χ _ _ hs
        by_cases haj : a = j
        · -- the fresh slot: the body guards it
          subst haj
          simp only [ite_true]
          have hd := hdec _ hφ
          simp only [Constraint.decOK, Witness.adjacentSlots?, Option.isSome_none, Bool.and_false,
            Bool.or_false, decidesB, Bool.and_eq_true] at hd
          have hg := (Guards.of_posTimeGuards registry.theory body a [] hd.2 hd.1).subst hcf
          simp only [ite_true] at hg
          refine Covered.of_present hpres (hg.mono fun b ⟨c, ⟨_, hca⟩, hcf', hcb⟩ => ?_)
          simp only [hca, ite_false] at hcb
          subst hcb
          exact hfree c hcf' hca
        · simp only [haj, ite_false]
          exact hfree a (hχf a haf) haj
      cases hca : conjSignedAtoms body with
      | some atoms =>
          simp only [hca, Option.some.injEq] at h
          subst h
          intro c hc
          rw [List.mem_singleton.mp hc]
          refine key _ (present_of_conjSignedAtoms hca fun sa hsa =>
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨sa, hsa, rfl⟩)))
            (captureFree_of_conjSignedAtoms hca _ _) fun ψ hψ => ?_
          rcases List.mem_append.mp hψ with hψ | hψ
          swap
          · simp at hψ
          obtain ⟨sa, hsa, hψ⟩ := List.mem_map.mp hψ
          simp only [Constraint.formula.injEq] at hψ
          subst hψ
          obtain ⟨h1, h2⟩ := atom_part_of_conjSignedAtoms hca sa hsa
          exact ⟨.atom sa.1 sa.2, by simp [NNFFormula.subst, FormulaAtom.subst_renameSlot], h1, h2⟩
      | none =>
          simp only [hca] at h
          split at h
          · rename_i hcf
            cases h
            intro c hc
            rw [List.mem_singleton.mp hc]
            refine key _ (.mem (List.mem_append_left _ List.mem_cons_self)) hcf fun ψ hψ => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false,
              Constraint.formula.injEq, reduceCtorEq] at hψ
            exact ⟨body, hψ, fun _ h => h, id⟩
          · cases h
    | _ => simp at h
  · cases h

/-- A formula in normal form has the formula's free slots. -/
theorem _root_.Tamalean.Engine.NNFFormula.freeTimeMetas_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId),
      (φ.toNormal T bound).freeTimeMetas = φ.freeTimeMetas
  | .tt, _ | .ff, _ => rfl
  | .atom b a, bound => by
      cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> rfl
  | .and l r, bound | .or l r, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTimeMetas, l.freeTimeMetas_toNormal T bound,
        r.freeTimeMetas_toNormal T bound]
  | .allM _ x f, bound | .exM _ x f, bound => f.freeTimeMetas_toNormal T (x :: bound)
  | .allT _ f, bound | .exT _ f, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTimeMetas, f.freeTimeMetas_toNormal T bound]

/-- A formula constraint in normal form is a formula with the formula's actions and free slots. -/
theorem formula_toNormal_slots (T : GTheory Sig) (φ : NNFFormula Sig) :
    ∃ ψ, (Constraint.formula φ).toNormal T = .formula ψ ∧ ψ.hasAction = φ.hasAction ∧
      ψ.freeTimeMetas = φ.freeTimeMetas := by
  unfold Constraint.toNormal
  split
  · exact ⟨φ, rfl, rfl, rfl⟩
  · exact ⟨φ.toNormal T [], rfl, φ.hasAction_toNormal T [], φ.freeTimeMetas_toNormal T []⟩

/-- **An instance the search takes keeps the invariant**: the residual's free slots are the
universal's, and the slots its binders are bound to, slots of observations or the universal's
free slots (`instanceObs_of_binds`). -/
theorem instantiate_covered (hctx : SlotsCovered ctx) {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (hi : InstanceBinds ctx φ ρ)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) : CasesCovered cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφ := List.contains_iff_mem.mp hφ
    dsimp only at h
    split at h
    · cases h; exact nofun
    · rename_i ψ _ hψ
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      refine hctx.append fun ψ' hψ' ha s hs => ?_
      obtain ⟨ψn, hn, hna, hnf⟩ := formula_toNormal_slots registry.theory ψ
      simp only [List.map_cons, List.map_nil, hn, List.mem_singleton,
        Constraint.formula.injEq] at hψ'
      subst hψ'
      rw [hna] at ha
      rw [hnf] at hs
      obtain ⟨hact, hfree⟩ := instantiateE_free hψ
      rcases hfree s hs with hs | ⟨i, hi', rfl⟩
      · exact (hctx _ hφ (hact ha) s hs).append
      · rcases instanceObs_of_binds hi i hi' with ⟨A, hA⟩ | hs
        · exact (Anchored.observed (List.mem_append_right _ (observed_of_mem_expand hA))).covered
        · exact (hctx _ hφ (hact ha) _ hs).append
    · cases h
  · cases h

end Checkers

/-! ### The substitution -/

/-- **A map of the constraints that keeps every slot keeps the invariant**: it keeps every
equality of slots and makes none, keeps every node and observed action at its slot, and maps
every formula to one with the same guards, actions and no new free slot. -/
theorem SlotsCovered.map {ctx : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    (hctx : SlotsCovered ctx)
    (hcls : ∀ a b, f (.formula (.atom true (.tEq a b))) = .formula (.atom true (.tEq a b)))
    (hcls' : ∀ c a b, f c = .formula (.atom true (.tEq a b)) → c = .formula (.atom true (.tEq a b)))
    (hnode : ∀ t N, ∃ N', f (.node t N) = .node t N')
    (hobs : ∀ B t, ∃ B', f (Constraint.observed B t) = Constraint.observed B' t)
    (hfor : ∀ ψ, ∃ ψ', f (.formula ψ) = .formula ψ' ∧ (∀ ok s, Guards ok ψ s → Guards ok ψ' s) ∧
      ψ'.hasAction = ψ.hasAction ∧ ∀ y ∈ ψ'.freeTimeMetas, y ∈ ψ.freeTimeMetas)
    (hnf : ∀ c, (∀ ψ, c ≠ .formula ψ) → ∀ ψ', f c ≠ .formula ψ') :
    SlotsCovered (ctx.map f) := by
  have hsame : ∀ a b, sameSlot (ctx.map f) a b = sameSlot ctx a b := by
    intro a b
    simp only [sameSlot, slotClasses_eq_foldl, slotClasses_map hcls hcls']
  have hcov : ∀ n s, CoveredN ctx n s → CoveredN (ctx.map f) n s := by
    intro n
    induction n with
    | zero =>
        intro s h
        rcases h with ⟨t, N, hN, hts⟩ | ⟨B, t, hB, hts⟩
        · obtain ⟨N', hN'⟩ := hnode t N
          exact .inl ⟨t, N', hN' ▸ List.mem_map_of_mem hN, (hsame t s).trans hts⟩
        · obtain ⟨B', hB'⟩ := hobs B t
          exact .inr ⟨B', t, hB' ▸ List.mem_map_of_mem hB, (hsame t s).trans hts⟩
    | succ n ih =>
        intro s h
        rcases h with h | ⟨ψ, hψ, hg⟩
        · exact .inl (ih s h)
        · obtain ⟨ψ', hψ', hgg, -, -⟩ := hfor ψ
          exact .inr ⟨ψ', hψ' ▸ List.mem_map_of_mem hψ, (hgg _ s hg).mono fun b hb => ih b hb⟩
  intro φ' hφ' ha s hs
  obtain ⟨c, hc, hcφ⟩ := List.mem_map.mp hφ'
  cases c with
  | formula ψ =>
      obtain ⟨ψ', hψ', -, hact, hfree⟩ := hfor ψ
      rw [hψ'] at hcφ
      simp only [Constraint.formula.injEq] at hcφ
      subst hcφ
      obtain ⟨n, hn⟩ := hctx ψ hc (hact ▸ ha) s (hfree s hs)
      exact ⟨n, hcov n s hn⟩
  | _ => exact absurd hcφ (hnf _ (fun _ h => by cases h) _)

/-- A substitution keeps every slot of a formula, and maps none to an equality of slots. -/
theorem eq_tEq_of_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern} {a b : TimeMetaId}
    (h : φ.subst σ id = .atom true (.tEq a b)) : φ = .atom true (.tEq a b) := by
  cases φ with
  | atom b' a' => cases a' <;> simp_all [NNFFormula.subst, FormulaAtom.subst]
  | _ => simp [NNFFormula.subst] at h

theorem Guards.subst_id {ok : TimeMetaId → Prop} {φ : NNFFormula Sig} {s : TimeMetaId}
    (h : Guards ok φ s) {σ : TermMetaId → Sig.GTermPattern} (hc : φ.captureFree σ id = true) :
    Guards ok (φ.subst σ id) s :=
  (h.subst hc).mono fun _ ⟨_, ha, _, hab⟩ => hab ▸ ha

/-- Constraints that are no equality of slots leave the classes as they are. -/
theorem foldl_classStep_filter {p : Constraint Sig → Bool} :
    ∀ (L : Ctx Sig), (∀ c ∈ L, p c = false → ∀ a b, c ≠ .formula (.atom true (.tEq a b))) →
      ∀ cls : List (Nat × Nat), (L.filter p).foldl classStep cls = L.foldl classStep cls
  | [], _, _ => rfl
  | c :: L, h, cls => by
      have ih := foldl_classStep_filter L fun d hd => h d (List.mem_cons_of_mem _ hd)
      cases hc : p c
      · rw [List.filter_cons_of_neg (by simp [hc]), List.foldl_cons,
          classStep_of_not_tEq (h c List.mem_cons_self hc), ih]
      · rw [List.filter_cons_of_pos hc, List.foldl_cons, List.foldl_cons, ih]

/-- **Dropping equations of terms keeps the invariant**: no slot equality goes, so the classes
stay; a node and an observed action stay; and no equation of terms guards a slot. -/
theorem SlotsCovered.filter_mEq {ctx : Ctx Sig} (hctx : SlotsCovered ctx)
    {p : Constraint Sig → Bool}
    (hp : ∀ c ∈ ctx, p c = false → ∃ a b, c = .formula (.atom true (.mEq a b))) :
    SlotsCovered (ctx.filter p) := by
  have hsame : ∀ a b, sameSlot (ctx.filter p) a b = sameSlot ctx a b := by
    intro a b
    simp only [sameSlot, slotClasses_eq_foldl]
    rw [foldl_classStep_filter ctx (fun c hc hpc a b he => by
      obtain ⟨_, _, rfl⟩ := hp c hc hpc
      cases he)]
  have hkeep : ∀ c ∈ ctx, (∀ a b, c ≠ .formula (.atom true (.mEq a b))) → c ∈ ctx.filter p :=
    fun c hc hne => List.mem_filter.mpr ⟨hc, by
      cases hpc : p c
      · obtain ⟨a, b, rfl⟩ := hp c hc hpc
        exact absurd rfl (hne a b)
      · rfl⟩
  have hcov : ∀ n s, CoveredN ctx n s → CoveredN (ctx.filter p) n s := by
    intro n
    induction n with
    | zero =>
        intro s h
        rcases h with ⟨t, N, hN, hts⟩ | ⟨B, t, hB, hts⟩
        · exact .inl ⟨t, N, ⟨hkeep _ hN fun _ _ h => by simp at h,
            (hsame t s).trans hts⟩⟩
        · exact .inr ⟨B, t, ⟨hkeep _ hB fun _ _ h => by
            simp [Constraint.observed] at h, (hsame t s).trans hts⟩⟩
    | succ n ih =>
        intro s h
        rcases h with h | ⟨ψ, hψ, hg⟩
        · exact .inl (ih s h)
        · refine .inr ⟨ψ, hkeep _ hψ fun a b he => ?_, hg.mono fun b hb => ih b hb⟩
          simp only [Constraint.formula.injEq] at he
          subst he
          cases hg with
          | ff _ hf => cases hf
  intro φ hφ ha s hs
  obtain ⟨n, hn⟩ := hctx φ (List.mem_filter.mp hφ).1 ha s hs
  exact ⟨n, hcov n s hn⟩

/-- **Dropping a definition keeps the invariant** (`SlotsCovered.filter_mEq`). -/
theorem SlotsCovered.dropDefinition {C : Ctx Sig} (h : SlotsCovered C) (x : TermMetaId)
    (t : Sig.GTermPattern) : SlotsCovered (dropDefinition x t C) := by
  rcases dropDefinition_cases x t C with he | ⟨he, -⟩
  · rwa [he]
  · rw [he]
    refine h.filter_mEq fun c _ hc => ?_
    simp only [Bool.not_eq_false', isSubstEquation, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

theorem substitute_covered {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat} {next : Supply}
    {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)} (hctx : SlotsCovered ctx)
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hs : registry.theory.constructorStructural = true)
    (h : checkSubstituteReduction registry next ctx x t pos = some cases) : CasesCovered cases := by
  have hsf : ∀ ψ, substFormula x t ψ = ψ ∨
      (substFormula x t ψ = ψ.subst (substAt x t) id ∧ ψ.captureFree (substAt x t) id = true) := by
    intro ψ
    unfold substFormula
    split
    · exact .inl rfl
    · split
      · exact .inr ⟨rfl, ‹_›⟩
      · exact .inl rfl
  have hY : SlotsCovered (ctx.map (Constraint.substitute registry.theory x t)) := by
    refine hctx.map (fun a b => ?_) (fun c a b hc => ?_) (fun s N => ⟨_, rfl⟩) (fun B s => ?_)
      (fun ψ => ?_) (fun c hc ψ' => ?_)
    · simp [Constraint.substitute, substFormula, definesAt, NNFFormula.captureFree,
        NNFFormula.subst, FormulaAtom.subst]
    · cases c with
      | formula ψ =>
          simp only [Constraint.substitute, Constraint.formula.injEq] at hc ⊢
          rcases hsf ψ with h' | ⟨h', -⟩ <;> rw [h'] at hc
          · exact hc
          · exact eq_tEq_of_subst hc
      | irreducible p | irreducibleAC p =>
          simp only [Constraint.substitute] at hc; split at hc <;> cases hc
      | _ => simp [Constraint.substitute] at hc
    · refine ⟨B.subst (substAt x t), ?_⟩
      simp [Constraint.substitute, Constraint.observed, substFormula, definesAt,
        NNFFormula.captureFree, NNFFormula.subst, FormulaAtom.subst]
    · refine ⟨substFormula x t ψ, rfl, ?_⟩
      rcases hsf ψ with h' | ⟨h', hc⟩ <;> rw [h']
      · exact ⟨fun _ _ h => h, rfl, fun _ h => h⟩
      · exact ⟨fun _ _ h => h.subst_id hc, hasAction_subst _ _ _, fun y hy => by
          obtain ⟨a, ha, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst ψ _ _ hy; exact ha⟩
    · cases c with
      | formula ψ => exact absurd rfl (hc ψ)
      | irreducible p | irreducibleAC p =>
          simp only [Constraint.substitute]; split <;> exact nofun
      | _ => simp [Constraint.substitute]
  have hmap : ctx.map (Constraint.substituteNormal registry.theory x t) =
      ctx.map (Constraint.substitute registry.theory x t) :=
    List.map_congr_left fun c _ => Constraint.substituteNormal_of_structural hs x t c
  rcases checkSubstituteReduction_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · intro c hc
    rw [List.mem_singleton.mp hc]
    refine SlotsCovered.dropDefinition ?_ x t
    rw [hmap]
    exact hY
  · intro c hc
    rw [List.mem_singleton.mp hc]
    refine SlotsCovered.dropDefinition ?_ x t
    rw [Supply.case_of_structural hs]
    dsimp only
    rw [hmap]
    exact hY.append_plain (by simp)

/-! ### A slot renamed -/

/-- **The renaming of a slot keeps the invariant**, before the drop of the equation
(`SlotsCovered.dropSlotEquation`): the renamed context keeps the equation of `s` and `t`, so
each slot is of one class with its renaming, every class of the context is one of the case
(`sameSlot_of_tEqs`), a node or an observation is at its slot renamed, and a formula renamed guards
the renamings of the slots it guarded (`Guards.subst`), each covered where the slot was. -/
theorem SlotsCovered.substituteSlot {ctx : Ctx Sig} {s t : TimeMetaId} (hctx : SlotsCovered ctx)
    (he : ctx.any (isSlotEquation s t) = true) : SlotsCovered (substituteSlotCtx s t ctx) := by
  have hmem : ∀ x, x ∈ substituteSlotCtx s t ctx ↔ x ∈ ctx.map (slotMap s t) :=
    fun _ => mem_substituteSlotCtx_iff
  obtain ⟨e, he', hee⟩ := List.any_eq_true.mp he
  have heC : e ∈ substituteSlotCtx s t ctx := eq_mem_substituteSlotCtx he' hee
  -- the equation makes `s` and `t` one class, and covers each where the other is
  have hst : sameSlot (substituteSlotCtx s t ctx) s t = true ∧
      (Covered (substituteSlotCtx s t ctx) s ↔ Covered (substituteSlotCtx s t ctx) t) := by
    simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at hee
    rcases hee with rfl | rfl
    · exact ⟨sameSlot_of_tEq heC, fun h => Covered.of_guards heC (.eqR h),
        fun h => Covered.of_guards heC (.eqL h)⟩
    · exact ⟨sameSlot_symm (sameSlot_of_tEq heC), fun h => Covered.of_guards heC (.eqL h),
        fun h => Covered.of_guards heC (.eqR h)⟩
  have hρ : ∀ u, sameSlot (substituteSlotCtx s t ctx) (slotTo s t u) u = true := fun u => by
    by_cases hu : u = t
    · subst hu; rw [slotTo_self]; exact hst.1
    · rw [slotTo_of_ne hu]; exact sameSlot_refl _ _
  have hcovρ : ∀ u, Covered (substituteSlotCtx s t ctx) (slotTo s t u) ↔
      Covered (substituteSlotCtx s t ctx) u := fun u => by
    by_cases hu : u = t
    · subst hu; rw [slotTo_self]; exact hst.2
    · rw [slotTo_of_ne hu]
  -- every class of the context is one of the case
  have hsame : ∀ a b, sameSlot ctx a b = true → sameSlot (substituteSlotCtx s t ctx) a b = true :=
    fun _ _ => sameSlot_of_tEqs fun a b hab => by
      have hm := (hmem _).mpr (List.mem_map_of_mem (f := slotMap s t) hab)
      rcases slotMap_tEq (Sig := Sig) s t true a b with h' | h' <;> rw [h'] at hm
      · exact sameSlot_of_tEq hm
      · exact sameSlot_trans (sameSlot_symm (hρ a)) (sameSlot_trans (sameSlot_of_tEq hm) (hρ b))
  have hanch : ∀ u, Anchored ctx u → Anchored (substituteSlotCtx s t ctx) u := by
    rintro u (⟨v, N, hN, hvu⟩ | ⟨B, v, hB, hvu⟩)
    · exact .inl ⟨slotTo s t v, N, (hmem _).mpr (List.mem_map.mpr ⟨_, hN, slotMap_node s t v N⟩),
        sameSlot_trans (hρ v) (hsame v u hvu)⟩
    · exact .inr ⟨B, slotTo s t v,
        (hmem _).mpr (List.mem_map.mpr ⟨_, hB, slotMap_observed s t B v⟩),
        sameSlot_trans (hρ v) (hsame v u hvu)⟩
  have hcov : ∀ n u, CoveredN ctx n u → Covered (substituteSlotCtx s t ctx) u := by
    intro n
    induction n with
    | zero => intro u h; exact (hanch u h).covered
    | succ n ih =>
        rintro u (h | ⟨ψ, hψ, hg⟩)
        · exact ih u h
        · have hg' : Guards (Covered (substituteSlotCtx s t ctx)) ψ u := hg.mono fun b hb => ih b hb
          have hm := (hmem _).mpr (List.mem_map_of_mem (f := slotMap s t) hψ)
          rcases slotMap_formula_cases s t ψ with h' | ⟨hcf, h'⟩ <;> rw [h'] at hm
          · exact Covered.of_guards hm hg'
          · refine (hcovρ u).mp (Covered.of_guards hm ((hg'.subst hcf).mono ?_))
            rintro _ ⟨a, ha, -, rfl⟩
            exact (hcovρ a).mpr ha
  intro φ' hφ' ha u hu
  obtain ⟨c, hc, hcφ⟩ := List.mem_map.mp ((hmem _).mp hφ')
  obtain ⟨φ, rfl⟩ := slotMap_eq_formula hcφ
  rcases slotMap_formula_cases s t φ with h' | ⟨-, h'⟩ <;> rw [h'] at hcφ <;>
    simp only [Constraint.formula.injEq] at hcφ <;> subst hcφ
  · obtain ⟨n, hn⟩ := hctx φ hc ha u hu
    exact hcov n u hn
  · obtain ⟨a, haφ, rfl⟩ := NNFFormula.mem_freeTimeMetas_subst φ _ _ hu
    obtain ⟨n, hn⟩ := hctx φ hc (by rwa [hasAction_subst] at ha) a haφ
    exact (hcovρ a).mpr (hcov n a hn)

/-- **Dropping the equation of two slots where no other constraint names the renamed one keeps the
invariant**: the classes of the context, with `t` renamed to `s`, are classes of what is left,
since the equation goes to `#s = #s` and every other equality of slots stays and names no `t`
(`sameSlot_of_tEqs_map`); a node or an observed action stays, at a slot other than `t`; a formula
that stays names no `t`, and guards with the slots it names; and the equation itself guards `s`
with `t` or `t` with `s`, which the renaming makes one slot.  So a slot covered in the context is
covered in what is left once renamed, and a slot of a formula that is left is no `t`. -/
theorem SlotsCovered.dropSlotEquation {C : Ctx Sig} {s t : TimeMetaId} (h : SlotsCovered C) :
    SlotsCovered (dropSlotEquation s t C) := by
  rcases dropSlotEquation_cases s t C with he | ⟨he, hrest⟩
  · rwa [he]
  rw [he]
  have hnot : ∀ c ∈ C, isSlotEquation s t c = false → ∀ u ∈ c.timeMetas, u ≠ t :=
    fun c hc hne u hu hut => by
      have := hrest c hc hne
      rw [Constraint.mentionsSlot, List.contains_iff_mem.mpr (hut ▸ hu)] at this
      cases this
  have hD : ∀ c ∈ C, isSlotEquation s t c = false → c ∈ C.filter fun c => !isSlotEquation s t c :=
    fun c hc hne => List.mem_filter.mpr ⟨hc, by simp [hne]⟩
  -- the classes of `C`, with `t` renamed to `s`, are classes of what is left
  have hsame : ∀ a b, sameSlot C a b = true →
      sameSlot (C.filter fun c => !isSlotEquation s t c) (slotTo s t a) (slotTo s t b) = true :=
    fun _ _ => sameSlot_of_tEqs_map fun a b hab => by
      cases hse : isSlotEquation s t (.formula (.atom true (.tEq a b)))
      · have ha := hnot _ hab hse a (by
          simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
            TraceFormula.timeMetas, FormulaAtom.toTrace])
        have hb := hnot _ hab hse b (by
          simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
            TraceFormula.timeMetas, FormulaAtom.toTrace])
        rw [slotTo_of_ne ha, slotTo_of_ne hb]
        exact sameSlot_of_tEq (hD _ hab hse)
      · simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq, Constraint.formula.injEq,
          NNFFormula.atom.injEq, FormulaAtom.tEq.injEq, true_and] at hse
        rcases hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [slotTo_left, slotTo_self]; exact sameSlot_refl _ _
        · rw [slotTo_left, slotTo_self]; exact sameSlot_refl _ _
  have hanch : ∀ u, Anchored C u →
      Anchored (C.filter fun c => !isSlotEquation s t c) (slotTo s t u) := by
    rintro u (⟨v, N, hN, hvu⟩ | ⟨B, v, hB, hvu⟩)
    · have hne : isSlotEquation s t (Constraint.node v N) = false := by simp [isSlotEquation]
      have hv := hnot _ hN hne v (by simp [Constraint.timeMetas])
      have := hsame v u hvu
      rw [slotTo_of_ne hv] at this
      exact .inl ⟨v, N, hD _ hN hne, this⟩
    · have hne : isSlotEquation s t (Constraint.observed B v) = false := by
        simp [isSlotEquation, Constraint.observed]
      have hv := hnot _ hB hne v (by
        simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
          TraceFormula.timeMetas, FormulaAtom.toTrace])
      have := hsame v u hvu
      rw [slotTo_of_ne hv] at this
      exact .inr ⟨B, v, hD _ hB hne, this⟩
  have hcov : ∀ n u, CoveredN C n u →
      Covered (C.filter fun c => !isSlotEquation s t c) (slotTo s t u) := by
    intro n
    induction n with
    | zero => intro u h; exact (hanch u h).covered
    | succ n ih =>
        rintro u (h | ⟨ψ, hψ, hg⟩)
        · exact ih u h
        · cases hse : isSlotEquation s t (.formula ψ)
          · -- the formula stays, and names no `t`
            have hψD := hD _ hψ hse
            have hnt : ∀ b ∈ ψ.timeMetas, b ≠ t := fun b hb =>
              hnot _ hψ hse b (by simpa [Constraint.timeMetas] using hb)
            rcases hg.free_or_ff with hu | hff
            · rw [slotTo_of_ne (hnt u (NNFFormula.mem_timeMetas_of_free ψ hu))]
              refine Covered.of_guards hψD (hg.mono_mem fun b hb hok => ?_)
              have := ih b hok
              rwa [slotTo_of_ne (hnt b hb)] at this
            · exact Covered.of_guards hψD (.ff _ hff)
          · -- the equation guards `s` with `t`, or `t` with `s`, which the renaming makes one
            simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq,
              Constraint.formula.injEq] at hse
            have hst : slotTo s t s = slotTo s t t := by rw [slotTo_left, slotTo_self]
            rcases hse with rfl | rfl
            · cases hg with
              | eqL hb => rw [hst]; exact ih _ hb
              | eqR hb => rw [← hst]; exact ih _ hb
              | ff _ hf => cases hf
            · cases hg with
              | eqL hb => rw [← hst]; exact ih _ hb
              | eqR hb => rw [hst]; exact ih _ hb
              | ff _ hf => cases hf
  intro φ hφ ha u hu
  have hφC := (List.mem_filter.mp hφ).1
  have hse : isSlotEquation s t (.formula φ) = false := by simpa using (List.mem_filter.mp hφ).2
  obtain ⟨n, hn⟩ := h φ hφC ha u hu
  have := hcov n u hn
  rwa [slotTo_of_ne (hnot _ hφC hse u (by
    simpa [Constraint.timeMetas] using NNFFormula.mem_timeMetas_of_free φ hu))] at this

theorem substituteSlot_covered {s t : TimeMetaId} {next : Supply} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : SlotsCovered ctx)
    (h : checkSubstituteSlotReduction next ctx s t = some cases) : CasesCovered cases := by
  obtain ⟨he, rfl⟩ := checkSubstituteSlotReduction_cases h
  intro c hc
  rw [List.mem_singleton.mp hc]
  exact SlotsCovered.dropSlotEquation (hctx.substituteSlot he)

/-! ### Every reduction the search takes -/

/-- **Every case of a reduction keeps the invariant**, over a carrier without a group or a table
of variants, from a context whose formulas the witness evaluator decides, where an instance binds
what the search's do (`InstanceOK`). -/
theorem checkReductionFromR_covered (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (hs : registry.theory.constructorStructural = true)
    (hg : registry.theory.groups = []) (hv : registry.theory.variants = [])
    (D : CriteriaData Sig)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : SlotsCovered ctx) (hdec : DecidedIn registry.theory true ctx) (hi : InstanceOK ctx r)
    (h : checkReductionFromR registry D next ctx r = some cases) : CasesCovered cases := by
  have from_ : ∀ {r : Reduction Sig}, InstanceOK ctx r →
      checkReductionFrom registry next ctx r = some cases → CasesCovered cases := by
    intro r hi h
    cases r with
    | substitute x t pos => exact substitute_covered hctx registry hs h
    | substituteSlot s t => exact substituteSlot_covered hctx h
    | solveFor l r x t =>
        have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
        simp [checkSolveForReduction, hg] at h'
    | splitGroupAtoms l r u v =>
        have h' : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases := h
        simp [checkSplitGroupAtomsReduction, groupAtomsOf, hg] at h'
    | nameTerm c =>
        have h' : checkNameTermReduction registry next ctx c = some cases := h
        rw [nameTerm_eq_none registry hg] at h'
        cases h'
    | changeVar x f s =>
        have h' : checkChangeVarReduction registry next ctx x f s = some cases := h
        rw [changeVar_eq_none registry hg] at h'
        cases h'
    | root l r a b g =>
        have h' : checkRootReduction registry next ctx l r a b g = some cases := h
        rw [root_eq_none registry hg] at h'
        cases h'
    | defVariants x t =>
        have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
        rw [defVariants_eq_none registry hv] at h'
        cases h'
    | sortVariants c =>
        have h' : checkSortVariantsReduction registry next ctx c = some cases := h
        rw [sortVariants_eq_none registry hv] at h'
        cases h'
    | variants l r =>
        have h' : checkVariantsReduction registry next ctx l r = some cases := h
        rw [variants_eq_none registry hv] at h'
        cases h'
    | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
    | constructionNormal _ => cases h
    | freshUnique n => exact (freshUnique_plain registry h).cases hctx
    | openExistsAction φ => exact (openExistsAction_plain registry h).cases hctx
    | decomposeFormula φ => exact decomposeFormula_covered registry hs hctx h
    | rewriteObserved A src dst => exact (rewriteObserved_plain registry h).cases hctx
    | decomposeTermEq l r => exact (decomposeTermEq_plain registry h).cases hctx
    | openExistsFormula φ => exact openExistsFormula_covered registry hs hctx hdec h
    | chainUnique A n chain off => exact (chainUnique_plain registry h).cases hctx
    | splitEq a b => exact (splitEq_plain registry h).cases hctx
    | consumerCollide n chain off => exact (consumerCollide_plain registry h).cases hctx
    | splitAtoms l r => exact (splitAtoms_plain registry h).cases hctx
    | instantiate φ σ ρ => exact instantiate_covered registry hctx hi h
    | openExistsMsg φ => exact openExistsMsg_covered registry hs hctx h
    | splitNotBefore i j => exact (splitNotBefore_plain registry h).cases hctx
    | injectiveEdge s k t l j => exact (injectiveEdge_plain registry h).cases hctx
    | injectiveMono i l j l' p => exact (injectiveMono_plain registry h).cases hctx
    | nodeEq s t => exact (nodeEq_plain registry h).cases hctx
    | solvePremise t l => exact (solvePremise_plain registry h).cases hctx
    | edgeUnique e₁ e₂ => exact (edgeUnique_plain registry h).cases hctx
    | solveAction s A => exact (solveAction_plain registry h).cases hctx
    | irreducibleEq l r p q => exact (irreducibleEq_plain registry h).cases hctx
    | chainStep s k t l => exact (chainStep_plain registry h).cases hctx
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hk : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hk] at h
          cases hu : checkKuUnionReduction registry D.unions next ctx t j with
          | some y =>
              rw [hu] at h
              cases h
              exact (kuUnion_plain registry hu).cases hctx
          | none =>
              rw [hu] at h
              exact (kuGroup_plain registry h).cases hctx
      | some x =>
          rw [hk] at h
          cases h
          exact (kuImplicit_plain registry hk).cases hctx
  | kuUnique t i j => exact (kuUnique_plain registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_plain registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_plain registry h).cases hctx
  | constructionNormal s => exact absurd ⟨hv, hg⟩ (checkConstructionNormalReduction_eq_some h).1
  | chainStep s k t l => exact (chainStepR_plain registry h).cases hctx
  | solveAction s A =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact from_ hi (by rw [withConstructionNormal_of_variants_nil hv, List.map_id]; exact hcs)
  | solvePremise t l =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact from_ hi (by rw [withConstructionNormal_of_variants_nil hv, List.map_id]; exact hcs)
  | _ =>
      simp only [checkReductionFromR] at h
      exact from_ hi h

/-! ## The leaves the search reaches -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every leaf the search reaches has the invariant** (`SlotsCovered`), from a seed that has it:
every free slot of a formula of the leaf with an action is covered.  This holds over a carrier
without a group or a table of variants, without a graph source, where every
context the checker reaches has its formulas decided by the witness evaluator: the search's
instances bind slots of observations or free slots of the universal
(`SearchInstances.instanceOK_of_mem_rankedMoves`), and every case of every reduction keeps the invariant
(`checkReductionFromR_covered`), the search's reduction being `checkReductionFromR`'s where there
is no graph source (`checkReductionFromG_of_nil`). -/
theorem SearchReachable.slotsCovered {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (hs : registry.theory.constructorStructural = true)
    (hg : registry.theory.groups = []) (hv : registry.theory.variants = [])
    (hS : D.graphSources = [])
    (hdec : ∀ ctx, Reached registry D ctx₀ ctx → DecidedIn registry.theory true ctx)
    (hsn : SearchNamesUnprimed registry D ctx₀)
    (hseed : SlotsCovered ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) : SlotsCovered l.ctx := by
  induction hl with
  | root => exact hseed
  | @step l r cases k c hl' hhead hk ih =>
      have hm := hhead
      have hmr : (r, cases) ∈ rankedMoves registry D l.ctx l.memo l.next := by
        rw [← AttackerMoves.acceptedMoves_eq_rankedMoves]; exact hm
      have hpr := mem_acceptedMoves_pruned hm
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
      rw [checkReductionFromG_of_nil hS] at hcs
      have hc : c ∈ cs := (List.mem_filter.mp (List.mem_of_getElem? hk)).1
      exact checkReductionFromR_covered registry hs hg hv D ih
        (hdec _ (hl'.reached hsn))
        (SearchInstances.instanceOK_of_mem_rankedMoves hg hv hmr) hcs c hc
  | @substitute l r cases k c hl' hrm hk ih =>
      have hpr := hrm.pruned (D := D)
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hpr
      rw [checkReductionFromG_of_nil hS] at hcs
      have hc : c ∈ cs := (List.mem_filter.mp (List.mem_of_getElem? hk)).1
      exact checkReductionFromR_covered registry hs hg hv D ih
        (hdec _ (hl'.reached hsn)) (SearchInstances.ia_of_roundMove hrm) hcs c hc

end Tamalean.Engine.Refutation.Search
