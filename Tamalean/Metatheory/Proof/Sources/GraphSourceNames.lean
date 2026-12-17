module

public import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Engine.Search.Reachable
import Tamalean.Metatheory.Proof.Checker.RenameSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Normalized.NodeSound

/-!
# The names of a graph source's case at a use

A graph source's case at a use (`GraphSource.caseAt`) names, below the using context's supply,
only metavariables the using context has free and those of the use's patterns for the goal's
metavariables (`GraphSource.caseAt_freeMetas`).  The renaming at the use (`useSubst`) puts the
use's pattern for a metavariable of the goal (`goalMetas`: one the goal has free outside its
normal-form conditions, or one at a position of a goal node's instance that is no parameter) and
moves every other metavariable of the case up by the supply: a local one, one below the goal's
ceiling that the goal does not have, which a reduction named without reading it from the goal,
and one the goal has only under a normal-form condition.

The goal's check at the use (`GraphSource.goalAt`) finds each constraint of the goal but a
normal-form condition, renamed, in the using context, so the use's pattern for a metavariable such
a constraint has free names only metavariables the context has free
(`GraphSource.useFree_of_goalAt`).  A normal-form condition may be found after the context's
definitions instead, by the value of the use's pattern, which need not be a name of the context:
that is why the renaming does not keep a metavariable the goal has only there.

Together (`GraphSource.caseAt_freeMetas_of_goalAt`): where the goal has every metavariable of its
own free outside its normal-form conditions (`GraphSource.NamesOutsideNormal`), a case at a use
the check accepts names below the supply only metavariables the using context has free.  Every
goal without a node has it (`GraphSource.namesOutsideNormal_of_noNode`), the goal of every action
source among them, and a premise goal has it where its rule numbers its parameters from `0`
without a gap (`GraphSource.namesOutsideNormal_premiseGoal`).  Tamarin renames a source's case
apart from the constraint system so, before it unifies the source's goal with the system's
(`refineWithSource`, `Theory/Constraint/Solver/Sources.hs`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Free metavariables in normal form -/

/-- **A free metavariable of a formula in normal form is one of the formula.** -/
theorem _root_.Tamalean.Engine.NNFFormula.mem_freeTermMetas_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) {m : TermMetaId},
      m ∈ (φ.toNormal T bound).freeTermMetas → m ∈ φ.freeTermMetas
  | .tt, _, _, h => h
  | .ff, _, _, h => h
  | .atom true a, bound, _, h => a.mem_termMetas_toNormal T bound h
  | .atom false a, bound, _, h => a.mem_termMetas_toNormal T bound h
  | .and l r, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTermMetas, List.mem_append] at h ⊢
      exact h.imp (l.mem_freeTermMetas_toNormal T bound) (r.mem_freeTermMetas_toNormal T bound)
  | .or l r, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTermMetas, List.mem_append] at h ⊢
      exact h.imp (l.mem_freeTermMetas_toNormal T bound) (r.mem_freeTermMetas_toNormal T bound)
  | .allM _ x b, bound, _, h | .exM _ x b, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTermMetas, List.mem_filter,
        decide_eq_true_eq] at h ⊢
      exact ⟨b.mem_freeTermMetas_toNormal T (x :: bound) h.1, h.2⟩
  | .allT _ b, bound, _, h | .exT _ b, bound, _, h =>
      b.mem_freeTermMetas_toNormal T bound h

/-- A constraint that is no formula, in normal form, has free every metavariable it has. -/
theorem freeMetas_toNormal_of_not_formula (T : GTheory Sig) {c : Constraint Sig}
    (hf : ∀ φ, c ≠ .formula φ) (hs : ∀ φ, c ≠ .solved φ) :
    (c.toNormal T).freeMetas = (c.toNormal T).termMetas := by
  unfold Constraint.toNormal
  split
  · cases c <;> first | exact absurd rfl (hf _) | exact absurd rfl (hs _) | rfl
  · cases c <;> first | exact absurd rfl (hf _) | exact absurd rfl (hs _) | rfl

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A free metavariable of a constraint in normal form is one of the constraint.** -/
theorem Constraint.mem_freeMetas_toNormal (T : GTheory Sig) {c : Constraint Sig} {m : TermMetaId}
    (h : m ∈ (c.toNormal T).freeMetas) : m ∈ c.freeMetas := by
  cases c with
  | formula φ | solved φ =>
      unfold Constraint.toNormal at h
      split at h
      · exact h
      · exact φ.mem_freeTermMetas_toNormal T [] h
  | _ =>
      rw [freeMetas_toNormal_of_not_formula T (fun _ h => by cases h) (fun _ h => by cases h)]
        at h
      exact Constraint.mem_termMetas_toNormal T h

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Free metavariables of a renamed constraint -/

/-- The substitute of a metavariable of a pattern is in the substituted pattern. -/
private theorem mem_metas_subst_of_mem' (σ : TermMetaId → Sig.GTermPattern) {m x : TermMetaId} :
    ∀ p : Sig.GTermPattern, m ∈ p.metas → x ∈ (σ m).metas → x ∈ (p.subst σ).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro hm hx
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      exact hx
  | fresh _ | const _ => intro hm; simp at hm
  | func f args ih =>
      intro hm hx
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hma hx⟩

private theorem mem_actionMetas_subst_of_mem (σ : TermMetaId → Sig.GTermPattern)
    {m x : TermMetaId} (A : GActionPattern Sig) (hm : m ∈ A.metas) (hx : x ∈ (σ m).metas) :
    x ∈ (A.subst σ).metas := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GAction.subst, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at hm ⊢
      exact mem_metas_subst_of_mem' σ t hm hx
  | ProtoAction s args =>
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      simp only [GAction.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, mem_metas_subst_of_mem' σ a hma hx⟩

/-- **A free metavariable of a substituted formula is one of what the substitution puts for a free
metavariable of the formula**: a binder is substituted by itself under its scope (`shadowT`), and
a variable a binder captures is no longer free. -/
theorem _root_.Tamalean.Engine.NNFFormula.mem_freeTermMetas_subst :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern)
      (ρ : TimeMetaId → TimeMetaId) {m : TermMetaId}, m ∈ (φ.subst σ ρ).freeTermMetas →
        ∃ y ∈ φ.freeTermMetas, m ∈ (σ y).metas
  | .tt, _, _, _, h | .ff, _, _, _, h => by
      simp [NNFFormula.subst, NNFFormula.freeTermMetas] at h
  | .atom b a, σ, ρ, m, h => by
      cases a with
      | action A i =>
          simp only [NNFFormula.subst, NNFFormula.freeTermMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.termMetas] at h ⊢
          exact GActionPattern.mem_metas_subst_of σ A h
      | tLt i j | tEq i j =>
          simp [NNFFormula.subst, NNFFormula.freeTermMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.termMetas] at h
      | mEq p q =>
          simp only [NNFFormula.subst, NNFFormula.freeTermMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append] at h ⊢
          rcases h with h | h
          · obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ p h
            exact ⟨y, .inl hy, hm⟩
          · obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ q h
            exact ⟨y, .inr hy, hm⟩
  | .and l r, σ, ρ, m, h | .or l r, σ, ρ, m, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨y, hy, hm⟩ := mem_freeTermMetas_subst l σ ρ h
        exact ⟨y, .inl hy, hm⟩
      · obtain ⟨y, hy, hm⟩ := mem_freeTermMetas_subst r σ ρ h
        exact ⟨y, .inr hy, hm⟩
  | .allM _ x b, σ, ρ, m, h | .exM _ x b, σ, ρ, m, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas, List.mem_filter,
        decide_eq_true_eq] at h ⊢
      obtain ⟨y, hy, hm⟩ := mem_freeTermMetas_subst b _ ρ h.1
      by_cases hyx : y = x
      · subst hyx
        simp only [shadowT, ite_true, GTerm.metas, List.mem_singleton] at hm
        exact absurd hm h.2
      · simp only [shadowT, hyx, ite_false] at hm
        exact ⟨y, ⟨hy, hyx⟩, hm⟩
  | .allT i b, σ, ρ, m, h | .exT i b, σ, ρ, m, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas] at h ⊢
      exact mem_freeTermMetas_subst b σ _ h

/-- **What a capture-free substitution puts for a free metavariable of a formula is free in the
instance** (`NNFFormula.captureFree`): no binder of the formula binds it there. -/
theorem _root_.Tamalean.Engine.NNFFormula.mem_freeTermMetas_subst_of_captureFree :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
      {m y : TermMetaId}, φ.captureFree σ ρ = true → m ∈ φ.freeTermMetas → y ∈ (σ m).metas →
        y ∈ (φ.subst σ ρ).freeTermMetas
  | .tt, _, _, _, _, _, h, _ | .ff, _, _, _, _, _, h, _ => by
      simp [NNFFormula.freeTermMetas] at h
  | .atom b a, σ, ρ, m, y, _, hm, hy => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas]
      cases a with
      | action A i =>
          simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] at hm
          simpa [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas] using
            mem_actionMetas_subst_of_mem σ A hm hy
      | mEq l r =>
          simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas,
            List.mem_append] at hm
          simp only [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas,
            List.mem_append]
          exact hm.imp (fun h => mem_metas_subst_of_mem' σ l h hy)
            (fun h => mem_metas_subst_of_mem' σ r h hy)
      | tLt _ _ | tEq _ _ =>
          simp [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] at hm
  | .and l r, σ, ρ, m, y, hc, hm, hy | .or l r, σ, ρ, m, y, hc, hm, hy => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      simp only [NNFFormula.freeTermMetas, List.mem_append] at hm
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas, List.mem_append]
      exact hm.imp (fun h => mem_freeTermMetas_subst_of_captureFree l hc.1 h hy)
        (fun h => mem_freeTermMetas_subst_of_captureFree r hc.2 h hy)
  | .allM _ x b, σ, ρ, m, y, hc, hm, hy | .exM _ x b, σ, ρ, m, y, hc, hm, hy => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      simp only [NNFFormula.freeTermMetas, List.mem_filter, decide_eq_true_eq] at hm
      have hx : x ∉ (σ m).metas := by
        have h := List.all_eq_true.mp hc.1 m hm.1
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        rcases h with h | h
        · exact absurd h hm.2
        · intro hxm
          rw [List.contains_iff_mem.mpr hxm] at h
          cases h
      have hy' : y ∈ (shadowT σ x m).metas := by simp only [shadowT, hm.2, ↓reduceIte]; exact hy
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas, List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_freeTermMetas_subst_of_captureFree b hc.2 hm.1 hy', fun h => hx (h ▸ hy)⟩
  | .allT i b, σ, ρ, m, y, hc, hm, hy | .exT i b, σ, ρ, m, y, hc, hm, hy => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      simp only [NNFFormula.freeTermMetas] at hm
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas]
      exact mem_freeTermMetas_subst_of_captureFree b hc.2 hm hy

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A free metavariable of a renamed constraint is one of what the renaming puts for a free
metavariable of the constraint.** -/
theorem Constraint.mem_freeMetas_rename {c : Constraint Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {y : TermMetaId} (h : y ∈ (c.rename σ ρ).freeMetas) :
    ∃ m ∈ c.freeMetas, y ∈ (σ m).metas := by
  cases c with
  | formula φ | solved φ => exact φ.mem_freeTermMetas_subst σ ρ h
  | termCondition c => exact GTermCondition.mem_metas_subst_of σ c h
  | node s n =>
      simp only [Constraint.rename, Constraint.freeMetas, Constraint.termMetas, Node.metas,
        List.mem_flatMap] at h ⊢
      obtain ⟨x, hx, hy⟩ := h
      have hx' : x ∈ n.rule.rule.params := hx
      rw [Node.ofSubst_σ hx'] at hy
      obtain ⟨m, hm, hym⟩ := GTermPattern.mem_metas_subst_of σ _ hy
      exact ⟨m, ⟨x, hx', hm⟩, hym⟩
  | edge | chain | last => simp [Constraint.rename, Constraint.freeMetas, Constraint.termMetas] at h
  | irreducible p | irreducibleAC p => exact GTermPattern.mem_metas_subst_of σ p h

/-- **What a safe renaming puts for a free metavariable of a constraint is free in the renamed
constraint** (`Constraint.renameSafe`). -/
theorem Constraint.mem_freeMetas_rename_of_safe {T : GTheory Sig} {c : Constraint Sig}
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} {known : List TermMetaId}
    (hs : c.renameSafe T σ ρ known = true) {m y : TermMetaId} (hm : m ∈ c.freeMetas)
    (hy : y ∈ (σ m).metas) : y ∈ (c.rename σ ρ).freeMetas := by
  cases c with
  | formula φ | solved φ => exact φ.mem_freeTermMetas_subst_of_captureFree hs hm hy
  | termCondition c =>
      cases c with
      | isFresh p | isConst p =>
          simp only [Constraint.rename, Constraint.freeMetas, Constraint.termMetas,
            GTermCondition.subst, GTermCondition.metas] at hm ⊢
          exact mem_metas_subst_of_mem' σ p hm hy
  | node s n =>
      simp only [Constraint.freeMetas, Constraint.termMetas, Node.metas, List.mem_flatMap] at hm
      obtain ⟨x, hx, hmx⟩ := hm
      simp only [Constraint.rename, Constraint.freeMetas, Constraint.termMetas, Node.metas,
        List.mem_flatMap]
      exact ⟨x, hx, by rw [Node.ofSubst_σ hx]; exact mem_metas_subst_of_mem' σ _ hmx hy⟩
  | edge | chain | last => simp [Constraint.freeMetas, Constraint.termMetas] at hm
  | irreducible p | irreducibleAC p => exact mem_metas_subst_of_mem' σ p hm hy

/-! ## A case at a use -/

namespace GraphSource

/-- **A case at a use names below the supply only the using context's free metavariables and the
use's**: every metavariable a constraint of the case has free, below the supply `next`, is free
in a constraint of the using context, or is a metavariable of the use's pattern for a
metavariable of the goal (`goalMetas`).  The renaming at the use moves every other metavariable
of the case up by the supply (`useSubst`), and the normal forms name nothing new. -/
theorem caseAt_freeMetas (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (leaf : Ctx Sig) :
    ∀ d ∈ (g.caseAt T next ctx u leaf).2, ∀ y ∈ d.freeMetas, y.val < next.term →
      (∃ d' ∈ ctx, y ∈ d'.freeMetas) ∨ ∃ m ∈ goalMetas g.goal, y ∈ (u.termOf m).metas := by
  intro d hd y hy hlt
  simp only [caseAt, Supply.case, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨d₀, hd₀, rfl⟩ | hd
  · have hy₀ := Constraint.mem_freeMetas_toNormal T hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd₀).1
    unfold GraphSource.renameAt at hy₀
    obtain ⟨m, -, hym⟩ := Constraint.mem_freeMetas_rename hy₀
    by_cases hg : m ∈ goalMetas g.goal
    · rw [useSubst_of_mem hg] at hym
      exact .inr ⟨m, hg, hym⟩
    · rw [useSubst_of_not_mem hg] at hym
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hym
      subst hym
      exact absurd hlt (by simp only; omega)
  · exact .inl ⟨d, hd, hy⟩

/-- **The use's pattern for a metavariable of a goal constraint found as written names only the
using context's free metavariables**: where the goal occurs at the use (`goalAt`), a constraint
of the goal that is no normal-form condition is found, renamed by the use, among the context's
nodes or in its expansion, and the renaming is safe for it; so what the use puts for a
metavariable it has free is free there, and in the context. -/
theorem useFree_of_goalAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoal : g.goalAt registry ctx u = true)
    {c : Constraint Sig} (hc : c ∈ g.goal) (hirr : ∀ q, c ≠ .irreducible q) {m y : TermMetaId}
    (hm : m ∈ c.freeMetas) (hy : y ∈ (u.termOf m).metas) : ∃ d ∈ ctx, y ∈ d.freeMetas := by
  have h := List.all_eq_true.mp hgoal c hc
  have hafter : c.foundAfterDefs registry.theory ctx u.termOf = false := by
    cases c with
    | irreducible q => exact absurd rfl (hirr q)
    | _ => rfl
  simp only [hafter, Bool.or_false, Bool.and_eq_true] at h
  obtain ⟨hsafe, hfound⟩ := h
  have hy' := Constraint.mem_freeMetas_rename_of_safe hsafe hm hy
  unfold Constraint.foundInCtx at hfound
  split at hfound
  · exact ⟨_, List.contains_iff_mem.mp hfound, hy'⟩
  · rcases Ctx.mem_expand (List.contains_iff_mem.mp hfound) with h | ⟨s, k, t, l, -, he⟩
    · exact ⟨_, h, hy'⟩
    · rw [he] at hy'
      simp [Constraint.ltIdx, Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
        TraceFormula.termMetas] at hy'

/-- **The goal has every metavariable of its own free outside its normal-form conditions**: each
of `goalMetas`, in a constraint that is no `irreducible` condition, which the goal's check finds
as written (`useFree_of_goalAt`).  A goal without a node has it (`namesOutsideNormal_of_noNode`):
the renaming keeps only the metavariables it has free outside those conditions.  A premise goal
has it where the node's rule numbers its parameters from `0` without a gap
(`namesOutsideNormal_premiseGoal`). -/
def NamesOutsideNormal (g : GraphSource Sig) : Prop :=
  ∀ m ∈ goalMetas g.goal, ∃ c ∈ g.goal, m ∈ c.freeMetas ∧ ∀ q, c ≠ .irreducible q

/-- **A goal without a node has every metavariable of its own free outside its normal-form
conditions**: a metavariable of the goal (`goalMetas`) is one a constraint of it other than a node
and a normal-form condition has free (`Constraint.renamedMetas`). -/
theorem namesOutsideNormal_of_noNode {g : GraphSource Sig} (h : ∀ c ∈ g.goal, c.isNode = false) :
    g.NamesOutsideNormal := by
  intro m hm
  obtain ⟨⟨c, hc, hmc⟩, -⟩ := mem_goalMetas.mp hm
  obtain ⟨hf, hirr⟩ := Constraint.mem_freeMetas_of_mem_renamedMetas (h c hc) hmc
  exact ⟨c, hc, hf, hirr⟩

/-- **A goal of formulas, sort conditions and normal-form conditions** has every metavariable of
its own free outside its normal-form conditions (`namesOutsideNormal_of_noNode`): the goal of an
action source, as the scope asks of one (`GraphSource.RecordsGoalStep`) and of the start of every
entry of a source table (`SourceEntry.inScopeB`). -/
theorem namesOutsideNormal_of_formulasSortsAndNormal {g : GraphSource Sig}
    (h : g.goal.formulasSortsAndNormalB = true) : g.NamesOutsideNormal :=
  namesOutsideNormal_of_noNode fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaSortOrNormal, Constraint.isNode]

/-- **A rule numbers its parameters from `0` without a gap**: every position of a node's instance
of it (below `Node.paramCeil`) is a parameter.  The Tamarin frontend numbers a rule's parameters
so. -/
def _root_.Tamalean.Spec.GLawfulProtocolRule.paramsGapFreeB (lr : GLawfulProtocolRule Sig) :
    Bool :=
  (List.range (Node.paramCeil lr)).all fun k => lr.rule.params.contains ⟨k⟩

/-- **A premise goal whose rule numbers its parameters without a gap** has every metavariable of
its own free outside its normal-form conditions: each position of the goal's node is a parameter,
whose metavariable the node has free (`Node.metas`). -/
theorem namesOutsideNormal_premiseGoal {g : GraphSource Sig} {s : TimeMetaId}
    {lr : GLawfulProtocolRule Sig} (hg : g.goal = [.node s (Node.ofSubst lr .metaVar)])
    (hp : lr.paramsGapFreeB = true) : g.NamesOutsideNormal := by
  have hp' : ∀ k < Node.paramCeil lr, (⟨k⟩ : TermMetaId) ∈ lr.rule.params := fun k hk =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hp k (List.mem_range.mpr hk))
  intro m hm
  obtain ⟨⟨c, hc, hmc⟩, -⟩ := mem_goalMetas.mp hm
  rw [hg, List.mem_singleton] at hc
  subst hc
  simp only [Constraint.renamedMetas, List.mem_flatMap, List.mem_range] at hmc
  obtain ⟨k, hk, hmk⟩ := hmc
  rw [Node.ofSubst_σ (hp' k hk), GTermPattern.metas_metaVar, List.mem_singleton] at hmk
  subst hmk
  refine ⟨_, by rw [hg]; exact List.mem_singleton_self _, ?_, fun _ h => by cases h⟩
  simp only [Constraint.freeMetas, Constraint.termMetas, Node.metas, List.mem_flatMap]
  exact ⟨⟨k⟩, hp' k hk, by rw [Node.ofSubst_σ (hp' k hk)]; simp⟩

/-- **A case at a use the check accepts names below the supply only the using context's free
metavariables**: where the goal occurs at the use (`goalAt`) and has every metavariable it has
free outside its normal-form conditions, every metavariable a constraint of the case at the use
has free, below the supply, a constraint of the using context has free
(`caseAt_freeMetas`, `useFree_of_goalAt`). -/
theorem caseAt_freeMetas_of_goalAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : g.goalAt registry ctx u = true) (hnames : g.NamesOutsideNormal) :
    ∀ d ∈ (g.caseAt registry.theory next ctx u leaf).2, ∀ y ∈ d.freeMetas, y.val < next.term →
      ∃ d' ∈ ctx, y ∈ d'.freeMetas := by
  intro d hd y hy hlt
  rcases caseAt_freeMetas registry.theory g next ctx u leaf d hd y hy hlt with h | ⟨m, hm, hym⟩
  · exact h
  · obtain ⟨c, hc, hmc, hirr⟩ := hnames m hm
    exact useFree_of_goalAt hgoal hc hirr hmc hym

end GraphSource

end Tamalean.Engine.Refutation.Checker
