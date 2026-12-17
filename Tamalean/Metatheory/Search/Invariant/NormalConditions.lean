module

import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Metatheory.Search.Invariant.Pieces
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound

/-!
# Every normal-form condition is one the checker writes

A normal-form condition (`Constraint.irreducible`, or `Constraint.irreducibleAC` up to the
arrangement of AC factors) comes from one of three places:

* a **variant's case** (`variants`, `defVariants`, `sortVariants`): the variant's normal-form
  pattern, an application whose arguments are metavariables or patterns with normal-form
  instances under normal values (`TableLaws.normalApplied`), with the variant's metavariables
  instantiated by an argument that has such instances or by a new metavariable
  (`variantSubst`);
* the **marking of a construction node** (`constructionNormal`): the construction's application,
  over a carrier with a table of variants or a group, where the node's argument patterns have
  normal-form instances under normal values;
* a **case of a graph source**, renamed at its use, where the check at the use admits the
  renaming of a normal-form condition (`Constraint.renameSafe`): each of its metavariables gets a
  pattern with normal-form instances, or is under one of the goal's own normal-form conditions
  that the using context has as written (`knownMetasAt`).

The substitution of a definition rewrites a normal-form condition only by a term with normal-form
instances under normal values (`Constraint.substitute`), and the normal form leaves it as it is.
So in every context the checker reaches from a seed whose conditions are so, every normal-form
condition is on an application whose arguments have normal-form instances under normal values,
over a carrier with a table of variants or a group (`Constraint.normalShapedB`,
`Invariant.normalConditions`).  Over a carrier with neither there is none
(`NormalConditions.noNormalForm`).

The invariant is one of the framework's (`normalConditionsInv`, in the category of normal-form
conditions).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The constraint is a normal-form condition (`irreducible`, or `irreducibleAC` up to the
arrangement of AC factors). -/
def Constraint.isIrreducible : Constraint Sig → Bool
  | .irreducible _ | .irreducibleAC _ => true
  | _ => false

/-- Substituting a definition keeps a normal-form condition one, and makes no other constraint
one. -/
@[simp] theorem Constraint.isIrreducible_substitute (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isIrreducible = c.isIrreducible := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- Renaming keeps a normal-form condition one, and makes no other constraint one. -/
@[simp] theorem Constraint.isIrreducible_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isIrreducible = c.isIrreducible := by
  cases c <;> rfl

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normal-form conditions as the checker writes them -/

/-- **No normal-form condition** (`Constraint.irreducible`, `Constraint.irreducibleAC`). -/
def NoNormalFormCondition (ctx : Ctx Sig) : Prop :=
  ∀ p, Constraint.irreducible p ∉ ctx ∧ Constraint.irreducibleAC p ∉ ctx

/-- **Every normal-form condition of the context is one as the checker writes it**
(`Constraint.normalShapedB`): on an application whose arguments have normal-form instances under
normal values, over a carrier with a table of variants or a group. -/
def NormalConditions (T : GTheory Sig) (ctx : Ctx Sig) : Prop :=
  ∀ c ∈ ctx, c.normalShapedB T = true

/-- **Over a carrier without a table of variants and without a group, a context whose
normal-form conditions are as the checker writes them has none.** -/
theorem NormalConditions.noNormalForm {T : GTheory Sig} {ctx : Ctx Sig}
    (h : NormalConditions T ctx) (hvg : T.variants = [] ∧ T.groups = []) :
    NoNormalFormCondition ctx := fun p =>
  ⟨fun hp => by simpa [Constraint.normalShapedB, hvg.1, hvg.2] using h _ hp,
    fun hp => by simpa [Constraint.normalShapedB, hvg.1, hvg.2] using h _ hp⟩

/-- **The pattern of a normal-form condition of such a context is an application whose arguments
have normal-form instances under normal values.** -/
theorem NormalConditions.applied {T : GTheory Sig} {ctx : Ctx Sig} (h : NormalConditions T ctx)
    {p : Sig.GTermPattern}
    (hp : Constraint.irreducible p ∈ ctx ∨ Constraint.irreducibleAC p ∈ ctx) :
    ∃ f args, p = .func f args ∧ ∀ a ∈ args, evalNormal T a = true := by
  have hc : appliedNormalB T p = true := by
    rcases hp with hp | hp <;>
      · have := h _ hp
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at this
        exact this.2
  cases p with
  | func f args => exact ⟨f, args, rfl, by simpa [appliedNormalB] using hc⟩
  | _ => simp [appliedNormalB] at hc

/-- **A context without constraints but formulas, sort conditions and last positions
(`Ctx.formulasSortsAndLastB`) has no normal-form condition**, so it has them as the checker writes
them. -/
theorem normalShapedB_of_formulasSortsAndLastB (T : GTheory Sig) {ctx : Ctx Sig}
    (h : ctx.formulasSortsAndLastB = true) : ctx.all (·.normalShapedB T) = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaSortOrLast, Constraint.isFormulaOrSort,
      Constraint.isLast, Constraint.normalShapedB]

/-- A context without normal-form conditions has them as the checker writes them. -/
theorem NormalConditions.of_noNormalForm {T : GTheory Sig} {ctx : Ctx Sig}
    (h : NoNormalFormCondition ctx) : NormalConditions T ctx := fun c hc => by
  cases c with
  | irreducible p => exact absurd hc (h p).1
  | irreducibleAC p => exact absurd hc (h p).2
  | _ => rfl

/-- **The invariant**: a constraint is good where it is no normal-form condition, or one as the
checker writes it.  It constrains normal-form conditions. -/
def normalConditionsInv (T : GTheory Sig) : LocalInv Sig where
  Good _ c := c.normalShapedB T = true
  mono h _ := h
  cats k := k == .normal
  off {_ c} h := Constraint.normalShapedB_of_cat T (by intro hc; simp [hc] at h)

theorem holds_normalConditionsInv {T : GTheory Sig} {ctx : Ctx Sig} :
    (normalConditionsInv T).Holds ctx ↔ NormalConditions T ctx := Iff.rfl

/-- **The condition the checker marks a construction node's conclusion with is one as the checker
writes it**: the construction's application, whose argument patterns have normal-form instances
under normal values, over a carrier with a table of variants or a group. -/
theorem constructionNormalAt?_normalShapedB {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {syms symsAC : List Sig.FunSym} {ctx : Ctx Sig} {s : TimeMetaId} {c : Constraint Sig}
    (hgv : (registry.theory.variants.isEmpty && registry.theory.groups.isEmpty) = false)
    (h : constructionNormalAt? registry syms symsAC ctx s = some c) :
    c.normalShapedB registry.theory = true := by
  have hvg : (!registry.theory.variants.isEmpty || !registry.theory.groups.isEmpty) = true := by
    cases hv : registry.theory.variants.isEmpty <;> cases hg : registry.theory.groups.isEmpty <;>
      simp_all
  unfold constructionNormalAt? at h
  obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h
  repeat' split at hd
  all_goals cases hd
  rename_i hargs
  unfold constructionCondition
  split <;> simp only [Constraint.normalShapedB, hvg, Bool.true_and, appliedNormalB] <;>
    exact hargs

/-- **Every piece keeps the invariant**, where the tables' normal-form patterns are applications
whose arguments have normal-form instances under normal values (`TablesNormalApplied`): a
variant's case instantiates such a pattern with such patterns; a construction node is marked over
a carrier with a table or a group only, where its argument patterns are such; a case of a graph
source renames a leaf that keeps the invariant, where the check at the use admits the renaming
(`GraphSource.casesSafe`), whose metavariables get patterns with normal-form instances, or are
under one of the goal's own conditions that the using context has as written (`knownMetasAt`),
which keeps the invariant there; the case leaves out the goal's own constraints, which the check
does not ask; no other piece adds a normal-form condition. -/
theorem normalConditions_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (hN : TablesNormalApplied registry)
    {sources : List (GraphSource Sig)}
    (ht : (normalConditionsInv registry.theory).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (normalConditionsInv registry.theory) := by
  intro p
  cases p
  case normal c =>
    intro _ _ _ hf _ _ _ d hd
    simp only [Piece.denote, List.mem_singleton] at hd
    subst hd
    cases hf with
    | variant hsplit hc hp => exact variantCondition_normalShapedB hN hsplit.2.2.2 hc hp _ _ _
  case imported g n u leaf =>
    intro next ctx _ hf hctx _ _ d hd
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    have hdf := List.mem_filter.mp hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hdf.1
    have h₀ : d₀.normalShapedB registry.theory = true :=
      (ht g hg).2 _ _ cs hcs leaf hleaf d₀ (List.mem_append_left _ hd₀)
    simp only [GraphSource.appliesAt, GraphSource.casesSafe, Bool.and_eq_true,
      List.all_eq_true] at happ
    have hs := happ.2 leaf hleaf d₀ hd₀
    -- the case leaves out the goal's own constraints, which the check at the use does not ask
    have hng : g.goal.contains d₀ = false := by
      cases hc : g.goal.contains d₀ with
      | false => rfl
      | true =>
          have h₁ := hdf.2
          rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp hc))] at h₁
          cases h₁
    rw [hng, Bool.false_or] at hs
    -- the use's pattern for a metavariable under a condition of the goal that the using context
    -- has as written has normal-form instances
    have hknown : ∀ m ∈ knownMetasAt g.goal ctx u.termOf,
        evalNormal registry.theory (u.termOf m) = true := by
      intro m hm
      obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
      split at hmq
      · rename_i hfound
        have hqg : Constraint.irreducible q ∈ g.goal := by
          obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq
          cases c <;> simp at hcq
          subst hcq
          exact hc
        have hin : Constraint.irreducible (q.subst u.termOf) ∈ ctx := by
          simp only [Constraint.foundIn, List.contains_iff_mem] at hfound
          rcases Ctx.mem_expand hfound with h | ⟨_, _, _, _, -, h⟩
          · exact h
          · cases h
        have hc : (Constraint.irreducible (q.subst u.termOf)).normalShapedB registry.theory =
            true := hctx _ hin
        have hq₀ : (Constraint.irreducible q).normalShapedB registry.theory = true :=
          (ht g hg).2 _ _ cs hcs leaf hleaf _ (List.mem_append_right _ hqg)
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at hc hq₀
        exact evalNormal_of_appliedNormalB_subst _ hq₀.2 hc.2 m hmq
      · cases hmq
    have hσ : ∀ q : Sig.GTermPattern,
        (q.metas.all fun m => (knownMetasAt g.goal ctx u.termOf).contains m ||
          evalNormal registry.theory
            (useSubst u.termOf (goalMetas g.goal) n.term m)) = true →
        ∀ m ∈ q.metas, evalNormal registry.theory
          (useSubst u.termOf (goalMetas g.goal) n.term m) = true := by
      intro q hq m hm
      rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp hq m hm with hk | he
      · unfold useSubst
        split
        · exact hknown m (List.contains_iff_mem.mp hk)
        · rfl
      · exact he
    cases d₀ with
    | irreducible q =>
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at h₀
        show Constraint.normalShapedB _ (Constraint.irreducible (q.subst _)) = true
        simp only [Constraint.normalShapedB, Bool.and_eq_true]
        exact ⟨h₀.1, appliedNormalB_subst _ h₀.2 (hσ q hs)⟩
    | irreducibleAC q =>
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at h₀
        show Constraint.normalShapedB _ (Constraint.irreducibleAC (q.subst _)) = true
        simp only [Constraint.normalShapedB, Bool.and_eq_true]
        exact ⟨h₀.1, appliedNormalB_subst _ h₀.2 (hσ q hs)⟩
    | _ => rfl
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps a normal-form condition one as the checker writes it**: it rewrites
one only by a term with normal-form instances under normal values (`Constraint.substitute`). -/
theorem Constraint.normalShapedB_substitute (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.normalShapedB T = true) :
    (c.substitute T x t).normalShapedB T = true := by
  have hσ : evalNormal T t = true → ∀ m : TermMetaId, evalNormal T (substAt x t m) = true :=
    fun ht m => by unfold substAt; split; exacts [ht, rfl]
  cases c with
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · rename_i ht
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, appliedNormalB_subst _ h.2 fun m _ => hσ ht m⟩
      · exact h
  | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · rename_i ht
        simp only [Constraint.normalShapedB, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, appliedNormalB_subst _ h.2 fun m _ => hσ ht m⟩
      · exact h
  | _ => rfl

/-- **The substitution keeps the invariant**: it keeps a normal-form condition one as the checker
writes it, and makes no other constraint a normal-form condition. -/
theorem normalConditions_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (normalConditionsInv (Sig := Sig) registry.theory).Rewrites registry where
  substitute hf h := by
    refine (normalConditionsInv _).holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact Constraint.normalShapedB_substitute _ _ _ (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        rfl
  renameSlot _ h := LocalInv.holds_map_slots
    (LocalInv.keptBySlots_of_normal (fun k hk => by simpa [normalConditionsInv] using hk) id) _ _ h
  drop _ h := LocalInv.drop_of_const (fun h => h) h
  dropSlot _ h := LocalInv.dropSlot_of_const (fun h => h) h

/-- **Every replacement keeps the invariant**: the normal-form conditions it adds are written as
the checker writes them (`ReplaceFits.normal`). -/
theorem normalConditions_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (normalConditionsInv (Sig := Sig) registry.theory).Replaces registry :=
  ⟨fun hf h c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact hf.normal c hc
    · exact h c (List.mem_filter.mp hc).1⟩

/-- **The marking of a construction node keeps the invariant**: its condition is one as the
checker writes it (`constructionNormalAt?_normalShapedB`). -/
theorem normalConditions_marks (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (normalConditionsInv (Sig := Sig) registry.theory).Marks registry :=
  ⟨fun hgv hd _ => constructionNormalAt?_normalShapedB hgv hd⟩

/-- **Respelled, the invariant holds**: the normal form leaves a normal-form condition as it is,
and makes no other constraint one. -/
theorem normalConditions_respells (T : GTheory Sig) :
    (normalConditionsInv (Sig := Sig) T).Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    rcases he with he | he <;> rw [he]
    · exact h c hc
    · exact (Constraint.normalShapedB_toNormal T c).trans (h c hc)⟩

end Tamalean.Metatheory.Refutation.Search
