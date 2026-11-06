module

public import Tamalean.Core.Search.CaseSupply
public import Tamalean.Engine.Search.Reachable
public import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Checker.NormalizeSound

/-!
# Every context the checker reaches is in normal form

The checker writes every constraint in normal form: what a reduction adds (`Supply.case`), what a
substitution or a rewriting changes (`Constraint.substituteNormal`, `Constraint.replaceNormal`),
and the goal's context the search starts from.  A normal form is its own normal form
(`Constraint.toNormal_idem`), so a context in normal form (`Ctx.Normal`: each constraint is its own
normal form) has every case of every reduction in normal form (`checkReductionFromG_normal`), and
every context the checker reaches from one in normal form is in normal form (`Reached.normal`).

What the normal form leaves as written is so by definition, and so part of the statement:
* a normal-form condition (`irreducible`, `irreducibleAC`): it says that the term as written is a
  normal form, which a later substitution must be able to falsify;
* the terms of an atom of a formula that mention a variable the formula binds: normalizing them
  could drop the variable from a guard; their largest subterms that mention none are in normal
  form (`GTermPattern.normFree`), and the atom's instances are written in normal form when they
  are added;
* an edge and a chain, which name no term;
* the head of a term whose normal form applies a destructor, puts a symbol at another arity or
  names a metavariable or a name the term does not (`normNodeTerm`), whose arguments are read in
  normal form in turn;
* a constraint whose terms apply symbols at which the carrier normalizes argument-wise only
  (`Constraint.argwiseOnly`), which is written as it is.

Over a carrier whose constructors have no equations (`NoTheoryCases.structural`, the completeness
statements' carriers), the normal form of a constraint is the constraint, and every context is in
normal form (`Ctx.normal_of_structural`): the statement says nothing there.

One lemma per kind of case, as `CaseSupply.lean` has them for the supply: a case that puts
constraints in front of its context (`CasesOf.normal`), one that drops some constraints first
(`dropCase_normal`), a substitution (`substitute_normal`) and a rewriting (`normalize_normal`).
-/

public section

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The cases -/

/-- **Every case of the context in normal form is in normal form**: of the cases of a reduction. -/
@[expose] def CasesNormal (T : GTheory Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, Ctx.Normal T c.2

/-- A case that puts constraints in front of a context in normal form is in normal form. -/
theorem Ctx.Normal.case {T : GTheory Sig} {ctx : Ctx Sig} (h : Ctx.Normal T ctx) (next : Supply)
    (X : Ctx Sig) : Ctx.Normal T (next.case T X ctx).2 :=
  (Ctx.normal_map_toNormal T X).append h

/-- **Cases that put constraints in front of a context in normal form are in normal form.** -/
theorem CasesOf.normal {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} (h : CasesOf T next ctx cases) (hctx : Ctx.Normal T ctx) :
    CasesNormal T cases := by
  intro c hc
  obtain ⟨X, rfl⟩ := h c hc
  exact hctx.case next X

/-- A case that drops constraints of a context in normal form and puts others in front is in
normal form. -/
theorem dropCase_normal {T : GTheory Sig} {ctx : Ctx Sig} (hctx : Ctx.Normal T ctx) (next : Supply)
    (X : Ctx Sig) (keep : Constraint Sig → Bool) :
    Ctx.Normal T (next.case T X (ctx.filter keep)).2 :=
  (hctx.filter keep).case next X

/-- **A constraint in normal form with `?x` replaced, as the checker writes it, is in normal
form**: left as it is, written as the substitution gives it over a carrier whose constructors have
no equations, or written in normal form. -/
theorem Constraint.substituteNormal_normal {T : GTheory Sig} {c : Constraint Sig}
    (hc : c.toNormal T = c) (x : TermMetaId) (t : Sig.GTermPattern) :
    (c.substituteNormal T x t).toNormal T = c.substituteNormal T x t := by
  unfold Constraint.substituteNormal
  split
  · exact hc
  split
  · exact hc
  · split
    · exact Constraint.toNormal_of_structural ‹_› _
    · exact Constraint.toNormal_idem T _

/-- **A constraint in normal form with `p` replaced, as the checker writes it, is in normal
form.** -/
theorem Constraint.replaceNormal_normal {T : GTheory Sig} {c : Constraint Sig}
    (hc : c.toNormal T = c) (p q : Sig.GTermPattern) :
    (c.replaceNormal T p q).toNormal T = c.replaceNormal T p q := by
  unfold Constraint.replaceNormal
  dsimp only
  split
  · exact hc
  · exact Constraint.toNormal_idem T _

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- **`substitute`**: the context with every constraint substituted, as the checker writes it,
with the definition in front or not. -/
theorem substitute_normal {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    (hctx : Ctx.Normal registry.theory ctx)
    (h : checkSubstituteReduction registry next ctx x t pos = some cases) :
    CasesNormal registry.theory cases := by
  have hmap :
      Ctx.Normal registry.theory (ctx.map (Constraint.substituteNormal registry.theory x t)) :=
    fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact Constraint.substituteNormal_normal (hctx d hd) x t
  rcases checkSubstituteReduction_cases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hmap
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hmap.case next _

/-- **`normalize`**: the context with every constraint rewritten, as the checker writes it. -/
theorem normalize_normal {p q : Sig.GTermPattern} (hctx : Ctx.Normal registry.theory ctx)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNormal registry.theory cases := by
  obtain ⟨rfl, -, -⟩ := checkNormalizeReduction_cases h
  intro c hc
  rw [List.mem_singleton.mp hc]
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  exact Constraint.replaceNormal_normal (hctx e he) p q

/-- **`solveFor`**: the context without the equation, the definition in front. -/
theorem solveFor_normal {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : Ctx.Normal registry.theory ctx)
    (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesNormal registry.theory cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact dropCase_normal hctx _ _ _
  · cases h

/-- **`nameTerm`**: the context without the sort condition, the condition on the new
metavariable and the equation of the term with it in front. -/
theorem nameTerm_normal {c : GTermCondition Sig.toGTermSignature}
    (hctx : Ctx.Normal registry.theory ctx)
    (h : checkNameTermReduction registry next ctx c = some cases) :
    CasesNormal registry.theory cases := by
  unfold checkNameTermReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact dropCase_normal hctx _ _ _
  · cases h

/-- **`defVariants`**: the context without the definition, a variant's case in front. -/
theorem defVariants_normal {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : Ctx.Normal registry.theory ctx)
    (h : checkDefVariantsReduction registry next ctx x t = some cases) :
    CasesNormal registry.theory cases := by
  unfold checkDefVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact dropCase_normal hctx _ _ _

/-- **`sortVariants`**: the context without the sort condition, a variant's case in front. -/
theorem sortVariants_normal {c : GTermCondition Sig.toGTermSignature}
    (hctx : Ctx.Normal registry.theory ctx)
    (h : checkSortVariantsReduction registry next ctx c = some cases) :
    CasesNormal registry.theory cases := by
  unfold checkSortVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact dropCase_normal hctx _ _ _

end Checkers

/-! ## Every reduction -/

/-- **Every case of a reduction of a context in normal form is in normal form.** -/
theorem checkReductionFrom_normal (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : Ctx.Normal registry.theory ctx)
    (h : checkReductionFrom registry next ctx r = some cases) :
    CasesNormal registry.theory cases := by
  cases r with
  | substitute x t pos => exact substitute_normal registry hctx h
  | solveFor l r x t => exact solveFor_normal registry hctx h
  | splitGroupAtoms l r u v => exact (splitGroupAtoms_cases registry h).normal hctx
  | nameTerm c => exact nameTerm_normal registry hctx h
  | defVariants x t => exact defVariants_normal registry hctx h
  | sortVariants c => exact sortVariants_normal registry hctx h
  | normalize p q => exact normalize_normal registry hctx h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_cases registry h).normal hctx
  | openExistsAction φ => exact (openExistsAction_cases registry h).normal hctx
  | decomposeFormula φ => exact (decomposeFormula_cases registry h).normal hctx
  | rewriteObserved A src dst => exact (rewriteObserved_cases registry h).normal hctx
  | decomposeTermEq l r => exact (decomposeTermEq_cases registry h).normal hctx
  | openExistsFormula φ => exact (openExistsFormula_cases registry h).normal hctx
  | chainUnique A n chain off => exact (chainUnique_cases registry h).normal hctx
  | splitEq a b => exact (splitEq_cases registry h).normal hctx
  | consumerCollide n chain off => exact (consumerCollide_cases registry h).normal hctx
  | splitAtoms l r => exact (splitAtoms_cases registry h).normal hctx
  | instantiate φ σ ρ => exact (instantiate_cases registry h).normal hctx
  | openExistsMsg φ => exact (openExistsMsg_cases registry h).normal hctx
  | splitNotBefore i j => exact (splitNotBefore_cases registry h).normal hctx
  | nodeEq s t => exact (nodeEq_cases registry h).normal hctx
  | solvePremise t l => exact (solvePremise_cases registry h).normal hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_cases registry h).normal hctx
  | solveAction s A => exact (solveAction_cases registry h).normal hctx
  | variants l r => exact (variants_cases registry h).normal hctx
  | irreducibleEq l r p q => exact (irreducibleEq_cases registry h).normal hctx
  | chainStep s k t l => exact (chainStep_cases registry h).normal hctx

/-- **Every case of a reduction over the traces the criteria keep, of a context in normal form, is
in normal form.** -/
theorem checkReductionFromR_normal (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : Ctx.Normal registry.theory ctx)
    (h : checkReductionFromR registry D next ctx r = some cases) :
    CasesNormal registry.theory cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_cases registry h).normal hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_cases registry hi).normal hctx
  | kuUnique t i j => exact (kuUnique_cases registry h).normal hctx
  | kdUnique t i j => exact (kdUnique_cases registry h).normal hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_cases registry h).normal hctx
  | constructionNormal s => exact (constructionNormal_cases registry h).normal hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_normal registry hctx h

/-- **Every case of a plan's reduction, of a context in normal form, is in normal form**
(`checkReductionFromG`, the data's graph sources first). -/
theorem checkReductionFromG_normal (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : Ctx.Normal registry.theory ctx)
    (h : checkReductionFromG registry D next ctx r = some cases) :
    CasesNormal registry.theory cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG] at h
      cases hg : graphActionCases? registry D.graphSources next ctx s A with
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact checkReductionFromR_normal registry D hctx h
      | some x =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact (graphActionCases?_cases registry hg).normal hctx
  | solvePremise t l =>
      simp only [checkReductionFromG] at h
      cases hg : graphPremiseCases? registry D.graphSources next ctx t l with
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact checkReductionFromR_normal registry D hctx h
      | some x =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact (graphPremiseCases?_cases registry hg).normal hctx
  | _ =>
      simp only [checkReductionFromG] at h
      exact checkReductionFromR_normal registry D hctx h

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **Every context the checker reaches from a context in normal form is in normal form**: the
contexts of a plan and of the search (`Reached`), from the goal's context, which the tactics write
in normal form (`Ctx.normal_map_toNormal`). -/
theorem Reached.normal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (h₀ : Ctx.Normal registry.theory ctx₀)
    (h : Reached registry D ctx₀ ctx) : Ctx.Normal registry.theory ctx := by
  induction h with
  | seed => exact h₀
  | step _ _ _ _ hcs hc ih => exact checkReductionFromG_normal registry D ih hcs _ hc

end Tamalean.Core.Refutation.Search
