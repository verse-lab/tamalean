module

public import Tamalean.Core.Search.GroundProgress
public import Tamalean.Core.Search.Genericity
public import Tamalean.Core.Search.FormulasHold
import Tamalean.Core.Search.RealizationSound
import Tamalean.Core.Search.Invariant.Shape
import Tamalean.Core.Search.EquationMoves

/-!
# A recorded split whose equations all hold at a leaf

At a leaf without a move, an equation `l = r` that fails, with its side `l` an application of the
head of a ground rule that no irreducible pattern of the leaf covers, is left by the moves and
closers at the ground heads where the path has split it already (`GroundResidual.split`).  The
record says what the split's case was (`SplitCase`), as an implication from the equations the case
reads: where every one of them holds at the leaf, so do they under the leaf's valuation
(`SolvedForm.valuation`, `normTerm_eval_eq_of_equated`), and the case says what `l` is.

* **The table's identity case**: the leaf marks irreducible an application of the head
  (`SplitCase.normal`) with `l`'s value, so the leaf's open comparison identifies the two
  (`openEq_of_valuation_eq`) and the leaf covers `l` (`irreducibleCover_isSome`).
* **The rule's case**: `l` has the value of the rule's left side under the case's instance, which
  is the value of the rule's right side (`SymbolVariants.Sound`), which is `r`'s; so the leaf
  equates `l` with `r`.

Both contradict the leaf, so one of the equations the case reads fails there (`SplitFails`,
`splitFails_of_leaf`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-- **An irreducible application of the context with the value of a term covers it**
(`irreducibleCover`): the cover looks for one. -/
theorem irreducibleCover_isSome {T : GTheory Sig} {ctx : Ctx Sig}
    {res : Sig.GTermPattern → Sig.GTermPattern} {a : Sig.GTermPattern} {f : Sig.FunSym}
    {ps : List Sig.GTermPattern} (hp : Constraint.irreducible (.func f ps) ∈ ctx)
    (h : sameValue T (res a) (res (.func f ps)) = true) :
    (irreducibleCover T (irreducibles ctx) res a).isSome = true := by
  unfold irreducibleCover
  rw [List.find?_isSome]
  exact ⟨.func f ps, List.mem_filterMap.mpr ⟨_, hp, rfl⟩, h⟩

/-- **At a leaf, a recorded split of an equation that fails lists, in each of its cases, an
equation that fails** (`SplitsFailAt`), where the side is an application of a ground rule's head
that no irreducible pattern of the leaf covers: were every listed equation to hold, the table's
identity case would cover the side, and the rule's case would equate the two sides. -/
theorem splitFails_of_leaf {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {G : GroundRules Sig.toGTermSignature} {B : Sig.FunSym → Bool}
    (hG : GroundHeads registry.theory G B) (hgen : Normalization.Generic registry.theory.normTerm)
    (hsh : Passes ShapeTest.scope ctx) (hfaith : OpenNamesFaithful registry ctx) :
    SplitsFailAt registry ctx G := by
  intro l r horient hne hlr ⟨r₀, hr₀, as, hl, hlen⟩ hcov defs eqs f args v θ hc
  by_contra hall
  have hall' : ∀ g ∈ defs ++ eqs, equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) g.1 g.2 = true := by
    intro g hg
    cases h : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) g.1 g.2
    · exact absurd ⟨g, hg, h⟩ hall
    · rfl
  -- the listed equations hold under the leaf's valuation
  have hE : ∀ g ∈ defs ++ eqs, g.1.evalT registry.theory (valuation registry ctx) =
      g.2.evalT registry.theory (valuation registry ctx) :=
    fun g hg => normTerm_eval_eq_of_equated (hall' g hg)
  -- the case is one of the rule's table
  obtain ⟨hf, hn⟩ := hc.headed r₀.head as.length (by rw [hl]; rfl)
  subst hf
  obtain ⟨V, hV, hv⟩ := hc.table
  rw [← hn, hlen, (hG.ruleHead r₀ hr₀).2.2] at hV
  cases hV
  -- what the leaf's comparisons read
  have hpass := passes_of_eqTerm hsh horient
  have hdefs : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      PatWithin (openBase registry ctx) (usedNames registry ctx) a ∧
        PatWithin (openBase registry ctx) (usedNames registry ctx) b := fun a b h =>
    ⟨patWithin_of_constraintArgs registry h (by simp [constraintArgs, formulaArgs]),
      patWithin_of_constraintArgs registry h (by simp [constraintArgs, formulaArgs])⟩
  have hside : ∀ {a b : Sig.GTermPattern},
      (Constraint.eqTerm a b ∈ readCtx ctx ∨ Constraint.eqTerm b a ∈ readCtx ctx) →
      PatWithin (openBase registry ctx) (usedNames registry ctx) a ∧
        PatWithin (openBase registry ctx) (usedNames registry ctx) b := by
    intro a b h
    rcases h with h | h
    · exact ⟨patWithin_of_mem_readCtx registry h (by simp [Constraint.eqTerm, constraintArgs,
          formulaArgs]),
        patWithin_of_mem_readCtx registry h (by simp [Constraint.eqTerm, constraintArgs,
          formulaArgs])⟩
    · exact ⟨patWithin_of_mem_readCtx registry h (by simp [Constraint.eqTerm, constraintArgs,
          formulaArgs]),
        patWithin_of_mem_readCtx registry h (by simp [Constraint.eqTerm, constraintArgs,
          formulaArgs])⟩
  have hlw := (hside horient).1
  have hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      l = l := by rw [resolveN_ctxDefs_eq_resolvedIn]; exact hlr
  -- `l` has the value of the head applied to the case's argument patterns under `θ`
  have hlenv : args.length = v.args.length := by
    simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [← hn, hlen]
    rcases hv with rfl | rfl <;> simp
  have hargs : args.map (fun a => registry.theory.normTerm (a.eval (valuation registry ctx))) =
      v.args.map (fun p => registry.theory.normTerm ((p.subst θ).eval (valuation registry ctx))) := by
    refine List.ext_getElem (by simp [hlenv]) fun i h₁ h₂ => ?_
    have hi1 : i < args.length := by simpa using h₁
    have hi2 : i < v.args.length := by simpa using h₂
    simp only [List.getElem_map]
    have hmem : (args[i]'hi1, v.args[i]'hi2) ∈ args.zip v.args :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hi1, hi2], by simp⟩
    rcases hc.arguments _ hmem with he | hj
    · simp only at he
      rw [he]
    · exact hj _ hE
  have hlval : l.evalT registry.theory (valuation registry ctx) =
      registry.theory.normTerm (.func r₀.head
        (v.args.map fun p => (p.subst θ).eval (valuation registry ctx))) := by
    rw [hc.side _ hE]
    unfold GTermPattern.evalT
    rw [GTermPattern.eval_func]
    apply registry.theory.normFunc_congr
    simpa [List.map_map, Function.comp_def] using hargs
  simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · -- the rule's case: `l` has the value of the right side, which is `r`'s
    have hsound := (hG.sound r₀ hr₀) { args := r₀.args, result := r₀.rhs }
      (by simp [GroundRules.ruleVariants]) (fun m => (θ m).eval (valuation registry ctx))
      (fun e he => by simp at he)
    have hlrhs : l.evalT registry.theory (valuation registry ctx) =
        (r₀.rhs.subst θ).evalT registry.theory (valuation registry ctx) := by
      rw [hlval]
      unfold GTermPattern.evalT
      simp only [GTermPattern.eval_subst] at hsound ⊢
      exact hsound
    rcases hc.result with he | hj
    · obtain ⟨c, hcr⟩ := hG.rhs r₀ hr₀
      simp only [hcr, GTermPattern.subst_func, List.map_nil, GTermPattern.func.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have hrh : G.isRhsHead r₀.head = true := by
        unfold GroundRules.isRhsHead
        exact List.any_eq_true.mpr ⟨r₀, hr₀, by simp [hcr, GRewriteRule.rhsHead?]⟩
      have := (hG.rhsHead _ hrh).2.1
      rw [G.hasRule_of_mem hr₀] at this
      cases this
    · have hlr' : l.evalT registry.theory (valuation registry ctx) =
          r.evalT registry.theory (valuation registry ctx) :=
        hlrhs.trans (hj _ hE)
      have hrw := (hside horient).2
      have hopen := openEq_of_valuation_eq hgen hsh hfaith hdefs
        (GTermPattern.constructorOnly_of_scope hpass.1)
        (GTermPattern.constructorOnly_of_scope hpass.2) hlw hrw hlr'
      rw [← ctxDefs_readCtx] at hopen
      simp [equated, hopen] at hne
  · -- the identity case: an irreducible application of the head has `l`'s value
    obtain ⟨p, hp, hph, hj⟩ := hc.normal (GroundRules.bareApp r₀.head r₀.args.length) (by simp)
    obtain ⟨ps, rfl⟩ := hph _ _ rfl
    have hpj := hj _ hE
    have hlp : l.evalT registry.theory (valuation registry ctx) =
        (GTermPattern.func r₀.head ps).evalT registry.theory (valuation registry ctx) := by
      rw [hlval, hpj]
      unfold GTermPattern.evalT GroundRules.bareApp
      simp [List.map_map, Function.comp_def]
    have hpp : (Constraint.irreducible (.func r₀.head ps) : Constraint Sig).passes
        ShapeTest.scope = true := hsh _ hp
    have hpsc : (GTermPattern.func r₀.head ps).passes ShapeTest.scope = true := by
      simpa [Constraint.passes] using hpp
    have hopen := openEq_of_valuation_eq hgen hsh hfaith hdefs
      (GTermPattern.constructorOnly_of_scope hpass.1)
      (GTermPattern.constructorOnly_of_scope hpsc) hlw
      (patWithin_of_constraintArgs registry hp (by simp [constraintArgs])) hlp
    have hsame : sameValue registry.theory
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          (.func r₀.head ps)) = true := by
      unfold sameValue
      rw [resolveN_func_map, hres, hl] at hopen ⊢
      simp [patHead, hopen]
    have := irreducibleCover_isSome hp hsame
    rw [hcov] at this
    cases this

end Tamalean.Core.Refutation.Search
