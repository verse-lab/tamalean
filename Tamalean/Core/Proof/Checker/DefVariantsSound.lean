import Tamalean.Engine.Proof.Checker.DefVariants
import Tamalean.Core.Proof.Checker.SolveForSound

/-!
# The variants of a definition: the proofs

The soundness of `Reduction.defVariants`, in the form that extends the valuation
(`defVariants_extends`); that a realized context has a realized case follows
(`checkDefVariantsReduction_sound`).

It is the soundness of `Reduction.variants` on the same equation (`variants_extends`): the two
reductions take the same variants and the same new metavariables, and a case of `defVariants` has
what the case of `variants` for that variant adds, the equation of the variant's result with `?x`
(which `variants` leaves out where the result is the application itself: there it is the
definition, read after the context's definitions), and the context without the definition.  So
the valuation that extends the context's to the case of `variants` extends it to the case of
`defVariants`.  The code they are about is in `DefVariants.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- An equation the context records is one of its equations split along argument-wise heads. -/
theorem mem_ctxEqPairs_of_mem (T : GTheory Sig) {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    (h : Constraint.eqTerm a b ∈ ctx) : (a, b) ∈ ctxEqPairs T ctx := by
  unfold ctxEqPairs
  exact List.mem_flatMap.mpr ⟨_, h, List.mem_cons_self ..⟩

/-- **`defVariants`, extending the valuation**: `variants t ?x` has a case in the extending form
(`variants_extends`), for a variant that is not pruned; the valuation that realizes it realizes
the case of `defVariants` for that variant.  The equation of the variant's result with `?x` is
the one `variants` adds, or, where the result is the application itself, the definition: it holds
under the extended valuation, which realizes the context. -/
theorem defVariants_extends (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkDefVariantsReduction registry next ctx x t = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkDefVariantsReduction at hred
  dsimp only at hred
  split_ifs at hred with hmem
  obtain ⟨c₀, hc₀, he₀⟩ := List.any_eq_true.mp hmem
  split at hred
  case h_2 => simp at hred
  rename_i f args hl
  split at hred
  case h_2 => simp at hred
  rename_i V hV
  simp only [Option.some.injEq] at hred
  subst hred
  -- the split that keeps the definition applies, with the same variants and metavariables
  have hpair : (ctxEqPairs registry.theory ctx).any
      (fun e => decide (e = (t, .metaVar x)) || decide (e = (.metaVar x, t))) = true := by
    rw [List.any_eq_true]
    have he := he₀
    simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at he
    rcases he with rfl | rfl
    · exact ⟨_, mem_ctxEqPairs_of_mem registry.theory hc₀, by simp⟩
    · exact ⟨_, mem_ctxEqPairs_of_mem registry.theory hc₀, by simp⟩
  have hold : checkVariantsReduction registry next ctx t (.metaVar x) = some
      ((V.cases.filter fun c => !variantPruned registry.theory
          (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
            (atomMetas ctx)) args c).map
        fun c => variantBranch registry.theory
          (max next.term (metaCeil (args.flatMap (·.metas) ++
            (GTermPattern.metaVar x : Sig.GTermPattern).metas)))
          args (.func f args) (.metaVar x) c next ctx) := by
    unfold checkVariantsReduction
    rw [ite_eq_left hpair]
    simp only [hl, hV]
  obtain ⟨c', hc', -, -, -, tv', iv', htv, hiv, hholds⟩ :=
    variants_extends registry hnext hold henv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have hctx : ∀ y ∈ ctx, y.holds registry dt tv' iv' π := fun y hy =>
    hholds y (List.mem_append_right _ hy)
  refine ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  refine CaseExtends.append_agree (hnext.of_subset fun _ h => (List.mem_filter.mp h).1)
    (fun y hy => henv y (List.mem_filter.mp hy).1) htv hiv fun y hy => ?_
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with ((hy | hy) | hy) | rfl
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hy))))
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hy))))
  · exact hholds y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy)))
  · -- the equation of the result with `?x`
    by_cases hside : (c.result.subst (variantSubst registry.theory
        (max next.term (metaCeil (args.flatMap (·.metas) ++
          (GTermPattern.metaVar x : Sig.GTermPattern).metas))) c.args args)) = .func f args
    · -- the application itself: the definition, read after the context's definitions
      have hres := resolveN_sound registry.theory tv' (ctxDefs_sound registry hctx)
        ((ctxDefs registry.theory ctx).length + 1) t
      rw [eqTerm_holds_iff, hside, ← hl, hres]
      exact (isEquationOf_holds registry dt iv' he₀).mp (hctx c₀ hc₀)
    · exact hholds _ (List.mem_append_left _ (List.mem_append_right _ (by
        rw [ite_eq_right hside]
        exact List.mem_singleton_self _)))

/-- **`defVariants` soundness**: a realized context has a realized case
(`defVariants_extends`). -/
theorem checkDefVariantsReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkDefVariantsReduction registry next ctx x t = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (defVariants_extends registry hnext hred henv)

end Tamalean.Core.Refutation.Checker
