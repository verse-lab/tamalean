import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Normalized.FormulaInstSound
import Tamalean.Core.Normalized.NodeSound

/-!
# Substituting a definition: the proofs

The soundness of `Reduction.substitute` (`checkSubstituteReduction_sound`), for every carrier.

Take a valuation under which the metavariable `?x` and the pattern `t` have one value up to the
normalizer: what a context's equation of the two says.  Then the substitution of `t` for `?x`
sends every metavariable to a pattern of its own value, up to the normalizer (`substAt_eval`), and
so a pattern with `?x` replaced keeps its value up to the normalizer (`subst_substAt_eval`, by the
congruence of normalization, `normTerm_eval_congr`).  Every constraint is read up to the
normalizer, so each holds exactly when it does with `?x` replaced
(`Constraint.substitute_holds`):

* a fact, a sort condition, a chain's terms: through that lemma;
* a formula: by the substitution lemma of formulas (`NNFFormula.evalT_subst`), which asks that no
  binder captures the replacement; a formula in which one would is left as it is;
* a node: parameter by parameter, a parameter beyond the instance standing for itself;
* the normal-form condition: when the instance of `t` under normal forms is a normal form
  (`evalNormal_sound`), it is the normal form of `?x`'s value, so the two patterns have one
  instance under the normal forms of the valuation's values; otherwise the constraint is left
  as it is.

The realization keeps its valuations and its provider assignment.  The case of the reduction
says exactly what the context says (`checkSubstituteReduction_iff`): the same valuations realize
both, since the defining equation stays.

The code they are about is in `Substitute.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## A pattern with a metavariable replaced by a pattern of its value -/

/-- **The substitution sends every metavariable to a pattern of its own value**, up to the
normalizer, under a valuation that gives `t` the value of `?x`. -/
theorem substAt_eval (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x)) (y : TermMetaId) :
    T.normTerm ((substAt x t y).eval tv) = T.normTerm (tv y) := by
  unfold substAt
  by_cases hy : y = x
  · rw [ite_eq_left hy, hy]
    exact h
  · rw [ite_eq_right hy, GTermPattern.eval_metaVar]

/-- **A pattern with `?x` replaced by `t` keeps its value**, up to the normalizer.  For every
carrier: it rests on the congruence of normalization (`normTerm_eval_congr`). -/
theorem subst_substAt_eval (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (p : Sig.GTermPattern) :
    T.normTerm ((p.subst (substAt x t)).eval tv) = T.normTerm (p.eval tv) := by
  rw [GTermPattern.eval_subst]
  exact normTerm_eval_congr T p fun y _ => substAt_eval T h y

/-- The same, for a fact pattern. -/
theorem evalT_subst_substAt (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (F : GFactPattern Sig) : (F.subst (substAt x t)).evalT T tv = F.evalT T tv := by
  rw [show (F.subst (substAt x t)).evalT T tv = F.evalT T (fun y => (substAt x t y).eval tv) by
    unfold GFactPattern.evalT; rw [GFactPattern.eval_subst]]
  exact GFactPattern.evalT_congr_normal T F fun y _ => substAt_eval T h y

/-- The same, for a sort condition. -/
theorem condition_subst_substAt (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (c : GTermCondition Sig.toGTermSignature) :
    (c.subst (substAt x t)).evalT T tv ↔ c.evalT T tv := by
  cases c with
  | isFresh p =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [subst_substAt_eval T h p]
  | isConst p =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [subst_substAt_eval T h p]

/-! ## A formula -/

/-- **A formula with `?x` replaced by `t` holds exactly when it does**: it is the formula itself
(the defining equation, or one in which a binder would capture the replacement), or its value is
the formula's under the normal forms of the valuation's values (`NNFFormula.evalT_subst`), which
is its value (`NNFFormula.evalT_normalizeTv`). -/
theorem substFormula_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) {tv : Sig.TermValuation}
    {x : TermMetaId} {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (iv : TimeValuation) (φ : NNFFormula Sig) :
    (substFormula x t φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  unfold substFormula
  split
  · exact Iff.rfl
  · split
    · rename_i hcf
      rw [NNFFormula.evalT_subst T dt φ (substAt x t) id tv iv hcf,
        show (fun y => T.normTerm ((substAt x t y).eval tv)) = fun y => T.normTerm (tv y) from
          funext (substAt_eval T h)]
      exact (NNFFormula.evalT_normalizeTv T dt φ tv iv).symm
    · exact Iff.rfl

/-! ## A node -/

/-- **A parameter of a node with `?x` replaced keeps its value**, up to the normalizer: its
pattern has `?x` replaced, and a parameter beyond the instance stands for itself in both. -/
theorem Node.subst_σ_eval (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x)) (n : Node Sig)
    (m : TermMetaId) :
    T.normTerm (((n.subst (substAt x t)).σ m).eval tv) = T.normTerm ((n.σ m).eval tv) := by
  simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.inst[m.val]? with
  | none => rfl
  | some p => exact subst_substAt_eval T h p

/-- **A node with `?x` replaced in its instance holds exactly when it does**: the step fires the
same rule, and agrees with the two instances at every parameter alike. -/
theorem node_subst_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s (n.subst (substAt x t))).holds registry dt tv iv π ↔
      (Constraint.node s n).holds registry dt tv iv π := by
  simp only [Constraint.holds]
  refine exists_congr fun hs => and_congr_right fun _ => forall₂_congr fun p _ => ?_
  rw [Node.subst_σ_eval registry.theory h n p]

/-! ## The normal-form condition -/

/-- **The normal-form condition with `?x` replaced by `t`**, when the instance of `t` under
normal forms is a normal form (`evalNormal`): that instance is then the normal form of `?x`'s
value, so the pattern and the pattern with `?x` replaced have one instance under the normal forms
of the valuation's values, which is all the condition reads. -/
theorem irreducible_subst (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (hn : evalNormal T t = true) (p : Sig.GTermPattern) :
    Irreducible T (p.subst (substAt x t)) tv ↔ Irreducible T p tv := by
  have ht : t.eval (normVal T tv) = normVal T tv x := by
    rw [← evalNormal_sound T (fun y => T.normTerm_idempotent (tv y)) t hn, normTerm_eval_normVal]
    exact h
  have hsub : (p.subst (substAt x t)).eval (fun y => T.normTerm (tv y)) =
      p.eval (fun y => T.normTerm (tv y)) := by
    rw [GTermPattern.eval_subst]
    refine GTermPattern.eval_congr p fun y _ => ?_
    unfold substAt
    by_cases hy : y = x
    · rw [ite_eq_left hy, hy]
      exact ht
    · rw [ite_eq_right hy, GTermPattern.eval_metaVar]
  unfold Irreducible
  rw [hsub]

/-! ## A constraint, and the reduction -/

/-- **A constraint with `?x` replaced by `t` holds exactly when it does**, under a valuation that
gives `t` the value of `?x` up to the normalizer, with the same valuations and provider
assignment. -/
theorem Constraint.substitute_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) (c : Constraint Sig) :
    (c.substitute registry.theory x t).holds registry dt tv iv π ↔
      c.holds registry dt tv iv π := by
  cases c with
  | formula φ => exact substFormula_evalT registry.theory dt h iv φ
  | frPremise n s =>
      simp only [Constraint.substitute, Constraint.holds]
      rw [show GFactPattern.Fr (n.subst (substAt x t)) =
          (GFactPattern.Fr n).subst (substAt x t) from rfl,
        evalT_subst_substAt registry.theory h]
  | factInState F s =>
      simp only [Constraint.substitute, Constraint.holds, evalT_subst_substAt registry.theory h]
  | premiseAt F s =>
      simp only [Constraint.substitute, Constraint.holds, evalT_subst_substAt registry.theory h]
  | termCondition c => exact condition_subst_substAt registry.theory h c
  | ruleAt r s => exact Iff.rfl
  | conclusionAt F s =>
      simp only [Constraint.substitute, Constraint.holds, evalT_subst_substAt registry.theory h]
  | kdChain a c b s =>
      simp only [Constraint.substitute, Constraint.holds, GTermPattern.evalT]
      rw [subst_substAt_eval registry.theory h a, subst_substAt_eval registry.theory h b]
  | node s n => exact node_subst_holds registry dt h iv s n
  | edge s k u l => exact Iff.rfl
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · rename_i hn
        exact irreducible_subst registry.theory h hn p
      · exact Iff.rfl

/-- The defining equation, in either orientation, is left as it is. -/
theorem Constraint.substitute_definition (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) :
    (Constraint.eqTerm (.metaVar x) t).substitute T x t = Constraint.eqTerm (.metaVar x) t ∧
      (Constraint.eqTerm t (.metaVar x)).substitute T x t = Constraint.eqTerm t (.metaVar x) := by
  constructor <;> simp [Constraint.substitute, Constraint.eqTerm, substFormula, definesAt]

/-- EXPERIMENT: the shared form holds exactly when the constraint does. -/
theorem Constraint.substituteShared_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) (c : Constraint Sig) :
    (c.substituteShared registry.theory x t).holds registry dt tv iv π ↔
      c.holds registry dt tv iv π := by
  unfold Constraint.substituteShared
  split
  · exact Constraint.substitute_holds registry dt h iv c
  · exact Iff.rfl

/-- EXPERIMENT: the shared form leaves the defining equation as it is. -/
theorem Constraint.substituteShared_definition (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) :
    (Constraint.eqTerm (.metaVar x) t).substituteShared T x t = Constraint.eqTerm (.metaVar x) t ∧
      (Constraint.eqTerm t (.metaVar x)).substituteShared T x t =
        Constraint.eqTerm t (.metaVar x) := by
  have h := Constraint.substitute_definition T x t
  constructor
  · unfold Constraint.substituteShared; split
    · exact h.1
    · rfl
  · unfold Constraint.substituteShared; split
    · exact h.2
    · rfl

/-- EXPERIMENT: where no constraint mentions `?x`, the map changes nothing. -/
theorem substituteCtx?_none (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    ∀ ctx : Ctx Sig, substituteCtx? T x t ctx = none →
      ctx.map (Constraint.substituteShared T x t) = ctx
  | [], _ => rfl
  | c :: cs, h => by
      simp only [substituteCtx?] at h
      split at h
      · cases h
      · rename_i hcs
        split at h
        · cases h
        · rename_i hc
          simp only [List.map_cons, substituteCtx?_none T x t cs hcs]
          congr 1
          unfold Constraint.substituteShared
          rw [ite_eq_right hc]

/-- EXPERIMENT: the shared form is the map. -/
theorem substituteCtx?_some (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    ∀ (ctx r : Ctx Sig), substituteCtx? T x t ctx = some r →
      r = ctx.map (Constraint.substituteShared T x t)
  | [], _, h => by simp [substituteCtx?] at h
  | c :: cs, r, h => by
      simp only [substituteCtx?] at h
      split at h
      · rename_i cs' hcs
        simp only [Option.some.injEq] at h
        subst h
        simp only [List.map_cons, substituteCtx?_some T x t cs cs' hcs]
      · rename_i hcs
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h
          subst h
          simp only [List.map_cons, substituteCtx?_none T x t cs hcs]
          congr 1
          unfold Constraint.substituteShared
          rw [ite_eq_left hc]
        · cases h

/-- EXPERIMENT: the context with its unchanged tail shared is the mapped context. -/
theorem substituteCtx_eq_map (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) :
    substituteCtx T x t ctx = ctx.map (Constraint.substituteShared T x t) := by
  unfold substituteCtx
  cases h : substituteCtx? T x t ctx with
  | none => simp only [Option.getD_none, substituteCtx?_none T x t ctx h]
  | some r => simp only [Option.getD_some, substituteCtx?_some T x t ctx r h]

/-- **The two shapes of the reduction's case**: for an equation the context records, the context
with `?x` replaced by `t` in every constraint (`Constraint.substitute`, which leaves the defining
equation as it is); for an equation the context has below argument-wise symbols (`ctxEqPairs`),
the same behind the equation of `?x` with `t`. -/
theorem checkSubstituteReduction_cases {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {ctxs : List (Ctx Sig)}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs) :
    (ctxs = [ctx.map (Constraint.substituteShared registry.theory x t)] ∧
        (Constraint.eqTerm (.metaVar x) t ∈ ctx ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx)) ∨
      (ctxs = [Constraint.eqTerm (.metaVar x) t ::
          ctx.map (Constraint.substituteShared registry.theory x t)] ∧
        ((GTermPattern.metaVar x, t) ∈ ctxEqPairs registry.theory ctx ∨
          (t, GTermPattern.metaVar x) ∈ ctxEqPairs registry.theory ctx)) := by
  unfold checkSubstituteReduction at hred
  simp only [substituteCtx_eq_map] at hred
  split_ifs at hred with hocc hdirect hbelow
  · simp only [Option.some.injEq] at hred
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hdirect
    exact .inl ⟨hred.symm, hdirect⟩
  · simp only [Option.some.injEq] at hred
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hbelow
    simp only [Bool.or_eq_true, decide_eq_true_eq] at heq
    refine .inr ⟨hred.symm, ?_⟩
    rcases heq with rfl | rfl
    · exact .inl he
    · exact .inr he

/-- **The case of `substitute x t` says what the context says**: a valuation realizes it exactly
when it realizes the context, with the same provider assignment.  The defining equation stays, so
nothing is forgotten. -/
theorem checkSubstituteReduction_iff (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {ctxs : List (Ctx Sig)}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∃ ctx', ctxs = [ctx'] ∧
      ((∀ c ∈ ctx', c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
  -- under a valuation of the equation, the mapped context holds exactly when the context does
  have hmap : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) →
      ((∀ c ∈ ctx.map (Constraint.substituteShared registry.theory x t),
          c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
    intro h
    constructor
    · intro hall c hc
      exact (Constraint.substituteShared_holds registry dt h iv c).mp
        (hall _ (List.mem_map_of_mem hc))
    · intro hall c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact (Constraint.substituteShared_holds registry dt h iv c0).mpr (hall c0 hc0)
  have hself := Constraint.substituteShared_definition registry.theory x t
  rcases checkSubstituteReduction_cases hred with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · -- an equation the context records: it is in the case too, as it is
    refine ⟨_, rfl, fun hall => ?_, fun hall => ?_⟩
    · have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
        rcases hm with hm | hm
        · have := hall _ (List.mem_map_of_mem hm)
          rw [hself.1] at this
          exact ((eqTerm_holds_iff registry dt tv iv _ _).mp this).symm
        · have := hall _ (List.mem_map_of_mem hm)
          rw [hself.2] at this
          exact (eqTerm_holds_iff registry dt tv iv _ _).mp this
      exact (hmap hdef).mp hall
    · have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
        rcases hm with hm | hm
        · exact ((eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ hm)).symm
        · exact (eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ hm)
      exact (hmap hdef).mpr hall
  · -- an equation the context has below argument-wise symbols: the case states it
    refine ⟨_, rfl, fun hall => ?_, fun hall c hc => ?_⟩
    · have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) :=
        ((eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ List.mem_cons_self)).symm
      exact (hmap hdef).mp fun c hc => hall c (List.mem_cons_of_mem _ hc)
    · have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
        rcases hm with hm | hm
        · exact (ctxEqPairs_sound registry hall _ hm).symm
        · exact ctxEqPairs_sound registry hall _ hm
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (eqTerm_holds_iff registry dt tv iv _ _).mpr hdef.symm
      · exact (hmap hdef).mpr hall c hc

/-- **`substitute` soundness**: the valuations that realize the context realize its one case,
with the same provider assignment. -/
theorem checkSubstituteReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (x : TermMetaId) (t : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkSubstituteReduction registry ctx x t = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨ctx', rfl, hiff⟩ := checkSubstituteReduction_iff (π := π) registry hred tv iv
  exact ⟨ctx', List.mem_singleton_self _, tv, iv, π, hπ, hiff.mpr henv⟩

end Tamalean.Core.Refutation.Checker
