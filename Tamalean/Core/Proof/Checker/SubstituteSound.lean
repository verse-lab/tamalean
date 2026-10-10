import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Normalized.FormulaInstSound
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Proof.Constraints.Extending

/-!
# Substituting a definition: the proofs

The soundness of `Reduction.substitute`, for every carrier, in the form that extends the valuation
(`substitute_extends`); that a realized context has a realized case follows
(`checkSubstituteReduction_sound`).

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

The case is not the context with constraints added, so that its ceilings are at least the
context's is proved of it (`substitute_ceil`): a constraint with `?x` replaced keeps its slots,
and its metavariables but `?x`, which stays in the defining equation.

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
  | chain s k u l => exact Iff.rfl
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

/-- **The two shapes of the reduction's case**: for an equation the context records, the context
with `?x` replaced by `t` in every constraint (`Constraint.substitute`, which leaves the defining
equation as it is); for an equation the context has below argument-wise symbols (`ctxEqPairs`),
the same behind the equation of `?x` with `t`. -/
theorem checkSubstituteReduction_cases {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {ctxs : List (Ctx Sig)}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs) :
    (ctxs = [ctx.map (Constraint.substitute registry.theory x t)] ∧
        (Constraint.eqTerm (.metaVar x) t ∈ ctx ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx)) ∨
      (ctxs = [Constraint.eqTerm (.metaVar x) t ::
          ctx.map (Constraint.substitute registry.theory x t)] ∧
        ((GTermPattern.metaVar x, t) ∈ ctxEqPairs registry.theory ctx ∨
          (t, GTermPattern.metaVar x) ∈ ctxEqPairs registry.theory ctx)) := by
  unfold checkSubstituteReduction at hred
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
      ((∀ c ∈ ctx.map (Constraint.substitute registry.theory x t),
          c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
    intro h
    constructor
    · intro hall c hc
      exact (Constraint.substitute_holds registry dt h iv c).mp
        (hall _ (List.mem_map_of_mem hc))
    · intro hall c hc
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      exact (Constraint.substitute_holds registry dt h iv c0).mpr (hall c0 hc0)
  have hself := Constraint.substitute_definition registry.theory x t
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

/-! ## The ceilings of the case -/

/-- A metavariable of a pattern that the substitution keeps is one of the substituted pattern. -/
theorem mem_metas_subst_self {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (hσ : m ∈ (σ m).metas) : ∀ p : Sig.GTermPattern, m ∈ p.metas → m ∈ (p.subst σ).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h
      subst h
      simpa using hσ
  | concrete t => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at h
      obtain ⟨a, ha, hm⟩ := h
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hm⟩

theorem fact_mem_metas_subst_self {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (hσ : m ∈ (σ m).metas) (F : GFactPattern Sig) (h : m ∈ F.metas) :
    m ∈ (F.subst σ).metas := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.subst, GFactPattern.metas_In, GFactPattern.metas_Out,
        GFactPattern.metas_Fr, GFactPattern.metas_KD, GFactPattern.metas_KU] at h ⊢
      exact mem_metas_subst_self hσ p h
  | ProtoFact s args =>
      simp only [GFactPattern.subst, GFactPattern.metas_ProtoFact, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨a, ha, hm⟩ := h
      exact ⟨_, ⟨a, ha, rfl⟩, mem_metas_subst_self hσ a hm⟩

theorem action_mem_metas_subst_self {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (hσ : m ∈ (σ m).metas) (A : GActionPattern Sig) (h : m ∈ A.metas) :
    m ∈ (A.subst σ).metas := by
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.subst, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at h ⊢
      exact mem_metas_subst_self hσ p h
  | ProtoAction s args =>
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨a, ha, hm⟩ := h
      exact ⟨_, ⟨a, ha, rfl⟩, mem_metas_subst_self hσ a hm⟩

/-- A metavariable of a formula that the substitution keeps, and every binder's shadowing of it
keeps, is one of the substituted formula. -/
theorem formula_mem_termMetas_subst_self {m : TermMetaId} :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      m ∈ (σ m).metas → m ∈ φ.termMetas → m ∈ (φ.subst σ ρ).termMetas
  | .tt, _, _, _, h | .ff, _, _, _, h => by
      simp [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] at h
  | .atom b a, σ, ρ, hσ, h => by
      have hatom : m ∈ a.toTrace.termMetas → m ∈ (a.subst σ ρ).toTrace.termMetas := by
        intro h
        cases a with
        | action A i =>
            simp only [FormulaAtom.toTrace, TraceFormula.termMetas, FormulaAtom.subst] at h ⊢
            exact action_mem_metas_subst_self hσ A h
        | tLt i j | tEq i j =>
            simp [FormulaAtom.toTrace, TraceFormula.termMetas] at h
        | mEq p q =>
            simp only [FormulaAtom.toTrace, TraceFormula.termMetas, FormulaAtom.subst,
              List.mem_append] at h ⊢
            exact h.imp (mem_metas_subst_self hσ p) (mem_metas_subst_self hσ q)
      cases b <;>
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
          NNFFormula.subst] using hatom (by
            simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using h)
  | .and l r, σ, ρ, hσ, h | .or l r, σ, ρ, hσ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append, NNFFormula.subst] at h ⊢
      exact h.imp (formula_mem_termMetas_subst_self l σ ρ hσ)
        (formula_mem_termMetas_subst_self r σ ρ hσ)
  | .allM s x b, σ, ρ, hσ, h | .exM s x b, σ, ρ, hσ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.subst] at h ⊢
      refine formula_mem_termMetas_subst_self b (shadowT σ x) ρ ?_ h
      unfold shadowT
      split
      · rename_i hmx
        subst hmx
        simp
      · exact hσ
  | .allT i b, σ, ρ, hσ, h | .exT i b, σ, ρ, hσ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.subst] at h ⊢
      exact formula_mem_termMetas_subst_self b σ (shadowI ρ i) hσ h

/-- A slot of a formula that the renaming keeps, and every binder's shadowing of it keeps, is one
of the substituted formula. -/
theorem formula_mem_timeMetas_subst_self {y : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      ρ y = y → y ∈ φ.timeMetas → y ∈ (φ.subst σ ρ).timeMetas
  | .tt, _, _, _, h | .ff, _, _, _, h => by
      simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] at h
  | .atom b a, σ, ρ, hρ, h => by
      have hatom : y ∈ a.toTrace.timeMetas → y ∈ (a.subst σ ρ).toTrace.timeMetas := by
        intro h
        cases a with
        | action A i =>
            simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, FormulaAtom.subst,
              List.mem_singleton] at h ⊢
            subst h
            exact hρ.symm
        | tLt i j | tEq i j =>
            simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, FormulaAtom.subst,
              List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with rfl | rfl
            · exact .inl hρ.symm
            · exact .inr hρ.symm
        | mEq p q => simp [FormulaAtom.toTrace, TraceFormula.timeMetas] at h
      cases b <;>
        simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
          NNFFormula.subst] using hatom (by
            simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using h)
  | .and l r, σ, ρ, hρ, h | .or l r, σ, ρ, hρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        List.mem_append, NNFFormula.subst] at h ⊢
      exact h.imp (formula_mem_timeMetas_subst_self l σ ρ hρ)
        (formula_mem_timeMetas_subst_self r σ ρ hρ)
  | .allM s x b, σ, ρ, hρ, h | .exM s x b, σ, ρ, hρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.subst] at h ⊢
      exact formula_mem_timeMetas_subst_self b (shadowT σ x) ρ hρ h
  | .allT i b, σ, ρ, hρ, h | .exT i b, σ, ρ, hρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.subst] at h ⊢
      refine formula_mem_timeMetas_subst_self b σ (shadowI ρ i) ?_ h
      unfold shadowI
      split
      · rename_i hyi
        exact hyi.symm
      · exact hρ

/-- `substAt x t` keeps every metavariable but `?x`. -/
theorem mem_metas_substAt {x m : TermMetaId} {t : Sig.GTermPattern} (hmx : m ≠ x) :
    m ∈ (substAt x t m).metas := by
  simp [substAt, hmx]

/-- **A metavariable of a constraint other than `?x` is one of the constraint with `?x`
replaced.** -/
theorem Constraint.mem_termMetas_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {m : TermMetaId} (hm : m ∈ c.termMetas)
    (hmx : m ≠ x) : m ∈ (c.substitute T x t).termMetas := by
  have hσ := mem_metas_substAt (t := t) hmx
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.termMetas, substFormula] at hm ⊢
      split_ifs
      · exact hm
      · exact formula_mem_termMetas_subst_self φ _ id hσ hm
      · exact hm
  | frPremise n s =>
      simp only [Constraint.substitute, Constraint.termMetas] at hm ⊢
      exact mem_metas_subst_self hσ n hm
  | factInState F s | premiseAt F s | conclusionAt F s =>
      simp only [Constraint.substitute, Constraint.termMetas] at hm ⊢
      exact fact_mem_metas_subst_self hσ F hm
  | termCondition cond =>
      cases cond <;>
        simp only [Constraint.substitute, Constraint.termMetas, GTermCondition.subst,
          GTermCondition.metas] at hm ⊢ <;>
        exact mem_metas_subst_self hσ _ hm
  | ruleAt r s => simp [Constraint.termMetas] at hm
  | kdChain a c b s =>
      simp only [Constraint.substitute, Constraint.termMetas, List.mem_append] at hm ⊢
      exact hm.imp (mem_metas_subst_self hσ a) (mem_metas_subst_self hσ b)
  | node s n =>
      simp only [Constraint.substitute, Constraint.termMetas, Node.metas, List.mem_flatMap]
        at hm ⊢
      obtain ⟨p, hp, hmp⟩ := hm
      refine ⟨p, hp, ?_⟩
      simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map] at hmp ⊢
      cases h : n.inst[p.val]? with
      | none => rw [h] at hmp; simpa using hmp
      | some q => rw [h] at hmp; simpa using mem_metas_subst_self hσ q hmp
  | edge s k u l | chain s k u l => simp [Constraint.termMetas] at hm
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · simp only [Constraint.termMetas] at hm ⊢
        exact mem_metas_subst_self hσ p hm
      · exact hm

/-- **A slot of a constraint is one of the constraint with `?x` replaced.** -/
theorem Constraint.mem_timeMetas_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {y : TimeMetaId} (hy : y ∈ c.timeMetas) :
    y ∈ (c.substitute T x t).timeMetas := by
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.timeMetas, substFormula] at hy ⊢
      split_ifs
      · exact hy
      · exact formula_mem_timeMetas_subst_self φ _ id rfl hy
      · exact hy
  | irreducible p =>
      simp only [Constraint.substitute]
      split <;> exact hy
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ => exact hy

/-- **The case of `substitute` has the context's ceilings at least**: every constraint of the
context is in it with `?x` replaced, which keeps its slots and its metavariables but `?x`, and
`?x` stays in the defining equation. -/
theorem substitute_ceil {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {ctxs : List (Ctx Sig)}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs) :
    ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx' ∧ ctxSlotCeil ctx ≤ ctxSlotCeil ctx' := by
  have key : ∀ ctx' : Ctx Sig, (∀ c ∈ ctx, c.substitute registry.theory x t ∈ ctx') →
      (Constraint.eqTerm (.metaVar x) t ∈ ctx' ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx') →
      ctxTermCeil ctx ≤ ctxTermCeil ctx' ∧ ctxSlotCeil ctx ≤ ctxSlotCeil ctx' := by
    intro ctx' hmap hdef
    refine ⟨ctxTermCeil_le_of fun c hc m hm => ?_, ctxSlotCeil_le_of fun c hc y hy =>
      slot_lt_ctxSlotCeil (hmap c hc) (Constraint.mem_timeMetas_substitute _ hy)⟩
    by_cases hmx : m = x
    · subst hmx
      rcases hdef with h | h
      · exact le_ctxTermCeil_of_mem h (by
          simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.termMetas])
      · exact le_ctxTermCeil_of_mem h (by
          simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.termMetas])
    · exact le_ctxTermCeil_of_mem (hmap c hc) (Constraint.mem_termMetas_substitute _ hm hmx)
  have hself := Constraint.substitute_definition registry.theory x t
  intro ctx' hctx'
  rcases checkSubstituteReduction_cases hred with ⟨rfl, hm⟩ | ⟨rfl, _⟩
  · rw [List.mem_singleton] at hctx'
    subst hctx'
    refine key _ (fun c hc => List.mem_map_of_mem hc) ?_
    rcases hm with hm | hm
    · have := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
      rw [hself.1] at this
      exact .inl this
    · have := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
      rw [hself.2] at this
      exact .inr this
  · rw [List.mem_singleton] at hctx'
    subst hctx'
    exact key _ (fun c hc => List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
      (.inl List.mem_cons_self)

/-- **`substitute`, extending the valuation**: the valuations under which the context holds are
those under which its one case does, with the same provider assignment
(`checkSubstituteReduction_iff`), and the case has the context's ceilings at least
(`substitute_ceil`). -/
theorem substitute_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {ctxs : List (Ctx Sig)}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  obtain ⟨ctx', rfl, hiff⟩ := checkSubstituteReduction_iff (π := π) (dt := dt) registry hred tv iv
  obtain ⟨hT, hS⟩ := substitute_ceil hred ctx' (List.mem_singleton_self _)
  exact ⟨ctx', List.mem_singleton_self _, hT, hS, extends_of_holds (hiff.mpr henv)⟩

/-- **`substitute` soundness**: a realized context has a realized case
(`substitute_extends`). -/
theorem checkSubstituteReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (x : TermMetaId) (t : Sig.GTermPattern) (ctxs : List (Ctx Sig))
    (hred : checkSubstituteReduction registry ctx x t = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  realized_of_caseExtends hπ (substitute_extends registry hred henv)

end Tamalean.Core.Refutation.Checker
