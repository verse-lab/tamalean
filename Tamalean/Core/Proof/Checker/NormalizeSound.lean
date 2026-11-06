module

public import Tamalean.Engine.Proof.Checker.Normalize
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Normalized.ConstraintNormalSound
public import Tamalean.Core.Proof.Constraints.Extending

/-!
# Rewriting a term of a context into its normal form: the proofs

The soundness of `Reduction.normalize`, for every carrier, in the form that extends the valuation
(`normalize_extends`); that a realized context has a realized case follows
(`checkNormalizeReduction_sound`).

The reduction's comparison holds under every valuation (`openEq_sound`): `p` and `q` have one
normal form, whatever their metavariables stand for.  So a pattern with `p` replaced by `q` keeps
its value up to the normalizer (`GTermPattern.evalT_replaceP`, by the congruence of
normalization, `GTheory.normFunc_congr`), and every constraint is read up to the normalizer, so
each holds exactly when it does with `p` replaced (`Constraint.replaceP_holds`):

* a fact, a sort condition, a chain's terms: through that lemma;
* a formula: atom by atom.  The equality of `p` and `q` holds under every valuation, so it holds
  under the one a binder updates, and the replacement goes under every binder
  (`replaceFormula_evalT`);
* a node: parameter by parameter, a parameter beyond the instance standing for itself;
* the normal-form condition is left as it is.

The realization keeps its valuations and its provider assignment, and the case says exactly what
the context says (`checkNormalizeReduction_iff`).

The case is not the context with constraints added, so that its supply bounds it is proved of it
(`normalize_bounds`): every metavariable of `q` is one of `p`, so a constraint with `p` replaced
has the metavariables it had, and the slots it had.

The code they are about is in `Normalize.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## A formula -/

/-- **A formula with `p` replaced by `q` holds exactly when it does**, for patterns of one normal
form under every valuation: under each binder the two are equal under the updated valuation. -/
theorem replaceFormula_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) {p q : Sig.GTermPattern}
    (h : ∀ tv : Sig.TermValuation, T.TermEq (p.eval tv) (q.eval tv)) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      (replaceFormula p q φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv
  | .tt, _, _ => Iff.rfl
  | .ff, _, _ => Iff.rfl
  | .atom b (.action A i), tv, iv => by
      cases b <;>
        simp only [replaceFormula, NNFFormula.evalT, FormulaAtom.evalT,
          GActionPattern.evalT_replaceP T (h tv) A]
  | .atom b (.mEq l r), tv, iv => by
      have hl := GTermPattern.evalT_replaceP T (h tv) l
      have hr := GTermPattern.evalT_replaceP T (h tv) r
      simp only [GTermPattern.evalT] at hl hr
      cases b <;>
        simp only [replaceFormula, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq, hl, hr]
  | .atom b (.tLt i j), _, _ => by cases b <;> exact Iff.rfl
  | .atom b (.tEq i j), _, _ => by cases b <;> exact Iff.rfl
  | .and l r, tv, iv =>
      and_congr (replaceFormula_evalT T dt h l tv iv) (replaceFormula_evalT T dt h r tv iv)
  | .or l r, tv, iv =>
      or_congr (replaceFormula_evalT T dt h l tv iv) (replaceFormula_evalT T dt h r tv iv)
  | .allM _ _ b, _, iv =>
      forall_congr' fun _ => imp_congr_right fun _ => replaceFormula_evalT T dt h b _ iv
  | .exM _ _ b, _, iv =>
      exists_congr fun _ => and_congr_right fun _ => replaceFormula_evalT T dt h b _ iv
  | .allT _ b, tv, _ => forall_congr' fun _ => replaceFormula_evalT T dt h b tv _
  | .exT _ b, tv, _ => exists_congr fun _ => replaceFormula_evalT T dt h b tv _

/-! ## A node -/

/-- **A parameter of a node with `p` replaced keeps its value**, up to the normalizer: its
pattern has `p` replaced, and a parameter beyond the instance stands for itself in both. -/
theorem Node.replaceP_σ_eval (T : GTheory Sig) {p q : Sig.GTermPattern} {tv : Sig.TermValuation}
    (h : T.TermEq (p.eval tv) (q.eval tv)) (n : Node Sig) (m : TermMetaId) :
    T.normTerm (((n.replaceP p q).σ m).eval tv) = T.normTerm ((n.σ m).eval tv) := by
  simp only [Node.σ, Node.replaceP, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.inst[m.val]? with
  | none => rfl
  | some t => exact GTermPattern.evalT_replaceP T h t

/-- **A node with `p` replaced in its instance holds exactly when it does**: the step fires the
same rule, and agrees with the two instances at every parameter alike. -/
theorem node_replaceP_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {p q : Sig.GTermPattern} {tv : Sig.TermValuation}
    (h : registry.theory.TermEq (p.eval tv) (q.eval tv)) (iv : TimeValuation) (s : TimeMetaId)
    (n : Node Sig) :
    (Constraint.node s (n.replaceP p q)).holds registry dt tv iv π ↔
      (Constraint.node s n).holds registry dt tv iv π := by
  simp only [Constraint.holds]
  refine exists_congr fun hs => and_congr_right fun _ => forall₂_congr fun x _ => ?_
  rw [Node.replaceP_σ_eval registry.theory h n x]

/-! ## A constraint -/

/-- **A constraint with `p` replaced by `q` holds exactly when it does**, for patterns of one
normal form under every valuation, with the same valuations and provider assignment. -/
theorem Constraint.replaceP_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {p q : Sig.GTermPattern}
    (h : ∀ tv : Sig.TermValuation, registry.theory.TermEq (p.eval tv) (q.eval tv))
    (tv : Sig.TermValuation) (iv : TimeValuation) (c : Constraint Sig) :
    (c.replaceP p q).holds registry dt tv iv π ↔ c.holds registry dt tv iv π := by
  have ht := fun t => GTermPattern.evalT_replaceP registry.theory (h tv) t
  simp only [GTermPattern.evalT] at ht
  cases c with
  | formula φ => exact replaceFormula_evalT registry.theory dt h φ tv iv
  | termCondition c =>
      cases c <;> simp only [Constraint.replaceP, Constraint.holds, GTermCondition.evalT, ht]
  | node s n => exact node_replaceP_holds registry dt (h tv) iv s n
  | edge s k u l => exact Iff.rfl
  | chain s k u l => exact Iff.rfl
  | irreducible p₀ | irreducibleAC p₀ => exact Iff.rfl

/-! ## The names of the case -/

/-- **A metavariable of a pattern with `p` replaced by `q` is one of the pattern**, when every
metavariable of `q` is one of `p`. -/
theorem GTermPattern.mem_metas_replaceP {p q : Sig.GTermPattern}
    (hq : ∀ m ∈ q.metas, m ∈ p.metas) {m : TermMetaId} :
    ∀ t : Sig.GTermPattern, m ∈ (t.replaceP p q).metas → m ∈ t.metas := by
  intro t
  induction t using GTermPattern.inductionOn with
  | metaVar id =>
      intro hm
      by_cases hp : (GTermPattern.metaVar id : Sig.GTermPattern) = p
      · rw [show GTermPattern.replaceP (.metaVar id) p q = q by
          simp [GTermPattern.replaceP, hp]] at hm
        rw [hp]
        exact hq m hm
      · rwa [show GTermPattern.replaceP (.metaVar id) p q = .metaVar id by
          simp [GTermPattern.replaceP, hp]] at hm
  | fresh n =>
      intro hm
      by_cases hp : (GTermPattern.fresh n : Sig.GTermPattern) = p
      · rw [show GTermPattern.replaceP (.fresh n) p q = q by
          simp [GTermPattern.replaceP, hp]] at hm
        rw [hp]
        exact hq m hm
      · rwa [show GTermPattern.replaceP (.fresh n) p q = .fresh n by
          simp [GTermPattern.replaceP, hp]] at hm
  | const c =>
      intro hm
      by_cases hp : (GTermPattern.const c : Sig.GTermPattern) = p
      · rw [show GTermPattern.replaceP (.const c) p q = q by
          simp [GTermPattern.replaceP, hp]] at hm
        rw [hp]
        exact hq m hm
      · rwa [show GTermPattern.replaceP (.const c) p q = .const c by
          simp [GTermPattern.replaceP, hp]] at hm
  | func f args ih =>
      intro hm
      by_cases hp : (GTermPattern.func f args : Sig.GTermPattern) = p
      · rw [show GTermPattern.replaceP (.func f args) p q = q by
          simp [GTermPattern.replaceP, hp]] at hm
        rw [hp]
        exact hq m hm
      · rw [show GTermPattern.replaceP (.func f args) p q =
            .func f (GTermPattern.replacePList args p q) by
          simp [GTermPattern.replaceP, hp]] at hm
        simp only [GTermPattern.replacePList_eq, GTermPattern.metas_func, List.mem_flatMap,
          List.mem_map] at hm ⊢
        obtain ⟨_, ⟨a, ha, rfl⟩, hma⟩ := hm
        exact ⟨a, ha, ih a ha hma⟩

/-- The same, for the patterns of a list. -/
theorem GTermPattern.mem_metas_map_replaceP {p q : Sig.GTermPattern}
    (hq : ∀ m ∈ q.metas, m ∈ p.metas) {m : TermMetaId} {ts : List Sig.GTermPattern}
    (hm : m ∈ (ts.map (·.replaceP p q)).flatMap GTermPattern.metas) :
    m ∈ ts.flatMap GTermPattern.metas := by
  simp only [List.mem_flatMap, List.mem_map] at hm ⊢
  obtain ⟨_, ⟨a, ha, rfl⟩, hma⟩ := hm
  exact ⟨a, ha, GTermPattern.mem_metas_replaceP hq a hma⟩

/-- The same, for an action pattern. -/
theorem GActionPattern.mem_metas_replaceP {p q : Sig.GTermPattern}
    (hq : ∀ m ∈ q.metas, m ∈ p.metas) {m : TermMetaId} (A : GActionPattern Sig.toGActionSignature)
    (hm : m ∈ (A.replaceP p q).metas) : m ∈ A.metas := by
  cases A with
  | Fresh t | K t | KU t => exact GTermPattern.mem_metas_replaceP hq t hm
  | ProtoAction a args => exact GTermPattern.mem_metas_map_replaceP hq hm

/-- **A metavariable of a formula with `p` replaced by `q` is one of the formula**, when every
metavariable of `q` is one of `p`. -/
theorem formula_mem_termMetas_replace {p q : Sig.GTermPattern}
    (hq : ∀ m ∈ q.metas, m ∈ p.metas) {m : TermMetaId} :
    ∀ φ : NNFFormula Sig, m ∈ (replaceFormula p q φ).termMetas → m ∈ φ.termMetas
  | .tt, h | .ff, h => h
  | .atom b (.action A i), h => by
      cases b <;>
        simpa [replaceFormula, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas] using
          GActionPattern.mem_metas_replaceP hq A (by
            simpa [replaceFormula, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
              TraceFormula.termMetas] using h)
  | .atom b (.mEq l r), h => by
      have h' : m ∈ (l.replaceP p q).metas ∨ m ∈ (r.replaceP p q).metas := by
        cases b <;>
          simpa [replaceFormula, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
            TraceFormula.termMetas] using h
      have h'' : m ∈ l.metas ∨ m ∈ r.metas :=
        h'.imp (GTermPattern.mem_metas_replaceP hq l) (GTermPattern.mem_metas_replaceP hq r)
      cases b <;>
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas] using h''
  | .atom b (.tLt i j), h | .atom b (.tEq i j), h => by cases b <;> exact h
  | .and l r, h | .or l r, h => by
      simp only [replaceFormula, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas, List.mem_append] at h ⊢
      exact h.imp (formula_mem_termMetas_replace hq l) (formula_mem_termMetas_replace hq r)
  | .allM _ _ b, h | .exM _ _ b, h | .allT _ b, h | .exT _ b, h => by
      simp only [replaceFormula, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] at h ⊢
      exact formula_mem_termMetas_replace hq b h

/-- **A formula with `p` replaced by `q` has the slots it had.** -/
theorem formula_timeMetas_replace (p q : Sig.GTermPattern) :
    ∀ φ : NNFFormula Sig, (replaceFormula p q φ).timeMetas = φ.timeMetas
  | .tt | .ff => rfl
  | .atom b (.action A i) | .atom b (.mEq l r) | .atom b (.tLt i j) | .atom b (.tEq i j) => by
      cases b <;> rfl
  | .and l r | .or l r => by
      simp only [replaceFormula, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas]
      exact congrArg₂ _ (formula_timeMetas_replace p q l) (formula_timeMetas_replace p q r)
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [replaceFormula, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas]
      exact formula_timeMetas_replace p q b

/-- **A metavariable of a constraint with `p` replaced by `q` is one of the constraint**, when
every metavariable of `q` is one of `p`. -/
theorem Constraint.mem_termMetas_replaceP {p q : Sig.GTermPattern}
    (hq : ∀ m ∈ q.metas, m ∈ p.metas) {c : Constraint Sig} {m : TermMetaId}
    (hm : m ∈ (c.replaceP p q).termMetas) : m ∈ c.termMetas := by
  cases c with
  | formula φ => exact formula_mem_termMetas_replace hq φ hm
  | termCondition cond => cases cond <;> exact GTermPattern.mem_metas_replaceP hq _ hm
  | node s n =>
      simp only [Constraint.replaceP, Constraint.termMetas, Node.metas, List.mem_flatMap]
        at hm ⊢
      obtain ⟨x, hx, hmx⟩ := hm
      refine ⟨x, hx, ?_⟩
      simp only [Node.σ, Node.replaceP, List.getD_eq_getElem?_getD, List.getElem?_map] at hmx ⊢
      cases hi : n.inst[x.val]? with
      | none => rw [hi] at hmx; exact hmx
      | some t =>
          rw [hi] at hmx
          exact GTermPattern.mem_metas_replaceP hq t hmx
  | edge s k u l | chain s k u l => exact hm
  | irreducible p₀ | irreducibleAC p₀ => exact hm

/-- **A constraint with `p` replaced by `q` has the slots it had.** -/
theorem Constraint.timeMetas_replaceP (p q : Sig.GTermPattern) (c : Constraint Sig) :
    (c.replaceP p q).timeMetas = c.timeMetas := by
  cases c with
  | formula φ => exact formula_timeMetas_replace p q φ
  | termCondition cond => cases cond <;> rfl
  | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ => rfl

/-! ## The reduction -/

/-- **A constraint with `p` replaced, as the checker writes it, holds exactly when it does**: so
does the replaced constraint (`Constraint.replaceP_holds`), and so does its normal form
(`Constraint.holds_toNormal`). -/
theorem Constraint.replaceNormal_holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {p q : Sig.GTermPattern}
    (h : ∀ tv : Sig.TermValuation, registry.theory.TermEq (p.eval tv) (q.eval tv))
    (tv : Sig.TermValuation) (iv : TimeValuation) (c : Constraint Sig) :
    (c.replaceNormal registry.theory p q).holds registry dt tv iv π ↔
      c.holds registry dt tv iv π := by
  unfold Constraint.replaceNormal
  dsimp only
  split
  · exact Iff.rfl
  · exact (Constraint.holds_toNormal registry dt tv iv _).trans
      (Constraint.replaceP_holds registry dt h tv iv c)

/-- A metavariable of a constraint with `p` replaced, as the checker writes it, is one of the
constraint, where every metavariable of `q` is one of `p`. -/
theorem Constraint.mem_termMetas_replaceNormal {T : GTheory Sig} {p q : Sig.GTermPattern}
    (hq : ∀ m ∈ q.metas, m ∈ p.metas) {c : Constraint Sig} {m : TermMetaId}
    (hm : m ∈ (c.replaceNormal T p q).termMetas) : m ∈ c.termMetas := by
  unfold Constraint.replaceNormal at hm
  dsimp only at hm
  split at hm
  · exact hm
  · exact Constraint.mem_termMetas_replaceP hq (Constraint.mem_termMetas_toNormal T hm)

/-- A slot of a constraint with `p` replaced, as the checker writes it, is one of the
constraint. -/
theorem Constraint.mem_timeMetas_replaceNormal {T : GTheory Sig} {p q : Sig.GTermPattern}
    {c : Constraint Sig} {y : TimeMetaId} (hy : y ∈ (c.replaceNormal T p q).timeMetas) :
    y ∈ c.timeMetas := by
  unfold Constraint.replaceNormal at hy
  dsimp only at hy
  split at hy
  · exact hy
  · rwa [Constraint.timeMetas_toNormal, Constraint.timeMetas_replaceP] at hy

/-- Over a carrier whose constructors have no equations, the replacement is written as it is. -/
theorem Constraint.replaceNormal_of_structural {T : GTheory Sig}
    (h : T.constructorStructural = true) (p q : Sig.GTermPattern) (c : Constraint Sig) :
    c.replaceNormal T p q = c.replaceP p q := by
  unfold Constraint.replaceNormal
  dsimp only
  split
  · rename_i he; exact he.symm
  · exact Constraint.toNormal_of_structural h _

/-- **What the reduction checks**: every metavariable of `q` is one of `p`, and the two have one
normal form under every valuation (`openEq_sound`).  Its one case is the context with `p`
replaced by `q`, with the context's supply. -/
theorem checkNormalizeReduction_cases {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {p q : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkNormalizeReduction registry next ctx p q = some cases) :
    cases = [(next, ctx.map (Constraint.replaceNormal registry.theory p q))] ∧
      (∀ m ∈ q.metas, m ∈ p.metas) ∧
      ∀ tv : Sig.TermValuation, registry.theory.TermEq (p.eval tv) (q.eval tv) := by
  simp only [checkNormalizeReduction] at hred
  split_ifs at hred with hc
  simp only [Option.some.injEq] at hred
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  obtain ⟨hq, heq⟩ := hc
  exact ⟨hred.symm, hq, fun tv => openEq_sound registry.theory heq tv⟩

/-- **The case of `normalize p q` says what the context says**: a valuation realizes it exactly
when it realizes the context, with the same provider assignment. -/
theorem checkNormalizeReduction_iff (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {p q : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkNormalizeReduction registry next ctx p q = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∃ c', cases = [c'] ∧
      ((∀ c ∈ c'.2, c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
  obtain ⟨rfl, -, h⟩ := checkNormalizeReduction_cases hred
  refine ⟨_, rfl, fun hall c hc => ?_, fun hall c hc => ?_⟩
  · exact (Constraint.replaceNormal_holds registry dt h tv iv c).mp
      (hall _ (List.mem_map_of_mem hc))
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (Constraint.replaceNormal_holds registry dt h tv iv c₀).mpr (hall c₀ hc₀)

/-- **The case of `normalize` has the context's supply, which bounds it**: a constraint with `p`
replaced by `q` has the metavariables and the slots it had, every metavariable of `q` being one
of `p`. -/
theorem normalize_bounds {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
    (hnext : next.Bounds ctx) {p q : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkNormalizeReduction registry next ctx p q = some cases) :
    ∀ c ∈ cases, next.term ≤ c.1.term ∧ next.slot ≤ c.1.slot ∧ c.1.Bounds c.2 := by
  intro c hc
  obtain ⟨rfl, hq, -⟩ := checkNormalizeReduction_cases hred
  rw [List.mem_singleton] at hc
  subst hc
  refine ⟨Nat.le_refl _, Nat.le_refl _, .of_lt (fun c' hc' m hm => ?_) fun c' hc' y hy => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    exact hnext.term_lt hc₀ (Constraint.mem_termMetas_replaceNormal hq hm)
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    exact hnext.slot_lt hc₀ (Constraint.mem_timeMetas_replaceNormal hy)

/-- **`normalize`, extending the valuation**: the valuations under which the context holds are
those under which its one case does, with the same provider assignment
(`checkNormalizeReduction_iff`), and the case's supply is the context's and bounds it
(`normalize_bounds`). -/
theorem normalize_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {p q : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkNormalizeReduction registry next ctx p q = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨c, rfl, hiff⟩ := checkNormalizeReduction_iff (π := π) (dt := dt) registry hred tv iv
  obtain ⟨hT, hS, hb⟩ := normalize_bounds hnext hred c (List.mem_singleton_self _)
  exact ⟨c, List.mem_singleton_self _, hT, hS, hb, tv, iv, fun _ _ => rfl, fun _ _ => rfl,
    hiff.mpr henv⟩

/-- **`normalize` soundness**: a realized context has a realized case (`normalize_extends`). -/
theorem checkNormalizeReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} (ctx : Ctx Sig) (hnext : next.Bounds ctx) (p q : Sig.GTermPattern)
    (cases : List (Supply × Ctx Sig))
    (hred : checkNormalizeReduction registry next ctx p q = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (normalize_extends registry hnext hred henv)

end Tamalean.Core.Refutation.Checker
