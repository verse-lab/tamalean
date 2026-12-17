module

public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
public import Tamalean.Metatheory.Normalized.RegistrySound
import Tamalean.Metatheory.Normalized.Origination

/-!
# Nodes: the substitution lemma, node uniqueness, and the expansion

A node at a slot (`Constraint.node`) says that the step there fires the node's rule with a
valuation that agrees with the node's instance at every parameter, up to the normalizer.  This
file derives what the node's rule lists say of the step, and that two nodes at one time point are
one instance.  The code it is about is in `Node.lean` and `ConstraintLanguage.lean`.

* **The substitution lemma** (`node_term`, `node_fact`, `node_action`, `node_side`): a pattern of
  the rule, substituted by the node's instance and evaluated under the context's valuation, has
  the value it has at the step.  It uses only the carrier's two universal laws (idempotence and
  the congruence of normalization, through `normTerm_eval_congr`), so it holds for every certified
  normalizer: the free carrier, the destructor carriers, and the AC, Diffie–Hellman and xor
  carriers alike.  Its hypothesis on the pattern, that its metavariables are parameters of the
  rule, is the rule's `wellScoped` check (`Node.mem_params`).
* **Positions** (`node_premise?`, `node_conclusion?`): the node's premise at a position is the
  step's premise at that position, and likewise its conclusion.
* **Node uniqueness** (`node_unique`): two nodes at one time point have one rule, and their
  parameters are equal modulo the theory.
* **The facts of a node's step** (`Node.premise_mem`, `Node.conclusion_mem`,
  `Ctx.hasPremise_inState`, `Ctx.hasConclusion_mem`): a premise of a node is one of its step, in
  the state before it, and a conclusion of a node is one of its step, whatever the node's rule.
* **The expansion** (`Ctx.expand_holds`): a realized context realizes its expansion.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Normalized evaluation reads a valuation through its normal forms -/

/-- Normalized evaluation of a pattern reads a valuation only through the normal forms of its
values at the pattern's metavariables. -/
theorem normTerm_eval_congr (T : GTheory Sig) {ρ₁ ρ₂ : Sig.TermValuation} :
    ∀ p : Sig.GTermPattern, (∀ x ∈ p.metas, T.normTerm (ρ₁ x) = T.normTerm (ρ₂ x)) →
      T.normTerm (p.eval ρ₁) = T.normTerm (p.eval ρ₂) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; exact h m (by simp)
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.eval_func]
      refine T.normFunc_congr f _ _ ?_
      simp only [List.map_map]
      refine List.map_congr_left fun q hq => ih q hq fun x hx => h x ?_
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨q, hq, hx⟩

/-- The same, for a fact pattern. -/
theorem GFactPattern.evalT_congr_normal (T : GTheory Sig) {ρ₁ ρ₂ : Sig.TermValuation}
    (F : GFactPattern Sig) (h : ∀ x ∈ F.metas, T.normTerm (ρ₁ x) = T.normTerm (ρ₂ x)) :
    F.evalT T ρ₁ = F.evalT T ρ₂ := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p | K p =>
      simp only [GFact.eval, GFact.mapTerms]
      rw [normTerm_eval_congr T p fun x hx => h x (by simpa using hx)]
  | ProtoFact s args =>
      simp only [GFact.eval, GFact.mapTerms, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      exact normTerm_eval_congr T p fun x hx =>
        h x (by simp only [GFactPattern.metas_ProtoFact, List.mem_flatMap]; exact ⟨p, hp, hx⟩)

/-- The same, for an action pattern. -/
theorem GActionPattern.evalT_congr_normal (T : GTheory Sig) {ρ₁ ρ₂ : Sig.TermValuation}
    (A : GActionPattern Sig) (h : ∀ x ∈ A.metas, T.normTerm (ρ₁ x) = T.normTerm (ρ₂ x)) :
    A.evalT T ρ₁ = A.evalT T ρ₂ := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GAction.eval, GAction.mapTerms]
      rw [normTerm_eval_congr T p fun x hx => h x (by simpa using hx)]
  | ProtoAction a args =>
      simp only [GAction.eval, GAction.mapTerms, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      exact normTerm_eval_congr T p fun x hx =>
        h x (by simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]; exact ⟨p, hp, hx⟩)

/-! ## The substitution lemma -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

namespace Node

/-- A parameter is below the rule's ceiling (`Node.paramCeil`). -/
theorem lt_paramCeil {lr : GLawfulProtocolRule Sig} {x : TermMetaId}
    (hx : x ∈ lr.rule.params) : x.val < paramCeil lr := by
  unfold paramCeil
  generalize lr.rule.params = l at hx
  induction l with
  | nil => simp at hx
  | cons m ms ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (ih hx) (Nat.le_max_right _ _)

/-- **The node of an instance gives the instance** at every parameter of the rule. -/
theorem ofSubst_σ {lr : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern}
    {x : TermMetaId} (hx : x ∈ lr.rule.params) : (ofSubst lr θ).σ x = θ x := by
  have h := lt_paramCeil hx
  simp [σ, ofSubst, List.getD_eq_getElem?_getD, h]

/-- Every metavariable of a node's rule is one of its parameters: the rule is well scoped, as
every lawful rule is. -/
theorem mem_params {n : Node Sig} {x : TermMetaId} (hx : x ∈ n.rule.rule.metas) :
    x ∈ n.rule.rule.params := by
  have h := GProtocolRule.wellScoped_of_valid n.rule.valid
  simp only [GProtocolRule.wellScoped, List.all_eq_true] at h
  simpa using h x hx

theorem mem_params_of_premise {n : Node Sig} {F : GFactPattern Sig}
    (hF : F ∈ n.rule.rule.premises) : ∀ x ∈ F.metas, x ∈ n.rule.rule.params := fun x hx =>
  mem_params (by simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
                 exact Or.inl (Or.inl (Or.inl ⟨F, hF, hx⟩)))

theorem mem_params_of_conclusion {n : Node Sig} {F : GFactPattern Sig}
    (hF : F ∈ n.rule.rule.conclusions) : ∀ x ∈ F.metas, x ∈ n.rule.rule.params := fun x hx =>
  mem_params (by simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
                 exact Or.inl (Or.inr ⟨F, hF, hx⟩))

theorem mem_params_of_action {n : Node Sig} {A : GActionPattern Sig}
    (hA : A ∈ n.rule.rule.actions) : ∀ x ∈ A.metas, x ∈ n.rule.rule.params := fun x hx =>
  mem_params (by simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
                 exact Or.inl (Or.inl (Or.inr ⟨A, hA, hx⟩)))

theorem mem_params_of_side {n : Node Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : c ∈ n.rule.rule.sideConditions) : ∀ x ∈ c.metas, x ∈ n.rule.rule.params :=
  fun x hx =>
    mem_params (by simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
                   exact Or.inr ⟨c, hc, hx⟩)

end Node

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The substitution lemma**, for a term: when the valuation `ρ` agrees with the node's instance
at every parameter of its rule, up to the normalizer, a pattern of the rule, substituted by the
instance and evaluated under the context's valuation `tv`, has the normal form it has under
`ρ`. -/
theorem node_term (T : GTheory Sig) {n : Node Sig} {ρ tv : Sig.TermValuation}
    (hag : ∀ x ∈ n.rule.rule.params, T.normTerm (ρ x) = T.normTerm ((n.σ x).eval tv))
    (p : Sig.GTermPattern) (hp : ∀ x ∈ p.metas, x ∈ n.rule.rule.params) :
    T.normTerm ((p.subst n.σ).eval tv) = T.normTerm (p.eval ρ) := by
  rw [GTermPattern.eval_subst]
  exact (normTerm_eval_congr T p fun x hx => hag x (hp x hx)).symm

/-- **The substitution lemma**, for a fact pattern of the rule. -/
theorem node_fact (T : GTheory Sig) {n : Node Sig} {ρ tv : Sig.TermValuation}
    (hag : ∀ x ∈ n.rule.rule.params, T.normTerm (ρ x) = T.normTerm ((n.σ x).eval tv))
    (F : GFactPattern Sig) (hF : ∀ x ∈ F.metas, x ∈ n.rule.rule.params) :
    (F.subst n.σ).evalT T tv = F.evalT T ρ := by
  rw [show (F.subst n.σ).evalT T tv = F.evalT T (fun x => (n.σ x).eval tv) by
    unfold GFactPattern.evalT; rw [GFactPattern.eval_subst]]
  exact (GFactPattern.evalT_congr_normal T F fun x hx => hag x (hF x hx)).symm

/-- **The substitution lemma**, for an action pattern of the rule. -/
theorem node_action (T : GTheory Sig) {n : Node Sig} {ρ tv : Sig.TermValuation}
    (hag : ∀ x ∈ n.rule.rule.params, T.normTerm (ρ x) = T.normTerm ((n.σ x).eval tv))
    (A : GActionPattern Sig) (hA : ∀ x ∈ A.metas, x ∈ n.rule.rule.params) :
    (A.subst n.σ).evalT T tv = A.evalT T ρ := by
  rw [show (A.subst n.σ).evalT T tv = A.evalT T (fun x => (n.σ x).eval tv) by
    unfold GActionPattern.evalT; rw [GActionPattern.eval_subst]]
  exact (GActionPattern.evalT_congr_normal T A fun x hx => hag x (hA x hx)).symm

/-- **The substitution lemma**, for a side condition of the rule. -/
theorem node_side (T : GTheory Sig) {n : Node Sig} {ρ tv : Sig.TermValuation}
    (hag : ∀ x ∈ n.rule.rule.params, T.normTerm (ρ x) = T.normTerm ((n.σ x).eval tv))
    (c : GTermCondition Sig.toGTermSignature) (hc : ∀ x ∈ c.metas, x ∈ n.rule.rule.params) :
    (c.subst n.σ).evalT T tv ↔ c.evalT T ρ := by
  cases c with
  | isFresh p =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [node_term T hag p fun x hx => hc x (by simpa [GTermCondition.metas] using hx)]
  | isConst p =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [node_term T hag p fun x hx => hc x (by simpa [GTermCondition.metas] using hx)]

/-! ## Positions -/

/-- **A node's premise at a position is the step's premise there**: the step at the node's slot
fires its rule, and the premise at position `l` of its rule, under the step's valuation, is the
node's premise at `l` under the context's. -/
theorem node_premise? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {slot : TimeMetaId} {n : Node Sig}
    (hn : (Constraint.node slot n).holds registry dt tv iv π) :
    ∃ h : iv slot < dt.length, (dt[iv slot]'h).lawfulRule = n.rule ∧ ∀ l,
      ((dt[iv slot]'h).lawfulRule.rule.premises[l]?).map
          (·.evalT registry.theory (dt[iv slot]'h).valuation) =
        (n.premise? l).map (·.evalT registry.theory tv) := by
  obtain ⟨h, hrule, hag⟩ := hn
  refine ⟨h, hrule, fun l => ?_⟩
  rw [hrule]
  simp only [Node.premise?, Option.map_map]
  cases hP : n.rule.rule.premises[l]? with
  | none => rfl
  | some P =>
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
      exact (node_fact registry.theory hag P
        (Node.mem_params_of_premise (List.mem_of_getElem? hP))).symm

/-- **A node's conclusion at a position is the step's conclusion there.** -/
theorem node_conclusion? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {slot : TimeMetaId} {n : Node Sig}
    (hn : (Constraint.node slot n).holds registry dt tv iv π) :
    ∃ h : iv slot < dt.length, (dt[iv slot]'h).lawfulRule = n.rule ∧ ∀ k,
      ((dt[iv slot]'h).lawfulRule.rule.conclusions[k]?).map
          (·.evalT registry.theory (dt[iv slot]'h).valuation) =
        (n.conclusion? k).map (·.evalT registry.theory tv) := by
  obtain ⟨h, hrule, hag⟩ := hn
  refine ⟨h, hrule, fun k => ?_⟩
  rw [hrule]
  simp only [Node.conclusion?, Option.map_map]
  cases hC : n.rule.rule.conclusions[k]? with
  | none => rfl
  | some C =>
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
      exact (node_fact registry.theory hag C
        (Node.mem_params_of_conclusion (List.mem_of_getElem? hC))).symm

/-! ## Node uniqueness -/

/-- **Node uniqueness**: two nodes at one time point have one rule, and their parameters are
equal modulo the theory.  Tamarin's unification of the rule instances of two nodes it identifies
(`setNodes`, `solveRuleEqs`). -/
theorem node_unique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {s t : TimeMetaId} {n₁ n₂ : Node Sig}
    (h₁ : (Constraint.node s n₁).holds registry dt tv iv π)
    (h₂ : (Constraint.node t n₂).holds registry dt tv iv π) (hst : iv s = iv t) :
    n₁.rule = n₂.rule ∧ ∀ x ∈ n₁.rule.rule.params,
      registry.theory.normTerm ((n₁.σ x).eval tv) =
        registry.theory.normTerm ((n₂.σ x).eval tv) := by
  obtain ⟨h, hr₁, ha₁⟩ := h₁
  obtain ⟨h', hr₂, ha₂⟩ := h₂
  have hstep : dt[iv s]'h = dt[iv t]'h' := by simp only [hst]
  rw [hstep] at hr₁ ha₁
  have hr : n₁.rule = n₂.rule := hr₁.symm.trans hr₂
  refine ⟨hr, fun x hx => ?_⟩
  rw [← ha₁ x hx, ha₂ x (hr ▸ hx)]

/-! ## The facts of a node's step -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A conclusion of a node is one of its step**: the conclusion of the node's rule, under the
node's instance, whatever the rule.  Tamarin reads a node's conclusions off its rule instance. -/
theorem Node.conclusion_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} (hn : (Constraint.node slot n).holds registry dt tv iv π)
    {F : GFactPattern Sig} (hF : F ∈ n.conclusions) :
    ∃ h : iv slot < dt.length, F.evalT registry.theory tv ∈ (dt[iv slot]'h).conclusion := by
  obtain ⟨h, hrule, hag⟩ := hn
  have hT : (dt[iv slot]'h).theory = registry.theory := registry.step_theory htr h
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hF
  refine ⟨h, ?_⟩
  rw [node_fact registry.theory hag C (Node.mem_params_of_conclusion hC), GStep.mem_conclusion,
    hrule, hT]
  exact ⟨C, hC, rfl⟩

/-- The premise of a node at a position is its list's. -/
theorem Node.premise?_eq_getElem? (n : Node Sig) (l : Nat) : n.premise? l = n.premises[l]? := by
  simp [Node.premise?, Node.premises, List.getElem?_map]

/-- A fresh name a node takes is the term of one of its `Fr` premises. -/
theorem Node.fr_mem_premises_of_freshTaken {n : Node Sig} {t : Sig.GTermPattern}
    (h : t ∈ n.freshTaken) : GFactPattern.Fr t ∈ n.premises := by
  unfold Node.freshTaken at h
  obtain ⟨F, hF, hFt⟩ := List.mem_filterMap.mp h
  cases F with
  | Fr u =>
      cases hFt
      exact List.mem_map.mpr ⟨_, hF, rfl⟩
  | _ => cases hFt

/-- A premise a node takes from the state is one of its premises. -/
theorem Node.mem_premises_of_consumed {n : Node Sig} {F : GFactPattern Sig}
    (h : F ∈ n.consumed) : F ∈ n.premises :=
  (List.mem_filter.mp h).1

/-- **A premise of a node is one of its step**: the premise of the node's rule, under the node's
instance. -/
theorem Node.premise_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} (hn : (Constraint.node slot n).holds registry dt tv iv π)
    {P : GFactPattern Sig} (hP : P ∈ n.premises) :
    ∃ h : iv slot < dt.length, P.evalT registry.theory tv ∈ (dt[iv slot]'h).premise := by
  obtain ⟨h, hrule, hag⟩ := hn
  have hT : (dt[iv slot]'h).theory = registry.theory := registry.step_theory htr h
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  refine ⟨h, ?_⟩
  rw [node_fact registry.theory hag P₀ (Node.mem_params_of_premise hP₀), GStep.mem_premise,
    hrule, hT]
  exact ⟨P₀, hP₀, rfl⟩

/-- **A premise of a node is in the state before its step**, on a valid trace: the step takes
it from there. -/
theorem Node.premise_inState {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} (hn : (Constraint.node slot n).holds registry dt tv iv π)
    {P : GFactPattern Sig} (hP : P ∈ n.premises) :
    ∃ s, GSteps registry initialState (dt.take (iv slot)) s ∧
      P.evalT registry.theory tv ∈ s := by
  obtain ⟨h, hmem⟩ := Node.premise_mem htr hn hP
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose h
  exact ⟨s₁, hpre, ht.premise_avail _ hmem⟩

/-- **A premise a node of a realized context has at a slot is in the state before its step.** -/
theorem Ctx.hasPremise_inState {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {ctx : Ctx Sig} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {F : GFactPattern Sig}
    {slot : TimeMetaId} (h : ctx.hasPremise F slot = true) :
    ∃ s, GSteps registry initialState (dt.take (iv slot)) s ∧
      F.evalT registry.theory tv ∈ s := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      obtain ⟨rfl, hF⟩ := hb
      exact Node.premise_inState htr (henv _ hc) hF
  | _ => simp at hb

/-- **A conclusion a node of a realized context has at a slot is one of the step there.** -/
theorem Ctx.hasConclusion_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {ctx : Ctx Sig} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {F : GFactPattern Sig}
    {slot : TimeMetaId} (h : ctx.hasConclusion F slot = true) :
    ∃ h : iv slot < dt.length, F.evalT registry.theory tv ∈ (dt[iv slot]'h).conclusion := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      obtain ⟨rfl, hF⟩ := hb
      exact Node.conclusion_mem htr (henv _ hc) hF
  | _ => simp at hb

/-! ## The expansion -/

/-- **The expansion, constraint by constraint**: a node dropped, an edge followed by its ordering,
every other constraint itself (`Constraint.expandOne`); or, for a context without nodes, the
context. -/
theorem Ctx.expand_eq_flatMap_or (ctx : Ctx Sig) :
    ctx.expand = ctx.flatMap Constraint.expandOne ∨ ctx.expand = ctx := by
  unfold Ctx.expand
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The expansion of a context with a node, constraint by constraint. -/
theorem Ctx.expand_eq_flatMap {ctx : Ctx Sig} (h : ctx.any Constraint.isNode = true) :
    ctx.expand = ctx.flatMap Constraint.expandOne := by
  unfold Ctx.expand
  simp only [h, ↓reduceIte]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **An edge orders its two steps.** -/
theorem edge_lt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} {s t : TimeMetaId} {k l : Nat}
    (h : (Constraint.edge s k t l).holds registry dt tv iv π) :
    (Constraint.ltIdx s t : Constraint Sig).holds registry dt tv iv π := by
  obtain ⟨_, hlt, _⟩ := h
  simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlt

/-- **A chain orders its two ends.** -/
theorem chain_lt {registry : GRuleRegistry Sig} [RegistryCarrier registry] {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {s t : TimeMetaId} {k l : Nat}
    (h : (Constraint.chain s k t l).holds registry dt tv iv π) :
    (Constraint.ltIdx s t : Constraint Sig).holds registry dt tv iv π := by
  simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using
    DeconPath.lt h

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A realized context realizes its expansion**, under the same valuations: the ordering of
every edge and every chain holds (`edge_lt`, `chain_lt`), and the expansion drops the nodes. -/
theorem Ctx.expand_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ c ∈ ctx.expand, c.holds registry dt tv iv π := by
  intro c hc
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he] at hc; exact henv c hc
  rw [he, List.mem_flatMap] at hc
  obtain ⟨d, hd, hc⟩ := hc
  cases d with
  | node s n => simp [Constraint.expandOne] at hc
  | edge s k t l =>
      simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact henv _ hd
      · exact edge_lt (henv _ hd)
  | chain s k t l =>
      simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact henv _ hd
      · exact chain_lt (henv _ hd)
  | formula _ | termCondition _ | irreducible _ | irreducibleAC _ | last _ | solved _ =>
      rw [List.mem_singleton.mp hc]
      exact henv _ hd

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A realized context has its expansion realized. -/
theorem CtxRealized.expand {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (h : CtxRealized registry dt ctx) :
    CtxRealized registry dt ctx.expand :=
  let ⟨tv, iv, π, hπ, henv⟩ := h
  ⟨tv, iv, π, hπ, Ctx.expand_holds henv⟩

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The expansion of a context without nodes is the context. -/
theorem Ctx.expand_eq_self {ctx : Ctx Sig} (h : ∀ c ∈ ctx, c.isNode = false) :
    ctx.expand = ctx := by
  unfold Ctx.expand
  split
  · rename_i hn
    obtain ⟨c, hc, hcn⟩ := List.any_eq_true.mp hn
    rw [h c hc] at hcn
    cases hcn
  · rfl

end Tamalean.Engine.Refutation.Checker
