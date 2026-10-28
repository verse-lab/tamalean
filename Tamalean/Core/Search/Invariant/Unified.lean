import Tamalean.Core.Search.Invariant.Unifiers

/-!
# Every edge joins one fact, and every action is observed, under every solution of the equations

Two fields of the invariant of reached contexts (`Invariant.edgesUnified`,
`Invariant.actionsUnified`), proved together, over every solution of the
context's equations (`Unifies`, `Invariant/Unifiers.lean`):

* **every edge joins two facts that every solution makes one** (`EdgesUnified`): the conclusion
  and the premise of nodes at its two slots;
* **every node's actions are observed at the node's slot** (`ActionsUnified`), each as an action
  that every solution makes one with it.

Stating them over every solution, and not after the context's definitions, is what makes them
invariants.  Which equation a context reads as a definition depends on the order it records them
in (`ctxDefs`): where the context defines `?x` as `f(?w)` and a node has the premise `F(?x)`,
`solvePremise` by a rule concluding `F(f(z))` records `f(?z') = ?x`, which the definitions do not
take, so the edge's two facts are `F(f(?z'))` and `F(f(?w))` after them; and a substitution can
change which equation defines a metavariable.  Every solution makes the two facts one all the
same, since it solves `f(?z') = ?x` and `?x = f(?w)`.  At a leaf that passes the solved check's
condition on equations, the definitions themselves are such a solution, and the two conjuncts
give that edges join and actions are observed after the definitions, as the construction reads
the leaf (`SolvedForm.edgesJoin_of_edgesUnified`, `Core/Search/SolvedFormSound.lean`).

The invariant is one of the framework's (`unifiedInv`, in the categories of nodes and edges):

* a piece that adds a node observes its actions next to it as the same patterns (a step's
  `matchedRuleBody`, `nodeBody`), or adds a node without actions (`irecv`, a deconstruction
  rule), or the `coerce` of a logged `KU`, whose logging may be equal to it only after the
  definitions, which no solution sees (`eval_resolveN_of_unifies`);
* an edge joins facts that the equations the case adds with it equate: the unification of a
  rule's conclusion with a premise (`unifyFact_equates`), the parts of the two ends of a chain
  (`unifyPartsN_equates`), the unification of a deconstruction rule's `KD` premise with a chain's
  start (`unifyTerm_equates`), or a premise exploited by the step that concludes it;
* a substitution (`substitute`) keeps the defining equation, so a solution of the case does not
  see the substitution and solves the context's equations;
* a rewriting (`normalize`), in a context that passes the shape tests of the scope over a
  structural carrier, rewrites a term into one of the same value under every valuation: this
  obligation rests on the shape tests of the old context, so it is kept where they hold
  (`LocalInv.RewritesWhere`);
* a case of the source table is a renamed leaf, which keeps both.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The nodes and edges the pieces add -/

/-- Constraints of no category but equations keep both conjuncts everywhere. -/
theorem unifiedIn_of_equations {C X : Ctx Sig} (h : ∀ c ∈ X, c.cat = .equation) :
    UnifiedIn C X :=
  ⟨fun _ _ _ _ he => absurd (h _ he) (by simp [Constraint.cat]),
    fun _ _ hn => absurd (h _ hn) (by simp [Constraint.cat])⟩

theorem unifiedIn_unifiedEquations {C : Ctx Sig} (u : Unified Sig) (off : Nat) :
    UnifiedIn C (u.equations off) :=
  unifiedIn_of_equations fun _ hc => cat_unifiedEquations hc

section Builders

variable {C : Ctx Sig}

/-- A node whose actions `C` observes at its slot, as the same patterns, has them logged. -/
theorem actionsLogged_of_observed {s : TimeMetaId} {n : Node Sig}
    (h : ∀ A ∈ n.actions, Constraint.observed A s ∈ C) : ActionsLogged C s n :=
  fun A hA => ⟨A, h A hA, fun _ _ => rfl⟩

/-- A node without actions has them logged everywhere. -/
theorem actionsLogged_of_nil {s : TimeMetaId} {n : Node Sig} (h : n.actions = []) :
    ActionsLogged C s n := by
  intro A hA
  rw [h] at hA
  cases hA

/-- **A node with its side conditions and actions** (`nodeBody`) keeps both conjuncts where it
stands: its actions are observed next to it. -/
theorem unifiedIn_nodeBody {n : Node Sig} {p : TimeMetaId} (hsub : ∀ c ∈ nodeBody n p, c ∈ C) :
    UnifiedIn C (nodeBody n p) := by
  refine ⟨fun s k t l he => ?_, fun s n' hn => ?_⟩
  · simp [nodeBody, Constraint.observed] at he
  · simp only [nodeBody, Constraint.observed, List.mem_cons, Constraint.node.injEq,
      List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact actionsLogged_of_observed fun A hA =>
      hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hA)))

/-- **The record of a rule firing** (`matchedRuleBody`) keeps both conjuncts where it stands: the
node of the instance logs the rule's actions under the instance, which it observes next to
it. -/
theorem unifiedIn_matchedRuleBody {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig} {off : Nat}
    {p : TimeMetaId} (hsub : ∀ c ∈ matchedRuleBody lr σ off p, c ∈ C) :
    UnifiedIn C (matchedRuleBody lr σ off p) := by
  refine ⟨fun s k t l he => ?_, fun s n' hn => ?_⟩
  · simp [matchedRuleBody, Constraint.observed] at he
  · simp only [matchedRuleBody, Constraint.observed, List.mem_cons, Constraint.node.injEq,
      List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at hn
    obtain ⟨rfl, rfl⟩ := hn
    refine actionsLogged_of_observed fun A hA => ?_
    rw [Node.actions_ofSubst] at hA
    obtain ⟨ap, hap, rfl⟩ := List.mem_map.mp hA
    exact hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨ap, hap, rfl⟩)))

theorem unifiedIn_unifiedRuleBody {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat}
    {p : TimeMetaId} (hsub : ∀ c ∈ unifiedRuleBody lr u off p, c ∈ C) :
    UnifiedIn C (unifiedRuleBody lr u off p) :=
  unifiedIn_append.mpr ⟨unifiedIn_matchedRuleBody fun c hc =>
      hsub c (List.mem_append_left _ hc), unifiedIn_unifiedEquations u off⟩

/-- **The record of a step without actions** (`stepRecord`: `irecv`, a deconstruction rule). -/
theorem unifiedIn_stepRecord {lr : GLawfulProtocolRule Sig} {σ : TermMetaId → Sig.GTermPattern}
    {d : TimeMetaId} (h : lr.rule.actions = []) : UnifiedIn C (stepRecord lr σ d) := by
  refine ⟨fun s k t l he => ?_, fun s n' hn => ?_⟩
  · simp [stepRecord] at he
  · simp only [stepRecord, List.mem_cons, Constraint.node.injEq, List.mem_map, reduceCtorEq,
      and_false, exists_false, or_false] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact actionsLogged_of_nil (by rw [Node.actions_ofSubst, h]; rfl)

/-- **The exploitation of a premise** (`exploitAt`) keeps both conjuncts where it stands: the step
of `isend` or `fr` it adds concludes the premise itself, and logs its actions next to it. -/
theorem unifiedIn_exploitAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {s : TimeMetaId} {n : Node Sig} {base : Nat} {P : GFactPattern Sig} {l : Nat}
    (hn : Constraint.node s n ∈ C) (hP : n.premise? l = some P)
    (hsub : ∀ c ∈ exploitAt registry s base P l, c ∈ C) :
    UnifiedIn C (exploitAt registry s base P l) := by
  cases P with
  | KU t =>
      simp only [exploitAt] at hsub ⊢
      split
      · exact ⟨fun _ _ _ _ he => by simp [Constraint.observed, Constraint.ltIdx] at he,
          fun _ _ hn => by simp [Constraint.observed, Constraint.ltIdx] at hn⟩
      · exact unifiedIn_nil
  | In t =>
      simp only [exploitAt] at hsub ⊢
      split
      · rename_i hev
        simp only [hev, ↓reduceIte] at hsub
        refine unifiedIn_append.mpr ⟨unifiedIn_nodeBody fun c hc =>
          hsub c (List.mem_append_left _ hc), ?_⟩
        refine ⟨fun s' k t' l' he => ?_, fun _ _ hn' => by
          simp [Constraint.observed, Constraint.ltIdx] at hn'⟩
        simp only [Constraint.observed, Constraint.ltIdx, List.mem_cons, Constraint.edge.injEq,
          reduceCtorEq, List.not_mem_nil, or_false] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact ⟨⟨AttackerRules.isend Sig, [t]⟩, n, .In t, .In t,
          hsub _ (List.mem_append_left _ List.mem_cons_self), hn, rfl, hP, fun _ _ => rfl⟩
      · exact unifiedIn_nil
  | Fr t =>
      simp only [exploitAt] at hsub ⊢
      split
      · rename_i hev
        simp only [hev, ↓reduceIte] at hsub
        refine unifiedIn_append.mpr ⟨unifiedIn_nodeBody fun c hc =>
          hsub c (List.mem_append_left _ hc), ?_⟩
        refine ⟨fun s' k t' l' he => ?_, fun _ _ hn' => by simp at hn'⟩
        simp only [List.mem_cons, Constraint.edge.injEq, List.not_mem_nil, or_false] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact ⟨⟨AttackerRules.fr Sig, [t]⟩, n, .Fr t, .Fr t,
          hsub _ (List.mem_append_left _ List.mem_cons_self), hn, rfl, hP, fun _ _ => rfl⟩
      · exact unifiedIn_nil
  | Out _ | KD _ | ProtoFact _ _ => simp [exploitAt]

/-- **The exploitation of a node's premises** keeps both conjuncts where it stands. -/
theorem unifiedIn_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {s : TimeMetaId} {n : Node Sig} {base : Nat} (hn : Constraint.node s n ∈ C)
    (hsub : ∀ c ∈ exploitPremises registry n s base, c ∈ C) :
    UnifiedIn C (exploitPremises registry n s base) := by
  refine ⟨fun s' k t l he => ?_, fun s' n' hn' => ?_⟩
  · obtain ⟨⟨P, l'⟩, hPl, he⟩ := List.mem_flatMap.mp he
    exact (unifiedIn_exploitAt registry hn (Node.premise?_of_mem_zipIdx hPl) fun c hc =>
      hsub c (List.mem_flatMap.mpr ⟨_, hPl, hc⟩)).1 s' k t l he
  · obtain ⟨⟨P, l'⟩, hPl, hn'⟩ := List.mem_flatMap.mp hn'
    exact (unifiedIn_exploitAt registry hn (Node.premise?_of_mem_zipIdx hPl) fun c hc =>
      hsub c (List.mem_flatMap.mpr ⟨_, hPl, hc⟩)).2 s' n' hn'

/-- **A body with its node's premises exploited** keeps both conjuncts where it stands, where the
body does. -/
theorem unifiedIn_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} {base : Nat} (hb : UnifiedIn C body)
    (hsub : ∀ c ∈ withExploit registry body base, c ∈ C) :
    UnifiedIn C (withExploit registry body base) := by
  unfold withExploit at hsub ⊢
  split
  · rename_i s n rest
    refine unifiedIn_append.mpr ⟨hb, unifiedIn_exploitPremises registry
      (hsub _ (List.mem_append_left _ List.mem_cons_self)) fun c hc =>
        hsub c (List.mem_append_right _ hc)⟩
  · exact hb

/-- A deconstruction rule logs no action. -/
theorem actions_of_isDeconstruction {r : GProtocolRule Sig} (h : r.isDeconstruction = true) :
    r.actions = [] := by
  unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact hc.1.1
  · cases h

/-- **The node of a rule for a goal, with its premises exploited**, keeps both conjuncts where it
stands. -/
theorem unifiedIn_ruleBody (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat} {p : TimeMetaId} {base : Nat}
    (hsub : ∀ c ∈ withExploit registry (unifiedRuleBody lr u off p) base, c ∈ C) :
    UnifiedIn C (withExploit registry (unifiedRuleBody lr u off p) base) :=
  unifiedIn_withExploit registry (unifiedIn_unifiedRuleBody fun c hc =>
    hsub c (subset_withExploit registry _ base hc)) hsub

end Builders

/-- The `coerce` of `t` at `#j` logs `KU t`. -/
theorem coerce_actions (t : Sig.GTermPattern) :
    (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t).actions = [.KU t] := by
  rw [Node.actions_ofSubst]
  rfl

/-- **The context logs `KU t` at `#j` after its definitions**: the pattern it logs is `t` after
them, and no solution of its equations sees them (`eval_resolveN_of_unifies`). -/
theorem obs_of_logsKUAfter (T : GTheory Sig) {ctx : Ctx Sig} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T ctx.expand) ((ctxDefs T ctx.expand).length + 1))
      ctx.expand (resolveN (ctxDefs T ctx.expand) ((ctxDefs T ctx.expand).length + 1) t) j =
        true) :
    ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified ctx (.KU t) B := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    obtain ⟨rfl, hres⟩ := hct
    refine ⟨.KU a, observed_of_mem_expand hc, fun θ hθ => ?_⟩
    have hθ' : Unifies θ ctx.expand := unifies_expand_iff.mpr hθ
    have := congrArg (fun p => GTermPattern.eval p θ) hres
    simp only [eval_resolveN_of_unifies _ hθ'] at this
    simp [GActionPattern.eval, this]
  · cases hct

/-- **A logged `KU`**, as the context logs it or after its definitions (`KULoggedAt`), is an action
the context observes at its slot that every solution makes one with it. -/
theorem KULoggedAt.observed {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : KULoggedAt registry ctx t j) :
    ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified ctx (.KU t) B := by
  rcases h with h | h
  · exact ⟨.KU t, observed_of_mem_expand h, fun _ _ => rfl⟩
  · exact obs_of_logsKUAfter registry.theory h

/-! ## A substitution -/

/-- The conclusion of a node, and of the node with its instance substituted, are one pattern of
the rule, under the two instances. -/
theorem conclusion?_subst {ρ : TermMetaId → Sig.GTermPattern} {n : Node Sig} {k : Nat}
    {F : GFactPattern Sig} (hF : n.conclusion? k = some F) :
    ∃ C₀ : GFactPattern Sig, (n.subst ρ).conclusion? k = some (C₀.subst (n.subst ρ).σ) ∧
      F = C₀.subst n.σ := by
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hF
  exact ⟨C₀, by simp [Node.conclusion?, Node.subst, hC₀], rfl⟩

/-- The premise of a node, and of the node with its instance substituted, are one pattern of the
rule, under the two instances. -/
theorem premise?_subst {ρ : TermMetaId → Sig.GTermPattern} {n : Node Sig} {l : Nat}
    {G : GFactPattern Sig} (hG : n.premise? l = some G) :
    ∃ P₀ : GFactPattern Sig, (n.subst ρ).premise? l = some (P₀.subst (n.subst ρ).σ) ∧
      G = P₀.subst n.σ := by
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hG
  exact ⟨P₀, by simp [Node.premise?, Node.subst, hP₀], rfl⟩

/-- A conclusion of a node is a conclusion of its rule under its instance. -/
theorem conclusion?_eq {n : Node Sig} {k : Nat} {F : GFactPattern Sig}
    (hF : n.conclusion? k = some F) :
    ∃ C₀, n.rule.rule.conclusions[k]? = some C₀ ∧ F = C₀.subst n.σ := by
  obtain ⟨C₀, hC₀, rfl⟩ := Option.map_eq_some_iff.mp hF
  exact ⟨C₀, hC₀, rfl⟩

/-- A premise of a node is a premise of its rule under its instance. -/
theorem premise?_eq {n : Node Sig} {l : Nat} {G : GFactPattern Sig}
    (hG : n.premise? l = some G) :
    ∃ P₀, n.rule.rule.premises[l]? = some P₀ ∧ G = P₀.subst n.σ := by
  obtain ⟨P₀, hP₀, rfl⟩ := Option.map_eq_some_iff.mp hG
  exact ⟨P₀, hP₀, rfl⟩

/-- A substitution a valuation does not see keeps every value under it. -/
theorem _root_.Tamalean.Core.GTermPattern.eval_subst_of {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).eval θ = θ m) (P : Sig.GTermPattern) :
    (P.subst ρ).eval θ = P.eval θ := by
  rw [GTermPattern.eval_subst, funext hρ]

/-- A substitution a valuation does not see keeps every action's value under it. -/
theorem _root_.Tamalean.Core.GActionPattern.eval_subst_of {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).eval θ = θ m) (A : GActionPattern Sig) :
    (A.subst ρ).eval θ = A.eval θ := by
  rw [GActionPattern.eval_subst, funext hρ]

/-- A substitution leaves an equation as it is, or substitutes both its sides. -/
theorem substitute_eqTerm (T : GTheory Sig) (x : TermMetaId) (t a b : Sig.GTermPattern) :
    Constraint.substitute T x t (.formula (.atom true (.mEq a b))) =
        .formula (.atom true (.mEq a b)) ∨
      Constraint.substitute T x t (.formula (.atom true (.mEq a b))) =
        .formula (.atom true (.mEq (a.subst (substAt x t)) (b.subst (substAt x t)))) := by
  simp only [Constraint.substitute, substFormula]
  split
  · exact .inl rfl
  · exact .inr rfl

/-- A substitution substitutes an observed action. -/
theorem substitute_observed (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (B : GActionPattern Sig) (s : TimeMetaId) :
    Constraint.substitute T x t (Constraint.observed B s) =
      Constraint.observed (B.subst (substAt x t)) s := by
  simp [Constraint.substitute, substFormula, Constraint.observed, definesAt,
    NNFFormula.captureFree, NNFFormula.subst, FormulaAtom.subst]

/-- A solution of the equations that solves the defining equation does not see the
substitution. -/
theorem eval_substAt {θ : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (hx : θ x = t.eval θ) (m : TermMetaId) : (substAt x t m).eval θ = θ m := by
  unfold substAt
  split
  · rename_i h; subst h; exact hx.symm
  · rfl

/-- **A solution of a substituted context that solves the defining equation solves the
context**: it does not see the substitution, so each equation of the context, substituted or left
as it is, has one value on both sides. -/
theorem unifies_of_substitute (T : GTheory Sig) {ctx Y : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {θ : Sig.TermValuation}
    (hθ : Unifies θ (Y ++ ctx.map (Constraint.substitute T x t))) (hx : θ x = t.eval θ) :
    Unifies θ ctx := fun a b hm => by
  have hρ := eval_substAt hx
  have hc := List.mem_append_right Y (List.mem_map_of_mem (f := Constraint.substitute T x t) hm)
  rcases substitute_eqTerm T x t a b with he | he
  · rw [he] at hc
    exact hθ a b hc
  · rw [he] at hc
    have := hθ _ _ hc
    rwa [GTermPattern.eval_subst_of hρ, GTermPattern.eval_subst_of hρ] at this

/-- **A substituted context, with the defining equation, keeps both conjuncts**: a solution of
its equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; the edges are the context's, between the substituted nodes, and the
observations are substituted with the nodes. -/
theorem unifiedIn_substitute (registry : GRuleRegistry Sig) {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {Y : Ctx Sig} (hY : ∀ c ∈ Y, c.cat = .equation)
    (hctx : UnifiedIn ctx ctx)
    (hdef : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ) :
    UnifiedIn (Y ++ ctx.map (Constraint.substitute registry.theory x t))
      (Y ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  have hmem : ∀ c ∈ ctx, Constraint.substitute registry.theory x t c ∈
      Y ++ ctx.map (Constraint.substitute registry.theory x t) :=
    fun c hc => List.mem_append_right _ (List.mem_map_of_mem hc)
  -- a solution of the case solves the context
  have hU : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      Unifies θ ctx := fun θ hθ => unifies_of_substitute registry.theory hθ (hdef θ hθ)
  have hfrom : ∀ c, c ∈ Y ++ ctx.map (Constraint.substitute registry.theory x t) →
      c.cat ≠ .equation → ∃ d ∈ ctx, Constraint.substitute registry.theory x t d = c :=
    fun c hc hne => by
      rcases List.mem_append.mp hc with hc | hc
      · exact absurd (hY c hc) hne
      · exact List.mem_map.mp hc
  refine ⟨fun s k u l he => ?_, fun s n' hn' => ?_⟩
  · obtain ⟨d, hd, hde⟩ := hfrom _ he nofun
    rw [Constraint.substitute_eq_edge hde] at hd
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hctx.1 s k u l hd
    obtain ⟨C₀, hC, rfl⟩ := conclusion?_subst (ρ := substAt x t) hF
    obtain ⟨P₀, hP, rfl⟩ := premise?_subst (ρ := substAt x t) hG
    refine ⟨_, _, _, _, hmem _ hn, hmem _ hn', hC, hP, fun θ hθ => ?_⟩
    have hρ := eval_substAt (hdef θ hθ)
    rw [Node.eval_fact_subst hρ, Node.eval_fact_subst hρ]
    exact hu θ (hU θ hθ)
  · obtain ⟨d, hd, hde⟩ := hfrom _ hn' nofun
    obtain ⟨n, rfl, rfl⟩ := Constraint.substitute_eq_node hde
    intro A' hA'
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨B, hB, hu⟩ := hctx.2 s n hd _ (List.mem_map_of_mem hA₀)
    have hB' := hmem _ hB
    rw [substitute_observed] at hB'
    refine ⟨B.subst (substAt x t), hB', fun θ hθ => ?_⟩
    have hρ := eval_substAt (hdef θ hθ)
    rw [Node.eval_action_subst hρ, GActionPattern.eval_subst_of hρ]
    exact hu θ (hU θ hθ)

/-- What a substitution puts in front of the context is its definition, an equation. -/
theorem SubstituteFits.equations {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {X : Ctx Sig} (hf : SubstituteFits registry ctx x t X) :
    ∀ c ∈ X, c.cat = .equation := by
  rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact fun _ h => nomatch h
  · exact fun c hc => by rw [List.mem_singleton.mp hc]; rfl

/-- **Every solution of a substituted context solves the definition**: the context records it,
and the substitution leaves it as it is (`definesAt`), or the case states it in front. -/
theorem SubstituteFits.solves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {X : Ctx Sig} (hf : SubstituteFits registry ctx x t X) :
    ∀ θ, Unifies θ (X ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ := by
  rcases hf.2 with ⟨hm, rfl⟩ | ⟨-, rfl⟩
  · intro θ hθ
    have hfix : ∀ a b, (a = .metaVar x ∧ b = t ∨ a = t ∧ b = .metaVar x) →
        Constraint.substitute registry.theory x t (Constraint.eqTerm a b) =
          Constraint.eqTerm a b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp [Constraint.substitute, substFormula, definesAt, Constraint.eqTerm]
    rcases hm with hm | hm
    · have hc := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
      rw [hfix _ _ (.inl ⟨rfl, rfl⟩)] at hc
      exact hθ _ _ hc
    · have hc := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
      rw [hfix _ _ (.inr ⟨rfl, rfl⟩)] at hc
      exact (hθ _ _ hc).symm
  · exact fun θ hθ => hθ _ _ List.mem_cons_self

/-! ## A rewriting -/

/-- **A rewriting whose data pass the scope's tests keeps the value of every pattern that passes
them**, over a structural carrier: a source that fails them occurs in no such pattern, and one
that passes them applies no destructor, nor does its target, so the two are equal as open terms
(`eval_eq_of_openEq`). -/
theorem _root_.Tamalean.Core.GTermPattern.eval_replaceP_of_scope {T : GTheory Sig}
    (hT : T.constructorStructural = true) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataPasses ShapeTest.scope = true)
    (hc : openEq T p q = true) (θ : Sig.TermValuation) (P : Sig.GTermPattern)
    (hP : P.passes ShapeTest.scope = true) : (P.replaceP p q).eval θ = P.eval θ := by
  cases hp : p.passes ShapeTest.scope
  · rw [GTermPattern.replaceP_of_passes hp P hP]
  · exact GTermPattern.replaceP_eval (eval_eq_of_openEq hT (GTermPattern.constructorOnly_of_scope hp)
      (GTermPattern.constructorOnly_of_scope (Reduction.normalize_scope hpq hp)) hc θ) P

theorem _root_.Tamalean.Core.GActionPattern.eval_replaceP_of_scope {T : GTheory Sig}
    (hT : T.constructorStructural = true) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataPasses ShapeTest.scope = true)
    (hc : openEq T p q = true) (θ : Sig.TermValuation) (A : GActionPattern Sig)
    (hA : A.passes ShapeTest.scope = true) : (A.replaceP p q).eval θ = A.eval θ := by
  cases hp : p.passes ShapeTest.scope
  · rw [GActionPattern.replaceP_of_passes hp A hA]
  · exact GActionPattern.replaceP_eval (eval_eq_of_openEq hT
      (GTermPattern.constructorOnly_of_scope hp)
      (GTermPattern.constructorOnly_of_scope (Reduction.normalize_scope hpq hp)) hc θ) A

theorem _root_.Tamalean.Core.GFactPattern.eval_replaceP_of_scope {T : GTheory Sig}
    (hT : T.constructorStructural = true) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataPasses ShapeTest.scope = true)
    (hc : openEq T p q = true) (θ : Sig.TermValuation) (F : GFactPattern Sig)
    (hF : F.passes ShapeTest.scope = true) : (F.replaceP p q).eval θ = F.eval θ := by
  cases hp : p.passes ShapeTest.scope
  · rw [GFactPattern.replaceP_of_passes hp F hF]
  · exact GFactPattern.replaceP_eval (eval_eq_of_openEq hT
      (GTermPattern.constructorOnly_of_scope hp)
      (GTermPattern.constructorOnly_of_scope (Reduction.normalize_scope hpq hp)) hc θ) F

/-- **A solution of a rewritten context that passes the shape tests of the scope solves the
context**, over a structural carrier: the rewriting keeps the value of both sides of each of its
equations (`GTermPattern.eval_replaceP_of_scope`). -/
theorem unifies_of_replaceP {registry : GRuleRegistry Sig}
    (hT : registry.theory.constructorStructural = true) {ctx : Ctx Sig} {p q : Sig.GTermPattern}
    (hf : NormalizeFits registry p q) (hsh : Passes ShapeTest.scope ctx) {θ : Sig.TermValuation}
    (hθ : Unifies θ (ctx.map (Constraint.replaceP p q))) : Unifies θ ctx := fun a b hm => by
  have hab := hsh _ hm
  simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace,
    TraceFormula.passes, Bool.and_eq_true] at hab
  have := hθ (a.replaceP p q) (b.replaceP p q) (List.mem_map_of_mem hm)
  rwa [GTermPattern.eval_replaceP_of_scope hT hf.2.2 hf.2.1 θ a hab.1,
    GTermPattern.eval_replaceP_of_scope hT hf.2.2 hf.2.1 θ b hab.2] at this

/-- **A rewriting keeps the value of every pattern of the instance of a node of a context that
passes the shape tests of the scope**, over a structural carrier. -/
theorem inst_eval_replaceP {registry : GRuleRegistry Sig}
    (hT : registry.theory.constructorStructural = true) {ctx : Ctx Sig} {p q : Sig.GTermPattern}
    (hf : NormalizeFits registry p q) (hsh : Passes ShapeTest.scope ctx) {s : TimeMetaId}
    {n : Node Sig} (hn : Constraint.node s n ∈ ctx) (θ : Sig.TermValuation) :
    ∀ P ∈ n.inst, (P.replaceP p q).eval θ = P.eval θ := fun P hP =>
  GTermPattern.eval_replaceP_of_scope hT hf.2.2 hf.2.1 θ P
    ((Node.passes_iff.mp (hsh _ hn)).2 P hP)

/-- **A rewriting of a context that passes the shape tests of the scope, over a structural
carrier, keeps both conjuncts**: every pattern of the context keeps its value under every
valuation (`GTermPattern.eval_replaceP_of_scope`), so the rewritten edges and actions are made
one by the same solutions. -/
theorem unifiedIn_replaceP {registry : GRuleRegistry Sig}
    (hT : registry.theory.constructorStructural = true) {ctx : Ctx Sig} {p q : Sig.GTermPattern}
    (hf : NormalizeFits registry p q) (hsh : Passes ShapeTest.scope ctx)
    (hctx : UnifiedIn ctx ctx) :
    UnifiedIn (ctx.map (Constraint.replaceP p q)) (ctx.map (Constraint.replaceP p q)) := by
  have hvalA := GActionPattern.eval_replaceP_of_scope hT hf.2.2 hf.2.1
  set R := Constraint.replaceP p q
  have hmem : ∀ c ∈ ctx, R c ∈ ctx.map R := fun c hc => List.mem_map_of_mem hc
  have hU : ∀ θ, Unifies θ (ctx.map R) → Unifies θ ctx := fun θ hθ =>
    unifies_of_replaceP hT hf hsh hθ
  have hinst : ∀ s n, Constraint.node s n ∈ ctx → ∀ θ, ∀ P ∈ n.inst,
      (P.replaceP p q).eval θ = P.eval θ := fun _ _ hn => inst_eval_replaceP hT hf hsh hn
  refine ⟨fun s k u l he => ?_, fun s n' hn' => ?_⟩
  · obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
    rw [Constraint.replaceP_eq_edge hde] at hd
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hctx.1 s k u l hd
    obtain ⟨C₀, hC₀, rfl⟩ := conclusion?_eq hF
    obtain ⟨P₀, hP₀, rfl⟩ := premise?_eq hG
    refine ⟨n.replaceP p q, n'.replaceP p q, C₀.subst (n.replaceP p q).σ,
      P₀.subst (n'.replaceP p q).σ, hmem _ hn, hmem _ hn',
      by simp [Node.conclusion?, Node.replaceP, hC₀],
      by simp [Node.premise?, Node.replaceP, hP₀], fun θ hθ => ?_⟩
    rw [Node.eval_fact_replaceP n (hinst s n hn θ),
      Node.eval_fact_replaceP n' (hinst u n' hn' θ)]
    exact hu θ (hU θ hθ)
  · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hn'
    obtain ⟨n, rfl, rfl⟩ := Constraint.replaceP_eq_node hde
    intro A' hA'
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨B, hB, hu⟩ := hctx.2 s n hd _ (List.mem_map_of_mem hA₀)
    refine ⟨B.replaceP p q, hmem _ hB, fun θ hθ => ?_⟩
    rw [Node.eval_action_replaceP n (hinst s n hd θ), hvalA θ B (hsh.observed hB)]
    exact hu θ (hU θ hθ)

/-! ## The source table -/

theorem rename_isFormula (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (c : Constraint Sig) : (c.rename σ ρ).isFormula = c.isFormula := by
  cases c <;> rfl

theorem rename_isFormulaOrSort (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isFormulaOrSort = c.isFormulaOrSort := by
  cases c <;> rfl

theorem rename_eq_edge {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {s t : TimeMetaId} {k l : Nat} (h : c.rename σ ρ = .edge s k t l) :
    ∃ s₀ t₀, c = .edge s₀ k t₀ l ∧ ρ s₀ = s ∧ ρ t₀ = t := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.edge.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **A positive atom of a goal is renamed at a use as the goal says**: the renaming of a case
gives the goal's metavariables and slots the use's (`useSubst`, `useSlots`), and every
metavariable and slot of the atom is the goal's. -/
theorem rename_goal_atom {goal : Ctx Sig} {a : FormulaAtom Sig}
    (hg : Constraint.formula (.atom true a) ∈ goal) (θ : TermMetaId → Sig.GTermPattern)
    (ς : TimeMetaId → TimeMetaId) (cU sU : Nat) :
    (Constraint.formula (.atom true a)).rename (useSubst θ (ctxTermCeil goal) cU)
        (useSlots ς (ctxSlotCeil goal) sU) =
      (Constraint.formula (.atom true a)).rename θ ς := by
  have hm : ∀ m ∈ (Constraint.formula (.atom true a) : Constraint Sig).termMetas,
      useSubst θ (ctxTermCeil goal) cU m = θ m := fun m hm => by
    simp [useSubst, le_ctxTermCeil_of_mem hg hm]
  have hs : ∀ i ∈ (Constraint.formula (.atom true a) : Constraint Sig).timeMetas,
      useSlots ς (ctxSlotCeil goal) sU i = ς i := fun i hi => by
    simp [useSlots, slot_lt_ctxSlotCeil hg hi]
  simp only [Constraint.termMetas, Constraint.timeMetas, NNFFormula.termMetas,
    NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace] at hm hs
  simp only [Constraint.rename, NNFFormula.subst, Constraint.formula.injEq,
    NNFFormula.atom.injEq, true_and]
  cases a with
  | action A i =>
      simp only [TraceFormula.termMetas, TraceFormula.timeMetas, List.mem_singleton,
        forall_eq] at hm hs
      simp only [FormulaAtom.subst, FormulaAtom.action.injEq]
      exact ⟨GActionPattern.subst_congr A hm, hs⟩
  | tLt i j =>
      simp only [TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hs
      simp [FormulaAtom.subst, hs.1, hs.2]
  | tEq i j =>
      simp only [TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hs
      simp [FormulaAtom.subst, hs.1, hs.2]
  | mEq l r =>
      simp only [TraceFormula.termMetas, List.mem_append] at hm
      simp only [FormulaAtom.subst, FormulaAtom.mEq.injEq]
      exact ⟨GTermPattern.subst_congr l fun m h => hm m (.inl h),
        GTermPattern.subst_congr r fun m h => hm m (.inr h)⟩

theorem rename_eq_atom {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {b : Bool} {a' : FormulaAtom Sig}
    (h : c.rename σ ρ = .formula (.atom b a')) :
    ∃ a₀, c = .formula (.atom b a₀) ∧ a₀.subst σ ρ = a' := by
  cases c with
  | formula φ =>
      cases φ <;> simp only [Constraint.rename, NNFFormula.subst, Constraint.formula.injEq,
        reduceCtorEq, NNFFormula.atom.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.rename] at h

/-- **A goal's positive atom, renamed into a case, is in the using context's expansion**, where
the entry applies there (`SourceEntry.goalAt`): the goal's constraints, with the use's patterns
and slots, are. -/
theorem renamed_goal_mem_expand (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoalAt : e.goalAt registry ctx u = true) {g : Constraint Sig} (hg : g ∈ e.goal)
    {a' : FormulaAtom Sig} (hga : e.renameAt next u g = .formula (.atom true a')) :
    Constraint.formula (.atom true a') ∈ ctx.expand := by
  obtain ⟨a₀, rfl, -⟩ := rename_eq_atom hga
  have hfound := List.all_eq_true.mp hgoalAt _ hg
  simp only [Bool.and_eq_true] at hfound
  have hr : (Constraint.formula (.atom true a₀)).rename u.termOf u.slotOf =
      .formula (.atom true a') :=
    (rename_goal_atom hg u.termOf u.slotOf next.term next.slot).symm.trans hga
  rw [hr] at hfound
  simp only [Constraint.foundIn] at hfound
  exact List.contains_iff_mem.mp hfound.2

/-- **A goal's positive atom, renamed into a case, is the using context's**, where the entry
applies there: it is in the context's expansion (`renamed_goal_mem_expand`), and an atom that is
no ordering is so in the context. -/
theorem renamed_goal_mem (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoalAt : e.goalAt registry ctx u = true) {g : Constraint Sig} (hg : g ∈ e.goal)
    {a' : FormulaAtom Sig} (hga : e.renameAt next u g = .formula (.atom true a'))
    (hlt : ∀ i j, a' ≠ .tLt i j) : Constraint.formula (.atom true a') ∈ ctx :=
  mem_of_mem_expand_atom hlt (renamed_goal_mem_expand registry hgoalAt hg hga)

section CaseAt

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry] {e : SourceEntry Sig}
  {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}

/-- **A case keeps what is no formula and no sort condition of its leaf**, renamed: the goal it
leaves out has formulas and sort conditions only. -/
theorem caseAt_keep (hgoal : e.goal.formulasAndSortsB = true) {c : Constraint Sig}
    (hc : c ∈ leaf) (hf : c.isFormulaOrSort = false) :
    e.renameAt next u c ∈ (leaf.map (e.renameAt next u)).filter
      fun c => !(e.goal.map (e.renameAt next u)).contains c := by
  refine List.mem_filter.mpr ⟨List.mem_map_of_mem hc, ?_⟩
  cases hin : (e.goal.map (e.renameAt next u)).contains (e.renameAt next u c)
  · rfl
  · exfalso
    obtain ⟨g, hg, hgc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
    have h1 := List.all_eq_true.mp hgoal g hg
    have h2 : (e.renameAt next u g).isFormulaOrSort = (e.renameAt next u c).isFormulaOrSort := by
      rw [hgc]
    have hren : ∀ c, e.renameAt next u c = c.rename (useSubst u.termOf (ctxTermCeil e.goal)
        next.term) (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot) := fun _ => rfl
    rw [hren, hren, rename_isFormulaOrSort, rename_isFormulaOrSort, h1, hf] at h2
    cases h2

/-- **A positive atom of a leaf, renamed, is the case's or the using context's**, where the entry
applies there: an atom the case leaves out is the goal's, renamed, and the using context's in
its expansion (`renamed_goal_mem_expand`). -/
theorem caseAt_atom_expand (hgoalAt : e.goalAt registry ctx u = true) {c : Constraint Sig}
    (hc : c ∈ leaf) {a' : FormulaAtom Sig}
    (hca : e.renameAt next u c = .formula (.atom true a')) :
    Constraint.formula (.atom true a') ∈ (leaf.map (e.renameAt next u)).filter
        (fun c => !(e.goal.map (e.renameAt next u)).contains c) ∨
      Constraint.formula (.atom true a') ∈ ctx.expand := by
  cases hin : (e.goal.map (e.renameAt next u)).contains (e.renameAt next u c)
  · rw [← hca]
    exact .inl (List.mem_filter.mpr ⟨List.mem_map_of_mem hc, by rw [hin]; rfl⟩)
  · obtain ⟨g, hg, hgc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
    exact .inr (renamed_goal_mem_expand registry hgoalAt hg (hgc.trans hca))

/-- **A positive atom of a leaf that is no ordering, renamed, is the case's or the using
context's.** -/
theorem caseAt_atom (hgoalAt : e.goalAt registry ctx u = true) {c : Constraint Sig}
    (hc : c ∈ leaf) {a' : FormulaAtom Sig} (hca : e.renameAt next u c = .formula (.atom true a'))
    (hlt : ∀ i j, a' ≠ .tLt i j) :
    Constraint.formula (.atom true a') ∈ ((leaf.map (e.renameAt next u)).filter
      fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx := by
  rcases caseAt_atom_expand registry hgoalAt hc hca with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (mem_of_mem_expand_atom hlt h)

/-- **A solution of a case solves its leaf, through the renaming.** -/
theorem caseAt_unifies (hgoalAt : e.goalAt registry ctx u = true) {θ : Sig.TermValuation}
    (hθ : Unifies θ (((leaf.map (e.renameAt next u)).filter
      fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx)) :
    Unifies (fun m => (useSubst u.termOf (ctxTermCeil e.goal) next.term m).eval θ) leaf :=
  fun a b hm => by
    have := hθ _ _ (caseAt_atom registry hgoalAt hm rfl fun _ _ => nofun)
    rwa [GTermPattern.eval_subst, GTermPattern.eval_subst] at this

end CaseAt

/-- **A case of an entry keeps both conjuncts**, where the entry's leaf does and its goal has no
constraint but formulas: the case renames the leaf's nodes, edges, equations and observations
alike, keeps every node and edge, and leaves out only constraints of the goal, renamed, which the
using context has (`SourceEntry.goalAt`).  A solution of the case gives, through the renaming, a
solution of the leaf. -/
theorem unifiedIn_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : e.goal.formulasAndSortsB = true) (hgoalAt : e.goalAt registry ctx u = true)
    (hleaf : UnifiedIn leaf leaf) :
    UnifiedIn (((leaf.map (e.renameAt next u)).filter
        fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx)
      ((leaf.map (e.renameAt next u)).filter
        fun c => !(e.goal.map (e.renameAt next u)).contains c) := by
  set σ := useSubst u.termOf (ctxTermCeil e.goal) next.term
  have hren : ∀ c, e.renameAt next u c = c.rename σ
      (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot) := fun _ => rfl
  refine ⟨fun s k t l he => ?_, fun s n₁ hn₁ => ?_⟩
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := rename_eq_edge (hren c ▸ hce)
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hleaf.1 s₀ k t₀ l hc
    refine ⟨_, _, F.subst σ, G.subst σ, List.mem_append_left _ (caseAt_keep hgoal hn rfl),
      List.mem_append_left _ (caseAt_keep hgoal hn' rfl), ?_, ?_, fun θ hθ => ?_⟩
    · rw [Node.conclusion?_rename, hF]; rfl
    · rw [Node.premise?_rename, hG]; rfl
    · rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
      exact hu _ (caseAt_unifies registry hgoalAt hθ)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hn₁).1
    obtain ⟨s₀, n, rfl, rfl, rfl⟩ := Constraint.rename_eq_node (hren c ▸ hce)
    intro A₁ hA₁
    rw [Node.actions_rename] at hA₁
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA₁
    obtain ⟨B, hB, hu⟩ := hleaf.2 s₀ n hc A hA
    refine ⟨B.subst σ, caseAt_atom registry hgoalAt hB rfl fun _ _ => nofun, fun θ hθ => ?_⟩
    rw [GActionPattern.eval_subst, GActionPattern.eval_subst]
    exact hu _ (caseAt_unifies registry hgoalAt hθ)

/-- A context without constraints but formulas and sort conditions has no node and no edge: it
keeps both conjuncts. -/
theorem unifiedIn_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    UnifiedIn ctx ctx :=
  ⟨fun _ _ _ _ he => by simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ he,
    fun _ _ hn => by simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hn⟩

/-! ## The invariant on the framework -/

/-- **The invariant**: a node is good where its actions are observed at its slot
(`ActionsLogged`), an edge where it joins two facts (`EdgeJoins`), both under every solution of
the context's equations.  It constrains nodes and edges. -/
def unifiedInv : LocalInv Sig where
  Good C c := (∀ s n, c = .node s n → ActionsLogged C s n) ∧
    ∀ s k t l, c = .edge s k t l → EdgeJoins C s k t l
  mono h hC := ⟨fun s n hc => (h.1 s n hc).mono fun _ hd => hC hd,
    fun s k t l hc => (h.2 s k t l hc).mono fun _ hd => hC hd⟩
  cats k := k == .node || k == .edge
  off {_ c} h := ⟨fun s n hc => by subst hc; simp [Constraint.cat] at h,
    fun s k t l hc => by subst hc; simp [Constraint.cat] at h⟩

/-- What a part of `C` that keeps both conjuncts in `C` has is good in `C`. -/
theorem UnifiedIn.good {C X : Ctx Sig} (h : UnifiedIn C X) : ∀ d ∈ X, unifiedInv.Good C d :=
  fun _ hd => ⟨fun s n hn => h.2 s n (hn ▸ hd), fun s k t l he => h.1 s k t l (he ▸ hd)⟩

theorem holds_unifiedInv {ctx : Ctx Sig} :
    (unifiedInv (Sig := Sig)).Holds ctx ↔ UnifiedIn ctx ctx :=
  ⟨fun h => ⟨fun s k t l he => (h _ he).2 s k t l rfl, fun s n hn => (h _ hn).1 s n rfl⟩,
    fun h => h.good⟩

/-- **An edge a piece adds joins two facts that every solution of the case makes one**: the
equations the case adds with it equate them (`EdgeFrom`). -/
theorem EdgeFrom.joins {registry : GRuleRegistry Sig} {ctx C : Ctx Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} (h : EdgeFrom registry ctx C s k t l) (hctx : ctx ⊆ C) :
    EdgeJoins C s k t l := by
  cases h with
  | provides hn hP hfp hu hnode heqs =>
      refine ⟨_, _, _, _, hnode, hctx (mem_nodesAt (List.mem_of_mem_head? hn)), ?_, hP,
        fun θ hθ => unifyFact_equates hu fun a b hm => hθ a b (heqs hm)⟩
      rw [Node.conclusion?_ofSubst, hfp]
      rfl
  | ends hc ha hw hE heqs =>
      obtain ⟨na, hna, hka⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨nw, hnw, hlw⟩ := Option.bind_eq_some_iff.mp hw
      refine ⟨na, nw, _, _, hctx (mem_nodesAt (List.mem_of_mem_head? hna)),
        hctx (mem_nodesAt (List.mem_of_mem_head? hnw)), hka, hlw, fun θ hθ => ?_⟩
      unfold unifyParts at hE
      split at hE
      · cases hE
      · cases hE
        have hparts := unifyPartsN_equates (θ := θ) alignDepth _ _ fun e he =>
          hθ e.1 e.2 (heqs (List.mem_map.mpr ⟨e, he, rfl⟩))
        have hU : Unifies θ ctx := hθ.mono fun _ hd => hctx hd
        rw [afterDefs, afterDefs, eval_resolveN_of_unifies _ hU,
          eval_resolveN_of_unifies _ hU] at hparts
        simp [GFactPattern.eval, hparts]
  | @unfolds _ _ _ _ a lr u off _ _ carrier hc ha hkd hu hnode heqs =>
      obtain ⟨na, hna, hka⟩ := Option.bind_eq_some_iff.mp ha
      refine ⟨na, _, _, .KD (carrier.subst (u.1.toSubstOffset off)),
        hctx (mem_nodesAt (List.mem_of_mem_head? hna)), hnode, hka, ?_, fun θ hθ => ?_⟩
      · rw [Node.premise?_ofSubst, hkd]
        rfl
      · have hcar := unifyTerm_equates hu (θ := θ) fun a b hm => hθ a b (heqs hm)
        rw [afterDefs, eval_resolveN_of_unifies _ (hθ.mono fun _ hd => hctx hd)] at hcar
        simp [GFactPattern.eval, hcar]

/-- **Every piece keeps the invariant**: a step observes its node's actions next to it and its
exploitation's edges join the premise to the step that concludes it; a recorded step and its
exploitation likewise, its node of a rule without actions; a `coerce` logs the `KU` the context
logs; an edge joins what the equations beside it equate; a case of the table renames a leaf that
keeps both; every other piece adds no node and no edge. -/
theorem unified_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : unifiedInv.OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table unifiedInv := by
  intro p
  cases p
  case step lr u off p base =>
    intro _ _ _ _ _ _ hp
    exact (unifiedIn_ruleBody registry fun _ hc => hp hc).good
  case recorded lr u off d base =>
    intro _ _ _ hf _ _ hp
    have hact : lr.rule.actions = [] := by
      rcases hf.2.2.2.1 with ⟨rfl, -⟩ | ⟨-, hdec, -⟩
      · rfl
      · exact actions_of_isDeconstruction hdec
    exact (unifiedIn_append.mpr ⟨unifiedIn_withExploit registry (unifiedIn_stepRecord hact)
      fun _ hc => hp (List.mem_append_left _ hc), unifiedIn_unifiedEquations u off⟩).good
  case coerce t j =>
    intro _ _ _ hf _ hctx _ c hc
    simp only [Piece.denote, List.mem_singleton] at hc
    subst hc
    refine ⟨fun s n hn => ?_, fun _ _ _ _ he => (by cases he)⟩
    simp only [Constraint.node.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    intro A hA
    rw [coerce_actions, List.mem_singleton] at hA
    subst hA
    obtain ⟨B, hB, hu⟩ := KULoggedAt.observed hf
    exact ⟨B, hctx hB, hu.mono fun _ hd => hctx hd⟩
  case edge s k t l =>
    intro _ _ _ hf _ hctx _ c hc
    simp only [Piece.denote, List.mem_singleton] at hc
    subst hc
    refine ⟨fun _ _ hn => (by cases hn), fun s' k' t' l' he => ?_⟩
    simp only [Constraint.edge.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact EdgeFrom.joins hf hctx
  case imported e n u leaf =>
    intro _ _ _ hf _ hctx hp
    obtain ⟨rfl, he, hleaf, happ, -⟩ := hf
    simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
    exact ((unifiedIn_caseAt registry (ht e he).1 happ.1.1.1 (holds_unifiedInv.mp ((ht e he).2 leaf hleaf))).mono
      fun _ hd => (List.mem_append.mp hd).elim (fun h => hp h) fun h => hctx h).good
  all_goals exact Piece.keeps_of_framed registry table rfl

/-- **Both rewrites keep the invariant, with the shape tests**: a substitution keeps the defining
equation, which every solution of the case solves (`unifiedIn_substitute`); a rewriting of a
context that passes the shape tests keeps every value (`unifiedIn_replaceP`). -/
theorem unified_rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (unifiedInv (Sig := Sig)).RewritesWhere registry (shapeInv ShapeTest.scope) where
  substitute hf _ hu := holds_unifiedInv.mpr
    (unifiedIn_substitute registry hf.equations (holds_unifiedInv.mp hu) hf.solves)
  normalize hf hsh hu :=
    holds_unifiedInv.mpr (unifiedIn_replaceP hT hf hsh (holds_unifiedInv.mp hu))

end Tamalean.Core.Refutation.Search
