module

public import Tamalean.Metatheory.Search.Invariant.Unifiers
public import Tamalean.Metatheory.Search.Invariant.Shape
import Tamalean.Metatheory.Proof.Checker.RenameSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Search.Invariant.Decompositions
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Normalized.NodeSound

/-!
# Every edge joins one fact, and every action is observed, under every solution of the equations

Two fields of the invariant of reached contexts (`Invariant.edgesUnified`,
`Invariant.actionsUnified`), proved together, over every solution of the
context's equations modulo the carrier's theory (`Unifies`, `Invariant/Unifiers.lean`), for every
carrier:

* **every edge joins two facts that every solution gives one normal form** (`EdgesUnified`): the
  conclusion and the premise of nodes at its two slots;
* **every node's actions are observed at the node's slot** (`ActionsUnified`), each as an action
  that every solution gives the normal form of the node's.

Stating them over every solution, and not after the context's definitions, is what makes them
invariants.  Which equation a context reads as a definition depends on the order it records them
in (`ctxDefs`): where the context defines `?x` as `f(?w)` and a node has the premise `F(?x)`,
`solvePremise` by a rule concluding `F(f(z))` records `f(?z') = ?x`, which the definitions do not
take, so the edge's two facts are `F(f(?z'))` and `F(f(?w))` after them; and a substitution can
change which equation defines a metavariable.  Every solution gives the two facts one normal
form all the same, since it solves `f(?z') = ?x` and `?x = f(?w)`.  At a leaf that passes the solved check's
condition on equations, the definitions themselves are such a solution, and the two conjuncts
give that edges join and actions are observed after the definitions, as the construction reads
the leaf (`SolvedForm.edgesJoin_of_edgesUnified`, `Metatheory/Search/SolvedFormSound.lean`).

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
* a case of a graph source is a renamed leaf, which keeps both with its goal behind it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}

/-! ## The nodes and edges the pieces add -/

/-- Constraints of no category but equations keep both conjuncts everywhere. -/
theorem unifiedIn_of_equations {C X : Ctx Sig} (h : ∀ c ∈ X, c.cat = .equation) :
    UnifiedIn T C X :=
  ⟨fun _ _ _ _ he => absurd (h _ he) (by simp [Constraint.cat]),
    fun _ _ hn => absurd (h _ hn) (by simp [Constraint.cat])⟩

theorem unifiedIn_unifiedEquations {C : Ctx Sig} (u : Unified Sig) (off : Nat) :
    UnifiedIn T C (u.equations off) :=
  unifiedIn_of_equations fun _ hc => cat_unifiedEquations hc

section Builders

variable {C : Ctx Sig}

/-- A node whose actions `C` observes at its slot, as the same patterns, has them logged. -/
theorem actionsLogged_of_observed {s : TimeMetaId} {n : Node Sig}
    (h : ∀ A ∈ n.actions, Constraint.observed A s ∈ C) : ActionsLogged T C s n :=
  fun A hA => ⟨A, h A hA, fun _ _ => rfl⟩

/-- A node without actions has them logged everywhere. -/
theorem actionsLogged_of_nil {s : TimeMetaId} {n : Node Sig} (h : n.actions = []) :
    ActionsLogged T C s n := by
  intro A hA
  rw [h] at hA
  cases hA

/-- **A node with its side conditions and actions** (`nodeBody`) keeps both conjuncts where it
stands: its actions are observed next to it. -/
theorem unifiedIn_nodeBody {n : Node Sig} {p : TimeMetaId} (hsub : ∀ c ∈ nodeBody n p, c ∈ C) :
    UnifiedIn T C (nodeBody n p) := by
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
    UnifiedIn T C (matchedRuleBody lr σ off p) := by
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
    UnifiedIn T C (unifiedRuleBody lr u off p) :=
  unifiedIn_append.mpr ⟨unifiedIn_matchedRuleBody fun c hc =>
      hsub c (List.mem_append_left _ hc), unifiedIn_unifiedEquations u off⟩

/-- **The record of a step without actions** (`stepRecord`: `irecv`, a deconstruction rule). -/
theorem unifiedIn_stepRecord {lr : GLawfulProtocolRule Sig} {σ : TermMetaId → Sig.GTermPattern}
    {d : TimeMetaId} (h : lr.rule.actions = []) : UnifiedIn T C (stepRecord lr σ d) := by
  refine ⟨fun s k t l he => ?_, fun s n' hn => ?_⟩
  · simp [stepRecord] at he
  · simp only [stepRecord, List.mem_singleton, Constraint.node.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact actionsLogged_of_nil (by rw [Node.actions_ofSubst, h]; rfl)

/-- **The exploitation of a premise** (`exploitAt`) keeps both conjuncts where it stands: the step
of `isend` or `fr` it adds concludes the premise itself, and logs its actions next to it. -/
theorem unifiedIn_exploitAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {s : TimeMetaId} {n : Node Sig} {base : Nat} {P : GFactPattern Sig} {l : Nat}
    (hn : Constraint.node s n ∈ C) (hP : n.premise? l = some P)
    (hsub : ∀ c ∈ exploitAt registry s base P l, c ∈ C) :
    UnifiedIn T C (exploitAt registry s base P l) := by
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
        exact ⟨⟨TextbookAttacker.fr Sig, [t]⟩, n, .Fr t, .Fr t,
          hsub _ (List.mem_append_left _ List.mem_cons_self), hn, rfl, hP, fun _ _ => rfl⟩
      · exact unifiedIn_nil
  | Out _ | KD _ | K _ | ProtoFact _ _ => simp [exploitAt]

/-- **The exploitation of a node's premises** keeps both conjuncts where it stands. -/
theorem unifiedIn_exploitPremises (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {s : TimeMetaId} {n : Node Sig} {base : Nat} (hn : Constraint.node s n ∈ C)
    (hsub : ∀ c ∈ exploitPremises registry n s base, c ∈ C) :
    UnifiedIn T C (exploitPremises registry n s base) := by
  refine ⟨fun s' k t l he => ?_, fun s' n' hn' => ?_⟩
  · obtain ⟨⟨P, l'⟩, hPl, he⟩ := List.mem_flatMap.mp he
    exact (unifiedIn_exploitAt registry hn (Node.premise?_of_mem_zipIdx hPl) fun c hc =>
      hsub c (List.mem_flatMap.mpr ⟨_, hPl, hc⟩)).1 s' k t l he
  · obtain ⟨⟨P, l'⟩, hPl, hn'⟩ := List.mem_flatMap.mp hn'
    exact (unifiedIn_exploitAt registry hn (Node.premise?_of_mem_zipIdx hPl) fun c hc =>
      hsub c (List.mem_flatMap.mpr ⟨_, hPl, hc⟩)).2 s' n' hn'

/-- **A body with its node's premises exploited** keeps both conjuncts where it stands, where the
body does. -/
theorem unifiedIn_withExploit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {body : Ctx Sig} {base : Nat} (hb : UnifiedIn T C body)
    (hsub : ∀ c ∈ withExploit registry body base, c ∈ C) :
    UnifiedIn T C (withExploit registry body base) := by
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
theorem unifiedIn_ruleBody (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat} {p : TimeMetaId} {base : Nat}
    (hsub : ∀ c ∈ withExploit registry (unifiedRuleBody lr u off p) base, c ∈ C) :
    UnifiedIn T C (withExploit registry (unifiedRuleBody lr u off p) base) :=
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
    ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified T ctx (.KU t) B := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    obtain ⟨rfl, hres⟩ := hct
    refine ⟨.KU a, observed_of_mem_expand hc, fun θ hθ => ?_⟩
    have hθ' : Unifies T θ ctx.expand := unifies_expand_iff.mpr hθ
    have := congrArg (fun p => GTermPattern.evalT T p θ) hres
    simp only [eval_resolveN_of_unifies _ hθ'] at this
    simp only [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms]
    exact congrArg GAction.KU this.symm
  · cases hct

/-- **A logged `KU`**, as the context logs it or after its definitions (`KULoggedAt`), is an action
the context observes at its slot, to which every solution gives its normal form. -/
theorem KULoggedAt.observed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : KULoggedAt registry ctx t j) :
    ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified registry.theory ctx (.KU t) B := by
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
substitution, modulo the theory. -/
theorem evalT_substAt {θ : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (hx : T.normTerm (θ x) = t.evalT T θ) (m : TermMetaId) :
    (substAt x t m).evalT T θ = T.normTerm (θ m) := by
  unfold substAt
  split
  · rename_i h; subst h; exact hx.symm
  · rfl

/-- **A solution of a substituted context that solves the defining equation solves the
context**: it does not see the substitution, so each equation of the context, substituted or left
as it is, has one value on both sides. -/
theorem unifies_of_substitute (T₀ : GTheory Sig) {ctx Y : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {θ : Sig.TermValuation}
    (hθ : Unifies T θ (Y ++ ctx.map (Constraint.substitute T₀ x t)))
    (hx : T.normTerm (θ x) = t.evalT T θ) : Unifies T θ ctx := fun a b hm => by
  have hρ := evalT_substAt hx
  have hc := List.mem_append_right Y (List.mem_map_of_mem (f := Constraint.substitute T₀ x t) hm)
  rcases substitute_eqTerm T₀ x t a b with he | he
  · rw [he] at hc
    exact hθ a b hc
  · rw [he] at hc
    have := hθ _ _ hc
    rwa [GTermPattern.evalT_subst_of hρ, GTermPattern.evalT_subst_of hρ] at this

/-- **A substituted context, with the defining equation, keeps both conjuncts**: a solution of
its equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; the edges are the context's, between the substituted nodes, and the
observations are substituted with the nodes. -/
theorem unifiedIn_substitute (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {Y : Ctx Sig} (hY : ∀ c ∈ Y, c.cat = .equation)
    (hctx : UnifiedIn T ctx ctx)
    (hdef : ∀ θ, Unifies T θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      T.normTerm (θ x) = t.evalT T θ) :
    UnifiedIn T (Y ++ ctx.map (Constraint.substitute registry.theory x t))
      (Y ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  have hmem : ∀ c ∈ ctx, Constraint.substitute registry.theory x t c ∈
      Y ++ ctx.map (Constraint.substitute registry.theory x t) :=
    fun c hc => List.mem_append_right _ (List.mem_map_of_mem hc)
  -- a solution of the case solves the context
  have hU : ∀ θ, Unifies T θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      Unifies T θ ctx := fun θ hθ => unifies_of_substitute registry.theory hθ (hdef θ hθ)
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
    have hρ := evalT_substAt (hdef θ hθ)
    rw [Node.evalT_fact_subst hρ, Node.evalT_fact_subst hρ]
    exact hu θ (hU θ hθ)
  · obtain ⟨d, hd, hde⟩ := hfrom _ hn' nofun
    obtain ⟨n, rfl, rfl⟩ := Constraint.substitute_eq_node hde
    intro A' hA'
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨B, hB, hu⟩ := hctx.2 s n hd _ (List.mem_map_of_mem hA₀)
    have hB' := hmem _ hB
    rw [substitute_observed] at hB'
    refine ⟨B.subst (substAt x t), hB', fun θ hθ => ?_⟩
    have hρ := evalT_substAt (hdef θ hθ)
    rw [Node.evalT_action_subst hρ, GActionPattern.evalT_subst_of hρ]
    exact hu θ (hU θ hθ)

/-- What a substitution puts in front of the context is its definition, an equation. -/
theorem SubstituteFits.equations {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {X : Ctx Sig} (hf : SubstituteFits registry ctx x t X) :
    ∀ c ∈ X, c.cat = .equation := by
  rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact fun _ h => nomatch h
  · exact fun c hc => by rw [List.mem_singleton.mp hc]; rfl

/-- **Every solution of a substituted context solves the definition**: the context records it,
and the substitution leaves it as it is (`definesAt`), or the case states it in front. -/
theorem SubstituteFits.solves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {X : Ctx Sig} (hf : SubstituteFits registry ctx x t X) :
    ∀ θ, Unifies T θ (X ++ ctx.map (Constraint.substitute registry.theory x t)) →
      T.normTerm (θ x) = t.evalT T θ := by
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

/-! ## The cases of a graph source -/

theorem rename_isFormulaSortOrNormal (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isFormulaSortOrNormal = c.isFormulaSortOrNormal := by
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
    (Constraint.formula (.atom true a)).rename (useSubst θ (goalMetas goal) cU)
        (useSlots ς (ctxSlotCeil goal) sU) =
      (Constraint.formula (.atom true a)).rename θ ς := by
  have hm : ∀ m ∈ (Constraint.formula (.atom true a) : Constraint Sig).termMetas,
      useSubst θ (goalMetas goal) cU m = θ m := fun m hm => by
    rw [useSubst_of_mem (mem_goalMetas_of_free hg (fun _ h => by cases h) (by
      simpa [Constraint.freeMetas, Constraint.termMetas, NNFFormula.freeTermMetas,
        NNFFormula.termMetas, NNFFormula.toTrace] using hm))]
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
the source applies there (`GraphSource.goalAt`): the goal's constraints, with the use's patterns
and slots, are. -/
theorem renamed_goal_mem_expand (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {gs : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoalAt : gs.goalAt registry ctx u = true) {g : Constraint Sig} (hg : g ∈ gs.goal)
    {a' : FormulaAtom Sig} (hga : gs.renameAt next u g = .formula (.atom true a')) :
    Constraint.formula (.atom true a') ∈ ctx.expand := by
  obtain ⟨a₀, rfl, -⟩ := rename_eq_atom hga
  have hfound := GraphSource.found_of_goalAt hgoalAt hg fun _ h => nomatch h
  have hr : (Constraint.formula (.atom true a₀)).rename u.termOf u.slotOf =
      .formula (.atom true a') :=
    (rename_goal_atom hg u.termOf u.slotOf next.term next.slot).symm.trans hga
  rw [hr] at hfound
  simp only [Constraint.foundInCtx, Constraint.isNode, Bool.false_eq_true, ↓reduceIte,
    Constraint.foundIn] at hfound
  exact List.contains_iff_mem.mp hfound.2

section CaseAt

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] {g : GraphSource Sig}
  {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}

/-- **A constraint of a leaf with its goal behind it that is no formula, no sort condition and no
normal-form condition is the leaf's**: the goal has only such constraints. -/
theorem mem_leaf_of_mem_append_goal (hgoal : g.goal.formulasSortsAndNormalB = true)
    {c : Constraint Sig} (hc : c ∈ leaf ++ g.goal) (hf : c.isFormulaSortOrNormal = false) :
    c ∈ leaf := by
  rcases List.mem_append.mp hc with hc | hc
  · exact hc
  · rw [List.all_eq_true.mp hgoal c hc] at hf
    cases hf

/-- **A case keeps what is no formula, no sort condition and no normal-form condition of its
leaf**, renamed: the goal it leaves out has only such constraints, and so has the goal behind the
leaf. -/
theorem caseAt_keep (hgoal : g.goal.formulasSortsAndNormalB = true) {c : Constraint Sig}
    (hc : c ∈ leaf ++ g.goal) (hf : c.isFormulaSortOrNormal = false)
    (hs : c.isSolved = false := by rfl) :
    g.renameAt next u c ∈ (leaf.map (g.renameAt next u)).filter
      fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved := by
  refine List.mem_filter.mpr
    ⟨List.mem_map_of_mem (mem_leaf_of_mem_append_goal hgoal hc hf), ?_⟩
  have hs' : (g.renameAt next u c).isSolved = false := by
    cases c <;> simp_all [GraphSource.renameAt, Constraint.rename, Constraint.isSolved]
  cases hin : (g.goal.map (g.renameAt next u)).contains (g.renameAt next u c)
  · simp [hs']
  · exfalso
    obtain ⟨d, hd, hdc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
    have h1 := List.all_eq_true.mp hgoal d hd
    have h2 : (g.renameAt next u d).isFormulaSortOrNormal =
        (g.renameAt next u c).isFormulaSortOrNormal := by
      rw [hdc]
    have hren : ∀ c, g.renameAt next u c = c.rename (useSubst u.termOf (goalMetas g.goal)
        next.term) (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) := fun _ => rfl
    rw [hren, hren, rename_isFormulaSortOrNormal, rename_isFormulaSortOrNormal, h1, hf] at h2
    cases h2

/-- **A positive atom of a leaf or of its goal, renamed, is the case's or the using context's**,
where the source applies there: an atom the case leaves out is the goal's, renamed, and the using
context's in its expansion (`renamed_goal_mem_expand`). -/
theorem caseAt_atom_expand (hgoalAt : g.goalAt registry ctx u = true) {c : Constraint Sig}
    (hc : c ∈ leaf ++ g.goal) {a' : FormulaAtom Sig}
    (hca : g.renameAt next u c = .formula (.atom true a')) :
    Constraint.formula (.atom true a') ∈ (leaf.map (g.renameAt next u)).filter
        (fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) ∨
      Constraint.formula (.atom true a') ∈ ctx.expand := by
  rcases List.mem_append.mp hc with hc | hc
  · cases hin : (g.goal.map (g.renameAt next u)).contains (g.renameAt next u c)
    · rw [← hca]
      exact .inl (List.mem_filter.mpr ⟨List.mem_map_of_mem hc, by rw [hin, hca]; rfl⟩)
    · obtain ⟨d, hd, hdc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
      exact .inr (renamed_goal_mem_expand registry hgoalAt hd (hdc.trans hca))
  · exact .inr (renamed_goal_mem_expand registry hgoalAt hc hca)

/-- **A positive atom of a leaf or of its goal that is no ordering, renamed, is the case's or the
using context's.** -/
theorem caseAt_atom (hgoalAt : g.goalAt registry ctx u = true) {c : Constraint Sig}
    (hc : c ∈ leaf ++ g.goal) {a' : FormulaAtom Sig}
    (hca : g.renameAt next u c = .formula (.atom true a')) (hlt : ∀ i j, a' ≠ .tLt i j) :
    Constraint.formula (.atom true a') ∈ ((leaf.map (g.renameAt next u)).filter
      fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) ++ ctx := by
  rcases caseAt_atom_expand registry hgoalAt hc hca with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (mem_of_mem_expand_atom hlt h)

/-- **A solution of a case solves its leaf with its goal behind it, through the renaming.** -/
theorem caseAt_unifies (hgoalAt : g.goalAt registry ctx u = true) {θ : Sig.TermValuation}
    (hθ : Unifies T θ (((leaf.map (g.renameAt next u)).filter
      fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) ++ ctx)) :
    Unifies T (fun m => (useSubst u.termOf (goalMetas g.goal) next.term m).eval θ)
      (leaf ++ g.goal) :=
  fun a b hm => by
    have := hθ _ _ (caseAt_atom registry hgoalAt hm rfl fun _ _ => nofun)
    rwa [GTermPattern.evalT_subst, GTermPattern.evalT_subst] at this

end CaseAt

/-- **A case of a graph source keeps both conjuncts**, where its leaf does with the goal behind
it and the goal has no constraint but formulas, sort conditions and normal-form conditions: the
case renames the leaf's
nodes, edges, equations and observations alike, keeps every node and edge, and leaves out only
constraints of the goal, renamed, which the using context has (`GraphSource.goalAt`).  A solution
of the case gives, through the renaming, a solution of the leaf with its goal. -/
theorem unifiedIn_caseAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : g.goal.formulasSortsAndNormalB = true) (hgoalAt : g.goalAt registry ctx u = true)
    (hleaf : UnifiedIn T (leaf ++ g.goal) (leaf ++ g.goal)) :
    UnifiedIn T (((leaf.map (g.renameAt next u)).filter
        fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) ++ ctx)
      ((leaf.map (g.renameAt next u)).filter
        fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) := by
  set σ := useSubst u.termOf (goalMetas g.goal) next.term
  have hren : ∀ c, g.renameAt next u c = c.rename σ
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) := fun _ => rfl
  refine ⟨fun s k t l he => ?_, fun s n₁ hn₁ => ?_⟩
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := rename_eq_edge (hren c ▸ hce)
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hleaf.1 s₀ k t₀ l (List.mem_append_left _ hc)
    refine ⟨_, _, F.subst σ, G.subst σ, List.mem_append_left _ (caseAt_keep hgoal hn rfl),
      List.mem_append_left _ (caseAt_keep hgoal hn' rfl), ?_, ?_, fun θ hθ => ?_⟩
    · rw [Node.conclusion?_rename, hF]; rfl
    · rw [Node.premise?_rename, hG]; rfl
    · rw [GFactPattern.evalT_subst, GFactPattern.evalT_subst]
      exact hu _ (caseAt_unifies registry hgoalAt hθ)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hn₁).1
    obtain ⟨s₀, n, rfl, rfl, rfl⟩ := Constraint.rename_eq_node (hren c ▸ hce)
    intro A₁ hA₁
    rw [Node.actions_rename] at hA₁
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA₁
    obtain ⟨B, hB, hu⟩ := hleaf.2 s₀ n (List.mem_append_left _ hc) A hA
    refine ⟨B.subst σ, caseAt_atom registry hgoalAt hB rfl fun _ _ => nofun, fun θ hθ => ?_⟩
    rw [GActionPattern.evalT_subst, GActionPattern.evalT_subst]
    exact hu _ (caseAt_unifies registry hgoalAt hθ)

/-- A context without nodes, edges and chains has no node and no edge: it
keeps both conjuncts. -/
theorem unifiedIn_of_withoutGraphB {ctx : Ctx Sig}
    (h : ctx.withoutGraphB = true) : UnifiedIn T ctx ctx :=
  ⟨fun _ _ _ _ he => by
    simpa [Constraint.withoutGraph] using
      List.all_eq_true.mp h _ he,
    fun _ _ hn => by
      simpa [Constraint.withoutGraph] using
        List.all_eq_true.mp h _ hn⟩

/-! ## The invariant on the framework -/

/-- **The invariant**: a node is good where its actions are observed at its slot
(`ActionsLogged`), an edge where it joins two facts (`EdgeJoins`), both under every solution of
the context's equations.  It constrains nodes and edges. -/
def unifiedInv (T : GTheory Sig) : LocalInv Sig where
  Good C c := (∀ s n, c = .node s n → ActionsLogged T C s n) ∧
    ∀ s k t l, c = .edge s k t l → EdgeJoins T C s k t l
  mono h hC := ⟨fun s n hc => (h.1 s n hc).mono fun _ hd => hC hd,
    fun s k t l hc => (h.2 s k t l hc).mono fun _ hd => hC hd⟩
  cats k := k == .node || k == .edge
  off {_ c} h := ⟨fun s n hc => by subst hc; simp [Constraint.cat] at h,
    fun s k t l hc => by subst hc; simp [Constraint.cat] at h⟩

/-- What a part of `C` that keeps both conjuncts in `C` has is good in `C`. -/
theorem UnifiedIn.good {C X : Ctx Sig} (h : UnifiedIn T C X) :
    ∀ d ∈ X, (unifiedInv T).Good C d :=
  fun _ hd => ⟨fun s n hn => h.2 s n (hn ▸ hd), fun s k t l he => h.1 s k t l (he ▸ hd)⟩

theorem holds_unifiedInv {ctx : Ctx Sig} :
    (unifiedInv T).Holds ctx ↔ UnifiedIn T ctx ctx :=
  ⟨fun h => ⟨fun s k t l he => (h _ he).2 s k t l rfl, fun s n hn => (h _ hn).1 s n rfl⟩,
    fun h => h.good⟩

/-- **An edge a piece adds joins two facts that every solution of the case makes one**: the
equations the case adds with it equate them (`EdgeFrom`). -/
theorem EdgeFrom.joins {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx C : Ctx Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} (h : EdgeFrom registry ctx C s k t l) (hctx : ctx ⊆ C) :
    EdgeJoins registry.theory C s k t l := by
  cases h with
  | provides hn hP hfp hu hnode heqs =>
      obtain ⟨P₀, hP₀, rfl⟩ := Node.premiseN?_eq hP
      refine ⟨_, _, _, _, hnode, hctx (mem_nodesAt (List.mem_of_mem_head? hn)), ?_, hP₀,
        fun θ hθ => (unifyFact_equates hu fun a b hm => hθ a b (heqs hm)).trans
          (GFactPattern.evalT_normNode _ _ _)⟩
      rw [Node.conclusion?_ofSubst, hfp]
      rfl
  | ends hc ha hw hE heqs =>
      obtain ⟨na, hna, hka⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨nw, hnw, hlw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨C₀, hka, hC₀⟩ := Node.conclusionN?_eq hka
      obtain ⟨W₀, hlw, hW₀⟩ := Node.premiseN?_eq hlw
      refine ⟨na, nw, _, _, hctx (mem_nodesAt (List.mem_of_mem_head? hna)),
        hctx (mem_nodesAt (List.mem_of_mem_head? hnw)), hka, hlw, fun θ hθ => ?_⟩
      rw [← GFactPattern.evalT_normNode registry.theory C₀,
        ← GFactPattern.evalT_normNode registry.theory W₀, ← hC₀, ← hW₀]
      unfold unifyParts at hE
      split at hE
      · cases hE
      · cases hE
        have hparts := unifyPartsN_equates (θ := θ) alignDepth _ _ fun e he =>
          hθ e.1 e.2 (heqs (List.mem_map.mpr ⟨e, he, rfl⟩))
        have hU : Unifies registry.theory θ ctx := hθ.mono fun _ hd => hctx hd
        rw [afterDefs, afterDefs, eval_resolveN_of_unifies _ hU,
          eval_resolveN_of_unifies _ hU] at hparts
        simp only [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
          GFact.mapTerms]
        exact congrArg GFact.KD hparts
  | @unfolds _ _ _ _ a lr u off _ _ carrier hc ha hkd hu hnode heqs =>
      obtain ⟨na, hna, hka⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨C₀, hka, hC₀⟩ := Node.conclusionN?_eq hka
      refine ⟨na, _, _, .KD (carrier.subst (u.1.toSubstOffset off)),
        hctx (mem_nodesAt (List.mem_of_mem_head? hna)), hnode, hka, ?_, fun θ hθ => ?_⟩
      · rw [Node.premise?_ofSubst, hkd]
        rfl
      · rw [← GFactPattern.evalT_normNode registry.theory C₀, ← hC₀]
        have hcar : (carrier.subst (u.1.toSubstOffset off)).evalT registry.theory θ =
            (afterDefs registry.theory ctx a).evalT registry.theory θ := by
          rcases hu with hu | ⟨un, rfl, hm⟩
          · exact unifyTerm_equates hu (θ := θ) fun a b hm => hθ a b (heqs hm)
          · exact equates_of_mem_equations (fun a b hm => hθ a b (heqs hm))
              (premise_mem_of_mem_takeOutUnifiers hm)
        rw [afterDefs, eval_resolveN_of_unifies _ (hθ.mono fun _ hd => hctx hd)] at hcar
        simp only [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
          GFact.mapTerms]
        exact congrArg GFact.KD hcar.symm

/-- **Every piece keeps the invariant**: a step observes its node's actions next to it and its
exploitation's edges join the premise to the step that concludes it; a recorded step and its
exploitation likewise, its node of a rule without actions; a `coerce` logs the `KU` the context
logs; an edge joins what the equations beside it equate; a case of a graph source renames a leaf
that keeps both with its goal behind it; every other piece adds no node and no edge. -/
theorem unified_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : (unifiedInv registry.theory).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (unifiedInv registry.theory) := by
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
  case imported g n u leaf =>
    intro _ _ _ hf _ hctx hp
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    exact ((unifiedIn_caseAt registry (ht g hg).1 happ.1.1
      (holds_unifiedInv.mp ((ht g hg).2 _ _ cs hcs leaf hleaf))).mono
      fun _ hd => (List.mem_append.mp hd).elim (fun h => hp h) fun h => hctx h).good
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The invariant reads the graph up to its slots**: the renaming of a slot renames a node's slot,
the slot of an observation and the ends of an edge alike, and keeps every equation of terms. -/
theorem unifiedInv_keptBySlots {T : GTheory Sig} : (unifiedInv T).KeptBySlots := by
  intro s t C c hc
  refine ⟨fun u n hn A hA => ?_, fun u k v l he => ?_⟩
  · obtain ⟨u', rfl, rfl⟩ := slotMap_eq_node hn
    obtain ⟨B, hB, hu⟩ := hc.1 u' n rfl A hA
    exact ⟨B, List.mem_map.mpr ⟨_, hB, slotMap_observed s t B u'⟩,
      fun θ hθ => hu θ (unifies_map_slotMap.mp hθ)⟩
  · obtain ⟨u', v', rfl, rfl, rfl⟩ := slotMap_eq_edge he
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hc.2 u' k v' l rfl
    exact ⟨n, n', F, G, List.mem_map.mpr ⟨_, hn, slotMap_node s t u' n⟩,
      List.mem_map.mpr ⟨_, hn', slotMap_node s t v' n'⟩, hF, hG,
      fun θ hθ => hu θ (unifies_map_slotMap.mp hθ)⟩

/-! ## A definition dropped

Where a substitution drops the defining equation of `?x` (`dropDefinition`), a solution of what
remains, with `?x` given the value of `t`, solves the context (`unifies_dropDefinition`): no other
constraint has `?x` among the metavariables of its meaning.  The patterns the invariants compare
are those of the remaining constraints, a node's facts and actions among them, so the extension
gives them the values they had (`evalT_update_of_not_mem`, `Node.not_mem_metas_premise`). -/

/-- **A pattern without `?x` keeps its value when `?x` changes.** -/
theorem _root_.Tamalean.Spec.GTermPattern.evalT_update_of_not_mem {T : GTheory Sig}
    {p : Sig.GTermPattern} {θ : Sig.TermValuation} {x : TermMetaId} {v : Sig.GTerm}
    (h : x ∉ p.metas) : p.evalT T (Function.update θ x v) = p.evalT T θ := by
  unfold GTermPattern.evalT
  rw [GTermPattern.eval_congr (tv₂ := θ) p fun m hm => Function.update_of_ne (fun he => h (by rw [← he]; exact hm)) _ _]

theorem _root_.Tamalean.Spec.GFactPattern.evalT_update_of_not_mem {T : GTheory Sig}
    {F : GFactPattern Sig} {θ : Sig.TermValuation} {x : TermMetaId} {v : Sig.GTerm}
    (h : x ∉ F.metas) : F.evalT T (Function.update θ x v) = F.evalT T θ :=
  GFactPattern.evalT_congr T F fun m hm => Function.update_of_ne (fun he => h (by rw [← he]; exact hm)) _ _

theorem _root_.Tamalean.Spec.GActionPattern.evalT_update_of_not_mem {T : GTheory Sig}
    {A : GActionPattern Sig} {θ : Sig.TermValuation} {x : TermMetaId} {v : Sig.GTerm}
    (h : x ∉ A.metas) : A.evalT T (Function.update θ x v) = A.evalT T θ :=
  GActionPattern.evalT_congr T A fun m hm => Function.update_of_ne (fun he => h (by rw [← he]; exact hm)) _ _

/-- A premise of a node has no metavariable the node does not mention. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Node.not_mem_metas_premise {n : Node Sig}
    {x : TermMetaId} (hx : x ∉ n.metas) {l : Nat} {G : GFactPattern Sig}
    (h : n.premise? l = some G) : x ∉ G.metas := fun hm => by
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m, hm, hxm⟩ := GFactPattern.mem_metas_subst_of _ P hm
  exact hx (Node.mem_metas_of_param (Node.mem_params_of_premise (List.mem_of_getElem? hP) m hm) hxm)

/-- A conclusion of a node has no metavariable the node does not mention. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Node.not_mem_metas_conclusion {n : Node Sig}
    {x : TermMetaId} (hx : x ∉ n.metas) {k : Nat} {F : GFactPattern Sig}
    (h : n.conclusion? k = some F) : x ∉ F.metas := fun hm => by
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨m, hm, hxm⟩ := GFactPattern.mem_metas_subst_of _ P hm
  exact hx (Node.mem_metas_of_param
    (Node.mem_params_of_conclusion (List.mem_of_getElem? hP) m hm) hxm)

/-- An action of a node has no metavariable the node does not mention. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Node.not_mem_metas_action {n : Node Sig}
    {x : TermMetaId} (hx : x ∉ n.metas) {A : GActionPattern Sig} (h : A ∈ n.actions) :
    x ∉ A.metas := fun hm => by
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp h
  obtain ⟨m, hm, hxm⟩ := GActionPattern.mem_metas_subst_of _ P hm
  exact hx (Node.mem_metas_of_param (Node.mem_params_of_action hP m hm) hxm)

/-- An observed action has no metavariable its constraint does not have. -/
theorem not_mem_metas_of_observed {B : GActionPattern Sig} {j : TimeMetaId} {x : TermMetaId}
    (h : x ∉ (Constraint.observed B j).termMetas) : x ∉ B.metas := by
  simpa [Constraint.observed, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.termMetas] using h

/-- **A solution of the context without the defining equation of `?x`, with `?x` given the value
of `t`, solves the context**: the equation then holds, since `t` does not mention `?x`, and no other
equation mentions `?x`. -/
theorem unifies_dropDefinition {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {C : Ctx Sig} (hf : DropFits x t C) {θ : Sig.TermValuation}
    (hθ : Unifies T θ (C.filter fun c => !isSubstEquation x t c)) :
    Unifies T (Function.update θ x (t.eval θ)) C := by
  intro a b hab
  cases hs : isSubstEquation x t (.formula (.atom true (.mEq a b)))
  · have hm := hf.2 _ hab hs
    have ha : x ∉ a.metas := fun h => hm (by
      simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas, h])
    have hb : x ∉ b.metas := fun h => hm (by
      simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas, h])
    rw [GTermPattern.evalT_update_of_not_mem ha, GTermPattern.evalT_update_of_not_mem hb]
    exact hθ a b (List.mem_filter.mpr ⟨hab, by simp [hs]⟩)
  · have ht := GTermPattern.evalT_update_of_not_mem (T := T) (θ := θ) (v := t.eval θ) hf.1
    have hxv : (GTermPattern.metaVar x : Sig.GTermPattern).evalT T
        (Function.update θ x (t.eval θ)) = t.evalT T θ := by
      simp [GTermPattern.evalT, GTerm.eval]
    simp only [isSubstEquation, Constraint.eqTerm, Bool.or_eq_true, decide_eq_true_eq,
      Constraint.formula.injEq, NNFFormula.atom.injEq, FormulaAtom.mEq.injEq, true_and] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hxv, ht]
    · rw [hxv, ht]

/-- **Two patterns without `?x` that every solution of the context makes one stay so without the
defining equation**: a solution of what remains, extended at `?x` (`unifies_dropDefinition`). -/
theorem evalT_eq_of_dropDefinition {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {C : Ctx Sig} (hf : DropFits x t C) {α : Type} {f g : Sig.TermValuation → α}
    (hf' : ∀ θ, f (Function.update θ x (t.eval θ)) = f θ)
    (hg' : ∀ θ, g (Function.update θ x (t.eval θ)) = g θ)
    (h : ∀ θ, Unifies T θ C → f θ = g θ) :
    ∀ θ, Unifies T θ (C.filter fun c => !isSubstEquation x t c) → f θ = g θ := fun θ hθ => by
  rw [← hf' θ, ← hg' θ]
  exact h _ (unifies_dropDefinition hf hθ)

/-- A constraint the drop keeps is the context's, and has no `?x` in its meaning. -/
theorem mem_filter_drop {x : TermMetaId} {t : Sig.GTermPattern} {C : Ctx Sig} (hf : DropFits x t C)
    {c : Constraint Sig} (hc : c ∈ C.filter fun c => !isSubstEquation x t c) :
    c ∈ C ∧ x ∉ c.termMetas := by
  have ⟨hc, hne⟩ := List.mem_filter.mp hc
  exact ⟨hc, hf.2 c hc (by simpa using hne)⟩

/-- A constraint of the context that is no equation stays. -/
theorem mem_filter_drop_of_cat {x : TermMetaId} {t : Sig.GTermPattern} {C : Ctx Sig}
    {c : Constraint Sig} (hc : c ∈ C) (hcat : c.cat ≠ .equation) :
    c ∈ C.filter fun c => !isSubstEquation x t c :=
  List.mem_filter.mpr ⟨hc, by
    cases he : isSubstEquation x t c
    · rfl
    · exact absurd (cat_of_isSubstEquation he) hcat⟩

/-- **Dropping a definition keeps the invariant**: an observation and the nodes at an edge's
slots are no equations, and stay; every pattern compared is one of a remaining constraint, without
`?x`. -/
theorem unified_drop {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern} {C : Ctx Sig}
    (hf : DropFits x t C) (h : (unifiedInv T).Holds C) :
    (unifiedInv T).Holds (C.filter fun c => !isSubstEquation x t c) := by
  intro c hc
  obtain ⟨hcC, hxc⟩ := mem_filter_drop hf hc
  obtain ⟨h1, h2⟩ := h c hcC
  refine ⟨fun s n hn A hA => ?_, fun s k u l he => ?_⟩
  · subst hn
    obtain ⟨B, hB, hu⟩ := h1 s n rfl A hA
    have hxA := Node.not_mem_metas_action (n := n) hxc hA
    have hxB := not_mem_metas_of_observed (hf.2 _ hB (by
      cases he : isSubstEquation x t (Constraint.observed B s)
      · rfl
      · exact absurd (cat_of_isSubstEquation he) (by simp [Constraint.observed, Constraint.cat])))
    exact ⟨B, mem_filter_drop_of_cat hB (by simp [Constraint.observed, Constraint.cat]),
      evalT_eq_of_dropDefinition hf (fun _ => GActionPattern.evalT_update_of_not_mem hxA)
        (fun _ => GActionPattern.evalT_update_of_not_mem hxB) hu⟩
  · obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h2 s k u l he
    have hnx : x ∉ n.metas := hf.2 _ hn (by
      cases he : isSubstEquation x t (Constraint.node s n)
      · rfl
      · exact absurd (cat_of_isSubstEquation he) (by simp [Constraint.cat]))
    have hnx' : x ∉ n'.metas := hf.2 _ hn' (by
      cases he : isSubstEquation x t (Constraint.node u n')
      · rfl
      · exact absurd (cat_of_isSubstEquation he) (by simp [Constraint.cat]))
    exact ⟨n, n', F, G, mem_filter_drop_of_cat hn (by simp [Constraint.cat]),
      mem_filter_drop_of_cat hn' (by simp [Constraint.cat]), hF, hG,
      evalT_eq_of_dropDefinition hf
        (fun _ => GFactPattern.evalT_update_of_not_mem (Node.not_mem_metas_conclusion hnx hF))
        (fun _ => GFactPattern.evalT_update_of_not_mem (Node.not_mem_metas_premise hnx' hG)) hu⟩

/-- **Dropping the equation of two slots keeps the invariant**: an observation and the nodes at an
edge's slots are no equations of slots, and stay; and the equations of terms all stay, so a
solution of what remains solves the context. -/
theorem unified_dropSlot {T : GTheory Sig} {s t : TimeMetaId} {C : Ctx Sig}
    (h : (unifiedInv T).Holds C) :
    (unifiedInv T).Holds (C.filter fun c => !isSlotEquation s t c) := by
  intro c hc
  obtain ⟨h1, h2⟩ := h c (List.mem_filter.mp hc).1
  refine ⟨fun u n hn A hA => ?_, fun u k v l he => ?_⟩
  · obtain ⟨B, hB, hu⟩ := h1 u n hn A hA
    exact ⟨B, mem_filter_dropSlot hB (fun _ _ h => by simp [Constraint.observed] at h),
      fun θ hθ => hu θ (unifies_of_filter_dropSlot hθ)⟩
  · obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h2 u k v l he
    exact ⟨n, n', F, G, mem_filter_dropSlot hn (fun _ _ h => by cases h),
      mem_filter_dropSlot hn' (fun _ _ h => by cases h), hF, hG,
      fun θ hθ => hu θ (unifies_of_filter_dropSlot hθ)⟩

/-- **The substitution of a definition keeps the invariant**, for every carrier: it keeps the
defining equation, which every solution of the case solves (`unifiedIn_substitute`). -/
theorem unified_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (unifiedInv registry.theory).Rewrites registry where
  substitute hf hu := holds_unifiedInv.mpr
    (unifiedIn_substitute registry hf.equations (holds_unifiedInv.mp hu) hf.solves)
  renameSlot {_ s t} _ h := LocalInv.holds_map_slots unifiedInv_keptBySlots s t h
  drop hf h := unified_drop hf h
  dropSlot _ h := unified_dropSlot h

/-- **Every replacement keeps the invariant**: it keeps every node, edge and observation, and
every solution of its equations solves those of its context (`ReplaceFits.solves`). -/
theorem unified_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (unifiedInv registry.theory).Replaces registry := ⟨fun hf h c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · refine (unifiedInv registry.theory).off ?_
    rcases hf.added c hc with h' | h' | h' <;> rw [h'] <;> rfl
  · obtain ⟨h1, h2⟩ := h c (List.mem_filter.mp hc).1
    refine ⟨fun s n hcn A hA => ?_, fun s k t l hce => ?_⟩
    · obtain ⟨B, hB, hu⟩ := h1 s n hcn A hA
      exact ⟨B, hf.keeps_others hB (by simp [Constraint.observed, Constraint.cat])
        (by simp [Constraint.observed, Constraint.cat]), fun θ hθ => hu θ (hf.solves θ hθ)⟩
    · obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h2 s k t l hce
      exact ⟨n, n', F, G, hf.keeps_others hn (by simp [Constraint.cat]) (by simp [Constraint.cat]),
        hf.keeps_others hn' (by simp [Constraint.cat]) (by simp [Constraint.cat]), hF, hG,
        fun θ hθ => hu θ (hf.solves θ hθ)⟩⟩

end Tamalean.Metatheory.Refutation.Search
