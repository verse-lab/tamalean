import Tamalean.Core.Search.Invariant.Unifiers

/-!
# Every edge joins one fact, and every action is observed, under every solution of the equations

Two conjuncts of the invariant of reached contexts, proved together, over every solution of the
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

The proof is one classification of every case of every reduction (`AddsUnified`), from which
both conjuncts follow, by induction over `Reached`:

* a case puts constraints in front of the context, and what it adds keeps both in the case: a
  reduction that adds no node and no edge (`AddsInert`), a node whose actions it observes next
  to it as the same patterns (`matchedRuleBody`, `nodeBody`, a source case's step), a node without
  actions (`irecv`, a deconstruction rule), the `coerce` of a logged `KU` (`kdBeforeKu`, whose
  logging may be equal to it only after the definitions, which no solution sees:
  `eval_resolveN_of_unifies`), and an edge between facts the case's unification equates
  (`solvePremise`, `chainStep`, `exploitPremises`: `unifyFact_equates`, `unifyTerm_equates`,
  `unifyPartsN_equates`); the old edges and nodes keep both, since the solutions only become
  fewer;
* a substitution (`substitute`) keeps the defining equation, so a solution of the case does not
  see the substitution and solves the context's equations;
* a rewriting (`normalize`), in a context without destructors over a structural carrier, rewrites
  a term into one of the same value under every valuation;
* a case of the source table is a renamed leaf, which keeps both (`TableUnified`).

No reduction outside the scope is needed: over a structural carrier without variants and groups,
`solveFor`, `defVariants`, `sortVariants` and `variants` have no case.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is an edge. -/
def Constraint.isEdge : Constraint Sig → Bool
  | .edge _ _ _ _ => true
  | _ => false

@[simp] theorem Constraint.isEdge_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isEdge = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isEdge_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isEdge = false := rfl

@[simp] theorem Constraint.isEdge_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).isEdge = true := rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Constraints without nodes and edges -/

/-- **No constraint of `X` is a node or an edge.** -/
def Inert (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isNode = false ∧ c.isEdge = false

@[simp] theorem inert_nil : Inert ([] : Ctx Sig) := nofun

@[simp] theorem inert_cons {c : Constraint Sig} {X : Ctx Sig} :
    Inert (c :: X) ↔ (c.isNode = false ∧ c.isEdge = false) ∧ Inert X :=
  List.forall_mem_cons

@[simp] theorem inert_append {X Y : Ctx Sig} : Inert (X ++ Y) ↔ Inert X ∧ Inert Y :=
  List.forall_mem_append

@[simp] theorem inert_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    Inert (L.map f) ↔ ∀ a ∈ L, (f a).isNode = false ∧ (f a).isEdge = false :=
  List.forall_mem_map

theorem inert_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isNode = false ∧ c.isEdge = false) :
    Inert (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem inert_flatMap {α : Type} {f : α → Ctx Sig} {L : List α} (h : ∀ a ∈ L, Inert (f a)) :
    Inert (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

/-- **A part without nodes and edges keeps both conjuncts in every context.** -/
theorem Inert.unifiedIn {C X : Ctx Sig} (h : Inert X) : UnifiedIn C X :=
  ⟨fun _ _ _ _ he => by simpa using (h _ he).2, fun _ _ hn => by simpa using (h _ hn).1⟩

theorem inert_unifiedEquations (u : Unified Sig) (off : Nat) : Inert (u.equations off) :=
  inert_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; exact ⟨rfl, rfl⟩

theorem inert_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), Inert (kuImplicitAdded c j k as)
  | _, [] => inert_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, inert_cons, Constraint.isNode_observed,
        Constraint.isEdge_observed, Constraint.isNode_ltIdx, Constraint.isEdge_ltIdx, and_self,
        true_and]
      exact inert_kuImplicitAdded c j (k + 1) as

theorem inert_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), Inert (FactSourceCase.materializeFrom q k Fs)
  | _, [] => inert_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, inert_cons, Constraint.isNode_factInState,
        Constraint.isEdge_factInState, Constraint.isNode_ltIdx, Constraint.isEdge_ltIdx, and_self,
        true_and]
      exact inert_materializeFrom q (k + 1) Fs

theorem inert_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), Inert (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => inert_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, inert_cons, Constraint.isNode_conclusionAt,
        Constraint.isEdge_conclusionAt, Constraint.isNode_ltIdx, Constraint.isEdge_ltIdx, and_self,
        true_and]
      exact inert_materializeConcluded q (k + 1) Fs

theorem copyWith_inert {a b : TermMetaId} {c d : Constraint Sig} (h : copyWith a b c = some d) :
    d.isNode = false ∧ d.isEdge = false := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem copyAssigned_inert {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.isNode = false ∧ d.isEdge = false := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; exact ⟨rfl, rfl⟩) | cases h

/-! ## What a case adds -/

/-- **Every case puts constraints in front of the context that keep both conjuncts in the case.**
The shape of the cases of every reduction but a substitution, a rewriting, and the reductions
without a case in the scope. -/
def AddsUnified (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ UnifiedIn (X ++ ctx) X

/-- **Every case puts constraints in front of the context, none a node or an edge.** -/
def AddsInert (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ Inert X

theorem AddsInert.unified {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsInert ctx cases) : AddsUnified ctx cases := fun c hc => by
  obtain ⟨X, hX, hi⟩ := h c hc
  exact ⟨X, hX, hi.unifiedIn⟩

theorem AddsInert.case {ctx X : Ctx Sig} {next : Supply} (h : Inert X) :
    AddsInert ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsInert.nil {ctx : Ctx Sig} : AddsInert ctx [] := nofun

theorem AddsInert.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsInert ctx A) (hB : AddsInert ctx B) : AddsInert ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

theorem AddsUnified.case {ctx X : Ctx Sig} {next : Supply} (h : UnifiedIn (X ++ ctx) X) :
    AddsUnified ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsUnified.nil {ctx : Ctx Sig} : AddsUnified ctx [] := nofun

theorem AddsUnified.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsUnified ctx A) (hB : AddsUnified ctx B) : AddsUnified ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a reduction keeps both conjuncts.** -/
def CasesUnified (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, UnifiedIn c.2 c.2

theorem AddsUnified.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsUnified ctx cases) (hctx : UnifiedIn ctx ctx) : CasesUnified cases := fun c hc => by
  obtain ⟨X, hX, hu⟩ := h c hc
  rw [hX]
  exact hu.append_self hctx

/-! ## The nodes and edges the reductions add -/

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
      hsub c (List.mem_append_left _ hc), (inert_unifiedEquations u off).unifiedIn⟩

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
      split <;> exact Inert.unifiedIn (by simp)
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

/-- **The constraints a source case adds keep both conjuncts where they stand**: the node of the
step that builds its fact has its actions next to it (`nodeBody`). -/
theorem unifiedIn_added {sc : FactSourceCase Sig} {q : TimeMetaId} {k : Nat}
    (hsub : ∀ c ∈ sc.added q k, c ∈ C) : UnifiedIn C (sc.added q k) := by
  unfold FactSourceCase.added at hsub ⊢
  refine unifiedIn_append.mpr ⟨Inert.unifiedIn ?_, ?_⟩
  · simp only [inert_append, inert_map, Constraint.isNode_eqTerm, Constraint.isEdge_eqTerm,
      and_self, implies_true, true_and]
    exact ⟨inert_materializeFrom _ _ _, inert_materializeConcluded _ _ _⟩
  · have hsub' : ∀ c ∈ FactSourceCase.materializeBuilt q
        (k + sc.ingredientFacts.length + sc.concluded.length) sc.built, c ∈ C :=
      fun c hc => hsub c (List.mem_append_right _ hc)
    cases hb : sc.built with
    | none => simp [FactSourceCase.materializeBuilt]
    | some n =>
        rw [hb] at hsub'
        simp only [FactSourceCase.materializeBuilt] at hsub' ⊢
        exact unifiedIn_append.mpr ⟨unifiedIn_nodeBody fun c hc =>
          hsub' c (List.mem_append_left _ hc), Inert.unifiedIn (by simp)⟩

/-- What a body has, its exploitation has. -/
theorem mem_withExploit_of_mem (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} {base : Nat} {c : Constraint Sig} (h : c ∈ body) :
    c ∈ withExploit registry body base := by
  unfold withExploit
  split
  · exact List.mem_append_left _ h
  · exact h

/-- **The constraints a source case adds, as the checker adds them, keep both conjuncts where
they stand** (`FactSourceCase.checked`): the node of the step that builds its fact has its actions
next to it, and so do the nodes the exploitation of its premises adds. -/
theorem unifiedIn_checked (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {sc : FactSourceCase Sig} {q : TimeMetaId} {k : Nat}
    (hsub : ∀ c ∈ sc.checked registry q k, c ∈ C) :
    UnifiedIn C (sc.checked registry q k) := by
  simp only [FactSourceCase.checked] at hsub ⊢
  refine unifiedIn_append.mpr ⟨Inert.unifiedIn fun c hc => ?_, unifiedIn_withExploit registry ?_
    fun c hc => hsub c (List.mem_append_right _ hc)⟩
  · simp only [List.mem_append, List.mem_map] at hc
    rcases hc with (⟨e, -, rfl⟩ | hc) | hc
    · simp [Constraint.eqTerm, Constraint.isNode, Constraint.isEdge]
    · exact inert_materializeFrom _ _ _ c
        (FactSourceCase.mem_materializeFrom_of_mem_materializeKept hc)
    · exact inert_materializeConcluded _ _ _ c hc
  · have hsub' : ∀ c ∈ FactSourceCase.materializeBuilt q
        (k + sc.ingredientFacts.length + sc.concluded.length) sc.built, c ∈ C :=
      fun c hc => hsub c (List.mem_append_right _ (mem_withExploit_of_mem registry hc))
    cases hb : sc.built with
    | none => simp [FactSourceCase.materializeBuilt]
    | some n =>
        rw [hb] at hsub'
        simp only [FactSourceCase.materializeBuilt] at hsub' ⊢
        exact unifiedIn_append.mpr ⟨unifiedIn_nodeBody fun c hc =>
          hsub' c (List.mem_append_left _ hc), Inert.unifiedIn (by simp)⟩

/-- A deconstruction rule logs no action. -/
theorem actions_of_isDeconstruction {r : GProtocolRule Sig} (h : r.isDeconstruction = true) :
    r.actions = [] := by
  unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact hc.1.1
  · cases h

end Builders

/-! ## Each reduction keeps both conjuncts -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem nodeActionBranches_inert (n : Node Sig) (A : GActionPattern Sig) :
    AddsInert ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem freshUnique_inert [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsInert ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem splitEq_inert {a b : TermMetaId} (h : checkSplitEqReduction next ctx a b = some cases) :
    AddsInert ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, inert_cons.mpr ⟨⟨rfl, rfl⟩, inert_filterMap fun _ _ _ hd => copyWith_inert hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_inert [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsInert ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem splitAtoms_inert {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : AddsInert ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [inert_append]
    refine ⟨⟨by simp, inert_filterMap fun _ _ _ hd => copyAssigned_inert hd⟩,
      inert_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_inert {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsInert ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsInert.nil | exact AddsInert.case (by simp)

theorem openExistsMsg_inert {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsInert ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsInert.case (by
    simp only [inert_cons, Constraint.isNode_formula, Constraint.isEdge_formula, and_self,
      true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_inert [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsInert ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem kuFact_inert [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsInert ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem openExistsAction_inert {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsInert ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem decomposeFormula_inert {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsInert ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsInert.case (by simp)
  · exact AddsInert.append (AddsInert.case (by simp)) (AddsInert.case (by simp))

theorem rewriteObserved_inert {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) : AddsInert ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem rewriteFact_inert {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsInert ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem decomposeTermEq_inert {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsInert ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem openExistsFormula_inert {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsInert ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem chainUnique_inert [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsInert ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem nodeEq_inert {s t : TimeMetaId} (h : checkNodeEqReduction next ctx s t = some cases) :
    AddsInert ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsInert.case (by simp)
  · exact AddsInert.nil

theorem edgeUnique_inert {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsInert ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsInert.nil | exact AddsInert.case (by simp)

theorem splitNotBefore_inert {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsInert ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsInert.append (AddsInert.case (by simp)) (AddsInert.case (by simp))
  · cases h

theorem irreducibleEq_inert {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsInert ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsInert.case (by simp)

theorem kuImplicit_inert {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsInert ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (inert_kuImplicitAdded _ _ _ _)

theorem kuUnion_inert {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsInert ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsInert.case (inert_kuImplicitAdded _ _ _ _)

theorem kuUnique_inert {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsInert ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsInert.case (by simp)
  · cases h

theorem kdUnique_inert {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsInert ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsInert.case (by simp)
  · cases h

/-- **The node of a rule for a goal, with its premises exploited**, keeps both conjuncts in front
of any context. -/
theorem unifiedIn_ruleBody [RegistryEvidence registry] {lr : GLawfulProtocolRule Sig}
    {u : Unified Sig} {off : Nat} {p : TimeMetaId} {base : Nat} {C : Ctx Sig}
    (hsub : ∀ c ∈ withExploit registry (unifiedRuleBody lr u off p) base, c ∈ C) :
    UnifiedIn C (withExploit registry (unifiedRuleBody lr u off p) base) :=
  unifiedIn_withExploit registry (unifiedIn_unifiedRuleBody fun c hc =>
    hsub c (mem_withExploit_of_mem registry hc)) hsub

theorem actionOriginBranches_unified [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) : AddsUnified ctx (actionOriginBranches registry next ctx A slot) :=
    fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, unifiedIn_ruleBody registry fun c hc => List.mem_append_left _ hc⟩

theorem producerBranches_unified [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsUnified ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    refine ⟨_, rfl, unifiedIn_cons.mpr ⟨Inert.unifiedIn (by simp), ?_⟩⟩
    exact unifiedIn_ruleBody registry fun c hc =>
      List.mem_append_left _ (List.mem_cons_of_mem _ hc)

theorem producerCases_unified [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsUnified ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, unifiedIn_checked registry fun c hc => List.mem_append_left _ hc⟩
    · exact producerBranches_unified registry refs F slot
  · exact producerBranches_unified registry refs F slot

theorem producer_unified [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsUnified ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_unified registry refs F _
  · cases h

theorem producerAt_unified [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsUnified ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_unified registry refs F _
  · cases h

theorem solveAction_unified [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsUnified ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact (nodeActionBranches_inert registry _ _).unified
  · exact actionOriginBranches_unified registry _ _

/-- **The cases of `solvePremise` by the rules**: the edge joins the rule's conclusion, under the
instance the unification found, to the premise, and every solution of the case solves the
equations the unification kept, so makes the two one (`unifyFact_equates`). -/
theorem solvePremiseBranches_unified [RegistryEvidence registry] {P : GFactPattern Sig}
    {t : TimeMetaId} {l : Nat} (hP : ∃ n, Constraint.node t n ∈ ctx ∧ n.premise? l = some P) :
    AddsUnified ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, hfp, hc⟩ := hc
  split at hc
  · cases hc
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    refine ⟨_, rfl, unifiedIn_cons.mpr ⟨⟨fun s' k' t' l' he => ?_, fun _ _ hn => by simp at hn⟩,
      unifiedIn_ruleBody registry fun c hc => List.mem_append_left _ (List.mem_cons_of_mem _ hc)⟩⟩
    simp only [List.mem_singleton, Constraint.edge.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    obtain ⟨n, hn, hnP⟩ := hP
    refine ⟨Node.ofSubst lr (u.1.toSubstOffset (max (metaCeil P.metas) next.term)), n,
      fp.subst (u.1.toSubstOffset (max (metaCeil P.metas) next.term)), P,
      List.mem_append_left _ (List.mem_cons_of_mem _ (mem_withExploit_of_mem registry
        (List.mem_append_left _ List.mem_cons_self))),
      List.mem_append_right _ hn, ?_, hnP, fun θ hθ => ?_⟩
    · rw [Node.conclusion?_ofSubst, List.mem_zipIdx_iff_getElem?.mp hfp]
      rfl
    · exact unifyFact_equates hu fun a b hm => hθ a b (List.mem_append_left _
        (List.mem_cons_of_mem _ (mem_withExploit_of_mem registry (List.mem_append_right _ hm))))

theorem solvePremise_unified [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsUnified ctx cases := by
  unfold checkSolvePremiseReduction at h
  split at h
  · rename_i n hn
    split at h
    · rename_i P hP
      split at h
      · cases h
        refine AddsUnified.case (unifiedIn_append.mpr ⟨unifiedIn_stepRecord rfl,
          Inert.unifiedIn (by simp)⟩)
      · cases h
        exact solvePremiseBranches_unified registry
          ⟨n, mem_nodesAt (List.mem_of_mem_head? hn), hP⟩
    · cases h
  · cases h

/-- **The cases of a chain's link**: the edge that ends the chain joins two facts that every
solution of the case makes one, through the equations between the parts of the two sides after
the definitions, which no solution sees (`unifyPartsN_equates`, `eval_resolveN_of_unifies`); the
edge into a deconstruction step joins its start to the step's `KD` premise, which its unification
with the start after the definitions equates (`unifyTerm_equates`); a deconstruction step logs no
action. -/
theorem chainStepAtBranches_unified [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {a u : Sig.GTermPattern}
    (ha : ∃ n, Constraint.node s n ∈ ctx ∧ n.conclusion? k = some (.KD a))
    (hu : ∃ n, Constraint.node t n ∈ ctx ∧ n.premise? l = some (.KD u)) :
    AddsUnified ctx (chainStepAtBranches registry next ctx s k t l a u) := by
  obtain ⟨na, hna, hka⟩ := ha
  unfold chainStepAtBranches
  refine AddsUnified.append ?_ ?_
  · split
    · rename_i eqs heqs
      refine AddsUnified.case (unifiedIn_cons.mpr ⟨⟨fun s' k' t' l' he => ?_,
        fun _ _ hn => by simp at hn⟩, Inert.unifiedIn (by simp)⟩)
      simp only [List.mem_singleton, Constraint.edge.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨nu, hnu, hlu⟩ := hu
      refine ⟨na, nu, _, _, List.mem_append_right _ hna, List.mem_append_right _ hnu, hka, hlu,
        fun θ hθ => ?_⟩
      unfold unifyParts at heqs
      split at heqs
      · cases heqs
      · cases heqs
        have hparts := unifyPartsN_equates (θ := θ) alignDepth _ _ fun e he =>
          hθ e.1 e.2 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨e, he, rfl⟩)))
        have hctx : Unifies θ ctx := hθ.of_append
        rw [eval_resolveN_of_unifies _ hctx, eval_resolveN_of_unifies _ hctx] at hparts
        simp [GFactPattern.eval, hparts]
    · exact AddsUnified.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · rename_i hdec
      obtain ⟨⟨P, kd⟩, hP, hc⟩ := List.mem_filterMap.mp hlr
      dsimp only at hc
      split at hc
      · rename_i carrier
        split at hc
        · cases hc
        · obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hc
          refine ⟨_, rfl, unifiedIn_cons.mpr ⟨⟨fun s' k' t' l' he => ?_,
            fun _ _ hn => by simp at hn⟩, unifiedIn_append.mpr ⟨unifiedIn_append.mpr
              ⟨unifiedIn_withExploit registry (unifiedIn_stepRecord
                (actions_of_isDeconstruction hdec)) fun c hc => List.mem_append_left _
                  (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hc))),
              Inert.unifiedIn (inert_unifiedEquations _ _)⟩, Inert.unifiedIn (by simp)⟩⟩⟩
          simp only [List.mem_singleton, Constraint.edge.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨na, Node.ofSubst lr (found.1.toSubstOffset next.term), .KD a,
            .KD (carrier.subst (found.1.toSubstOffset next.term)), List.mem_append_right _ hna,
            List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_append_left _ (mem_withExploit_of_mem registry List.mem_cons_self)))),
            hka, ?_, fun θ hθ => ?_⟩
          · rw [Node.premise?_ofSubst, List.mem_zipIdx_iff_getElem?.mp hP]
            rfl
          · have hctx : Unifies θ ctx := hθ.of_append
            have hcar := unifyTerm_equates hfound (θ := θ) fun a' b' hm => hθ a' b'
              (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _
                (List.mem_append_right _ hm))))
            rw [eval_resolveN_of_unifies _ hctx] at hcar
            simp [GFactPattern.eval, hcar]
      · cases hc
    · cases hlr

theorem chainStep_unified [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsUnified ctx cases := by
  unfold checkChainStepAtReduction at h
  split at h
  · split at h
    · rename_i a u ha hu
      cases h
      obtain ⟨na, hna, hka⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨nu, hnu, hlu⟩ := Option.bind_eq_some_iff.mp hu
      exact chainStepAtBranches_unified registry ⟨na, mem_nodesAt (List.mem_of_mem_head? hna), hka⟩
        ⟨nu, mem_nodesAt (List.mem_of_mem_head? hnu), hlu⟩
    · cases h
  · cases h

/-- The `coerce` of `t` at `#j` logs `KU t`. -/
theorem coerce_actions (t : Sig.GTermPattern) :
    (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t).actions = [.KU t] := by
  rw [Node.actions_ofSubst]
  rfl

/-- **The case of an ordering of a deconstruction before a construction**: the `coerce` it adds at
`#j` logs `KU t`, which the context observes at `#j` as an action every solution makes one with
it. -/
theorem coerceCase_unified {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {j : TimeMetaId}
    {Y : Constraint Sig} (hY : Y.isNode = false ∧ Y.isEdge = false)
    (hobs : ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified ctx (.KU t) B) :
    AddsUnified ctx [next.case (Y :: coerceAtSlot registry heads t j) ctx] := by
  refine AddsUnified.case (unifiedIn_cons.mpr ⟨Inert.unifiedIn (by simp [hY]), ?_⟩)
  unfold coerceAtSlot
  split
  · refine ⟨fun _ _ _ _ he => by simp at he, fun s n hn => ?_⟩
    simp only [List.mem_singleton, Constraint.node.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    intro A hA
    rw [coerce_actions, List.mem_singleton] at hA
    subst hA
    obtain ⟨B, hB, hu⟩ := hobs
    exact ⟨B, List.mem_append_right _ hB, hu.mono fun _ hc => List.mem_append_right _ hc⟩
  · exact unifiedIn_nil

/-- **The case of an ordering after a `KD` in a state**: the `coerce` alone, as above. -/
theorem coerceOnly_unified {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId} (hobs : ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified ctx (.KU t) B) :
    AddsUnified ctx [next.case (coerceAtSlot registry heads t j) ctx] := by
  refine AddsUnified.case ?_
  unfold coerceAtSlot
  split
  · refine ⟨fun _ _ _ _ he => by simp at he, fun s n hn => ?_⟩
    simp only [List.mem_singleton, Constraint.node.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    intro A hA
    rw [coerce_actions, List.mem_singleton] at hA
    subst hA
    obtain ⟨B, hB, hu⟩ := hobs
    exact ⟨B, List.mem_append_right _ hB, hu.mono fun _ hc => List.mem_append_right _ hc⟩
  · exact unifiedIn_nil

/-- The context logs `KU t` at `#j` as it records it. -/
theorem obs_of_contains {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : ctx.expand.contains (Constraint.observed (.KU t) j) = true) :
    ∃ B, Constraint.observed B j ∈ ctx ∧ ActsUnified ctx (.KU t) B :=
  ⟨.KU t, observed_of_mem_expand (List.contains_iff_mem.mp h), fun _ _ => rfl⟩

/-- **The context logs `KU t` at `#j` after its definitions**: the pattern it logs is `t` after
them, and no solution of its equations sees them (`eval_resolveN_of_unifies`). -/
theorem obs_of_logsKUAfter (T : GTheory Sig) {t : Sig.GTermPattern} {j : TimeMetaId}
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

theorem kdBeforeKuAfter_unified {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {i j : TimeMetaId} (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsUnified ctx cases := by
  unfold kdBeforeKuAfter at h
  dsimp only at h
  split at h
  · rename_i hlog
    have hobs := obs_of_logsKUAfter registry.theory hlog
    split at h
    · cases h
      exact coerceCase_unified registry (by simp) hobs
    · split at h
      · cases h
        exact coerceOnly_unified registry hobs
      · cases h
  · cases h

theorem kdBeforeKu_unified {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsUnified ctx cases := by
  unfold checkKdBeforeKuReduction at h
  split at h
  · split at h
    · rename_i hm
      split at h
      · cases h
        exact coerceCase_unified registry (by simp) (obs_of_contains hm)
      · split at h
        · cases h
          exact coerceOnly_unified registry (obs_of_contains hm)
        · exact kdBeforeKuAfter_unified registry h
    · exact kdBeforeKuAfter_unified registry h
  · cases h

/-! ### A substitution -/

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

theorem substitute_eq_edge {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {s u : TimeMetaId} {k l : Nat}
    (h : Constraint.substitute T x t c = .edge s k u l) : c = .edge s k u l := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq] at h
  · exact h ▸ rfl
  · split at h <;> cases h
  · split at h <;> cases h

theorem substitute_eq_node {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {s : TimeMetaId} {n' : Node Sig}
    (h : Constraint.substitute T x t c = .node s n') :
    ∃ n, c = .node s n ∧ n' = n.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.node.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · split at h <;> cases h
  · split at h <;> cases h

/-- A solution of the equations that solves the defining equation does not see the
substitution. -/
theorem eval_substAt {θ : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (hx : θ x = t.eval θ) (m : TermMetaId) : (substAt x t m).eval θ = θ m := by
  unfold substAt
  split
  · rename_i h; subst h; exact hx.symm
  · rfl

/-- **A substituted context, with the defining equation, keeps both conjuncts**: a solution of
its equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; the edges are the context's, between the substituted nodes, and the
observations are substituted with the nodes. -/
theorem unifiedIn_substitute {x : TermMetaId} {t : Sig.GTermPattern} {Y : Ctx Sig}
    (hY : Inert Y) (hctx : UnifiedIn ctx ctx)
    (hdef : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ) :
    UnifiedIn (Y ++ ctx.map (Constraint.substitute registry.theory x t))
      (Y ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  have hmem : ∀ c ∈ ctx, Constraint.substitute registry.theory x t c ∈
      Y ++ ctx.map (Constraint.substitute registry.theory x t) :=
    fun c hc => List.mem_append_right _ (List.mem_map_of_mem hc)
  -- a solution of the case solves the context
  have hU : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      Unifies θ ctx := fun θ hθ a b hm => by
    have hρ := eval_substAt (hdef θ hθ)
    have hc := hmem _ hm
    rcases substitute_eqTerm registry.theory x t a b with he | he
    · rw [he] at hc
      exact hθ a b hc
    · rw [he] at hc
      have := hθ _ _ hc
      rwa [GTermPattern.eval_subst_of hρ, GTermPattern.eval_subst_of hρ] at this
  have hfrom : ∀ c, c ∈ Y ++ ctx.map (Constraint.substitute registry.theory x t) →
      c.isNode = true ∨ c.isEdge = true →
      ∃ d ∈ ctx, Constraint.substitute registry.theory x t d = c := fun c hc hne => by
    rcases List.mem_append.mp hc with hc | hc
    · have := hY c hc
      rcases hne with h | h <;> simp_all
    · exact List.mem_map.mp hc
  refine ⟨fun s k u l he => ?_, fun s n' hn' => ?_⟩
  · obtain ⟨d, hd, hde⟩ := hfrom _ he (.inr rfl)
    rw [substitute_eq_edge hde] at hd
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hctx.1 s k u l hd
    obtain ⟨C₀, hC, rfl⟩ := conclusion?_subst (ρ := substAt x t) hF
    obtain ⟨P₀, hP, rfl⟩ := premise?_subst (ρ := substAt x t) hG
    refine ⟨_, _, _, _, hmem _ hn, hmem _ hn', hC, hP, fun θ hθ => ?_⟩
    have hρ := eval_substAt (hdef θ hθ)
    rw [Node.eval_fact_subst hρ, Node.eval_fact_subst hρ]
    exact hu θ (hU θ hθ)
  · obtain ⟨d, hd, hde⟩ := hfrom _ hn' (.inl rfl)
    obtain ⟨n, rfl, rfl⟩ := substitute_eq_node hde
    intro A' hA'
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨B, hB, hu⟩ := hctx.2 s n hd _ (List.mem_map_of_mem hA₀)
    have hB' := hmem _ hB
    rw [substitute_observed] at hB'
    refine ⟨B.subst (substAt x t), hB', fun θ hθ => ?_⟩
    have hρ := eval_substAt (hdef θ hθ)
    rw [Node.eval_action_subst hρ, GActionPattern.eval_subst_of hρ]
    exact hu θ (hU θ hθ)

theorem substitute_unified {x : TermMetaId} {t : Sig.GTermPattern} (hctx : UnifiedIn ctx ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesUnified cases := by
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      refine unifiedIn_substitute registry (Y := []) inert_nil hctx fun θ hθ => ?_
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hm
      rcases hm with hm | hm
      · have hc := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
        rw [show Constraint.substitute registry.theory x t (Constraint.eqTerm (.metaVar x) t) =
          Constraint.eqTerm (.metaVar x) t by
            simp [Constraint.substitute, substFormula, definesAt, Constraint.eqTerm]] at hc
        exact hθ _ _ hc
      · have hc := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
        rw [show Constraint.substitute registry.theory x t (Constraint.eqTerm t (.metaVar x)) =
          Constraint.eqTerm t (.metaVar x) by
            simp [Constraint.substitute, substFormula, definesAt, Constraint.eqTerm]] at hc
        exact (hθ _ _ hc).symm
    · split at h
      · cases h
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact unifiedIn_substitute registry (by simp) hctx fun θ hθ =>
          hθ _ _ List.mem_cons_self
      · cases h

/-! ### A rewriting -/

theorem replaceP_eq_edge {p q : Sig.GTermPattern} {c : Constraint Sig} {s u : TimeMetaId}
    {k l : Nat} (h : Constraint.replaceP p q c = .edge s k u l) : c = .edge s k u l := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | edge => simpa [Constraint.replaceP] using h
  | _ => simp [Constraint.replaceP] at h

theorem replaceP_eq_node {p q : Sig.GTermPattern} {c : Constraint Sig} {s : TimeMetaId}
    {n' : Node Sig} (h : Constraint.replaceP p q c = .node s n') :
    ∃ n, c = .node s n ∧ n' = n.replaceP p q := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | node s₀ n₀ =>
      simp only [Constraint.replaceP, Constraint.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.replaceP] at h

/-- **A rewriting of a context without destructors, over a structural carrier, keeps both
conjuncts**: it rewrites a pattern without destructors into one equal to it as an open term
(`openEq`), so of the same value under every valuation (`eval_eq_of_openEq`), and a pattern with
a destructor occurs nowhere. -/
theorem normalize_unified (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hctx : UnifiedIn ctx ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesUnified cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    -- the rewriting keeps the value of every pattern without destructors
    have hval : ∀ θ (P : Sig.GTermPattern), P.constructorOnly = true →
        (P.replaceP p q).eval θ = P.eval θ := fun θ P hP => by
      cases hp : p.constructorOnly
      · rw [GTermPattern.replaceP_of_constructorOnly hp P hP]
      · have hq : q.constructorOnly = true := by
          simpa [Reduction.dataConstructorOnly, hp] using hpq
        exact GTermPattern.replaceP_eval (eval_eq_of_openEq hT hp hq hc.2 θ) P
    have hvalA : ∀ θ (A : GActionPattern Sig), A.constructorOnly = true →
        (A.replaceP p q).eval θ = A.eval θ := fun θ A hA => by
      cases hp : p.constructorOnly
      · rw [GActionPattern.replaceP_of_constructorOnly hp A hA]
      · have hq : q.constructorOnly = true := by
          simpa [Reduction.dataConstructorOnly, hp] using hpq
        exact GActionPattern.replaceP_eval (eval_eq_of_openEq hT hp hq hc.2 θ) A
    set R := Constraint.replaceP p q
    have hmem : ∀ c ∈ ctx, R c ∈ ctx.map R := fun c hc => List.mem_map_of_mem hc
    have hU : ∀ θ, Unifies θ (ctx.map R) → Unifies θ ctx := fun θ hθ a b hm => by
      have hab := hnd _ hm
      simp only [Constraint.constructorOnly, NNFFormula.constructorOnly, FormulaAtom.toTrace,
        TraceFormula.constructorOnly, Bool.and_eq_true] at hab
      have := hθ (a.replaceP p q) (b.replaceP p q) (hmem _ hm)
      rwa [hval θ a hab.1, hval θ b hab.2] at this
    have hinst : ∀ s n, Constraint.node s n ∈ ctx → ∀ θ, ∀ P ∈ n.inst,
        (P.replaceP p q).eval θ = P.eval θ := fun s n hn θ P hP => by
      have := hnd _ hn
      simp only [Constraint.constructorOnly, Node.constructorOnly, Bool.and_eq_true,
        List.all_eq_true] at this
      exact hval θ P (this.2 P hP)
    intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨fun s k u l he => ?_, fun s n' hn' => ?_⟩
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
      rw [replaceP_eq_edge hde] at hd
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
      obtain ⟨n, rfl, rfl⟩ := replaceP_eq_node hde
      intro A' hA'
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨B, hB, hu⟩ := hctx.2 s n hd _ (List.mem_map_of_mem hA₀)
      refine ⟨B.replaceP p q, hmem _ hB, fun θ hθ => ?_⟩
      rw [Node.eval_action_replaceP n (hinst s n hd θ), hvalA θ B (hnd.observed hB)]
      exact hu θ (hU θ hθ)
  · cases h

end Checkers

/-! ## The source table -/

/-- **The leaves of a source table keep both conjuncts, and the goals of its entries have no
constraint but formulas**, so that a renamed leaf keeps its nodes and edges in a case, and what
the case leaves out as the goal's is in the using context.  The empty table is so. -/
def TableUnified (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ ∀ leaf ∈ e.cases, UnifiedIn leaf leaf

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

theorem rename_eq_node {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {s : TimeMetaId} {n₁ : Node Sig} (h : c.rename σ ρ = .node s n₁) :
    ∃ s₀ n, c = .node s₀ n ∧ ρ s₀ = s ∧ n₁ = Node.ofSubst n.rule fun m => (n.σ m).subst σ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.node.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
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

/-- **A goal's positive atom, renamed into a case, is the using context's**, where the entry
applies there (`SourceEntry.goalAt`): the goal's constraints, with the use's patterns and slots,
are in the context's expansion, and an atom that is no ordering is so in the context. -/
theorem renamed_goal_mem (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoalAt : e.goalAt registry ctx u = true) {g : Constraint Sig} (hg : g ∈ e.goal)
    {a' : FormulaAtom Sig} (hga : e.renameAt next u g = .formula (.atom true a'))
    (hlt : ∀ i j, a' ≠ .tLt i j) : Constraint.formula (.atom true a') ∈ ctx := by
  obtain ⟨a₀, rfl, -⟩ := rename_eq_atom hga
  have hfound := List.all_eq_true.mp hgoalAt _ hg
  simp only [Bool.and_eq_true] at hfound
  have hr : (Constraint.formula (.atom true a₀)).rename u.termOf u.slotOf =
      .formula (.atom true a') :=
    (rename_goal_atom hg u.termOf u.slotOf next.term next.slot).symm.trans hga
  rw [hr] at hfound
  simp only [Constraint.foundIn] at hfound
  exact mem_of_mem_expand_atom hlt (List.contains_iff_mem.mp hfound.2)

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
  set ρ := useSlots u.slotOf (ctxSlotCeil e.goal) next.slot
  set X := (leaf.map (e.renameAt next u)).filter
    fun c => !(e.goal.map (e.renameAt next u)).contains c
  have hren : ∀ c, e.renameAt next u c = c.rename σ ρ := fun _ => rfl
  -- what is no formula and no sort condition is kept
  have hkeep : ∀ c ∈ leaf, c.isFormulaOrSort = false → e.renameAt next u c ∈ X :=
      fun c hc hf => by
    refine List.mem_filter.mpr ⟨List.mem_map_of_mem hc, ?_⟩
    cases hin : (e.goal.map (e.renameAt next u)).contains (e.renameAt next u c)
    · rfl
    · exfalso
      obtain ⟨g, hg, hgc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
      have h1 := List.all_eq_true.mp hgoal g hg
      have h2 : (e.renameAt next u g).isFormulaOrSort =
          (e.renameAt next u c).isFormulaOrSort := by rw [hgc]
      rw [hren, hren, rename_isFormulaOrSort, rename_isFormulaOrSort, h1, hf] at h2
      cases h2
  -- a positive atom, no ordering, is kept, or is the using context's
  have hatom : ∀ c ∈ leaf, ∀ a', e.renameAt next u c = .formula (.atom true a') →
      (∀ i j, a' ≠ .tLt i j) → Constraint.formula (.atom true a') ∈ X ++ ctx :=
    fun c hc a' hca hlt => by
      cases hin : (e.goal.map (e.renameAt next u)).contains (e.renameAt next u c)
      · rw [← hca]
        exact List.mem_append_left _
          (List.mem_filter.mpr ⟨List.mem_map_of_mem hc, by rw [hin]; rfl⟩)
      · obtain ⟨g, hg, hgc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
        exact List.mem_append_right _
          (renamed_goal_mem registry hgoalAt hg (hgc.trans hca) hlt)
  -- a solution of the case solves the leaf, through the renaming
  have hU : ∀ θ, Unifies θ (X ++ ctx) → Unifies (fun m => (σ m).eval θ) leaf :=
    fun θ hθ a b hm => by
      have := hθ _ _ (hatom _ hm _ rfl fun _ _ => nofun)
      rwa [GTermPattern.eval_subst, GTermPattern.eval_subst] at this
  refine ⟨fun s k t l he => ?_, fun s n₁ hn₁ => ?_⟩
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := rename_eq_edge (hren c ▸ hce)
    obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := hleaf.1 s₀ k t₀ l hc
    refine ⟨_, _, F.subst σ, G.subst σ, List.mem_append_left _ (hkeep _ hn rfl),
      List.mem_append_left _ (hkeep _ hn' rfl), ?_, ?_, fun θ hθ => ?_⟩
    · rw [Node.conclusion?_rename, hF]; rfl
    · rw [Node.premise?_rename, hG]; rfl
    · rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
      exact hu _ (hU θ hθ)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hn₁).1
    obtain ⟨s₀, n, rfl, rfl, rfl⟩ := rename_eq_node (hren c ▸ hce)
    intro A₁ hA₁
    rw [Node.actions_rename] at hA₁
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA₁
    obtain ⟨B, hB, hu⟩ := hleaf.2 s₀ n hc A hA
    refine ⟨B.subst σ, hatom _ hB _ rfl fun _ _ => nofun, fun θ hθ => ?_⟩
    rw [GActionPattern.eval_subst, GActionPattern.eval_subst]
    exact hu _ (hU θ hθ)

theorem tableSolveActionCases?_unified (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    {table : List (SourceEntry Sig)} (ht : TableUnified table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsUnified ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · rename_i happ
      cases hu
      simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl, unifiedIn_caseAt registry (ht e he).1 happ.1.1.1 ((ht e he).2 leaf hleaf)⟩
    · cases hu
  · cases h

/-! ## Every reduction keeps both conjuncts -/

/-- **Every case of a reduction keeps both conjuncts**, from a context that keeps them and applies
no destructor, for a reduction whose data apply none, over a structural carrier without a table
of variants and without a group. -/
theorem checkReductionFrom_unified (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (refs : List (SourceRefinement registry)) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx)
    (hctx : UnifiedIn ctx ctx) (hr : r.dataConstructorOnly = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesUnified cases := by
  cases r with
  | producer F => exact (producer_unified registry refs h).cases hctx
  | producerAt F slot => exact (producerAt_unified registry refs h).cases hctx
  | substitute x t => exact substitute_unified registry hctx h
  | solveFor l r x t =>
      have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
      rw [solveFor_eq_none registry hg] at h'
      cases h'
  | defVariants x t =>
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      rw [defVariants_eq_none registry hv] at h'
      cases h'
  | sortVariants c =>
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      rw [sortVariants_eq_none registry hv] at h'
      cases h'
  | variants l r =>
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      rw [variants_eq_none registry hv] at h'
      cases h'
  | normalize p q => exact normalize_unified registry hT hnd hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_inert registry h).unified.cases hctx
  | openExistsAction φ => exact (openExistsAction_inert h).unified.cases hctx
  | decomposeFormula φ => exact (decomposeFormula_inert h).unified.cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_inert h).unified.cases hctx
  | rewriteFact F src dst => exact (rewriteFact_inert h).unified.cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_inert registry h).unified.cases hctx
  | openExistsFormula φ => exact (openExistsFormula_inert h).unified.cases hctx
  | chainUnique A n chain off => exact (chainUnique_inert registry h).unified.cases hctx
  | splitEq a b => exact (splitEq_inert h).unified.cases hctx
  | consumerCollide n chain off => exact (consumerCollide_inert registry h).unified.cases hctx
  | splitAtoms l r => exact (splitAtoms_inert registry h).unified.cases hctx
  | instantiate φ σ ρ => exact (instantiate_inert registry h).unified.cases hctx
  | openExistsMsg φ => exact (openExistsMsg_inert h).unified.cases hctx
  | kuLog t s => exact (kuLog_inert registry h).unified.cases hctx
  | kuFact t j => exact (kuFact_inert registry h).unified.cases hctx
  | splitNotBefore i j => exact (splitNotBefore_inert h).unified.cases hctx
  | nodeEq s t => exact (nodeEq_inert h).unified.cases hctx
  | solvePremise t l => exact (solvePremise_unified registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_inert h).unified.cases hctx
  | solveAction s A => exact (solveAction_unified registry h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_inert registry h).unified.cases hctx
  | chainStep s k t l => exact (chainStep_unified registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep keeps both conjuncts**, with the
conditions of `checkReductionFrom_unified`, where the source table's leaves keep them. -/
theorem checkReductionFromR_unified (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ht : TableUnified D.table) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx)
    (hctx : UnifiedIn ctx ctx) (hr : r.dataConstructorOnly = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) : CasesUnified cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_inert registry h).unified.cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_inert registry hi).unified.cases hctx
  | kuUnique t i j => exact (kuUnique_inert registry h).unified.cases hctx
  | kdUnique t i j => exact (kdUnique_inert registry h).unified.cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_unified registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_unified registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_unified registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_unified registry hT hv hg refs hnd hctx hr h

/-! ## The contexts the checker reaches -/

/-- A context without constraints but formulas and sort conditions has no node and no edge: it
keeps both conjuncts. -/
theorem unifiedIn_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    UnifiedIn ctx ctx :=
  Inert.unifiedIn fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaOrSort]

/-- **Every context the checker reaches keeps both conjuncts** (`UnifiedIn`), over a structural
carrier without a table of variants and without a group, from a context that keeps them, where
no context the checker reaches applies a destructor (`Reached.noDestructor`) and the source
table's leaves keep them.  It holds for any sources and criteria data: what a source case adds
keeps them by itself. -/
theorem Reached.unified {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hseed : UnifiedIn ctx₀ ctx₀) (hD : GraphTable D table)
    (ht : TableUnified table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : UnifiedIn ctx ctx := by
  induction h with
  | seed => exact hseed
  | step hr hd _ _ _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_unified registry hT hv hg refs
        (D.withTable table) ht (hnd _ hr) ih hd hcs _ hc

/-- **Every edge of a context the checker reaches joins two facts that every solution of its
equations makes one** (`EdgesUnified`), with the conditions of `Reached.unified`. -/
theorem Reached.edgesUnified {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hseed : UnifiedIn ctx₀ ctx₀) (hD : GraphTable D table)
    (ht : TableUnified table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : EdgesUnified ctx :=
  (h.unified hT hv hg hseed hD ht hnd).1

/-- **Every node's actions of a context the checker reaches are observed at its slot**, each as
an action every solution of its equations makes one with it (`ActionsUnified`), with the
conditions of `Reached.unified`. -/
theorem Reached.actionsUnified {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hseed : UnifiedIn ctx₀ ctx₀) (hD : GraphTable D table)
    (ht : TableUnified table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : ActionsUnified ctx :=
  (h.unified hT hv hg hseed hD ht hnd).2

end Tamalean.Core.Refutation.Search
