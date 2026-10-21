import Tamalean.Core.Search.Invariant.NoNormalForm
import Tamalean.Core.Proof.Derivations.DerivationSound

/-!
# Every node of a context the checker reaches is of a rule of the registry

A reduction that adds a step adds a node of a rule of the registry (`matchedRuleBody`,
`stepRecord`), or of an attacker's rule the checker names: `fr` and `isend` for the premises it
exploits (`exploitAt`), `irecv` for the first step of a chain (`kdPremiseBranch`), `coerce`
(`coerceAtSlot`).  A source case records the step that builds its fact as a node of the
construction rule `ku_f` of the queried `KU(f(…))` (`StepRecordingSources`), where `f` is a
constructor, the context applying no destructor (`Reached.noDestructor`); the scope asks the
registry to have all of these (`GRuleRegistry.attackerRulesB`), and the sources' rules to be the
registry's (`DestructorFreeSources`).  A substitution, a rewriting or a renaming keeps a node's
rule.  So every node of a context the checker reaches is of a rule of the registry
(`Reached.nodesOfRegistry`), from a seed whose nodes are and a source table whose leaves' nodes
are (`TableNodesOfRegistry`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The attacker's rules of the registry -/

/-- The registry has the attacker's rules the checker builds nodes of, and the construction rule
of every constructor (`GRuleRegistry.attackerRulesB`). -/
structure AttackerRulesIn (registry : GRuleRegistry Sig) : Prop where
  fr : AttackerRules.fr Sig ∈ registry.rules
  isend : AttackerRules.isend Sig ∈ registry.rules
  irecv : AttackerRules.irecv Sig ∈ registry.rules
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  kuApply : ∀ f, Sig.isDestructor f = false → AttackerRules.kuApplyLawful Sig f ∈ registry.rules

theorem AttackerRulesIn.of_attackerRulesB {registry : GRuleRegistry Sig}
    (h : registry.attackerRulesB = true) : AttackerRulesIn registry := by
  simp only [GRuleRegistry.attackerRulesB, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hfr, his⟩, hir⟩, hco⟩, hku⟩ := h
  refine ⟨hfr, his, hir, hco, fun f hf => ?_⟩
  refine hku _ (List.mem_map.mpr ⟨⟨f, ?_⟩, List.mem_attach _ _, rfl⟩)
  exact List.mem_filter.mpr ⟨Sig.funSymbols_complete f, by simp [hf]⟩

/-! ## Contexts whose nodes are of rules of the registry -/

/-- The constraint is no node, or a node of a rule of the registry. -/
def NodeRuleIn (registry : GRuleRegistry Sig) : Constraint Sig → Prop
  | .node _ n => n.rule ∈ registry.rules
  | _ => True

/-- **Every node of `X` is of a rule of the registry.** -/
def NodesIn (registry : GRuleRegistry Sig) (X : Ctx Sig) : Prop :=
  ∀ c ∈ X, NodeRuleIn registry c

/-- **Every node is of a rule of the registry.** -/
def NodesOfRegistry (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → n.rule ∈ registry.rules

theorem NodesIn.nodesOfRegistry {registry : GRuleRegistry Sig} {X : Ctx Sig}
    (h : NodesIn registry X) : NodesOfRegistry registry X :=
  fun _ _ hn => h _ hn

section

variable {registry : GRuleRegistry Sig}

theorem nodeRuleIn_of_isNode {c : Constraint Sig} (h : c.isNode = false) :
    NodeRuleIn registry c := by
  cases c <;> trivial

@[simp] theorem nodeRuleIn_node (s : TimeMetaId) (n : Node Sig) :
    NodeRuleIn registry (.node s n) ↔ n.rule ∈ registry.rules := Iff.rfl

@[simp] theorem nodeRuleIn_formula (φ : NNFFormula Sig) : NodeRuleIn registry (.formula φ) :=
  trivial

@[simp] theorem nodeRuleIn_eqTerm (a b : Sig.GTermPattern) :
    NodeRuleIn registry (Constraint.eqTerm a b) := trivial

@[simp] theorem nodeRuleIn_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    NodeRuleIn registry (Constraint.observed A s) := trivial

@[simp] theorem nodeRuleIn_ltIdx (s t : TimeMetaId) :
    NodeRuleIn registry (Constraint.ltIdx s t : Constraint Sig) := trivial

@[simp] theorem nodeRuleIn_eqIdx (s t : TimeMetaId) :
    NodeRuleIn registry (Constraint.eqIdx s t : Constraint Sig) := by
  unfold Constraint.eqIdx
  split <;> trivial

@[simp] theorem nodeRuleIn_adjacent (s t k : TimeMetaId) :
    NodeRuleIn registry (Constraint.adjacent s t k : Constraint Sig) := trivial

@[simp] theorem nodeRuleIn_termCondition (c : GTermCondition Sig.toGTermSignature) :
    NodeRuleIn registry (Constraint.termCondition c : Constraint Sig) := trivial

@[simp] theorem nodeRuleIn_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    NodeRuleIn registry (Constraint.factInState F s) := trivial

@[simp] theorem nodeRuleIn_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    NodeRuleIn registry (Constraint.frPremise n s) := trivial

@[simp] theorem nodeRuleIn_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    NodeRuleIn registry (Constraint.premiseAt F s) := trivial

@[simp] theorem nodeRuleIn_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    NodeRuleIn registry (Constraint.conclusionAt F s) := trivial

@[simp] theorem nodeRuleIn_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    NodeRuleIn registry (Constraint.edge s k t l : Constraint Sig) := trivial

@[simp] theorem nodeRuleIn_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    NodeRuleIn registry (Constraint.chain s k t l : Constraint Sig) := trivial

@[simp] theorem nodeRuleIn_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    NodeRuleIn registry (Constraint.ruleAt R s) := trivial

@[simp] theorem nodeRuleIn_irreducible (p : Sig.GTermPattern) :
    NodeRuleIn registry (Constraint.irreducible p) := trivial

@[simp] theorem nodeRuleIn_irreducibleAC (p : Sig.GTermPattern) :
    NodeRuleIn registry (Constraint.irreducibleAC p) := trivial

/-- Substituting a definition keeps a node's rule. -/
theorem nodeRuleIn_substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    {c : Constraint Sig} (h : NodeRuleIn registry c) :
    NodeRuleIn registry (c.substitute T x t) := by
  cases c <;> simp only [Constraint.substitute] <;> (try split) <;> trivial

/-- Rewriting a term keeps a node's rule. -/
theorem nodeRuleIn_replaceP (p q : Sig.GTermPattern) {c : Constraint Sig}
    (h : NodeRuleIn registry c) : NodeRuleIn registry (c.replaceP p q) := by
  cases c with
  | termCondition c => cases c <;> trivial
  | node s n => exact h
  | _ => trivial

/-- Renaming keeps a node's rule. -/
theorem nodeRuleIn_rename (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    {c : Constraint Sig} (h : NodeRuleIn registry c) : NodeRuleIn registry (c.rename σ ρ) := by
  cases c with
  | node s n => exact h
  | _ => trivial

/-- The scope's test on a seed, that it has no constraint but formulas, gives `NodesIn`. -/
theorem nodesIn_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    NodesIn registry ctx := fun c hc => by
  have := List.all_eq_true.mp h c hc
  cases c <;> simp_all [Constraint.isFormula]

@[simp] theorem nodesIn_nil : NodesIn registry ([] : Ctx Sig) := nofun

@[simp] theorem nodesIn_cons {c : Constraint Sig} {X : Ctx Sig} :
    NodesIn registry (c :: X) ↔ NodeRuleIn registry c ∧ NodesIn registry X :=
  List.forall_mem_cons

@[simp] theorem nodesIn_append {X Y : Ctx Sig} :
    NodesIn registry (X ++ Y) ↔ NodesIn registry X ∧ NodesIn registry Y :=
  List.forall_mem_append

@[simp] theorem nodesIn_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NodesIn registry (L.map f) ↔ ∀ a ∈ L, NodeRuleIn registry (f a) :=
  List.forall_mem_map

theorem nodesIn_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → NodeRuleIn registry c) :
    NodesIn registry (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem nodesIn_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NodesIn registry (f a)) : NodesIn registry (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem NodesIn.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NodesIn registry X) :
    NodesIn registry (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem NodesIn.map {X : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    (hf : ∀ c, NodeRuleIn registry c → NodeRuleIn registry (f c)) (h : NodesIn registry X) :
    NodesIn registry (X.map f) :=
  nodesIn_map.mpr fun c hc => hf c (h c hc)

/-- A context of constraints none of which is a node. -/
theorem nodesIn_of_noNode {X : Ctx Sig} (h : ∀ c ∈ X, c.isNode = false) : NodesIn registry X :=
  fun c hc => nodeRuleIn_of_isNode (h c hc)

end

/-! ## The constraints the reductions add -/

section Builders

variable {registry : GRuleRegistry Sig}

theorem nodesIn_matchedRuleBody {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    (σ : Bindings Sig) (off : Nat) (p : TimeMetaId) :
    NodesIn registry (matchedRuleBody lr σ off p) := by
  simpa [matchedRuleBody, Node.ofSubst] using hlr

theorem nodesIn_unifiedEquations (u : Unified Sig) (off : Nat) :
    NodesIn registry (u.equations off) :=
  nodesIn_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; trivial

theorem nodesIn_unifiedRuleBody {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    (u : Unified Sig) (off : Nat) (p : TimeMetaId) :
    NodesIn registry (unifiedRuleBody lr u off p) :=
  nodesIn_append.mpr ⟨nodesIn_matchedRuleBody hlr _ _ _, nodesIn_unifiedEquations _ _⟩

theorem nodesIn_nodeBody {n : Node Sig} (hn : n.rule ∈ registry.rules) (p : TimeMetaId) :
    NodesIn registry (nodeBody n p) := by
  simpa [nodeBody] using hn

theorem nodesIn_exploitPremises [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    NodesIn registry (exploitPremises registry n s base) := by
  refine nodesIn_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt]
  all_goals first
    | (split
       · first
          | exact nodesIn_append.mpr ⟨nodesIn_nodeBody ha.isend _, by simp⟩
          | exact nodesIn_append.mpr ⟨nodesIn_nodeBody ha.fr _, by simp⟩
          | simp
       · simp)
    | simp

theorem nodesIn_withExploit [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    {body : Ctx Sig} (h : NodesIn registry body) (base : Nat) :
    NodesIn registry (withExploit registry body base) := by
  unfold withExploit
  split
  · exact nodesIn_append.mpr ⟨h, nodesIn_exploitPremises ha _ _ _⟩
  · exact h

theorem nodesIn_stepRecord {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) :
    NodesIn registry (stepRecord lr σ d) := by
  simpa [stepRecord, Node.ofSubst] using hlr

theorem nodesIn_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NodesIn registry (kuImplicitAdded c j k as)
  | _, [] => nodesIn_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, nodesIn_cons, nodeRuleIn_observed, nodeRuleIn_ltIdx,
        true_and]
      exact nodesIn_kuImplicitAdded c j (k + 1) as

theorem nodesIn_coerceAtSlot (ha : AttackerRulesIn registry) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : NodesIn registry
        (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · simpa [Node.ofSubst] using ha.coerce
  · exact nodesIn_nil

theorem nodesIn_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NodesIn registry (FactSourceCase.materializeFrom q k Fs)
  | _, [] => nodesIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, nodesIn_cons, nodeRuleIn_factInState,
        nodeRuleIn_ltIdx, true_and]
      exact nodesIn_materializeFrom q (k + 1) Fs

theorem nodesIn_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NodesIn registry (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => nodesIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, nodesIn_cons, nodeRuleIn_conclusionAt,
        nodeRuleIn_ltIdx, true_and]
      exact nodesIn_materializeConcluded q (k + 1) Fs

/-- **The constraints a source case adds have their node of a rule of the registry**, where the
node of the step that builds its fact is. -/
theorem nodesIn_added {sc : FactSourceCase Sig} (hb : ∀ n ∈ sc.built, n.rule ∈ registry.rules)
    (q : TimeMetaId) (k : Nat) : NodesIn registry (sc.added q k) := by
  simp only [FactSourceCase.added, nodesIn_append, nodesIn_map, nodeRuleIn_eqTerm, implies_true,
    true_and]
  refine ⟨⟨nodesIn_materializeFrom _ _ _, nodesIn_materializeConcluded _ _ _⟩, ?_⟩
  revert hb
  cases sc.built with
  | none => exact fun _ => nodesIn_nil
  | some n =>
      intro hb
      exact nodesIn_append.mpr ⟨nodesIn_nodeBody (hb n rfl) _, by simp⟩

/-- **The constraints a source case adds, as the checker adds them** (`FactSourceCase.checked`),
have their node of a rule of the registry: the node of the step that builds its fact, and those
the exploitation of its premises adds, of the attacker's rules. -/
theorem nodesIn_checked [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    {sc : FactSourceCase Sig} (hb : ∀ n ∈ sc.built, n.rule ∈ registry.rules) (q : TimeMetaId)
    (k : Nat) : NodesIn registry (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (nodesIn_added hb q k) fun s nd _ =>
    nodesIn_exploitPremises ha nd s _

/-- **A case that records the attacker steps of its derivation builds its fact by a node of
`ku_f`**, for a query `KU(f(…))` without destructors, which the registry has. -/
theorem built_mem_of_recordsSteps (ha : AttackerRulesIn registry) {F : GFactPattern Sig}
    (hF : F.constructorOnly = true) {sc : FactSourceCase Sig} (hr : sc.RecordsSteps F) :
    ∀ n ∈ sc.built, n.rule ∈ registry.rules := by
  intro n hn
  unfold FactSourceCase.RecordsSteps at hr
  split at hr
  · rw [hr.2] at hn; cases hn
  · rw [hr.2] at hn; cases hn
  · rename_i f args _
    rw [hr] at hn
    cases hn
    simp only [GFactPattern.constructorOnly_KU, GTermPattern.constructorOnly_func,
      Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hF
    exact ha.kuApply f hF.1
  · rw [hr] at hn; cases hn
  · rw [hr] at hn; cases hn
  · exact hr.elim

end Builders

/-- The raw sources record their steps, refined or not, and so does the source set a list that
records its steps resolves a query to: the first schema that matches gives it. -/
theorem _root_.Tamalean.Core.GRuleRegistry.resolveSources_recordsSteps
    (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.RecordsSteps) →
      ∀ F, (registry.resolveSources refs F).RecordsSteps
  | [], _, F => registry.rawSources_recordsSteps F
  | r :: rest, hrefs, F => by
      have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
          S'.RecordsSteps → (heq ▸ S' : Sources registry F).RecordsSteps := by
        intro G heq S' hS'
        subst heq
        exact hS'
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        unfold SourceRefinement.resolve? at h
        split at h
        · exact nomatch h
        · exact Option.some.inj h ▸ cast _ _ (hrefs r (List.mem_cons_self ..) _)
      · exact registry.resolveSources_recordsSteps
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

/-! ## Each reduction keeps the nodes of the registry's rules -/

/-- **Every case puts constraints in front of the context whose nodes are of rules of the
registry.** -/
def AddsNodesIn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) :
    Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NodesIn registry X

theorem AddsNodesIn.case {registry : GRuleRegistry Sig} {ctx X : Ctx Sig} {next : Supply}
    (h : NodesIn registry X) : AddsNodesIn registry ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNodesIn.nil {registry : GRuleRegistry Sig} {ctx : Ctx Sig} :
    AddsNodesIn registry ctx [] := nofun

theorem AddsNodesIn.append {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {A B : List (Supply × Ctx Sig)} (hA : AddsNodesIn registry ctx A)
    (hB : AddsNodesIn registry ctx B) : AddsNodesIn registry ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every node of every case is of a rule of the registry.** -/
def CasesNodesIn (registry : GRuleRegistry Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NodesIn registry c.2

theorem AddsNodesIn.cases {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} (h : AddsNodesIn registry ctx cases)
    (hctx : NodesIn registry ctx) : CasesNodesIn registry cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact nodesIn_append.mpr ⟨hnd, hctx⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_isNode {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.isNode = false := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_isNode {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.isNode = false := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (A : GActionPattern Sig) (slot : TimeMetaId) :
    AddsNodesIn registry ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, nodesIn_withExploit ha (nodesIn_unifiedRuleBody hlr _ _ _) _⟩

theorem nodeActionBranches_nodesIn (n : Node Sig) (A : GActionPattern Sig) :
    AddsNodesIn registry ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNodesIn registry ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, fp, -, hfp⟩ := hc
  have hlr' := (registry.resolveSources_keepsNoDestructor hsrc.keeps F).1 lr hlr
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, nodesIn_cons.mpr ⟨trivial,
      nodesIn_withExploit ha (nodesIn_unifiedRuleBody hlr' _ _ _) _⟩⟩

theorem solvePremiseBranches_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (P : GFactPattern Sig) (t : TimeMetaId) (l : Nat) :
    AddsNodesIn registry ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, hlr, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, nodesIn_cons.mpr ⟨trivial,
      nodesIn_withExploit ha (nodesIn_unifiedRuleBody hlr _ _ _) _⟩⟩

theorem producerCases_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig} (hF : F.constructorOnly = true)
    (slot : TimeMetaId) :
    AddsNodesIn registry ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      have hr := registry.resolveSources_recordsSteps hrec.recorded F refined hrefined _ _ cs hcs
        sc hsc
      exact ⟨_, rfl, nodesIn_checked ha (built_mem_of_recordsSteps ha hF hr) _ _⟩
    · exact producerBranches_nodesIn registry ha refs hsrc F slot
  · exact producerBranches_nodesIn registry ha refs hsrc F slot

theorem freshUnique_nodesIn [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsNodesIn registry ctx
        cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem splitEq_nodesIn {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNodesIn registry ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, nodesIn_cons.mpr ⟨trivial,
        nodesIn_filterMap fun _ _ _ hd => nodeRuleIn_of_isNode (copyWith_isNode hd)⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_nodesIn [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem splitAtoms_nodesIn {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : AddsNodesIn registry ctx
        cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [nodesIn_append]
    refine ⟨⟨by simp, nodesIn_filterMap fun _ _ _ hd => nodeRuleIn_of_isNode
        (copyAssigned_isNode hd)⟩,
      nodesIn_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_nodesIn {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNodesIn.nil | exact AddsNodesIn.case (by simp)

theorem openExistsMsg_nodesIn {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNodesIn registry ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNodesIn.case (by
    simp only [nodesIn_cons, nodeRuleIn_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_nodesIn [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem kuFact_nodesIn [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem inLog_nodesIn [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem producer_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) (hctx : NoDestructor ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_nodesIn registry ha refs hsrc hrec
      (hctx.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) (hctx : NoDestructor ctx) {F : GFactPattern Sig}
    {slot : TimeMetaId} (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_nodesIn registry ha refs hsrc hrec
      (hctx.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

theorem openExistsAction_nodesIn {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNodesIn registry ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem decomposeFormula_nodesIn {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNodesIn registry ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNodesIn.case (by simp)
  · exact AddsNodesIn.append (AddsNodesIn.case (by simp)) (AddsNodesIn.case (by simp))

theorem rewriteObserved_nodesIn {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem rewriteFact_nodesIn {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsNodesIn registry ctx
        cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem decomposeTermEq_nodesIn {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem openExistsFormula_nodesIn {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNodesIn registry ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem chainUnique_nodesIn [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem nodeEq_nodesIn {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNodesIn registry ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNodesIn.case (by simp)
  · exact AddsNodesIn.nil

theorem solvePremise_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    {t : TimeMetaId} {l : Nat} (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNodesIn.case (nodesIn_append.mpr ⟨nodesIn_stepRecord ha.irecv _ _, by simp⟩)
  · exact solvePremiseBranches_nodesIn registry ha _ _ _

theorem edgeUnique_nodesIn {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsNodesIn registry ctx cases :=
        by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNodesIn.nil | exact AddsNodesIn.case (by simp)

theorem solveAction_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_nodesIn registry _ _
  · exact actionOriginBranches_nodesIn registry ha _ _

theorem splitNotBefore_nodesIn {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNodesIn.append (AddsNodesIn.case (by simp)) (AddsNodesIn.case (by simp))
  · cases h

theorem chainStep_nodesIn [RegistryEvidence registry] (ha : AttackerRulesIn registry)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsNodesIn.append ?_ ?_
  · split
    · exact AddsNodesIn.case (by simp)
    · exact AddsNodesIn.nil
  · intro c hc
    obtain ⟨lr, hlr, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hc
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, nodesIn_cons.mpr ⟨trivial, nodesIn_append.mpr ⟨nodesIn_append.mpr
            ⟨nodesIn_withExploit ha (nodesIn_stepRecord hlr _ _) _,
              nodesIn_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hc

theorem irreducibleEq_nodesIn {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (by simp)

theorem kuImplicit_nodesIn {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (nodesIn_kuImplicitAdded _ _ _ _)

theorem kuUnion_nodesIn {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (nodesIn_kuImplicitAdded _ _ _ _)

theorem kuUnique_nodesIn {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNodesIn.case (by simp)
  · cases h

theorem kdUnique_nodesIn {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNodesIn.case (by simp)
  · cases h

theorem kdBeforeKu_nodesIn (ha : AttackerRulesIn registry) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNodesIn.case (nodesIn_cons.mpr ⟨by simp, nodesIn_coerceAtSlot ha _ _ _⟩)

theorem substitute_nodesIn {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : NodesIn registry ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNodesIn registry cases := by
  have hY := hctx.map fun _ => nodeRuleIn_substitute registry.theory x t
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hY
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact nodesIn_append.mpr ⟨by simp, hY⟩

theorem solveFor_nodesIn {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : NodesIn registry ctx)
    (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesNodesIn registry cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact nodesIn_append.mpr ⟨by simp, hctx.filter _⟩
  · cases h

theorem normalize_nodesIn {p q : Sig.GTermPattern} (hctx : NodesIn registry ctx)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNodesIn registry cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact hctx.map fun _ => nodeRuleIn_replaceP p q
  · cases h

end Checkers

/-- **The nodes of the leaves of a source table are of rules of the registry**: of every leaf of
the plan of every entry, which a case renames into the using context.  The empty table is so. -/
def TableNodesOfRegistry (registry : GRuleRegistry Sig) (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NodesIn registry leaf

theorem tableSolveActionCases?_nodesIn (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {next : Supply} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} {table : List (SourceEntry Sig)}
    (ht : TableNodesOfRegistry registry table) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNodesIn registry ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · cases hu
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl, (((ht e he leaf hleaf).map fun _ => nodeRuleIn_rename _ _).filter _)⟩
    · cases hu
  · cases h

/-! ## Every reduction keeps the nodes of the registry's rules -/

/-- **Every node of a case of a reduction is of a rule of the registry**, from a context whose
nodes are and that applies no destructor, on a registry with the attacker's rules, over a
carrier without a table of variants, with sources whose rules are the registry's and that record
their steps. -/
theorem checkReductionFrom_nodesIn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ha : AttackerRulesIn registry) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx) (hctx : NodesIn registry ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNodesIn registry cases := by
  cases r with
  | producer F => exact (producer_nodesIn registry ha refs hsrc hrec hnd h).cases hctx
  | producerAt F slot => exact (producerAt_nodesIn registry ha refs hsrc hrec hnd h).cases hctx
  | substitute x t => exact substitute_nodesIn registry hctx h
  | solveFor l r x t => exact solveFor_nodesIn registry hctx h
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
  | normalize p q => exact normalize_nodesIn registry hctx h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_nodesIn registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_nodesIn registry h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_nodesIn registry h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_nodesIn registry h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_nodesIn registry h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_nodesIn registry h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_nodesIn registry h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_nodesIn registry h).cases hctx
  | splitEq a b => exact (splitEq_nodesIn registry h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_nodesIn registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_nodesIn registry h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_nodesIn registry h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_nodesIn registry h).cases hctx
  | kuLog t s => exact (kuLog_nodesIn registry h).cases hctx
  | kuFact t j => exact (kuFact_nodesIn registry h).cases hctx
  | inLog t s => exact (inLog_nodesIn registry h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_nodesIn registry h).cases hctx
  | nodeEq s t => exact (nodeEq_nodesIn registry h).cases hctx
  | solvePremise t l => exact (solvePremise_nodesIn registry ha h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_nodesIn registry h).cases hctx
  | solveAction s A => exact (solveAction_nodesIn registry ha h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_nodesIn registry h).cases hctx
  | chainStep s k t l => exact (chainStep_nodesIn registry ha h).cases hctx

/-- **Every node of a case of a reduction over the traces the criteria keep is of a rule of the
registry**, with the conditions of `checkReductionFrom_nodesIn`, where the source table's leaves'
nodes are. -/
theorem checkReductionFromR_nodesIn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ha : AttackerRulesIn registry) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) (hsrc : DestructorFreeSources refs)
    (hrec : StepRecordingSources refs) (D : CriteriaData Sig)
    (ht : TableNodesOfRegistry registry D.table) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx)
    (hctx : NodesIn registry ctx)
        (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNodesIn registry cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_nodesIn registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_nodesIn registry hi).cases hctx
  | kuUnique t i j => exact (kuUnique_nodesIn registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_nodesIn registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_nodesIn registry ha h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_nodesIn registry ha h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_nodesIn registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_nodesIn registry ha hv refs hsrc hrec hnd hctx h

/-! ## The contexts the checker reaches -/

/-- **Every constraint of a context the checker reaches is a node of a rule of the registry or no
node** (`NodesIn`, the form the induction carries), with the conditions of
`Reached.nodesOfRegistry`. -/
theorem Reached.nodesIn {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (ha : registry.attackerRulesB = true) (hv : registry.theory.variants = [])
    (hsrc : DestructorFreeSources refs) (hrec : StepRecordingSources refs)
    (hseed : NodesIn registry ctx₀) (ht : TableNodesOfRegistry registry D.table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : NodesIn registry ctx := by
  induction h with
  | seed => exact hseed
  | step hr _ _ _ hcs hc ih =>
      exact checkReductionFromR_nodesIn registry (AttackerRulesIn.of_attackerRulesB ha) hv refs
        hsrc hrec D ht (hnd _ hr) ih hcs _ hc

/-- **Every node of a context the checker reaches is of a rule of the registry**, from a seed
whose nodes are and a source table whose leaves' nodes are, on a registry with the attacker's
rules, over a carrier without a table of variants, with sources whose rules are the registry's
and that record their steps, given that no context the checker reaches applies a destructor
(`Reached.noDestructor`).  Every case of a checked reduction keeps the nodes of the registry's
rules (`checkReductionFromR_nodesIn`). -/
theorem Reached.nodesOfRegistry {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (ha : registry.attackerRulesB = true) (hv : registry.theory.variants = [])
    (hsrc : DestructorFreeSources refs) (hrec : StepRecordingSources refs)
    (hseed : NodesIn registry ctx₀) (ht : TableNodesOfRegistry registry D.table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : NodesOfRegistry registry ctx :=
  (h.nodesIn ha hv hsrc hrec hseed ht hnd).nodesOfRegistry

end Tamalean.Core.Refutation.Search
