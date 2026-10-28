import Tamalean.Core.Search.Invariant.NodesOfRegistry
import Tamalean.Core.Search.Invariant.WellFormed

/-!
# Every node covers its rule's parameters

A node's instance lists the pattern of each parameter of its rule, `inst[k]` for the parameter
`⟨k⟩`; a parameter beyond the list stands for itself (`Node.σ`).  So a premise of a node whose
instance is too short can mention a metavariable that its instance does not mention, and that no
substitution of the node changes.  A node whose instance covers its rule's parameters
(`NodeCovers`) has no such premise.  The completeness statements read this of the nodes that
take a fresh name: where the leaf records the consumption of a fresh name under a pattern its
definitions change, the substitution of the definition changes the node that records it
(`not_unrestatedFresh_of_eager`).

A reduction that adds a step adds the node of an instance of its rule (`Node.ofSubst`), whose
instance covers the rule's parameters, or a node of `fr` or `isend` with one pattern for the
rule's one parameter (`exploitAt`).  A renaming rebuilds a node from its instance
(`Constraint.rename`), as a case of a source table does; a substitution and a rewriting change
the patterns of a node's instance, not their number.  The one node built otherwise is the step
that a source case records to build its `KU(f(args))` (`FactSourceCase.built`): a node of the
construction rule `ku_f` at the arguments `args` (`StepRecordingSources`).  The query is a fact of
the context, which is well formed (`Reached.wellFormed`), so `args` has `f`'s arity, the number of
the parameters of `ku_f`.  So every node of a context the checker reaches covers its rule's
parameters (`Reached.takersCover`), from a seed whose nodes do.

#248 stated this for the nodes that take a fresh name only, since a query could apply `f` to
fewer arguments than its arity; the construction step of such a query takes no fresh name, the
premises of `ku_f` being `KU` facts.  With every context well formed, no query does, and the
statement holds of every node.  The names (`TakersCover`, `Reached.takersCover`) are #248's.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Nodes that cover their rule's parameters -/

/-- **The node's instance covers its rule's parameters**: for each parameter `⟨k⟩` of the rule,
`k` is below the length of the instance, which gives the parameter's pattern (`Node.σ`). -/
def NodeCovers (n : Node Sig) : Prop :=
  ∀ m ∈ n.rule.rule.params, m.val < n.inst.length

/-- The constraint is no node, or a node that covers its rule's parameters. -/
def TakerCovers : Constraint Sig → Prop
  | .node _ n => NodeCovers n
  | _ => True

/-- **Every node of `X` covers its rule's parameters**, constraint by constraint: the form the
induction carries. -/
def TakersCoverIn (X : Ctx Sig) : Prop :=
  ∀ c ∈ X, TakerCovers c

/-- **Every node covers its rule's parameters.** -/
def TakersCover (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → NodeCovers n

theorem TakersCoverIn.takersCover {X : Ctx Sig} (h : TakersCoverIn X) : TakersCover X :=
  fun _ _ hn => h _ hn

theorem takerCovers_of_isNode {c : Constraint Sig} (h : c.isNode = false) : TakerCovers c := by
  cases c with
  | node => cases h
  | _ => trivial

@[simp] theorem takerCovers_node (s : TimeMetaId) (n : Node Sig) :
    TakerCovers (.node s n) ↔ NodeCovers n := Iff.rfl

@[simp] theorem takerCovers_formula (φ : NNFFormula Sig) : TakerCovers (.formula φ) := trivial

@[simp] theorem takerCovers_eqTerm (a b : Sig.GTermPattern) :
    TakerCovers (Constraint.eqTerm a b) := trivial

@[simp] theorem takerCovers_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    TakerCovers (Constraint.observed A s) := trivial

@[simp] theorem takerCovers_ltIdx (s t : TimeMetaId) :
    TakerCovers (Constraint.ltIdx s t : Constraint Sig) := trivial

@[simp] theorem takerCovers_eqIdx (s t : TimeMetaId) :
    TakerCovers (Constraint.eqIdx s t : Constraint Sig) := by
  unfold Constraint.eqIdx
  split <;> trivial

@[simp] theorem takerCovers_adjacent (s t k : TimeMetaId) :
    TakerCovers (Constraint.adjacent s t k : Constraint Sig) := trivial

@[simp] theorem takerCovers_termCondition (c : GTermCondition Sig.toGTermSignature) :
    TakerCovers (Constraint.termCondition c : Constraint Sig) := trivial

@[simp] theorem takerCovers_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    TakerCovers (Constraint.factInState F s) := trivial

@[simp] theorem takerCovers_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    TakerCovers (Constraint.frPremise n s) := trivial

@[simp] theorem takerCovers_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    TakerCovers (Constraint.premiseAt F s) := trivial

@[simp] theorem takerCovers_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    TakerCovers (Constraint.conclusionAt F s) := trivial

@[simp] theorem takerCovers_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    TakerCovers (Constraint.edge s k t l : Constraint Sig) := trivial

@[simp] theorem takerCovers_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    TakerCovers (Constraint.chain s k t l : Constraint Sig) := trivial

@[simp] theorem takerCovers_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    TakerCovers (Constraint.ruleAt R s) := trivial

@[simp] theorem takerCovers_irreducible (p : Sig.GTermPattern) :
    TakerCovers (Constraint.irreducible p) := trivial

@[simp] theorem takerCovers_irreducibleAC (p : Sig.GTermPattern) :
    TakerCovers (Constraint.irreducibleAC p) := trivial

/-- **The node of an instance of a rule covers the rule's parameters**: its instance has a pattern
for each parameter up to the rule's ceiling (`Node.paramCeil`). -/
theorem nodeCovers_ofSubst (lr : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) :
    NodeCovers (Node.ofSubst lr θ) := fun _ hm => by
  simpa [Node.ofSubst] using Node.lt_paramCeil hm

/-- Substituting the instance keeps its length. -/
theorem NodeCovers.subst {n : Node Sig} (h : NodeCovers n) (θ : TermMetaId → Sig.GTermPattern) :
    NodeCovers (n.subst θ) := fun m hm => by
  simpa [Node.subst] using h m hm

/-- Rewriting the instance keeps its length. -/
theorem NodeCovers.replaceP {n : Node Sig} (h : NodeCovers n) (p q : Sig.GTermPattern) :
    NodeCovers (n.replaceP p q) := fun m hm => by
  simpa [Node.replaceP] using h m hm

/-- Substituting a definition keeps a node's rule, and the length of its instance. -/
theorem takerCovers_substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    {c : Constraint Sig} (h : TakerCovers c) : TakerCovers (c.substitute T x t) := by
  cases c with
  | node s n => exact NodeCovers.subst h _
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split <;> trivial
  | _ => trivial

/-- Rewriting a term keeps a node's rule, and the length of its instance. -/
theorem takerCovers_replaceP (p q : Sig.GTermPattern) {c : Constraint Sig}
    (h : TakerCovers c) : TakerCovers (c.replaceP p q) := by
  cases c with
  | node s n => exact NodeCovers.replaceP h _ _
  | termCondition c => cases c <;> trivial
  | _ => trivial

/-- **A renamed node covers its rule's parameters**, whatever the node: the renaming rebuilds it
as the node of an instance of its rule (`Constraint.rename`). -/
theorem takerCovers_rename (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (c : Constraint Sig) : TakerCovers (c.rename σ ρ) := by
  cases c with
  | node s n => exact nodeCovers_ofSubst _ _
  | _ => trivial

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
has `TakersCoverIn`. -/
theorem takersCoverIn_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    TakersCoverIn ctx := fun c hc => by
  have := List.all_eq_true.mp h c hc
  cases c <;> simp_all [Constraint.isFormulaOrSort]

@[simp] theorem takersCoverIn_nil : TakersCoverIn ([] : Ctx Sig) := nofun

@[simp] theorem takersCoverIn_cons {c : Constraint Sig} {X : Ctx Sig} :
    TakersCoverIn (c :: X) ↔ TakerCovers c ∧ TakersCoverIn X :=
  List.forall_mem_cons

@[simp] theorem takersCoverIn_append {X Y : Ctx Sig} :
    TakersCoverIn (X ++ Y) ↔ TakersCoverIn X ∧ TakersCoverIn Y :=
  List.forall_mem_append

@[simp] theorem takersCoverIn_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    TakersCoverIn (L.map f) ↔ ∀ a ∈ L, TakerCovers (f a) :=
  List.forall_mem_map

theorem takersCoverIn_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → TakerCovers c) : TakersCoverIn (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem takersCoverIn_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, TakersCoverIn (f a)) : TakersCoverIn (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem TakersCoverIn.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : TakersCoverIn X) :
    TakersCoverIn (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

theorem TakersCoverIn.map {X : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    (hf : ∀ c, TakerCovers c → TakerCovers (f c)) (h : TakersCoverIn X) :
    TakersCoverIn (X.map f) :=
  takersCoverIn_map.mpr fun c hc => hf c (h c hc)

/-! ## The constraints the reductions add -/

section Builders

variable {registry : GRuleRegistry Sig}

theorem takersCoverIn_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : TakersCoverIn (matchedRuleBody lr σ off p) :=
  takersCoverIn_cons.mpr ⟨nodeCovers_ofSubst _ _, by simp⟩

theorem takersCoverIn_unifiedEquations (u : Unified Sig) (off : Nat) :
    TakersCoverIn (u.equations off) :=
  takersCoverIn_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; trivial

theorem takersCoverIn_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig)
    (off : Nat) (p : TimeMetaId) : TakersCoverIn (unifiedRuleBody lr u off p) :=
  takersCoverIn_append.mpr ⟨takersCoverIn_matchedRuleBody _ _ _ _,
    takersCoverIn_unifiedEquations _ _⟩

theorem takersCoverIn_nodeBody {n : Node Sig} (hn : NodeCovers n) (p : TimeMetaId) :
    TakersCoverIn (nodeBody n p) := by
  simpa [nodeBody] using hn

/-- The node of `isend` that `exploitAt` adds covers its one parameter. -/
theorem nodeCovers_isend (t : Sig.GTermPattern) :
    NodeCovers (⟨AttackerRules.isend Sig, [t]⟩ : Node Sig) := fun m hm => by
  simp only [AttackerRules.isend, List.mem_singleton] at hm
  subst hm
  simp

/-- The node of `fr` that `exploitAt` adds covers its one parameter. -/
theorem nodeCovers_fr (t : Sig.GTermPattern) :
    NodeCovers (⟨AttackerRules.fr Sig, [t]⟩ : Node Sig) := fun m hm => by
  simp only [AttackerRules.fr, List.mem_singleton] at hm
  subst hm
  simp

theorem takersCoverIn_exploitPremises [RegistryEvidence registry] (n : Node Sig) (s : TimeMetaId)
    (base : Nat) : TakersCoverIn (exploitPremises registry n s base) := by
  refine takersCoverIn_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt]
  all_goals first
    | (split
       · first
          | exact takersCoverIn_append.mpr
              ⟨takersCoverIn_nodeBody (nodeCovers_isend _) _, by simp⟩
          | exact takersCoverIn_append.mpr
              ⟨takersCoverIn_nodeBody (nodeCovers_fr _) _, by simp⟩
          | simp
       · simp)
    | simp

theorem takersCoverIn_withExploit [RegistryEvidence registry] {body : Ctx Sig}
    (h : TakersCoverIn body) (base : Nat) : TakersCoverIn (withExploit registry body base) := by
  unfold withExploit
  split
  · exact takersCoverIn_append.mpr ⟨h, takersCoverIn_exploitPremises _ _ _⟩
  · exact h

theorem takersCoverIn_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) :
    TakersCoverIn (stepRecord lr σ d) :=
  takersCoverIn_cons.mpr ⟨nodeCovers_ofSubst _ _, by simp⟩

theorem takersCoverIn_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), TakersCoverIn (kuImplicitAdded c j k as)
  | _, [] => takersCoverIn_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, takersCoverIn_cons, takerCovers_observed, takerCovers_ltIdx,
        true_and]
      exact takersCoverIn_kuImplicitAdded c j (k + 1) as

theorem takersCoverIn_coerceAtSlot (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern)
    (j : TimeMetaId) : TakersCoverIn (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split
  · exact takersCoverIn_cons.mpr ⟨nodeCovers_ofSubst _ _, takersCoverIn_nil⟩
  · exact takersCoverIn_nil

theorem takersCoverIn_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      TakersCoverIn (FactSourceCase.materializeFrom q k Fs)
  | _, [] => takersCoverIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, takersCoverIn_cons, takerCovers_factInState,
        takerCovers_ltIdx, true_and]
      exact takersCoverIn_materializeFrom q (k + 1) Fs

theorem takersCoverIn_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      TakersCoverIn (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => takersCoverIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, takersCoverIn_cons,
        takerCovers_conclusionAt, takerCovers_ltIdx, true_and]
      exact takersCoverIn_materializeConcluded q (k + 1) Fs

/-- **The constraints a source case adds keep the invariant**, where the node of the step that
builds its fact covers its rule's parameters. -/
theorem takersCoverIn_added {sc : FactSourceCase Sig}
    (hb : ∀ n ∈ sc.built, NodeCovers n) (q : TimeMetaId) (k : Nat) :
    TakersCoverIn (sc.added q k) := by
  simp only [FactSourceCase.added, takersCoverIn_append, takersCoverIn_map, takerCovers_eqTerm,
    implies_true, true_and]
  refine ⟨⟨takersCoverIn_materializeFrom _ _ _, takersCoverIn_materializeConcluded _ _ _⟩, ?_⟩
  revert hb
  cases sc.built with
  | none => exact fun _ => takersCoverIn_nil
  | some n =>
      intro hb
      exact takersCoverIn_append.mpr ⟨takersCoverIn_nodeBody (hb n rfl) _, by simp⟩

/-- **The constraints a source case adds, as the checker adds them** (`FactSourceCase.checked`),
keep the invariant, where the node of the step that builds its fact covers its rule's
parameters: the exploitation of its premises adds nodes of `isend` and `fr`. -/
theorem takersCoverIn_checked [RegistryEvidence registry] {sc : FactSourceCase Sig}
    (hb : ∀ n ∈ sc.built, NodeCovers n) (q : TimeMetaId) (k : Nat) :
    TakersCoverIn (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (takersCoverIn_added hb q k) fun s nd _ =>
    takersCoverIn_exploitPremises nd s _

/-- **A node of a construction rule `ku_f` at `f`'s arity covers its rule's parameters**: they are
`⟨0⟩`, …, one for each argument of `f`. -/
theorem nodeCovers_kuApply {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : args.length = Sig.funArity f) :
    NodeCovers (⟨AttackerRules.kuApplyLawful Sig f, args⟩ : Node Sig) := fun m hm => by
  simp only [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.mem_map,
    List.mem_range] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  simpa [h] using hi

/-- **The step a case that records the attacker steps of its derivation builds its fact with
covers its rule's parameters**, for a well-formed fact: it is a node of `ku_f` at the arguments of
`KU(f(args))`, which has `f`'s arity, or the case builds its fact with no step. -/
theorem built_covers_of_recordsSteps {F : GFactPattern Sig} {sc : FactSourceCase Sig}
    (hr : sc.RecordsSteps F) (hF : F.wellFormed = true) : ∀ n ∈ sc.built, NodeCovers n := by
  intro n hn
  unfold FactSourceCase.RecordsSteps at hr
  split at hr
  · rw [hr.2] at hn; cases hn
  · rw [hr.2] at hn; cases hn
  · rename_i f args _
    rw [hr] at hn
    cases hn
    exact nodeCovers_kuApply (GTermPattern.length_of_wellFormed hF)
  · rw [hr] at hn; cases hn
  · rw [hr] at hn; cases hn
  · exact hr.elim

end Builders

/-! ## Each reduction keeps the invariant -/

/-- **Every case puts constraints in front of the context whose nodes cover their rules'
parameters.** -/
def AddsTakersCover (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ TakersCoverIn X

theorem AddsTakersCover.case {ctx X : Ctx Sig} {next : Supply} (h : TakersCoverIn X) :
    AddsTakersCover ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsTakersCover.nil {ctx : Ctx Sig} : AddsTakersCover ctx [] := nofun

theorem AddsTakersCover.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsTakersCover ctx A) (hB : AddsTakersCover ctx B) : AddsTakersCover ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every node of every case covers its rule's parameters.** -/
def CasesTakersCover (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, TakersCoverIn c.2

theorem AddsTakersCover.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsTakersCover ctx cases) (hctx : TakersCoverIn ctx) : CasesTakersCover cases :=
  fun c hc => by
    obtain ⟨X, hX, hX'⟩ := h c hc
    rw [hX]
    exact takersCoverIn_append.mpr ⟨hX', hctx⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_takersCover [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsTakersCover ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, takersCoverIn_withExploit (takersCoverIn_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_takersCover (n : Node Sig) (A : GActionPattern Sig) :
    AddsTakersCover ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_takersCover [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsTakersCover ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, takersCoverIn_cons.mpr ⟨trivial,
      takersCoverIn_withExploit (takersCoverIn_unifiedRuleBody _ _ _ _) _⟩⟩

theorem solvePremiseBranches_takersCover [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsTakersCover ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, takersCoverIn_cons.mpr ⟨trivial,
      takersCoverIn_withExploit (takersCoverIn_unifiedRuleBody _ _ _ _) _⟩⟩

theorem producerCases_takersCover [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrec : StepRecordingSources refs)
    {F : GFactPattern Sig} (hF : F.wellFormed = true) (slot : TimeMetaId) :
    AddsTakersCover ctx (producerCases registry refs next ctx F slot) := by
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
      exact ⟨_, rfl, takersCoverIn_checked (built_covers_of_recordsSteps hr hF) _ _⟩
    · exact producerBranches_takersCover registry refs F slot
  · exact producerBranches_takersCover registry refs F slot

theorem freshUnique_takersCover [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem splitEq_takersCover {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsTakersCover ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, takersCoverIn_cons.mpr ⟨trivial,
        takersCoverIn_filterMap fun _ _ _ hd => takerCovers_of_isNode (copyWith_isNode hd)⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_takersCover [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem splitAtoms_takersCover {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [takersCoverIn_append]
    refine ⟨⟨by simp, takersCoverIn_filterMap fun _ _ _ hd => takerCovers_of_isNode
        (copyAssigned_isNode hd)⟩,
      takersCoverIn_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_takersCover {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsTakersCover.nil | exact AddsTakersCover.case (by simp)

theorem openExistsMsg_takersCover {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsTakersCover ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsTakersCover.case (by
    simp only [takersCoverIn_cons, takerCovers_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_takersCover [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem kuFact_takersCover [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem producer_takersCover [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) (hwf : WellFormed ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · rename_i slot hslot
    cases h
    exact producerCases_takersCover registry refs hrec
      (hwf.expand _ (factInState_of_consumedSlot? hslot)) _
  · cases h

theorem producerAt_takersCover [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrec : StepRecordingSources refs)
    (hwf : WellFormed ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · rename_i hm
    cases h
    exact producerCases_takersCover registry refs hrec
      (hwf.expand _ (List.contains_iff_mem.mp hm)) _
  · cases h

theorem openExistsAction_takersCover {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsTakersCover ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem decomposeFormula_takersCover {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsTakersCover ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsTakersCover.case (by simp)
  · exact AddsTakersCover.append (AddsTakersCover.case (by simp))
      (AddsTakersCover.case (by simp))

theorem rewriteObserved_takersCover {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem rewriteFact_takersCover {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem decomposeTermEq_takersCover {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem openExistsFormula_takersCover {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsTakersCover ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem chainUnique_takersCover [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem nodeEq_takersCover {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsTakersCover ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsTakersCover.case (by simp)
  · exact AddsTakersCover.nil

theorem solvePremise_takersCover [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsTakersCover.case (takersCoverIn_append.mpr ⟨takersCoverIn_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_takersCover registry _ _ _

theorem edgeUnique_takersCover {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsTakersCover ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsTakersCover.nil | exact AddsTakersCover.case (by simp)

theorem solveAction_takersCover [RegistryEvidence registry] {s : TimeMetaId}
    {A : GActionPattern Sig} (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_takersCover registry _ _
  · exact actionOriginBranches_takersCover registry _ _

theorem splitNotBefore_takersCover {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsTakersCover.append (AddsTakersCover.case (by simp)) (AddsTakersCover.case (by simp))
  · cases h

theorem chainStep_takersCover [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsTakersCover.append ?_ ?_
  · split
    · exact AddsTakersCover.case (by simp)
    · exact AddsTakersCover.nil
  · intro c hc
    obtain ⟨lr, -, hc⟩ := List.mem_flatMap.mp hc
    split at hc
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hc
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, takersCoverIn_cons.mpr ⟨trivial, takersCoverIn_append.mpr
            ⟨takersCoverIn_append.mpr ⟨takersCoverIn_withExploit (takersCoverIn_stepRecord _ _ _) _,
              takersCoverIn_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hc

theorem irreducibleEq_takersCover {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by simp)

theorem kuImplicit_takersCover {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (takersCoverIn_kuImplicitAdded _ _ _ _)

theorem kuUnion_takersCover {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (takersCoverIn_kuImplicitAdded _ _ _ _)

theorem kuUnique_takersCover {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsTakersCover.case (by simp)
  · cases h

theorem kdUnique_takersCover {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsTakersCover.case (by simp)
  · cases h

theorem kdBeforeKu_takersCover {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsTakersCover ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsTakersCover.case (by
    first
    | exact takersCoverIn_coerceAtSlot _ _ _
    | exact takersCoverIn_cons.mpr ⟨by simp, takersCoverIn_coerceAtSlot _ _ _⟩)

theorem substitute_takersCover {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : TakersCoverIn ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesTakersCover cases := by
  have hY := hctx.map fun _ => takerCovers_substitute registry.theory x t
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hY
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact takersCoverIn_append.mpr ⟨by simp, hY⟩

theorem solveFor_takersCover {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : TakersCoverIn ctx)
    (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesTakersCover cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact takersCoverIn_append.mpr ⟨by simp, hctx.filter _⟩
  · cases h

theorem normalize_takersCover {p q : Sig.GTermPattern} (hctx : TakersCoverIn ctx)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesTakersCover cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact hctx.map fun _ => takerCovers_replaceP p q
  · cases h

/-- **A case of a source table keeps the invariant**, whatever the table: the case renames the
constraints of a leaf of the table into the using context, which rebuilds each of its nodes as the
node of an instance of its rule (`takerCovers_rename`). -/
theorem tableSolveActionCases?_takersCover [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsTakersCover ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, -, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · cases hu
      intro c hc
      obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl, (takersCoverIn_map.mpr fun c _ => takerCovers_rename _ _ c).filter _⟩
    · cases hu
  · cases h

end Checkers

/-! ## Every reduction keeps the invariant -/

/-- **Every node of a case of a reduction covers its rule's parameters**, from a well-formed
context whose nodes do, over a carrier without a table of variants, with sources that record
their steps. -/
theorem checkReductionFrom_takersCover (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : TakersCoverIn ctx) (hwf : WellFormed ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesTakersCover cases := by
  cases r with
  | producer F => exact (producer_takersCover registry refs hrec hwf h).cases hctx
  | producerAt F slot => exact (producerAt_takersCover registry refs hrec hwf h).cases hctx
  | substitute x t => exact substitute_takersCover registry hctx h
  | solveFor l r x t => exact solveFor_takersCover registry hctx h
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
  | normalize p q => exact normalize_takersCover registry hctx h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_takersCover registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_takersCover h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_takersCover h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_takersCover h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_takersCover h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_takersCover registry h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_takersCover h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_takersCover registry h).cases hctx
  | splitEq a b => exact (splitEq_takersCover h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_takersCover registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_takersCover registry h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_takersCover registry h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_takersCover h).cases hctx
  | kuLog t s => exact (kuLog_takersCover registry h).cases hctx
  | kuFact t j => exact (kuFact_takersCover registry h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_takersCover h).cases hctx
  | nodeEq s t => exact (nodeEq_takersCover h).cases hctx
  | solvePremise t l => exact (solvePremise_takersCover registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_takersCover h).cases hctx
  | solveAction s A => exact (solveAction_takersCover registry h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_takersCover registry h).cases hctx
  | chainStep s k t l => exact (chainStep_takersCover registry h).cases hctx

/-- **Every node of a case of a reduction over the traces the criteria keep covers its rule's
parameters**, with the conditions of `checkReductionFrom_takersCover`, whatever the source
table. -/
theorem checkReductionFromR_takersCover (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) (D : CriteriaData Sig) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hctx : TakersCoverIn ctx)
    (hwf : WellFormed ctx)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesTakersCover cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_takersCover registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_takersCover registry hi).cases hctx
  | kuUnique t i j => exact (kuUnique_takersCover registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_takersCover registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_takersCover registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_takersCover registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_takersCover registry hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_takersCover registry hv refs hrec hctx hwf h

/-! ## The contexts the checker reaches -/

/-- **Every constraint of a context the checker reaches is no node, or a node that covers its
rule's parameters** (`TakersCoverIn`, the form the induction carries), with the conditions of
`Reached.takersCover`. -/
theorem Reached.takersCoverIn {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hrec : StepRecordingSources refs)
    (hseed : TakersCoverIn ctx₀) (hD : GraphTable D table)
    (hwf : ∀ ctx, Reached registry refs D ctx₀ ctx → WellFormed ctx)
    (h : Reached registry refs D ctx₀ ctx) : TakersCoverIn ctx := by
  induction h with
  | seed => exact hseed
  | step hr _ _ _ _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_takersCover registry hv refs hrec (D.withTable table) ih
        (hwf _ hr) hcs _ hc

/-- **Every node of a context the checker reaches covers its rule's parameters**, from a seed
whose nodes do, over a carrier without a table of variants, with sources that record their steps
(`StepRecordingSources`), whatever the source table, where every context the checker reaches is
well formed (`Reached.wellFormed`).  Every case of a checked reduction keeps it
(`checkReductionFromR_takersCover`): every node a reduction adds is the node of an instance of its
rule, a node of `fr` or `isend` at its one parameter, or the step a source case records to build
its `KU(f(args))`, a node of `ku_f` at `args`, which a well-formed query gives `f`'s arity; a
substitution and a rewriting keep the length of a node's instance, and a renaming rebuilds the
node as the node of an instance. -/
theorem Reached.takersCover {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hv : registry.theory.variants = []) (hrec : StepRecordingSources refs)
    (hseed : TakersCoverIn ctx₀) (hD : GraphTable D table)
    (hwf : ∀ ctx, Reached registry refs D ctx₀ ctx → WellFormed ctx)
    (h : Reached registry refs D ctx₀ ctx) : TakersCover ctx :=
  (h.takersCoverIn hv hrec hseed hD hwf).takersCover

end Tamalean.Core.Refutation.Search
