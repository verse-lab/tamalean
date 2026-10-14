import Tamalean.Core.Search.ReachableSound

/-!
# The steps a search leaf records loosely

A context records a step as a node (`Constraint.node`), or loosely: its rule at its slot
(`Constraint.ruleAt`), with no node there.  Every reduction that adds a step adds a node
(`matchedRuleBody`, `stepRecord`, `nodeBody`, `coerceAtSlot`); the one step a case records
loosely is the one a source case builds its fact with (`FactSourceCase.built`,
`FactSourceCase.materializeBuilt`), and a case that records the steps of its derivation
(`FactSourceCase.RecordsSteps`) has one only for a construction: the rule `ku_f` of a symbol.
So the steps the leaves of the search record loosely are constructions
(`SearchReachable.looseSteps`), where the seed's are, the sources record their steps
(`StepRecordingSources`), and the cases of the source table are leaves whose loose steps are
constructions (`TableLooseSteps`).

The proof is one syntactic lemma per checker (`RulesKept`): a case is the context with
constraints in front that record no step loosely, but a source case's building step; or the
context with a definition substituted or a term rewritten (`substitute`, `normalize`), which
keeps a step's rule as it is; or the context without an equation or a sort condition
(`solveFor`, `defVariants`, `sortVariants`); or a case of the source table, whose renaming keeps
a step's rule.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is a step's rule, as a context records it loosely (`ruleAt`). -/
def Constraint.isRuleAt : Constraint Sig → Bool
  | .ruleAt _ _ => true
  | _ => false

@[simp] theorem Constraint.isRuleAt_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isRuleAt = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isRuleAt_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isRuleAt = true := rfl

@[simp] theorem Constraint.isRuleAt_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_kdChain (a : Sig.GTermPattern) (c : TimeMetaId)
    (b : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.kdChain a c b s).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).isRuleAt = false := rfl

@[simp] theorem Constraint.isRuleAt_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isRuleAt = false := rfl

/-- A constraint that is no step's rule is a `ruleAt` of none. -/
theorem Constraint.ne_ruleAt_of_isRuleAt {c : Constraint Sig} (h : c.isRuleAt = false)
    (R : GLawfulProtocolRule Sig) (s : TimeMetaId) : c ≠ .ruleAt R s := by
  rintro rfl
  cases h

/-- Substituting a definition keeps a step's rule, and makes no other constraint one. -/
theorem Constraint.substitute_eq_ruleAt {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (h : c.substitute T x t = .ruleAt R s) : c = .ruleAt R s := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq] at h
  · exact h ▸ rfl
  · split at h <;> cases h

/-- Rewriting a term keeps a step's rule, and makes no other constraint one. -/
theorem Constraint.replaceP_eq_ruleAt {p q : Sig.GTermPattern} {c : Constraint Sig}
    {R : GLawfulProtocolRule Sig} {s : TimeMetaId} (h : c.replaceP p q = .ruleAt R s) :
    c = .ruleAt R s := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | ruleAt r u => simpa [Constraint.replaceP] using h
  | _ => simp [Constraint.replaceP] at h

/-- Renaming keeps a step's rule, at the renamed slot, and makes no other constraint one. -/
theorem Constraint.rename_eq_ruleAt {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {c : Constraint Sig} {R : GLawfulProtocolRule Sig}
    {s : TimeMetaId} (h : c.rename σ ρ = .ruleAt R s) : ∃ s₀, c = .ruleAt R s₀ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.ruleAt.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨_, rfl⟩

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Constraints that record no step loosely -/

/-- **No constraint of `X` is a step's rule** recorded loosely (`ruleAt`). -/
def NoRule (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isRuleAt = false

theorem NoRule.not_mem {X : Ctx Sig} (h : NoRule X) (R : GLawfulProtocolRule Sig)
    (s : TimeMetaId) : Constraint.ruleAt R s ∉ X := fun hm => by
  have := h _ hm
  simp at this

@[simp] theorem noRule_nil : NoRule ([] : Ctx Sig) := nofun

@[simp] theorem noRule_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoRule (c :: X) ↔ c.isRuleAt = false ∧ NoRule X :=
  List.forall_mem_cons

@[simp] theorem noRule_append {X Y : Ctx Sig} : NoRule (X ++ Y) ↔ NoRule X ∧ NoRule Y :=
  List.forall_mem_append

@[simp] theorem noRule_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NoRule (L.map f) ↔ ∀ a ∈ L, (f a).isRuleAt = false :=
  List.forall_mem_map

theorem noRule_filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NoRule X) :
    NoRule (X.filter p) :=
  fun c hc => h c (List.mem_of_mem_filter hc)

theorem noRule_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isRuleAt = false) : NoRule (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noRule_flatMap {α : Type} {f : α → Ctx Sig} {L : List α} (h : ∀ a ∈ L, NoRule (f a)) :
    NoRule (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem noRule_eraseDups {X : Ctx Sig} (h : NoRule X) : NoRule X.eraseDups :=
  fun c hc => h c (List.mem_eraseDups.mp hc)

theorem noRule_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : NoRule A) (hB : NoRule B) :
    NoRule (if c then A else B) := by
  split <;> assumption

/-! ## The constraints the reductions add -/

theorem noRule_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig) (off : Nat)
    (p : TimeMetaId) : NoRule (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem noRule_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : NoRule (unifiedRuleBody lr u off p) := by
  refine noRule_append.mpr ⟨noRule_matchedRuleBody _ _ _ _, noRule_filterMap fun e _ c hc => ?_⟩
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc; rfl

theorem noRule_nodeBody (n : Node Sig) (p : TimeMetaId) : NoRule (nodeBody n p) := by
  simp [nodeBody]

theorem noRule_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    NoRule (exploitPremises registry n s base) := by
  refine noRule_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine noRule_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem noRule_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoRule body) (base : Nat) :
    NoRule (withExploit registry body base) := by
  unfold withExploit
  split
  · exact noRule_append.mpr ⟨h, noRule_exploitPremises _ _ _ _⟩
  · exact h

theorem noRule_stepRecord (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (d : TimeMetaId) : NoRule (stepRecord lr σ d) := by
  simp [stepRecord]

theorem noRule_chainNode (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern) (prev d stop : TimeMetaId)
    (base : Nat) : NoRule (chainNode registry lr σ prev d stop base) := by
  unfold chainNode
  exact noRule_append.mpr ⟨by simp, noRule_withExploit _ (noRule_stepRecord _ _ _) _⟩

theorem noRule_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NoRule (kuImplicitAdded c j k as)
  | _, [] => noRule_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, noRule_cons, Constraint.isRuleAt_observed,
        Constraint.isRuleAt_ltIdx, true_and]
      exact noRule_kuImplicitAdded c j (k + 1) as

theorem noRule_coerceAtSlot (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : NoRule (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem noRule_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), NoRule (FactSourceCase.materializeFrom q k Fs)
  | _, [] => noRule_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, noRule_cons, Constraint.isRuleAt_factInState,
        Constraint.isRuleAt_ltIdx, true_and]
      exact noRule_materializeFrom q (k + 1) Fs

theorem noRule_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NoRule (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => noRule_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, noRule_cons,
        Constraint.isRuleAt_conclusionAt, Constraint.isRuleAt_ltIdx, true_and]
      exact noRule_materializeConcluded q (k + 1) Fs

/-! ## The rules the cases of a reduction record loosely -/

/-- **Every case puts constraints in front of the context, none of them a step's rule**: the
shape of the cases of every reduction but those that read a source refinement or a source
table, or that substitute, rewrite or drop a constraint of the context. -/
def AddsNoRule (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoRule X

theorem AddsNoRule.of_mem {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoRule X) : AddsNoRule ctx cases := h

/-- One case that puts constraints recording no step loosely in front of the context. -/
theorem AddsNoRule.case {ctx X : Ctx Sig} {next : Supply} (h : NoRule X) :
    AddsNoRule ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoRule.nil {ctx : Ctx Sig} : AddsNoRule ctx [] := nofun

theorem AddsNoRule.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoRule ctx A) (hB : AddsNoRule ctx B) : AddsNoRule ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every step a case records loosely is the context's, or a construction**: for every case,
each `ruleAt R s` of it is one of the context, or `R` is `ku_f` of a symbol `f`. -/
def RulesKept (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∀ R s, Constraint.ruleAt R s ∈ c.2 →
    Constraint.ruleAt R s ∈ ctx ∨ ∃ f, R = AttackerRules.kuApplyLawful Sig f

/-- **Every case keeps the context's steps recorded loosely and its observations**: each
`ruleAt R s` of a case is one of the context, or `R` is `ku_f` of a symbol and the case observes
an action at `s`; and each slot at which the context observes an action, the case observes one
at. -/
def Kept (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, (∀ R s, Constraint.ruleAt R s ∈ c.2 → Constraint.ruleAt R s ∈ ctx ∨
      (∃ f, R = AttackerRules.kuApplyLawful Sig f) ∧ ∃ A, Constraint.observed A s ∈ c.2) ∧
    ∀ A s, Constraint.observed A s ∈ ctx → ∃ A', Constraint.observed A' s ∈ c.2

theorem Kept.of_adds {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoRule ctx cases) : Kept ctx cases := by
  intro c hc
  obtain ⟨X, hX, hnr⟩ := h c hc
  refine ⟨fun R s hm => ?_, fun A s hm => ⟨A, ?_⟩⟩
  · rw [hX, List.mem_append] at hm
    exact .inl (hm.resolve_left (hnr.not_mem R s))
  · rw [hX]
    exact List.mem_append_right _ hm

theorem Kept.rulesKept {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)} (h : Kept ctx cases) :
    RulesKept ctx cases := fun c hc R s hm =>
  ((h c hc).1 R s hm).imp id (·.1)

theorem RulesKept.of_adds {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoRule ctx cases) : RulesKept ctx cases :=
  (Kept.of_adds h).rulesKept

/-- **The steps the context records loosely are constructions**: the rule of every `ruleAt` of
the context itself (a node's record is not in it) is `ku_f` of a symbol `f`. -/
def LooseSteps (ctx : Ctx Sig) : Prop :=
  ∀ R s, Constraint.ruleAt R s ∈ ctx → ∃ f, R = AttackerRules.kuApplyLawful Sig f

/-- A case of a reduction that keeps the context's rules, of a context whose loose steps are
constructions, has only constructions as loose steps. -/
theorem LooseSteps.of_rulesKept {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : LooseSteps ctx) (hk : RulesKept ctx cases) {c : Supply × Ctx Sig} (hc : c ∈ cases) :
    LooseSteps c.2 := fun R s hm =>
  (hk c hc R s hm).elim (h R s) id

/-- **The context observes an action at the slot of every step it records loosely**: the `KU` a
construction logs. -/
def LooseObserved (ctx : Ctx Sig) : Prop :=
  ∀ R s, Constraint.ruleAt R s ∈ ctx → ∃ A, Constraint.observed A s ∈ ctx

theorem LooseObserved.of_kept {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : LooseObserved ctx) (hk : Kept ctx cases) {c : Supply × Ctx Sig} (hc : c ∈ cases) :
    LooseObserved c.2 := fun R s hm =>
  ((hk c hc).1 R s hm).elim (fun h' => (h R s h').elim fun A hA => (hk c hc).2 A s hA) (·.2)

/-- The cases of a reduction that substitutes, rewrites or drops constraints of the context
other than steps' rules and observations, with constraints recording no step loosely in front,
keep its steps and its observations. -/
theorem Kept.of_sub {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : ∀ c ∈ cases, ∃ X Y, c.2 = X ++ Y ∧ NoRule X ∧
      (∀ R s, Constraint.ruleAt R s ∈ Y → Constraint.ruleAt R s ∈ ctx) ∧
      ∀ A s, Constraint.observed A s ∈ ctx → ∃ A', Constraint.observed A' s ∈ Y) :
    Kept ctx cases := by
  intro c hc
  obtain ⟨X, Y, hXY, hX, hY, hO⟩ := h c hc
  refine ⟨fun R s hm => ?_, fun A s hm => ?_⟩
  · rw [hXY, List.mem_append] at hm
    exact .inl (hY R s (hm.resolve_left (hX.not_mem R s)))
  · obtain ⟨A', hA'⟩ := hO A s hm
    exact ⟨A', hXY ▸ List.mem_append_right _ hA'⟩

theorem ruleAt_mem_filter {ctx : Ctx Sig} {p : Constraint Sig → Bool}
    {R : GLawfulProtocolRule Sig} {s : TimeMetaId} (h : Constraint.ruleAt R s ∈ ctx.filter p) :
    Constraint.ruleAt R s ∈ ctx :=
  List.mem_of_mem_filter h

/-- A filter that keeps every observation keeps the context's observations. -/
theorem observed_mem_filter {ctx : Ctx Sig} {p : Constraint Sig → Bool}
    (hp : ∀ A s, p (Constraint.observed A s) = true) {A : GActionPattern Sig} {s : TimeMetaId}
    (h : Constraint.observed A s ∈ ctx) : ∃ A', Constraint.observed A' s ∈ ctx.filter p :=
  ⟨A, List.mem_filter.mpr ⟨h, hp A s⟩⟩

/-- Substituting a definition makes an observation one at the same slot. -/
theorem Constraint.substitute_observed (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (A : GActionPattern Sig) (s : TimeMetaId) :
    ∃ A', (Constraint.observed A s).substitute T x t = Constraint.observed A' s := by
  simp only [Constraint.observed, Constraint.substitute, substFormula, definesAt,
    Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ## Each reduction keeps the context's rules -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_isRuleAt {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.isRuleAt = false := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_isRuleAt {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.isRuleAt = false := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_adds [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsNoRule ctx (actionOriginBranches registry next ctx A slot) :=
  AddsNoRule.of_mem fun c hc => by
    simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨lr, -, ap, -, hap⟩ := hc
    split at hap
    · cases hap
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
      exact ⟨_, rfl, noRule_withExploit _ (noRule_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_adds (n : Node Sig) (A : GActionPattern Sig) :
    AddsNoRule ctx (nodeActionBranches registry next ctx n A) :=
  AddsNoRule.of_mem fun c hc => by
    simp only [nodeActionBranches, List.mem_filterMap] at hc
    obtain ⟨a, -, ha⟩ := hc
    split at ha
    · cases ha
    · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨_, rfl, by simp⟩

theorem producerBranches_adds [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoRule ctx (producerBranches registry refs next ctx F slot) :=
  AddsNoRule.of_mem fun c hc => by
    simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨lr, -, fp, -, hfp⟩ := hc
    split at hfp
    · cases hfp
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
      exact ⟨_, rfl, noRule_cons.mpr ⟨rfl, noRule_withExploit _ (noRule_unifiedRuleBody _ _ _ _)
        _⟩⟩

theorem solvePremiseBranches_adds [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsNoRule ctx (solvePremiseBranches registry next ctx P t l) :=
  AddsNoRule.of_mem fun c hc => by
    simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
    split at hfp
    · cases hfp
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
      exact ⟨_, rfl, noRule_cons.mpr ⟨rfl, noRule_withExploit _ (noRule_unifiedRuleBody _ _ _ _)
        _⟩⟩

/-- **A source case adds no step loosely but its building step**, whose rule is the one its
`built` names. -/
theorem FactSourceCase.ruleAt_mem_added {sc : FactSourceCase Sig} {q : TimeMetaId} {k : Nat}
    {R : GLawfulProtocolRule Sig} {s : TimeMetaId} (h : Constraint.ruleAt R s ∈ sc.added q k) :
    ∃ t, (R, t) ∈ sc.built ∧ Constraint.observed (.KU t) s ∈ sc.added q k := by
  simp only [FactSourceCase.added, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp [Constraint.eqTerm] at h
  · exact absurd h ((noRule_materializeFrom _ _ _).not_mem R s)
  · exact absurd h ((noRule_materializeConcluded _ _ _).not_mem R s)
  · have hobs : ∀ t, Constraint.observed (.KU t) s ∈ FactSourceCase.materializeBuilt q
        (k + sc.ingredientFacts.length + sc.concluded.length) sc.built →
          Constraint.observed (.KU t) s ∈ sc.added q k := fun t ht => by
      simp only [FactSourceCase.added, List.mem_append]
      exact .inr ht
    revert h hobs
    generalize sc.built = b
    cases b with
    | none => simp [FactSourceCase.materializeBuilt]
    | some b =>
        obtain ⟨R', t⟩ := b
        simp only [FactSourceCase.materializeBuilt, List.mem_cons, Constraint.ruleAt.injEq,
          List.not_mem_nil, or_false]
        rintro (⟨rfl, rfl⟩ | h | h) hobs
        · exact ⟨t, rfl, hobs t (.inr (.inl rfl))⟩
        · simp [Constraint.observed] at h
        · simp [Constraint.ltIdx] at h

theorem producerCases_kept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) (F : GFactPattern Sig) (slot : TimeMetaId) :
    Kept ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      refine ⟨fun R s hm => ?_, fun A s hm => ⟨A, List.mem_append_right _ hm⟩⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨t, hb, hobs⟩ := FactSourceCase.ruleAt_mem_added hm
        have hR := (registry.resolveSources_recordsSteps hrec.recorded F refined hrefined) next
          ctx.sourceView cs hcs sc hsc
        exact .inr ⟨hR.built_construction _ hb, _, List.mem_append_left _ hobs⟩
      · exact .inl hm
    · exact Kept.of_adds (producerBranches_adds registry refs F slot)
  · exact Kept.of_adds (producerBranches_adds registry refs F slot)

theorem consumes_adds {A : GActionPattern Sig} {L : GFactPattern Sig} {off : Nat}
    (h : checkConsumesReduction registry next ctx A L off = some cases) : AddsNoRule ctx cases := by
  unfold checkConsumesReduction checkConsumesStateReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem freshUnique_adds [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsNoRule ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem actionOrigin_adds [RegistryEvidence registry] {A : GActionPattern Sig}
    (h : checkActionOriginReduction registry next ctx A = some cases) : AddsNoRule ctx cases := by
  unfold checkActionOriginReduction at h
  split at h
  · cases h
  · cases h
    exact actionOriginBranches_adds registry _ _

theorem actionOriginAt_adds [RegistryEvidence registry] {A : GActionPattern Sig} {slot : TimeMetaId}
    (h : checkActionOriginAtReduction registry next ctx A slot = some cases) :
    AddsNoRule ctx cases := by
  unfold checkActionOriginAtReduction at h
  split at h
  · cases h
    exact actionOriginBranches_adds registry _ _
  · cases h

theorem splitEq_adds {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNoRule ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine AddsNoRule.of_mem fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, noRule_cons.mpr ⟨rfl, noRule_filterMap fun _ _ _ hd => copyWith_isRuleAt hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_adds [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoRule ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem splitAtoms_adds {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : AddsNoRule ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine AddsNoRule.of_mem fun c hc => ?_
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [noRule_append]
    refine ⟨⟨by simp, noRule_filterMap fun _ _ _ hd => copyAssigned_isRuleAt hd⟩,
      noRule_flatMap fun _ _ => by simp⟩
  · cases h

theorem conclusionEq_adds {F G : GFactPattern Sig} {s t : TimeMetaId}
    (h : checkConclusionEqReduction next ctx F G s t = some cases) : AddsNoRule ctx cases := by
  unfold checkConclusionEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem instantiate_adds {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoRule ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNoRule.nil | exact AddsNoRule.case (by simp)

theorem openExistsMsg_adds {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoRule ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNoRule.case (by
    simp only [noRule_cons, Constraint.isRuleAt_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_adds [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNoRule ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem kuFact_adds [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsNoRule ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem inLog_adds [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNoRule ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem producer_kept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : Kept ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_kept registry refs hrec F _
  · cases h

theorem producerAt_kept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    Kept ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_kept registry refs hrec F _
  · cases h

theorem openExistsAction_adds {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoRule ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem decomposeFormula_adds {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoRule ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoRule.case (by simp)
  · exact AddsNoRule.append (AddsNoRule.case (by simp)) (AddsNoRule.case (by simp))

theorem stepActionEq_adds {A₁ A₂ : GActionPattern Sig}
    (h : checkStepActionEqReduction registry next ctx A₁ A₂ = some cases) :
    AddsNoRule ctx cases := by
  unfold checkStepActionEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem rewriteObserved_adds {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoRule ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem rewriteFact_adds {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsNoRule ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem decomposeTermEq_adds {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoRule ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem openExistsFormula_adds {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoRule ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem chainUnique_adds [RegistryEvidence registry] {A : GActionPattern Sig} {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoRule ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem instanceEq_adds {s t : TimeMetaId}
    (h : checkInstanceEqReduction registry next ctx s t = some cases) : AddsNoRule ctx cases := by
  unfold checkInstanceEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem nodeEq_adds {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoRule ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoRule.case (by simp)
  · exact AddsNoRule.nil

theorem solvePremise_adds [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNoRule ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoRule.case (noRule_append.mpr ⟨noRule_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_adds registry _ _ _

theorem edgeUnique_adds {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsNoRule ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoRule.nil | exact AddsNoRule.case (by simp)

theorem solveAction_adds [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : AddsNoRule ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_adds registry _ _
  · exact actionOriginBranches_adds registry _ _

theorem splitNotBefore_adds {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNoRule ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoRule.append (AddsNoRule.case (by simp)) (AddsNoRule.case (by simp))
  · cases h

theorem kdSource_adds [RegistryEvidence registry] {u : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKdSourceReduction registry next ctx u s = some cases) : AddsNoRule ctx cases := by
  unfold checkKdSourceReduction kdSourceBranch at h
  split at h
  · cases h
    exact AddsNoRule.case (noRule_append.mpr ⟨noRule_append.mpr ⟨noRule_stepRecord _ _ _,
      by simp⟩, by simp⟩)
  · cases h

theorem kdChainStep_adds [RegistryEvidence registry] {t : Sig.GTermPattern} {c : TimeMetaId}
    {u : Sig.GTermPattern}
    {s : TimeMetaId} (h : checkChainStepReduction registry next ctx t c u s = some cases) :
    AddsNoRule ctx cases := by
  unfold checkChainStepReduction at h
  split at h
  · cases h
    unfold chainStepBranches
    refine AddsNoRule.append ?_ ?_
    · split
      · exact AddsNoRule.case (by simp)
      · exact AddsNoRule.nil
    · refine AddsNoRule.of_mem fun c hc => ?_
      obtain ⟨lr, -, hlr⟩ := List.mem_filterMap.mp hc
      split at hlr
      · split at hlr
        · cases hlr
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hlr
          refine ⟨_, rfl, noRule_append.mpr ⟨noRule_append.mpr ⟨noRule_chainNode _ _ _ _ _ _ _,
            noRule_filterMap fun e _ d hd => ?_⟩, by simp⟩⟩
          dsimp only at hd
          split at hd
          · cases hd
          · cases hd; rfl
      · cases hlr
  · cases h

theorem chainStep_adds [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNoRule ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsNoRule.append ?_ ?_
  · split
    · exact AddsNoRule.case (by simp)
    · exact AddsNoRule.nil
  · refine AddsNoRule.of_mem fun c hc => ?_
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, noRule_cons.mpr ⟨rfl, noRule_append.mpr ⟨noRule_append.mpr
            ⟨noRule_withExploit _ (noRule_stepRecord _ _ _) _,
              noRule_filterMap fun e _ d hd => ?_⟩, by simp⟩⟩⟩
          dsimp only at hd
          split at hd
          · cases hd
          · cases hd; rfl
      · cases hP
    · cases hlr

theorem variants_adds {l r : Sig.GTermPattern}
    (h : checkVariantsReduction registry next ctx l r = some cases) : AddsNoRule ctx cases := by
  unfold checkVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine AddsNoRule.of_mem fun c hc => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨_, rfl, ?_⟩
  simp only [noRule_append]
  refine ⟨⟨⟨by simp, by simp⟩, by simp⟩, noRule_ite (by simp) (by simp)⟩

theorem irreducibleEq_adds {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoRule ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (by simp)

theorem substitute_kept {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) : Kept ctx cases := by
  have hY : ∀ R s, Constraint.ruleAt R s ∈ ctx.map (Constraint.substitute registry.theory x t) →
      Constraint.ruleAt R s ∈ ctx := fun R s hm => by
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    rwa [Constraint.substitute_eq_ruleAt he] at hc
  have hO : ∀ A s, Constraint.observed A s ∈ ctx → ∃ A', Constraint.observed A' s ∈
      ctx.map (Constraint.substitute registry.theory x t) := fun A s hm => by
    obtain ⟨A', hA'⟩ := Constraint.substitute_observed registry.theory x t A s
    exact ⟨A', hA' ▸ List.mem_map_of_mem hm⟩
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact Kept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨[], _, rfl, noRule_nil, hY, hO⟩
  · exact Kept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, _, rfl, by simp, hY, hO⟩

theorem solveFor_kept {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSolveForReduction registry next ctx l r x t = some cases) : Kept ctx cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    exact Kept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, _, rfl, by simp, fun _ _ => ruleAt_mem_filter,
        fun _ _ => observed_mem_filter fun _ _ => by simp [isEquationOf, Constraint.observed,
          Constraint.eqTerm]⟩
  · cases h

theorem defVariants_kept {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkDefVariantsReduction registry next ctx x t = some cases) : Kept ctx cases := by
  unfold checkDefVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine Kept.of_sub fun c hc => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨_, _, rfl, by simp, fun _ _ => ruleAt_mem_filter,
    fun _ _ => observed_mem_filter fun _ _ => by simp [isEquationOf, Constraint.observed,
      Constraint.eqTerm]⟩

theorem sortVariants_kept {c : GTermCondition Sig.toGTermSignature}
    (h : checkSortVariantsReduction registry next ctx c = some cases) : Kept ctx cases := by
  unfold checkSortVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine Kept.of_sub fun c hc => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨_, _, rfl, by simp, fun _ _ => ruleAt_mem_filter,
    fun _ _ => observed_mem_filter fun _ _ => by simp [Constraint.observed]⟩

theorem normalize_kept {p q : Sig.GTermPattern}
    (h : checkNormalizeReduction registry next ctx p q = some cases) : Kept ctx cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    exact Kept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      refine ⟨[], _, rfl, noRule_nil, fun R s hm => ?_, fun A s hm =>
        ⟨A.replaceP p q, List.mem_map.mpr ⟨_, hm, rfl⟩⟩⟩
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
      rwa [Constraint.replaceP_eq_ruleAt he] at hd
  · cases h

theorem kuImplicit_adds {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoRule ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (noRule_kuImplicitAdded _ _ _ _)

theorem kuUnion_adds {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoRule ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (noRule_kuImplicitAdded _ _ _ _)

theorem kuUnique_adds {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoRule ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoRule.case (by simp)
  · cases h

theorem kdUnique_adds {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoRule ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoRule.case (by simp)
  · cases h

theorem kdBeforeKu_adds {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNoRule ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoRule.case (noRule_cons.mpr ⟨by simp, noRule_coerceAtSlot _ _ _ _⟩)

/-- **The cases of a source table record only constructions loosely**: every leaf of the plan of
every entry, which a case renames into the using context, records only constructions loosely
(`LooseSteps`).  A table with no loose step in its leaves, the empty one say, is so. -/
def TableLooseSteps (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, LooseSteps leaf

theorem tableSolveActionCases?_rulesKept [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableLooseSteps table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    RulesKept ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · cases hu
      intro c hc R s' hm
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      simp only [SourceEntry.caseAt, Supply.case, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_of_mem_filter hm)
        simp only [SourceEntry.renameAt] at hde
        obtain ⟨s₀, rfl⟩ := Constraint.rename_eq_ruleAt hde
        exact .inr (ht e he leaf hleaf R s₀ hd)
      · exact .inl hm
    · cases hu
  · cases h

end Checkers

/-! ## Every reduction keeps the context's rules -/

/-- **Every case of a reduction keeps the steps the context records loosely and its
observations, and records loosely no step but a construction**, where the sources record exactly
the steps of their derivations. -/
theorem checkReductionFrom_kept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrec : StepRecordingSources refs) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFrom registry refs next ctx r = some cases) : Kept ctx cases := by
  cases r with
  | producer F => exact producer_kept registry refs hrec h
  | producerAt F slot => exact producerAt_kept registry refs hrec h
  | substitute x t => exact substitute_kept registry h
  | solveFor l r x t => exact solveFor_kept registry h
  | defVariants x t => exact defVariants_kept registry h
  | sortVariants c => exact sortVariants_kept registry h
  | normalize p q => exact normalize_kept registry h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ => cases h
  | consumes A L off => exact Kept.of_adds (consumes_adds registry h)
  | actionOrigin A => exact Kept.of_adds (actionOrigin_adds registry h)
  | freshUnique n => exact Kept.of_adds (freshUnique_adds registry h)
  | openExistsAction φ => exact Kept.of_adds (openExistsAction_adds h)
  | decomposeFormula φ => exact Kept.of_adds (decomposeFormula_adds h)
  | stepActionEq A₁ A₂ => exact Kept.of_adds (stepActionEq_adds registry h)
  | rewriteObserved A src dst => exact Kept.of_adds (rewriteObserved_adds h)
  | rewriteFact F src dst => exact Kept.of_adds (rewriteFact_adds h)
  | decomposeTermEq l r => exact Kept.of_adds (decomposeTermEq_adds registry h)
  | openExistsFormula φ => exact Kept.of_adds (openExistsFormula_adds h)
  | chainUnique A n chain off => exact Kept.of_adds (chainUnique_adds registry h)
  | actionOriginAt A slot => exact Kept.of_adds (actionOriginAt_adds registry h)
  | splitEq a b => exact Kept.of_adds (splitEq_adds h)
  | consumerCollide n chain off => exact Kept.of_adds (consumerCollide_adds registry h)
  | splitAtoms l r => exact Kept.of_adds (splitAtoms_adds registry h)
  | conclusionEq F G s t => exact Kept.of_adds (conclusionEq_adds h)
  | instantiate φ σ ρ => exact Kept.of_adds (instantiate_adds registry h)
  | openExistsMsg φ => exact Kept.of_adds (openExistsMsg_adds h)
  | kuLog t s => exact Kept.of_adds (kuLog_adds registry h)
  | kuFact t j => exact Kept.of_adds (kuFact_adds registry h)
  | inLog t s => exact Kept.of_adds (inLog_adds registry h)
  | instanceEq s t => exact Kept.of_adds (instanceEq_adds registry h)
  | splitNotBefore i j => exact Kept.of_adds (splitNotBefore_adds h)
  | kdSource u s => exact Kept.of_adds (kdSource_adds registry h)
  | kdChainStep t c u s => exact Kept.of_adds (kdChainStep_adds registry h)
  | nodeEq s t => exact Kept.of_adds (nodeEq_adds h)
  | solvePremise t l => exact Kept.of_adds (solvePremise_adds registry h)
  | edgeUnique e₁ e₂ => exact Kept.of_adds (edgeUnique_adds h)
  | solveAction s A => exact Kept.of_adds (solveAction_adds registry h)
  | variants l r => exact Kept.of_adds (variants_adds registry h)
  | irreducibleEq l r p q => exact Kept.of_adds (irreducibleEq_adds registry h)
  | chainStep s k t l => exact Kept.of_adds (chainStep_adds registry h)

/-- **Every case of a reduction over the traces the criteria keep records loosely only the
context's steps and constructions**, where the sources record exactly the steps of their
derivations and the source table's leaves record only constructions loosely; and **it keeps the
context's observations, and observes an action at every step it records loosely**, where the
criteria's data has no source table. -/
theorem checkReductionFromR_kept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (hrec : StepRecordingSources refs) (ht : TableLooseSteps D.table) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    RulesKept ctx cases ∧ (D.table = [] → Kept ctx cases) := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          have := Kept.of_adds (kuUnion_adds registry h)
          exact ⟨this.rulesKept, fun _ => this⟩
      | some x =>
          rw [hi] at h
          cases h
          have := Kept.of_adds (kuImplicit_adds registry hi)
          exact ⟨this.rulesKept, fun _ => this⟩
  | kuUnique t i j =>
      have := Kept.of_adds (kuUnique_adds registry h)
      exact ⟨this.rulesKept, fun _ => this⟩
  | kdUnique t i j =>
      have := Kept.of_adds (kdUnique_adds registry h)
      exact ⟨this.rulesKept, fun _ => this⟩
  | kdBeforeKu t i j =>
      have := Kept.of_adds (kdBeforeKu_adds registry h)
      exact ⟨this.rulesKept, fun _ => this⟩
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          have := Kept.of_adds (solveAction_adds registry h)
          exact ⟨this.rulesKept, fun _ => this⟩
      | some x =>
          rw [hi] at h
          cases h
          refine ⟨tableSolveActionCases?_rulesKept registry ht hi, fun hD => ?_⟩
          simp [hD, tableSolveActionCases?] at hi
  | _ =>
      simp only [checkReductionFromR] at h
      have := checkReductionFrom_kept registry refs hrec h
      exact ⟨this.rulesKept, fun _ => this⟩

/-! ## The leaves the search reaches -/

/-- **The steps the leaves of the search record loosely are constructions** (`LooseSteps`): the
rule of every `ruleAt` of a leaf, with no node, is `ku_f` of a symbol, where the seed's are, the
sources record exactly the steps of their derivations (`StepRecordingSources`), and the source
table's leaves record only constructions loosely.  And **the leaf observes an action at each of
them** (`LooseObserved`), the `KU` the construction logs, where the seed does and the criteria's
data has no source table.  Every move the search takes is checked (`mem_acceptedMoves_pruned`),
and every case of a checked reduction adds no step loosely but a source case's building step,
which is a construction and comes with its `KU` (`checkReductionFromR_kept`). -/
theorem SearchReachable.looseSteps {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (hseed : LooseSteps ctx₀) (hrec : StepRecordingSources refs) (ht : TableLooseSteps D.table)
    (hobs : D.table = [] → LooseObserved ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) :
    LooseSteps l.ctx ∧ (D.table = [] → LooseObserved l.ctx) := by
  induction hl with
  | root => exact ⟨hseed, hobs⟩
  | step _ _ hhead hk ih =>
      rename_i l r cases k c
      have hm := mem_acceptedMoves_pruned (List.mem_of_head? hhead)
      have hc := List.mem_of_getElem? hk
      rcases hm with hm | hm
      · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        have hc := List.mem_of_mem_filter hc
        have hk := checkReductionFromR_kept registry refs D hrec ht hcs
        exact ⟨ih.1.of_rulesKept hk.1 hc, fun hD => (ih.2 hD).of_kept (hk.2 hD) hc⟩
      · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        have hc := List.mem_of_mem_filter hc
        have hk := checkReductionFrom_kept registry refs hrec hcs
        exact ⟨ih.1.of_rulesKept hk.rulesKept hc, fun hD => (ih.2 hD).of_kept hk hc⟩

end Tamalean.Core.Refutation.Search
