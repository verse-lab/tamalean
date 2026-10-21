import Tamalean.Core.Search.Invariant.NoDestructor

/-!
# Every chain of a context the checker reaches starts at a step that concludes a `KD`

Two reductions add a chain between two positions (`Constraint.chain`), each with the node of the
step it starts at: the case of `solvePremise` on a `KD` premise, a node of `irecv` and the chain
from its conclusion (`kdPremiseBranch`), and a case of `chainStep` that unfolds a chain, a node
of a deconstruction rule (`GProtocolRule.isDeconstruction`) and the chain from its conclusion
(`chainStepAtBranches`).  No other reduction and no source case adds a chain, a substitution and
a rewriting keep a chain and a node's rule, and a renaming renames both slots alike.  So every
chain of a context the checker reaches starts at the slot of a node of `irecv` or of a
deconstruction rule (`Reached.chainStarts`), where the seed has no chain and the source table's
leaves keep it (`TableChainStarts`).

At a solved leaf this is what places a chain that was unfolded on the built trace: the step at
the start of the chain from the unfolding's step is a deconstruction step, and the unfolding's
edge goes into its `KD` premise, the one `Witness.deconKdAt?` reads.

The proof has the shape of the one for the steps a context records loosely (`NoRule.lean`): one
syntactic lemma per checker.  A case is the context with constraints in front that have no chain
(`AddsNoChain`), or whose chains start at nodes among them (`AddsStarted`: the two reductions
above); or the context with a definition substituted or a term rewritten (`substitute`,
`normalize`); or a case of the source table.  The reductions without a case in the scope
(`solveFor`, `defVariants`, `sortVariants`, `variants`) are left out by it.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is a chain between two positions. -/
def Constraint.isChain : Constraint Sig → Bool
  | .chain _ _ _ _ => true
  | _ => false

@[simp] theorem Constraint.isChain_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isChain = false := rfl

@[simp] theorem Constraint.isChain_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isChain = false := rfl

@[simp] theorem Constraint.isChain_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isChain = false := rfl

@[simp] theorem Constraint.isChain_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isChain = false := rfl

@[simp] theorem Constraint.isChain_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isChain = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isChain_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx s t : Constraint Sig).isChain = false := by
  unfold Constraint.neIdx
  split <;> rfl

@[simp] theorem Constraint.isChain_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isChain = false := rfl

@[simp] theorem Constraint.isChain_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isChain = false := rfl

@[simp] theorem Constraint.isChain_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isChain = false := rfl

@[simp] theorem Constraint.isChain_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isChain = false := rfl

@[simp] theorem Constraint.isChain_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isChain = false := rfl

@[simp] theorem Constraint.isChain_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).isChain = false := rfl

@[simp] theorem Constraint.isChain_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isChain = false := rfl

@[simp] theorem Constraint.isChain_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isChain = false := rfl

@[simp] theorem Constraint.isChain_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).isChain = false := rfl

@[simp] theorem Constraint.isChain_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).isChain = true := rfl

@[simp] theorem Constraint.isChain_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isChain = false := rfl

@[simp] theorem Constraint.isChain_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isChain = false := rfl

/-- Substituting a definition makes no other constraint a chain. -/
theorem Constraint.substitute_eq_chain {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {s : TimeMetaId} {k : Nat} {u : TimeMetaId}
    {l : Nat} (h : c.substitute T x t = .chain s k u l) : c = .chain s k u l := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq] at h
  · exact h ▸ rfl
  · split at h <;> cases h
  · split at h <;> cases h

/-- Rewriting a term makes no other constraint a chain. -/
theorem Constraint.replaceP_eq_chain {p q : Sig.GTermPattern} {c : Constraint Sig}
    {s : TimeMetaId} {k : Nat} {u : TimeMetaId} {l : Nat}
    (h : c.replaceP p q = .chain s k u l) : c = .chain s k u l := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | chain s' k' u' l' => simpa [Constraint.replaceP] using h
  | _ => simp [Constraint.replaceP] at h

/-- Renaming makes a chain of a chain, at the renamed slots, and no other constraint one. -/
theorem Constraint.rename_eq_chain {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {c : Constraint Sig} {s : TimeMetaId} {k : Nat}
    {u : TimeMetaId} {l : Nat} (h : c.rename σ ρ = .chain s k u l) :
    ∃ s₀ u₀, c = .chain s₀ k u₀ l ∧ ρ s₀ = s ∧ ρ u₀ = u := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.chain.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts whose chains start at the steps that conclude a `KD` -/

/-- **A rule a chain starts at**: `irecv`, or a deconstruction rule. -/
def ChainStartRule (lr : GLawfulProtocolRule Sig) : Prop :=
  lr = AttackerRules.irecv Sig ∨ lr.rule.isDeconstruction = true

/-- **Every chain of `X` starts at a node of `C`** of a rule a chain starts at. -/
def ChainsStartIn (C X : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.chain s k t l ∈ X → ∃ n, Constraint.node s n ∈ C ∧ ChainStartRule n.rule

/-- **Every chain starts at the slot of a node of `irecv` or of a deconstruction rule.** -/
def ChainStarts (ctx : Ctx Sig) : Prop := ChainsStartIn ctx ctx

theorem ChainsStartIn.mono {C C' X : Ctx Sig} (h : ChainsStartIn C X) (hC : C ⊆ C') :
    ChainsStartIn C' X := fun s k t l hc => by
  obtain ⟨n, hn, hr⟩ := h s k t l hc
  exact ⟨n, hC hn, hr⟩

/-- **No constraint of `X` is a chain.** -/
def NoChain (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isChain = false

theorem NoChain.not_mem {X : Ctx Sig} (h : NoChain X) (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : Constraint.chain s k t l ∉ X := fun hm => by
  have := h _ hm
  simp at this

theorem NoChain.chainsStartIn {C X : Ctx Sig} (h : NoChain X) : ChainsStartIn C X :=
  fun s k t l hc => absurd hc (h.not_mem s k t l)

/-- A context without constraints but formulas has no chain. -/
theorem noChain_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    NoChain ctx := fun c hc => by
  have := List.all_eq_true.mp h c hc
  cases c <;> simp_all [Constraint.isFormula]

/-- A seed without constraints but formulas keeps the invariant. -/
theorem chainStarts_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    ChainStarts ctx :=
  (noChain_of_formulasOnlyB h).chainsStartIn

@[simp] theorem noChain_nil : NoChain ([] : Ctx Sig) := nofun

@[simp] theorem noChain_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoChain (c :: X) ↔ c.isChain = false ∧ NoChain X :=
  List.forall_mem_cons

@[simp] theorem noChain_append {X Y : Ctx Sig} : NoChain (X ++ Y) ↔ NoChain X ∧ NoChain Y :=
  List.forall_mem_append

@[simp] theorem noChain_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NoChain (L.map f) ↔ ∀ a ∈ L, (f a).isChain = false :=
  List.forall_mem_map

theorem noChain_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isChain = false) : NoChain (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noChain_flatMap {α : Type} {f : α → Ctx Sig} {L : List α} (h : ∀ a ∈ L, NoChain (f a)) :
    NoChain (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem noChain_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : NoChain A) (hB : NoChain B) :
    NoChain (if c then A else B) := by
  split <;> assumption

/-! ## The constraints the reductions add -/

theorem noChain_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig) (off : Nat)
    (p : TimeMetaId) : NoChain (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem noChain_unifiedEquations (u : Unified Sig) (off : Nat) : NoChain (u.equations off) :=
  noChain_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem noChain_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : NoChain (unifiedRuleBody lr u off p) :=
  noChain_append.mpr ⟨noChain_matchedRuleBody _ _ _ _, noChain_unifiedEquations _ _⟩

theorem noChain_nodeBody (n : Node Sig) (p : TimeMetaId) : NoChain (nodeBody n p) := by
  simp [nodeBody]

theorem noChain_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    NoChain (exploitPremises registry n s base) := by
  refine noChain_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine noChain_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem noChain_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoChain body) (base : Nat) :
    NoChain (withExploit registry body base) := by
  unfold withExploit
  split
  · exact noChain_append.mpr ⟨h, noChain_exploitPremises _ _ _ _⟩
  · exact h

theorem noChain_stepRecord (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern)
    (d : TimeMetaId) : NoChain (stepRecord lr σ d) := by
  simp [stepRecord]

/-- The node of a step's record is among what `withExploit` adds with it. -/
theorem node_mem_withExploit_stepRecord (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (lr : GLawfulProtocolRule Sig) (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId)
    (base : Nat) :
    Constraint.node d (Node.ofSubst lr σ) ∈ withExploit registry (stepRecord lr σ d) base := by
  simp [withExploit, stepRecord]

theorem noChain_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NoChain (kuImplicitAdded c j k as)
  | _, [] => noChain_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, noChain_cons, Constraint.isChain_observed,
        Constraint.isChain_ltIdx, true_and]
      exact noChain_kuImplicitAdded c j (k + 1) as

theorem noChain_coerceAtSlot (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : NoChain (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem noChain_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), NoChain (FactSourceCase.materializeFrom q k Fs)
  | _, [] => noChain_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, noChain_cons, Constraint.isChain_factInState,
        Constraint.isChain_ltIdx, true_and]
      exact noChain_materializeFrom q (k + 1) Fs

theorem noChain_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NoChain (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => noChain_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, noChain_cons,
        Constraint.isChain_conclusionAt, Constraint.isChain_ltIdx, true_and]
      exact noChain_materializeConcluded q (k + 1) Fs

/-- **A source case adds no chain**: facts in a state, recorded conclusions, the node of the
step that builds its fact, equations and formulas. -/
theorem _root_.Tamalean.Core.FactSourceCase.noChain_added (sc : FactSourceCase Sig)
    (q : TimeMetaId) (k : Nat) : NoChain (sc.added q k) := by
  simp only [FactSourceCase.added, noChain_append, noChain_map, Constraint.isChain_eqTerm,
    implies_true, true_and]
  refine ⟨⟨noChain_materializeFrom _ _ _, noChain_materializeConcluded _ _ _⟩, ?_⟩
  cases sc.built with
  | none => exact noChain_nil
  | some n => simp [FactSourceCase.materializeBuilt, nodeBody]

/-- **A source case, as the checker adds it** (`FactSourceCase.checked`): its materialization
(`FactSourceCase.noChain_added`), and the exploitation of its building step's premises. -/
theorem _root_.Tamalean.Core.FactSourceCase.noChain_checked (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) :
    NoChain (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (FactSourceCase.noChain_added sc q k) fun s nd _ =>
    noChain_exploitPremises registry nd s _

/-! ## The chains the cases of a reduction add -/

/-- **Every case puts constraints in front of the context, none of them a chain**: the shape of
the cases of every reduction but `solvePremise` and `chainStep`, those that read a source table,
and those that substitute or rewrite the context. -/
def AddsNoChain (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoChain X

theorem AddsNoChain.case {ctx X : Ctx Sig} {next : Supply} (h : NoChain X) :
    AddsNoChain ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoChain.nil {ctx : Ctx Sig} : AddsNoChain ctx [] := nofun

theorem AddsNoChain.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoChain ctx A) (hB : AddsNoChain ctx B) : AddsNoChain ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case puts constraints in front of the context whose chains start at nodes among
them**: the shape of the cases of `solvePremise` and `chainStep`. -/
def AddsStarted (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ ChainsStartIn X X

theorem AddsNoChain.started {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoChain ctx cases) : AddsStarted ctx cases := fun c hc => by
  obtain ⟨X, hX, hn⟩ := h c hc
  exact ⟨X, hX, hn.chainsStartIn⟩

theorem AddsStarted.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsStarted ctx A) (hB : AddsStarted ctx B) : AddsStarted ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a context whose chains start at such nodes keeps it.** -/
def StartsKept (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ChainStarts ctx → ChainStarts c.2

theorem StartsKept.of_started {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsStarted ctx cases) : StartsKept ctx cases := by
  intro c hc hctx
  obtain ⟨X, hX, hs⟩ := h c hc
  rw [hX]
  intro s k t l hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (hs.mono fun _ h => List.mem_append_left _ h) s k t l hm
  · exact (hctx.mono fun _ h => List.mem_append_right _ h) s k t l hm

theorem StartsKept.of_adds {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoChain ctx cases) : StartsKept ctx cases :=
  .of_started h.started

/-- **A case that maps every constraint of the context, keeping a chain and a node's slot and
rule**, with constraints without chains in front, keeps the invariant: a substitution and a
rewriting. -/
theorem chainStarts_append_map {ctx X : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    (hchain : ∀ c s k t l, f c = .chain s k t l → c = .chain s k t l)
    (hnode : ∀ s n, ∃ n', f (.node s n) = .node s n' ∧ n'.rule = n.rule)
    (hX : NoChain X) (hctx : ChainStarts ctx) : ChainStarts (X ++ ctx.map f) := by
  intro s k t l hm
  rcases List.mem_append.mp hm with hm | hm
  · exact absurd hm (hX.not_mem s k t l)
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    rw [hchain c s k t l he] at hc
    obtain ⟨n, hn, hr⟩ := hctx s k t l hc
    obtain ⟨n', hn', hr'⟩ := hnode s n
    exact ⟨n', List.mem_append_right _ (List.mem_map.mpr ⟨_, hn, hn'⟩), hr' ▸ hr⟩

/-! ## Each reduction keeps the invariant -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_isChain {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.isChain = false := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_isChain {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.isChain = false := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_noChain [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsNoChain ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, noChain_withExploit _ (noChain_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_noChain (n : Node Sig) (A : GActionPattern Sig) :
    AddsNoChain ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_noChain [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoChain ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noChain_cons.mpr ⟨rfl, noChain_withExploit _ (noChain_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem solvePremiseBranches_noChain [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsNoChain ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noChain_cons.mpr ⟨rfl, noChain_withExploit _ (noChain_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem producerCases_noChain [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoChain ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, FactSourceCase.noChain_checked registry _ _ _⟩
    · exact producerBranches_noChain registry refs F slot
  · exact producerBranches_noChain registry refs F slot

theorem freshUnique_noChain [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsNoChain ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem splitEq_noChain {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNoChain ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, noChain_cons.mpr ⟨rfl, noChain_filterMap fun _ _ _ hd => copyWith_isChain hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_noChain [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoChain ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem splitAtoms_noChain {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNoChain ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [noChain_append]
    refine ⟨⟨by simp, noChain_filterMap fun _ _ _ hd => copyAssigned_isChain hd⟩,
      noChain_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_noChain {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoChain ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNoChain.nil | exact AddsNoChain.case (by simp)

theorem openExistsMsg_noChain {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoChain ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNoChain.case (by
    simp only [noChain_cons, Constraint.isChain_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_noChain [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNoChain ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem kuFact_noChain [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsNoChain ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem inLog_noChain [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNoChain ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem producer_noChain [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNoChain ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_noChain registry refs F _
  · cases h

theorem producerAt_noChain [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNoChain ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_noChain registry refs F _
  · cases h

theorem openExistsAction_noChain {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoChain ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem decomposeFormula_noChain {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoChain ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoChain.case (by simp)
  · exact AddsNoChain.append (AddsNoChain.case (by simp)) (AddsNoChain.case (by simp))

theorem rewriteObserved_noChain {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoChain ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem rewriteFact_noChain {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsNoChain ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem decomposeTermEq_noChain {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoChain ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem openExistsFormula_noChain {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoChain ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem chainUnique_noChain [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoChain ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem nodeEq_noChain {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoChain ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoChain.case (by simp)
  · exact AddsNoChain.nil

/-- **`solvePremise` adds a chain only with the node of `irecv` it starts at**
(`kdPremiseBranch`). -/
theorem solvePremise_started [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsStarted ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨_, rfl, fun s k u l' hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm ((noChain_stepRecord _ _ _).not_mem s k u l')
    · simp only [List.mem_singleton, Constraint.chain.injEq] at hm
      obtain ⟨rfl, -, -, -⟩ := hm
      exact ⟨Node.ofSubst (AttackerRules.irecv Sig) _, List.mem_append_left _ List.mem_cons_self,
        .inl rfl⟩
  · exact (solvePremiseBranches_noChain registry _ _ _).started

theorem edgeUnique_noChain {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsNoChain ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoChain.nil | exact AddsNoChain.case (by simp)

theorem solveAction_noChain [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNoChain ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_noChain registry _ _
  · exact actionOriginBranches_noChain registry _ _

theorem splitNotBefore_noChain {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNoChain ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoChain.append (AddsNoChain.case (by simp)) (AddsNoChain.case (by simp))
  · cases h

/-- **`chainStep` adds a chain only with the node of the deconstruction rule it starts at**
(`chainStepAtBranches`): the chain from the conclusion of the step it unfolds into. -/
theorem chainStep_started [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsStarted ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsStarted.append ?_ ?_
  · split
    · exact (AddsNoChain.case (by simp)).started
    · exact AddsNoChain.nil.started
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · rename_i hdec
      obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, fun s' k' u l' hm => ?_⟩
          rcases List.mem_cons.mp hm with hm | hm
          · cases hm
          rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · exact absurd hm
                ((noChain_withExploit _ (noChain_stepRecord _ _ _) _).not_mem _ _ _ _)
            · exact absurd hm ((noChain_unifiedEquations _ _).not_mem _ _ _ _)
          · simp only [List.mem_singleton, Constraint.chain.injEq] at hm
            obtain ⟨rfl, -, -, -⟩ := hm
            exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
              (node_mem_withExploit_stepRecord _ _ _ _ _))), .inr hdec⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_noChain {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoChain ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (by simp)

theorem substitute_startsKept {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) : StartsKept ctx cases := by
  have hm : ∀ {X : Ctx Sig}, NoChain X → ChainStarts ctx →
      ChainStarts (X ++ ctx.map (Constraint.substitute registry.theory x t)) :=
    chainStarts_append_map (fun _ _ _ _ _ he => Constraint.substitute_eq_chain he)
      (fun _ _ => ⟨_, rfl, rfl⟩)
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc hctx
    rw [List.mem_singleton.mp hc]
    exact hm noChain_nil hctx
  · intro c hc hctx
    rw [List.mem_singleton.mp hc]
    exact hm (by simp) hctx

theorem normalize_startsKept {p q : Sig.GTermPattern}
    (h : checkNormalizeReduction registry next ctx p q = some cases) : StartsKept ctx cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc hctx
    rw [List.mem_singleton.mp hc]
    exact chainStarts_append_map (X := []) (fun _ _ _ _ _ he => Constraint.replaceP_eq_chain he)
      (fun _ _ => ⟨_, rfl, rfl⟩) noChain_nil hctx
  · cases h

theorem kuImplicit_noChain {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoChain ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (noChain_kuImplicitAdded _ _ _ _)

theorem kuUnion_noChain {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoChain ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (noChain_kuImplicitAdded _ _ _ _)

theorem kuUnique_noChain {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoChain ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoChain.case (by simp)
  · cases h

theorem kdUnique_noChain {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoChain ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoChain.case (by simp)
  · cases h

theorem kdBeforeKu_noChain {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNoChain ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoChain.case (noChain_cons.mpr ⟨by simp, noChain_coerceAtSlot _ _ _ _⟩)

/-- **The leaves of a source table keep the invariant**, and the entries' goals have no
constraint but formulas, so that a case leaves out none of a leaf's nodes.  The empty table is
so. -/
def TableChainStarts (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.goal.formulasOnlyB = true ∧ ∀ leaf ∈ e.cases, ChainStarts leaf

theorem tableSolveActionCases?_startsKept [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableChainStarts table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    StartsKept ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · cases hu
      intro c hc hctx
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hgoal, hleaves⟩ := ht e he
      -- a renamed node is no formula, so no constraint of the renamed goal
      have hkeep : ∀ s₀ (n : Node Sig), Constraint.node s₀ n ∈ leaf →
          e.renameAt next u (.node s₀ n) ∈ (leaf.map (e.renameAt next u)).filter
            fun c => !(e.goal.map (e.renameAt next u)).contains c := fun s₀ n hn => by
        refine List.mem_filter.mpr ⟨List.mem_map_of_mem hn, ?_⟩
        have hno : (e.goal.map (e.renameAt next u)).contains
            (e.renameAt next u (.node s₀ n)) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          obtain ⟨g, hg, hge⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
          have hf := List.all_eq_true.mp hgoal g hg
          cases g with
          | formula φ => simp [SourceEntry.renameAt, Constraint.rename] at hge
          | _ => simp [Constraint.isFormula] at hf
        rw [hno]
        rfl
      simp only [SourceEntry.caseAt, Supply.case]
      intro s' k' t' l' hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨d, hd, hde⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
        simp only [SourceEntry.renameAt] at hde
        obtain ⟨s₀, t₀, rfl, rfl, rfl⟩ := Constraint.rename_eq_chain hde
        obtain ⟨n, hn, hr⟩ := hleaves leaf hleaf s₀ k' t₀ l' hd
        exact ⟨_, List.mem_append_left _ (hkeep s₀ n hn), hr⟩
      · exact (hctx.mono fun _ h => List.mem_append_right _ h) s' k' t' l' hm
    · cases hu
  · cases h

end Checkers

/-! ## Every reduction keeps the invariant -/

/-- **Every case of a reduction keeps the invariant**, over a carrier without a table of variants
and without a group. -/
theorem checkReductionFrom_startsKept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFrom registry refs next ctx r = some cases) : StartsKept ctx cases := by
  cases r with
  | producer F => exact .of_adds (producer_noChain registry refs h)
  | producerAt F slot => exact .of_adds (producerAt_noChain registry refs h)
  | substitute x t => exact substitute_startsKept registry h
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
  | normalize p q => exact normalize_startsKept registry h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact .of_adds (freshUnique_noChain registry h)
  | openExistsAction φ => exact .of_adds (openExistsAction_noChain h)
  | decomposeFormula φ => exact .of_adds (decomposeFormula_noChain h)
  | rewriteObserved A src dst => exact .of_adds (rewriteObserved_noChain h)
  | rewriteFact F src dst => exact .of_adds (rewriteFact_noChain h)
  | decomposeTermEq l r => exact .of_adds (decomposeTermEq_noChain registry h)
  | openExistsFormula φ => exact .of_adds (openExistsFormula_noChain h)
  | chainUnique A n chain off => exact .of_adds (chainUnique_noChain registry h)
  | splitEq a b => exact .of_adds (splitEq_noChain h)
  | consumerCollide n chain off => exact .of_adds (consumerCollide_noChain registry h)
  | splitAtoms l r => exact .of_adds (splitAtoms_noChain registry h)
  | instantiate φ σ ρ => exact .of_adds (instantiate_noChain registry h)
  | openExistsMsg φ => exact .of_adds (openExistsMsg_noChain h)
  | kuLog t s => exact .of_adds (kuLog_noChain registry h)
  | kuFact t j => exact .of_adds (kuFact_noChain registry h)
  | inLog t s => exact .of_adds (inLog_noChain registry h)
  | splitNotBefore i j => exact .of_adds (splitNotBefore_noChain h)
  | nodeEq s t => exact .of_adds (nodeEq_noChain h)
  | solvePremise t l => exact .of_started (solvePremise_started registry h)
  | edgeUnique e₁ e₂ => exact .of_adds (edgeUnique_noChain h)
  | solveAction s A => exact .of_adds (solveAction_noChain registry h)
  | irreducibleEq l r p q => exact .of_adds (irreducibleEq_noChain registry h)
  | chainStep s k t l => exact .of_started (chainStep_started registry h)

/-- **Every case of a reduction over the traces the criteria keep keeps the invariant**, with the
conditions of `checkReductionFrom_startsKept`, where the source table's leaves keep it. -/
theorem checkReductionFromR_startsKept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (ht : TableChainStarts D.table) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    StartsKept ctx cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact .of_adds (kuUnion_noChain registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact .of_adds (kuImplicit_noChain registry hi)
  | kuUnique t i j => exact .of_adds (kuUnique_noChain registry h)
  | kdUnique t i j => exact .of_adds (kdUnique_noChain registry h)
  | kdBeforeKu t i j => exact .of_adds (kdBeforeKu_noChain registry h)
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact .of_adds (solveAction_noChain registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact tableSolveActionCases?_startsKept registry ht hi
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_startsKept registry hv hg refs h

/-! ## The contexts the checker reaches -/

/-- **Every chain of a context the checker reaches starts at the slot of a node of `irecv` or of
a deconstruction rule** (`ChainStarts`), over a carrier without a table of variants and without
a group, where the seed's chains do and the source table's leaves keep it.  Every case of a
checked reduction keeps it (`checkReductionFromR_startsKept`). -/
theorem Reached.chainStarts {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (hseed : ChainStarts ctx₀) (ht : TableChainStarts D.table)
    (h : Reached registry refs D ctx₀ ctx) : ChainStarts ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ _ _ hcs hc ih =>
      exact checkReductionFromR_startsKept registry hv hg refs D ht hcs _ hc ih

end Tamalean.Core.Refutation.Search
