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

/-- **Every step a case records loosely is the context's, or a construction**: for every case,
each `ruleAt R s` of it is one of the context, or `R` is `ku_f` of a symbol `f`. -/
def RulesKept (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∀ R s, Constraint.ruleAt R s ∈ c.2 →
    Constraint.ruleAt R s ∈ ctx ∨ ∃ f, R = AttackerRules.kuApplyLawful Sig f

/-- Cases that put constraints recording no step loosely in front of the context keep its
rules. -/
theorem RulesKept.of_mem {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoRule X) : RulesKept ctx cases := by
  intro c hc R s hm
  obtain ⟨X, hX, hnr⟩ := h c hc
  rw [hX, List.mem_append] at hm
  exact .inl (hm.resolve_left (hnr.not_mem R s))

/-- One case that puts constraints recording no step loosely in front of the context. -/
theorem RulesKept.case {ctx X : Ctx Sig} {next : Supply} (h : NoRule X) :
    RulesKept ctx [next.case X ctx] :=
  RulesKept.of_mem fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact ⟨X, rfl, h⟩

theorem RulesKept.nil {ctx : Ctx Sig} : RulesKept ctx [] := nofun

theorem RulesKept.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : RulesKept ctx A) (hB : RulesKept ctx B) : RulesKept ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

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


/-- Cases of the context with constraints that record no step loosely in front of a context
whose loose steps are the context's keep its rules: the context with a definition substituted, a
term rewritten, an equation or a sort condition dropped. -/
theorem RulesKept.of_sub {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : ∀ c ∈ cases, ∃ X Y, c.2 = X ++ Y ∧ NoRule X ∧
      ∀ R s, Constraint.ruleAt R s ∈ Y → Constraint.ruleAt R s ∈ ctx) :
    RulesKept ctx cases := by
  intro c hc R s hm
  obtain ⟨X, Y, hXY, hX, hY⟩ := h c hc
  rw [hXY, List.mem_append] at hm
  exact .inl (hY R s (hm.resolve_left (hX.not_mem R s)))

theorem ruleAt_mem_filter {ctx : Ctx Sig} {p : Constraint Sig → Bool}
    {R : GLawfulProtocolRule Sig} {s : TimeMetaId} (h : Constraint.ruleAt R s ∈ ctx.filter p) :
    Constraint.ruleAt R s ∈ ctx :=
  List.mem_of_mem_filter h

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

theorem actionOriginBranches_rulesKept [RegistryEvidence registry] (A : GActionPattern Sig) (slot : TimeMetaId) :
    RulesKept ctx (actionOriginBranches registry next ctx A slot) :=
  RulesKept.of_mem fun c hc => by
    simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨lr, -, ap, -, hap⟩ := hc
    split at hap
    · cases hap
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
      exact ⟨_, rfl, noRule_withExploit _ (noRule_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_rulesKept (n : Node Sig) (A : GActionPattern Sig) :
    RulesKept ctx (nodeActionBranches registry next ctx n A) :=
  RulesKept.of_mem fun c hc => by
    simp only [nodeActionBranches, List.mem_filterMap] at hc
    obtain ⟨a, -, ha⟩ := hc
    split at ha
    · cases ha
    · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨_, rfl, by simp⟩

theorem producerBranches_rulesKept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    RulesKept ctx (producerBranches registry refs next ctx F slot) :=
  RulesKept.of_mem fun c hc => by
    simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨lr, -, fp, -, hfp⟩ := hc
    split at hfp
    · cases hfp
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
      exact ⟨_, rfl, noRule_cons.mpr ⟨rfl, noRule_withExploit _ (noRule_unifiedRuleBody _ _ _ _)
        _⟩⟩

theorem solvePremiseBranches_rulesKept [RegistryEvidence registry] (P : GFactPattern Sig) (t : TimeMetaId) (l : Nat) :
    RulesKept ctx (solvePremiseBranches registry next ctx P t l) :=
  RulesKept.of_mem fun c hc => by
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
    ∃ t, (R, t) ∈ sc.built := by
  simp only [FactSourceCase.added, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp [Constraint.eqTerm] at h
  · exact absurd h ((noRule_materializeFrom _ _ _).not_mem R s)
  · exact absurd h ((noRule_materializeConcluded _ _ _).not_mem R s)
  · revert h
    generalize sc.built = b
    cases b with
    | none => simp [FactSourceCase.materializeBuilt]
    | some b =>
        obtain ⟨R', t⟩ := b
        simp only [FactSourceCase.materializeBuilt, List.mem_cons, Constraint.ruleAt.injEq,
          List.not_mem_nil, or_false]
        rintro (⟨rfl, -⟩ | h | h)
        · exact ⟨t, rfl⟩
        · simp [Constraint.observed] at h
        · simp [Constraint.ltIdx] at h

theorem producerCases_rulesKept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) (F : GFactPattern Sig) (slot : TimeMetaId) :
    RulesKept ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · rename_i refined hrefined
    split
    · rename_i cs hcs
      intro c hc R s hm
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, hsc, rfl⟩ := hc
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨t, hb⟩ := FactSourceCase.ruleAt_mem_added hm
        have hR := (registry.resolveSources_recordsSteps hrec.recorded F refined hrefined) next
          ctx.sourceView cs hcs sc hsc
        exact .inr (hR.built_construction _ hb)
      · exact .inl hm
    · exact producerBranches_rulesKept registry refs F slot
  · exact producerBranches_rulesKept registry refs F slot

theorem consumes_rulesKept {A : GActionPattern Sig} {L : GFactPattern Sig} {off : Nat}
    (h : checkConsumesReduction registry next ctx A L off = some cases) : RulesKept ctx cases := by
  unfold checkConsumesReduction checkConsumesStateReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem freshUnique_rulesKept [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : RulesKept ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem actionOrigin_rulesKept [RegistryEvidence registry] {A : GActionPattern Sig}
    (h : checkActionOriginReduction registry next ctx A = some cases) : RulesKept ctx cases := by
  unfold checkActionOriginReduction at h
  split at h
  · cases h
  · cases h
    exact actionOriginBranches_rulesKept registry _ _

theorem actionOriginAt_rulesKept [RegistryEvidence registry] {A : GActionPattern Sig} {slot : TimeMetaId}
    (h : checkActionOriginAtReduction registry next ctx A slot = some cases) :
    RulesKept ctx cases := by
  unfold checkActionOriginAtReduction at h
  split at h
  · cases h
    exact actionOriginBranches_rulesKept registry _ _
  · cases h

theorem splitEq_rulesKept {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : RulesKept ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    refine RulesKept.of_mem fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, noRule_cons.mpr ⟨rfl, noRule_filterMap fun _ _ _ hd => copyWith_isRuleAt hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_rulesKept [RegistryEvidence registry] {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    RulesKept ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem splitAtoms_rulesKept {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : RulesKept ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    refine RulesKept.of_mem fun c hc => ?_
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [noRule_append]
    refine ⟨⟨by simp, noRule_filterMap fun _ _ _ hd => copyAssigned_isRuleAt hd⟩,
      noRule_flatMap fun _ _ => by simp⟩
  · cases h

theorem conclusionEq_rulesKept {F G : GFactPattern Sig} {s t : TimeMetaId}
    (h : checkConclusionEqReduction next ctx F G s t = some cases) : RulesKept ctx cases := by
  unfold checkConclusionEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem instantiate_rulesKept {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    RulesKept ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact RulesKept.nil | exact RulesKept.case (by simp)

theorem openExistsMsg_rulesKept {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : RulesKept ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact RulesKept.case (by
    simp only [noRule_cons, Constraint.isRuleAt_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_rulesKept [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : RulesKept ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem kuFact_rulesKept [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : RulesKept ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem inLog_rulesKept [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : RulesKept ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem producer_rulesKept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : RulesKept ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_rulesKept registry refs hrec F _
  · cases h

theorem producerAt_rulesKept [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (hrec : StepRecordingSources refs) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    RulesKept ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_rulesKept registry refs hrec F _
  · cases h

theorem openExistsAction_rulesKept {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : RulesKept ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem decomposeFormula_rulesKept {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : RulesKept ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact RulesKept.case (by simp)
  · exact RulesKept.append (RulesKept.case (by simp)) (RulesKept.case (by simp))

theorem stepActionEq_rulesKept {A₁ A₂ : GActionPattern Sig}
    (h : checkStepActionEqReduction registry next ctx A₁ A₂ = some cases) :
    RulesKept ctx cases := by
  unfold checkStepActionEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem rewriteObserved_rulesKept {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    RulesKept ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem rewriteFact_rulesKept {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : RulesKept ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem decomposeTermEq_rulesKept {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    RulesKept ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem openExistsFormula_rulesKept {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : RulesKept ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem chainUnique_rulesKept [RegistryEvidence registry] {A : GActionPattern Sig} {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    RulesKept ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem instanceEq_rulesKept {s t : TimeMetaId}
    (h : checkInstanceEqReduction registry next ctx s t = some cases) : RulesKept ctx cases := by
  unfold checkInstanceEqReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem nodeEq_rulesKept {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : RulesKept ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact RulesKept.case (by simp)
  · exact RulesKept.nil

theorem solvePremise_rulesKept [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    RulesKept ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact RulesKept.case (noRule_append.mpr ⟨noRule_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_rulesKept registry _ _ _

theorem edgeUnique_rulesKept {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : RulesKept ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact RulesKept.nil | exact RulesKept.case (by simp)

theorem solveAction_rulesKept [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : RulesKept ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_rulesKept registry _ _
  · exact actionOriginBranches_rulesKept registry _ _

theorem splitNotBefore_rulesKept {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : RulesKept ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact RulesKept.append (RulesKept.case (by simp)) (RulesKept.case (by simp))
  · cases h

theorem kdSource_rulesKept [RegistryEvidence registry] {u : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKdSourceReduction registry next ctx u s = some cases) : RulesKept ctx cases := by
  unfold checkKdSourceReduction kdSourceBranch at h
  split at h
  · cases h
    exact RulesKept.case (noRule_append.mpr ⟨noRule_append.mpr ⟨noRule_stepRecord _ _ _,
      by simp⟩, by simp⟩)
  · cases h

theorem kdChainStep_rulesKept [RegistryEvidence registry] {t : Sig.GTermPattern} {c : TimeMetaId} {u : Sig.GTermPattern}
    {s : TimeMetaId} (h : checkChainStepReduction registry next ctx t c u s = some cases) :
    RulesKept ctx cases := by
  unfold checkChainStepReduction at h
  split at h
  · cases h
    unfold chainStepBranches
    refine RulesKept.append ?_ ?_
    · split
      · exact RulesKept.case (by simp)
      · exact RulesKept.nil
    · refine RulesKept.of_mem fun c hc => ?_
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

theorem chainStep_rulesKept [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    RulesKept ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine RulesKept.append ?_ ?_
  · split
    · exact RulesKept.case (by simp)
    · exact RulesKept.nil
  · refine RulesKept.of_mem fun c hc => ?_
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

theorem variants_rulesKept {l r : Sig.GTermPattern}
    (h : checkVariantsReduction registry next ctx l r = some cases) : RulesKept ctx cases := by
  unfold checkVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine RulesKept.of_mem fun c hc => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨_, rfl, ?_⟩
  simp only [noRule_append]
  refine ⟨⟨⟨by simp, by simp⟩, by simp⟩, noRule_ite (by simp) (by simp)⟩

theorem irreducibleEq_rulesKept {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    RulesKept ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (by simp)

theorem substitute_rulesKept {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) : RulesKept ctx cases := by
  have hY : ∀ R s, Constraint.ruleAt R s ∈ ctx.map (Constraint.substitute registry.theory x t) →
      Constraint.ruleAt R s ∈ ctx := fun R s hm => by
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
    rwa [Constraint.substitute_eq_ruleAt he] at hc
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact RulesKept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨[], _, rfl, noRule_nil, hY⟩
  · exact RulesKept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, _, rfl, by simp, hY⟩

theorem solveFor_rulesKept {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSolveForReduction registry next ctx l r x t = some cases) : RulesKept ctx cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    exact RulesKept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨_, _, rfl, by simp, fun _ _ => ruleAt_mem_filter⟩
  · cases h

theorem defVariants_rulesKept {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkDefVariantsReduction registry next ctx x t = some cases) : RulesKept ctx cases := by
  unfold checkDefVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine RulesKept.of_sub fun c hc => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨_, _, rfl, by simp, fun _ _ => ruleAt_mem_filter⟩

theorem sortVariants_rulesKept {c : GTermCondition Sig.toGTermSignature}
    (h : checkSortVariantsReduction registry next ctx c = some cases) : RulesKept ctx cases := by
  unfold checkSortVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  refine RulesKept.of_sub fun c hc => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  refine ⟨_, _, rfl, by simp, fun _ _ => ruleAt_mem_filter⟩

theorem normalize_rulesKept {p q : Sig.GTermPattern}
    (h : checkNormalizeReduction registry next ctx p q = some cases) : RulesKept ctx cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    exact RulesKept.of_sub fun c hc => by
      rw [List.mem_singleton.mp hc]
      refine ⟨[], _, rfl, noRule_nil, fun R s hm => ?_⟩
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hm
      rwa [Constraint.replaceP_eq_ruleAt he] at hd
  · cases h

theorem kuImplicit_rulesKept {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    RulesKept ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (noRule_kuImplicitAdded _ _ _ _)

theorem kuUnion_rulesKept {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    RulesKept ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact RulesKept.case (noRule_kuImplicitAdded _ _ _ _)

theorem kuUnique_rulesKept {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    RulesKept ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact RulesKept.case (by simp)
  · cases h

theorem kdUnique_rulesKept {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    RulesKept ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact RulesKept.case (by simp)
  · cases h

theorem kdBeforeKu_rulesKept {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    RulesKept ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact RulesKept.case (noRule_cons.mpr ⟨by simp, noRule_coerceAtSlot _ _ _ _⟩)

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

/-- **Every case of a reduction records loosely only the context's steps and constructions**,
where the sources record exactly the steps of their derivations. -/
theorem checkReductionFrom_rulesKept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrec : StepRecordingSources refs) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFrom registry refs next ctx r = some cases) : RulesKept ctx cases := by
  cases r with
  | producer F => exact producer_rulesKept registry refs hrec h
  | consumes A L off => exact consumes_rulesKept registry h
  | actionOrigin A => exact actionOrigin_rulesKept registry h
  | freshUnique n => exact freshUnique_rulesKept registry h
  | openExistsAction φ => exact openExistsAction_rulesKept h
  | decomposeFormula φ => exact decomposeFormula_rulesKept h
  | stepActionEq A₁ A₂ => exact stepActionEq_rulesKept registry h
  | rewriteObserved A src dst => exact rewriteObserved_rulesKept h
  | rewriteFact F src dst => exact rewriteFact_rulesKept h
  | decomposeTermEq l r => exact decomposeTermEq_rulesKept registry h
  | openExistsFormula φ => exact openExistsFormula_rulesKept h
  | chainUnique A n chain off => exact chainUnique_rulesKept registry h
  | actionOriginAt A slot => exact actionOriginAt_rulesKept registry h
  | splitEq a b => exact splitEq_rulesKept h
  | consumerCollide n chain off => exact consumerCollide_rulesKept registry h
  | splitAtoms l r => exact splitAtoms_rulesKept registry h
  | conclusionEq F G s t => exact conclusionEq_rulesKept h
  | instantiate φ σ ρ => exact instantiate_rulesKept registry h
  | openExistsMsg φ => exact openExistsMsg_rulesKept h
  | kuLog t s => exact kuLog_rulesKept registry h
  | kuFact t j => exact kuFact_rulesKept registry h
  | inLog t s => exact inLog_rulesKept registry h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ => cases h
  | producerAt F slot => exact producerAt_rulesKept registry refs hrec h
  | instanceEq s t => exact instanceEq_rulesKept registry h
  | splitNotBefore i j => exact splitNotBefore_rulesKept h
  | kdSource u s => exact kdSource_rulesKept registry h
  | kdChainStep t c u s => exact kdChainStep_rulesKept registry h
  | nodeEq s t => exact nodeEq_rulesKept h
  | solvePremise t l => exact solvePremise_rulesKept registry h
  | edgeUnique e₁ e₂ => exact edgeUnique_rulesKept h
  | solveAction s A => exact solveAction_rulesKept registry h
  | variants l r => exact variants_rulesKept registry h
  | irreducibleEq l r p q => exact irreducibleEq_rulesKept registry h
  | substitute x t => exact substitute_rulesKept registry h
  | solveFor l r x t => exact solveFor_rulesKept registry h
  | defVariants x t => exact defVariants_rulesKept registry h
  | sortVariants c => exact sortVariants_rulesKept registry h
  | normalize p q => exact normalize_rulesKept registry h
  | chainStep s k t l => exact chainStep_rulesKept registry h

/-- **Every case of a reduction over the traces the criteria keep records loosely only the
context's steps and constructions**, where the sources record exactly the steps of their
derivations and the source table's leaves record only constructions loosely. -/
theorem checkReductionFromR_rulesKept (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (hrec : StepRecordingSources refs) (ht : TableLooseSteps D.table) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (h : checkReductionFromR registry refs D next ctx r = some cases) : RulesKept ctx cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact kuUnion_rulesKept registry h
      | some x =>
          rw [hi] at h
          cases h
          exact kuImplicit_rulesKept registry hi
  | kuUnique t i j => exact kuUnique_rulesKept registry h
  | kdUnique t i j => exact kdUnique_rulesKept registry h
  | kdBeforeKu t i j => exact kdBeforeKu_rulesKept registry h
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact solveAction_rulesKept registry h
      | some x =>
          rw [hi] at h
          cases h
          exact tableSolveActionCases?_rulesKept registry ht hi
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_rulesKept registry refs hrec h

/-! ## The leaves the search reaches -/

/-- **The steps the leaves of the search record loosely are constructions** (`LooseSteps`): the
rule of every `ruleAt` of a leaf, with no node, is `ku_f` of a symbol, where the seed's are, the
sources record exactly the steps of their derivations (`StepRecordingSources`), and the source
table's leaves record only constructions loosely.  Every move the search takes is checked
(`mem_acceptedMoves_pruned`), and every case of a checked reduction adds no step loosely but a
source case's building step, which is a construction (`checkReductionFromR_rulesKept`). -/
theorem SearchReachable.looseSteps {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (hseed : LooseSteps ctx₀) (hrec : StepRecordingSources refs) (ht : TableLooseSteps D.table)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) : LooseSteps l.ctx := by
  induction hl with
  | root => exact hseed
  | step _ _ hhead hk ih =>
      rename_i l r cases k c
      have hm := mem_acceptedMoves_pruned (List.mem_of_head? hhead)
      have hc := List.mem_of_getElem? hk
      rcases hm with hm | hm
      · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact ih.of_rulesKept (checkReductionFromR_rulesKept registry refs D hrec ht hcs)
          (List.mem_of_mem_filter hc)
      · obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
        exact ih.of_rulesKept (checkReductionFrom_rulesKept registry refs hrec hcs)
          (List.mem_of_mem_filter hc)

end Tamalean.Core.Refutation.Search
