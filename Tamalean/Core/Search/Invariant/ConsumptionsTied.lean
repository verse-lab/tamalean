import Tamalean.Core.Search.Invariant.Unified

/-!
# Every premise a context records loosely is a premise of a node at its slot

A conjunct of the invariant of reached contexts (`ConsumptionsTied`): every premise of a step that
a context records loosely, as `premiseAt` or as `frPremise` (the checker's consumption
constraints), is a premise of a node that the context records at the same slot, as a fact that
every solution of the context's equations makes one with it (`FactsUnified`).

A node's own premises are read through the context's expansion (`Node.record`).  No reduction
adds a premise loosely but `splitEq` and `splitAtoms`, which restate the premises of the
expansion along the equations they add (`copyWith`, `copyAssigned`): a copy is a node's premise,
or an earlier copy, with metavariables replaced by ones the case equates with them, so every
solution of the case makes it one with the node's premise.  A substitution (`substitute`) and a
rewriting (`normalize`) change a copy and its node together, and a case of the source table
renames a leaf that has the conjunct.  It is stated over every solution of the equations, and
not after the context's definitions, for the reasons given in `Invariant/Unifiers.lean`.

The proof is one classification of every case of every reduction, by induction over `Reached`
(`Reached.consumptionsTied`):

* a case puts constraints in front of the context that record no premise loosely
  (`AddsNoConsumption`): every reduction but the four below; the old premises keep their nodes,
  and the solutions only become fewer;
* a case of `splitEq` or `splitAtoms` restates premises along the equations it adds
  (`splitEq_tied`, `splitAtoms_tied`);
* a substitution keeps the defining equation, so a solution of the case does not see the
  substitution (`substitute_tied`); a rewriting, in a context without destructors over a
  structural carrier, rewrites a term into one of the same value (`normalize_tied`);
* a case of the source table is a renamed leaf that keeps the conjunct (`TableTied`).

The solved check reads the conjunct at a leaf (`SolvedForm.notOfStepUnanswered_of_leafFailure`,
`InstanceProgress.lean`): at a leaf, a premise the leaf records loosely is, after its
definitions, a premise of the instance of a step of its slot's class.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The constraint records a premise of the step at its slot loosely**: `premiseAt`, or
`frPremise` for a fresh name the step takes.  These are the consumption constraints that
`splitEq` and `splitAtoms` restate (`copyWith`, `copyAssigned`). -/
def Constraint.isConsumption : Constraint Sig → Bool
  | .premiseAt _ _ | .frPremise _ _ => true
  | _ => false

@[simp] theorem Constraint.isConsumption_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isConsumption = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isConsumption_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.edge s k t l : Constraint Sig).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.chain s k t l : Constraint Sig).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isConsumption = false := rfl

@[simp] theorem Constraint.isConsumption_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isConsumption = true := rfl

@[simp] theorem Constraint.isConsumption_frPremise (t : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise t s).isConsumption = true := rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Constraints that record no premise loosely -/

/-- **No constraint of `X` records a premise loosely** (`Constraint.isConsumption`). -/
def NoConsumption (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isConsumption = false

theorem NoConsumption.not_premiseAt {X : Ctx Sig} (h : NoConsumption X) (F : GFactPattern Sig)
    (s : TimeMetaId) : Constraint.premiseAt F s ∉ X := fun hm => by
  have := h _ hm
  simp at this

theorem NoConsumption.not_frPremise {X : Ctx Sig} (h : NoConsumption X) (t : Sig.GTermPattern)
    (s : TimeMetaId) : Constraint.frPremise t s ∉ X := fun hm => by
  have := h _ hm
  simp at this

@[simp] theorem noConsumption_nil : NoConsumption ([] : Ctx Sig) := nofun

@[simp] theorem noConsumption_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoConsumption (c :: X) ↔ c.isConsumption = false ∧ NoConsumption X :=
  List.forall_mem_cons

@[simp] theorem noConsumption_append {X Y : Ctx Sig} :
    NoConsumption (X ++ Y) ↔ NoConsumption X ∧ NoConsumption Y :=
  List.forall_mem_append

@[simp] theorem noConsumption_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NoConsumption (L.map f) ↔ ∀ a ∈ L, (f a).isConsumption = false :=
  List.forall_mem_map

theorem noConsumption_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isConsumption = false) :
    NoConsumption (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noConsumption_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NoConsumption (f a)) : NoConsumption (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem noConsumption_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : NoConsumption A)
    (hB : NoConsumption B) : NoConsumption (if c then A else B) := by
  split <;> assumption

/-! ## The constraints the reductions add -/

theorem noConsumption_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : NoConsumption (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem noConsumption_unifiedEquations (u : Unified Sig) (off : Nat) :
    NoConsumption (u.equations off) :=
  noConsumption_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem noConsumption_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig)
    (off : Nat) (p : TimeMetaId) : NoConsumption (unifiedRuleBody lr u off p) :=
  noConsumption_append.mpr
    ⟨noConsumption_matchedRuleBody _ _ _ _, noConsumption_unifiedEquations _ _⟩

theorem noConsumption_nodeBody (n : Node Sig) (p : TimeMetaId) :
    NoConsumption (nodeBody n p) := by
  simp [nodeBody]

theorem noConsumption_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    NoConsumption (exploitPremises registry n s base) := by
  refine noConsumption_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine noConsumption_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem noConsumption_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoConsumption body) (base : Nat) :
    NoConsumption (withExploit registry body base) := by
  unfold withExploit
  split
  · exact noConsumption_append.mpr ⟨h, noConsumption_exploitPremises _ _ _ _⟩
  · exact h

theorem noConsumption_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) :
    NoConsumption (stepRecord lr σ d) := by
  simp [stepRecord]

theorem noConsumption_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NoConsumption (kuImplicitAdded c j k as)
  | _, [] => noConsumption_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, noConsumption_cons, Constraint.isConsumption_observed,
        Constraint.isConsumption_ltIdx, true_and]
      exact noConsumption_kuImplicitAdded c j (k + 1) as

theorem noConsumption_coerceAtSlot (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    NoConsumption (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem noConsumption_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NoConsumption (FactSourceCase.materializeFrom q k Fs)
  | _, [] => noConsumption_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, noConsumption_cons,
        Constraint.isConsumption_factInState, Constraint.isConsumption_ltIdx, true_and]
      exact noConsumption_materializeFrom q (k + 1) Fs

theorem noConsumption_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NoConsumption (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => noConsumption_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, noConsumption_cons,
        Constraint.isConsumption_conclusionAt, Constraint.isConsumption_ltIdx, true_and]
      exact noConsumption_materializeConcluded q (k + 1) Fs

/-- **A source case records no premise loosely**: the step that builds its fact is a node; the
rest of what it adds are facts in a state, recorded conclusions, orderings and equations. -/
theorem noConsumption_added (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) :
    NoConsumption (sc.added q k) := by
  simp only [FactSourceCase.added, noConsumption_append, noConsumption_map,
    Constraint.isConsumption_eqTerm, implies_true, true_and]
  refine ⟨⟨noConsumption_materializeFrom _ _ _, noConsumption_materializeConcluded _ _ _⟩, ?_⟩
  cases sc.built with
  | none => exact noConsumption_nil
  | some n => simp [FactSourceCase.materializeBuilt, nodeBody]

/-- **A source case, as the checker adds it** (`FactSourceCase.checked`): its materialization
(`noConsumption_added`), and the exploitation of its building step's premises. -/
theorem noConsumption_checked (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) :
    NoConsumption (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (noConsumption_added sc q k) fun s nd _ =>
    noConsumption_exploitPremises registry nd s _

/-! ## A premise of a node -/

/-- **`F` is a premise of a node of `C` at `#s`**: `C` records a node at `#s` that has a premise
that every solution of `C`'s equations makes one with `F` (`FactsUnified`). -/
def PremiseOfNode (C : Ctx Sig) (F : GFactPattern Sig) (s : TimeMetaId) : Prop :=
  ∃ n P, Constraint.node s n ∈ C ∧ P ∈ n.premises ∧ FactsUnified C F P

theorem PremiseOfNode.mono {C D : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (h : PremiseOfNode C F s) (hCD : ∀ c ∈ C, c ∈ D) : PremiseOfNode D F s := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  exact ⟨n, P, hCD _ hn, hP, hu.mono hCD⟩

/-- **The premises that `X` records loosely are premises of nodes of `C` at their slots**
(`PremiseOfNode`): each `premiseAt F s`, and each `frPremise t s` as the premise `Fr t`. -/
def ConsumptionsTiedIn (C X : Ctx Sig) : Prop :=
  (∀ F s, Constraint.premiseAt F s ∈ X → PremiseOfNode C F s) ∧
    ∀ t s, Constraint.frPremise t s ∈ X → PremiseOfNode C (.Fr t) s

/-- **Every premise the context records loosely is a premise of a node at its slot**, under every
solution of its equations (`ConsumptionsTiedIn`).  A conjunct of the invariant of reached contexts
(`Invariant.consumptionsTied`). -/
def ConsumptionsTied (ctx : Ctx Sig) : Prop := ConsumptionsTiedIn ctx ctx

theorem ConsumptionsTiedIn.mono {C D X : Ctx Sig} (h : ConsumptionsTiedIn C X)
    (hCD : ∀ c ∈ C, c ∈ D) : ConsumptionsTiedIn D X :=
  ⟨fun F s hm => (h.1 F s hm).mono hCD, fun t s hm => (h.2 t s hm).mono hCD⟩

theorem consumptionsTiedIn_append {C X Y : Ctx Sig} :
    ConsumptionsTiedIn C (X ++ Y) ↔ ConsumptionsTiedIn C X ∧ ConsumptionsTiedIn C Y :=
  ⟨fun h => ⟨⟨fun F s hm => h.1 F s (List.mem_append_left _ hm),
      fun t s hm => h.2 t s (List.mem_append_left _ hm)⟩,
    ⟨fun F s hm => h.1 F s (List.mem_append_right _ hm),
      fun t s hm => h.2 t s (List.mem_append_right _ hm)⟩⟩,
   fun ⟨hX, hY⟩ => ⟨fun F s hm => (List.mem_append.mp hm).elim (hX.1 F s) (hY.1 F s),
      fun t s hm => (List.mem_append.mp hm).elim (hX.2 t s) (hY.2 t s)⟩⟩

theorem consumptionsTiedIn_cons {C X : Ctx Sig} {c : Constraint Sig} :
    ConsumptionsTiedIn C (c :: X) ↔ ConsumptionsTiedIn C [c] ∧ ConsumptionsTiedIn C X :=
  consumptionsTiedIn_append (X := [c])

/-- A part that records no premise loosely keeps the conjunct in every context. -/
theorem NoConsumption.tiedIn {C X : Ctx Sig} (h : NoConsumption X) : ConsumptionsTiedIn C X :=
  ⟨fun F s hm => absurd hm (h.not_premiseAt F s), fun t s hm => absurd hm (h.not_frPremise t s)⟩

/-- **A case that puts `X` in front of a context that keeps the conjunct keeps it**, where the
premises `X` records loosely are premises of nodes in the case. -/
theorem ConsumptionsTiedIn.append_self {X ctx : Ctx Sig} (hX : ConsumptionsTiedIn (X ++ ctx) X)
    (hctx : ConsumptionsTied ctx) : ConsumptionsTied (X ++ ctx) :=
  consumptionsTiedIn_append.mpr ⟨hX, hctx.mono fun _ hc => List.mem_append_right _ hc⟩

/-! ## The premises of the expansion -/

/-- A premise in a node's record is one of the node's, at the node's slot. -/
theorem premiseAt_of_mem_record {n : Node Sig} {s s' : TimeMetaId} {F : GFactPattern Sig}
    (h : Constraint.premiseAt F s' ∈ n.record s) : s' = s ∧ F ∈ n.premises := by
  simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
    List.mem_map, false_or] at h
  rcases h with ⟨G, hG, hm⟩ | ⟨G, -, hm⟩
  · unfold Node.recordPremise at hm
    split at hm
    · simp at hm
    · simp only [List.mem_cons, reduceCtorEq, Constraint.premiseAt.injEq, List.not_mem_nil,
        or_false, false_or] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hG⟩
  · cases hm

/-- A fresh name a node's record consumes is a premise `Fr` of the node, at the node's slot. -/
theorem frPremise_of_mem_record {n : Node Sig} {s s' : TimeMetaId} {t : Sig.GTermPattern}
    (h : Constraint.frPremise t s' ∈ n.record s) : s' = s ∧ GFactPattern.Fr t ∈ n.premises := by
  simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
    List.mem_map, false_or] at h
  rcases h with ⟨G, hG, hm⟩ | ⟨G, -, hm⟩
  · unfold Node.recordPremise at hm
    split at hm
    · simp only [List.mem_cons, reduceCtorEq, Constraint.frPremise.injEq, List.not_mem_nil,
        or_false, false_or] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hG⟩
    · simp at hm
  · cases hm

/-- **A premise of the expansion is a premise of a node at its slot**: a node's own, or one the
context records loosely. -/
theorem ConsumptionsTied.premiseAt_expand {ctx : Ctx Sig} (h : ConsumptionsTied ctx)
    {F : GFactPattern Sig} {s : TimeMetaId} (hm : Constraint.premiseAt F s ∈ ctx.expand) :
    PremiseOfNode ctx F s := by
  rcases Ctx.mem_expand hm with hm | ⟨u, n, hn, hm⟩ | ⟨_, _, _, _, -, he⟩
  · exact h.1 F s hm
  · obtain ⟨rfl, hF⟩ := premiseAt_of_mem_record hm
    exact ⟨n, F, hn, hF, fun _ _ => rfl⟩
  · cases he

/-- **A fresh name the expansion consumes is a premise of a node at its slot.** -/
theorem ConsumptionsTied.frPremise_expand {ctx : Ctx Sig} (h : ConsumptionsTied ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId} (hm : Constraint.frPremise t s ∈ ctx.expand) :
    PremiseOfNode ctx (.Fr t) s := by
  rcases Ctx.mem_expand hm with hm | ⟨u, n, hn, hm⟩ | ⟨_, _, _, _, -, he⟩
  · exact h.2 t s hm
  · obtain ⟨rfl, hF⟩ := frPremise_of_mem_record hm
    exact ⟨n, _, hn, hF, fun _ _ => rfl⟩
  · cases he

/-! ## The premises of the cases -/

/-- **Every case puts constraints in front of the context that keep the conjunct in the case.** -/
def AddsTied (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ ConsumptionsTiedIn (X ++ ctx) X

/-- **Every case puts constraints in front of the context that record no premise loosely.** -/
def AddsNoConsumption (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoConsumption X

theorem AddsNoConsumption.tied {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoConsumption ctx cases) : AddsTied ctx cases := fun c hc => by
  obtain ⟨X, hX, hn⟩ := h c hc
  exact ⟨X, hX, hn.tiedIn⟩

theorem AddsNoConsumption.case {ctx X : Ctx Sig} {next : Supply} (h : NoConsumption X) :
    AddsNoConsumption ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoConsumption.nil {ctx : Ctx Sig} : AddsNoConsumption ctx [] := nofun

theorem AddsNoConsumption.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoConsumption ctx A) (hB : AddsNoConsumption ctx B) :
    AddsNoConsumption ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a reduction keeps the conjunct.** -/
def CasesTied (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ConsumptionsTied c.2

theorem AddsTied.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsTied ctx cases) (hctx : ConsumptionsTied ctx) : CasesTied cases := fun c hc => by
  obtain ⟨X, hX, hu⟩ := h c hc
  rw [hX]
  exact hu.append_self hctx

/-! ## Each reduction keeps the conjunct -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_noConsumption [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsNoConsumption ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, noConsumption_withExploit _ (noConsumption_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_noConsumption (n : Node Sig) (A : GActionPattern Sig) :
    AddsNoConsumption ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_noConsumption [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoConsumption ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noConsumption_cons.mpr ⟨rfl,
      noConsumption_withExploit _ (noConsumption_unifiedRuleBody _ _ _ _) _⟩⟩

theorem solvePremiseBranches_noConsumption [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsNoConsumption ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noConsumption_cons.mpr ⟨rfl,
      noConsumption_withExploit _ (noConsumption_unifiedRuleBody _ _ _ _) _⟩⟩

theorem producerCases_noConsumption [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoConsumption ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, noConsumption_checked registry _ _ _⟩
    · exact producerBranches_noConsumption registry refs F slot
  · exact producerBranches_noConsumption registry refs F slot

theorem freshUnique_noConsumption [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem consumerCollide_noConsumption [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem instantiate_noConsumption {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNoConsumption.nil | exact AddsNoConsumption.case (by simp)

theorem openExistsMsg_noConsumption {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoConsumption ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNoConsumption.case (by
    simp only [noConsumption_cons, Constraint.isConsumption_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_noConsumption [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem kuFact_noConsumption [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem inLog_noConsumption [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem producer_noConsumption [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_noConsumption registry refs F _
  · cases h

theorem producerAt_noConsumption [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_noConsumption registry refs F _
  · cases h

theorem openExistsAction_noConsumption {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoConsumption ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem decomposeFormula_noConsumption {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoConsumption ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoConsumption.case (by simp)
  · exact AddsNoConsumption.append (AddsNoConsumption.case (by simp))
      (AddsNoConsumption.case (by simp))

theorem rewriteObserved_noConsumption {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem rewriteFact_noConsumption {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem decomposeTermEq_noConsumption {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem openExistsFormula_noConsumption {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoConsumption ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem chainUnique_noConsumption [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem nodeEq_noConsumption {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoConsumption ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoConsumption.case (by simp)
  · exact AddsNoConsumption.nil

theorem solvePremise_noConsumption [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoConsumption.case
      (noConsumption_append.mpr ⟨noConsumption_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_noConsumption registry _ _ _

theorem edgeUnique_noConsumption {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoConsumption.nil | exact AddsNoConsumption.case (by simp)

theorem solveAction_noConsumption [RegistryEvidence registry] {s : TimeMetaId}
    {A : GActionPattern Sig} (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_noConsumption registry _ _
  · exact actionOriginBranches_noConsumption registry _ _

theorem splitNotBefore_noConsumption {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoConsumption.append (AddsNoConsumption.case (by simp))
      (AddsNoConsumption.case (by simp))
  · cases h

theorem chainStep_noConsumption [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsNoConsumption.append ?_ ?_
  · split
    · exact AddsNoConsumption.case (by simp)
    · exact AddsNoConsumption.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, noConsumption_cons.mpr ⟨rfl, noConsumption_append.mpr
            ⟨noConsumption_append.mpr ⟨noConsumption_withExploit _
              (noConsumption_stepRecord _ _ _) _, noConsumption_unifiedEquations _ _⟩,
              by simp⟩⟩⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_noConsumption {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (by simp)

theorem kuImplicit_noConsumption {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (noConsumption_kuImplicitAdded _ _ _ _)

theorem kuUnion_noConsumption {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (noConsumption_kuImplicitAdded _ _ _ _)

theorem kuUnique_noConsumption {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoConsumption.case (by simp)
  · cases h

theorem kdUnique_noConsumption {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoConsumption.case (by simp)
  · cases h

theorem kdBeforeKu_noConsumption {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNoConsumption ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoConsumption.case (noConsumption_cons.mpr
    ⟨by simp, noConsumption_coerceAtSlot _ _ _ _⟩)

/-! ### Restated premises -/

/-- **A valuation that gives `?a` and `?b` one value does not see `?a` replaced by `?b`.** -/
theorem eval_metaSubst1 {θ : Sig.TermValuation} {a b : TermMetaId} (h : θ a = θ b)
    (m : TermMetaId) : (metaSubst1 a b m : Sig.GTermPattern).eval θ = θ m := by
  unfold metaSubst1
  split
  · rename_i hm
    subst hm
    exact h.symm
  · rfl

/-- A fact substituted by what a valuation does not see has its value under it. -/
theorem _root_.Tamalean.Core.GFactPattern.eval_subst_of {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).eval θ = θ m) (F : GFactPattern Sig) :
    (F.subst ρ).eval θ = F.eval θ := by
  rw [GFactPattern.eval_subst, funext hρ]

/-- A copy of a consumption constraint is the constraint, its pattern substituted. -/
theorem copyWith_cases {a b : TermMetaId} {c d : Constraint Sig} (h : copyWith a b c = some d) :
    (∃ F s, c = .premiseAt F s ∧ d = .premiseAt (F.subst (metaSubst1 a b)) s) ∨
      ∃ t s, c = .frPremise t s ∧ d = .frPremise (t.subst (metaSubst1 a b)) s := by
  unfold copyWith at h
  split at h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inl ⟨_, _, rfl, rfl⟩
    · cases h
  · cases h

/-- A copy of a consumption constraint along an assignment is the constraint, its pattern
substituted by the representatives. -/
theorem copyAssigned_cases {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) :
    (∃ F s, c = .premiseAt F s ∧ d = .premiseAt (F.subst (assignSubst A)) s) ∨
      ∃ t s, c = .frPremise t s ∧ d = .frPremise (t.subst (assignSubst A)) s := by
  unfold copyAssigned at h
  split at h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inl ⟨_, _, rfl, rfl⟩
    · cases h
  · cases h

/-- **Premises of the expansion restated by a substitution that every solution of the case does
not see are premises of nodes in the case**: `C` has the context, and every solution of `C`'s
equations gives each metavariable the value of its substitute. -/
theorem restated_tiedIn {ρ : TermMetaId → Sig.GTermPattern} {C : Ctx Sig}
    (hctx : ConsumptionsTied ctx) (hsub : ∀ c ∈ ctx, c ∈ C)
    (hρ : ∀ θ, Unifies θ C → ∀ m, (ρ m).eval θ = θ m) {Y : Ctx Sig}
    (hY : ∀ c ∈ Y, (∃ F s, Constraint.premiseAt F s ∈ ctx.expand ∧
        c = .premiseAt (F.subst ρ) s) ∨
      ∃ t s, Constraint.frPremise t s ∈ ctx.expand ∧ c = .frPremise (t.subst ρ) s) :
    ConsumptionsTiedIn C Y := by
  have key : ∀ F s, PremiseOfNode ctx F s → PremiseOfNode C (F.subst ρ) s := by
    intro F s ⟨n, P, hn, hP, hu⟩
    refine ⟨n, P, hsub _ hn, hP, fun θ hθ => ?_⟩
    rw [GFactPattern.eval_subst_of (hρ θ hθ)]
    exact hu θ (hθ.mono hsub)
  refine ⟨fun F' s hm => ?_, fun t' s hm => ?_⟩
  · rcases hY _ hm with ⟨F, s₀, hF, he⟩ | ⟨t, s₀, -, he⟩
    · cases he
      exact key F s (hctx.premiseAt_expand hF)
    · cases he
  · rcases hY _ hm with ⟨F, s₀, -, he⟩ | ⟨t, s₀, ht, he⟩
    · cases he
    · cases he
      exact key (.Fr t) s (hctx.frPremise_expand ht)

/-- **The cases of `splitEq` keep the conjunct**: the equal case restates the premises of the
expansion that mention `?a` with `?a` replaced by `?b`, which every solution of the case's
equation `?a = ?b` does not see; the other case adds a negated equation. -/
theorem splitEq_tied {a b : TermMetaId} (hctx : ConsumptionsTied ctx)
    (h : checkSplitEqReduction next ctx a b = some cases) : CasesTied cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ConsumptionsTiedIn.append_self (consumptionsTiedIn_cons.mpr ⟨?_, ?_⟩) hctx
      · exact (noConsumption_cons.mpr ⟨rfl, noConsumption_nil⟩).tiedIn
      · refine restated_tiedIn hctx (fun _ hc => List.mem_append_right _ hc)
          (fun θ hθ m => eval_metaSubst1 (hθ _ _ (List.mem_append_left _
            List.mem_cons_self)) m) fun d hd => ?_
        obtain ⟨c, hc, hcd⟩ := List.mem_filterMap.mp hd
        rcases copyWith_cases hcd with ⟨F, s, rfl, rfl⟩ | ⟨t, s, rfl, rfl⟩
        · exact .inl ⟨F, s, hc, rfl⟩
        · exact .inr ⟨t, s, hc, rfl⟩
    · exact ConsumptionsTiedIn.append_self (by simp [NoConsumption.tiedIn]) hctx

/-- A valuation that solves the equations of an assignment gives every metavariable the value of
its representative. -/
theorem eval_assignSubst {θ : Sig.TermValuation} {A : List (TermMetaId × TermMetaId)}
    (hA : ∀ p ∈ A, p.1 ≠ p.2 → θ p.1 = θ p.2) (m : TermMetaId) :
    (assignSubst A m : Sig.GTermPattern).eval θ = θ m := by
  simp only [assignSubst, GTermPattern.eval]
  unfold repOf
  split
  · rename_i p hfind
    have hp := List.mem_of_find?_eq_some hfind
    have h1 : p.1 = m := by simpa using List.find?_some hfind
    by_cases hne : p.1 = p.2
    · rw [← hne, h1]
    · rw [← h1]
      exact (hA p hp hne).symm
  · rfl

/-- **The cases of `splitAtoms` keep the conjunct**: each restates the premises of the expansion
over the representatives of its identification, whose equations it adds, so that every solution
of the case does not see the restatement. -/
theorem splitAtoms_tied {l r : Sig.GTermPattern} (hctx : ConsumptionsTied ctx)
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : CasesTied cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    simp only [assignmentBranch, Supply.case]
    refine ConsumptionsTiedIn.append_self (consumptionsTiedIn_append.mpr
      ⟨consumptionsTiedIn_append.mpr ⟨(by simp : NoConsumption _).tiedIn, ?_⟩,
        (noConsumption_flatMap fun _ _ => by simp).tiedIn⟩) hctx
    refine restated_tiedIn hctx (fun _ hc => List.mem_append_right _ hc)
      (fun θ hθ m => eval_assignSubst (fun p hp hne => hθ _ _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨p, List.mem_filter.mpr ⟨hp, by simpa using hne⟩, rfl⟩))))) m) fun d hd => ?_
    obtain ⟨c, hc, hcd⟩ := List.mem_filterMap.mp hd
    rcases copyAssigned_cases hcd with ⟨F, s, rfl, rfl⟩ | ⟨t, s, rfl, rfl⟩
    · exact .inl ⟨F, s, hc, rfl⟩
    · exact .inr ⟨t, s, hc, rfl⟩
  · cases h

/-! ### A substitution and a rewriting -/

theorem substitute_eq_premiseAt {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : Constraint.substitute T x t c = .premiseAt F' s) :
    ∃ F, c = .premiseAt F s ∧ F' = F.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.premiseAt.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · split at h <;> cases h
  · split at h <;> cases h

theorem substitute_eq_frPremise {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {n' : Sig.GTermPattern} {s : TimeMetaId}
    (h : Constraint.substitute T x t c = .frPremise n' s) :
    ∃ n, c = .frPremise n s ∧ n' = n.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.frPremise.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · split at h <;> cases h
  · split at h <;> cases h

/-- A premise of a node is the premise of its rule at the same place, under the node's instance:
of the node with its instance substituted too, under the substituted instance. -/
theorem premises_subst {ρ : TermMetaId → Sig.GTermPattern} {n : Node Sig} {P : GFactPattern Sig}
    (hP : P ∈ n.premises) :
    ∃ P₀ : GFactPattern Sig, P₀.subst (n.subst ρ).σ ∈ (n.subst ρ).premises ∧ P = P₀.subst n.σ := by
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  exact ⟨P₀, List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, rfl⟩

/-- **A substituted context, with the defining equation, keeps the conjunct**: a solution of its
equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; a premise recorded loosely and the premise of its node are substituted
alike. -/
theorem tied_substitute {x : TermMetaId} {t : Sig.GTermPattern} {Y : Ctx Sig}
    (hY : NoConsumption Y) (hctx : ConsumptionsTied ctx)
    (hdef : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ) :
    ConsumptionsTied (Y ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  set C := Y ++ ctx.map (Constraint.substitute registry.theory x t)
  have hmem : ∀ c ∈ ctx, Constraint.substitute registry.theory x t c ∈ C :=
    fun c hc => List.mem_append_right _ (List.mem_map_of_mem hc)
  have hU : ∀ θ, Unifies θ C → Unifies θ ctx := fun θ hθ a b hm => by
    have hρ := eval_substAt (hdef θ hθ)
    have hc := hmem _ hm
    rcases substitute_eqTerm registry.theory x t a b with he | he
    · rw [he] at hc
      exact hθ a b hc
    · rw [he] at hc
      have := hθ _ _ hc
      rwa [GTermPattern.eval_subst_of hρ, GTermPattern.eval_subst_of hρ] at this
  -- the premise of a node, substituted with the node
  have key : ∀ F s, PremiseOfNode ctx F s →
      PremiseOfNode C (F.subst (substAt x t)) s := by
    intro F s ⟨n, P, hn, hP, hu⟩
    obtain ⟨P₀, hP₀, rfl⟩ := premises_subst (ρ := substAt x t) hP
    refine ⟨_, _, hmem _ hn, hP₀, fun θ hθ => ?_⟩
    have hρ := eval_substAt (hdef θ hθ)
    rw [GFactPattern.eval_subst_of hρ, Node.eval_fact_subst hρ]
    exact hu θ (hU θ hθ)
  refine ⟨fun F' s hm => ?_, fun n' s hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hY.not_premiseAt F' s)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := substitute_eq_premiseAt hce
      exact key F s (hctx.1 F s hc)
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hY.not_frPremise n' s)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      obtain ⟨n, rfl, rfl⟩ := substitute_eq_frPremise hce
      exact key (.Fr n) s (hctx.2 n s hc)

/-- **A premise of a node stays one under a substitution**, in a context that has the defining
equation (`hdef`): a solution of its equations does not see the substitution, and solves the
equations of the context before it; the node's premise is substituted with the node. -/
theorem PremiseOfNode.substitute {x : TermMetaId} {t : Sig.GTermPattern} {Y : Ctx Sig}
    (hdef : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ)
    {F : GFactPattern Sig} {s : TimeMetaId} (h : PremiseOfNode ctx F s) :
    PremiseOfNode (Y ++ ctx.map (Constraint.substitute registry.theory x t))
      (F.subst (substAt x t)) s := by
  set C := Y ++ ctx.map (Constraint.substitute registry.theory x t)
  have hmem : ∀ c ∈ ctx, Constraint.substitute registry.theory x t c ∈ C :=
    fun c hc => List.mem_append_right _ (List.mem_map_of_mem hc)
  have hU : ∀ θ, Unifies θ C → Unifies θ ctx := fun θ hθ a b hm => by
    have hρ := eval_substAt (hdef θ hθ)
    have hc := hmem _ hm
    rcases substitute_eqTerm registry.theory x t a b with he | he
    · rw [he] at hc
      exact hθ a b hc
    · rw [he] at hc
      have := hθ _ _ hc
      rwa [GTermPattern.eval_subst_of hρ, GTermPattern.eval_subst_of hρ] at this
  obtain ⟨n, P, hn, hP, hu⟩ := h
  obtain ⟨P₀, hP₀, rfl⟩ := premises_subst (ρ := substAt x t) hP
  refine ⟨_, _, hmem _ hn, hP₀, fun θ hθ => ?_⟩
  have hρ := eval_substAt (hdef θ hθ)
  rw [GFactPattern.eval_subst_of hρ, Node.eval_fact_subst hρ]
  exact hu θ (hU θ hθ)

theorem substitute_tied {x : TermMetaId} {t : Sig.GTermPattern} (hctx : ConsumptionsTied ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesTied cases := by
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      refine tied_substitute registry (Y := []) noConsumption_nil hctx fun θ hθ => ?_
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
        exact tied_substitute registry (by simp) hctx fun θ hθ =>
          hθ _ _ List.mem_cons_self
      · cases h

theorem replaceP_eq_premiseAt {p q : Sig.GTermPattern} {c : Constraint Sig}
    {F' : GFactPattern Sig} {s : TimeMetaId} (h : Constraint.replaceP p q c = .premiseAt F' s) :
    ∃ F, c = .premiseAt F s ∧ F' = F.replaceP p q := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | premiseAt F s₀ =>
      simp only [Constraint.replaceP, Constraint.premiseAt.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.replaceP] at h

theorem replaceP_eq_frPremise {p q : Sig.GTermPattern} {c : Constraint Sig}
    {n' : Sig.GTermPattern} {s : TimeMetaId} (h : Constraint.replaceP p q c = .frPremise n' s) :
    ∃ n, c = .frPremise n s ∧ n' = n.replaceP p q := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | frPremise n₀ s₀ =>
      simp only [Constraint.replaceP, Constraint.frPremise.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.replaceP] at h

/-- A fact without destructors keeps its pattern under the rewriting of a pattern with one. -/
theorem _root_.Tamalean.Core.GFactPattern.replaceP_of_constructorOnly {p q : Sig.GTermPattern}
    (hp : p.constructorOnly = false) (F : GFactPattern Sig) (hF : F.constructorOnly = true) :
    F.replaceP p q = F := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t =>
      simp only [GFactPattern.replaceP]
      rw [GTermPattern.replaceP_of_constructorOnly hp t hF]
  | ProtoFact s args =>
      simp only [GFactPattern.constructorOnly, List.all_eq_true] at hF
      simp only [GFactPattern.replaceP]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a ha => GTermPattern.replaceP_of_constructorOnly hp a (hF a ha)

/-- **A rewriting of a context without destructors, over a structural carrier, keeps the
conjunct**: it rewrites a pattern without destructors into one equal to it as an open term
(`openEq`), so of the same value under every valuation (`eval_eq_of_openEq`), and a pattern with
a destructor occurs nowhere.  A premise recorded loosely and the instance of its node are
rewritten, each into patterns of the same values. -/
theorem normalize_tied (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hctx : ConsumptionsTied ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesTied cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    -- the rewriting keeps the value of every pattern and fact without destructors
    have hval : ∀ θ (P : Sig.GTermPattern), P.constructorOnly = true →
        (P.replaceP p q).eval θ = P.eval θ := fun θ P hP => by
      cases hp : p.constructorOnly
      · rw [GTermPattern.replaceP_of_constructorOnly hp P hP]
      · have hq : q.constructorOnly = true := by
          simpa [Reduction.dataConstructorOnly, hp] using hpq
        exact GTermPattern.replaceP_eval (eval_eq_of_openEq hT hp hq hc.2 θ) P
    have hvalF : ∀ θ (F : GFactPattern Sig), F.constructorOnly = true →
        (F.replaceP p q).eval θ = F.eval θ := fun θ F hF => by
      cases hp : p.constructorOnly
      · rw [GFactPattern.replaceP_of_constructorOnly hp F hF]
      · have hq : q.constructorOnly = true := by
          simpa [Reduction.dataConstructorOnly, hp] using hpq
        exact GFactPattern.replaceP_eval (eval_eq_of_openEq hT hp hq hc.2 θ) F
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
    -- the premise of a node, rewritten with the node
    have key : ∀ F s, F.constructorOnly = true → PremiseOfNode ctx F s →
        PremiseOfNode (ctx.map R) (F.replaceP p q) s := by
      intro F s hF ⟨n, P, hn, hP, hu⟩
      obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
      refine ⟨n.replaceP p q, P₀.subst (n.replaceP p q).σ, hmem _ hn,
        List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, fun θ hθ => ?_⟩
      rw [hvalF θ F hF, Node.eval_fact_replaceP n (hinst s n hn θ)]
      exact hu θ (hU θ hθ)
    intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨fun F' s hm => ?_, fun n' s hm => ?_⟩
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := replaceP_eq_premiseAt hde
      exact key F s (hnd _ hd) (hctx.1 F s hd)
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      obtain ⟨n, rfl, rfl⟩ := replaceP_eq_frPremise hde
      exact key (.Fr n) s (hnd _ hd) (hctx.2 n s hd)
  · cases h

/-- **A premise of a node stays one under a rewriting**, of a context without destructors over
a structural carrier, for a fact without destructors: the rewriting keeps the value of every
pattern without destructors (`eval_eq_of_openEq`), so a solution of the rewritten context's
equations solves the context's, and the node's premise is rewritten with the node. -/
theorem PremiseOfNode.normalize (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true)
    (hc : (q.metas.all (p.metas.contains ·) && openEq registry.theory p q) = true)
    {F : GFactPattern Sig} {s : TimeMetaId} (hF : F.constructorOnly = true)
    (h : PremiseOfNode ctx F s) :
    PremiseOfNode (ctx.map (Constraint.replaceP p q)) (F.replaceP p q) s := by
  simp only [Bool.and_eq_true] at hc
  have hval : ∀ θ (P : Sig.GTermPattern), P.constructorOnly = true →
      (P.replaceP p q).eval θ = P.eval θ := fun θ P hP => by
    cases hp : p.constructorOnly
    · rw [GTermPattern.replaceP_of_constructorOnly hp P hP]
    · have hq : q.constructorOnly = true := by
        simpa [Reduction.dataConstructorOnly, hp] using hpq
      exact GTermPattern.replaceP_eval (eval_eq_of_openEq hT hp hq hc.2 θ) P
  have hvalF : ∀ θ (F : GFactPattern Sig), F.constructorOnly = true →
      (F.replaceP p q).eval θ = F.eval θ := fun θ F hF => by
    cases hp : p.constructorOnly
    · rw [GFactPattern.replaceP_of_constructorOnly hp F hF]
    · have hq : q.constructorOnly = true := by
        simpa [Reduction.dataConstructorOnly, hp] using hpq
      exact GFactPattern.replaceP_eval (eval_eq_of_openEq hT hp hq hc.2 θ) F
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
  obtain ⟨n, P, hn, hP, hu⟩ := h
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  refine ⟨n.replaceP p q, P₀.subst (n.replaceP p q).σ, hmem _ hn,
    List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, fun θ hθ => ?_⟩
  rw [hvalF θ F hF, Node.eval_fact_replaceP n (hinst s n hn θ)]
  exact hu θ (hU θ hθ)

end Checkers

/-! ## The source table -/

/-- **The leaves of a source table keep the conjunct, and the goals of its entries have no
constraint but formulas**, so that a renamed leaf keeps its nodes in a case, and what the case
leaves out as the goal's is in the using context.  The empty table is so. -/
def TableTied (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.goal.formulasOnlyB = true ∧ ∀ leaf ∈ e.cases, ConsumptionsTied leaf

theorem rename_eq_premiseAt {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : c.rename σ ρ = .premiseAt F' s) :
    ∃ F s₀, c = .premiseAt F s₀ ∧ ρ s₀ = s ∧ F' = F.subst σ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.premiseAt.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_frPremise {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {n' : Sig.GTermPattern} {s : TimeMetaId}
    (h : c.rename σ ρ = .frPremise n' s) :
    ∃ n s₀, c = .frPremise n s₀ ∧ ρ s₀ = s ∧ n' = n.subst σ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.frPremise.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- The premise of a node at a position is its list's. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Node.premise?_eq_getElem? (n : Node Sig)
    (l : Nat) : n.premise? l = n.premises[l]? := by
  simp [Node.premise?, Node.premises, List.getElem?_map]

/-- **The premises of a renamed node are its premises, renamed** (`Constraint.rename`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.Node.premises_rename (n : Node Sig)
    (σ : TermMetaId → Sig.GTermPattern) {P : GFactPattern Sig} (hP : P ∈ n.premises) :
    P.subst σ ∈ (Node.ofSubst n.rule fun m => (n.σ m).subst σ).premises := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hP
  have h₂ := Node.premise?_rename n σ l
  rw [Node.premise?_eq_getElem?, Node.premise?_eq_getElem?, hl] at h₂
  exact List.mem_iff_getElem?.mpr ⟨l, h₂⟩

/-- **A case of an entry keeps the conjunct**, where the entry's leaf does and its goal has no
constraint but formulas: the case renames the leaf's nodes and premises alike, keeps every node
and premise, and leaves out only constraints of the goal, renamed, which the using context has
(`SourceEntry.goalAt`).  A solution of the case gives, through the renaming, a solution of the
leaf. -/
theorem tiedIn_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : e.goal.formulasOnlyB = true) (hgoalAt : e.goalAt registry ctx u = true)
    (hleaf : ConsumptionsTied leaf) :
    ConsumptionsTiedIn (((leaf.map (e.renameAt next u)).filter
        fun c => !(e.goal.map (e.renameAt next u)).contains c) ++ ctx)
      ((leaf.map (e.renameAt next u)).filter
        fun c => !(e.goal.map (e.renameAt next u)).contains c) := by
  set σ := useSubst u.termOf (ctxTermCeil e.goal) next.term
  set ρ := useSlots u.slotOf (ctxSlotCeil e.goal) next.slot
  set X := (leaf.map (e.renameAt next u)).filter
    fun c => !(e.goal.map (e.renameAt next u)).contains c
  have hren : ∀ c, e.renameAt next u c = c.rename σ ρ := fun _ => rfl
  -- what is no formula is kept
  have hkeep : ∀ c ∈ leaf, c.isFormula = false → e.renameAt next u c ∈ X := fun c hc hf => by
    refine List.mem_filter.mpr ⟨List.mem_map_of_mem hc, ?_⟩
    cases hin : (e.goal.map (e.renameAt next u)).contains (e.renameAt next u c)
    · rfl
    · exfalso
      obtain ⟨g, hg, hgc⟩ := List.mem_map.mp (List.contains_iff_mem.mp hin)
      have h1 := List.all_eq_true.mp hgoal g hg
      have h2 : (e.renameAt next u g).isFormula = (e.renameAt next u c).isFormula := by rw [hgc]
      rw [hren, hren, rename_isFormula, rename_isFormula, h1, hf] at h2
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
  -- the premise of a node, renamed with the node
  have key : ∀ F s₀, PremiseOfNode leaf F s₀ → PremiseOfNode (X ++ ctx) (F.subst σ) (ρ s₀) := by
    intro F s₀ ⟨n, P, hn, hP, hu⟩
    refine ⟨_, P.subst σ, List.mem_append_left _ (hkeep _ hn rfl), Node.premises_rename n σ hP,
      fun θ hθ => ?_⟩
    rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
    exact hu _ (hU θ hθ)
  refine ⟨fun F' s hm => ?_, fun n' s hm => ?_⟩
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    obtain ⟨F, s₀, rfl, rfl, rfl⟩ := rename_eq_premiseAt (hren c ▸ hce)
    exact key F s₀ (hleaf.1 F s₀ hc)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    obtain ⟨n, s₀, rfl, rfl, rfl⟩ := rename_eq_frPremise (hren c ▸ hce)
    exact key (.Fr n) s₀ (hleaf.2 n s₀ hc)

theorem tableSolveActionCases?_tied (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    {table : List (SourceEntry Sig)} (ht : TableTied table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsTied ctx cases := by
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
      exact ⟨_, rfl, tiedIn_caseAt registry (ht e he).1 happ.1.1.1 ((ht e he).2 leaf hleaf)⟩
    · cases hu
  · cases h

/-! ## Every reduction keeps the conjunct -/

/-- **Every case of a reduction keeps the conjunct**, from a context that keeps it and applies no
destructor, for a reduction whose data apply none, over a structural carrier without a table of
variants and without a group. -/
theorem checkReductionFrom_tied (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (refs : List (SourceRefinement registry)) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx)
    (hctx : ConsumptionsTied ctx) (hr : r.dataConstructorOnly = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesTied cases := by
  cases r with
  | producer F => exact (producer_noConsumption registry refs h).tied.cases hctx
  | producerAt F slot => exact (producerAt_noConsumption registry refs h).tied.cases hctx
  | substitute x t => exact substitute_tied registry hctx h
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
  | normalize p q => exact normalize_tied registry hT hnd hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_noConsumption registry h).tied.cases hctx
  | openExistsAction φ => exact (openExistsAction_noConsumption h).tied.cases hctx
  | decomposeFormula φ => exact (decomposeFormula_noConsumption h).tied.cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_noConsumption h).tied.cases hctx
  | rewriteFact F src dst => exact (rewriteFact_noConsumption h).tied.cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_noConsumption registry h).tied.cases hctx
  | openExistsFormula φ => exact (openExistsFormula_noConsumption h).tied.cases hctx
  | chainUnique A n chain off => exact (chainUnique_noConsumption registry h).tied.cases hctx
  | splitEq a b => exact splitEq_tied hctx h
  | consumerCollide n chain off =>
      exact (consumerCollide_noConsumption registry h).tied.cases hctx
  | splitAtoms l r => exact splitAtoms_tied registry hctx h
  | instantiate φ σ ρ => exact (instantiate_noConsumption registry h).tied.cases hctx
  | openExistsMsg φ => exact (openExistsMsg_noConsumption h).tied.cases hctx
  | kuLog t s => exact (kuLog_noConsumption registry h).tied.cases hctx
  | kuFact t j => exact (kuFact_noConsumption registry h).tied.cases hctx
  | inLog t s => exact (inLog_noConsumption registry h).tied.cases hctx
  | splitNotBefore i j => exact (splitNotBefore_noConsumption h).tied.cases hctx
  | nodeEq s t => exact (nodeEq_noConsumption h).tied.cases hctx
  | solvePremise t l => exact (solvePremise_noConsumption registry h).tied.cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_noConsumption h).tied.cases hctx
  | solveAction s A => exact (solveAction_noConsumption registry h).tied.cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_noConsumption registry h).tied.cases hctx
  | chainStep s k t l => exact (chainStep_noConsumption registry h).tied.cases hctx

/-- **Every case of a reduction over the traces the criteria keep keeps the conjunct**, with the
conditions of `checkReductionFrom_tied`, where the source table's leaves keep it. -/
theorem checkReductionFromR_tied (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ht : TableTied D.table) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx)
    (hctx : ConsumptionsTied ctx) (hr : r.dataConstructorOnly = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) : CasesTied cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_noConsumption registry h).tied.cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_noConsumption registry hi).tied.cases hctx
  | kuUnique t i j => exact (kuUnique_noConsumption registry h).tied.cases hctx
  | kdUnique t i j => exact (kdUnique_noConsumption registry h).tied.cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_noConsumption registry h).tied.cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_noConsumption registry h).tied.cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_tied registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_tied registry hT hv hg refs hnd hctx hr h

/-! ## The contexts the checker reaches -/

/-- A context without constraints but formulas records no premise loosely. -/
theorem consumptionsTied_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    ConsumptionsTied ctx :=
  NoConsumption.tiedIn fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormula]

/-- **Every premise a context the checker reaches records loosely is a premise of a node at its
slot**, under every solution of its equations (`ConsumptionsTied`), over a structural carrier
without a table of variants and without a group, from a seed that keeps the conjunct, where no
context the checker reaches applies a destructor (`Reached.noDestructor`) and the source table's
leaves keep it.  It holds for any sources and criteria data: a source case records no premise
loosely. -/
theorem Reached.consumptionsTied {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hseed : ConsumptionsTied ctx₀) (ht : TableTied D.table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : ConsumptionsTied ctx := by
  induction h with
  | seed => exact hseed
  | step hr hd _ _ hcs hc ih =>
      exact checkReductionFromR_tied registry hT hv hg refs D ht (hnd _ hr) ih hd hcs _ hc

end Tamalean.Core.Refutation.Search
