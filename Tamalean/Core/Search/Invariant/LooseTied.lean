import Tamalean.Core.Search.Invariant.Unified

/-!
# Every fact a context records loosely is a fact of a node at its slot

A conjunct of the invariant of reached contexts (`LooseTied`): every fact of a step that a
context records loosely, next to the step's node and not in it, is a fact of a node that the
context records at the same slot, as a fact that every solution of the context's equations makes
one with it (`FactsUnified`):

* a premise (`premiseAt`), a fresh name taken (`frPremise`) and a fact in a state
  (`factInState`) are a premise of such a node;
* a conclusion (`conclusionAt`) is a conclusion of such a node.

A node's own facts are read through the context's expansion (`Node.record`).  The reductions that
add a loose record are three: `splitEq` and `splitAtoms` restate the premises and the fresh names
taken of the expansion along the equations they add (`copyWith`, `copyAssigned`): a copy is a
node's premise, or an earlier copy, with metavariables replaced by ones the case equates with
them, so every solution of the case makes it one with the node's premise; and the record of a
step of a chain (`stepRecord`) puts the node's conclusions next to it.  A substitution
(`substitute`) and a rewriting (`normalize`) change a loose record and its node together, and a
case of the source table renames a leaf that has the conjunct.  It is stated over every solution
of the equations, and not after the context's definitions, for the reasons given in
`Invariant/Unifiers.lean`.

The proof is one classification of every case of every reduction, by induction over `Reached`
(`Reached.looseTied`):

* a case puts constraints in front of the context that record nothing loosely (`AddsNoLoose`):
  every reduction but the six below; the old records keep their nodes, and the solutions only
  become fewer;
* a case of `splitEq` or `splitAtoms` restates premises along the equations it adds
  (`splitEq_tied`, `splitAtoms_tied`);
* a case of `solvePremise` on a `KD` premise, and of `chainStep`, records a step with its
  conclusions (`stepRecord_tiedIn`);
* a substitution keeps the defining equation, so a solution of the case does not see the
  substitution (`substitute_tied`); a rewriting, in a context without destructors over a
  structural carrier, rewrites a term into one of the same value (`normalize_tied`);
* a case of the source table is a renamed leaf that keeps the conjunct (`TableTied`).

The solved check reads no loose record: the realization of a solved leaf reads this conjunct
instead (`SolvedForm.looseOfStep_of_looseTied`, `LooseOfStep.lean`): at a leaf that passes
the condition on equations, a fact the leaf records loosely is, after its definitions, a fact of
the instance of a step of its slot's class.  The loose records go with the copies the checker
makes of a node's facts; until then this conjunct is proved as the other conjuncts of the
reductions' first proofs, by the classification above, not on the decomposition into pieces.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The constraint records a fact of the step at its slot loosely**: a premise (`premiseAt`), a
fresh name the step takes (`frPremise`), a fact in the state there (`factInState`), or a
conclusion (`conclusionAt`). -/
def Constraint.isLoose : Constraint Sig → Bool
  | .premiseAt _ _ | .frPremise _ _ | .factInState _ _ | .conclusionAt _ _ => true
  | _ => false

@[simp] theorem Constraint.isLoose_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isLoose = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isLoose_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isLoose = false := rfl


@[simp] theorem Constraint.isLoose_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.edge s k t l : Constraint Sig).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.chain s k t l : Constraint Sig).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isLoose = false := rfl

@[simp] theorem Constraint.isLoose_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isLoose = true := rfl

@[simp] theorem Constraint.isLoose_frPremise (t : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise t s).isLoose = true := rfl

@[simp] theorem Constraint.isLoose_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isLoose = true := rfl

@[simp] theorem Constraint.isLoose_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isLoose = true := rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Constraints that record no premise loosely -/

/-- **No constraint of `X` records a fact loosely** (`Constraint.isLoose`). -/
def NoLoose (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isLoose = false

theorem NoLoose.not_premiseAt {X : Ctx Sig} (h : NoLoose X) (F : GFactPattern Sig)
    (s : TimeMetaId) : Constraint.premiseAt F s ∉ X := fun hm => by
  have := h _ hm
  simp at this

theorem NoLoose.not_frPremise {X : Ctx Sig} (h : NoLoose X) (t : Sig.GTermPattern)
    (s : TimeMetaId) : Constraint.frPremise t s ∉ X := fun hm => by
  have := h _ hm
  simp at this

theorem NoLoose.not_factInState {X : Ctx Sig} (h : NoLoose X) (F : GFactPattern Sig)
    (s : TimeMetaId) : Constraint.factInState F s ∉ X := fun hm => by
  have := h _ hm
  simp at this

theorem NoLoose.not_conclusionAt {X : Ctx Sig} (h : NoLoose X) (F : GFactPattern Sig)
    (s : TimeMetaId) : Constraint.conclusionAt F s ∉ X := fun hm => by
  have := h _ hm
  simp at this

@[simp] theorem noLoose_nil : NoLoose ([] : Ctx Sig) := nofun

@[simp] theorem noLoose_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoLoose (c :: X) ↔ c.isLoose = false ∧ NoLoose X :=
  List.forall_mem_cons

@[simp] theorem noLoose_append {X Y : Ctx Sig} :
    NoLoose (X ++ Y) ↔ NoLoose X ∧ NoLoose Y :=
  List.forall_mem_append

@[simp] theorem noLoose_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NoLoose (L.map f) ↔ ∀ a ∈ L, (f a).isLoose = false :=
  List.forall_mem_map

theorem noLoose_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isLoose = false) :
    NoLoose (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noLoose_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NoLoose (f a)) : NoLoose (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem noLoose_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : NoLoose A)
    (hB : NoLoose B) : NoLoose (if c then A else B) := by
  split <;> assumption

/-! ## The constraints the reductions add -/

theorem noLoose_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : NoLoose (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem noLoose_unifiedEquations (u : Unified Sig) (off : Nat) :
    NoLoose (u.equations off) :=
  noLoose_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem noLoose_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig)
    (off : Nat) (p : TimeMetaId) : NoLoose (unifiedRuleBody lr u off p) :=
  noLoose_append.mpr
    ⟨noLoose_matchedRuleBody _ _ _ _, noLoose_unifiedEquations _ _⟩

theorem noLoose_nodeBody (n : Node Sig) (p : TimeMetaId) :
    NoLoose (nodeBody n p) := by
  simp [nodeBody]

theorem noLoose_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    NoLoose (exploitPremises registry n s base) := by
  refine noLoose_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine noLoose_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem noLoose_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoLoose body) (base : Nat) :
    NoLoose (withExploit registry body base) := by
  unfold withExploit
  split
  · exact noLoose_append.mpr ⟨h, noLoose_exploitPremises _ _ _ _⟩
  · exact h

theorem noLoose_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NoLoose (kuImplicitAdded c j k as)
  | _, [] => noLoose_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, noLoose_cons, Constraint.isLoose_observed,
        Constraint.isLoose_ltIdx, true_and]
      exact noLoose_kuImplicitAdded c j (k + 1) as

theorem noLoose_coerceAtSlot (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    NoLoose (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

/-! ## A fact of a node -/

/-- **`F` is a premise of a node of `C` at `#s`**: `C` records a node at `#s` that has a premise
that every solution of `C`'s equations makes one with `F` (`FactsUnified`). -/
def PremiseOfNode (C : Ctx Sig) (F : GFactPattern Sig) (s : TimeMetaId) : Prop :=
  ∃ n P, Constraint.node s n ∈ C ∧ P ∈ n.premises ∧ FactsUnified C F P

theorem PremiseOfNode.mono {C D : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (h : PremiseOfNode C F s) (hCD : ∀ c ∈ C, c ∈ D) : PremiseOfNode D F s := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  exact ⟨n, P, hCD _ hn, hP, hu.mono hCD⟩

/-- **`F` is a conclusion of a node of `C` at `#s`**: `C` records a node at `#s` that has a
conclusion that every solution of `C`'s equations makes one with `F` (`FactsUnified`). -/
def ConclusionOfNode (C : Ctx Sig) (F : GFactPattern Sig) (s : TimeMetaId) : Prop :=
  ∃ n P, Constraint.node s n ∈ C ∧ P ∈ n.conclusions ∧ FactsUnified C F P

theorem ConclusionOfNode.mono {C D : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    (h : ConclusionOfNode C F s) (hCD : ∀ c ∈ C, c ∈ D) : ConclusionOfNode D F s := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  exact ⟨n, P, hCD _ hn, hP, hu.mono hCD⟩

/-- **The facts that `X` records loosely are facts of nodes of `C` at their slots**: each
`premiseAt F s` and each `factInState F s` a premise of a node at `#s` (`PremiseOfNode`), each
`frPremise t s` the premise `Fr t` of one, and each `conclusionAt F s` a conclusion of one
(`ConclusionOfNode`). -/
structure LooseTiedIn (C X : Ctx Sig) : Prop where
  premiseAt : ∀ F s, Constraint.premiseAt F s ∈ X → PremiseOfNode C F s
  frPremise : ∀ t s, Constraint.frPremise t s ∈ X → PremiseOfNode C (.Fr t) s
  factInState : ∀ F s, Constraint.factInState F s ∈ X → PremiseOfNode C F s
  conclusionAt : ∀ F s, Constraint.conclusionAt F s ∈ X → ConclusionOfNode C F s

/-- **Every fact the context records loosely is a fact of a node at its slot**, under every
solution of its equations (`LooseTiedIn`).  A conjunct of the invariant of reached contexts
(`Invariant.looseTied`). -/
def LooseTied (ctx : Ctx Sig) : Prop := LooseTiedIn ctx ctx

theorem LooseTiedIn.mono {C D X : Ctx Sig} (h : LooseTiedIn C X)
    (hCD : ∀ c ∈ C, c ∈ D) : LooseTiedIn D X :=
  ⟨fun F s hm => (h.premiseAt F s hm).mono hCD, fun t s hm => (h.frPremise t s hm).mono hCD,
    fun F s hm => (h.factInState F s hm).mono hCD, fun F s hm => (h.conclusionAt F s hm).mono hCD⟩

theorem looseTiedIn_append {C X Y : Ctx Sig} :
    LooseTiedIn C (X ++ Y) ↔ LooseTiedIn C X ∧ LooseTiedIn C Y :=
  ⟨fun h => ⟨⟨fun F s hm => h.premiseAt F s (List.mem_append_left _ hm),
      fun t s hm => h.frPremise t s (List.mem_append_left _ hm),
      fun F s hm => h.factInState F s (List.mem_append_left _ hm),
      fun F s hm => h.conclusionAt F s (List.mem_append_left _ hm)⟩,
    ⟨fun F s hm => h.premiseAt F s (List.mem_append_right _ hm),
      fun t s hm => h.frPremise t s (List.mem_append_right _ hm),
      fun F s hm => h.factInState F s (List.mem_append_right _ hm),
      fun F s hm => h.conclusionAt F s (List.mem_append_right _ hm)⟩⟩,
   fun ⟨hX, hY⟩ =>
    ⟨fun F s hm => (List.mem_append.mp hm).elim (hX.premiseAt F s) (hY.premiseAt F s),
      fun t s hm => (List.mem_append.mp hm).elim (hX.frPremise t s) (hY.frPremise t s),
      fun F s hm => (List.mem_append.mp hm).elim (hX.factInState F s) (hY.factInState F s),
      fun F s hm => (List.mem_append.mp hm).elim (hX.conclusionAt F s) (hY.conclusionAt F s)⟩⟩

theorem looseTiedIn_cons {C X : Ctx Sig} {c : Constraint Sig} :
    LooseTiedIn C (c :: X) ↔ LooseTiedIn C [c] ∧ LooseTiedIn C X :=
  looseTiedIn_append (X := [c])

/-- A part that records nothing loosely keeps the conjunct in every context. -/
theorem NoLoose.tiedIn {C X : Ctx Sig} (h : NoLoose X) : LooseTiedIn C X :=
  ⟨fun F s hm => absurd hm (h.not_premiseAt F s), fun t s hm => absurd hm (h.not_frPremise t s),
    fun F s hm => absurd hm (h.not_factInState F s),
    fun F s hm => absurd hm (h.not_conclusionAt F s)⟩

/-- **The record of a step keeps the conjunct where its node is**: its conclusions, next to its
node, are the node's. -/
theorem stepRecord_tiedIn {C : Ctx Sig} (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId)
    (hC : Constraint.node d (Node.ofSubst lr σ) ∈ C) : LooseTiedIn C (stepRecord lr σ d) := by
  refine ⟨fun F s hm => ?_, fun t s hm => ?_, fun F s hm => ?_, fun F s hm => ?_⟩
  · simp [stepRecord] at hm
  · simp [stepRecord] at hm
  · simp [stepRecord] at hm
  · simp only [stepRecord, List.mem_cons, reduceCtorEq, List.mem_map,
      Constraint.conclusionAt.injEq, false_or] at hm
    obtain ⟨P, hP, rfl, rfl⟩ := hm
    exact ⟨_, P, hC, hP, fun _ _ => rfl⟩

/-- **A case that puts `X` in front of a context that keeps the conjunct keeps it**, where the
premises `X` records loosely are premises of nodes in the case. -/
theorem LooseTiedIn.append_self {X ctx : Ctx Sig} (hX : LooseTiedIn (X ++ ctx) X)
    (hctx : LooseTied ctx) : LooseTied (X ++ ctx) :=
  looseTiedIn_append.mpr ⟨hX, hctx.mono fun _ hc => List.mem_append_right _ hc⟩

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
theorem LooseTied.premiseAt_expand {ctx : Ctx Sig} (h : LooseTied ctx)
    {F : GFactPattern Sig} {s : TimeMetaId} (hm : Constraint.premiseAt F s ∈ ctx.expand) :
    PremiseOfNode ctx F s := by
  rcases Ctx.mem_expand hm with hm | ⟨u, n, hn, hm⟩ | ⟨_, _, _, _, -, he⟩
  · exact h.premiseAt F s hm
  · obtain ⟨rfl, hF⟩ := premiseAt_of_mem_record hm
    exact ⟨n, F, hn, hF, fun _ _ => rfl⟩
  · cases he

/-- **A fresh name the expansion consumes is a premise of a node at its slot.** -/
theorem LooseTied.frPremise_expand {ctx : Ctx Sig} (h : LooseTied ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId} (hm : Constraint.frPremise t s ∈ ctx.expand) :
    PremiseOfNode ctx (.Fr t) s := by
  rcases Ctx.mem_expand hm with hm | ⟨u, n, hn, hm⟩ | ⟨_, _, _, _, -, he⟩
  · exact h.frPremise t s hm
  · obtain ⟨rfl, hF⟩ := frPremise_of_mem_record hm
    exact ⟨n, _, hn, hF, fun _ _ => rfl⟩
  · cases he

/-- A fact in the state in a node's record is a premise of the node, at the node's slot. -/
theorem factInState_of_mem_record {n : Node Sig} {s s' : TimeMetaId} {F : GFactPattern Sig}
    (h : Constraint.factInState F s' ∈ n.record s) : s' = s ∧ F ∈ n.premises := by
  simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
    List.mem_map, false_or] at h
  rcases h with ⟨G, hG, hm⟩ | ⟨G, -, hm⟩
  · unfold Node.recordPremise at hm
    split at hm
    · simp only [List.mem_cons, Constraint.factInState.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hG⟩
    · simp only [List.mem_cons, Constraint.factInState.injEq, reduceCtorEq, List.not_mem_nil,
        or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hG⟩
  · cases hm

/-- A conclusion in a node's record is one of the node's, at the node's slot. -/
theorem conclusionAt_of_mem_record {n : Node Sig} {s s' : TimeMetaId} {F : GFactPattern Sig}
    (h : Constraint.conclusionAt F s' ∈ n.record s) : s' = s ∧ F ∈ n.conclusions := by
  simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
    List.mem_map, false_or] at h
  rcases h with ⟨G, -, hm⟩ | ⟨G, hG, hm⟩
  · unfold Node.recordPremise at hm
    split at hm <;> simp at hm
  · cases hm
    refine ⟨rfl, ?_⟩
    unfold Node.recordedConclusions at hG
    split at hG
    · cases hG
    · exact hG

/-- **A fact in a state in the expansion is a premise of a node at its slot.** -/
theorem LooseTied.factInState_expand {ctx : Ctx Sig} (h : LooseTied ctx)
    {F : GFactPattern Sig} {s : TimeMetaId} (hm : Constraint.factInState F s ∈ ctx.expand) :
    PremiseOfNode ctx F s := by
  rcases Ctx.mem_expand hm with hm | ⟨u, n, hn, hm⟩ | ⟨_, _, _, _, -, he⟩
  · exact h.factInState F s hm
  · obtain ⟨rfl, hF⟩ := factInState_of_mem_record hm
    exact ⟨n, F, hn, hF, fun _ _ => rfl⟩
  · cases he

/-- **A conclusion in the expansion is a conclusion of a node at its slot.** -/
theorem LooseTied.conclusionAt_expand {ctx : Ctx Sig} (h : LooseTied ctx)
    {F : GFactPattern Sig} {s : TimeMetaId} (hm : Constraint.conclusionAt F s ∈ ctx.expand) :
    ConclusionOfNode ctx F s := by
  rcases Ctx.mem_expand hm with hm | ⟨u, n, hn, hm⟩ | ⟨_, _, _, _, -, he⟩
  · exact h.conclusionAt F s hm
  · obtain ⟨rfl, hF⟩ := conclusionAt_of_mem_record hm
    exact ⟨n, F, hn, hF, fun _ _ => rfl⟩
  · cases he

/-! ## The premises of the cases -/

/-- **Every case puts constraints in front of the context that keep the conjunct in the case.** -/
def AddsTied (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ LooseTiedIn (X ++ ctx) X

/-- **Every case puts constraints in front of the context that record no premise loosely.** -/
def AddsNoLoose (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoLoose X

theorem AddsNoLoose.tied {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoLoose ctx cases) : AddsTied ctx cases := fun c hc => by
  obtain ⟨X, hX, hn⟩ := h c hc
  exact ⟨X, hX, hn.tiedIn⟩

theorem AddsNoLoose.case {ctx X : Ctx Sig} {next : Supply} (h : NoLoose X) :
    AddsNoLoose ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoLoose.nil {ctx : Ctx Sig} : AddsNoLoose ctx [] := nofun

theorem AddsNoLoose.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoLoose ctx A) (hB : AddsNoLoose ctx B) :
    AddsNoLoose ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a reduction keeps the conjunct.** -/
def CasesTied (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, LooseTied c.2

theorem AddsTied.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsTied ctx cases) (hctx : LooseTied ctx) : CasesTied cases := fun c hc => by
  obtain ⟨X, hX, hu⟩ := h c hc
  rw [hX]
  exact hu.append_self hctx

/-! ## Each reduction keeps the conjunct -/

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_noLoose [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsNoLoose ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, noLoose_withExploit _ (noLoose_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_noLoose (n : Node Sig) (A : GActionPattern Sig) :
    AddsNoLoose ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem solvePremiseBranches_noLoose [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsNoLoose ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noLoose_cons.mpr ⟨rfl,
      noLoose_withExploit _ (noLoose_unifiedRuleBody _ _ _ _) _⟩⟩

theorem freshUnique_noLoose [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem consumerCollide_noLoose [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem instantiate_noLoose {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNoLoose.nil | exact AddsNoLoose.case (by simp)

theorem openExistsMsg_noLoose {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoLoose ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNoLoose.case (by
    simp only [noLoose_cons, Constraint.isLoose_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem openExistsAction_noLoose {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoLoose ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem decomposeFormula_noLoose {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoLoose ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoLoose.case (by simp)
  · exact AddsNoLoose.append (AddsNoLoose.case (by simp))
      (AddsNoLoose.case (by simp))

theorem rewriteObserved_noLoose {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem decomposeTermEq_noLoose {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem openExistsFormula_noLoose {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoLoose ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem chainUnique_noLoose [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem nodeEq_noLoose {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoLoose ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoLoose.case (by simp)
  · exact AddsNoLoose.nil

/-- **The cases of `solvePremise` keep the conjunct**: on a `KD` premise, the record of a step of
`irecv` (`stepRecord`), whose conclusion is its node's; on any other, the cases record nothing
loosely. -/
theorem solvePremise_tied [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsTied ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨_, rfl, looseTiedIn_append.mpr ⟨stepRecord_tiedIn _ _ _ ?_, (by simp : NoLoose _).tiedIn⟩⟩
    exact List.mem_append_left _ (List.mem_append_left _ (by simp [stepRecord]))
  · exact (solvePremiseBranches_noLoose registry _ _ _).tied

theorem edgeUnique_noLoose {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoLoose.nil | exact AddsNoLoose.case (by simp)

theorem solveAction_noLoose [RegistryEvidence registry] {s : TimeMetaId}
    {A : GActionPattern Sig} (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_noLoose registry _ _
  · exact actionOriginBranches_noLoose registry _ _

theorem splitNotBefore_noLoose {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoLoose.append (AddsNoLoose.case (by simp))
      (AddsNoLoose.case (by simp))
  · cases h

/-- The record of a step with its premises exploited: the record, then the exploitation. -/
theorem withExploit_stepRecord [RegistryEvidence registry] (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) (base : Nat) :
    withExploit registry (stepRecord lr σ d) base =
      stepRecord lr σ d ++ exploitPremises registry (Node.ofSubst lr σ) d base := rfl

/-- **The cases of `chainStep` keep the conjunct**: the end of the chain records nothing loosely,
and a step of a deconstruction rule is recorded with its conclusions (`stepRecord`), which are its
node's. -/
theorem chainStep_tied [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsTied ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · exact (AddsNoLoose.case (by simp)).tied c hc
    · cases hc
  · obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, ?_⟩
          rw [withExploit_stepRecord]
          refine looseTiedIn_cons.mpr ⟨(by simp : NoLoose _).tiedIn,
            looseTiedIn_append.mpr ⟨looseTiedIn_append.mpr ⟨looseTiedIn_append.mpr
              ⟨stepRecord_tiedIn _ _ _ (by simp [stepRecord]),
                (noLoose_exploitPremises _ _ _ _).tiedIn⟩,
              (noLoose_unifiedEquations _ _).tiedIn⟩, (by simp : NoLoose _).tiedIn⟩⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_noLoose {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by simp)

theorem kuImplicit_noLoose {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (noLoose_kuImplicitAdded _ _ _ _)

theorem kuUnion_noLoose {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (noLoose_kuImplicitAdded _ _ _ _)

theorem kuUnique_noLoose {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoLoose.case (by simp)
  · cases h

theorem kdUnique_noLoose {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoLoose.case (by simp)
  · cases h

theorem kdBeforeKu_noLoose {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNoLoose ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoLoose.case (by
    first
    | exact noLoose_coerceAtSlot _ _ _ _
    | exact noLoose_cons.mpr ⟨by simp, noLoose_coerceAtSlot _ _ _ _⟩)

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
    (hctx : LooseTied ctx) (hsub : ∀ c ∈ ctx, c ∈ C)
    (hρ : ∀ θ, Unifies θ C → ∀ m, (ρ m).eval θ = θ m) {Y : Ctx Sig}
    (hY : ∀ c ∈ Y, (∃ F s, Constraint.premiseAt F s ∈ ctx.expand ∧
        c = .premiseAt (F.subst ρ) s) ∨
      ∃ t s, Constraint.frPremise t s ∈ ctx.expand ∧ c = .frPremise (t.subst ρ) s) :
    LooseTiedIn C Y := by
  have key : ∀ F s, PremiseOfNode ctx F s → PremiseOfNode C (F.subst ρ) s := by
    intro F s ⟨n, P, hn, hP, hu⟩
    refine ⟨n, P, hsub _ hn, hP, fun θ hθ => ?_⟩
    rw [GFactPattern.eval_subst_of (hρ θ hθ)]
    exact hu θ (hθ.mono hsub)
  refine ⟨fun F' s hm => ?_, fun t' s hm => ?_, fun F' s hm => ?_, fun F' s hm => ?_⟩
  · rcases hY _ hm with ⟨F, s₀, hF, he⟩ | ⟨t, s₀, -, he⟩
    · cases he
      exact key F s (hctx.premiseAt_expand hF)
    · cases he
  · rcases hY _ hm with ⟨F, s₀, -, he⟩ | ⟨t, s₀, ht, he⟩
    · cases he
    · cases he
      exact key (.Fr t) s (hctx.frPremise_expand ht)
  · rcases hY _ hm with ⟨F, s₀, -, he⟩ | ⟨t, s₀, -, he⟩ <;> cases he
  · rcases hY _ hm with ⟨F, s₀, -, he⟩ | ⟨t, s₀, -, he⟩ <;> cases he

/-- **The cases of `splitEq` keep the conjunct**: the equal case restates the premises of the
expansion that mention `?a` with `?a` replaced by `?b`, which every solution of the case's
equation `?a = ?b` does not see; the other case adds a negated equation. -/
theorem splitEq_tied {a b : TermMetaId} (hctx : LooseTied ctx)
    (h : checkSplitEqReduction next ctx a b = some cases) : CasesTied cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine LooseTiedIn.append_self (looseTiedIn_cons.mpr ⟨?_, ?_⟩) hctx
      · exact (noLoose_cons.mpr ⟨rfl, noLoose_nil⟩).tiedIn
      · refine restated_tiedIn hctx (fun _ hc => List.mem_append_right _ hc)
          (fun θ hθ m => eval_metaSubst1 (hθ _ _ (List.mem_append_left _
            List.mem_cons_self)) m) fun d hd => ?_
        obtain ⟨c, hc, hcd⟩ := List.mem_filterMap.mp hd
        rcases copyWith_cases hcd with ⟨F, s, rfl, rfl⟩ | ⟨t, s, rfl, rfl⟩
        · exact .inl ⟨F, s, hc, rfl⟩
        · exact .inr ⟨t, s, hc, rfl⟩
    · exact LooseTiedIn.append_self (by simp [NoLoose.tiedIn]) hctx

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
theorem splitAtoms_tied {l r : Sig.GTermPattern} (hctx : LooseTied ctx)
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : CasesTied cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    simp only [assignmentBranch, Supply.case]
    refine LooseTiedIn.append_self (looseTiedIn_append.mpr
      ⟨looseTiedIn_append.mpr ⟨(by simp : NoLoose _).tiedIn, ?_⟩,
        (noLoose_flatMap fun _ _ => by simp).tiedIn⟩) hctx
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

theorem substitute_eq_factInState {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : Constraint.substitute T x t c = .factInState F' s) :
    ∃ F, c = .factInState F s ∧ F' = F.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.factInState.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩
  · split at h <;> cases h
  · split at h <;> cases h

theorem substitute_eq_conclusionAt {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : Constraint.substitute T x t c = .conclusionAt F' s) :
    ∃ F, c = .conclusionAt F s ∧ F' = F.subst (substAt x t) := by
  cases c <;> simp only [Constraint.substitute, reduceCtorEq, Constraint.conclusionAt.injEq] at h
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

/-- A conclusion of a node is the conclusion of its rule at the same place, under the node's
instance: of the node with its instance substituted too, under the substituted instance. -/
theorem conclusions_subst {ρ : TermMetaId → Sig.GTermPattern} {n : Node Sig}
    {P : GFactPattern Sig} (hP : P ∈ n.conclusions) :
    ∃ P₀ : GFactPattern Sig, P₀.subst (n.subst ρ).σ ∈ (n.subst ρ).conclusions ∧
      P = P₀.subst n.σ := by
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  exact ⟨P₀, List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, rfl⟩

/-- **A substituted context, with the defining equation, keeps the conjunct**: a solution of its
equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; a premise recorded loosely and the premise of its node are substituted
alike. -/
theorem tied_substitute {x : TermMetaId} {t : Sig.GTermPattern} {Y : Ctx Sig}
    (hY : NoLoose Y) (hctx : LooseTied ctx)
    (hdef : ∀ θ, Unifies θ (Y ++ ctx.map (Constraint.substitute registry.theory x t)) →
      θ x = t.eval θ) :
    LooseTied (Y ++ ctx.map (Constraint.substitute registry.theory x t)) := by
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
  -- the conclusion of a node, substituted with the node
  have keyC : ∀ F s, ConclusionOfNode ctx F s →
      ConclusionOfNode C (F.subst (substAt x t)) s := by
    intro F s ⟨n, P, hn, hP, hu⟩
    obtain ⟨P₀, hP₀, rfl⟩ := conclusions_subst (ρ := substAt x t) hP
    refine ⟨_, _, hmem _ hn, hP₀, fun θ hθ => ?_⟩
    have hρ := eval_substAt (hdef θ hθ)
    rw [GFactPattern.eval_subst_of hρ, Node.eval_fact_subst hρ]
    exact hu θ (hU θ hθ)
  refine ⟨fun F' s hm => ?_, fun n' s hm => ?_, fun F' s hm => ?_, fun F' s hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hY.not_premiseAt F' s)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := substitute_eq_premiseAt hce
      exact key F s (hctx.premiseAt F s hc)
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hY.not_frPremise n' s)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      obtain ⟨n, rfl, rfl⟩ := substitute_eq_frPremise hce
      exact key (.Fr n) s (hctx.frPremise n s hc)
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hY.not_factInState F' s)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := substitute_eq_factInState hce
      exact key F s (hctx.factInState F s hc)
  · rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hY.not_conclusionAt F' s)
    · obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := substitute_eq_conclusionAt hce
      exact keyC F s (hctx.conclusionAt F s hc)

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

theorem substitute_tied {x : TermMetaId} {t : Sig.GTermPattern} (hctx : LooseTied ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesTied cases := by
  unfold checkSubstituteReduction at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      cases h
      intro c hc
      rw [List.mem_singleton.mp hc]
      refine tied_substitute registry (Y := []) noLoose_nil hctx fun θ hθ => ?_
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

theorem replaceP_eq_factInState {p q : Sig.GTermPattern} {c : Constraint Sig}
    {F' : GFactPattern Sig} {s : TimeMetaId} (h : Constraint.replaceP p q c = .factInState F' s) :
    ∃ F, c = .factInState F s ∧ F' = F.replaceP p q := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | factInState F s₀ =>
      simp only [Constraint.replaceP, Constraint.factInState.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.replaceP] at h

theorem replaceP_eq_conclusionAt {p q : Sig.GTermPattern} {c : Constraint Sig}
    {F' : GFactPattern Sig} {s : TimeMetaId} (h : Constraint.replaceP p q c = .conclusionAt F' s) :
    ∃ F, c = .conclusionAt F s ∧ F' = F.replaceP p q := by
  cases c with
  | termCondition c => cases c <;> simp [Constraint.replaceP] at h
  | conclusionAt F s₀ =>
      simp only [Constraint.replaceP, Constraint.conclusionAt.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl⟩
  | _ => simp [Constraint.replaceP] at h

/-- **A rewriting of a context without destructors, over a structural carrier, keeps the
conjunct**: it rewrites a pattern without destructors into one equal to it as an open term
(`openEq`), so of the same value under every valuation (`eval_eq_of_openEq`), and a pattern with
a destructor occurs nowhere.  A premise recorded loosely and the instance of its node are
rewritten, each into patterns of the same values. -/
theorem normalize_tied (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx) (hctx : LooseTied ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataPasses ShapeTest.scope = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesTied cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    -- the rewriting keeps the value of every pattern and fact without destructors
    have hval := GTermPattern.eval_replaceP_of_scope hT hpq hc.2
    have hvalF := GFactPattern.eval_replaceP_of_scope hT hpq hc.2
    set R := Constraint.replaceP p q
    have hmem : ∀ c ∈ ctx, R c ∈ ctx.map R := fun c hc => List.mem_map_of_mem hc
    have hU : ∀ θ, Unifies θ (ctx.map R) → Unifies θ ctx := fun θ hθ a b hm => by
      have hab := hsh _ hm
      simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
        Bool.and_eq_true] at hab
      have := hθ (a.replaceP p q) (b.replaceP p q) (hmem _ hm)
      rwa [hval θ a hab.1, hval θ b hab.2] at this
    have hinst : ∀ s n, Constraint.node s n ∈ ctx → ∀ θ, ∀ P ∈ n.inst,
        (P.replaceP p q).eval θ = P.eval θ := fun s n hn θ P hP => by
      exact hval θ P ((Node.passes_iff.mp (hsh _ hn)).2 P hP)
    -- the premise of a node, rewritten with the node
    have key : ∀ F s, F.passes ShapeTest.scope = true → PremiseOfNode ctx F s →
        PremiseOfNode (ctx.map R) (F.replaceP p q) s := by
      intro F s hF ⟨n, P, hn, hP, hu⟩
      obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
      refine ⟨n.replaceP p q, P₀.subst (n.replaceP p q).σ, hmem _ hn,
        List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, fun θ hθ => ?_⟩
      rw [hvalF θ F hF, Node.eval_fact_replaceP n (hinst s n hn θ)]
      exact hu θ (hU θ hθ)
    -- the conclusion of a node, rewritten with the node
    have keyC : ∀ F s, F.passes ShapeTest.scope = true → ConclusionOfNode ctx F s →
        ConclusionOfNode (ctx.map R) (F.replaceP p q) s := by
      intro F s hF ⟨n, P, hn, hP, hu⟩
      obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
      refine ⟨n.replaceP p q, P₀.subst (n.replaceP p q).σ, hmem _ hn,
        List.mem_map.mpr ⟨P₀, hP₀, rfl⟩, fun θ hθ => ?_⟩
      rw [hvalF θ F hF, Node.eval_fact_replaceP n (hinst s n hn θ)]
      exact hu θ (hU θ hθ)
    intro c hc
    rw [List.mem_singleton.mp hc]
    refine ⟨fun F' s hm => ?_, fun n' s hm => ?_, fun F' s hm => ?_, fun F' s hm => ?_⟩
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := replaceP_eq_premiseAt hde
      exact key F s (hsh _ hd) (hctx.premiseAt F s hd)
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      obtain ⟨n, rfl, rfl⟩ := replaceP_eq_frPremise hde
      exact key (.Fr n) s (hsh _ hd) (hctx.frPremise n s hd)
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := replaceP_eq_factInState hde
      exact key F s (hsh _ hd) (hctx.factInState F s hd)
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      obtain ⟨F, rfl, rfl⟩ := replaceP_eq_conclusionAt hde
      exact keyC F s (hsh _ hd) (hctx.conclusionAt F s hd)
  · cases h

/-- **A premise of a node stays one under a rewriting**, of a context without destructors over
a structural carrier, for a fact without destructors: the rewriting keeps the value of every
pattern without destructors (`eval_eq_of_openEq`), so a solution of the rewritten context's
equations solves the context's, and the node's premise is rewritten with the node. -/
theorem PremiseOfNode.normalize (hT : registry.theory.constructorStructural = true)
    (hsh : Passes ShapeTest.scope ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataPasses ShapeTest.scope = true)
    (hc : (q.metas.all (p.metas.contains ·) && openEq registry.theory p q) = true)
    {F : GFactPattern Sig} {s : TimeMetaId} (hF : F.passes ShapeTest.scope = true)
    (h : PremiseOfNode ctx F s) :
    PremiseOfNode (ctx.map (Constraint.replaceP p q)) (F.replaceP p q) s := by
  simp only [Bool.and_eq_true] at hc
  have hval := GTermPattern.eval_replaceP_of_scope hT hpq hc.2
  have hvalF := GFactPattern.eval_replaceP_of_scope hT hpq hc.2
  set R := Constraint.replaceP p q
  have hmem : ∀ c ∈ ctx, R c ∈ ctx.map R := fun c hc => List.mem_map_of_mem hc
  have hU : ∀ θ, Unifies θ (ctx.map R) → Unifies θ ctx := fun θ hθ a b hm => by
    have hab := hsh _ hm
    simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
      Bool.and_eq_true] at hab
    have := hθ (a.replaceP p q) (b.replaceP p q) (hmem _ hm)
    rwa [hval θ a hab.1, hval θ b hab.2] at this
  have hinst : ∀ s n, Constraint.node s n ∈ ctx → ∀ θ, ∀ P ∈ n.inst,
      (P.replaceP p q).eval θ = P.eval θ := fun s n hn θ P hP => by
    exact hval θ P ((Node.passes_iff.mp (hsh _ hn)).2 P hP)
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
  ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ ∀ leaf ∈ e.cases, LooseTied leaf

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

theorem rename_eq_factInState {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : c.rename σ ρ = .factInState F' s) :
    ∃ F s₀, c = .factInState F s₀ ∧ ρ s₀ = s ∧ F' = F.subst σ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.factInState.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem rename_eq_conclusionAt {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    {c : Constraint Sig} {F' : GFactPattern Sig} {s : TimeMetaId}
    (h : c.rename σ ρ = .conclusionAt F' s) :
    ∃ F s₀, c = .conclusionAt F s₀ ∧ ρ s₀ = s ∧ F' = F.subst σ := by
  cases c <;> simp only [Constraint.rename, reduceCtorEq, Constraint.conclusionAt.injEq] at h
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

/-- The conclusion of a node at a position is its list's. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Node.conclusion?_eq_getElem? (n : Node Sig)
    (k : Nat) : n.conclusion? k = n.conclusions[k]? := by
  simp [Node.conclusion?, Node.conclusions, List.getElem?_map]

/-- **The conclusions of a renamed node are its conclusions, renamed** (`Constraint.rename`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.Node.conclusions_rename (n : Node Sig)
    (σ : TermMetaId → Sig.GTermPattern) {P : GFactPattern Sig} (hP : P ∈ n.conclusions) :
    P.subst σ ∈ (Node.ofSubst n.rule fun m => (n.σ m).subst σ).conclusions := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hP
  have h₂ := Node.conclusion?_rename n σ k
  rw [Node.conclusion?_eq_getElem?, Node.conclusion?_eq_getElem?, hk] at h₂
  exact List.mem_iff_getElem?.mpr ⟨k, h₂⟩

/-- **A case of an entry keeps the conjunct**, where the entry's leaf does and its goal has no
constraint but formulas: the case renames the leaf's nodes and premises alike, keeps every node
and premise, and leaves out only constraints of the goal, renamed, which the using context has
(`SourceEntry.goalAt`).  A solution of the case gives, through the renaming, a solution of the
leaf. -/
theorem tiedIn_caseAt (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {e : SourceEntry Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : e.goal.formulasAndSortsB = true) (hgoalAt : e.goalAt registry ctx u = true)
    (hleaf : LooseTied leaf) :
    LooseTiedIn (((leaf.map (e.renameAt next u)).filter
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
  -- the premise of a node, renamed with the node
  have key : ∀ F s₀, PremiseOfNode leaf F s₀ → PremiseOfNode (X ++ ctx) (F.subst σ) (ρ s₀) := by
    intro F s₀ ⟨n, P, hn, hP, hu⟩
    refine ⟨_, P.subst σ, List.mem_append_left _ (hkeep _ hn rfl), Node.premises_rename n σ hP,
      fun θ hθ => ?_⟩
    rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
    exact hu _ (hU θ hθ)
  -- the conclusion of a node, renamed with the node
  have keyC : ∀ F s₀, ConclusionOfNode leaf F s₀ →
      ConclusionOfNode (X ++ ctx) (F.subst σ) (ρ s₀) := by
    intro F s₀ ⟨n, P, hn, hP, hu⟩
    refine ⟨_, P.subst σ, List.mem_append_left _ (hkeep _ hn rfl),
      Node.conclusions_rename n σ hP, fun θ hθ => ?_⟩
    rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
    exact hu _ (hU θ hθ)
  refine ⟨fun F' s hm => ?_, fun n' s hm => ?_, fun F' s hm => ?_, fun F' s hm => ?_⟩
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    obtain ⟨F, s₀, rfl, rfl, rfl⟩ := rename_eq_premiseAt (hren c ▸ hce)
    exact key F s₀ (hleaf.premiseAt F s₀ hc)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    obtain ⟨n, s₀, rfl, rfl, rfl⟩ := rename_eq_frPremise (hren c ▸ hce)
    exact key (.Fr n) s₀ (hleaf.frPremise n s₀ hc)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    obtain ⟨F, s₀, rfl, rfl, rfl⟩ := rename_eq_factInState (hren c ▸ hce)
    exact key F s₀ (hleaf.factInState F s₀ hc)
  · obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
    obtain ⟨F, s₀, rfl, rfl, rfl⟩ := rename_eq_conclusionAt (hren c ▸ hce)
    exact keyC F s₀ (hleaf.conclusionAt F s₀ hc)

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
    (hg : registry.theory.groups = []) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hsh : Passes ShapeTest.scope ctx)
    (hctx : LooseTied ctx) (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFrom registry next ctx r = some cases) : CasesTied cases := by
  cases r with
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
  | normalize p q => exact normalize_tied registry hT hsh hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_noLoose registry h).tied.cases hctx
  | openExistsAction φ => exact (openExistsAction_noLoose h).tied.cases hctx
  | decomposeFormula φ => exact (decomposeFormula_noLoose h).tied.cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_noLoose h).tied.cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_noLoose registry h).tied.cases hctx
  | openExistsFormula φ => exact (openExistsFormula_noLoose h).tied.cases hctx
  | chainUnique A n chain off => exact (chainUnique_noLoose registry h).tied.cases hctx
  | splitEq a b => exact splitEq_tied hctx h
  | consumerCollide n chain off =>
      exact (consumerCollide_noLoose registry h).tied.cases hctx
  | splitAtoms l r => exact splitAtoms_tied registry hctx h
  | instantiate φ σ ρ => exact (instantiate_noLoose registry h).tied.cases hctx
  | openExistsMsg φ => exact (openExistsMsg_noLoose h).tied.cases hctx
  | splitNotBefore i j => exact (splitNotBefore_noLoose h).tied.cases hctx
  | nodeEq s t => exact (nodeEq_noLoose h).tied.cases hctx
  | solvePremise t l => exact (solvePremise_tied registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_noLoose h).tied.cases hctx
  | solveAction s A => exact (solveAction_noLoose registry h).tied.cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_noLoose registry h).tied.cases hctx
  | chainStep s k t l => exact (chainStep_tied registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep keeps the conjunct**, with the
conditions of `checkReductionFrom_tied`, where the source table's leaves keep it. -/
theorem checkReductionFromR_tied (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = [])
    (D : CriteriaData Sig) (ht : TableTied D.table) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hsh : Passes ShapeTest.scope ctx)
    (hctx : LooseTied ctx) (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromR registry D next ctx r = some cases) : CasesTied cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_noLoose registry h).tied.cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_noLoose registry hi).tied.cases hctx
  | kuUnique t i j => exact (kuUnique_noLoose registry h).tied.cases hctx
  | kdUnique t i j => exact (kdUnique_noLoose registry h).tied.cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_noLoose registry h).tied.cases hctx
  | constructionNormal s => exact absurd ⟨hv, hg⟩ (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_noLoose registry h).tied.cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_tied registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_tied registry hT hv hg hsh hctx hr h

/-! ## The contexts the checker reaches -/

/-- A context without constraints but formulas and sort conditions records nothing loosely. -/
theorem looseTied_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    LooseTied ctx :=
  NoLoose.tiedIn fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaOrSort]

/-- **Every fact a context the checker reaches records loosely is a fact of a node at its slot**,
under every solution of its equations (`LooseTied`), over a structural carrier without a table of
variants and without a group, from a seed that keeps the conjunct, where no context the checker
reaches applies a destructor (`Invariant.shape`) and the source table's leaves keep it.  It
holds for any sources and criteria data. -/
theorem Reached.looseTied {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hseed : LooseTied ctx₀) (hD : GraphTable D table)
    (ht : TableTied table)
    (hsh : ∀ ctx, Reached registry D ctx₀ ctx → Passes ShapeTest.scope ctx)
    (h : Reached registry D ctx₀ ctx) : LooseTied ctx := by
  induction h with
  | seed => exact hseed
  | step hr hd _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_tied registry hT hv hg
        (D.withTable table) ht (hsh _ hr) ih hd hcs _ hc

end Tamalean.Core.Refutation.Search
