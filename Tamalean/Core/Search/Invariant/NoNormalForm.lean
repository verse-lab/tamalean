import Tamalean.Core.Search.Invariant.NoDestructor

/-!
# No context the checker reaches has a normal-form condition, without a table of variants

A normal-form condition (`Constraint.irreducible`, or `Constraint.irreducibleAC` up to the
arrangement of AC factors) is added only by the variant splits (`variants`, `defVariants`,
`sortVariants`), for a symbol the carrier has a table of variants for, and by the marking of a
construction node (`constructionNormal`), which only a carrier with such a table admits.  So over
a carrier without one, no context the checker reaches from a seed without such a condition has
one (`Reached.noNormalForm`), where the source table's leaves have none (`TableNoNormalForm`).

The proof has the shape of the one for the steps a context records loosely (`NoRule.lean`): one
syntactic lemma per checker.  A case puts constraints in front of the context none of which is a
normal-form condition (`AddsNoIrreducible`), or substitutes, rewrites, renames or drops
constraints of the context, which keeps a normal-form condition one and makes no other
constraint one; the variant splits accept nothing without a table.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is a normal-form condition (`irreducible`, or `irreducibleAC` up to the
arrangement of AC factors). -/
def Constraint.isIrreducible : Constraint Sig → Bool
  | .irreducible _ | .irreducibleAC _ => true
  | _ => false

@[simp] theorem Constraint.isIrreducible_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).isIrreducible = false := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.isIrreducible_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx s t : Constraint Sig).isIrreducible = false := by
  unfold Constraint.neIdx
  split <;> rfl

@[simp] theorem Constraint.isIrreducible_adjacent (s t k : TimeMetaId) :
    (Constraint.adjacent s t k : Constraint Sig).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_termCondition
    (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.edge s k t l : Constraint Sig).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.chain s k t l : Constraint Sig).isIrreducible = false := rfl

@[simp] theorem Constraint.isIrreducible_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).isIrreducible = true := rfl

@[simp] theorem Constraint.isIrreducible_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).isIrreducible = true := rfl

/-- Substituting a definition keeps a normal-form condition one, and makes no other constraint
one. -/
@[simp] theorem Constraint.isIrreducible_substitute (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isIrreducible = c.isIrreducible := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- Rewriting a term keeps a normal-form condition one, and makes no other constraint one. -/
@[simp] theorem Constraint.isIrreducible_replaceP (p q : Sig.GTermPattern) (c : Constraint Sig) :
    (c.replaceP p q).isIrreducible = c.isIrreducible := by
  cases c with
  | termCondition c => cases c <;> rfl
  | _ => rfl

/-- Renaming keeps a normal-form condition one, and makes no other constraint one. -/
@[simp] theorem Constraint.isIrreducible_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isIrreducible = c.isIrreducible := by
  cases c <;> rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts without a normal-form condition -/

/-- **No normal-form condition** (`Constraint.irreducible`, `Constraint.irreducibleAC`): only
the variants of a symbol with a table of variants add one, and the marking of a construction
node, which a carrier with such a table admits. -/
def NoNormalFormCondition (ctx : Ctx Sig) : Prop :=
  ∀ p, Constraint.irreducible p ∉ ctx ∧ Constraint.irreducibleAC p ∉ ctx

/-- **No constraint of `X` is a normal-form condition.** -/
def NoIrreducible (X : Ctx Sig) : Prop := ∀ c ∈ X, c.isIrreducible = false

theorem NoIrreducible.noNormalFormCondition {X : Ctx Sig} (h : NoIrreducible X) :
    NoNormalFormCondition X := fun _ =>
  ⟨fun hp => by have := h _ hp; simp at this, fun hp => by have := h _ hp; simp at this⟩

/-- The scope's test on a seed, that it has no constraint but formulas (`Ctx.formulasOnlyB`),
gives `NoIrreducible`. -/
theorem noIrreducible_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    NoIrreducible ctx := fun c hc => by
  have := List.all_eq_true.mp h c hc
  cases c <;> simp_all [Constraint.isFormula]

@[simp] theorem noIrreducible_nil : NoIrreducible ([] : Ctx Sig) := nofun

@[simp] theorem noIrreducible_cons {c : Constraint Sig} {X : Ctx Sig} :
    NoIrreducible (c :: X) ↔ c.isIrreducible = false ∧ NoIrreducible X :=
  List.forall_mem_cons

@[simp] theorem noIrreducible_append {X Y : Ctx Sig} :
    NoIrreducible (X ++ Y) ↔ NoIrreducible X ∧ NoIrreducible Y :=
  List.forall_mem_append

@[simp] theorem noIrreducible_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    NoIrreducible (L.map f) ↔ ∀ a ∈ L, (f a).isIrreducible = false :=
  List.forall_mem_map

theorem noIrreducible_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.isIrreducible = false) :
    NoIrreducible (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem noIrreducible_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, NoIrreducible (f a)) : NoIrreducible (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem noIrreducible_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : NoIrreducible A)
    (hB : NoIrreducible B) : NoIrreducible (if c then A else B) := by
  split <;> assumption

theorem NoIrreducible.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : NoIrreducible X) :
    NoIrreducible (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

/-- A map that keeps a normal-form condition one, and makes no other constraint one, keeps a
context without one. -/
theorem NoIrreducible.map {X : Ctx Sig} {f : Constraint Sig → Constraint Sig}
    (hf : ∀ c, (f c).isIrreducible = c.isIrreducible) (h : NoIrreducible X) :
    NoIrreducible (X.map f) :=
  noIrreducible_map.mpr fun c hc => (hf c).trans (h c hc)

/-! ## The constraints the reductions add -/

theorem noIrreducible_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : NoIrreducible (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem noIrreducible_unifiedEquations (u : Unified Sig) (off : Nat) :
    NoIrreducible (u.equations off) :=
  noIrreducible_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem noIrreducible_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : NoIrreducible (unifiedRuleBody lr u off p) :=
  noIrreducible_append.mpr ⟨noIrreducible_matchedRuleBody _ _ _ _,
    noIrreducible_unifiedEquations _ _⟩

theorem noIrreducible_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    NoIrreducible (exploitPremises registry n s base) := by
  refine noIrreducible_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine noIrreducible_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem noIrreducible_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NoIrreducible body) (base : Nat) :
    NoIrreducible (withExploit registry body base) := by
  unfold withExploit
  split
  · exact noIrreducible_append.mpr ⟨h, noIrreducible_exploitPremises _ _ _ _⟩
  · exact h

theorem noIrreducible_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) : NoIrreducible (stepRecord lr σ d) := by
  simp [stepRecord]

theorem noIrreducible_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), NoIrreducible (kuImplicitAdded c j k as)
  | _, [] => noIrreducible_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, noIrreducible_cons, Constraint.isIrreducible_observed,
        Constraint.isIrreducible_ltIdx, true_and]
      exact noIrreducible_kuImplicitAdded c j (k + 1) as

theorem noIrreducible_coerceAtSlot (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    NoIrreducible (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem noIrreducible_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NoIrreducible (FactSourceCase.materializeFrom q k Fs)
  | _, [] => noIrreducible_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, noIrreducible_cons,
        Constraint.isIrreducible_factInState, Constraint.isIrreducible_ltIdx, true_and]
      exact noIrreducible_materializeFrom q (k + 1) Fs

theorem noIrreducible_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      NoIrreducible (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => noIrreducible_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, noIrreducible_cons,
        Constraint.isIrreducible_conclusionAt, Constraint.isIrreducible_ltIdx, true_and]
      exact noIrreducible_materializeConcluded q (k + 1) Fs

/-- **A source case adds no normal-form condition**: what it adds are facts in a state,
recorded conclusions, equations and the node of the step that builds its fact. -/
theorem _root_.Tamalean.Core.FactSourceCase.noIrreducible_added (sc : FactSourceCase Sig)
    (q : TimeMetaId) (k : Nat) : NoIrreducible (sc.added q k) := by
  simp only [FactSourceCase.added, noIrreducible_append, noIrreducible_map,
    Constraint.isIrreducible_eqTerm, implies_true, true_and]
  refine ⟨⟨noIrreducible_materializeFrom _ _ _, noIrreducible_materializeConcluded _ _ _⟩, ?_⟩
  cases sc.built with
  | none => exact noIrreducible_nil
  | some n => simp [FactSourceCase.materializeBuilt, nodeBody]

/-- **A source case, as the checker adds it** (`FactSourceCase.checked`): its materialization
(`FactSourceCase.noIrreducible_added`), and the exploitation of its building step's premises. -/
theorem _root_.Tamalean.Core.FactSourceCase.noIrreducible_checked (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) :
    NoIrreducible (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (FactSourceCase.noIrreducible_added sc q k) fun s nd _ =>
    noIrreducible_exploitPremises registry nd s _

/-! ## Each reduction keeps a context without a normal-form condition -/

/-- **Every case puts constraints in front of the context, none of them a normal-form
condition.** -/
def AddsNoIrreducible (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NoIrreducible X

theorem AddsNoIrreducible.case {ctx X : Ctx Sig} {next : Supply} (h : NoIrreducible X) :
    AddsNoIrreducible ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsNoIrreducible.nil {ctx : Ctx Sig} : AddsNoIrreducible ctx [] := nofun

theorem AddsNoIrreducible.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNoIrreducible ctx A) (hB : AddsNoIrreducible ctx B) :
    AddsNoIrreducible ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **No case of a reduction has a normal-form condition.** -/
def CasesNoIrreducible (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NoIrreducible c.2

theorem AddsNoIrreducible.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNoIrreducible ctx cases) (hctx : NoIrreducible ctx) : CasesNoIrreducible cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact noIrreducible_append.mpr ⟨hnd, hctx⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_isIrreducible {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.isIrreducible = false := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_isIrreducible {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.isIrreducible = false := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_noIrreducible [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsNoIrreducible ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, noIrreducible_withExploit _ (noIrreducible_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_noIrreducible (n : Node Sig) (A : GActionPattern Sig) :
    AddsNoIrreducible ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_noIrreducible [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoIrreducible ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noIrreducible_cons.mpr ⟨rfl, noIrreducible_withExploit _
        (noIrreducible_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem solvePremiseBranches_noIrreducible [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsNoIrreducible ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, noIrreducible_cons.mpr ⟨rfl, noIrreducible_withExploit _
        (noIrreducible_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem producerCases_noIrreducible [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsNoIrreducible ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, FactSourceCase.noIrreducible_checked registry _ _ _⟩
    · exact producerBranches_noIrreducible registry refs F slot
  · exact producerBranches_noIrreducible registry refs F slot

theorem freshUnique_noIrreducible [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem splitEq_noIrreducible {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, noIrreducible_cons.mpr ⟨rfl,
        noIrreducible_filterMap fun _ _ _ hd => copyWith_isIrreducible hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_noIrreducible [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem splitAtoms_noIrreducible {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [noIrreducible_append]
    refine ⟨⟨by simp, noIrreducible_filterMap fun _ _ _ hd => copyAssigned_isIrreducible hd⟩,
      noIrreducible_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_noIrreducible {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact AddsNoIrreducible.nil | exact AddsNoIrreducible.case (by simp)

theorem openExistsMsg_noIrreducible {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact AddsNoIrreducible.case (by
    simp only [noIrreducible_cons, Constraint.isIrreducible_formula, true_and]
    unfold sortConditions
    split <;> simp)

theorem kuLog_noIrreducible [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem kuFact_noIrreducible [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsNoIrreducible ctx cases :=
        by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem inLog_noIrreducible [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem producer_noIrreducible [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : AddsNoIrreducible ctx
        cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_noIrreducible registry refs F _
  · cases h

theorem producerAt_noIrreducible [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_noIrreducible registry refs F _
  · cases h

theorem openExistsAction_noIrreducible {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem decomposeFormula_noIrreducible {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoIrreducible.case (by simp)
  · exact AddsNoIrreducible.append (AddsNoIrreducible.case (by simp)) (AddsNoIrreducible.case
    (by simp))

theorem rewriteObserved_noIrreducible {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem rewriteFact_noIrreducible {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem decomposeTermEq_noIrreducible {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem openExistsFormula_noIrreducible {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem chainUnique_noIrreducible [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem nodeEq_noIrreducible {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoIrreducible.case (by simp)
  · exact AddsNoIrreducible.nil

theorem solvePremise_noIrreducible [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsNoIrreducible.case (noIrreducible_append.mpr ⟨noIrreducible_stepRecord _ _ _,
    by simp⟩)
  · exact solvePremiseBranches_noIrreducible registry _ _ _

theorem edgeUnique_noIrreducible {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsNoIrreducible.nil | exact AddsNoIrreducible.case (by simp)

theorem solveAction_noIrreducible [RegistryEvidence registry] {s : TimeMetaId}
    {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : AddsNoIrreducible ctx
        cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_noIrreducible registry _ _
  · exact actionOriginBranches_noIrreducible registry _ _

theorem splitNotBefore_noIrreducible {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNoIrreducible ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsNoIrreducible.append (AddsNoIrreducible.case (by simp)) (AddsNoIrreducible.case
        (by simp))
  · cases h

theorem chainStep_noIrreducible [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsNoIrreducible.append ?_ ?_
  · split
    · exact AddsNoIrreducible.case (by simp)
    · exact AddsNoIrreducible.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, noIrreducible_cons.mpr ⟨rfl,
            noIrreducible_append.mpr ⟨noIrreducible_append.mpr
            ⟨noIrreducible_withExploit _ (noIrreducible_stepRecord _ _ _) _,
              noIrreducible_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_noIrreducible {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (by simp)

theorem kuImplicit_noIrreducible {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (noIrreducible_kuImplicitAdded _ _ _ _)

theorem kuUnion_noIrreducible {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (noIrreducible_kuImplicitAdded _ _ _ _)

theorem kuUnique_noIrreducible {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsNoIrreducible.case (by simp)
  · cases h

theorem kdUnique_noIrreducible {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsNoIrreducible.case (by simp)
  · cases h

theorem kdBeforeKu_noIrreducible {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNoIrreducible ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsNoIrreducible.case (noIrreducible_cons.mpr ⟨by simp,
    noIrreducible_coerceAtSlot _ _ _ _⟩)


theorem substitute_noIrreducible {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : NoIrreducible ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNoIrreducible cases := by
  have hY := hctx.map (Constraint.isIrreducible_substitute registry.theory x t)
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hY
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact noIrreducible_append.mpr ⟨by simp, hY⟩

theorem solveFor_noIrreducible {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : NoIrreducible ctx)
    (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesNoIrreducible cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact noIrreducible_append.mpr ⟨by simp, hctx.filter _⟩
  · cases h

theorem normalize_noIrreducible {p q : Sig.GTermPattern} (hctx : NoIrreducible ctx)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNoIrreducible cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact hctx.map (Constraint.isIrreducible_replaceP p q)
  · cases h

end Checkers

/-- **The leaves of a source table have no normal-form condition**: no leaf of the plan of any
entry, which a case renames into the using context, has one.  The empty table is so. -/
def TableNoNormalForm (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NoIrreducible leaf

theorem tableSolveActionCases?_noIrreducible (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {next : Supply} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} {table : List (SourceEntry Sig)}
        (ht : TableNoNormalForm table)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNoIrreducible ctx cases := by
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
      exact ⟨_, rfl, (((ht e he leaf hleaf).map
        (Constraint.isIrreducible_rename _ _)).filter _)⟩
    · cases hu
  · cases h

/-! ## Every reduction keeps a context without a normal-form condition -/

/-- **Every case of a reduction has no normal-form condition**, from a context that has none,
over a carrier without a table of variants. -/
theorem checkReductionFrom_noIrreducible (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hctx : NoIrreducible ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNoIrreducible cases := by
  cases r with
  | producer F => exact (producer_noIrreducible registry refs h).cases hctx
  | producerAt F slot => exact (producerAt_noIrreducible registry refs h).cases hctx
  | substitute x t => exact substitute_noIrreducible registry hctx h
  | solveFor l r x t => exact solveFor_noIrreducible registry hctx h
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
  | normalize p q => exact normalize_noIrreducible registry hctx h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_noIrreducible registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_noIrreducible h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_noIrreducible h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_noIrreducible h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_noIrreducible h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_noIrreducible registry h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_noIrreducible h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_noIrreducible registry h).cases hctx
  | splitEq a b => exact (splitEq_noIrreducible h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_noIrreducible registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_noIrreducible registry h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_noIrreducible registry h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_noIrreducible h).cases hctx
  | kuLog t s => exact (kuLog_noIrreducible registry h).cases hctx
  | kuFact t j => exact (kuFact_noIrreducible registry h).cases hctx
  | inLog t s => exact (inLog_noIrreducible registry h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_noIrreducible h).cases hctx
  | nodeEq s t => exact (nodeEq_noIrreducible h).cases hctx
  | solvePremise t l => exact (solvePremise_noIrreducible registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_noIrreducible h).cases hctx
  | solveAction s A => exact (solveAction_noIrreducible registry h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_noIrreducible registry h).cases hctx
  | chainStep s k t l => exact (chainStep_noIrreducible registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep has no normal-form
condition**, from a context that has none, over a carrier without a table of variants, where the
source table's leaves have none. -/
theorem checkReductionFromR_noIrreducible (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
        (ht : TableNoNormalForm D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NoIrreducible ctx) (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNoIrreducible cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_noIrreducible registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_noIrreducible registry hi).cases hctx
  | kuUnique t i j => exact (kuUnique_noIrreducible registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_noIrreducible registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_noIrreducible registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_noIrreducible registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_noIrreducible registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_noIrreducible registry hv refs hctx h

/-! ## The contexts the checker reaches -/

/-- **No constraint of a context the checker reaches is a normal-form condition**
(`NoIrreducible`, the form the induction carries), over a carrier without a table of variants,
from a seed without one and a source table whose leaves have none. -/
theorem Reached.noIrreducible {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hseed : NoIrreducible ctx₀) (ht : TableNoNormalForm D.table)
    (hv : registry.theory.variants = []) (h : Reached registry refs D ctx₀ ctx) :
    NoIrreducible ctx := by
  induction h with
  | seed => exact hseed
  | step _ _ _ _ hcs hc ih =>
      exact checkReductionFromR_noIrreducible registry hv refs D ht ih hcs _ hc

/-- **No context the checker reaches has a normal-form condition**, over a carrier without a
table of variants, from a seed without one and a source table whose leaves have none.  Every
case of a checked reduction keeps a context without one (`checkReductionFromR_noIrreducible`). -/
theorem Reached.noNormalForm {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hseed : NoIrreducible ctx₀) (ht : TableNoNormalForm D.table)
    (h : Reached registry refs D ctx₀ ctx) (hv : registry.theory.variants = []) :
    NoNormalFormCondition ctx :=
  (h.noIrreducible hseed ht hv).noNormalFormCondition

end Tamalean.Core.Refutation.Search
