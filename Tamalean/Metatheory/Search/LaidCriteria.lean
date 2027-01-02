module

public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Normalized.Constructible
import Tamalean.Metatheory.Search.LaidKD
import Tamalean.Metatheory.Search.LaidRules
import Tamalean.Metatheory.Search.GuardsObserved
public import Tamalean.Metatheory.Search.Invariant.Followed
import Tamalean.Metatheory.Search.VariableWalk
public import Tamalean.Metatheory.Search.FormulasHold
public import Tamalean.Metatheory.NonRedundant.DeconstructionFirst
public import Tamalean.Engine.Proof.Checker.RedundancyPairing
public import Tamalean.Engine.Proof.Checker.RedundancyFresh
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Proof.Checker.RedundancyPairingSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Search.EagerMoves
import Tamalean.Metatheory.Search.OrderMoves
import Tamalean.Metatheory.Search.SolvedFormSound
import Tamalean.Metatheory.Search.SteplessSupplied
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Search.ArgwiseMatch

/-!
# The trace read off a leaf meets the built-in criteria

The solved check's last condition decides the built-in criteria on the trace read off a leaf
(`Witness.nonRedundantB`).  This file proves them from the leaf's other conditions
(`SolvedLaid.nonRedundantB_of`): each criterion reduces "two steps of the trace with one value" to
"two patterns of the leaf one after the definitions", through the construction's faithful names
(`SolvedPre.res_eq_of_eval`), and then to a condition of the check or a closer.  The lemmas read
the construction's facts of the carrier (`TermFacts`), which each takes on its own: they are the
proof of the certificate's gap `CarrierGaps.trace` on a structural carrier, and what the gap's
residual case still asks over Diffie–Hellman (`TraceResidual`).  Pairing reads none of them, but
at a `coerce` whose premise collapses at a head where the carrier is not argument-wise
(`SolvedLaid.noTransparentCoerce_or_collapsed`), which no leaf without a move has
(`Search.not_coerceCollapsed`).  The `KD` merge reads none of them: the merges compare the
conclusions `KD` after the definitions in normal form, which two of one value share
(`SolvedLaid.normRes_eq_of_kd`, `SolvedLaid.kdMerged`).  Fresh names read none of them either: the
forbidden pattern reads the consuming premise in open normal form after the definitions, which has
no fresh name where the value has none (`normPat_freshFree_of_eval`, `SolvedLaid.kdFreshNamed`).
Deconstruction before construction reads them only at fresh names: it holds over the carrier's own
laws wherever it holds there (`SolvedLaid.deconstructionFirst_of_names`, `LaidDeconstruction.lean`).
That the trace replays and generates each fresh name once reads none of them
(`OpenReachable.nonRedundantB_eq_false`).  Of the model's rules they read what normal deduction's
requirements, part of the scope's criteria, say (`NormalDeduction.Requirements`): its registry is
split, and the rules that read `KD` are `coerce`, the destructions and the
deconstruction rules of the theory's symbols (`kd_alone_of_requirements`, `kd_reader_of_termFacts`);
with the construction's facts the theory has no symbol.

* **Where the steps come from** (`SolvedLaid.position_cases`): a step of the trace is an `fr` (in
  front, or a class's dummy step), the step of a node at a slot whose class is laid out there, or
  the attacker's derivation of the `KU` a class without a node observes (`kuStep`).
* **A `KU` the trace concludes is observed at a slot laid out there** (`SolvedLaid.ku_observed`):
  every rule that concludes a `KU` logs it, and the leaf observes what a node logs, and what a class
  without a node derives.
* **A `KD` the trace concludes is read by a later node** (`SolvedLaid.kd_consumed`): a step that
  concludes a `KD` is a node's that logs nothing and concludes nothing else (the registry is
  split), so an edge leaves it (`Invariant.followed`, the leaf's chains having ended or been
  unfolded), into a `KD` premise, which the leaf records in a state.

Then, criterion by criterion:
* **pairing**: a `coerce` of a transparent application is a node's, whose `KD` premise the leaf
  records: the forbidden pattern `illegalCoerce` closes the leaf, where the premise resolves to an
  application of a head at which the carrier is argument-wise, the value's head;
* **fresh names**: a `KD` of a term without a fresh name is read by a node that records it, and
  the open normal form of a pattern whose value has no fresh name has none and only public
  variables, since every other open variable gets a fresh name: the forbidden pattern `kdFresh`
  closes the leaf;
* **the `KU` merge**: two positions that conclude one `KU` observe it at two slots, of one term
  after the definitions, which the merges put in one class, laid out at one position;
* **deconstruction before construction, its second half**: a `KU` after a `KD` of one term is a
  `coerce`, or the term is transparent.  For an application, the `KD`'s reader records it in a
  state, and no ordering move is pending, so the step that logs the `KU` is a `coerce`
  (`kdBeforeKuMoves`); for a name, the readers of the `KD` pass it on, by destructions that
  conclude their own `KD` premise, to a `coerce` (`SolvedLaid.forward`), whose `KU` the merges put
  in the class of the later step.

* **the `KD` merge**: a position that concludes a `KD` is a node's, which concludes it at a slot
  laid out there, so two positions that conclude one `KD` have two nodes that conclude it, which
  the merges, reading every node's conclusions after the definitions in normal form, put in one
  class (`SolvedLaid.kd_unique`);
* **deconstruction before construction, its first half**: a `KD` after a `KU` of its term is a
  node's conclusion, and no ordering move is pending, so the leaf orders the `KD` first
  (`SolvedLaid.kdAfterKu`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Witness
open Tamalean.Engine Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The criteria between steps, by positions -/

/-- **The first half of deconstruction before construction**, for an ordered pair of steps: the
later step `b` concludes no `KD t` for a `KU t` the earlier step `a` concluded. -/
@[expose] def kdAfterKuPairB (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KU t => !b.conclusions.contains (.KD t)
    | _ => true

theorem pairwiseOrderedB_iff_pairwise {α : Type} (rel : α → α → Bool) :
    ∀ l : List α, pairwiseOrderedB rel l = true ↔ l.Pairwise fun a b => rel a b = true
  | [] => by simp [pairwiseOrderedB]
  | a :: l => by
      simp only [pairwiseOrderedB, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons,
        pairwiseOrderedB_iff_pairwise rel l]

/-- **A list is ordered pairwise by `rel`** where every two positions, the earlier first, are. -/
theorem pairwiseOrderedB_of_getElem? {α : Type} {rel : α → α → Bool} {l : List α}
    (h : ∀ (i j : Nat) (a b : α), i < j → l[i]? = some a → l[j]? = some b → rel a b = true) :
    pairwiseOrderedB rel l = true := by
  rw [pairwiseOrderedB_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

/-- Two positions of a list ordered pairwise by `rel`, the earlier first, are. -/
theorem pairwiseOrderedB_getElem? {α : Type} {rel : α → α → Bool} {l : List α}
    (h : pairwiseOrderedB rel l = true) {i j : Nat} {a b : α} (hij : i < j)
    (ha : l[i]? = some a) (hb : l[j]? = some b) : rel a b = true := by
  rw [pairwiseOrderedB_iff_pairwise, List.pairwise_iff_getElem] at h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h i j hi hj hij

/-- **Deconstruction before construction on a pair**, by its two halves. -/
theorem deconstructionFirstPairB_of {heads : List (Sig.FunSym × Nat)}
    {argwise : Sig.FunSym → Bool} {a b : StepView Sig}
    (h₁ : kdAfterKuPairB a b = true)
    (h₂ : ∀ t, GFact.KD t ∈ a.conclusions → GFact.KU t ∈ b.conclusions →
      b.rule = AttackerRules.coerce Sig ∨ transparentB heads t = true ∨
        nonArgwiseB argwise t = true) :
    deconstructionFirstPairB heads argwise a b = true := by
  simp only [kdAfterKuPairB, List.all_eq_true] at h₁
  simp only [deconstructionFirstPairB, List.all_eq_true]
  intro f hf
  have h₁f := h₁ f hf
  cases f with
  | KU t => exact h₁f
  | KD t =>
      by_cases hku : GFact.KU t ∈ b.conclusions
      · rcases h₂ t hf hku with hco | htr | hna
        · simp [hco]
        · simp [htr]
        · simp [hna]
      · simp [hku]
  | _ => rfl

end Tamalean.Metatheory.Witness

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
  {cert : Certificate Sig}

/-! ## Where the steps of the trace come from -/

/-- **The views of the trace read off a leaf are its steps'**, position by position, where every
step is of a rule of the registry. -/
theorem SolvedLaid.views_getElem? (h : SolvedLaid registry X cert) (j : Nat) :
    (views registry (laidTrace registry X cert))[j]? =
      (stepRuleAt? registry (laidTrace registry X cert) j).map
        fun p => stepView registry.theory p.1 p.2 := by
  rw [views, List.getElem?_map, getElem?_instances h.rules j, Option.map_map]
  rfl

/-- The time point of a slot that observes an action is its class's position. -/
theorem laidRealization_iv_observed {A : GActionPattern Sig} {s : TimeMetaId}
    (hs : Constraint.formula (.atom true (.action A s)) ∈ X) :
    (laidRealization registry X cert).iv s =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) s.val) :=
  laidRealization_iv (List.mem_flatMap.mpr ⟨_, hs, by
    simp [Constraint.freeSlots, NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
      TraceFormula.timeMetas]⟩)

/-- The time point of a node's slot is its class's position. -/
theorem laidRealization_iv_node {n : Checker.Node Sig} {s : TimeMetaId}
    (hs : Constraint.node s n ∈ X) :
    (laidRealization registry X cert).iv s =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) s.val) :=
  laidRealization_iv (List.mem_flatMap.mpr ⟨_, hs, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩)

/-- The time point of a slot where a node has a conclusion is its class's position. -/
theorem laidRealization_iv_hasConclusion {F : GFactPattern Sig} {s : TimeMetaId}
    (hs : X.hasConclusion F s = true) :
    (laidRealization registry X cert).iv s =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) s.val) :=
  let ⟨_, hn, _⟩ := AttackerMoves.exists_of_hasConclusion hs
  laidRealization_iv_node hn

/-- **A step of the trace read off a leaf** is an `fr` (in front, or a class's dummy step); the
step of a node, at its slot's time point, with its rule, and the values of its instance; or the
attacker's derivation (`kuStep`) of the `KU` a class without a node observes, at its slot's time
point. -/
theorem SolvedLaid.position_cases (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) :
    R = TextbookAttacker.fr Sig ∨
      (∃ s n, Constraint.node s n ∈ X ∧ (laidRealization registry X cert).iv s = j ∧
        R = n.rule ∧ ∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
          registry.theory.normTerm ((n.σ x).eval (valuation registry X))) ∨
      ∃ u s₀ t, Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X ∧
        (laidRealization registry X cert).iv s₀ = j ∧
        registry.theory.normTerm (u.eval (valuation registry X)) = t ∧
        st = SolvedForm.kuStep registry t ∧ registry.rules[(SolvedForm.kuStep registry t).rule]? = some R := by
  have hj₀ := hj
  unfold stepRuleAt? at hj
  obtain ⟨st', hst', hR⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨R', hR', he⟩ := Option.map_eq_some_iff.mp hR
  cases he
  rcases laidTrace_getElem?_cases hst' with ⟨-, hpre⟩ | ⟨r, hr, rfl, hcs⟩
  · obtain ⟨n, -, rfl⟩ := mem_prefixSteps hpre
    exact .inl (by simpa using ruleIndex_spec hR')
  · cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e =>
        obtain ⟨s₀, m, hm₀, hiv⟩ := h.node_of_find? hf
        obtain ⟨st₂, hst₂, hag⟩ := h.stepOfNode hm₀
        rw [hiv, hj₀] at hst₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hst₂
        obtain ⟨rfl, rfl⟩ := hst₂
        exact .inr (.inl ⟨s₀, m, hm₀, hiv, rfl, hag⟩)
    | none =>
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none =>
            rw [classStep_dummy hf hA] at hcs
            subst hcs
            exact .inl (dummyStep_rule hR')
        | some A =>
            obtain ⟨u, s₀, t, rfl, hs₀, hrep, hv, -, hk⟩ := h.stepless_kuStep hfaith hK hL hau hm
              hr hf hA
            rw [hk] at hcs
            subst hcs
            refine .inr (.inr ⟨u, s₀, t, hs₀, ?_, ku_evalT_term hv, rfl, hR'⟩)
            rw [laidRealization_iv_observed hs₀, hrep]

/-- **The attacker's derivation of a term is `pub`, `gen_fresh` or a construction rule**, which
concludes the `KU` it logs and nothing else, and is no `coerce`. -/
theorem kuStep_rule {t : Sig.GTerm} {R : GLawfulProtocolRule Sig}
    (hR : registry.rules[(SolvedForm.kuStep registry t).rule]? = some R) :
    R ≠ AttackerRules.coerce Sig ∧ ∀ ρ, ∀ f ∈ conclusionsOf registry.theory R ρ,
      ∃ t', f = .KU t' ∧ GAction.KU t' ∈ R.rule.actions.map (·.evalT registry.theory ρ) := by
  cases t with
  | metaVar e => exact e.elim
  | const c =>
      have hspec := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at hspec
      subst hspec
      refine ⟨fun h => absurd (congrArg (fun r => r.rule.name) h) (by
        simp [AttackerRules.pub, AttackerRules.coerce]), fun ρ f hf => ?_⟩
      simp only [conclusionsOf, AttackerRules.pub, List.map_cons, List.map_nil,
        List.mem_singleton] at hf
      subst hf
      simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
        GFact.mapTerms]
      exact ⟨_, rfl, by simp [AttackerRules.pub, GActionPattern.evalT, GAction.eval,
        registry.theory.normAction_eq, GAction.mapTerms]⟩
  | fresh n =>
      have hspec := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at hspec
      subst hspec
      refine ⟨fun h => absurd (congrArg (fun r => r.rule.name) h) (by
        simp [AttackerRules.genFresh, AttackerRules.coerce]), fun ρ f hf => ?_⟩
      simp only [conclusionsOf, AttackerRules.genFresh, List.map_cons, List.map_nil,
        List.mem_singleton] at hf
      subst hf
      simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
        GFact.mapTerms]
      exact ⟨_, rfl, by simp [AttackerRules.genFresh, GActionPattern.evalT,
        GAction.eval, registry.theory.normAction_eq, GAction.mapTerms]⟩
  | func g args =>
      have hspec := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at hspec
      refine ⟨fun h => ?_, fun ρ f hf => ?_⟩
      · have := congrArg (·.rule.premises) h
        simp only [hspec, AttackerRules.kuApplyRule, AttackerRules.coerce] at this
        cases hn : Sig.funArity g with
        | zero => rw [hn] at this; simp at this
        | succ k =>
            rw [hn] at this
            simp [List.range_succ_eq_map] at this
      · simp only [conclusionsOf, hspec, AttackerRules.kuApplyRule, List.map_cons, List.map_nil,
          List.mem_singleton] at hf
        subst hf
        simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
          GFact.mapTerms]
        exact ⟨_, rfl, by simp [hspec, AttackerRules.kuApplyRule, GActionPattern.evalT,
          GAction.eval, registry.theory.normAction_eq, GAction.mapTerms]⟩

/-- The labels of the trace read off a leaf are its steps', position by position, where every
step is of a rule of the registry. -/
theorem SolvedLaid.labelsD_getElem? (h : SolvedLaid registry X cert) (j : Nat) :
    (labelsD registry (laidTrace registry X cert))[j]? =
      (stepRuleAt? registry (laidTrace registry X cert) j).map
        fun p => (stepView registry.theory p.1 p.2).label := by
  rw [labelsD, List.getElem?_map, getElem?_instances h.rules j, Option.map_map]
  rfl

/-- A rule of the step at a position is a rule of the registry. -/
theorem mem_rules_of_stepRuleAt? {w : List (StepD Sig)} {j : Nat} {R : GLawfulProtocolRule Sig}
    {st : StepD Sig} (hj : stepRuleAt? registry w j = some (R, st)) : R ∈ registry.rules := by
  unfold stepRuleAt? at hj
  obtain ⟨st', -, hR⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨R', hR', he⟩ := Option.map_eq_some_iff.mp hR
  cases he
  exact List.mem_of_getElem? hR'

/-- **A rule that concludes a `KU` logs it**, under every valuation. -/
theorem ku_label_of_kuLogged (hkl : registry.kuLogged) {R : GLawfulProtocolRule Sig}
    (hR : R ∈ registry.rules) {ρ : Sig.TermValuation} {t : Sig.GTerm}
    (ht : GFact.KU t ∈ conclusionsOf registry.theory R ρ) :
    GAction.KU t ∈ R.rule.actions.map (·.evalT registry.theory ρ) := by
  obtain ⟨P, hP, hPt⟩ := List.mem_map.mp ht
  cases P with
  | KU p =>
      refine List.mem_map.mpr ⟨_, hkl R hR p hP, ?_⟩
      simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
        GFact.mapTerms, GFact.KU.injEq] at hPt
      simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
        GAction.mapTerms, hPt]
  | _ =>
      simp [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
        GFact.mapTerms] at hPt

/-- **A `KU` the trace read off a leaf concludes is observed at a slot laid out at its
position**, of a pattern whose value is its term: every rule that concludes a `KU` logs it; a
node's action is observed at its slot (`SolvedLaid.observed_of_node`); and the step of a class
without a node logs the `KU` the class observes, and nothing else
(`label_eq_of_attackerActionsAlone`). -/
theorem SolvedLaid.ku_observed (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) {t : Sig.GTerm}
    (ht : GFact.KU t ∈ conclusionsOf registry.theory R st.valuation) :
    ∃ u s, Constraint.formula (.atom true (.action (.KU u) s)) ∈ X ∧
      (laidRealization registry X cert).iv s = j ∧
      registry.theory.normTerm (u.eval (valuation registry X)) = t := by
  have hlab := ku_label_of_kuLogged hkl (mem_rules_of_stepRuleAt? hj) ht
  have hl : (labelsD registry (laidTrace registry X cert))[j]? =
      some (stepView registry.theory R st).label := by
    rw [h.labelsD_getElem?, hj]; rfl
  rcases h.position_cases hK hL hfaith hau hm hj with rfl | ⟨s, n, hn, hiv, rfl, -⟩ |
      ⟨u, s₀, t₀, hs₀, hiv, ht₀, rfl, -⟩
  · simp [conclusionsOf, TextbookAttacker.fr, GFactPattern.evalT, GFact.eval,
      registry.theory.normFact_eq, GFact.mapTerms] at ht
  · rw [← hiv] at hl
    obtain ⟨C, hC, hCv⟩ := h.observed_of_node hau hn hl hlab
    cases C with
    | KU u =>
        refine ⟨u, s, hC, hiv, ?_⟩
        simpa [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
          GAction.mapTerms] using hCv
    | _ =>
        simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
          GAction.mapTerms] at hCv
  · -- the class's step logs the `KU` it observes, and nothing else
    obtain ⟨R', st', hst', hmem⟩ := h.action_logged hs₀
    rw [hiv, hj] at hst'
    simp only [Option.some.injEq, Prod.mk.injEq] at hst'
    obtain ⟨rfl, rfl⟩ := hst'
    have hku : (GActionPattern.KU u).evalT registry.theory (valuation registry X) =
        .KU t₀ := by
      rw [← ht₀]
      simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
        GAction.mapTerms]
    rw [hku] at hmem
    have h1 := label_eq_of_attackerActionsAlone halone hl hmem (.inl ⟨t₀, rfl⟩)
    have h2 : GAction.KU t ∈ (stepView registry.theory R (SolvedForm.kuStep registry t₀)).label := hlab
    rw [h1, List.mem_singleton, GAction.KU.injEq] at h2
    exact ⟨u, s₀, hs₀, hiv, h2 ▸ ht₀⟩

/-- A view of the trace read off a leaf is the view of its step there. -/
theorem SolvedLaid.view_of_getElem? (h : SolvedLaid registry X cert) {j : Nat}
    {v : StepView Sig} (hv : (views registry (laidTrace registry X cert))[j]? = some v) :
    ∃ R st, stepRuleAt? registry (laidTrace registry X cert) j = some (R, st) ∧
      v = stepView registry.theory R st := by
  rw [h.views_getElem?] at hv
  obtain ⟨⟨R, st⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨R, st, hp, rfl⟩

/-- **One position of the trace read off a leaf concludes a `KU`**: two positions that conclude
it observe it at two slots of one class (`SolvedLaid.ku_observed`,
`SolvedPre.classRep_eq_of_ku`), laid out at one position. -/
theorem SolvedLaid.ku_unique (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {i j : Nat} {R₁ R₂ : GLawfulProtocolRule Sig} {st₁ st₂ : StepD Sig}
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (R₁, st₁))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R₂, st₂)) {t : Sig.GTerm}
    (ht₁ : GFact.KU t ∈ conclusionsOf registry.theory R₁ st₁.valuation)
    (ht₂ : GFact.KU t ∈ conclusionsOf registry.theory R₂ st₂.valuation) : i = j := by
  obtain ⟨u₁, s₁, hs₁, hiv₁, hv₁⟩ := h.ku_observed hK hL hfaith hau hm hkl halone hi ht₁
  obtain ⟨u₂, s₂, hs₂, hiv₂, hv₂⟩ := h.ku_observed hK hL hfaith hau hm hkl halone hj ht₂
  have hrep := h.classRep_eq_of_ku hfaith hK hL hm hs₁ hs₂
    (hv₁.trans hv₂.symm)
  rw [← hiv₁, ← hiv₂, laidRealization_iv_observed hs₁, laidRealization_iv_observed hs₂, hrep]

/-- An unfolded or ended chain leaves its start by an edge. -/
theorem edge_of_chainUnfolded {s d : TimeMetaId} {k l : Nat}
    (h : chainUnfolded X s k d l = true) : ∃ d' l', Constraint.edge s k d' l' ∈ X := by
  unfold chainUnfolded at h
  rcases Bool.or_eq_true_iff.mp h with he | he
  · exact ⟨d, l, List.contains_iff_mem.mp he⟩
  · obtain ⟨c, hc, hcd⟩ := List.any_eq_true.mp he
    cases c <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hcd
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hcd
    exact ⟨_, _, hc⟩

/-! ## The rules of a registry with normal deduction's requirements -/

/-- **A rule that concludes `KD` logs nothing and concludes nothing else**, in a registry with
normal deduction's requirements: the registry is split (`ProtocolSplit`), and the rules of a split
registry that conclude `KD` are `irecv`, the destructions and the deconstructions at a theory's or
a union's symbol (`DeductionOrder.kd_step_shape`). -/
theorem kd_alone_of_requirements (hND : NormalDeduction.Requirements registry)
    {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules)
    (hkd : DeconstructionFirst.concludesKD lr.rule = true) :
    lr.rule.actions = [] ∧ lr.rule.conclusions.length = 1 := by
  obtain ⟨_, _, _, _, hs⟩ := hND.split
  obtain ⟨C, hC, hk⟩ := List.any_eq_true.mp hkd
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hk
  rw [DeconstructionFirst.kdArg?_eq_some] at hp
  subst hp
  obtain ⟨hact, q, hq⟩ := DeductionOrder.kd_step_shape hs
    (st := ⟨lr, fun _ => .fresh 0, registry.theory⟩) hmem
    (GStep.mem_conclusion.mpr ⟨_, hC, DeconstructionFirst.evalT_KD' p⟩)
  have hq' : lr.rule.conclusions = [.KD q] := hq
  exact ⟨hact, by rw [hq']; rfl⟩

/-- **A rule that reads `KD` is `coerce` or a destruction that concludes its
own `KD` premise or whose `KD` premise is an application**, in a registry with normal deduction's
requirements, over a carrier with the construction's facts: such a rule is one of these, the
deconstruction rule of a union symbol, which reads an application (`destruction?_kdUnionRule`),
or a deconstruction rule of a symbol of the theory (`NormalDeduction.Requirements.reader`), and the
theory has no symbol, since a symbol of the theory is a constructor at which the carrier is not
argument-wise (`NormalConstruction.Requirements.not_argwise`); and a closed walk starts at an
application (`NormalDeduction.walkOk`).  Diffie–Hellman's own deconstruction rules (`d_exp_0`, …)
are the theory's, which only a carrier without the construction's facts has. -/
theorem kd_reader_of_termFacts (hT : TermFacts registry)
    (hND : NormalDeduction.Requirements registry)
    {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules)
    (hrd : DeconstructionFirst.readsKD lr.rule = true) :
    lr = AttackerRules.coerce Sig ∨
      ∃ c keys ρ, DeconstructionFirst.destruction? lr.rule = some (c, keys, ρ) ∧
        (c = ρ ∨ ∃ g cs, c = .func g cs) := by
  by_cases hu : ∃ u ∈ hND.unions, lr.rule = AttackerRules.kdUnionRule Sig u
  · -- the deconstruction of a union symbol reads an application
    obtain ⟨u, -, hru⟩ := hu
    rw [hru]
    exact .inr ⟨_, _, _, destruction?_kdUnionRule u, .inr ⟨u, _, rfl⟩⟩
  rcases hND.reader hmem hrd (fun u hu' hru => hu ⟨u, hu', hru⟩) with h | ⟨c, keys, ρ, hd, hc⟩
  · exact .inl h
  · refine .inr ⟨c, keys, ρ, hd, ?_⟩
    rcases hc with hc | hc | hc
    · exact .inl hc
    · exfalso
      obtain ⟨⟨g, i⟩, hgi⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨hg, -, -⟩ := theoryDeconstruction?_eq_some hgi
      have h1 := hND.normal.not_argwise hg
      rw [hT.argwise g (hND.normal.not_destructor hg)] at h1
      cases h1
    · right
      rw [show DeconstructionFirst.walkFuel = 31 + 1 from rfl] at hc
      cases c with
      | func g cs => exact ⟨g, cs, rfl⟩
      | _ => simp [NormalDeduction.walkOk] at hc

/-- **A `KD` the trace read off a leaf concludes is a node's, and a later node reads it**: the
step is a node's (an `fr` and the attacker's derivation of a `KU` conclude no `KD`), whose rule
logs nothing and concludes nothing else (the registry is split, `kd_alone_of_requirements`), so
an edge leaves the node (`Followed`, the leaf's chains having ended or been unfolded) into a
premise `KD` of a node of the same value (`SolvedLaid.edge_facts`).  Over every carrier that
invents no name and has the construction laws, where the merges of the logged `KU` are done as the
check compares them, in normal form. -/
theorem SolvedLaid.kd_consumed (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hu : EdgesUnified registry.theory X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hND : NormalDeduction.Requirements registry)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) {t : Sig.GTerm}
    (ht : GFact.KD t ∈ conclusionsOf registry.theory R st.valuation) :
    ∃ s n, Constraint.node s n ∈ X ∧ (laidRealization registry X cert).iv s = j ∧
      R = n.rule ∧ R.rule.actions = [] ∧ R.rule.conclusions.length = 1 ∧
      ∃ d n₂ l w, Constraint.node d n₂ ∈ X ∧ n₂.premise? l = some (.KD w) ∧
        Constraint.edge s 0 d l ∈ X ∧
        registry.theory.normTerm (w.eval (valuation registry X)) = t := by
  rcases h.position_cases hK hL hfaith hau hm
    hj with rfl | ⟨s, n, hn, hiv, rfl, -⟩ |
      ⟨u, s₀, t₀, -, -, -, rfl, hR⟩
  · simp [conclusionsOf, TextbookAttacker.fr, GFactPattern.evalT, GFact.eval,
      registry.theory.normFact_eq, GFact.mapTerms] at ht
  · -- the rule concludes a `KD`: it logs nothing and concludes nothing else
    have hkd : DeconstructionFirst.concludesKD n.rule.rule = true := by
      obtain ⟨P, hP, hPt⟩ := List.mem_map.mp ht
      refine List.any_eq_true.mpr ⟨P, hP, ?_⟩
      cases P <;> simp_all [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
        GFact.mapTerms, DeconstructionFirst.kdArg?]
    obtain ⟨hact, hlen⟩ := kd_alone_of_requirements hND (mem_rules_of_stepRuleAt? hj) hkd
    refine ⟨s, n, hn, hiv, rfl, hact, hlen, ?_⟩
    -- an edge leaves the node
    obtain ⟨k, d, l, he⟩ : ∃ k d l, Constraint.edge s k d l ∈ X := by
      obtain ⟨k, d, l, he | hc⟩ := hfo s n hn hact (Bool.or_eq_true_iff.mpr (.inr hkd))
      · exact ⟨k, d, l, he⟩
      · obtain ⟨d', l', he⟩ := edge_of_chainUnfolded (hun _ _ _ _ hc)
        exact ⟨k, d', l', he⟩
    obtain ⟨-, n₂, -, G, -, hn₂, -, hG, -⟩ := hu s k d l he
    obtain ⟨st₂, hst₂, hag₂⟩ := h.stepOfNode hn₂
    have hfacts := h.edge_facts hu he
    rw [stepB_eq h.rules (by rw [hiv]; exact hj), stepB_eq h.rules hst₂] at hfacts
    -- the conclusion is the step's one conclusion, `KD t`
    obtain ⟨C, hC⟩ : ∃ C, (conclusionsOf registry.theory n.rule st.valuation)[k]? = some C := by
      revert hfacts
      cases (conclusionsOf registry.theory n.rule st.valuation)[k]? <;> simp
    have hk : k = 0 := by
      have := (List.getElem?_eq_some_iff.mp hC).1
      simp only [conclusionsOf, List.length_map] at this
      omega
    subst hk
    have hCt : C = .KD t := by
      have hone : (conclusionsOf registry.theory n.rule st.valuation).length = 1 := by
        simp [conclusionsOf, hlen]
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hone
      rw [hc] at hC ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
      rw [List.mem_singleton] at ht
      rw [← hC, ht]
    subst hCt
    rw [hC] at hfacts
    -- the premise it enters, of the node at the edge's end
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hG
    have hPl : (premisesOf registry.theory n₂.rule st₂.valuation)[l]? =
        some (P.evalT registry.theory st₂.valuation) := by
      simp [premisesOf, hP]
    rw [hPl] at hfacts
    simp only [decide_eq_true_eq] at hfacts
    have hPv := evalT_of_node (registry := registry) (X := X)
      (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP)) (fun x hx => hag₂ x hx)
    rw [← hfacts] at hPv
    cases P with
    | KD w₀ =>
        refine ⟨d, n₂, l, w₀.subst n₂.σ, hn₂, by simp [Checker.Node.premise?, hP,
          GFact.subst], he, ?_⟩
        simp only [GFact.subst, GFactPattern.evalT, GFact.eval,
          registry.theory.normFact_eq, GFact.mapTerms, GFact.KD.injEq] at hPv
        exact hPv.symm
    | _ =>
        simp [GFact.subst, GFactPattern.evalT, GFact.eval,
          registry.theory.normFact_eq, GFact.mapTerms] at hPv
  · obtain ⟨-, hku⟩ := kuStep_rule hR
    obtain ⟨t', ht', -⟩ := hku _ _ ht
    cases ht'

/-! ## The criteria the leaf gives -/

/-- **The `KU` merge holds on the trace read off a leaf**: no two positions conclude one `KU`
(`SolvedLaid.ku_unique`). -/
theorem SolvedLaid.kuMerged (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true) :
    pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry X cert)) =
      true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [mergedPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KU t =>
      cases hc : (stepView registry.theory R₁ st₁).conclusions.contains (.KU t)
      · simp
      · exact absurd
          (h.ku_unique hK hL hfaith hau hm hkl halone hi hj (List.contains_iff_mem.mp hc) hf)
          (Nat.ne_of_lt hij)
  | _ => simp [isKUFact]

/-- **A node's `KD` premise at a position is one of its premises.** -/
theorem kd_mem_premises {n : Checker.Node Sig} {l : Nat} {w : Sig.GTermPattern}
    (hl : n.premise? l = some (.KD w)) : GFactPattern.KD w ∈ n.premises := by
  unfold Checker.Node.premise? at hl
  unfold Checker.Node.premises
  obtain ⟨P, hP, hPe⟩ := Option.map_eq_some_iff.mp hl
  exact List.mem_map.mpr ⟨P, List.mem_of_getElem? hP, hPe⟩

/-- **The pattern of a node's `KD` premise applies no destructor**, at a leaf that passes the
shape tests. -/
theorem SolvedPre.kd_premise_constructorOnly (h : SolvedPre registry X cert) {d : TimeMetaId}
    {n : Checker.Node Sig} (hn : Constraint.node d n ∈ X) {l : Nat} {w : Sig.GTermPattern}
    (hl : n.premise? l = some (.KD w)) : w.constructorOnly = true :=
  GTermPattern.constructorOnly_of_scope (by
    simpa using Node.premise_passes (h.shape _ hn) (kd_mem_premises hl))

/-- **The value of a leaf's pattern is its resolution's under the names of the open variables**,
normal, where the leaf applies no destructor, over a carrier whose facts say that normalization
commutes with every constructor (`TermFacts.constructorsNormal`). -/
theorem SolvedPre.normTerm_eval (h : SolvedPre registry X cert) (hT : TermFacts registry)
    {w : Sig.GTermPattern}
    (hwc : w.constructorOnly = true) :
    registry.theory.normTerm (w.eval (valuation registry X)) =
      ((leafView registry X cert).res w).eval (openNames registry X) := by
  have hθ : ∀ m, registry.theory.normTerm (openNames registry X m) =
      openNames registry X m := by
    intro m
    obtain ⟨hfr, hco⟩ := registry.theory.atomsFixed
    unfold openNames
    split
    · exact hco _
    · exact hfr _
  have hsh : Passes ShapeTest.scope (readCtx X) := h.shape.expand
  rw [eval_valuation_leaf, normTerm_eval_of_constructorOnly hT.constructorsNormal hθ _
    (hsh.resolveN_constructorOnly registry.theory _ hwc)]
  rfl

/-- **A variable whose name has no fresh name is one the leaf sorts public**, and the forbidden
pattern of fresh names reads it so (`constMetas`, `closeUnderDefs`). -/
theorem isPub_of_openNames {m : TermMetaId}
    (hm : (openNames registry X m).freshFree = true) :
    (closeUnderDefs (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1)
        (ForbiddenPattern.constMetas (readCtx X))).contains m = true := by
  unfold openNames at hm
  split at hm
  · rename_i i hi
    obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
    have hmem := hget ▸ List.getElem_mem hlt
    simp only [publicVars] at hmem
    rw [mem_sortLE] at hmem
    obtain ⟨c, hc, hcm⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hmem)
    cases c with
    | termCondition tc =>
        cases tc with
        | isConst q =>
            simp only at hcm
            split at hcm
            · rename_i m' hm'
              simp only [Option.some.injEq] at hcm
              have hmm : m' = m := by cases m'; cases m; simp_all
              subst hmm
              obtain ⟨m₀, rfl⟩ := eq_metaVar_of_resolveN hm'
              simp only [closeUnderDefs, List.contains_iff_mem, List.mem_append,
                List.mem_filterMap]
              refine .inr ⟨m₀, List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem hc rfl, rfl⟩, ?_⟩
              rw [ctxDefs_readCtx, hm']
            · cases hcm
        | _ => simp at hcm
    | _ => simp at hcm
  · simp [GTerm.freshFree] at hm

/-! ### The fresh names of an open normal form -/

/-- A term without fresh names is left as it is by a replacement of fresh names. -/
theorem substFresh_of_freshFree {σ : Nat → Sig.GTerm} :
    ∀ t : Sig.GTerm, t.freshFree = true → t.substFresh σ = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; simp [GTerm.freshFree] at h
  | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTerm.freshFree_func, List.all_eq_true] at h
      rw [GTerm.substFresh_func]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a ha => ih a ha (h a ha)

/-- A pattern none of whose names is fresh has no fresh name. -/
theorem freshFree_of_leaves :
    ∀ p : Sig.GTermPattern, (∀ k, (GTerm.fresh k : Sig.GTerm) ∉ p.leaves) → p.freshFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | const _ => intro _; rfl
  | fresh k => intro h; exact absurd (by simp [GTermPattern.leaves]) (h k)
  | func f args ih =>
      intro h
      rw [GTermPattern.freshFree_func, List.all_eq_true]
      intro a ha
      refine ih a ha fun k hk => h k ?_
      rw [GTermPattern.leaves_func]
      exact List.mem_flatMap.mpr ⟨a, ha, hk⟩

/-- **Replacing a pattern `a` by `d` in a pattern replaces fresh names in its value**, where the
value of `a` with the replacement put in is the value of `d`, and the replacement leaves the value
of every other variable and fresh name of the pattern as it is. -/
theorem eval_replaceP_substFresh {tv : Sig.TermValuation} {τ : Nat → Sig.GTerm}
    {a d : Sig.GTermPattern} (had : (a.eval tv).substFresh τ = d.eval tv) :
    ∀ p : Sig.GTermPattern,
      (∀ m ∈ p.metas, GTermPattern.metaVar m ≠ a → (tv m).substFresh τ = tv m) →
      (∀ k, (GTerm.fresh k : Sig.GTerm) ∈ p.leaves → GTermPattern.fresh k ≠ a →
        τ k = .fresh k) →
      (p.replaceP a d).eval tv = (p.eval tv).substFresh τ := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro hm _
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; subst he; exact had.symm
      · rename_i hne
        exact (hm m (by simp) hne).symm
  | fresh k =>
      intro _ hk
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; subst he; exact had.symm
      · rename_i hne
        simp only [GTerm.eval, GTerm.substFresh_fresh]
        exact (hk k (by simp [GTermPattern.leaves]) hne).symm
  | const c =>
      intro _ _
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; subst he; exact had.symm
      · rfl
  | func f args ih =>
      intro hm hk
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i he; subst he; exact had.symm
      · rw [GTermPattern.eval_func, GTermPattern.eval_func, GTerm.substFresh_func, List.map_map,
          List.map_map]
        congr 1
        refine List.map_congr_left fun q hq => ih q hq (fun m hmq => hm m ?_) (fun k hkq => hk k ?_)
        · rw [GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨q, hq, hmq⟩
        · rw [GTermPattern.leaves_func]; exact List.mem_flatMap.mpr ⟨q, hq, hkq⟩

/-- **A replacement keeps a pattern within `B` and `U`** where what it puts in is. -/
theorem patWithin_replaceP {B : Nat} {U : List String} {a d : Sig.GTermPattern}
    (hd : PatWithin B U d) :
    ∀ p : Sig.GTermPattern, PatWithin B U p → PatWithin B U (p.replaceP a d) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro hp
      simp only [GTermPattern.replaceP]
      split
      · exact hd
      · exact hp
  | func f args ih =>
      intro hp
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · exact hd
      · rw [patWithin_func] at hp ⊢
        intro q hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        exact ih q' hq' (hp q' hq')

/-- **A name or a variable replaced everywhere in a pattern is gone from it**, where what is put
in does not have it: its atom is in no encoding of the result. -/
theorem not_subterm_encode_replaceP {a d : Sig.GTermPattern} {j : Nat}
    (ha : a.encode = .fresh j) (hd : ¬ (GTerm.fresh j : Sig.GTerm).IsSubterm d.encode) :
    ∀ p : Sig.GTermPattern, ¬ (GTerm.fresh j : Sig.GTerm).IsSubterm (p.replaceP a d).encode := by
  -- an atom whose encoding is `a`'s is `a`
  have hatom : ∀ p : Sig.GTermPattern, p.encode = .fresh j → p = a := fun p hp => by
    have := congrArg GTermPattern.decode (hp.trans ha.symm)
    rwa [GTermPattern.decode_encode, GTermPattern.decode_encode] at this
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      simp only [GTermPattern.replaceP]
      split
      · exact hd
      · rename_i hne
        intro h
        refine hne (hatom _ ?_)
        simp only [GTermPattern.encode] at h ⊢
        rw [fresh_subterm_fresh.mp h]
  | fresh k =>
      simp only [GTermPattern.replaceP]
      split
      · exact hd
      · rename_i hne
        intro h
        refine hne (hatom _ ?_)
        simp only [GTermPattern.encode] at h ⊢
        rw [fresh_subterm_fresh.mp h]
  | const c =>
      simp only [GTermPattern.replaceP]
      split
      · exact hd
      · exact not_fresh_subterm_const
  | func f args ih =>
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · exact hd
      · rw [GTermPattern.encode_func, fresh_subterm_func]
        rintro ⟨x, hx, hs⟩
        rw [List.map_map] at hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact ih q hq hs

/-- **The open normal form of a pattern whose value has no fresh name has no fresh name, and its
variables get no fresh name**, under the construction's faithful names, for a pattern without
destructors within the construction's names, over a generic carrier that invents no name.  Say a
name or a variable `a` of the normal form had the fresh name `~K` for its value.  It is one of the
pattern's (the carrier invents no name), and its value is no other name's or variable's (the names
are faithful, and the fresh names of the pattern lie below the open variables').  Put a new
variable `?M` for `a`: the value of the result is the pattern's with `~K` replaced by `?M`'s name,
which has the normal form of the pattern's, since that has no fresh name (`freshSubstStable`).  So
the two patterns are equal as open terms (genericity, `openEq_of_evalT_openNames`) and have one
open normal form, which has `a`; but the second pattern does not have `a`, and carrier invents
no name.

It is not that a renaming of a normal form stays normal: over Diffie–Hellman, the normal form
orders the factors of a product by their atoms, which the construction's names renumber. -/
theorem normPat_freshFree_of_eval (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hfaith : OpenNamesFaithful registry X)
    {r : Sig.GTermPattern} (hco : r.constructorOnly = true)
    (hw : PatWithin (openBase registry X) (usedNames registry X) r)
    (hf : (registry.theory.normTerm (r.eval (openNames registry X))).freshFree = true) :
    (normPat registry.theory r).freshFree = true ∧
      ∀ m ∈ (normPat registry.theory r).metas, (openNames registry X m).freshFree = true := by
  have hleaves := (patWithin_iff_leaves r).mp hw
  -- a name or a variable of the normal form has no fresh name for its value
  have key : ∀ (a : Sig.GTermPattern) (j K : Nat), a.encode = .fresh j →
      a.eval (openNames registry X) = .fresh K →
      ¬ (GTerm.fresh j : Sig.GTerm).IsSubterm (registry.theory.normTerm r.encode) := by
    intro a j K haj haK hj
    -- it is one of the pattern's
    have hjr := hK.fresh_subterm _ (encode_constructorOnly r hco) hj
    have hcases : (∃ k, a = .fresh k ∧ k = K ∧ K < openBase registry X) ∨
        ∃ m₀, a = .metaVar m₀ ∧ m₀ ∈ r.metas ∧
          openNames registry X m₀ = .fresh (openBase registry X + m₀.val) ∧
          K = openBase registry X + m₀.val := by
      cases a with
      | fresh k =>
          simp only [GTerm.eval, GTerm.fresh.injEq] at haK
          simp only [GTermPattern.encode, GTerm.fresh.injEq] at haj
          subst haK haj
          refine .inl ⟨k, rfl, rfl, ?_⟩
          have hk : (GTerm.fresh k : Sig.GTerm) ∈ r.leaves :=
            (mem_leaves_iff_encode r).mpr (.inl ⟨k, rfl, hjr⟩)
          rcases hleaves _ hk with ⟨k', hk', hlt⟩ | ⟨c, hc, -⟩
          · cases hk'; exact hlt
          · cases hc
      | metaVar m₀ =>
          simp only [GTerm.eval] at haK
          simp only [GTermPattern.encode, GTerm.fresh.injEq] at haj
          subst haj
          refine .inr ⟨m₀, rfl, (mem_metas_iff_encode r).mpr hjr, ?_⟩
          rcases openNames_cases registry X m₀ with ⟨c, hc⟩ | hc
          · rw [hc] at haK; cases haK
          · rw [hc] at haK
            cases haK
            exact ⟨hc, rfl⟩
      | const c => simp [GTerm.eval] at haK
      | func f args => simp [GTermPattern.eval_func] at haK
    -- a variable the pattern does not have
    let M : TermMetaId := ⟨metaCeil r.metas⟩
    have hM : M ∉ r.metas := fun h => Nat.lt_irrefl _ (metaCeil_gt h)
    have haM : a ≠ .metaVar M := by
      rintro rfl
      rcases hcases with ⟨k, hk, -⟩ | ⟨m₀, hm₀, hmem, -⟩
      · cases hk
      · cases hm₀; exact hM hmem
    -- the replacement of `~K` by the new variable's name
    let τ : Nat → Sig.GTerm := fun n => if n = K then openNames registry X M else .fresh n
    let r' := r.replaceP a (.metaVar M)
    have hev : r'.eval (openNames registry X) =
        (r.eval (openNames registry X)).substFresh τ := by
      refine eval_replaceP_substFresh (by simp [haK, τ, GTerm.eval]) r ?_ ?_
      · intro m hm hne
        rcases openNames_cases registry X m with ⟨c, hc⟩ | hc
        · rw [hc]; rfl
        · rw [hc, GTerm.substFresh_fresh]
          have hne' : openBase registry X + m.val ≠ K := by
            intro hK'
            rcases hcases with ⟨k, -, rfl, hlt⟩ | ⟨m₀, rfl, -, hc₀, hK₀⟩
            · omega
            · have : m₀ = m := hfaith.1 _ _ (by rw [hc₀, hc]; congr 1; omega)
              exact hne (this ▸ rfl)
          simp only [τ, hne', ↓reduceIte]
      · intro k hk hne
        have hne' : k ≠ K := by
          rintro rfl
          rcases hcases with ⟨k', rfl, rfl, -⟩ | ⟨m₀, -, -, -, hK₀⟩
          · exact hne rfl
          · rcases hleaves _ hk with ⟨k'', hk'', hlt⟩ | ⟨c, hc, -⟩
            · cases hk''; omega
            · cases hc
        simp only [τ, hne', ↓reduceIte]
    have hco' : r'.constructorOnly = true := by
      have := GTermPattern.passes_replaceP (P := (ShapeTest.noDestructor : ShapeTest Sig)) (src := a)
        (dst := .metaVar M) (fun _ => rfl) r (by rw [GTermPattern.passes_noDestructor]; exact hco)
      rwa [GTermPattern.passes_noDestructor] at this
    have hw' : PatWithin (openBase registry X) (usedNames registry X) r' :=
      patWithin_replaceP ⟨Nat.zero_le _, by simp [patConsts]⟩ r hw
    -- the two have one value modulo the theory
    have hval : r.evalT registry.theory (openNames registry X) =
        r'.evalT registry.theory (openNames registry X) := by
      unfold GTermPattern.evalT
      rw [hev, registry.theory.freshSubstStable τ _ _
        (registry.theory.normTerm_idempotent _).symm, substFresh_of_freshFree _ hf,
        registry.theory.normTerm_idempotent]
    have hnorm := normPat_eq_of_openEq
      (openEq_of_evalT_openNames hgen hfaith hco hco' hw hw' hval)
    -- so the second has `a`, which it does not
    have hj' : (GTerm.fresh j : Sig.GTerm).IsSubterm (registry.theory.normTerm r'.encode) := by
      have e₁ : (normPat registry.theory r).encode = registry.theory.normTerm r.encode :=
        GTermPattern.encode_decode _
      have e₂ : (normPat registry.theory r').encode = registry.theory.normTerm r'.encode :=
        GTermPattern.encode_decode _
      rw [← e₂, ← hnorm, e₁]
      exact hj
    refine not_subterm_encode_replaceP haj ?_ r
      (hK.fresh_subterm _ (encode_constructorOnly r' hco') hj')
    intro h
    refine haM ?_
    have : a.encode = (GTermPattern.metaVar M : Sig.GTermPattern).encode := by
      rw [haj]; simp only [GTermPattern.encode] at h ⊢; rw [fresh_subterm_fresh.mp h]
    have := congrArg GTermPattern.decode this
    rwa [GTermPattern.decode_encode, GTermPattern.decode_encode] at this
  refine ⟨freshFree_of_leaves _ fun k hk => ?_, fun m hm => ?_⟩
  · obtain ⟨k', hk', hs⟩ | ⟨c, hc, -⟩ := (mem_leaves_iff_encode _).mp hk
    · cases hk'
      rw [show (normPat registry.theory r).encode = registry.theory.normTerm r.encode from
        GTermPattern.encode_decode _] at hs
      exact key (.fresh k) _ k rfl rfl hs
    · cases hc
  · rcases openNames_cases registry X m with ⟨c, hc⟩ | hc
    · rw [hc]; rfl
    · have hs := (mem_metas_iff_encode _).mp hm
      rw [show (normPat registry.theory r).encode = registry.theory.normTerm r.encode from
        GTermPattern.encode_decode _] at hs
      exact absurd hs (key (.metaVar m) _ _ rfl (by simpa [GTerm.eval] using hc))

/-- **The pattern of a node's `KD` premise is within the construction's names**: the rule's
pattern is, and so are the node's values of its parameters. -/
theorem SolvedLaid.kd_premise_within (h : SolvedLaid registry X cert) {d : TimeMetaId}
    {n : Checker.Node Sig} (hn : Constraint.node d n ∈ X) {l : Nat} {w : Sig.GTermPattern}
    (hl : n.premise? l = some (.KD w)) :
    PatWithin (openBase registry X) (usedNames registry X) w := by
  unfold Checker.Node.premise? at hl
  obtain ⟨P, hP, hPw⟩ := Option.map_eq_some_iff.mp hl
  have hPm := List.mem_of_getElem? hP
  cases P with
  | KD w₀ =>
      simp only [GFact.subst, GFact.KD.injEq] at hPw
      subst hPw
      obtain ⟨st, hst, -⟩ := h.stepOfNode hn
      refine patWithin_subst_of w₀ (patWithin_of_ruleArgs registry
        (mem_rules_of_stepRuleAt? hst)
        (by simp only [ruleArgs, List.mem_append, List.mem_flatMap]
            exact .inl (.inl ⟨_, hPm, by simp [factArgs]⟩))) fun m hm => ?_
      exact patWithin_of_constraintArgs registry hn (by
        simp only [constraintArgs, List.mem_map]
        exact ⟨m, Checker.Node.mem_params_of_premise hPm m (by simpa using hm), rfl⟩)
  | _ => simp [GFact.subst] at hPw

/-- **Fresh names hold on the trace read off a leaf**: a `KD` a step concludes is read by a node
whose premise the leaf records in a state (`SolvedLaid.kd_consumed`).  The value of its pattern,
the value of the pattern's resolution under the names of the open variables in normal form, has no
fresh name, so the resolution's open normal form has none, and its variables have no fresh name
for theirs: the leaf sorts them public, since every other open variable gets a fresh name
(`normPat_freshFree_of_eval`).  That open normal form is the term as the engine reads it
(`normNodeTerm_eq_normPat`), which the forbidden pattern of fresh names reads (`kdFreshShape`),
and that closes the leaf.  Over every generic carrier that invents no name and has the construction
laws, where the merges of the logged `KU` are done as the check compares them, in normal form: it
does not read that normalization commutes with every constructor. -/
theorem SolvedLaid.kdFreshNamed (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hu : EdgesUnified registry.theory X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hND : NormalDeduction.Requirements registry)
    {D : CriteriaData Sig}
    (hkf : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns)
    (hpat : patternCloses D X = false) :
    (views registry (laidTrace registry X cert)).all kdHasFreshNameB = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨R, st, hst, rfl⟩ := h.view_of_getElem? hj
  simp only [kdHasFreshNameB, List.all_eq_true]
  intro f hf
  cases f with
  | KD t =>
      cases hft : t.freshFree
      · simp [hft]
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, d, n₂, l, w, hn₂, hl, -, hwt⟩ :=
          h.kd_consumed hK hL hfaith hau hm hu hfo hun hND hst hf
        -- the pattern applies no destructor, is at its arities and within the names
        have hsh : Passes ShapeTest.scope (readCtx X) := h.shape.expand
        have hps := Node.premise_passes (h.shape _ hn₂) (kd_mem_premises hl)
        have hwc : w.constructorOnly = true :=
          GTermPattern.constructorOnly_of_scope (by simpa using hps)
        have hwf : w.wellFormed = true := GTermPattern.wellFormed_of_scope (by simpa using hps)
        have hdefsW : ∀ e ∈ ctxDefs registry.theory (readCtx X),
            PatWithin (openBase registry X) (usedNames registry X) e.2 :=
          patWithin_ctxDefs registry.theory fun a b hab =>
            ⟨patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs]),
              patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs])⟩
        have hco : ((leafView registry X cert).res w).constructorOnly = true :=
          hsh.resolveN_constructorOnly registry.theory _ hwc
        have hrw : ((leafView registry X cert).res w).wellFormed = true :=
          hsh.resolveN_wellFormed registry.theory _ hwf
        have hri : PatWithin (openBase registry X) (usedNames registry X)
            ((leafView registry X cert).res w) :=
          patWithin_resolveN hdefsW _ w (h.kd_premise_within hn₂ hl)
        rw [eval_valuation_leaf] at hwt
        subst hwt
        obtain ⟨hqf, hqm⟩ := normPat_freshFree_of_eval h.generic hK hfaith hco hri hft
        -- the forbidden pattern reads the `KD` in the state, a premise of the node
        have hcl : ForbiddenPattern.resolvedFactCheck registry.theory
            kdFreshShape (LeafView.of X) X = true := by
          unfold ForbiddenPattern.resolvedFactCheck
          refine List.any_eq_true.mpr ⟨_, hn₂, Bool.or_eq_true_iff.mpr (.inl
            (List.any_eq_true.mpr ⟨_, kd_mem_premises hl, ?_⟩))⟩
          -- the engine reads the pattern after the definitions as its open normal form
          have hn : resolveNorm registry.theory (ctxDefs registry.theory (readCtx X)) w =
              normPat registry.theory ((leafView registry X cert).res w) :=
            normNodeTerm_eq_normPat hK hL hco hrw
          have hnc : (normPat registry.theory ((leafView registry X cert).res w)).constructorOnly =
              true := by
            obtain ⟨hco', hwf'⟩ := hL.constructible _ (encode_constructorOnly _ hco)
              (encode_wellFormed _ hrw)
            exact (decode_constructorOnly_wellFormed _ hco' hwf').1
          show kdFreshShape
            (fun p => resolveNorm registry.theory (ctxDefs registry.theory (readCtx X)) p) _
            (.KD w) = true
          simp only [kdFreshShape, hn, Bool.and_eq_true, List.all_eq_true]
          exact ⟨⟨hqf, hnc⟩, fun m hm => isPub_of_openNames (hqm m hm)⟩
        have : patternCloses D X = true :=
          List.any_eq_true.mpr ⟨_, hkf, hcl⟩
        rw [hpat] at this
        cases this
  | _ => rfl

/-- **A pattern whose value is an application resolves to an application of its head**, with as
many arguments: an open variable's name is no application. -/
theorem res_func_of_eval {T : Sig.TermValuation} (hT : ∀ m, ∀ f args, T m ≠ .func f args)
    {q : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTerm} (h : q.eval T = .func f args) :
    ∃ ps, q = .func f ps ∧ ps.length = args.length := by
  cases q with
  | metaVar m => exact absurd h (hT m f args)
  | fresh _ | const _ => simp [GTerm.eval] at h
  | func g ps =>
      rw [GTermPattern.eval_func, GTerm.func.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ps, rfl, by simp⟩

/-- **The engine reads an application at an argument-wise head with that head**, at its arity
(`normNodeTerm`): the open normal form applies the head to the arguments' open normal forms
(`normPat_func_of_gate`), and where the reading does not take it, the head stays over the
arguments read. -/
theorem normNodeTerm_func_of_argwise {T : GTheory Sig} {g : Sig.FunSym} (hg : T.argwise g = true)
    (qs : List Sig.GTermPattern) :
    ∃ qs', normNodeTerm T (.func g qs) = .func g qs' ∧ qs'.length = qs.length := by
  unfold normNodeTerm
  split
  · exact ⟨qs, rfl, rfl⟩
  · rw [normBelow_eq]
    split
    · rw [normPat_func_of_gate (by simp [argwiseGate, hg])]
      exact ⟨_, rfl, by simp⟩
    · exact ⟨_, rfl, by simp⟩

/-- **Pairing holds on the trace read off a leaf, outside a collapsed premise**, over every
carrier that invents no name and has the construction laws: a `coerce` is a node's (`fr` and the
attacker's derivation of a `KU` are no `coerce`), whose `KD` premise the leaf records at its slot.
Where its `KU` is of a transparent application, the premise's value is one: the premise resolves to
no variable the construction names, nor to a name, since a name is its own normal form; so it
resolves to an application, whose head is the value's where the carrier is argument-wise there,
and the engine reads it so (`normNodeTerm_func_of_argwise`); then the forbidden pattern of pairing
(`illegalCoerceShape`) closes the leaf.  What is left (the right disjunct) is a `coerce` whose
premise resolves to an application of a head the carrier does not normalize argument-wise, though
its value is a transparent application: the forbidden pattern reads the premise's head, the trace
its value's.  No leaf the completeness statements read has one
(`Search.not_coerceCollapsed`, from `SolvedLaid.not_collapsed`): there a premise is in normal form
and its own resolution, and its normal form has a transparent head where its value has one. -/
theorem SolvedLaid.noTransparentCoerce_or_collapsed (h : SolvedLaid registry X cert)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hic : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    (hpat : patternCloses D X = false) :
    (views registry (laidTrace registry X cert)).all (noTransparentCoerceB D.transparent) =
      true ∨ ∃ s n w f ps, Constraint.node s n ∈ X ∧ n.rule = AttackerRules.coerce Sig ∧
        n.premise? 0 = some (.KD w) ∧
        resolveN (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) w = .func f ps ∧
        registry.theory.argwise f = false ∧
        transparentB D.transparent
          (registry.theory.normTerm (w.eval (valuation registry X))) = true := by
  by_cases hcol : ∃ s n w f ps, Constraint.node s n ∈ X ∧ n.rule = AttackerRules.coerce Sig ∧
      n.premise? 0 = some (.KD w) ∧
      resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) w = .func f ps ∧
      registry.theory.argwise f = false ∧
      transparentB D.transparent (registry.theory.normTerm (w.eval (valuation registry X))) = true
  · exact .inr hcol
  left
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨R, st, hst, rfl⟩ := h.view_of_getElem? hj
  simp only [noTransparentCoerceB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true]
  by_cases hco : R = AttackerRules.coerce Sig
  swap
  · exact .inl hco
  right
  intro f hf
  cases f with
  | KU t =>
      cases htt : transparentB D.transparent t
      · simp [htt]
      · exfalso
        subst hco
        rcases h.position_cases hK hL hfaith hau hm hst with hfr | ⟨s, n, hn, -, hR, hag⟩ |
            ⟨u, s₀, t₀, -, -, -, rfl, hR⟩
        · exact absurd (congrArg (fun r => r.rule.name) hfr) (by
            simp [TextbookAttacker.fr, AttackerRules.coerce])
        · -- the node's `KU` is of its premise's term
          have hx : GTermPattern.x_id ∈ n.rule.rule.params := by
            rw [← hR]; simp [AttackerRules.coerce]
          have hft : GFact.KU t = (GFactPattern.KU (n.σ GTermPattern.x_id)).evalT registry.theory
              (valuation registry X) := by
            have hc : GFact.KU t = (GFactPattern.KU GTermPattern.x).evalT registry.theory
                st.valuation := by
              simpa [stepView, conclusionsOf, AttackerRules.coerce] using hf
            rw [hc, evalT_of_node (registry := registry) (X := X) (n := n) (P := .KU GTermPattern.x)
              (by simpa using hx) (fun y hy => hag y hy)]
            rfl
          simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
            GFact.mapTerms, GFact.KU.injEq] at hft
          -- its premise, recorded at its slot
          have hl : n.premise? 0 = some (.KD (n.σ GTermPattern.x_id)) := by
            simp [Checker.Node.premise?, ← hR, AttackerRules.coerce, GFact.subst]
          have htv : transparentB D.transparent (registry.theory.normTerm
              ((n.σ GTermPattern.x_id).eval (valuation registry X))) = true := by
            rw [← hft]; exact htt
          rw [eval_valuation_leaf] at hft
          obtain ⟨hfr, hcn⟩ := registry.theory.atomsFixed
          -- an application of a transparent head
          cases t with
          | func f args =>
              cases hres : resolveN (ctxDefs registry.theory (readCtx X))
                  ((ctxDefs registry.theory (readCtx X)).length + 1) (n.σ GTermPattern.x_id) with
              | metaVar m =>
                  rw [hres, GTerm.eval] at hft
                  rcases openNames_cases registry X m with ⟨c, hc⟩ | hc <;>
                    rw [hc] at hft <;> simp [hfr, hcn] at hft
              | fresh k => rw [hres] at hft; simp [GTerm.eval, hfr] at hft
              | const c => rw [hres] at hft; simp [GTerm.eval, hcn] at hft
              | func g ps =>
              cases hg : registry.theory.argwise g
              · exact hcol ⟨s, n, n.σ GTermPattern.x_id, g, ps, hn, hR.symm, hl, hres, hg, htv⟩
              rw [hres, GTermPattern.eval_func, registry.theory.argwise_sound g hg,
                GTerm.func.injEq] at hft
              obtain ⟨rfl, hargs⟩ := hft
              have hlen : ps.length = args.length := by rw [hargs]; simp
              have hmem : (f, args.length) ∈ heads.map fun h => (h.f, h.arity) := by
                rw [← htr]; simpa [transparentB] using htt
              obtain ⟨hd, hhd, hhe⟩ := List.mem_map.mp hmem
              simp only [Prod.mk.injEq] at hhe
              have hcl : ForbiddenPattern.resolvedStepCheck registry.theory
                  (illegalCoerceShape registry heads) (LeafView.of X) X = true := by
                unfold ForbiddenPattern.resolvedStepCheck
                refine List.any_eq_true.mpr ⟨_, hn, ?_⟩
                simp only [illegalCoerceShape, ← hR, decide_true, Bool.true_and, Bool.or_eq_true,
                  List.any_eq_true]
                refine .inr ⟨.KD (n.σ GTermPattern.x_id), List.mem_flatMap.mpr
                  ⟨_, List.mem_filterMap.mpr ⟨_, hn, by simp⟩,
                    List.mem_filter.mpr ⟨kd_mem_premises hl, rfl⟩⟩, ?_⟩
                change resolvesTransparent registry heads
                  (resolveNorm registry.theory (ctxDefs registry.theory (readCtx X)))
                  (n.σ GTermPattern.x_id) = true
                cases hσ : n.σ GTermPattern.x_id with
                | metaVar m =>
                    rw [hσ] at hres
                    -- the engine reads the variable's resolution with its head and arity
                    obtain ⟨qs, hqs, hlq⟩ := normNodeTerm_func_of_argwise hg ps
                    simp only [resolvesTransparent, resolveNorm, hres, hqs, transparentPattern,
                      List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
                    exact ⟨hd, hhd, hhe.1, by rw [hlq, hlen, hhe.2]⟩
                | func g' qs =>
                    rw [hσ, resolveN_eq_subst, GTermPattern.subst_func] at hres
                    simp only [GTerm.func.injEq] at hres
                    obtain ⟨rfl, hqs⟩ := hres
                    have hlq : qs.length = ps.length := by rw [← hqs, List.length_map]
                    simp only [resolvesTransparent, transparentPattern, List.any_eq_true,
                      Bool.and_eq_true, beq_iff_eq]
                    exact ⟨hd, hhd, hhe.1, by rw [hlq, hlen, hhe.2]⟩
                | fresh _ | const _ =>
                    rw [hσ, resolveN_eq_subst] at hres
                    simp [GTerm.subst] at hres
              have : patternCloses D X = true := List.any_eq_true.mpr ⟨_, hic, hcl⟩
              rw [hpat] at this
              cases this
          | _ => simp [transparentB] at htt
        · exact (kuStep_rule hR).1 rfl
  | _ => rfl

/-- **Pairing holds on the trace read off a leaf** over a carrier with the construction's facts
(`TermFacts`): argument-wise at every constructor, it has no collapsed premise
(`SolvedLaid.noTransparentCoerce_or_collapsed`), since the leaf applies no destructor. -/
theorem SolvedLaid.noTransparentCoerce (h : SolvedLaid registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hic : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    (hpat : patternCloses D X = false) :
    (views registry (laidTrace registry X cert)).all (noTransparentCoerceB D.transparent) =
      true := by
  refine (h.noTransparentCoerce_or_collapsed hT.namesKept hT.constructionLaws hfaith hau
    (h.mergesN hT hm) htr hic hpat).resolve_right ?_
  rintro ⟨_, n, w, f, ps, hn, -, hl, hres, hg, -⟩
  have hco : (GTermPattern.func f ps).constructorOnly = true := by
    rw [← hres]
    exact h.shape.expand.resolveN_constructorOnly registry.theory _
      (h.kd_premise_constructorOnly hn hl)
  rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true'] at hco
  rw [hT.argwise f hco.1] at hg
  cases hg

/-! ## Deconstruction before construction: a `KU` after a `KD` -/

/-- **A node whose rule logs nothing and reads a `KD` has an edge from its slot**, where the
leaf's chains have ended or were unfolded (`Followed`). -/
theorem edge_of_followed (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {s : TimeMetaId} {n : Checker.Node Sig} (hn : Constraint.node s n ∈ X)
    (hact : n.rule.rule.actions = []) (hreads : DeconstructionFirst.readsKD n.rule.rule = true) :
    ∃ k d l, Constraint.edge s k d l ∈ X := by
  obtain ⟨k, d, l, he | hc⟩ := hfo s n hn hact (Bool.or_eq_true_iff.mpr (.inl hreads))
  · exact ⟨k, d, l, he⟩
  · obtain ⟨d', l', he⟩ := edge_of_chainUnfolded (hun _ _ _ _ hc)
    exact ⟨k, d', l', he⟩

/-- **An edge leaves a conclusion of the step at its source's time point**. -/
theorem SolvedLaid.edge_conclusion_isSome (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    {s d : TimeMetaId} {k l : Nat} (he : Constraint.edge s k d l ∈ X)
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hs : stepRuleAt? registry (laidTrace registry X cert)
      ((laidRealization registry X cert).iv s) = some (R, st)) :
    ((conclusionsOf registry.theory R st.valuation)[k]?).isSome = true := by
  obtain ⟨-, n₂, -, -, -, hn₂, -, -, -⟩ := hu s k d l he
  obtain ⟨st₂, hst₂, -⟩ := h.stepOfNode hn₂
  have hfacts := h.edge_facts hu he
  rw [stepB_eq h.rules hs, stepB_eq h.rules hst₂] at hfacts
  revert hfacts
  cases (conclusionsOf registry.theory R st.valuation)[k]? <;> simp

/-- **An edge from a conclusion `KD t` enters a node's premise `KD` of a pattern of value `t`**
(`SolvedLaid.edge_facts`). -/
theorem SolvedLaid.edge_into_kd (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    {s d : TimeMetaId} {k l : Nat} (he : Constraint.edge s k d l ∈ X)
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hs : stepRuleAt? registry (laidTrace registry X cert)
      ((laidRealization registry X cert).iv s) = some (R, st)) {t : Sig.GTerm}
    (hk : (conclusionsOf registry.theory R st.valuation)[k]? = some (.KD t)) :
    ∃ n₂ w, Constraint.node d n₂ ∈ X ∧ n₂.premise? l = some (.KD w) ∧
      registry.theory.normTerm (w.eval (valuation registry X)) = t := by
  obtain ⟨-, n₂, -, G, -, hn₂, -, hG, -⟩ := hu s k d l he
  obtain ⟨st₂, hst₂, hag₂⟩ := h.stepOfNode hn₂
  have hfacts := h.edge_facts hu he
  rw [stepB_eq h.rules hs, stepB_eq h.rules hst₂, hk] at hfacts
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hG
  have hPl : (premisesOf registry.theory n₂.rule st₂.valuation)[l]? =
      some (P.evalT registry.theory st₂.valuation) := by
    simp [premisesOf, hP]
  rw [hPl] at hfacts
  simp only [decide_eq_true_eq] at hfacts
  have hPv := evalT_of_node (registry := registry) (X := X)
    (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP)) (fun x hx => hag₂ x hx)
  rw [← hfacts] at hPv
  cases P with
  | KD w₀ =>
      refine ⟨n₂, w₀.subst n₂.σ, hn₂, by simp [Checker.Node.premise?, hP, GFact.subst], ?_⟩
      simp only [GFact.subst, GFactPattern.evalT, GFact.eval,
        registry.theory.normFact_eq, GFact.mapTerms, GFact.KD.injEq] at hPv
      exact hPv.symm
  | _ =>
      simp [GFact.subst, GFactPattern.evalT, GFact.eval,
        registry.theory.normFact_eq, GFact.mapTerms] at hPv

/-- **Where no ordering is pending, a `KD` of a non-transparent application, in a state or
concluded, comes with a `coerce` at every other slot that logs the `KU` of its term**
(`kdBeforeKuMoves`): of a term of the `KD`'s normal form after the definitions, as the move
compares them, that resolves to a non-transparent application. -/
theorem coerced_of_kdBeforeKuMoves_nil {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    {w a : Sig.GTermPattern} {i j : TimeMetaId} {st : Bool}
    (hk : ((Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res w),
      w, i, st) ∈ kdRecords (Resolved.of registry (readCtx X)) X)
    (hj : Constraint.observed (.KU a) j ∈ readCtx X)
    (hwa : (Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res a) =
      (Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res w))
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx X)).res a) = true)
    (hij : i ≠ j) :
    ∃ n, Constraint.node j n ∈ X ∧ n.rule = AttackerRules.coerce Sig := by
  unfold kdBeforeKuMoves at h
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
  have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
  simp only [hwa, hnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
  have hn := List.filterMap_eq_nil_iff.mp hl _ hk
  -- the move is pending unless the slot of the `KU` has the `coerce`
  have hco : (nodesAt X j).any (·.rule == AttackerRules.coerce Sig) = true := by
    by_contra hno
    simp only [Bool.not_eq_true] at hno
    simp [hij, hno] at hn
  obtain ⟨n, hn, hr⟩ := List.any_eq_true.mp hco
  exact ⟨n, mem_nodesAt hn, by simpa using hr⟩

/-- The value of a pattern that is an application is an application. -/
theorem eval_subst_func {σ : TermMetaId → Sig.GTermPattern} {tv : Sig.TermValuation}
    {T : GTheory Sig} {g : Sig.FunSym} {cs : List Sig.GTermPattern}
    (hT : T.NormArgwiseOnConstructors) (hg : Sig.isDestructor g = false) :
    ∃ f args, T.normTerm (((GTermPattern.func g cs).subst σ).eval tv) = .func f args := by
  rw [GTermPattern.subst_func, GTermPattern.eval_func, hT g hg]
  exact ⟨_, _, rfl⟩

/-- **A `KD` of a name read by a node reaches a `coerce` that logs its `KU`**, so where the leaf
observes the `KU` of the name at a slot laid out at a position whose step is no `coerce`, no node
reads the `KD`: the node is a `coerce`, whose `KU` the merges put in the class of that slot
(`SolvedPre.classRep_eq_of_ku`), or a destruction that concludes its own `KD` premise, which logs
nothing, so an edge leaves it (`Followed`) into a later node's `KD` premise.  These are the
readers of a `KD` of a name that normal deduction's requirements leave over a carrier with the
construction's facts (`kd_reader_of_termFacts`): a destruction whose `KD` premise is an
application reads an application.  By induction on the distance to the end of the trace. -/
theorem SolvedLaid.forward (h : SolvedLaid registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified registry.theory X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hND : NormalDeduction.Requirements registry)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st))
    (hco : R ≠ AttackerRules.coerce Sig) {u : Sig.GTermPattern} {sj : TimeMetaId}
    (hs : Constraint.formula (.atom true (.action (.KU u) sj)) ∈ X)
    (hiv : (laidRealization registry X cert).iv sj = j) {t : Sig.GTerm}
    (hut : registry.theory.normTerm (u.eval (valuation registry X)) = t)
    (hnf : ∀ f args, t ≠ .func f args) :
    ∀ (n : Nat) (d : TimeMetaId) (n₂ : Checker.Node Sig) (l : Nat) (w : Sig.GTermPattern),
      (laidTrace registry X cert).length - (laidRealization registry X cert).iv d ≤ n →
      Constraint.node d n₂ ∈ X → n₂.premise? l = some (.KD w) →
      registry.theory.normTerm (w.eval (valuation registry X)) = t → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d n₂ l w hn hn₂ hl hwt
  obtain ⟨st₂, hst₂, hag₂⟩ := h.stepOfNode hn₂
  have hmem := mem_rules_of_stepRuleAt? hst₂
  unfold Checker.Node.premise? at hl
  obtain ⟨P₀, hP₀, hP₀e⟩ := Option.map_eq_some_iff.mp hl
  cases P₀ with
  | KD w₀ =>
      simp only [GFact.subst, GFact.KD.injEq] at hP₀e
      subst hP₀e
      have hreads : DeconstructionFirst.readsKD n₂.rule.rule = true :=
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hP₀, rfl⟩
      rcases kd_reader_of_termFacts hT hND hmem hreads with hrc | ⟨c, keys, ρ, hdes, hcρ⟩
      · -- a `coerce`: its `KU` is in the class of the slot, whose step is no `coerce`
        have hw₀ : w₀ = GTermPattern.x := by
          rw [hrc] at hP₀
          match l, hP₀ with
          | 0, h₀ =>
              simp only [AttackerRules.coerce, List.getElem?_cons_zero, Option.some.injEq,
                GFact.KD.injEq] at h₀
              exact h₀.symm
          | _ + 1, h₀ => simp [AttackerRules.coerce] at h₀
        subst hw₀
        have hA : GActionPattern.KU GTermPattern.x ∈ n₂.rule.rule.actions := by
          rw [hrc]; simp [AttackerRules.coerce]
        obtain ⟨C, hC, hAC⟩ := hau d n₂ hn₂ _ (List.mem_map.mpr ⟨_, hA, rfl⟩)
        have hev := hAC _ h.unifies
        cases C with
        | KU c =>
            simp only [GAction.subst, GActionPattern.evalT, GAction.eval,
              registry.theory.normAction_eq, GAction.mapTerms, GAction.KU.injEq] at hev
            have hct : registry.theory.normTerm (c.eval (valuation registry X)) = t := by
              rw [← hev]; exact hwt
            have hrep := h.classRep_eq_of_ku hfaith hT.namesKept hT.constructionLaws
              (h.mergesN hT hm) hC hs (hct.trans hut.symm)
            have hivd : (laidRealization registry X cert).iv d = j := by
              rw [laidRealization_iv_observed hC, hrep, ← laidRealization_iv_observed hs, hiv]
            rw [hivd, hj] at hst₂
            simp only [Option.some.injEq, Prod.mk.injEq] at hst₂
            exact hco (hst₂.1.trans hrc)
        | _ =>
            simp [GAction.subst, GActionPattern.evalT, GAction.eval,
              registry.theory.normAction_eq, GAction.mapTerms] at hev
      · -- a destruction of a carrier that is no application concludes the `KD`, and an edge
        -- leaves it
        obtain ⟨hact, hconc, hkd⟩ := VariableWalk.destruction?_spec hdes
        have hc : w₀ = c := by
          have : w₀ ∈ n₂.rule.rule.premises.filterMap DeconstructionFirst.kdArg? :=
            List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hP₀, rfl⟩
          rw [hkd] at this
          exact List.mem_singleton.mp this
        subst hc
        have hnc : ∀ g cs, w₀ ≠ .func g cs := by
          rintro g cs rfl
          have hwc : ((GTermPattern.func g cs).subst n₂.σ).constructorOnly = true :=
            h.kd_premise_constructorOnly hn₂ (l := l)
              (w := (GTermPattern.func g cs).subst n₂.σ)
              (by simp [Checker.Node.premise?, hP₀, GFact.subst])
          rw [GTermPattern.subst_func, GTermPattern.constructorOnly_func, Bool.and_eq_true,
            Bool.not_eq_true'] at hwc
          obtain ⟨f, args, hfa⟩ := eval_subst_func (σ := n₂.σ)
            (tv := valuation registry X) (cs := cs) hT.constructorsNormal hwc.1
          exact hnf f args (hwt ▸ hfa)
        have hρ : ρ = w₀ := by
          rcases hcρ with hcρ | ⟨g, cs, hcg⟩
          · exact hcρ.symm
          · exact absurd hcg (hnc g cs)
        subst hρ
        obtain ⟨k, d', l', he⟩ := edge_of_followed hfo hun hn₂ hact hreads
        have hks := h.edge_conclusion_isSome hu he hst₂
        have hk0 : k = 0 := by
          simp only [conclusionsOf, hconc, List.map_cons, List.map_nil] at hks
          cases k with
          | zero => rfl
          | succ k => simp at hks
        subst hk0
        have hck : (conclusionsOf registry.theory n₂.rule st₂.valuation)[0]? =
            some (.KD t) := by
          have hx := evalT_of_node (registry := registry) (X := X) (n := n₂)
            (P := .KD ρ) (fun x hx => Checker.Node.mem_params_of_premise
              (List.mem_of_getElem? hP₀) x (by simpa using hx)) (fun x hx => hag₂ x hx)
          simp only [conclusionsOf, hconc, List.map_cons, List.map_nil,
            List.getElem?_cons_zero, Option.some.injEq]
          rw [hx]
          simp only [GFact.subst, GFactPattern.evalT, GFact.eval,
            registry.theory.normFact_eq, GFact.mapTerms, hwt]
        obtain ⟨n₃, w₃, hn₃, hl₃, hwt₃⟩ := h.edge_into_kd hu he hst₂ hck
        have hlt := h.edge_lt hu he
        have hlen := lt_length_of_stepRuleAt? hst₂
        exact ih _ (by omega) d' n₃ l' w₃ le_rfl hn₃ hl₃ hwt₃
  | _ => simp [GFact.subst] at hP₀e

/-! ## The `KD` merge, and no `KD` after a `KU` -/

/-- **A `KD` the trace read off a leaf concludes is a node's conclusion at a slot laid out at its
position**: the step is a node's (`SolvedLaid.position_cases`), which concludes, under the
construction's valuation, what its rule's conclusion is under the node's instance.  Over every
carrier that invents no name and has the construction laws, where the merges of the logged `KU`
are done as the check compares them, in normal form. -/
theorem SolvedLaid.kd_concluded (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) {t : Sig.GTerm}
    (ht : GFact.KD t ∈ conclusionsOf registry.theory R st.valuation) :
    ∃ q s, X.hasConclusion (.KD q) s = true ∧
      (laidRealization registry X cert).iv s = j ∧
      registry.theory.normTerm (q.eval (valuation registry X)) = t := by
  rcases h.position_cases hK hL hfaith hau hm
    hj with rfl | ⟨s, n, hn, hiv, rfl, hag⟩ |
      ⟨u, s₀, t₀, -, -, -, rfl, hR⟩
  · simp [conclusionsOf, TextbookAttacker.fr, GFactPattern.evalT, GFact.eval,
      registry.theory.normFact_eq, GFact.mapTerms] at ht
  · obtain ⟨P, hP, hPt⟩ := List.mem_map.mp ht
    have hPv := evalT_of_node (registry := registry) (X := X) (n := n)
      (Checker.Node.mem_params_of_conclusion hP) (fun x hx => hag x hx)
    cases P with
    | KD c =>
        refine ⟨c.subst n.σ, s, AttackerMoves.hasConclusion_of_mem hn
          (List.mem_map_of_mem (f := (·.subst n.σ)) hP), hiv, ?_⟩
        rw [hPv] at hPt
        simpa [GFact.subst, GFactPattern.evalT, GFact.eval,
          registry.theory.normFact_eq, GFact.mapTerms] using hPt
    | _ =>
        simp [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
          GFact.mapTerms] at hPt
  · obtain ⟨-, hku⟩ := kuStep_rule hR
    obtain ⟨t', ht', -⟩ := hku _ _ ht
    cases ht'

/-- **The merges of two conclusions of one `KD` are done where no merge move is pending**: the
merges read every node's conclusions `KD` (`concludedKD`). -/
theorem kdMergePairs_nil {D : CriteriaData Sig} (hkd : D.kdUnique = true)
    (h : mergeMoves registry D X (Resolved.of registry (readCtx X)) = []) :
    mergePairs (readCtx X) (concludedKD (Resolved.of registry (readCtx X)) X) = [] := by
  unfold mergeMoves at h
  simp only [hkd, ↓reduceIte, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  exact h.2

/-- A conclusion `KD` of a node is one the merges read. -/
theorem mem_concludedKD_of {q : Sig.GTermPattern} {s : TimeMetaId}
    (h : X.hasConclusion (.KD q) s = true) :
    ((Resolved.of registry (readCtx X)).norm ((Resolved.of registry (readCtx X)).res q), q, s) ∈
      concludedKD (Resolved.of registry (readCtx X)) X := by
  obtain ⟨n, hn, hF⟩ := AttackerMoves.exists_of_hasConclusion h
  exact List.mem_flatMap.mpr ⟨_, hn, List.mem_filterMap.mpr ⟨_, hF, rfl⟩⟩

/-- **The term of a conclusion `KD` of a node of the leaf is within the construction's names**,
and applies no destructor: it is a pattern of the node's rule, a rule of the registry, under the
node's instance, whose patterns are the leaf's (`patWithin_subst_of`). -/
theorem SolvedLaid.kd_arg (h : SolvedLaid registry X cert) {q : Sig.GTermPattern}
    {s : TimeMetaId} (hX : X.hasConclusion (.KD q) s = true) :
    PatWithin (openBase registry X) (usedNames registry X) q ∧
      q.constructorOnly = true := by
  obtain ⟨n, hn, hF⟩ := AttackerMoves.exists_of_hasConclusion hX
  have hpass := Checker.Node.conclusion_passes (h.shape _ hn) hF
  refine ⟨?_, GTermPattern.constructorOnly_of_scope (by simpa using hpass)⟩
  obtain ⟨C, hC, hCq⟩ := List.mem_map.mp hF
  cases C with
  | KD c =>
      simp only [GFact.subst, GFact.KD.injEq] at hCq
      subst hCq
      obtain ⟨st, hst, -⟩ := h.stepOfNode hn
      refine patWithin_subst_of c (patWithin_of_ruleArgs registry (mem_rules_of_stepRuleAt? hst)
        (by simp only [ruleArgs, List.mem_append, List.mem_flatMap]
            exact .inr ⟨_, hC, by simp [factArgs]⟩)) fun m hm => ?_
      exact patWithin_of_constraintArgs registry hn (by
        simp only [constraintArgs, List.mem_map]
        exact ⟨m, Checker.Node.mem_params_of_conclusion hC m (by simpa using hm), rfl⟩)
  | _ => simp [GFact.subst] at hCq

/-- **Two conclusions `KD` of the leaf's nodes of one value under the construction's valuation are
one after the definitions in normal form**, as the merges compare them (`concludedKD`), on every
generic carrier that invents no name and has the construction laws, where the construction's names
are faithful: their patterns are within the construction's names and apply no destructor
(`SolvedLaid.kd_arg`), so they are equal as open terms after the definitions
(`SolvedPre.res_openEq_of_evalT`) and have one open normal form (`normPat_eq_of_openEq`), which is
how the engine reads them (`normNodeTerm_eq_normPat`).  It does not read that normalization
commutes with every constructor: over WireGuard's carrier, `KD(?2)` and `KD(?0)`, with `?2`
resolving to `exp(exp(?0, inv(?4)), ?4)`, are one after the definitions in normal form, `?0`,
though not as the definitions leave them. -/
theorem SolvedLaid.normRes_eq_of_kd (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) {q₁ q₂ : Sig.GTermPattern} {s₁ s₂ : TimeMetaId}
    (h₁ : X.hasConclusion (.KD q₁) s₁ = true) (h₂ : X.hasConclusion (.KD q₂) s₂ = true)
    (hval : registry.theory.normTerm (q₁.eval (valuation registry X)) =
      registry.theory.normTerm (q₂.eval (valuation registry X))) :
    normNodeTerm registry.theory ((leafView registry X cert).res q₁) =
      normNodeTerm registry.theory ((leafView registry X cert).res q₂) := by
  obtain ⟨hw₁, hc₁⟩ := h.kd_arg h₁
  obtain ⟨hw₂, hc₂⟩ := h.kd_arg h₂
  have hopen := h.res_openEq_of_evalT hfaith hw₁ hc₁ hw₂ hc₂ hval
  have hco : ∀ {q : Sig.GTermPattern} {s : TimeMetaId}, X.hasConclusion (.KD q) s = true →
      normNodeTerm registry.theory ((leafView registry X cert).res q) =
        normPat registry.theory ((leafView registry X cert).res q) := fun hq => by
    obtain ⟨n, hn, hF⟩ := AttackerMoves.exists_of_hasConclusion hq
    have hps := Checker.Node.conclusion_passes (h.shape _ hn) hF
    exact normNodeTerm_eq_normPat hK hL
      (h.shape.expand.resolveN_constructorOnly registry.theory _
        (GTermPattern.constructorOnly_of_scope (by simpa using hps)))
      (h.shape.expand.resolveN_wellFormed registry.theory _
        (GTermPattern.wellFormed_of_scope (by simpa using hps)))
  rw [hco h₁, hco h₂]
  exact normPat_eq_of_openEq hopen

/-- **A step of the trace read off a leaf that concludes the `KU` of a term another step concludes
the `KD` of is a `coerce`**, or the term is transparent.  The `KD` is a node's conclusion at a
slot laid out at its step's position (`SolvedLaid.kd_concluded`), and the `KU` is observed at a slot
laid out at the step's position (`SolvedLaid.ku_observed`).  For an application, of a head that is
not transparent, no ordering move being pending, the step there is a `coerce`
(`coerced_of_kdBeforeKuMoves_nil`), or the two slots are laid out at one position, whose step
concludes one fact only (`SolvedLaid.kd_consumed`).  For a name, the readers of the `KD`, at a
premise of a node (`SolvedLaid.kd_consumed`), pass it on to a `coerce` in the class of that slot
(`SolvedLaid.forward`). -/
theorem SolvedLaid.coerce_of_ku_kd (h : SolvedLaid registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified registry.theory X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hND : NormalDeduction.Requirements registry)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    {i j : Nat} {Ri Rj : GLawfulProtocolRule Sig} {sti stj : StepD Sig}
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (Ri, sti))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (Rj, stj)) {t : Sig.GTerm}
    (hkd : GFact.KD t ∈ conclusionsOf registry.theory Ri sti.valuation)
    (hku : GFact.KU t ∈ conclusionsOf registry.theory Rj stj.valuation)
    (htr : transparentB D.transparent t = false) :
    Rj = AttackerRules.coerce Sig := by
  by_contra hco
  obtain ⟨-, -, -, -, -, -, -, d, n₂, l, w, hn₂, hl, -, hwt⟩ :=
    h.kd_consumed hT.namesKept hT.constructionLaws hfaith hau (h.mergesN hT hm) hu hfo hun hND hi
      hkd
  obtain ⟨u, sj, hs, hivj, hut⟩ := h.ku_observed hT.namesKept hT.constructionLaws
      hfaith hau (h.mergesN hT hm)
    hkl halone hj hku
  -- the step at the slot of the `KU` is a node's of the rule of a node there
  have hstep : ∀ {n' : Checker.Node Sig}, Constraint.node sj n' ∈ X → Rj = n'.rule := by
    intro n' hn'
    obtain ⟨st', hst', -⟩ := h.stepOfNode hn'
    rw [hivj, hj] at hst'
    simp only [Option.some.injEq, Prod.mk.injEq] at hst'
    exact hst'.1
  cases t with
  | metaVar e => exact e.elim
  | func f args =>
      -- the `KD`, a conclusion of a node at the slot of the step that concludes it
      obtain ⟨q, s', hs', hivs', hqt⟩ := h.kd_concluded hT.namesKept hT.constructionLaws hfaith
        hau (h.mergesN hT hm) hi hkd
      obtain ⟨hqw, hqc⟩ := h.kd_arg hs'
      have hqt₀ := hqt
      rw [h.normTerm_eval hT hqc] at hqt
      obtain ⟨ps, hps, hlen⟩ := res_func_of_eval (fun m f args => openNames_ne_func m f args) hqt
      -- the `KU` and the `KD` are of one term after the definitions
      obtain ⟨huw, huc⟩ := h.ku_arg hs
      have hres := h.res_eq_of_eval hT hfaith huw huc hqw hqc (hut.trans hqt₀.symm)
      have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
        rw [Resolved.of_res]; rfl
      -- of an application of a head that is not transparent
      have hfd : Sig.isDestructor f = false := by
        have := (h.shape.expand.resolveN_constructorOnly registry.theory
          ((ctxDefs registry.theory (readCtx X)).length + 1) hqc)
        change ((leafView registry X cert).res q).constructorOnly = true at this
        rw [hps, GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      have hnt : nonTransparentHead registry D.transparent
          ((Resolved.of registry (readCtx X)).res q) = true := by
        rw [hRes, hps]
        have htr' : (f, args.length) ∉ D.transparent := by
          simpa [transparentB] using htr
        simp [nonTransparentHead, hT.argwise f hfd, hlen, htr']
      by_cases hss : s' = sj
      · -- one step concludes the `KD` and the `KU`, where it concludes one fact
        subst hss
        have hij : i = j := hivs'.symm.trans hivj
        subst hij
        rw [hi] at hj
        simp only [Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        obtain ⟨-, -, -, -, -, -, hlen1, -⟩ := h.kd_consumed hT.namesKept hT.constructionLaws
          hfaith hau (h.mergesN hT hm) hu hfo hun hND hi hkd
        have h1 : (conclusionsOf registry.theory Ri sti.valuation).length = 1 := by
          simp [conclusionsOf, hlen1]
        match hcs : conclusionsOf registry.theory Ri sti.valuation, h1 with
        | [c], _ =>
            rw [hcs, List.mem_singleton] at hkd hku
            rw [← hkd] at hku
            cases hku
      · -- the slot of the `KU` has a `coerce`
        have hwa : (Resolved.of registry (readCtx X)).res u =
            (Resolved.of registry (readCtx X)).res q := by
          rw [hRes]; exact hres
        have hco' := coerced_of_kdBeforeKuMoves_nil hen hmoves
          (kdRecords_of_conclusion hs')
          (Ctx.mem_expand_of_mem hs rfl) (by rw [hwa]) (by rw [hwa]; exact hnt) hss
        obtain ⟨n', hn', hn'r⟩ := hco'
        exact hco ((hstep hn').trans hn'r)
  | fresh _ =>
      exact h.forward hT hfaith hau hm hu hfo hun hND hj hco hs hivj hut (by simp) _ d n₂ l w
        le_rfl hn₂ hl hwt
  | const _ =>
      exact h.forward hT hfaith hau hm hu hfo hun hND hj hco hs hivj hut (by simp) _ d n₂ l w
        le_rfl hn₂ hl hwt

/-- **Deconstruction before construction on the trace read off a leaf**, where its first half
holds: its second half does (`SolvedLaid.coerce_of_ku_kd`). -/
theorem SolvedLaid.deconstructionFirst (h : SolvedLaid registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified registry.theory X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hND : NormalDeduction.Requirements registry)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    (hfirst : pairwiseOrderedB kdAfterKuPairB (views registry (laidTrace registry X cert)) =
      true) :
    pairwiseOrderedB (deconstructionFirstPairB D.transparent registry.theory.argwise)
      (views registry (laidTrace registry X cert)) = true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  refine deconstructionFirstPairB_of (pairwiseOrderedB_getElem? hfirst hij ha hb)
    fun t hkd hku => ?_
  obtain ⟨Ri, sti, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨Rj, stj, hj, rfl⟩ := h.view_of_getElem? hb
  cases htr : transparentB D.transparent t
  · exact .inl (h.coerce_of_ku_kd hT hfaith hau hm hu hfo hun hND hkl halone hen
      hmoves hi hj hkd hku htr)
  · exact .inr (.inl rfl)

/-- **One position of the trace read off a leaf concludes a `KD`**, where the merges of two
conclusions of one `KD` are done: two positions that conclude it have nodes that conclude it at two
slots (`SolvedLaid.kd_concluded`), of one term after the definitions in normal form
(`SolvedLaid.normRes_eq_of_kd`), which the merges compare and put in one class, laid out at one
position.  Over every generic carrier that invents no name and has the construction laws. -/
theorem SolvedLaid.kd_unique (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkm : mergePairs (readCtx X) (concludedKD (Resolved.of registry (readCtx X)) X) = [])
    {i j : Nat} {R₁ R₂ : GLawfulProtocolRule Sig} {st₁ st₂ : StepD Sig}
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (R₁, st₁))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R₂, st₂)) {t : Sig.GTerm}
    (ht₁ : GFact.KD t ∈ conclusionsOf registry.theory R₁ st₁.valuation)
    (ht₂ : GFact.KD t ∈ conclusionsOf registry.theory R₂ st₂.valuation) : i = j := by
  obtain ⟨q₁, s₁, hs₁, hiv₁, hv₁⟩ := h.kd_concluded hK hL hfaith hau hm hi ht₁
  obtain ⟨q₂, s₂, hs₂, hiv₂, hv₂⟩ := h.kd_concluded hK hL hfaith hau hm hj ht₂
  have hres := h.normRes_eq_of_kd hfaith hK hL hs₁ hs₂ (hv₁.trans hv₂.symm)
  have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
    rw [Resolved.of_res]; rfl
  have hl₁ := mem_concludedKD_of (registry := registry) hs₁
  have hl₂ := mem_concludedKD_of (registry := registry) hs₂
  rw [hRes] at hl₁ hl₂
  change (normNodeTerm registry.theory ((leafView registry X cert).res q₁), q₁, s₁) ∈ _ at hl₁
  change (normNodeTerm registry.theory ((leafView registry X cert).res q₂), q₂, s₂) ∈ _ at hl₂
  rw [hres] at hl₁
  have hrep := classRep_eq_of_logged hkm hl₁ hl₂
  rw [← hiv₁, ← hiv₂, laidRealization_iv_hasConclusion hs₁, laidRealization_iv_hasConclusion hs₂,
    hrep]

/-- **The `KD` merge holds on the trace read off a leaf** (`SolvedLaid.kd_unique`), over every
generic carrier that invents no name and has the construction laws, where the merges are done: the
merges compare the conclusions `KD` after the definitions in normal form, as the trace's values
are. -/
theorem SolvedLaid.kdMerged (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkm : mergePairs (readCtx X) (concludedKD (Resolved.of registry (readCtx X)) X) = []) :
    pairwiseOrderedB (mergedPairB isKDFact) (views registry (laidTrace registry X cert)) =
      true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [mergedPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KD t =>
      cases hc : (stepView registry.theory R₁ st₁).conclusions.contains (.KD t)
      · simp
      · exact absurd (h.kd_unique hK hL hfaith hau hm hkm hi hj (List.contains_iff_mem.mp hc) hf)
          (Nat.ne_of_lt hij)
  | _ => simp [isKDFact]

/-- **Where no ordering is pending, a conclusion `KD` of a node comes before every logging of the
`KU` of its term at another slot**, whatever the term: for a term that is no non-transparent
application (`ltIdx_of_kdBeforeKuMoves_nil`), and for one that is, where the move asks the
ordering with the `coerce` (`kdBeforeKuMoves`). -/
theorem ltIdx_of_kdBeforeKuMoves_nil_of_concluded {D : CriteriaData Sig}
    (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = [])
    {u a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : X.hasConclusion (.KD u) i = true)
    (hj : Constraint.observed (.KU a) j ∈ readCtx X)
    (hua : (Resolved.of registry (readCtx X)).res a = (Resolved.of registry (readCtx X)).res u)
    (hij : i ≠ j) :
    Constraint.ltIdx i j ∈ readCtx X := by
  cases hnt : nonTransparentHead registry D.transparent ((Resolved.of registry (readCtx X)).res u)
  · exact ltIdx_of_kdBeforeKuMoves_nil hen h hc hj hua hnt hij
  · have hk : ((Resolved.of registry (readCtx X)).norm
        ((Resolved.of registry (readCtx X)).res u), u, i, false) ∈ kdRecords (Resolved.of registry (readCtx X)) X := kdRecords_of_conclusion hc
    unfold kdBeforeKuMoves at h
    simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hemp
      exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
    have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
    simp only [hua, hnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
    have hn := List.filterMap_eq_nil_iff.mp hl _ hk
    by_contra hno
    have hc' : (readCtx X).contains (Constraint.ltIdx i j) = false :=
      Bool.eq_false_iff.mpr fun h' => hno (List.contains_iff_mem.mp h')
    have hij' : (i == j) = false := by simpa using hij
    simp only [bne_self_eq_false, Bool.false_or, hij', Bool.false_eq_true, ↓reduceIte, hc',
      Bool.and_false, beq_self_eq_true] at hn
    repeat' split at hn
    all_goals simp at hn

/-- **No `KD` after a `KU` of its term on the trace read off a leaf** (the first half of
deconstruction before construction), where no ordering is pending: the `KU` is observed at a
slot laid out at its position (`SolvedLaid.ku_observed`), the `KD` concluded by a node at one laid
out at its own (`SolvedLaid.kd_concluded`), of one term after the definitions, and the leaf orders
the `KD` first
(`ltIdx_of_kdBeforeKuMoves_nil_of_concluded`). -/
theorem SolvedLaid.kdAfterKu (h : SolvedLaid registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = []) :
    pairwiseOrderedB kdAfterKuPairB (views registry (laidTrace registry X cert)) = true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [kdAfterKuPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KU t =>
      cases hc : (stepView registry.theory R₂ st₂).conclusions.contains (.KD t)
      · simpa using hc
      · exfalso
        obtain ⟨u, si, hsi, hivi, hvi⟩ := h.ku_observed hT.namesKept hT.constructionLaws
            hfaith hau (h.mergesN hT hm)
          hkl halone hi hf
        obtain ⟨q, sj, hsj, hivj, hvj⟩ :=
          h.kd_concluded hT.namesKept hT.constructionLaws hfaith hau (h.mergesN hT hm) hj
            (List.contains_iff_mem.mp hc)
        obtain ⟨huw, huc⟩ := h.ku_arg hsi
        obtain ⟨hqw, hqc⟩ := h.kd_arg hsj
        have hres := h.res_eq_of_eval hT hfaith huw huc hqw hqc (hvi.trans hvj.symm)
        have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
          rw [Resolved.of_res]; rfl
        by_cases hji : sj = si
        · subst hji
          omega
        · have hlt := h.lt_of_ltIdx (ltIdx_of_kdBeforeKuMoves_nil_of_concluded hen hmoves
            hsj (Ctx.mem_expand_of_mem hsi rfl)
            (by rw [hRes]; exact hres) hji)
          omega
  | _ => rfl

/-! ## The criteria on the trace read off a leaf -/

/-- **The trace read off a leaf meets the built-in criteria**: pairing
(`SolvedLaid.noTransparentCoerce`), fresh names (`SolvedLaid.kdFreshNamed`), the `KU` merge
(`SolvedLaid.kuMerged`), the `KD` merge (`SolvedLaid.kdMerged`) and deconstruction before
construction (`SolvedLaid.kdAfterKu`, `SolvedLaid.deconstructionFirst`), at a leaf whose merges
and orderings are done, that no forbidden pattern of pairing or of fresh names closes, on a model
with normal deduction's requirements (`NormalDeduction.Requirements`, which the scope's criteria
carry), over a carrier with the construction's facts (`TermFacts`). -/
theorem SolvedLaid.nonRedundantB_of (h : SolvedLaid registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified registry.theory X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hND : NormalDeduction.Requirements registry)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hic : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    (hkf : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns)
    (hpat : patternCloses D X = false) (hkdu : D.kdUnique = true)
    (hmerge : mergeMoves registry D X (Resolved.of registry (readCtx X)) = [])
    (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D X (Resolved.of registry (readCtx X)) = []) :
    nonRedundantB registry D (laidTrace registry X cert) = true := by
  simp only [nonRedundantB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨⟨h.noTransparentCoerce hT hfaith hau hm htr hic hpat,
    .inr (h.kdFreshNamed hT.namesKept hT.constructionLaws hfaith hau (h.mergesN hT hm) hu hfo hun
      hND hkf hpat)⟩,
    .inr (h.kuMerged hT.namesKept hT.constructionLaws hfaith hau (h.mergesN hT hm) hkl halone)⟩,
    .inr (h.kdMerged hT.namesKept hT.constructionLaws hfaith hau (h.mergesN hT hm)
      (kdMergePairs_nil hkdu hmerge))⟩,
    .inr (h.deconstructionFirst hT hfaith hau hm hu hfo hun hND hkl halone hen hmoves
      (h.kdAfterKu hT hfaith hau hm hkl halone hen hmoves))⟩

end Tamalean.Metatheory.Refutation.SolvedForm
