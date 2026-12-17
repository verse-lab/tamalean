module

public import Tamalean.Metatheory.Search.RealizationSound
public import Tamalean.Metatheory.Search.LayoutSound
public import Tamalean.Metatheory.Normalized.ProvidersReplay
public import Tamalean.Metatheory.Search.Invariant.KULogged
import Tamalean.Metatheory.Normalized.ConstraintEvalSound
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.SolvedFormSound

/-!
# The trace read off a solved leaf replays

The construction reads a trace off a leaf (`laidTrace`): an `fr` step for each name of the
attacker's own in front (`prefixSteps`), then one step for each class of slots, in the order of
the classes (`laidOrder`), and reads providers off the leaf's edges (`laidRealization`,
`readProviders`): a premise with an edge into it takes the edge's source, any other the first
earlier conclusion of its fact.  This file proves that the trace replays where those providers
are a provider assignment (`replayD_isSome_of_providers`), and that they are one, from the
solved check's conditions and the invariant of reached contexts, with two parts left as
hypotheses (`SolvedLaid.replays_of`):

* **Positions** (`laidTrace_getElem?_cases`, `laidOrder_nodup`): every position is in front or a
  class's, and the classes are laid out once each.
* **Side conditions** (`SolvedLaid.sides`): a node's step has its instance's values, which the
  check's condition on the steps' instances finds meeting its rule's sort conditions; every other
  step is of `fr`, `pub` or a rule without side conditions, at a name of the sort it asks.
* **Supplies** (`SolvedLaid.supplies`): a premise with an edge into it has the edge's source,
  which comes before it with its fact (`SolvedLaid.edge_lt`, `SolvedLaid.edge_conclusion`); a
  premise of a node's step that the check reads by its edge has one (`SolvedLaid.edge_entry`, the
  check's condition on supplies); a `KU` premise of a node is logged before the node
  (`Invariant.kuPremisesLogged`) by a step that concludes it, on a registry whose rules that log
  a `KU` conclude it (`SolvedLaid.kuPremise_supplied`); a `KD` premise of a node without an edge
  into it, and the premises of a class without a node, are the two hypotheses (`KDSupplied`,
  `SteplessSupplied`).
* **One consumer for a linear conclusion** (`SolvedLaid.injective`): two linear premises of
  nodes' steps take their edges' sources, which are two where the leaf has no two edges out of
  one linear conclusion into two premises (`edgeUniqueMoves`, the check's condition on
  supplies); a linear premise of a class without a node is at no other position.

The providers read off the leaf also name its edges' sources (`SolvedLaid.edgesProvided`), the
form the realization of its edges and chains reads (`Search.EdgesProvided`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The order of the classes has each class once -/

/-- The depth-first visit keeps an order without repetitions. -/
theorem visit_nodup (E : List (Nat × Nat)) :
    ∀ (fuel r : Nat) (O : List Nat), O.Nodup → (visit E fuel r O).Nodup
  | 0, _, _, h => h
  | fuel + 1, r, O, h => by
      unfold visit
      split
      · exact h
      · dsimp only
        have hfold : ∀ (ps : List Nat) (O₀ : List Nat), O₀.Nodup →
            (ps.foldl (fun order p => visit E fuel p order) O₀).Nodup := by
          intro ps
          induction ps with
          | nil => exact fun _ h => h
          | cons p ps ih => exact fun O₀ h₀ => ih _ (visit_nodup E fuel p O₀ h₀)
        have h' := hfold (sortLE ((E.filter (·.2 == r)).map (·.1))) O h
        split
        · exact h'
        · rename_i hr
          refine List.nodup_append.mpr ⟨h', List.nodup_singleton r, fun a ha b hb hab => ?_⟩
          rw [List.mem_singleton.mp hb] at hab
          exact hr (List.contains_iff_mem.mpr (hab ▸ ha))

/-- **The depth-first order has each class once.** -/
theorem layoutOrder_nodup (reps : List Nat) (E : List (Nat × Nat)) :
    (layoutOrder reps E).Nodup := by
  unfold layoutOrder
  dsimp only
  have key : ∀ (rs : List Nat) (O : List Nat), O.Nodup →
      (rs.foldl (fun order r => visit E (reps.length + 1) r order) O).Nodup := by
    intro rs
    induction rs with
    | nil => exact fun _ h => h
    | cons r rs ih => exact fun O h => ih _ (visit_nodup E _ r O h)
  exact key _ [] List.nodup_nil

/-- **The classes of a leaf are laid out once each.** -/
theorem laidOrder_nodup (X : Ctx Sig) : (laidOrder X).Nodup :=
  layoutOrder_nodup _ _

/-! ## The positions of the trace -/

section Positions

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- The trace read off a leaf is the steps in front, then the classes' steps in their order. -/
theorem laidTrace_eq :
    laidTrace registry X cert =
      prefixSteps registry X cert ++ (laidOrder X).map (SolvedForm.classStep registry X cert) := rfl

/-- **The steps in front are `fr` steps**, one for each name of the attacker's own that a class
derives with `gen_fresh` (`ownNamesOf`). -/
theorem mem_prefixSteps {st : StepD Sig} (h : st ∈ prefixSteps registry X cert) :
    ∃ n ∈ ownNamesOf registry (layoutData registry X cert),
      st = ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh n]⟩ := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
  exact ⟨n, hn, rfl⟩

/-- **A position of the trace is in front or a class's**: a step in front, an `fr` of a name of
the attacker's own, or the step of a laid-out class at its position (`laidPos`). -/
theorem laidTrace_getElem?_cases {j : Nat} {st : StepD Sig}
    (h : (laidTrace registry X cert)[j]? = some st) :
    (j < (prefixSteps registry X cert).length ∧ st ∈ prefixSteps registry X cert) ∨
      ∃ r ∈ laidOrder X, j = laidPos registry X cert r ∧ st = SolvedForm.classStep registry X cert r := by
  rw [laidTrace_eq] at h
  by_cases hj : j < (prefixSteps registry X cert).length
  · rw [List.getElem?_append_left hj] at h
    exact .inl ⟨hj, List.mem_of_getElem? h⟩
  · rw [List.getElem?_append_right (by omega), List.getElem?_map] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    refine .inr ⟨r, List.mem_of_getElem? hr, ?_, rfl⟩
    unfold laidPos
    have hidx : (laidOrder X).idxOf r = j - (prefixSteps registry X cert).length := by
      have hr' := (List.getElem?_eq_some_iff.mp hr).2
      rw [← hr']
      exact List.Nodup.idxOf_getElem (laidOrder_nodup X) _ hlt
    omega

end Positions

/-! ## The views' instances in one class -/

end Tamalean.Metatheory.Refutation.SolvedForm

namespace Tamalean.Engine.Refutation.SolvedForm
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Distinct

/-- **Every class with a step has one among the distinct steps**: the first step of each class
the check reads (`View.distinctSteps`). -/
theorem View.exists_distinctSteps_of_mem_steps {v : View Sig}
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig} (he : e ∈ v.steps) :
    ∃ x ∈ v.distinctSteps, (e.1, x.2.1, x.1, x.2.2) ∈ v.steps := by
  -- the fold keeps one entry for every class it has seen
  have key : ∀ (l : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig))
      (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × Node Sig)),
      (∀ x ∈ l, x ∈ v.steps) → (∀ y ∈ acc, (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps) →
      (∀ y ∈ l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × Node Sig))
          x => match x with
          | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) acc,
        (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps) ∧
      ∀ c, (c ∈ l.map (·.1) ∨ c ∈ acc.map (·.1)) →
        c ∈ (l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × Node Sig))
          x => match x with
          | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) acc).map
          (·.1) := by
    intro l
    induction l with
    | nil =>
        intro acc _ hacc
        exact ⟨hacc, fun c hc => by simpa using hc⟩
    | cons x l ih =>
        intro acc hl hacc
        rw [List.foldl_cons]
        obtain ⟨r, R, s, n⟩ := x
        dsimp only
        have hx := hl _ List.mem_cons_self
        have hl' : ∀ x' ∈ l, x' ∈ v.steps := fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')
        split
        · rename_i hany
          obtain ⟨h1, h2⟩ := ih acc hl' hacc
          refine ⟨h1, fun c hc => h2 c ?_⟩
          simp only [List.map_cons, List.mem_cons] at hc
          rcases hc with (rfl | hc) | hc
          · obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp hany
            exact .inr (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hyc⟩)
          · exact .inl hc
          · exact .inr hc
        · have hacc' : ∀ y ∈ acc ++ [(r, s, R, n)], (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps := by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hacc y hy
            · rw [List.mem_singleton.mp hy]
              exact hx
          obtain ⟨h1, h2⟩ := ih _ hl' hacc'
          refine ⟨h1, fun c hc => h2 c ?_⟩
          simp only [List.map_cons, List.mem_cons] at hc
          rcases hc with (rfl | hc) | hc
          · exact .inr (by simp)
          · exact .inl hc
          · exact .inr (by simp [hc])
  obtain ⟨h1, h2⟩ := key v.steps [] (fun _ h => h) nofun
  obtain ⟨y, hy, hyc⟩ := List.mem_map.mp (h2 e.1 (.inl (List.mem_map.mpr ⟨e, he, rfl⟩)))
  have hmem := h1 y hy
  refine ⟨(y.2.1, y.2.2.1, y.2.2.2), ?_, by rw [← hyc]; exact hmem⟩
  unfold View.distinctSteps
  exact List.mem_map.mpr ⟨y, hy, rfl⟩

end Distinct
end Tamalean.Engine.Refutation.SolvedForm

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The side conditions -/

section Sides

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- A side condition under a substitution holds where the condition holds under the values the
substitution gives its variables. -/
theorem condB_subst (T : GTheory Sig) (σ : TermMetaId → Sig.GTermPattern)
    (c : GTermCondition Sig.toGTermSignature) (ρ : Sig.TermValuation) :
    condB T ρ (c.subst σ) = condB T (fun m => (σ m).eval ρ) c := by
  rw [Bool.eq_iff_iff, condB_iff, condB_iff]
  exact GTermCondition.evalT_subst T σ c ρ

/-- **A side condition on a name of its sort holds**: `isFresh` of a fresh name and `isConst` of a
public one: normalization fixes names (`GTheory.atomsFixed`). -/
theorem condB_of_name {T : GTheory Sig}
    {ρ : Sig.TermValuation} {c : GTermCondition Sig.toGTermSignature}
    (h : match c with
      | .isFresh p => ∃ n, p.eval ρ = .fresh n
      | .isConst p => ∃ k, p.eval ρ = .const k) :
    condB T ρ c = true := by
  obtain ⟨hfr, hco⟩ := T.atomsFixed
  cases c with
  | isFresh p =>
      obtain ⟨n, hn⟩ := h
      simp [condB, hn, hfr]
  | isConst p =>
      obtain ⟨k, hk⟩ := h
      simp [condB, hk, hco]

/-- **The step of an instance the check reads meets its rule's side conditions**, where the
check's condition on the steps' instances holds: the condition reads the first instance of each
class (`View.distinctSteps`), with which every instance of the class is one up to the normalizer
under the construction's valuation (`SolvedPre.evalInst`), and a sort condition the check finds met
holds (`condB_of_sortMet`), reading normal forms only (`condB_congr_norm`). -/
theorem SolvedPre.nodeStep_sides (h : SolvedPre registry X cert)
    (hinst : instanceFailure (leafView registry X cert) = none)
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig}
    (he : e ∈ (leafView registry X cert).steps) :
    e.2.1.rule.sideConditions.all (condB registry.theory
      (SolvedForm.nodeStep registry (valuation registry X) e.2.1 e.2.2.2).valuation) = true := by
  obtain ⟨x, hx, hxe⟩ := View.exists_distinctSteps_of_mem_steps he
  obtain ⟨hR, hagree⟩ := h.evalInst he hxe rfl
  -- the check finds the first instance's side conditions met
  have hmet : ∀ c ∈ x.2.1.rule.sideConditions,
      sortMet (leafView registry X cert) (c.subst x.2.2.inst) = true := by
    intro c hc
    unfold instanceFailure at hinst
    have h1 := List.findSome?_eq_none_iff.mp hinst x hx
    have h2 := List.findSome?_eq_none_iff.mp h1 c hc
    refine Classical.byContradiction fun hne => ?_
    simp only [Bool.not_eq_true] at hne
    simp only [hne] at h2
    cases h2
  -- the step's values at the rule's parameters are the instance's
  obtain ⟨ha, -, -, -⟩ := View.mem_nodes_of_mem_steps he
  obtain ⟨m, -, hm⟩ := h.node_of_mem ha
  have hRm : e.2.1 = m.rule := by
    have := (View.mem_nodes_of_mem_steps he).2.1
    rw [this, hm]
  refine List.all_eq_true.mpr fun c hc => ?_
  have hcx : c ∈ x.2.1.rule.sideConditions := by simpa [hR] using hc
  have hc' := condB_of_sortMet (X := X) (cert := cert.withNodes X)
    (hmet c hcx)
  rw [condB_subst] at hc'
  rw [← hc']
  refine condB_congr_norm fun y hy => ?_
  have hyp : y ∈ e.2.1.rule.params :=
    Checker.Node.mem_params_of_side (n := ⟨e.2.1, []⟩) hc y hy
  rw [SolvedLaid.nodeStep_valuation hm (hRm ▸ hyp)]
  exact hagree y hyp

/-- **The step `loggingStep` finds** is the step of no rule, the attacker's derivation of a `KU`
of a term no step generates (`kuStep`), or one of the copies. -/
theorem loggingStep_cases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (copies : List (StepD Sig))
    (taken : List Sig.GTerm) (a : GAction Sig) :
    loggingStep registry copies taken a = noStep registry ∨
      (∃ t, a = .KU t ∧ taken.contains t = false ∧
        loggingStep registry copies taken a = SolvedForm.kuStep registry t) ∨
      loggingStep registry copies taken a ∈ copies := by
  have key : ∀ (L : List (StepD Sig)), (∀ st ∈ L,
      (∃ t, a = .KU t ∧ taken.contains t = false ∧ st = SolvedForm.kuStep registry t) ∨ st ∈ copies) →
      (L.find? (logsB registry · a)).getD (noStep registry) = noStep registry ∨
      (∃ t, a = .KU t ∧ taken.contains t = false ∧
        (L.find? (logsB registry · a)).getD (noStep registry) = SolvedForm.kuStep registry t) ∨
      (L.find? (logsB registry · a)).getD (noStep registry) ∈ copies := by
    intro L hL
    cases hf : L.find? (logsB registry · a) with
    | none => exact .inl rfl
    | some st =>
        rcases hL st (List.mem_of_find?_eq_some hf) with ⟨t, ha, ht, rfl⟩ | hc
        · exact .inr (.inl ⟨t, ha, ht, rfl⟩)
        · exact .inr (.inr hc)
  unfold loggingStep
  refine key _ fun st hst => ?_
  rcases List.mem_append.mp hst with hown | hcopy
  · left
    cases a with
    | KU t =>
        simp only at hown
        split at hown
        · simp at hown
        · rename_i ht
          rw [List.mem_singleton] at hown
          exact ⟨t, rfl, by simpa using ht, hown⟩
    | _ => simp at hown
  · exact .inr hcopy

/-- **Every step of the trace read off a solved leaf meets its rule's side conditions**: a step
in front is an `fr` of a fresh name, a class's step a node's (`SolvedPre.nodeStep_sides`), the
attacker's derivation of a name (`pub` of a public name, `gen_fresh`) or a construction rule,
which has none, a copy of a node's step, or a dummy `fr` of a fresh name. -/
theorem SolvedLaid.sides (h : SolvedLaid registry X cert)
    (hinst : instanceFailure (leafView registry X cert) = none) :
    ∀ p ∈ instances registry (laidTrace registry X cert),
      p.1.rule.sideConditions.all (condB registry.theory p.2) = true := by
  intro p hp
  obtain ⟨st, hst, hpst⟩ := List.mem_filterMap.mp hp
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hpst
  dsimp only
  -- an `fr` step of a fresh name meets `isFresh`
  have hfr : ∀ n, st = ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh n]⟩ →
      R.rule.sideConditions.all (condB registry.theory st.valuation) = true := by
    rintro n rfl
    have := ruleIndex_spec hR
    simp only [decide_eq_true_eq] at this
    subst this
    refine List.all_eq_true.mpr fun c hc => condB_of_name ?_
    simp only [TextbookAttacker.fr, List.mem_singleton] at hc
    subst hc
    exact ⟨n, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hst
  rcases laidTrace_getElem?_cases hj with ⟨-, hpre⟩ | ⟨r, hr, -, rfl⟩
  · obtain ⟨n, -, rfl⟩ := mem_prefixSteps hpre
    exact hfr n rfl
  · -- a class's step: a node's, the derivation of an observed action, or a dummy `fr`
    cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e =>
        rw [classStep_node hf] at hR ⊢
        have hRR : R = e.2.1 := by simpa [SolvedForm.nodeStep] using (ruleIndex_spec hR).symm
        subst hRR
        exact h.nodeStep_sides hinst (List.mem_of_find?_eq_some hf)
    | none =>
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none => exact hfr _ (classStep_dummy hf hA)
        | some A =>
            rw [classStep_action hf hA] at hR ⊢
            rcases loggingStep_cases registry (nodeSteps registry X cert)
                (nodeNames registry X cert)
                (A.evalT registry.theory (valuation registry X)) with
              hn | ⟨t, -, -, hk⟩ | hc
            · rw [hn] at hR
              simp [noStep] at hR
            · -- the attacker's derivation of a name or an application
              rw [hk] at hR ⊢
              cases t with
              | metaVar e => exact e.elim
              | const k =>
                  have := ruleIndex_spec hR
                  simp only [decide_eq_true_eq] at this
                  subst this
                  refine List.all_eq_true.mpr fun c hc => condB_of_name ?_
                  simp only [AttackerRules.pub, List.mem_singleton] at hc
                  subst hc
                  exact ⟨k, rfl⟩
              | fresh n =>
                  have := ruleIndex_spec hR
                  simp only [decide_eq_true_eq] at this
                  subst this
                  simp [AttackerRules.genFresh]
              | func f args =>
                  have := ruleIndex_spec hR
                  simp only [decide_eq_true_eq] at this
                  simp [this, AttackerRules.kuApplyRule]
            · -- a copy of a node's step
              obtain ⟨e, he, heq⟩ := List.mem_map.mp hc
              rw [← heq] at hR ⊢
              have hRR : R = e.2.1 := by simpa [SolvedForm.nodeStep] using (ruleIndex_spec hR).symm
              subst hRR
              exact h.nodeStep_sides hinst he

end Sides

/-! ## The providers read off the graph -/

section ReadProviders

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The conclusions of a witness's steps, each with its step's position and its own, as
`readProviders` reads them. -/
def concsOf (registry : GRuleRegistry Sig) [RegistryCarrier registry] (w : List (StepD Sig)) :
    List ((Nat × Nat) × GFact Sig) :=
  (instances registry w).zipIdx.flatMap fun ((r, ρ), i) =>
    (conclusionsOf registry.theory r ρ).zipIdx.map fun (f, k) => ((i, k), f)

theorem mem_concsOf {w : List (StepD Sig)} {i k : Nat} {f : GFact Sig} :
    ((i, k), f) ∈ concsOf registry w ↔
      (concsAt registry.theory (instances registry w) i)[k]? = some f := by
  unfold concsOf concsAt
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨r, ρ, i', hi, f', k', hk, ⟨rfl, rfl⟩, rfl⟩
    rw [List.mk_mem_zipIdx_iff_getElem?] at hi hk
    rw [hi]
    exact hk
  · intro h
    cases hI : (instances registry w)[i]? with
    | none => simp [hI] at h
    | some p =>
        rw [hI] at h
        exact ⟨p.1, p.2, i, List.mk_mem_zipIdx_iff_getElem?.mpr hI, f, k,
          List.mk_mem_zipIdx_iff_getElem?.mpr h, ⟨rfl, rfl⟩, rfl⟩

/-- **The entry `readProviders` gives premise `l` of step `j`**, of the fact `f`: the first entry
of `edges` into it, else the first earlier conclusion of `f`. -/
def providerEntry (registry : GRuleRegistry Sig) [RegistryCarrier registry] (w : List (StepD Sig))
    (edges : List ((Nat × Nat) × (Nat × Nat))) (j l : Nat) (f : GFact Sig) :
    Option ((Nat × Nat) × (Nat × Nat)) :=
  match edges.find? (·.1 == (j, l)) with
  | some e => some e
  | none => ((concsOf registry w).find? fun ((i, _), g) => i < j && g == f).map
      fun (p, _) => ((j, l), p)

theorem readProviders_eq (w : List (StepD Sig)) (edges : List ((Nat × Nat) × (Nat × Nat))) :
    readProviders registry w edges =
      (instances registry w).zipIdx.flatMap fun ((r, ρ), j) =>
        (premisesOf registry.theory r ρ).zipIdx.filterMap fun (f, l) =>
          providerEntry registry w edges j l f := rfl

/-- The entry of premise `l` of step `j` is keyed by it. -/
theorem providerEntry_key {w : List (StepD Sig)} {edges : List ((Nat × Nat) × (Nat × Nat))}
    {j l : Nat} {f : GFact Sig} {e : (Nat × Nat) × (Nat × Nat)}
    (h : providerEntry registry w edges j l f = some e) : e.1 = (j, l) := by
  unfold providerEntry at h
  split at h
  · rename_i e' he'
    cases h
    simpa using List.find?_some he'
  · obtain ⟨⟨p, g⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-- The entries `readProviders` lists are those of the premises of the witness's steps. -/
theorem mem_readProviders {w : List (StepD Sig)} {edges : List ((Nat × Nat) × (Nat × Nat))}
    {e : (Nat × Nat) × (Nat × Nat)} :
    e ∈ readProviders registry w edges ↔ ∃ j l f,
      (premsAt registry.theory (instances registry w) j)[l]? = some f ∧
        providerEntry registry w edges j l f = some e := by
  rw [readProviders_eq]
  simp only [List.mem_flatMap, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨r, ρ, j, hj, f, l, hl, he⟩
    rw [List.mk_mem_zipIdx_iff_getElem?] at hj hl
    exact ⟨j, l, f, by simp [premsAt, hj, hl], he⟩
  · rintro ⟨j, l, f, hf, he⟩
    cases hI : (instances registry w)[j]? with
    | none => simp [premsAt, hI] at hf
    | some p =>
        simp only [premsAt, hI] at hf
        exact ⟨p.1, p.2, j, List.mk_mem_zipIdx_iff_getElem?.mpr hI, f, l,
          List.mk_mem_zipIdx_iff_getElem?.mpr hf, he⟩

/-- **The provider `readProviders` names for a premise** is its entry's
(`providerEntry`): the entries are keyed by the premises, one each. -/
theorem find?_readProviders {w : List (StepD Sig)} {edges : List ((Nat × Nat) × (Nat × Nat))}
    {j l : Nat} {f : GFact Sig}
    (hf : (premsAt registry.theory (instances registry w) j)[l]? = some f) :
    (readProviders registry w edges).find? (·.1 == (j, l)) =
      providerEntry registry w edges j l f := by
  -- an entry keyed by the premise is its entry
  have huniq : ∀ e ∈ readProviders registry w edges, e.1 = (j, l) →
      providerEntry registry w edges j l f = some e := by
    intro e he hk
    obtain ⟨j', l', f', hf', he'⟩ := mem_readProviders.mp he
    rw [providerEntry_key he', Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [hf] at hf'
    cases hf'
    exact he'
  cases hp : providerEntry registry w edges j l f with
  | none =>
      refine List.find?_eq_none.mpr fun e he hk => ?_
      rw [huniq e he (by simpa using hk)] at hp
      cases hp
  | some e₀ =>
      have he₀ : e₀ ∈ readProviders registry w edges :=
        mem_readProviders.mpr ⟨j, l, f, hf, hp⟩
      have hk₀ := providerEntry_key hp
      cases hfind : (readProviders registry w edges).find? (·.1 == (j, l)) with
      | none =>
          exact absurd (List.find?_eq_none.mp hfind e₀ he₀) (by simp [hk₀])
      | some e₁ =>
          have hk₁ : e₁.1 = (j, l) := by simpa using List.find?_some hfind
          rw [huniq e₁ (List.mem_of_find?_eq_some hfind) hk₁] at hp
          exact hp

/-- **The provider `readProviders` names for a premise**, read through `find?`: the source of the
first entry of `edges` into it, else the first earlier conclusion of its fact. -/
theorem readProviders_π {w : List (StepD Sig)} {edges : List ((Nat × Nat) × (Nat × Nat))}
    {j l : Nat} {f : GFact Sig} (hf : (traceOfD registry w).premise? j l = some f) :
    ((readProviders registry w edges).find? (·.1 == (j, l))).map (·.2) =
      match edges.find? (·.1 == (j, l)) with
      | some e => some e.2
      | none => ((concsOf registry w).find? fun ((i, _), g) => i < j && g == f).map (·.1) := by
  rw [traceOfD, premise?_traceOf] at hf
  rw [find?_readProviders hf]
  unfold providerEntry
  split
  · rfl
  · rw [Option.map_map]
    rfl

/-- **The providers read off a graph supply every premise**, where an entry of `edges` into a
premise names an earlier conclusion of its fact, and a premise without one has an earlier
conclusion of its fact. -/
theorem supplies_readProviders {w : List (StepD Sig)} {edges : List ((Nat × Nat) × (Nat × Nat))}
    (hedge : ∀ j l f e, (traceOfD registry w).premise? j l = some f →
      edges.find? (·.1 == (j, l)) = some e →
      e.2.1 < j ∧ (traceOfD registry w).conclusion? e.2.1 e.2.2 = some f)
    (hfall : ∀ j l f, (traceOfD registry w).premise? j l = some f →
      edges.find? (·.1 == (j, l)) = none →
      ∃ i k, i < j ∧ (traceOfD registry w).conclusion? i k = some f)
    {j l : Nat} {f : GFact Sig} (hf : (traceOfD registry w).premise? j l = some f) :
    ∃ i k, ((readProviders registry w edges).find? (·.1 == (j, l))).map (·.2) = some (i, k) ∧
      i < j ∧ (traceOfD registry w).conclusion? i k = some f := by
  rw [readProviders_π hf]
  cases he : edges.find? (·.1 == (j, l)) with
  | some e =>
      obtain ⟨hlt, hc⟩ := hedge j l f e hf he
      exact ⟨e.2.1, e.2.2, rfl, hlt, hc⟩
  | none =>
      obtain ⟨i, k, hik, hc⟩ := hfall j l f hf he
      have hmem : ((i, k), f) ∈ concsOf registry w := by
        rw [mem_concsOf, ← conclusion?_traceOf]
        exact hc
      cases hfind : (concsOf registry w).find? (fun ((i, _), g) => i < j && g == f) with
      | none =>
          exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp [hik])
      | some x =>
          obtain ⟨⟨i', k'⟩, g⟩ := x
          have hp := List.find?_some hfind
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
          obtain ⟨hi', rfl⟩ := hp
          have hm := List.mem_of_find?_eq_some hfind
          rw [mem_concsOf, ← conclusion?_traceOf] at hm
          exact ⟨i', k', rfl, hi', hm⟩

end ReadProviders

/-! ## The edges of the leaf, on the trace -/

section Edges

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- **The entries the realization reads off the leaf's edges** (`laidRealization`): for each edge,
its target's position and premise, with its source's position and conclusion. -/
def laidEdges (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig) :
    List ((Nat × Nat) × (Nat × Nat)) :=
  X.filterMap fun c => match c with
    | .edge src k tgt l =>
        some ((laidPos registry X cert (classRep (slotClasses (readCtx X)) tgt.val), l),
          (laidPos registry X cert (classRep (slotClasses (readCtx X)) src.val), k))
    | _ => none

/-- The realization's providers are read off the trace and the leaf's edges. -/
theorem laidRealization_providers :
    (laidRealization registry X cert).providers =
      readProviders registry (laidTrace registry X cert) (laidEdges registry X cert) := rfl

/-- An entry of the leaf's edges is an edge of the leaf, at its slots' time points. -/
theorem mem_laidEdges {e : (Nat × Nat) × (Nat × Nat)} (he : e ∈ laidEdges registry X cert) :
    ∃ s k t l, Constraint.edge s k t l ∈ X ∧
      e = (((laidRealization registry X cert).iv t, l),
        ((laidRealization registry X cert).iv s, k)) := by
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp he
  cases c with
  | edge s k t l =>
      cases hce
      refine ⟨s, k, t, l, hc, ?_⟩
      rw [laidRealization_iv (List.mem_flatMap.mpr ⟨_, hc, by
          simp [Constraint.freeSlots, Constraint.timeMetas]⟩),
        laidRealization_iv (List.mem_flatMap.mpr ⟨_, hc, by
          simp [Constraint.freeSlots, Constraint.timeMetas]⟩)]
  | _ => cases hce

/-- **An ordering of a laid leaf's expansion holds at the time points of the trace**: the layout
follows the orderings, which have no cycle (`layoutOrder_follows`). -/
theorem SolvedLaid.lt_of_ltIdx (h : SolvedLaid registry X cert) {i j : TimeMetaId}
    (hc : Constraint.ltIdx i j ∈ readCtx X) :
    (laidRealization registry X cert).iv i < (laidRealization registry X cert).iv j := by
  have hi : i ∈ X.flatMap Constraint.freeSlots :=
    freeSlot_mem_of_mem_readCtx hc (by simp [Constraint.ltIdx, Constraint.freeSlots,
      NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
  have hj : j ∈ X.flatMap Constraint.freeSlots :=
    freeSlot_mem_of_mem_readCtx hc (by simp [Constraint.ltIdx, Constraint.freeSlots,
      NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
  rw [laidRealization_iv hi, laidRealization_iv hj]
  unfold laidPos laidOrder
  have := layoutOrder_follows h.acyclic (fun _ _ h => mem_classReps_of_classOrderings_readCtx h)
    (a := classRep (slotClasses (readCtx X)) i.val)
    (b := classRep (slotClasses (readCtx X)) j.val) (by
      unfold classEdges classOrderings
      exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hc, rfl⟩))
  omega

/-- **An edge of a laid leaf goes forward on the trace**: the leaf's expansion orders its slots. -/
theorem SolvedLaid.edge_lt (h : SolvedLaid registry X cert) (hu : EdgesUnified registry.theory X)
    {s t : TimeMetaId} {k l : Nat} (he : Constraint.edge s k t l ∈ X) :
    (laidRealization registry X cert).iv s < (laidRealization registry X cert).iv t := by
  obtain ⟨n, -, -, -, hn, -⟩ := hu s k t l he
  refine h.lt_of_ltIdx ?_
  unfold readCtx Ctx.expand
  have hany : X.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, hn, rfl⟩
  simp only [hany, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨_, he, by simp [Constraint.expandOne, Constraint.ltIdx]⟩

/-- **An edge of a laid leaf supplies its premise on the trace**: the premise at its target's time
point is the conclusion at its source's (`SolvedLaid.edge_facts`). -/
theorem SolvedLaid.edge_conclusion (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    {s t : TimeMetaId} {k l : Nat} (he : Constraint.edge s k t l ∈ X) {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise?
      ((laidRealization registry X cert).iv t) l = some f) :
    (traceOfD registry (laidTrace registry X cert)).conclusion?
      ((laidRealization registry X cert).iv s) k = some f := by
  have hfacts := h.edge_facts hu he
  rw [traceOfD, premise?_traceOf] at hf
  rw [traceOfD, conclusion?_traceOf]
  unfold stepB at hfacts
  unfold premsAt at hf
  unfold concsAt
  split at hfacts
  · rename_i p hp
    rw [hp]
    split at hfacts
    · rename_i p' hp'
      rw [hp'] at hf
      dsimp only at hfacts hf
      split at hfacts
      · rename_i a b ha hb
        simp only [decide_eq_true_eq] at hfacts
        rw [hb] at hf
        cases hf
        rw [ha, hfacts]
      · cases hfacts
    · cases hfacts
  · cases hfacts

/-- **The entries of the leaf's edges name earlier conclusions of the premises they enter.** -/
theorem SolvedLaid.laidEdges_supply (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    {j l : Nat} {f : GFact Sig} {e : (Nat × Nat) × (Nat × Nat)}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise? j l = some f)
    (he : (laidEdges registry X cert).find? (·.1 == (j, l)) = some e) :
    e.2.1 < j ∧
      (traceOfD registry (laidTrace registry X cert)).conclusion? e.2.1 e.2.2 = some f := by
  have hk : e.1 = (j, l) := by simpa using List.find?_some he
  obtain ⟨s, k, t, l', hst, rfl⟩ := mem_laidEdges (List.mem_of_find?_eq_some he)
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact ⟨h.edge_lt hu hst, h.edge_conclusion hu hst hf⟩

end Edges

/-! ## The trace's facts, position by position -/

section Facts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- **The premises of the trace at a position** are the premises of its step there. -/
theorem SolvedLaid.premise?_eq (h : SolvedLaid registry X cert) {k : Nat}
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hst : stepRuleAt? registry (laidTrace registry X cert) k = some (R, st)) (l : Nat) :
    (traceOfD registry (laidTrace registry X cert)).premise? k l =
      (premisesOf registry.theory R st.valuation)[l]? := by
  rw [traceOfD, premise?_traceOf]
  simp [premsAt, getElem?_instances h.rules, hst]

/-- **The conclusions of the trace at a position** are the conclusions of its step there. -/
theorem SolvedLaid.conclusion?_eq (h : SolvedLaid registry X cert) {k : Nat}
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hst : stepRuleAt? registry (laidTrace registry X cert) k = some (R, st)) (l : Nat) :
    (traceOfD registry (laidTrace registry X cert)).conclusion? k l =
      (conclusionsOf registry.theory R st.valuation)[l]? := by
  rw [traceOfD, conclusion?_traceOf]
  simp [concsAt, getElem?_instances h.rules, hst]

/-- A position the trace has a premise at is a position of a step of a rule of the registry. -/
theorem SolvedLaid.stepRuleAt?_of_premise? (h : SolvedLaid registry X cert) {k l : Nat}
    {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise? k l = some f) :
    ∃ R st, stepRuleAt? registry (laidTrace registry X cert) k = some (R, st) ∧
      (laidTrace registry X cert)[k]? = some st := by
  rw [traceOfD, premise?_traceOf, premsAt, getElem?_instances h.rules] at hf
  cases hst : stepRuleAt? registry (laidTrace registry X cert) k with
  | none => simp [hst] at hf
  | some p =>
      refine ⟨p.1, p.2, rfl, ?_⟩
      unfold stepRuleAt? at hst
      obtain ⟨st, hst', hR⟩ := Option.bind_eq_some_iff.mp hst
      obtain ⟨R, -, rfl⟩ := Option.map_eq_some_iff.mp hR
      exact hst'

/-- A position the trace has a conclusion at is a position of a step of a rule of the registry,
which concludes it. -/
theorem SolvedLaid.stepRuleAt?_of_conclusion? (h : SolvedLaid registry X cert) {k l : Nat}
    {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).conclusion? k l = some f) :
    ∃ R st, stepRuleAt? registry (laidTrace registry X cert) k = some (R, st) ∧
      f ∈ conclusionsOf registry.theory R st.valuation := by
  have hf' := hf
  rw [traceOfD, conclusion?_traceOf, concsAt, getElem?_instances h.rules] at hf
  cases hst : stepRuleAt? registry (laidTrace registry X cert) k with
  | none => simp [hst] at hf
  | some p =>
      refine ⟨p.1, p.2, rfl, ?_⟩
      rw [h.conclusion?_eq hst] at hf'
      exact List.mem_of_getElem? hf'

/-- **A step that logs `KU x` concludes it**, on a registry whose rules that log a `KU` conclude
it (`GRuleRegistry.kuConcluded`): the step's label is its rule's actions under its values, and the
rule concludes the `KU` it logs. -/
theorem kuConcluded_label {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hkc : registry.kuConcluded)
    {R : GLawfulProtocolRule Sig} (hR : R ∈ registry.rules) {st : StepD Sig} {x : Sig.GTerm}
    (hx : GAction.KU x ∈ (stepView registry.theory R st).label) :
    GFact.KU x ∈ conclusionsOf registry.theory R st.valuation := by
  simp only [stepView, List.mem_map] at hx
  obtain ⟨A, hA, hAx⟩ := hx
  cases A with
  | KU q =>
      have hq := hkc R hR q hA
      refine List.mem_map.mpr ⟨_, hq, ?_⟩
      simp only [GActionPattern.evalT, GFactPattern.evalT, GAction.eval,
        GFact.eval, registry.theory.normAction_eq, registry.theory.normFact_eq,
        GAction.mapTerms, GFact.mapTerms] at hAx ⊢
      cases hAx
      rfl
  | _ =>
      simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
        GAction.mapTerms] at hAx

/-- **The step at the time point of an observed `KU` concludes it**, on a registry whose rules
that log a `KU` conclude it: the step logs the action (`SolvedLaid.action_logged`). -/
theorem SolvedLaid.ku_concluded (h : SolvedLaid registry X cert) (hkc : registry.kuConcluded)
    {u : Sig.GTermPattern} {t : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action (.KU u) t)) ∈ X) :
    ∃ k, (traceOfD registry (laidTrace registry X cert)).conclusion?
        ((laidRealization registry X cert).iv t) k =
      some ((GFactPattern.KU u).evalT registry.theory (valuation registry X)) := by
  obtain ⟨R, st, hst, hmem⟩ := h.action_logged hc
  have hR : R ∈ registry.rules := by
    unfold stepRuleAt? at hst
    obtain ⟨st', -, hR⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨R', hR', h'⟩ := Option.map_eq_some_iff.mp hR
    cases h'
    exact List.mem_of_getElem? hR'
  have hku : (GActionPattern.KU u).evalT registry.theory (valuation registry X) =
      .KU (registry.theory.normTerm (u.eval (valuation registry X))) := by
    simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
      GAction.mapTerms]
  rw [hku] at hmem
  have hc' := kuConcluded_label hkc hR hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc'
  refine ⟨k, ?_⟩
  rw [h.conclusion?_eq hst, hk]
  simp [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq, GFact.mapTerms]

end Facts

/-! ## The premises of a node's step -/

section NodePremises

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- **The construction's valuation solves the leaf's equations**, at a leaf that passes the
condition on equations (`unifies_resolve`). -/
theorem SolvedPre.unifies (h : SolvedPre registry X cert) :
    Unifies registry.theory (valuation registry X) X := by
  have hv : valuation registry X = fun m =>
      ((leafView registry X cert).res (.metaVar m)).eval (openNames registry X) :=
    funext fun m => eval_valuation_leaf registry X (.metaVar m)
  rw [hv]
  exact unifies_resolve (cert := cert.withNodes X) h.noEquationFailure (openNames registry X)

/-- **The premise of the trace at a node's slot** is the node's premise under the construction's
valuation (`SolvedLaid.stepOfNode`). -/
theorem SolvedLaid.node_premise? (h : SolvedLaid registry X cert) {s₀ : TimeMetaId}
    {m : Checker.Node Sig} (hn : Constraint.node s₀ m ∈ X) {l : Nat} {P : GFactPattern Sig}
    (hP : m.rule.rule.premises[l]? = some P) :
    (traceOfD registry (laidTrace registry X cert)).premise?
        ((laidRealization registry X cert).iv s₀) l =
      some ((P.subst m.σ).evalT registry.theory (valuation registry X)) := by
  obtain ⟨st, hst, hag⟩ := h.stepOfNode hn
  rw [h.premise?_eq hst, premisesOf, List.getElem?_map, hP, Option.map_some]
  rw [evalT_of_node (fun x hx =>
    Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP) x hx) hag]

/-- **A `KU` premise of a node has an earlier conclusion on the trace**: the leaf logs it before
the node (`KUPremisesLogged`, a field of the invariant), at a slot whose step concludes it, on a
registry whose rules that log a `KU` conclude it (`SolvedLaid.ku_concluded`); the leaf's
equations, which the construction's valuation solves, make the logging the premise's `KU`. -/
theorem SolvedLaid.kuPremise_supplied (h : SolvedLaid registry X cert)
    (hku : KUPremisesLogged registry.theory X) (hkc : registry.kuConcluded)
    {s₀ : TimeMetaId} {m : Checker.Node Sig} (hn : Constraint.node s₀ m ∈ X) {l : Nat}
    {t : Sig.GTermPattern} (hl : m.premise? l = some (.KU t)) :
    ∃ i k, i < (laidRealization registry X cert).iv s₀ ∧
      (traceOfD registry (laidTrace registry X cert)).conclusion? i k =
        some ((GFactPattern.KU t).evalT registry.theory (valuation registry X)) := by
  obtain ⟨B, j', hB, hu, ho⟩ := hku s₀ m hn l t hl
  have hev := hu _ h.unifies
  cases B with
  | KU b =>
      obtain ⟨k, hk⟩ := h.ku_concluded hkc hB
      refine ⟨_, k, h.lt_of_ltIdx (ho.mem_expand hn), ?_⟩
      rw [hk]
      simp only [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval,
        GAction.mapTerms, GAction.KU.injEq] at hev
      simp only [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval,
        GFact.mapTerms, hev]
  | _ =>
      simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval,
        GAction.mapTerms] at hev

/-- **A premise of a node that the check reads by its edge has an entry among the leaf's
edges**, where no premise position of a node is without an edge (`unsuppliedOccurrences`, the
check's condition on supplies): an edge of the leaf ends at the premise, in the node's class. -/
theorem SolvedLaid.edge_entry (hsup : unsuppliedOccurrences X = []) {s₀ : TimeMetaId}
    {m : Checker.Node Sig} (hn : Constraint.node s₀ m ∈ X) {l : Nat} {P : GFactPattern Sig}
    (hP : m.rule.rule.premises[l]? = some P) (hb : byEdge (P.subst m.σ) = true) :
    ((laidEdges registry X cert).find?
      (·.1 == ((laidRealization registry X cert).iv s₀, l))).isSome = true := by
  -- the position is one the check reads by its edge
  have hpos : (s₀, l, P.subst m.σ) ∈ nodePremisePositions X := by
    refine List.mem_flatMap.mpr ⟨_, hn, List.mem_map.mpr ⟨(P.subst m.σ, l), ?_, rfl⟩⟩
    rw [List.mk_mem_zipIdx_iff_getElem?, Checker.Node.premises, List.getElem?_map, hP]
    rfl
  have hfilt : (s₀, l, P.subst m.σ) ∈ (nodePremisePositions X).filter fun x => byEdge x.2.2 :=
    List.mem_filter.mpr ⟨hpos, hb⟩
  unfold unsuppliedOccurrences at hsup
  dsimp only at hsup
  split at hsup
  · rename_i hemp
    rw [List.isEmpty_iff] at hemp
    rw [hemp] at hfilt
    cases hfilt
  · have := List.filterMap_eq_nil_iff.mp hsup _ hfilt
    dsimp only at this
    split at this
    · rename_i htg
      obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp htg)
      cases c with
      | edge src k tgt l' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hce
          obtain ⟨hcls, rfl⟩ := hce
          refine List.find?_isSome.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, ?_⟩
          have hs₀ : s₀ ∈ X.flatMap Constraint.freeSlots :=
            List.mem_flatMap.mpr ⟨_, hn, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
          rw [laidRealization_iv hs₀, slotClasses_readCtx, hcls]
          simp
      | _ => cases hce
    · cases this

end NodePremises

/-! ## The provider assignment of the trace -/

section Assembly

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- **A fact is persistent where its pattern is not linear**: evaluation keeps a fact's kind. -/
theorem isPersistent_evalT (T : GTheory Sig) (F : GFactPattern Sig) (ρ : Sig.TermValuation) :
    (F.evalT T ρ).isPersistent = !F.isLinear := by
  cases F <;> simp [GFactPattern.evalT, GFact.eval, T.normFact_eq, GFact.mapTerms,
    GFact.isPersistent, GFactPattern.isLinear]

/-- An `fr` step has no premise. -/
theorem premisesOf_fr (T : GTheory Sig) (ρ : Sig.TermValuation) :
    premisesOf T (TextbookAttacker.fr Sig) ρ = [] := rfl

/-- **A position of the trace with a premise is the position of a class with a node, or of a
class without one that observes an action**: the steps in front and the dummy steps are `fr`
steps, which have none. -/
theorem SolvedLaid.class_of_premise? (h : SolvedLaid registry X cert) {j l : Nat}
    {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise? j l = some f) :
    ∃ r ∈ laidOrder X, j = laidPos registry X cert r ∧
      ((∃ e, (leafView registry X cert).steps.find? (·.1 == r) = some e) ∨
        ((leafView registry X cert).steps.find? (·.1 == r) = none ∧
          ∃ A, classAction? (readCtx X) (leafView registry X cert).cls r = some A)) := by
  obtain ⟨R, st, hst, hj⟩ := h.stepRuleAt?_of_premise? hf
  rw [h.premise?_eq hst] at hf
  -- an `fr` step has no premise
  have hnofr : ∀ n, st ≠ ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh n]⟩ := by
    rintro n rfl
    unfold stepRuleAt? at hst
    obtain ⟨st', hst', hR⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨R', hR', h'⟩ := Option.map_eq_some_iff.mp hR
    cases h'
    rw [hj] at hst'
    cases hst'
    have := ruleIndex_spec hR'
    simp only [decide_eq_true_eq] at this
    subst this
    rw [premisesOf_fr] at hf
    cases hf
  rcases laidTrace_getElem?_cases hj with ⟨-, hpre⟩ | ⟨r, hr, rfl, rfl⟩
  · obtain ⟨n, -, rfl⟩ := mem_prefixSteps hpre
    exact absurd rfl (hnofr n)
  · refine ⟨r, hr, rfl, ?_⟩
    cases hfind : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e => exact .inl ⟨e, rfl⟩
    | none =>
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | some A => exact .inr ⟨rfl, A, rfl⟩
        | none => exact absurd (classStep_dummy hfind hA) (hnofr _)

/-- **A class with a node has the node's slot**, whose time point is the class's position. -/
theorem SolvedLaid.node_of_find? (h : SolvedLaid registry X cert) {r : Nat}
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig}
    (hf : (leafView registry X cert).steps.find? (·.1 == r) = some e) :
    ∃ s₀ m, Constraint.node s₀ m ∈ X ∧
      (laidRealization registry X cert).iv s₀ = laidPos registry X cert r := by
  have he := List.mem_of_find?_eq_some hf
  have hr : e.1 = r := by simpa using List.find?_some hf
  obtain ⟨ha, -, -, he1⟩ := View.mem_nodes_of_mem_steps he
  obtain ⟨m, hm, -⟩ := h.node_of_mem ha
  refine ⟨_, m, hm, ?_⟩
  rw [laidRealization_iv (List.mem_flatMap.mpr ⟨_, hm, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩), ← he1, hr]

/-- **What the replay reads of the classes without a node**: the premises of their steps have
earlier conclusions of their facts, and a linear one is a premise at no other position. -/
structure SteplessSupplied (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig) :
    Prop where
  supplied : ∀ r ∈ laidOrder X, (leafView registry X cert).steps.find? (·.1 == r) = none →
    ∀ l f, (traceOfD registry (laidTrace registry X cert)).premise?
      (laidPos registry X cert r) l = some f →
      ∃ i k, i < laidPos registry X cert r ∧
        (traceOfD registry (laidTrace registry X cert)).conclusion? i k = some f
  linear : ∀ r ∈ laidOrder X, (leafView registry X cert).steps.find? (·.1 == r) = none →
    ∀ l f, (traceOfD registry (laidTrace registry X cert)).premise?
      (laidPos registry X cert r) l = some f → f.isPersistent = false →
      ∀ j' l', (traceOfD registry (laidTrace registry X cert)).premise? j' l' = some f →
        j' = laidPos registry X cert r ∧ l' = l

/-- **What the replay reads of the `KD` premises of the nodes**: a premise without an entry
among the leaf's edges has an earlier conclusion of its fact.  The solved check gives it, by
an edge or a chain into the premise, or by a step ordered before it that concludes it, as its
reading of a `KD` premise is decided. -/
def KDSupplied (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig) : Prop :=
  ∀ s₀ (m : Checker.Node Sig), Constraint.node s₀ m ∈ X → ∀ l t, m.premise? l = some (.KD t) →
    (laidEdges registry X cert).find? (·.1 == ((laidRealization registry X cert).iv s₀, l)) =
      none →
    ∃ i k, i < (laidRealization registry X cert).iv s₀ ∧
      (traceOfD registry (laidTrace registry X cert)).conclusion? i k =
        some ((GFactPattern.KD t).evalT registry.theory (valuation registry X))

/-- **Every premise without an entry among the leaf's edges has an earlier conclusion of its
fact**: at a class with a node, a premise the check reads by its edge has one
(`SolvedLaid.edge_entry`), a `KU` premise is logged before the node by a step that concludes it
(`SolvedLaid.kuPremise_supplied`), and a `KD` premise is supplied (`KDSupplied`); at a class
without one, as `SteplessSupplied` says. -/
theorem SolvedLaid.fallback (h : SolvedLaid registry X cert)
    (hsup : unsuppliedOccurrences X = []) (hku : KUPremisesLogged registry.theory X)
    (hkc : registry.kuConcluded) (hKD : KDSupplied registry X cert)
    (hSL : SteplessSupplied registry X cert) {j l : Nat} {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise? j l = some f)
    (hne : (laidEdges registry X cert).find? (·.1 == (j, l)) = none) :
    ∃ i k, i < j ∧ (traceOfD registry (laidTrace registry X cert)).conclusion? i k = some f := by
  obtain ⟨r, hr, rfl, ⟨e, he⟩ | ⟨hnone, -⟩⟩ := h.class_of_premise? hf
  · obtain ⟨s₀, m, hm, hiv⟩ := h.node_of_find? he
    rw [← hiv] at hf hne ⊢
    obtain ⟨P, hP⟩ : ∃ P, m.rule.rule.premises[l]? = some P := by
      cases hP : m.rule.rule.premises[l]? with
      | none =>
          obtain ⟨st, hst, -⟩ := h.stepOfNode hm
          rw [h.premise?_eq hst, premisesOf, List.getElem?_map, hP] at hf
          cases hf
      | some P => exact ⟨P, rfl⟩
    rw [h.node_premise? hm hP] at hf
    cases hf
    have hml : m.premise? l = some (P.subst m.σ) := by
      simp [Checker.Node.premise?, hP]
    cases P with
    | KU p => exact h.kuPremise_supplied hku hkc hm hml
    | KD p => exact hKD s₀ m hm l _ hml hne
    | _ =>
        have := SolvedLaid.edge_entry (registry := registry) (cert := cert) hsup hm hP rfl
        rw [hne] at this
        cases this
  · exact hSL.supplied r hr hnone l f hf

/-- **The providers read off the leaf supply every premise of the trace** (`Providers.supplies`). -/
theorem SolvedLaid.supplies (h : SolvedLaid registry X cert) (hu : EdgesUnified registry.theory X)
    (hsup : unsuppliedOccurrences X = []) (hku : KUPremisesLogged registry.theory X)
    (hkc : registry.kuConcluded) (hKD : KDSupplied registry X cert)
    (hSL : SteplessSupplied registry X cert) {j l : Nat} {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise? j l = some f) :
    ∃ i k, (laidRealization registry X cert).π j l = some (i, k) ∧ i < j ∧
      (traceOfD registry (laidTrace registry X cert)).conclusion? i k = some f := by
  have := supplies_readProviders (registry := registry) (w := laidTrace registry X cert)
    (edges := laidEdges registry X cert)
    (fun _ _ _ _ hf' he => h.laidEdges_supply hu hf' he)
    (fun _ _ _ hf' hne => h.fallback hsup hku hkc hKD hSL hf' hne) hf
  simpa [Realization.π, laidRealization_providers] using this

/-- A node of a context is among the nodes at its slot. -/
theorem mem_nodesAt_of_mem' {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ ctx) : n ∈ nodesAt ctx s :=
  List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- A fact pattern's linearity is its substitution's. -/
theorem isLinear_subst (F : GFactPattern Sig) (σ : TermMetaId → Sig.GTermPattern) :
    (F.subst σ).isLinear = F.isLinear := by
  cases F <;> rfl

/-- **The conclusion of the trace at a node's slot is linear where its fact is**: the node's
conclusion there is a linear pattern (`linearConclusionAt`). -/
theorem SolvedLaid.linearConclusionAt (h : SolvedLaid registry X cert) {a : TimeMetaId}
    {n : Checker.Node Sig} (hn : Constraint.node a n ∈ X) {k : Nat} {f : GFact Sig}
    (hc : (traceOfD registry (laidTrace registry X cert)).conclusion?
      ((laidRealization registry X cert).iv a) k = some f)
    (hlin : f.isPersistent = false) : linearConclusionAt X a k = true := by
  obtain ⟨st, hst, -⟩ := h.stepOfNode hn
  rw [h.conclusion?_eq hst, conclusionsOf, List.getElem?_map] at hc
  cases hC : n.rule.rule.conclusions[k]? with
  | none => rw [hC] at hc; cases hc
  | some C =>
      rw [hC] at hc
      cases hc
      rw [isPersistent_evalT] at hlin
      refine List.any_eq_true.mpr ⟨n, mem_nodesAt_of_mem' hn, ?_⟩
      simp only [Checker.Node.conclusion?, hC, Option.map_some, isLinear_subst]
      simpa using hlin

/-- **A linear premise of a node's step has an entry among the leaf's edges**: a linear fact is
one the check reads by its edge (`byEdge`). -/
theorem SolvedLaid.edge_entry_of_linear (h : SolvedLaid registry X cert)
    (hsup : unsuppliedOccurrences X = []) {s₀ : TimeMetaId} {m : Checker.Node Sig}
    (hm : Constraint.node s₀ m ∈ X) {l : Nat} {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise?
      ((laidRealization registry X cert).iv s₀) l = some f)
    (hlin : f.isPersistent = false) :
    ∃ e, (laidEdges registry X cert).find?
      (·.1 == ((laidRealization registry X cert).iv s₀, l)) = some e := by
  obtain ⟨st, hst, -⟩ := h.stepOfNode hm
  rw [h.premise?_eq hst, premisesOf, List.getElem?_map] at hf
  cases hP : m.rule.rule.premises[l]? with
  | none => rw [hP] at hf; cases hf
  | some P =>
      rw [hP] at hf
      cases hf
      rw [isPersistent_evalT] at hlin
      have hb : byEdge (P.subst m.σ) = true := by
        cases P <;> simp_all [byEdge, GFactPattern.isLinear, GFact.subst]
      exact Option.isSome_iff_exists.mp (SolvedLaid.edge_entry hsup hm hP hb)

/-- **Edge uniqueness has nothing left to say of two edges out of one linear conclusion**
(`edgeUniqueMoves`): they go into one premise, of slots of one class. -/
theorem edges_of_edgeUniqueMoves_nil {ctx : Ctx Sig} (h : edgeUniqueMoves ctx = [])
    {s s' t t' : TimeMetaId} {k l l' : Nat} (he : Constraint.edge s k t l ∈ ctx)
    (he' : Constraint.edge s' k t' l' ∈ ctx) (hne : (s, k, t, l) ≠ (s', k, t', l'))
    (hsame : (s == s' || classRep (slotClasses ctx) s.val == classRep (slotClasses ctx) s'.val)
      = true)
    (hlin : (linearConclusionAt ctx s k || linearConclusionAt ctx s' k) = true) :
    l = l' ∧
      (t == t' || classRep (slotClasses ctx) t.val == classRep (slotClasses ctx) t'.val) =
        true := by
  unfold edgeUniqueMoves at h
  generalize hE : ctx.filterMap _ = E at h
  have h1 : (s, k, t, l) ∈ E := by
    rw [← hE]; exact List.mem_filterMap.mpr ⟨_, he, rfl⟩
  have h2 : (s', k, t', l') ∈ E := by
    rw [← hE]; exact List.mem_filterMap.mpr ⟨_, he', rfl⟩
  dsimp only at h
  split at h
  · cases h1
  · rw [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  · rcases mem_unorderedPairs_of_ne h1 h2 hne with hp | hp
    · have := List.filterMap_eq_nil_iff.mp h _ hp
      dsimp only at this
      split at this
      · rename_i hlt
        simp only [Bool.and_eq_true, beq_iff_eq] at hlt
        exact ⟨hlt.1, hlt.2⟩
      · split at this
        · cases this
        · rename_i hno
          exfalso
          apply hno
          simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
          exact ⟨hsame, hlin⟩
    · have := List.filterMap_eq_nil_iff.mp h _ hp
      dsimp only at this
      split at this
      · rename_i hlt
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hlt
        obtain ⟨hl, ht⟩ := hlt
        refine ⟨hl.symm, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq]
        rcases ht with ht | ht
        · exact .inl ht.symm
        · exact .inr ht.symm
      · split at this
        · cases this
        · rename_i hno
          exfalso
          apply hno
          simp only [Bool.and_eq_true, beq_self_eq_true, true_and, Bool.or_eq_true,
            beq_iff_eq] at hsame hlin ⊢
          refine ⟨?_, ?_⟩
          · rcases hsame with h' | h'
            · exact .inl h'.symm
            · exact .inr h'.symm
          · rcases hlin with h' | h'
            · exact .inr h'
            · exact .inl h'

/-- **Two linear premises of the trace have two providers** (`Providers.injective`): a linear
premise of a class without a node is a premise at no other position (`SteplessSupplied`), and
two linear premises of nodes' steps take their edges' sources, which edge uniqueness makes two
where the two premises are two: the leaf has no two edges out of one linear conclusion into
two premises (`edgeUniqueMoves`, the check's condition on supplies). -/
theorem SolvedLaid.injective (h : SolvedLaid registry X cert) (hu : EdgesUnified registry.theory X)
    (hsup : unsuppliedOccurrences X = []) (hshared : edgeUniqueMoves X = [])
    (hku : KUPremisesLogged registry.theory X) (hkc : registry.kuConcluded)
    (hKD : KDSupplied registry X cert)
    (hSL : SteplessSupplied registry X cert) {j l j' l' : Nat} {f f' : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise? j l = some f)
    (hlin : f.isPersistent = false)
    (hf' : (traceOfD registry (laidTrace registry X cert)).premise? j' l' = some f')
    (hlin' : f'.isPersistent = false)
    (hπ : (laidRealization registry X cert).π j l = (laidRealization registry X cert).π j' l') :
    j = j' ∧ l = l' := by
  obtain ⟨i, k, hik, -, hc⟩ := h.supplies hu hsup hku hkc hKD hSL hf
  obtain ⟨i', k', hik', -, hc'⟩ := h.supplies hu hsup hku hkc hKD hSL hf'
  rw [hik, hik'] at hπ
  cases hπ
  rw [hc] at hc'
  cases hc'
  obtain ⟨r, hr, rfl, ⟨e, he⟩ | ⟨hnone, -⟩⟩ := h.class_of_premise? hf
  · obtain ⟨r', hr', rfl, ⟨e', he'⟩ | ⟨hnone', -⟩⟩ := h.class_of_premise? hf'
    · -- both at nodes: their edges' sources
      obtain ⟨s₀, m, hm, hiv⟩ := h.node_of_find? he
      obtain ⟨s₁, m', hm', hiv'⟩ := h.node_of_find? he'
      rw [← hiv] at hf hik ⊢
      rw [← hiv'] at hf' hik' ⊢
      obtain ⟨e₀, he₀⟩ := h.edge_entry_of_linear hsup hm hf hlin
      obtain ⟨e₁, he₁⟩ := h.edge_entry_of_linear hsup hm' hf' hlin
      have hπ₀ := readProviders_π (edges := laidEdges registry X cert) hf
      have hπ₁ := readProviders_π (edges := laidEdges registry X cert) hf'
      rw [he₀] at hπ₀
      rw [he₁] at hπ₁
      simp only [Realization.π, laidRealization_providers] at hik hik'
      rw [hπ₀] at hik
      rw [hπ₁] at hik'
      have hk₀ : e₀.1 = ((laidRealization registry X cert).iv s₀, l) := by
        simpa using List.find?_some he₀
      have hk₁ : e₁.1 = ((laidRealization registry X cert).iv s₁, l') := by
        simpa using List.find?_some he₁
      obtain ⟨a, ka, t, la, hea, rfl⟩ := mem_laidEdges (List.mem_of_find?_eq_some he₀)
      obtain ⟨a', ka', t', la', hea', rfl⟩ := mem_laidEdges (List.mem_of_find?_eq_some he₁)
      simp only [Option.some.injEq, Prod.mk.injEq] at hk₀ hk₁ hik hik'
      obtain ⟨ht, rfl⟩ := hk₀
      obtain ⟨ht', rfl⟩ := hk₁
      obtain ⟨hia, hka⟩ := hik
      obtain ⟨hia', hka'⟩ := hik'
      have hkk : ka = ka' := hka.trans hka'.symm
      subst hkk
      rw [← ht, ← ht']
      -- the two edges are one, or edge uniqueness has a move
      have hslots : ∀ {u v : TimeMetaId} {kk ll : Nat}, Constraint.edge u kk v ll ∈ X →
          u ∈ X.flatMap Constraint.freeSlots ∧ v ∈ X.flatMap Constraint.freeSlots :=
        fun hx => ⟨List.mem_flatMap.mpr ⟨_, hx, by
            simp [Constraint.freeSlots, Constraint.timeMetas]⟩,
          List.mem_flatMap.mpr ⟨_, hx, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩⟩
      obtain ⟨ha, hta⟩ := hslots hea
      obtain ⟨ha', hta'⟩ := hslots hea'
      have hsame : classRep (slotClasses X) a.val = classRep (slotClasses X) a'.val := by
        rw [← slotClasses_readCtx]
        exact (laidRealization_iv_eq_iff ha ha').mp (hia.trans hia'.symm)
      by_cases hee : (a, ka, t, la) = (a', ka, t', la')
      · simp only [Prod.mk.injEq] at hee
        obtain ⟨-, -, rfl, rfl⟩ := hee
        exact ⟨rfl, rfl⟩
      · -- the source's conclusion is linear
        obtain ⟨n, -, -, -, hn, -⟩ := hu a ka t la hea
        have hcl : (traceOfD registry (laidTrace registry X cert)).conclusion?
            ((laidRealization registry X cert).iv a) ka = some f := by
          rw [hia, hka]; exact hc
        have hlc := h.linearConclusionAt hn hcl hlin
        obtain ⟨hll, htt⟩ := edges_of_edgeUniqueMoves_nil hshared hea hea' hee
          (by simp [hsame]) (by simp [hlc])
        refine ⟨?_, hll⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at htt
        rcases htt with htt | htt
        · rw [htt]
        · exact laidRealization_iv_eq_of_classRep hta hta' (by rw [slotClasses_readCtx]; exact htt)
    · -- the second premise is of a class without a node: at no other position
      obtain ⟨h1, h2⟩ := hSL.linear r' hr' hnone' l' f hf' hlin' _ l hf
      exact ⟨h1, h2⟩
  · -- a premise of a class without a node is at no other position
    obtain ⟨rfl, rfl⟩ := hSL.linear r hr hnone l f hf hlin j' l' hf'
    exact ⟨rfl, rfl⟩

/-- **The providers read off the leaf are a provider assignment of the trace** (`Providers`). -/
theorem SolvedLaid.providers (h : SolvedLaid registry X cert) (hu : EdgesUnified registry.theory X)
    (hsup : unsuppliedOccurrences X = []) (hshared : edgeUniqueMoves X = [])
    (hku : KUPremisesLogged registry.theory X) (hkc : registry.kuConcluded)
    (hKD : KDSupplied registry X cert)
    (hSL : SteplessSupplied registry X cert) :
    Providers (traceOfD registry (laidTrace registry X cert))
      (laidRealization registry X cert).π :=
  ⟨fun hf => h.supplies hu hsup hku hkc hKD hSL hf,
    fun hf hl hf' hl' hπ => h.injective hu hsup hshared hku hkc hKD hSL hf hl hf' hl' hπ⟩

/-- **The trace read off a laid leaf replays**, where its steps meet their side conditions (the
check's condition on the steps' instances) and the providers read off the leaf are a provider
assignment (`SolvedLaid.providers`): `replayD_isSome_of_providers`. -/
theorem SolvedLaid.replays_of (h : SolvedLaid registry X cert)
    (hinst : instanceFailure (leafView registry X cert) = none)
    (hu : EdgesUnified registry.theory X)
    (hsup : unsuppliedOccurrences X = []) (hshared : edgeUniqueMoves X = [])
    (hku : KUPremisesLogged registry.theory X) (hkc : registry.kuConcluded)
    (hKD : KDSupplied registry X cert)
    (hSL : SteplessSupplied registry X cert) :
    (replayD registry (laidTrace registry X cert)).isSome = true :=
  replayD_isSome_of_providers h.rules (h.sides hinst)
    (h.providers hu hsup hshared hku hkc hKD hSL)

/-- **Edge uniqueness has nothing left to say of two edges into one premise**
(`edgeUniqueMoves`): they come out of one conclusion, of slots of one class. -/
theorem edges_into_of_edgeUniqueMoves_nil {ctx : Ctx Sig} (h : edgeUniqueMoves ctx = [])
    {s s' t t' : TimeMetaId} {k k' l : Nat} (he : Constraint.edge s k t l ∈ ctx)
    (he' : Constraint.edge s' k' t' l ∈ ctx)
    (hsame : (t == t' || classRep (slotClasses ctx) t.val == classRep (slotClasses ctx) t'.val)
      = true) :
    k = k' ∧
      (s == s' || classRep (slotClasses ctx) s.val == classRep (slotClasses ctx) s'.val) =
        true := by
  by_cases hne : (s, k, t, l) = (s', k', t', l)
  · simp only [Prod.mk.injEq] at hne
    obtain ⟨rfl, rfl, -⟩ := hne
    exact ⟨rfl, by simp⟩
  unfold edgeUniqueMoves at h
  generalize hE : ctx.filterMap _ = E at h
  have h1 : (s, k, t, l) ∈ E := by
    rw [← hE]; exact List.mem_filterMap.mpr ⟨_, he, rfl⟩
  have h2 : (s', k', t', l) ∈ E := by
    rw [← hE]; exact List.mem_filterMap.mpr ⟨_, he', rfl⟩
  dsimp only at h
  split at h
  · cases h1
  · rw [List.mem_singleton] at h1 h2
    exact absurd (h1.trans h2.symm) hne
  · rcases mem_unorderedPairs_of_ne h1 h2 hne with hp | hp
    · have := List.filterMap_eq_nil_iff.mp h _ hp
      dsimp only at this
      split at this
      · split at this
        · rename_i hk
          simp only [Bool.and_eq_true, beq_iff_eq] at hk
          exact ⟨hk.1, hk.2⟩
        · cases this
      · rename_i hno
        exfalso
        apply hno
        simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
        exact hsame
    · have := List.filterMap_eq_nil_iff.mp h _ hp
      dsimp only at this
      split at this
      · split at this
        · rename_i hk
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hk
          obtain ⟨hk, hs⟩ := hk
          refine ⟨hk.symm, ?_⟩
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hs with hs | hs
          · exact .inl hs.symm
          · exact .inr hs.symm
        · cases this
      · rename_i hno
        exfalso
        apply hno
        simp only [Bool.and_eq_true, beq_self_eq_true, true_and, Bool.or_eq_true,
          beq_iff_eq] at hsame ⊢
        rcases hsame with h' | h'
        · exact .inl h'.symm
        · exact .inr h'.symm

/-- **The providers read off the leaf name its edges' sources** for the premises its edges
enter: two edges into one premise come out of one conclusion, of slots of one class, where edge
uniqueness has nothing left to say (`edgeUniqueMoves`). -/
theorem SolvedLaid.edgesProvided (h : SolvedLaid registry X cert)
    (hu : EdgesUnified registry.theory X)
    (hshared : edgeUniqueMoves X = []) {s t : TimeMetaId} {k l : Nat}
    (he : Constraint.edge s k t l ∈ X) :
    (laidRealization registry X cert).π ((laidRealization registry X cert).iv t) l =
      some ((laidRealization registry X cert).iv s, k) := by
  -- the premise the edge enters
  obtain ⟨n, n', F, G, hn, hn', -, hG, -⟩ := hu s k t l he
  obtain ⟨st, hst, -⟩ := h.stepOfNode hn'
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hG
  have hf : (traceOfD registry (laidTrace registry X cert)).premise?
      ((laidRealization registry X cert).iv t) l =
        some (P.evalT registry.theory st.valuation) := by
    rw [h.premise?_eq hst, premisesOf, List.getElem?_map, hP, Option.map_some]
  have hπ := readProviders_π (edges := laidEdges registry X cert) hf
  simp only [Realization.π, laidRealization_providers]
  rw [hπ]
  -- the first entry into the premise is an edge of the leaf into one class
  have hmem : (((laidRealization registry X cert).iv t, l),
      ((laidRealization registry X cert).iv s, k)) ∈ laidEdges registry X cert := by
    refine List.mem_filterMap.mpr ⟨_, he, ?_⟩
    have hs : s ∈ X.flatMap Constraint.freeSlots :=
      List.mem_flatMap.mpr ⟨_, he, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
    have ht : t ∈ X.flatMap Constraint.freeSlots :=
      List.mem_flatMap.mpr ⟨_, he, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
    rw [laidRealization_iv hs, laidRealization_iv ht]
  cases hfind : (laidEdges registry X cert).find?
      (·.1 == ((laidRealization registry X cert).iv t, l)) with
  | none => exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp)
  | some e =>
      dsimp only
      have hk : e.1 = ((laidRealization registry X cert).iv t, l) := by
        simpa using List.find?_some hfind
      obtain ⟨s', k', t', l', he', rfl⟩ := mem_laidEdges (List.mem_of_find?_eq_some hfind)
      simp only [Prod.mk.injEq] at hk
      obtain ⟨htt, rfl⟩ := hk
      have hslot : ∀ {u v : TimeMetaId} {kk ll : Nat}, Constraint.edge u kk v ll ∈ X →
          u ∈ X.flatMap Constraint.freeSlots ∧ v ∈ X.flatMap Constraint.freeSlots :=
        fun hx => ⟨List.mem_flatMap.mpr ⟨_, hx, by
            simp [Constraint.freeSlots, Constraint.timeMetas]⟩,
          List.mem_flatMap.mpr ⟨_, hx, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩⟩
      obtain ⟨hs', ht'⟩ := hslot he'
      obtain ⟨hs, ht⟩ := hslot he
      have hcls : classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val := by
        rw [← slotClasses_readCtx]
        exact (laidRealization_iv_eq_iff ht' ht).mp htt
      obtain ⟨rfl, hss⟩ := edges_into_of_edgeUniqueMoves_nil hshared he' he (by simp [hcls])
      simp only [Bool.or_eq_true, beq_iff_eq] at hss
      rcases hss with hss | hss
      · rw [hss]
      · rw [laidRealization_iv_eq_of_classRep hs' hs (by rw [slotClasses_readCtx]; exact hss)]

end Assembly

end Tamalean.Metatheory.Refutation.SolvedForm
