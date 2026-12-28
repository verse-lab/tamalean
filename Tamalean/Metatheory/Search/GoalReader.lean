module

public import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
public import Mathlib.Data.Finset.Basic

/-!
# The solved check reads the open goals

The solved check reports the first open goal of each of its goal conditions
(`SolvedForm.openGoals`, `Goals.lean`): each such condition is the first goal of a reader's list,
as a failure.  The proofs about the check read each condition as a search for its first failure
over the context (`List.findSome?`), the form the conditions had before the reader.  This file
proves that each condition is that search (`classFailure_eq`, `layoutFailure_eq`,
`supplyFailure_eq`, `actionFailure_eq`, `explainedFailure_eq`, `formulaFailure_eq`,
`pairingFailure_eq`, `mergeFailure_eq`, `orderFailure_eq`), and the proofs rewrite with these
equations where they unfolded the conditions.

It also proves that a leaf that passes the check has no open goal (`openGoals_eq_nil`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Search Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Lists and options -/

/-- The first image of a filtered list, mapped, is the first element's image, where the two
functions agree up to the maps. -/
theorem head?_filterMap_map {α β γ ε : Type} {f : α → Option β} {g : β → ε}
    {h : α → Option γ} {k : γ → ε} (hfh : ∀ a, (f a).map g = (h a).map k) :
    ∀ l : List α, ((l.filterMap f).head?).map g = (l.findSome? h).map k
  | [] => rfl
  | a :: l => by
      have ha := hfh a
      have ih := head?_filterMap_map hfh l
      simp only [List.filterMap_cons, List.findSome?_cons]
      revert ha
      cases f a <;> cases h a <;> intro ha
      · exact ih
      · cases ha
      · cases ha
      · exact ha

/-- `head?_filterMap_map`, where the second function's results are not mapped. -/
theorem head?_filterMap_map' {α β γ : Type} {f : α → Option β} {g : β → γ}
    {h : α → Option γ} (hfh : ∀ a, (f a).map g = h a) :
    ∀ l : List α, ((l.filterMap f).head?).map g = l.findSome? h
  | [] => rfl
  | a :: l => by
      have ha := hfh a
      have ih := head?_filterMap_map' hfh l
      simp only [List.filterMap_cons, List.findSome?_cons]
      revert ha
      cases f a <;> cases h a <;> intro ha
      · exact ih
      · cases ha
      · cases ha
      · exact ha

/-- The first image in a list, mapped, is the first of another function's, where the two agree up
to the maps. -/
theorem findSome?_map_eq {α β γ ε : Type} {f : α → Option β} {g : β → ε}
    {h : α → Option γ} {k : γ → ε} (hfh : ∀ a, (f a).map g = (h a).map k) :
    ∀ l : List α, (l.findSome? f).map g = (l.findSome? h).map k
  | [] => rfl
  | a :: l => by
      have ha := hfh a
      have ih := findSome?_map_eq hfh l
      simp only [List.findSome?_cons]
      revert ha
      cases f a <;> cases h a <;> intro ha
      · exact ih
      · cases ha
      · cases ha
      · exact ha

/-- The first element of two lists, mapped, is the second's where the first has none. -/
theorem head?_append_map {α β : Type} (g : α → β) (l l' : List α) :
    ((l ++ l').head?).map g = (l.head?.map g).orElse fun _ => l'.head?.map g := by
  cases l with
  | nil => rfl
  | cons a l => rfl

/-- A mapped `orElse` is the `orElse` of the maps. -/
theorem map_orElse {α β : Type} (g : α → β) (o : Option α) (o' : Unit → Option α) :
    (o.orElse o').map g = (o.map g).orElse fun _ => (o' ()).map g := by
  cases o with
  | none => rfl
  | some a => rfl

/-- `orElse` is associative. -/
theorem orElse_orElse {α : Type} (a b c : Option α) :
    ((a.orElse fun _ => b).orElse fun _ => c) = a.orElse fun _ => b.orElse fun _ => c := by
  cases a with
  | none => rfl
  | some x => rfl

/-! ## The conditions as searches for their first failure -/

/-- The condition on classes and instances is the search for the first pair of steps of one class
that are not one rule instance. -/
theorem classFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry] (v : View Sig) :
    classFailure registry v =
      ((unorderedPairs v.steps).findSome? fun ((r₁, R₁, s₁, n₁), (r₂, R₂, s₂, n₂)) =>
        if r₁ != r₂ then none
        else if R₁ ≠ R₂ then some (GraphFailure.twoRules R₁ R₂ s₁ s₂)
        else if sameInstance registry v R₁ n₁ n₂ then none
        else some (.twoInstances R₁ s₁ s₂)).map .graph := by
  unfold classFailure classGoals
  refine head?_filterMap_map (fun p => ?_) _
  obtain ⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩⟩ := p
  simp only [apply_ite (Option.map Goal.failure), apply_ite (Option.map Failure.graph)]
  rfl

/-- The condition on the layout is the search for the first undecided negated ordering. -/
theorem layoutFailure_eq (v : View Sig) (ctx : Ctx Sig) :
    layoutFailure v ctx =
      ctx.findSome? fun c => match c with
        | .formula (.atom false (.tLt i j)) =>
            if v.rep i == v.rep j || before ctx j i || before ctx i j then none
            else some (.graph (.notBefore i j))
        | _ => none := by
  unfold layoutFailure layoutGoals
  refine head?_filterMap_map' (fun c => ?_) _
  cases c <;> try rfl
  rename_i φ
  cases φ <;> try rfl
  rename_i b a
  cases b <;> cases a <;> try rfl
  simp only [apply_ite (Option.map Goal.failure)]
  rfl

/-- The condition on supplies is the first premise position that no edge ends at, else the first
pair of edges that edge uniqueness makes one, else the search for the first fresh name that steps
of two classes take or generate. -/
theorem supplyFailure_eq (v : View Sig) (raw : Ctx Sig) :
    supplyFailure v raw =
      (((unsuppliedOccurrences raw).head?.map fun (F, s, l) =>
        PremiseFailure.unsupplied F s l).orElse fun _ =>
      ((edgeUniqueMoves raw).findSome? fun r => match r with
        | .edgeUnique e₁ e₂ => some (PremiseFailure.sharedEdge e₁ e₂)
        | _ => none).orElse fun _ =>
      -- the fresh names the steps generate: the `Fr` an `fr` step concludes
      let generated := v.distinctSteps.flatMap fun (s, R, n) =>
        if R ≠ TextbookAttacker.fr Sig then [] else
        (v.conclusions R n).filterMap fun F => match F with
          | .Fr t => some (t, s)
          | _ => none
      (unorderedPairs v.taken ++ unorderedPairs generated).findSome? fun ((t, s), (u, s')) =>
        if t == u && s != s' then some (.freshTwice t s s') else none).map
        fun f => .goal (.premise f) := by
  simp only [supplyFailure, supplyGoals, unsuppliedGoals, sharedEdgeGoals, freshGoals]
  rw [head?_append_map, head?_append_map, orElse_orElse, map_orElse, map_orElse]
  congr 1
  · cases unsuppliedOccurrences raw <;> rfl
  · funext _
    congr 1
    · refine head?_filterMap_map (fun r => ?_) _
      cases r <;> rfl
    · funext _
      refine head?_filterMap_map (fun p => ?_) _
      obtain ⟨⟨t, s⟩, ⟨u, s'⟩⟩ := p
      simp only [apply_ite (Option.map Goal.failure),
        apply_ite (Option.map fun f : PremiseFailure Sig => Failure.goal (.premise f))]
      rfl

/-- The condition on observed actions is the search for the first action that the steps do not
account for. -/
theorem actionFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (v : View Sig) (ctx : Ctx Sig) :
    actionFailure registry v ctx =
      (ctx.findSome? fun c => match c with
        | .formula (.atom true (.action A s)) =>
            match v.stepAt s with
            | some _ =>
                if (v.stepsAt s).any fun (R, n) => logsAction registry v R n A then none
                else some (ActionFailure.foreignAction A s)
            | none =>
                match A with
                | .KU _ =>
                    if (loggedAt v ctx s).all fun B => v.normAct B == v.normAct A then none
                    else some (.foreignAction A s)
                | _ => some (.actionWithoutStep A s)
        | .formula (.atom false (.action A s)) =>
            match v.stepAt s with
            | some (R, n) =>
                if (v.actions R n).contains (v.normAct A) then some (.negatedLogged A s) else none
            | none =>
                if (loggedAt v ctx s).any fun B => v.normAct B == v.normAct A then
                  some (.negatedLogged A s)
                else none
        | _ => none).map fun f => .goal (.action f) := by
  unfold actionFailure actionGoals
  refine head?_filterMap_map (fun c => ?_) _
  cases c <;> try rfl
  rename_i φ
  cases φ <;> try rfl
  rename_i b a
  cases b <;> cases a <;> try rfl
  all_goals
    rename_i A s
    dsimp only
    rcases v.stepAt s with _ | ⟨R, n⟩
  all_goals cases A
  all_goals
    simp only [apply_ite (Option.map Goal.failure),
      apply_ite (Option.map fun f : ActionFailure Sig => Failure.goal (.action f))]
    rfl

/-- The goal of a fact that stands as `st` is, as a failure, the failure the condition on attacker
facts reports for it. -/
theorem standingGoal_failure (F : GFactPattern Sig) (s : TimeMetaId) (need : Need) (st : Standing) :
    (standingGoal F s need st).map Goal.failure =
      (match st with
        | .settled => none
        | .unexplained => some (AttackerFailure.unexplained F s)).map
          fun f => Failure.goal (.attacker f) := by
  cases st <;> rfl

/-- The condition on attacker facts is the search for the first fact that nothing explains, or
the first open chain, in the context (a premise of a node is in the state before its step), else
among the premises of the steps: a `KD` premise without an edge or a chain into it is
unexplained. -/
theorem explainedFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (whole : Ctx Sig) (cert : Certificate Sig) :
    explainedFailure registry D v whole cert =
      let ctx := readCtx whole
      let fail := fun (F : GFactPattern Sig) (s : TimeMetaId) (st : Standing) => match st with
        | .settled => none
        | .unexplained => some (AttackerFailure.unexplained F s)
      let split := fun (f : Sig.FunSym) (n : Nat) =>
        D.transparent.contains (f, n) || D.unions.contains f
      let ku := fun (t : Sig.GTermPattern) =>
        kuStanding registry split v ctx cert ensureFuel (v.res t)
      -- an edge or a chain into premise `l` of the step at `#s`
      let linked := fun (s : TimeMetaId) (l : Nat) => ctx.any fun c => match c with
        | .edge _ _ t l' | .chain _ _ t l' => l' == l && v.rep t == v.rep s
        | _ => false
      -- what the context places in a state (the premises of its nodes), or logs at a slot
      -- without a step
      ((whole.findSome? fun c => match c with
        | .node s n => n.premises.findSome? fun F => match F with
            | .KU t => fail (.KU t) s (ku t)
            | .KD t => fail (.KD t) s (recordedStanding v ctx cert (v.resFact (.KD t)))
            | .In t => if v.concluded (v.resFact (.In t)) then none else fail (.KU t) s (ku t)
            | _ => none
        | .formula (.atom true (.action (.KU t) s)) | .formula (.atom true (.action (.K t) s)) =>
            if (v.stepAt s).isSome then none else fail (.KU t) s (ku t)
        | .chain s k t l =>
            if chainSettled D.kdBeforeKu v ctx s k t l then none else some (.openChainAt s k t l)
        | _ => none).orElse fun _ =>
      -- the premises of the steps
      v.distinctSteps.findSome? fun (s, R, n) =>
        (R.rule.premises.map (·.subst n.inst)).zipIdx.findSome? fun (F, l) => match F with
          | .KU t => fail F s (ku t)
          | .KD _ => if linked s l then none else some (.unexplained F s)
          | .In t => if v.concluded (v.resFact F) then none else fail (.KU t) s (ku t)
          | _ => none).map fun f => .goal (.attacker f) := by
  simp only [explainedFailure, attackerGoals]
  rw [head?_append_map, map_orElse]
  congr 1
  · rw [List.head?_flatMap]
    refine findSome?_map_eq (fun c => ?_) _
    cases c <;> try rfl
    all_goals try dsimp only
    -- the premises of a node
    case node s n =>
      refine head?_filterMap_map (fun F => ?_) _
      cases F <;> try rfl
      all_goals dsimp only
      all_goals first
        | exact standingGoal_failure _ _ _ _
        | (simp only [apply_ite (Option.map Goal.failure),
            apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f)),
            standingGoal_failure]; rfl)
    -- a logged action
    case formula φ =>
      cases φ <;> try rfl
      rename_i b a
      cases b <;> cases a <;> try rfl
      rename_i A s
      cases A <;> try rfl
      all_goals
        dsimp only
        simp only [Option.head?_toList, apply_ite (Option.map Goal.failure),
          apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f)),
          standingGoal_failure]
        rfl
    -- a chain
    case chain s k t l =>
      simp only [Option.head?_toList, apply_ite (Option.map Goal.failure),
        apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f))]
      rfl
  · funext _
    rw [List.head?_flatMap]
    refine findSome?_map_eq (fun x => ?_) _
    obtain ⟨s, R, n⟩ := x
    refine head?_filterMap_map (fun y => ?_) _
    obtain ⟨F, l⟩ := y
    dsimp only
    cases F <;> try rfl
    all_goals
      dsimp only
      first
        | exact standingGoal_failure _ _ _ _
        | (simp only [apply_ite (Option.map Goal.failure),
            apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f)),
            standingGoal_failure]; rfl)

/-- The condition on formulas is the search for the first formula left to open, else for the
first universal guarded by the built-in `Fresh`, else the next instance. -/
theorem formulaFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) :
    formulaFailure registry lemmas ctx next =
      let slots := (ctx.flatMap Constraint.timeMetas).eraseDups
      -- the context without the seeded lemmas
      let own := ctx.filter fun c => match c with
        | .formula φ => !lemmas.contains φ
        | _ => true
      ((own.findSome? fun c => match c with
        | .formula φ =>
            if openedIn registry.theory ctx slots φ then none
            else some (FormulaFailure.unopened φ)
        | _ => none).orElse fun _ =>
      (own.findSome? fun c => match c with
        | .formula φ =>
            if !isUniversal φ then none else
            match guardedOf φ with
            | some g =>
                if g.guards.any fun (G, _) => match G with
                  | .Fresh _ => true
                  | _ => false
                then some (.unrecordedGuard φ) else none
            | none => none
        | _ => none).orElse fun _ =>
      (saturationMove? registry ctx {} (chainBound := false) (next := next)
        (exempt := lemmas)).map .uninstantiated).map fun f => .goal (.formula f) := by
  simp only [formulaFailure, formulaGoals]
  rw [head?_append_map, head?_append_map, orElse_orElse, map_orElse, map_orElse]
  congr 1
  · refine head?_filterMap_map (fun c => ?_) _
    cases c <;> try rfl
    simp only [apply_ite (Option.map Goal.failure),
      apply_ite (Option.map fun f : FormulaFailure Sig => Failure.goal (.formula f))]
    rfl
  · funext _
    congr 1
    · refine head?_filterMap_map (fun c => ?_) _
      cases c <;> try rfl
      rename_i φ
      dsimp only
      simp only [apply_ite (Option.map Goal.failure),
        apply_ite (Option.map fun f : FormulaFailure Sig => Failure.goal (.formula f))]
      cases guardedOf φ <;> simp only [apply_ite (Option.map Goal.failure),
        apply_ite (Option.map fun f : FormulaFailure Sig => Failure.goal (.formula f))] <;> rfl
    · funext _
      cases saturationMove? registry _ _ _ _ _ _ <;> rfl

/-- The condition on pairing is the first pending eager split. -/
theorem pairingFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Resolved Sig) :
    pairingFailure registry D ctx r =
      if D.transparent.isEmpty && D.unions.isEmpty then none else
      (eagerSplitMoves registry D ctx r).head?.map fun m => .normalForm (.unsplit m) := by
  unfold pairingFailure pairingGoals
  cases D.transparent.isEmpty && D.unions.isEmpty
  · cases eagerSplitMoves registry D ctx r <;> rfl
  · rfl

/-- The condition on merges is the first pending merge. -/
theorem mergeFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) :
    mergeFailure registry D v ctx r =
      ((mergeMoves registry D ctx r).head?.orElse fun _ =>
      let logged := r.loggedN.filter fun (_, _, s) => (v.stepAt s).isNone
      (unorderedPairs logged).findSome? fun ((t, _, s), (t', p', s')) =>
        if t == t' && v.rep s != v.rep s' then
          some (if s.val < s'.val then .kuUnique p' s s' else .kuUnique p' s' s)
        else none).map fun m => .normalForm (.unmerged m) := by
  simp only [mergeFailure, mergeGoals]
  rw [head?_append_map, map_orElse]
  congr 1
  · cases mergeMoves registry D ctx r <;> rfl
  · funext _
    refine head?_filterMap_map (fun p => ?_) _
    obtain ⟨⟨t, _, s⟩, ⟨t', p', s'⟩⟩ := p
    simp only [apply_ite (Option.map Goal.failure),
      apply_ite (Option.map fun m : Reduction Sig => Failure.normalForm (.unmerged m))]
    rfl

/-- **A goal of a `KD` of a variable that nothing sorts** is of a `KD t` whose term resolves to a
metavariable neither fresh nor public. -/
theorem kdOfVariableGoal_eq_some {v : View Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {g : Goal Sig} (h : kdOfVariableGoal v F s = some g) :
    ∃ t m, F = .KD t ∧ g = .kdOfVariable t s ∧ v.res t = .metaVar m ∧
      v.fresh.contains m = false ∧ v.pub.contains m.val = false := by
  unfold kdOfVariableGoal at h
  split at h
  · rename_i t
    split at h
    · rename_i m hm
      split at h
      · cases h
      · rename_i hne
        cases h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hne
        exact ⟨t, m, rfl, rfl, hm, hne⟩
    · cases h
  · cases h

/-- The goal of a `KD t` at `#s` whose term resolves to a metavariable neither fresh nor
public. -/
theorem kdOfVariableGoal_KD {v : View Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    {m : TermMetaId} (ht : v.res t = .metaVar m) (hu : v.fresh.contains m = false ∧
      v.pub.contains m.val = false) :
    kdOfVariableGoal v (.KD t) s = some (.kdOfVariable t s) := by
  unfold kdOfVariableGoal
  simp only [ht, hu.1, hu.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- **A goal of the `KD` of a variable** is of a premise or of a conclusion of a node, whose term
resolves to a metavariable neither fresh nor public. -/
theorem mem_kdOfVariableGoals {v : View Sig} {ctx : Ctx Sig} {g : Goal Sig}
    (h : g ∈ kdOfVariableGoals v ctx) :
    ∃ t s m, g = .kdOfVariable t s ∧
      ((∃ n, Constraint.node s n ∈ ctx ∧ GFactPattern.KD t ∈ n.premises) ∨
        ∃ n, Constraint.node s n ∈ ctx ∧ GFactPattern.KD t ∈ n.conclusions) ∧
      v.res t = .metaVar m ∧ v.fresh.contains m = false ∧ v.pub.contains m.val = false := by
  obtain ⟨c, hc, hcg⟩ := List.mem_flatMap.mp h
  cases c with
  | node s n =>
      rcases List.mem_append.mp hcg with hcg | hcg
      · obtain ⟨F, hF, hFg⟩ := List.mem_filterMap.mp hcg
        obtain ⟨t, m, rfl, rfl, hm⟩ := kdOfVariableGoal_eq_some hFg
        exact ⟨t, s, m, rfl, .inl ⟨n, hc, hF⟩, hm⟩
      · obtain ⟨F, hF, hFg⟩ := List.mem_filterMap.mp hcg
        obtain ⟨t, m, rfl, rfl, hm⟩ := kdOfVariableGoal_eq_some hFg
        exact ⟨t, s, m, rfl, .inr ⟨n, hc, hF⟩, hm⟩
  | _ => cases hcg

/-- **The goal of a `KD` of a variable that a node has as a premise.** -/
theorem kdOfVariableGoals_of_premise {v : View Sig} {ctx : Ctx Sig} {s : TimeMetaId}
    {n : Checker.Node Sig} {t : Sig.GTermPattern} {m : TermMetaId} (hn : Constraint.node s n ∈ ctx)
    (hF : GFactPattern.KD t ∈ n.premises) (ht : v.res t = .metaVar m)
    (hu : v.fresh.contains m = false ∧ v.pub.contains m.val = false) :
    Goal.kdOfVariable t s ∈ kdOfVariableGoals v ctx :=
  List.mem_flatMap.mpr ⟨_, hn, List.mem_append_left _
    (List.mem_filterMap.mpr ⟨_, hF, kdOfVariableGoal_KD ht hu⟩)⟩

/-- **The goal of a `KD` of a variable that a node has as a conclusion.** -/
theorem kdOfVariableGoals_of_conclusion {v : View Sig} {ctx : Ctx Sig} {s : TimeMetaId}
    {n : Checker.Node Sig} {t : Sig.GTermPattern} {m : TermMetaId} (hn : Constraint.node s n ∈ ctx)
    (hF : GFactPattern.KD t ∈ n.conclusions) (ht : v.res t = .metaVar m)
    (hu : v.fresh.contains m = false ∧ v.pub.contains m.val = false) :
    Goal.kdOfVariable t s ∈ kdOfVariableGoals v ctx :=
  List.mem_flatMap.mpr ⟨_, hn, List.mem_append_right _
    (List.mem_filterMap.mpr ⟨_, hF, kdOfVariableGoal_KD ht hu⟩)⟩

/-- **The failure of a `KD` of a variable that nothing sorts**, at `#s`: of a fact `KD t` whose
term resolves to a metavariable neither fresh nor public. -/
def kdVarFailure (v : View Sig) (F : GFactPattern Sig) (s : TimeMetaId) :
    Option (NormalFormFailure Sig) :=
  match F with
  | .KD t =>
      match v.res t with
      | .metaVar m =>
          if v.fresh.contains m || v.pub.contains m.val then none
          else some (.kdOfVariable t s)
      | _ => none
  | _ => none

theorem kdOfVariableGoal_failure (v : View Sig) (F : GFactPattern Sig) (s : TimeMetaId) :
    (kdOfVariableGoal v F s).map Goal.failure = (kdVarFailure v F s).map Failure.normalForm := by
  unfold kdOfVariableGoal kdVarFailure
  cases F <;> try rfl
  rename_i t
  dsimp only
  cases v.res t <;> try rfl
  simp only [apply_ite (Option.map Goal.failure),
    apply_ite (Option.map fun f : NormalFormFailure Sig => Failure.normalForm f)]
  rfl

/-- The `KD` facts of variables the condition reads: in a state (a premise of a node), or as a
conclusion of a node, whatever its rule. -/
@[expose] def kdVarFailureIn (v : View Sig) : Constraint Sig → Option (NormalFormFailure Sig)
  | .node s n => (n.premises.findSome? (kdVarFailure v · s)).orElse fun _ =>
      n.conclusions.findSome? (kdVarFailure v · s)
  | _ => none

/-- The first goal of the `KD` of a variable, as a failure, is the search for it. -/
theorem kdOfVariableGoals_failure (v : View Sig) (ctx : Ctx Sig) :
    ((kdOfVariableGoals v ctx).head?).map Goal.failure =
      (ctx.findSome? (kdVarFailureIn v)).map Failure.normalForm := by
  unfold kdOfVariableGoals
  rw [List.head?_flatMap]
  refine findSome?_map_eq (fun c => ?_) _
  cases c <;> try rfl
  case node s n =>
    rw [head?_append_map]
    simp only [kdVarFailureIn]
    rw [map_orElse]
    congr 1
    · exact head?_filterMap_map (fun F => kdOfVariableGoal_failure v F s) _
    · funext _
      exact head?_filterMap_map (fun F => kdOfVariableGoal_failure v F s) _

/-- The condition on deconstruction before construction is the first pending ordering, else the
search for the first `KD` of a variable that nothing sorts, in a state or as a conclusion of a
node (`kdVarFailureIn`), else for the first chain that starts at one. -/
theorem orderFailure_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) :
    orderFailure registry D v ctx r =
      if !D.kdBeforeKu then none else
      let rc := readCtx ctx
      (((kdBeforeKuMoves registry D ctx r).head?.map NormalFormFailure.unordered).orElse fun _ =>
      (ctx.findSome? (kdVarFailureIn v)).orElse fun _ =>
      rc.findSome? fun c => match c with
        | .chain s k _ _ => (chainWaits v s k).map (NormalFormFailure.kdOfVariable · s)
        | _ => none).map .normalForm := by
  unfold orderFailure orderGoals
  cases !D.kdBeforeKu
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [head?_append_map, head?_append_map, orElse_orElse, map_orElse, map_orElse]
    congr 1
    · cases kdBeforeKuMoves registry D ctx r <;> rfl
    · funext _
      congr 1
      · exact kdOfVariableGoals_failure v ctx
      · funext _
        refine head?_filterMap_map (fun c => ?_) _
        cases c <;> try rfl
        rename_i s k _ _
        dsimp only
        cases chainWaits v s k <;> rfl
  · rfl

/-- **A `KD` of a variable the condition reports is a premise or a conclusion of a node.** -/
theorem kdVarFailureIn_eq_some {v : View Sig} {ctx : Ctx Sig} {g : NormalFormFailure Sig}
    (h : ctx.findSome? (kdVarFailureIn v) = some g) :
    ∃ t s m, g = .kdOfVariable t s ∧
      ((∃ n, Constraint.node s n ∈ ctx ∧ GFactPattern.KD t ∈ n.premises) ∨
        ∃ n, Constraint.node s n ∈ ctx ∧ GFactPattern.KD t ∈ n.conclusions) ∧
      v.res t = .metaVar m ∧ v.fresh.contains m = false ∧ v.pub.contains m.val = false := by
  have h' := kdOfVariableGoals_failure v ctx
  rw [h, Option.map_some] at h'
  obtain ⟨g', hg', hgg⟩ := Option.map_eq_some_iff.mp h'
  obtain ⟨t, s, m, rfl, hmem⟩ := mem_kdOfVariableGoals (List.mem_of_head? hg')
  simp only [Goal.failure, Failure.normalForm.injEq] at hgg
  exact ⟨t, s, m, hgg.symm, hmem⟩

/-! ## A solved leaf has no open goal -/

private theorem firstOf_cons_none {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)}
    (h : firstOf (t :: ts) = none) : t () = none ∧ firstOf ts = none := by
  simp only [firstOf] at h
  revert h
  cases t () <;> intro h
  · exact ⟨rfl, h⟩
  · cases h

theorem eq_nil_of_head?_map_eq_none {α β : Type} {g : α → β} {l : List α}
    (h : l.head?.map g = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => cases h

/-- **A leaf that passes the solved check has no open goal**: each condition that reads the goals
reports none, so each reader lists none. -/
theorem openGoals_eq_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    (h : firstFailure registry D lemmas ctx cert next = none) :
    SolvedForm.openGoals registry D lemmas ctx cert next = [] := by
  unfold firstFailure at h
  obtain ⟨-, h⟩ := firstOf_cons_none h
  obtain ⟨hc, h⟩ := firstOf_cons_none h
  obtain ⟨hl, h⟩ := firstOf_cons_none h
  obtain ⟨-, h⟩ := firstOf_cons_none h
  obtain ⟨hs, h⟩ := firstOf_cons_none h
  obtain ⟨ha, h⟩ := firstOf_cons_none h
  obtain ⟨he, h⟩ := firstOf_cons_none h
  obtain ⟨hf, h⟩ := firstOf_cons_none h
  obtain ⟨hn, -⟩ := firstOf_cons_none h
  obtain ⟨hp, hn⟩ := firstOf_cons_none hn
  obtain ⟨hm, hn⟩ := firstOf_cons_none hn
  obtain ⟨ho, -⟩ := firstOf_cons_none hn
  simp only [classFailure, layoutFailure, supplyFailure, actionFailure, explainedFailure,
    formulaFailure, pairingFailure, mergeFailure, orderFailure] at hc hl hs ha he hf hp hm ho
  simp only [SolvedForm.openGoals, eq_nil_of_head?_map_eq_none hc, eq_nil_of_head?_map_eq_none hl,
    eq_nil_of_head?_map_eq_none hs, eq_nil_of_head?_map_eq_none ha,
    eq_nil_of_head?_map_eq_none he, eq_nil_of_head?_map_eq_none hf,
    eq_nil_of_head?_map_eq_none hp, eq_nil_of_head?_map_eq_none hm,
    eq_nil_of_head?_map_eq_none ho, List.append_nil]

/-- **The check's last condition reports a failure of the trace.** -/
theorem traceFailure_eq_some {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {cert : Certificate Sig} {f : SolvedForm.Failure Sig}
    (h : traceFailure registry D ctx cert = some f) : ∃ w, f = .trace w := by
  unfold traceFailure at h
  dsimp only at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · split at h
      · cases h; exact ⟨_, rfl⟩
      · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_, rfl⟩

end Tamalean.Metatheory.Refutation.SolvedForm

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The definitions of a context's expansion -/

/-- The expansion of a context has its equations, in its order. -/
theorem ctxEqPairs_expand (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxEqPairs T ctx.expand = ctxEqPairs T ctx := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he]
  rw [he]
  unfold ctxEqPairs
  rw [List.flatMap_assoc]
  congr 1
  funext c
  cases c
  case node s n => rfl
  all_goals simp [Constraint.expandOne, Constraint.ltIdx]

/-- The expansion of a context sorts its metavariables as it does: it keeps every sort
condition. -/
theorem sortedMetas_expand (ctx : Ctx Sig) : sortedMetas ctx.expand = sortedMetas ctx := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he]
  rw [he]
  unfold sortedMetas
  rw [List.filterMap_flatMap]
  conv => rhs; rw [← List.flatMap_singleton' ctx]
  rw [List.filterMap_flatMap]
  congr 1
  funext c
  cases c
  case node s n => rfl
  all_goals simp [Constraint.expandOne, Constraint.ltIdx]

/-- The definitions of a context are its expansion's. -/
theorem ctxDefs_expand (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxDefs T ctx.expand = ctxDefs T ctx := by
  simp only [ctxDefs_eq_foldl, ctxEqPairs_expand, sortedMetas_expand]

/-! ## Expansions and first answers -/

/-- No constraint of an expansion is a node. -/
theorem isNode_of_mem_readCtx {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
    c.isNode = false := by
  simp only [readCtx, Ctx.expand] at hc
  split at hc
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hc
    cases d with
    | node s n => simp [Constraint.expandOne] at hd
    | edge s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | chain s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | formula _ | termCondition _
    | irreducible _ | irreducibleAC _ | last _ | solved _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself: it has no node. -/
theorem readCtx_readCtx (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_of_mem_readCtx hc

open Tamalean.Engine.Refutation.SolvedForm in
/-- The first answer of a list of thunks is an answer of one of them. -/
theorem firstOf_eq_some {α : Type} :
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a → ∃ t ∈ ts, t () = some a
  | [], _, h => by simp [firstOf] at h
  | t :: ts, a, h => by
      simp only [firstOf] at h
      split at h
      · rename_i b hb
        cases h
        exact ⟨t, List.mem_cons_self, hb⟩
      · obtain ⟨t', ht', h'⟩ := firstOf_eq_some h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

end Tamalean.Metatheory.Refutation.Search
