import Tamalean.Engine.Search.SolvedCheck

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

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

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
theorem classFailure_eq (registry : GRuleRegistry Sig) (v : View Sig) :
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
        if R ≠ AttackerRules.fr Sig then [] else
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
theorem actionFailure_eq (registry : GRuleRegistry Sig) (v : View Sig) (ctx : Ctx Sig) :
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
                    if (loggedAt v ctx s).all fun B => v.resAct B == v.resAct A then none
                    else some (.foreignAction A s)
                | _ => some (.actionWithoutStep A s)
        | .formula (.atom false (.action A s)) =>
            match v.stepAt s with
            | some (R, n) =>
                if (v.actions R n).contains (v.resAct A) then some (.negatedLogged A s) else none
            | none =>
                if (loggedAt v ctx s).any fun B => v.resAct B == v.resAct A then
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
    cases v.stepAt s
  all_goals try (rename_i x; obtain ⟨R, n⟩ := x)
  all_goals try (cases A)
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
the first open chain, in the context, else among the premises of the steps: a `KD` premise
without an edge or a chain into it, and that no step of a class ordered before its step
concludes, is unexplained. -/
theorem explainedFailure_eq (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (cert : Certificate Sig) :
    explainedFailure registry D v ctx cert =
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
      -- a step of a class ordered before `#s` concludes `F`, given after the definitions
      let concludedBefore := fun (s : TimeMetaId) (F : GFactPattern Sig) =>
        v.distinctSteps.any fun (s', R', n') =>
          before ctx s' s && (v.conclusions R' n').contains F
      -- what the context places in a state, or logs at a slot without a step
      ((ctx.findSome? fun c => match c with
        | .factInState (.KU t) s => fail (.KU t) s (ku t)
        | .factInState (.KD t) s =>
            fail (.KD t) s (recordedStanding v ctx cert (v.resFact (.KD t)))
        | .factInState (.In t) s =>
            if v.concluded (v.resFact (.In t)) then none else fail (.KU t) s (ku t)
        | .formula (.atom true (.action (.KU t) s)) | .formula (.atom true (.action (.K t) s)) =>
            if (v.stepAt s).isSome then none else fail (.KU t) s (ku t)
        | .chain s k t l =>
            if chainSettled D.kdBeforeKu v ctx s k t l then none else some (.openChainAt s k t l)
        | _ => none).orElse fun _ =>
      -- the premises of the steps
      v.distinctSteps.findSome? fun (s, R, n) =>
        (R.rule.premises.map (·.subst n.inst)).zipIdx.findSome? fun (F, l) => match F with
          | .KU t => fail F s (ku t)
          | .KD _ =>
              if linked s l || concludedBefore s (v.resFact F) then none
              else some (.unexplained F s)
          | .In t => if v.concluded (v.resFact F) then none else fail (.KU t) s (ku t)
          | _ => none).map fun f => .goal (.attacker f) := by
  simp only [explainedFailure, attackerGoals]
  rw [head?_append_map, map_orElse]
  congr 1
  · refine head?_filterMap_map (fun c => ?_) _
    cases c <;> try rfl
    all_goals try dsimp only
    -- a fact in a state
    case factInState F s =>
      cases F <;> try rfl
      all_goals try dsimp only
      all_goals first
        | exact standingGoal_failure _ _ _ _
        | (simp only [apply_ite (Option.map Goal.failure),
            apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f)),
            standingGoal_failure]; try rfl)
    -- a logged action
    case formula φ =>
      cases φ <;> try rfl
      rename_i b a
      cases b <;> cases a <;> try rfl
      rename_i A s
      cases A <;> try rfl
      all_goals
        dsimp only
        simp only [apply_ite (Option.map Goal.failure),
          apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f)),
          standingGoal_failure]
        try rfl
    -- a chain
    case chain s k t l =>
      simp only [apply_ite (Option.map Goal.failure),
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
      try dsimp only
      first
        | exact standingGoal_failure _ _ _ _
        | (simp only [apply_ite (Option.map Goal.failure),
            apply_ite (Option.map fun f : AttackerFailure Sig => Failure.goal (.attacker f)),
            standingGoal_failure]; try rfl)

/-- The condition on formulas is the search for the first formula left to open, else for the
first universal guarded by `KU` or `Fresh`, else the next instance. -/
theorem formulaFailure_eq (registry : GRuleRegistry Sig) (lemmas : List (NNFFormula Sig))
    (ctx : Ctx Sig) (next : Supply) :
    formulaFailure registry lemmas ctx next =
      let slots := (ctx.flatMap Constraint.timeMetas).eraseDups
      -- the context without the seeded lemmas
      let own := ctx.filter fun c => match c with
        | .formula φ => !lemmas.contains φ
        | _ => true
      ((own.findSome? fun c => match c with
        | .formula φ => if openedIn ctx slots φ then none else some (FormulaFailure.unopened φ)
        | _ => none).orElse fun _ =>
      (own.findSome? fun c => match c with
        | .formula φ =>
            if !isUniversal φ then none else
            match guardedOf φ with
            | some g =>
                if g.guards.any fun (G, _) => match G with
                  | .KU _ | .Fresh _ => true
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
      cases saturationMove? _ _ _ _ _ _ _ <;> rfl

/-- The condition on pairing is the first pending eager split. -/
theorem pairingFailure_eq (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Resolved Sig) :
    pairingFailure registry D ctx r =
      if D.transparent.isEmpty && D.unions.isEmpty then none else
      (eagerSplitMoves registry D ctx r).head?.map fun m => .normalForm (.unsplit m) := by
  unfold pairingFailure pairingGoals
  cases D.transparent.isEmpty && D.unions.isEmpty
  · cases eagerSplitMoves registry D ctx r <;> rfl
  · rfl

/-- The condition on merges is the first pending merge. -/
theorem mergeFailure_eq (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) :
    mergeFailure registry D v ctx r =
      ((mergeMoves registry D ctx r).head?.orElse fun _ =>
      let logged := r.logged.filter fun (_, _, s) => (v.stepAt s).isNone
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

/-- The condition on deconstruction before construction is the first pending ordering, else the
search for the first `KD` of a variable that nothing sorts, in a state or as a recorded conclusion,
else for the first chain that starts at one. -/
theorem orderFailure_eq (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (v : View Sig)
    (ctx : Ctx Sig) (r : Resolved Sig) :
    orderFailure registry D v ctx r =
      if !D.kdBeforeKu then none else
      (((kdBeforeKuMoves registry D ctx r).head?.map NormalFormFailure.unordered).orElse fun _ =>
      (ctx.findSome? fun c => match c with
        | .factInState (.KD t) s | .conclusionAt (.KD t) s =>
            match v.res t with
            | .metaVar m =>
                if v.fresh.contains m || v.pub.contains m.val then none
                else some (.kdOfVariable t s)
            | _ => none
        | _ => none).orElse fun _ =>
      ctx.findSome? fun c => match c with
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
      · refine head?_filterMap_map (fun c => ?_) _
        cases c <;> try rfl
        all_goals
          rename_i F s
          cases F <;> try rfl
          rename_i t
          dsimp only
          cases v.res t <;> try rfl
          simp only [apply_ite (Option.map Goal.failure),
            apply_ite (Option.map fun f : NormalFormFailure Sig => Failure.normalForm f)]
          rfl
      · funext _
        refine head?_filterMap_map (fun c => ?_) _
        cases c <;> try rfl
        rename_i s k _ _
        dsimp only
        cases chainWaits v s k <;> rfl
  · rfl

/-! ## A solved leaf has no open goal -/

private theorem firstOf_cons_none {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)}
    (h : firstOf (t :: ts) = none) : t () = none ∧ firstOf ts = none := by
  simp only [firstOf] at h
  revert h
  cases t () <;> intro h
  · exact ⟨rfl, h⟩
  · cases h

private theorem eq_nil_of_head?_map_eq_none {α β : Type} {g : α → β} {l : List α}
    (h : l.head?.map g = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => cases h

/-- **A leaf that passes the solved check has no open goal**: each condition that reads the goals
reports none, so each reader lists none. -/
theorem openGoals_eq_nil {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    (h : firstFailure registry D lemmas ctx cert next = none) :
    openGoals registry D lemmas ctx cert next = [] := by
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
  simp only [openGoals, eq_nil_of_head?_map_eq_none hc, eq_nil_of_head?_map_eq_none hl,
    eq_nil_of_head?_map_eq_none hs, eq_nil_of_head?_map_eq_none ha,
    eq_nil_of_head?_map_eq_none he, eq_nil_of_head?_map_eq_none hf,
    eq_nil_of_head?_map_eq_none hp, eq_nil_of_head?_map_eq_none hm,
    eq_nil_of_head?_map_eq_none ho, List.append_nil]

/-- **The check's last condition reports a failure of the trace.** -/
theorem traceFailure_eq_some {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {cert : Certificate Sig} {f : Failure Sig}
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

end Tamalean.Core.Refutation.SolvedForm
