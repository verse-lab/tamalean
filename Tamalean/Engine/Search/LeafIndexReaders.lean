module

public import Tamalean.Engine.Search.LeafIndex

/-!
# The search's readers of a leaf, from its index

The collision moves and the leaf test read a context's slot classes and the nodes at its slots.
Here each reads them off the index of the context (`LeafIndex`) instead: it is a copy of today's
function, with the lookup in the list of classes (`classRep (slotClasses ctx)`) replaced by the
index's (`LeafIndex.cls`), and the pass over the context for the nodes at a slot (`nodesAt`) by
the index's (`LeafIndex.nodesAt`).  At the index of the context (`LeafIndex.build`), each answers
what today's function answers, in the same order (the `_build` lemmas), so the search that reads
them (`StateSpec.indexed`, in `Step.lean`) takes the same moves and finds the same plans.

* The collision moves (`collisionMoveIdx?`): the steps of one time point
  (`identifiedInstancesIdx`, `nodeEqMovesIdx`), edge uniqueness (`edgeUniqueMovesIdx`), and the
  names generated twice (`pendingGeneratedIdx`); through them the move of the simplification tiers
  (`simplificationRoundIdx?`).
* The leaf test (`leafClosesIdx`): the cycle of orderings and the negated time equality inside one
  class (`cyclicOrderIdx`, `slotEqClashIdx`).
* The forbidden patterns (`patternClosesIdx`): each is given the nodes at each slot and the terms
  logged `KU` of there off the index (`LeafIndex.slotNodes`, `CriteriaData.patternsAt`), which
  the patterns that read a slot's steps look up instead of finding them by a pass over the
  context (`ForbiddenPattern.stepCheckAt` and the others).
* Through these, the leaf test a step asks before each move inside it (`closesInsideIdx`) and the
  contradiction test (`contradictionIdx?`).
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The collision moves -/

/-- **`identifiedInstances`, the classes read off the index.** -/
def identifiedInstancesIdx (x : LeafIndex Sig) (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  let ruled := ctx.filterMap fun c => match c with
    | .node s _ => some s
    | _ => none
  if ruled.length < 2 then [] else
  let slots := ruled.eraseDups
  let twice := (slots.filter fun s => 1 < ruled.count s).map fun s => (s, s)
  twice ++ slots.flatMap fun s => slots.filterMap fun t =>
    if s.val < t.val && x.cls s.val == x.cls t.val then some (s, t) else none

theorem identifiedInstancesIdx_build (ctx : Ctx Sig) :
    identifiedInstancesIdx (LeafIndex.build ctx) ctx = identifiedInstances ctx := by
  unfold identifiedInstancesIdx identifiedInstances
  simp only [LeafIndex.cls_build_expand, readCtx]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  split
  · rename_i h
    rw [h]
    have : ∀ s t : TimeMetaId, (decide (s.val < t.val) && classRep [] s.val == classRep [] t.val)
        = false := by
      intro s t
      simp only [classRep, List.find?_nil, Option.map_none, Option.getD_none]
      by_cases hst : s.val < t.val
      · simp [Nat.ne_of_lt hst]
      · simp [hst]
    have hn : ∀ l : List TimeMetaId,
        (l.filterMap fun _ => (none : Option (TimeMetaId × TimeMetaId))) = [] := fun l => by
      induction l <;> simp_all
    simp only [this, Bool.false_eq_true, ↓reduceIte, hn]
    have hf : ∀ l : List TimeMetaId, l.flatMap (fun _ => ([] : List (TimeMetaId × TimeMetaId)))
        = [] := fun l => by induction l <;> simp_all
    rw [hf, List.append_nil]
    rfl
  · rfl

/-- `nodeEqMove?`, the nodes at the two slots read off the index. -/
def nodeEqMoveIdx? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (x : LeafIndex Sig)
    (defs : List (TermMetaId × Sig.GTermPattern)) (s t : TimeMetaId) : Option (Reduction Sig) :=
  match instancePairs (decide (s = t)) (x.nodesAt s) (x.nodesAt t) with
  | [] => none
  | ps =>
      if !ps.all (fun p => decide (p.1.rule = p.2.rule)) ||
          ps.any fun p => (p.1.paramEquations p.2).any fun (a, b) =>
            !equated registry defs (defs.length + 1) a b
      then some (.nodeEq s t) else none

/-- **`nodeEqMoves`, the pairs and the nodes read off the index.** -/
def nodeEqMovesIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (x : LeafIndex Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let rc := readCtx ctx
  match identifiedInstancesIdx x ctx with
  | [] => []
  | pairs =>
      let defs := ctxDefs registry.theory rc
      pairs.filterMap fun (s, t) => nodeEqMoveIdx? registry x defs s t

theorem nodeEqMovesIdx_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) :
    nodeEqMovesIdx registry (LeafIndex.build ctx) ctx = nodeEqMoves registry ctx := by
  have h : ∀ defs s t, nodeEqMoveIdx? registry (LeafIndex.build ctx) defs s t =
      nodeEqMove? registry ctx defs s t := by
    intro defs s t
    simp only [nodeEqMoveIdx?, nodeEqMove?, nodePairs, LeafIndex.nodesAt_build]
    rfl
  unfold nodeEqMovesIdx nodeEqMoves
  simp only [identifiedInstancesIdx_build, h]
  rfl

/-- `linearConclusionAt`, the nodes at the slot read off the index. -/
def linearConclusionIdx (x : LeafIndex Sig) (s : TimeMetaId) (k : Nat) : Bool :=
  (x.nodesAt s).any fun n => match n.conclusion? k with
    | some C => C.isLinear
    | none => false

/-- **`edgeUniqueMoves`, the classes and the nodes read off the index.** -/
def edgeUniqueMovesIdx (x : LeafIndex Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let edges : List EdgePos := ctx.filterMap fun c => match c with
    | .edge s k t l => some (s, k, t, l)
    | _ => none
  match edges with
  | [] | [_] => []
  | _ =>
    let same := fun (a b : TimeMetaId) => a == b || x.cls a.val == x.cls b.val
    (unorderedPairs edges).filterMap fun (e₁, e₂) =>
      let (s, k, t, l) := e₁
      let (s', k', t', l') := e₂
      if l == l' && same t t' then
        if k == k' && same s s' then none else some (.edgeUnique e₁ e₂)
      else if k == k' && same s s'
          && (linearConclusionIdx x s k || linearConclusionIdx x s' k) then
        some (.edgeUnique e₁ e₂)
      else none

theorem edgeUniqueMovesIdx_build (ctx : Ctx Sig) :
    edgeUniqueMovesIdx (LeafIndex.build ctx) ctx = edgeUniqueMoves ctx := by
  have hl : ∀ s k, linearConclusionIdx (LeafIndex.build ctx) s k = linearConclusionAt ctx s k := by
    intro s k
    simp only [linearConclusionIdx, linearConclusionAt, LeafIndex.nodesAt_build]
    rfl
  unfold edgeUniqueMovesIdx edgeUniqueMoves
  simp only [LeafIndex.cls_build, hl]
  rfl

/-- **`pendingGenerated`, the classes read off the index.** -/
def pendingGeneratedIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (x : LeafIndex Sig) (ctx : Ctx Sig) : List Sig.GTermPattern :=
  let gens := freshGenerations ctx
  if gens.length < 2 then [] else
  let defs := ctxDefs registry.theory ctx
  let resolved := gens.map fun (t, s) => (resolveN defs (defs.length + 1) t, x.cls s.val)
  ((resolved.map (·.1)).eraseDups).filter fun r =>
    let reps := (resolved.filter (·.1 == r)).map (·.2)
    reps.any fun a => reps.any fun b => a != b

theorem pendingGeneratedIdx_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) :
    pendingGeneratedIdx registry (LeafIndex.build ctx) ctx = pendingGenerated registry ctx := by
  unfold pendingGeneratedIdx pendingGenerated
  simp only [LeafIndex.cls_build_expand, readCtx]

/-- **`collisionKinds`, with the kinds of two nodes of one step, of two edges, and of a name
generated twice read off the index.** -/
def collisionKindsIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (x : LeafIndex Sig) (ctx : Ctx Sig) (next : Supply)
    (substituted : Bool := false) : List (Thunk (List (Reduction Sig))) :=
  [Thunk.mk fun _ => (pendingFresh registry ctx).flatMap fun (r, members) =>
      if registry.theory.constructorStructural then [.freshUnique r]
      else match members with
        | (n, _) :: _ => [.freshUnique n]
        | [] => [],
    Thunk.mk fun _ => chainUniqueMoves registry ctx next,
    Thunk.mk fun _ => consumerCollideMoves registry ctx next substituted,
    Thunk.mk fun _ => nodeEqMovesIdx registry x ctx,
    Thunk.mk fun _ => edgeUniqueMovesIdx x ctx,
    Thunk.mk fun _ => (pendingGeneratedIdx registry x ctx).map .freshUnique,
    Thunk.mk fun _ => lastEqualityMoves ctx]

theorem collisionKindsIdx_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply) (substituted : Bool) :
    collisionKindsIdx registry (LeafIndex.build ctx) ctx next substituted =
      collisionKinds registry ctx next substituted := by
  unfold collisionKindsIdx collisionKinds
  simp only [nodeEqMovesIdx_build, edgeUniqueMovesIdx_build, pendingGeneratedIdx_build]
  rfl

/-- **`collisionMove?`, over the kinds read off the index.** -/
def collisionMoveIdx? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (x : LeafIndex Sig)
    (next : Supply) (ctx : Ctx Sig) (rc : Ctx Sig := readCtx ctx) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (collisionKindsIdx registry x ctx next D.eagerSubstitution).findSome? fun k =>
    k.get.findSome? fun r => (collisionCases registry D next ctx r rc).map fun ctxs => (r, ctxs)

theorem collisionMoveIdx?_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx rc : Ctx Sig) :
    collisionMoveIdx? registry D (LeafIndex.build ctx) next ctx rc =
      collisionMove? registry D next ctx rc := by
  unfold collisionMoveIdx? collisionMove?
  rw [collisionKindsIdx_build]

/-- **`laterSimplificationMove?`, with the collision read off the index.** -/
def laterSimplificationMoveIdx? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (x : LeafIndex Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  match groupSolveMove? registry ctx next with
  | some m => some m
  | none =>
  match skippedSolutionMove? registry ctx next with
  | some m => some m
  | none =>
  let rc := readCtx ctx
  match collisionMoveIdx? registry D x next ctx rc with
  | some m => some m
  | none =>
  match substituteSlotMove? registry ctx next with
  | some m => some m
  | none =>
  match (eagerMoves registry D ctx).findSome? fun r =>
      match prunedCasesR registry D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none with
  | some m => some m
  | none =>
  match (equationMoves registry ctx).findSome? fun r =>
      match prunedCases registry next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none with
  | some m => some m
  | none =>
  (saturationStep? registry ctx memo next).bind fun r =>
    (prunedCases registry next ctx r).map fun ctxs => (r, ctxs)

theorem laterSimplificationMoveIdx?_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    laterSimplificationMoveIdx? registry D (LeafIndex.build ctx) ctx memo next =
      laterSimplificationMove? registry D ctx memo next := by
  unfold laterSimplificationMoveIdx? laterSimplificationMove?
  simp only [collisionMoveIdx?_build]
  rfl

/-- **`simplificationRound?`, with the collision read off the index.** -/
def simplificationRoundIdx? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (x : LeafIndex Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    Option ((Reduction Sig × List (Supply × Ctx Sig)) × List (TermMetaId × Sig.GTermPattern)) :=
  match substitutionRound? registry D ctx next with
  | some r => some r
  | none => (laterSimplificationMoveIdx? registry D x ctx memo next).map (·, [])

theorem simplificationRoundIdx?_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    simplificationRoundIdx? registry D (LeafIndex.build ctx) ctx memo next =
      simplificationRound? registry D ctx memo next := by
  unfold simplificationRoundIdx? simplificationRound?
  simp only [laterSimplificationMoveIdx?_build]
  rfl

/-! ## The leaf test -/

/-- `classOrderings`, the classes read off the index. -/
def classOrderingsIdx (x : LeafIndex Sig) (ctx : Ctx Sig) : List (Nat × Nat) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tLt s t)) => some (x.cls s.val, x.cls t.val)
    | _ => none

/-- **`cyclicOrder`, the classes read off the index.** -/
def cyclicOrderIdx (x : LeafIndex Sig) (ctx : Ctx Sig) : Bool :=
  let es := classOrderingsIdx x ctx
  let core := cycleCore es.length es
  !core.isEmpty && core.all fun e => core.any fun d => d.2 == e.1

/-- **`slotEqClash`, the classes read off the index.** -/
def slotEqClashIdx (x : LeafIndex Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom false (.tEq a b)) => x.cls a.val == x.cls b.val
    | _ => false

/-- **`leafCloses`, with the cycle of orderings and the negated time equality read off the
index.** -/
def leafClosesIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (x : LeafIndex Sig) (ctx : Ctx Sig) : Bool :=
  let whole := ctx
  let view := whole.sourceView
  let ctx := readCtx ctx
  closerFast registry.theory.freshSafe view registry.theory.constructorStructural
    || Checker.clashEquation registry ctx
    || Checker.openContra registry ctx
    || Checker.timeGuardClash registry ctx
    || Checker.orderClash ctx
    || cyclicOrderIdx x ctx
    || slotEqClashIdx x ctx
    || Checker.adjacentClash ctx
    || Checker.occursClash registry ctx
    || sortConflict registry ctx
    || Checker.variantSortClash registry ctx
    || Checker.freshTwiceClash registry whole
    || Checker.lastClash view
    || Checker.sortedClash registry ctx
    || Checker.atomDistinctClash registry ctx
    || Checker.irreducibleClash registry ctx
    || groupConflict registry ctx
    || Checker.atomConflict registry ctx

theorem leafClosesIdx_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) :
    leafClosesIdx registry (LeafIndex.build ctx) ctx = leafCloses registry ctx := by
  have hc : cyclicOrderIdx (LeafIndex.build ctx) (readCtx ctx) = cyclicOrder (readCtx ctx) := by
    simp only [cyclicOrderIdx, cyclicOrder, classOrderingsIdx, classOrderings,
      LeafIndex.cls_build_expand, readCtx]
    rfl
  have hs : slotEqClashIdx (LeafIndex.build ctx) (readCtx ctx) = slotEqClash (readCtx ctx) := by
    simp only [slotEqClashIdx, slotEqClash, LeafIndex.cls_build_expand, readCtx]
    rfl
  unfold leafClosesIdx leafCloses
  dsimp only
  rw [hc, hs]

/-- **`patternCloses`, each pattern given the nodes at each slot off the index**
(`CriteriaData.patternsAt`). -/
@[inline] def patternClosesIdx (D : CriteriaData Sig) (x : LeafIndex Sig) (ctx : Ctx Sig) : Bool :=
  D.patternsAt.any fun p => p x.slotNodes ctx

theorem patternClosesIdx_build (D : CriteriaData Sig) (ctx : Ctx Sig) :
    patternClosesIdx D (LeafIndex.build ctx) ctx = patternCloses D ctx := by
  rw [patternClosesIdx, LeafIndex.slotNodes_build, D.patternsAt_any, patternCloses]

/-- **The leaf test a step asks before each move inside it** (`closesInside`, in `Step.lean`),
read off the index. -/
def closesInsideIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (x : LeafIndex Sig) (ctx : Ctx Sig) : Bool :=
  leafClosesIdx registry x ctx || patternClosesIdx D x ctx

theorem closesInsideIdx_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    closesInsideIdx registry D (LeafIndex.build ctx) ctx =
      (leafCloses registry ctx || patternCloses D ctx) := by
  rw [closesInsideIdx, leafClosesIdx_build, patternClosesIdx_build]

/-- **`contradiction?`, its leaf test read off the index.** -/
def contradictionIdx? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (x : LeafIndex Sig) (next : Supply) (ctx : Ctx Sig) :
    Option (Plan Sig) :=
  if closesInsideIdx registry D x ctx then some (.close .contra)
  else closingSuffix registry D next ctx

theorem contradictionIdx?_build (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) :
    contradictionIdx? registry D (LeafIndex.build ctx) next ctx =
      contradiction? registry D next ctx := by
  rw [contradictionIdx?, closesInsideIdx_build, contradiction?]

end Tamalean.Core.Refutation.Search
