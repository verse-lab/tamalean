module

public import Tamalean.Engine.Search.SettleWith
public import Tamalean.Engine.Search.LeafHintsFast

/-!
# Settling with one walk of the whole plan (untrusted, selected by `tamalean.settleWith`)

The search's settling (`settleChain`) settles the plan chain by chain, from the bottom, and each
chain's walks go over the whole plan below it, the chains below included: on a deep plan the cost
of a settled node grows with the plan.  Here the plan is settled in one walk from the root, as
`chainWalk` walks one chain, but over the whole plan at once:

* **a guess**: every one-case step of the kinds settling nearly always leaves out
  (`linearGuess`: substitutions, merges, the uniqueness and collision steps) is left out at
  first, every other step taken;
* **one walk** of the plan with the guess, each step taken in the first spelling the context takes
  (`pendingStep`, as `draftWalk`), each leaf closed by the closer that closed it in an earlier walk
  or else by the search's whole test (`leafCloser?`);
* **a repair where the walk fails**: the step left out on the way down that the failure needs,
  found by walking the way down to the failure again with that step taken, the deepest few first
  and then by bisection (as `blame` does for a chain); the step is taken from then on and the walk
  goes on from it.  Where no single step mends the failure, every step left out on the way is
  taken: the way is then the found plan's, which checks.

So the plan is walked about once, and again only below a step taken back, from that step down
to the failure.  The plan it returns is one the walk accepted; the kernel checks it anyway, so
nothing here needs a proof.  `tamalean.settle "off"` hands it the plan as the search found it.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A plan with its nodes numbered in preorder, the numbers indexing the walk's decisions. -/
inductive LPlan (Sig : GProtocolSignature) where
  | close (id : Nat) (c : Closer)
  | reduce (id : Nat) (r : Reduction Sig) (cases : List (LPlan Sig))

instance : Inhabited (LPlan Sig) := ⟨.close 0 .contra⟩

mutual
/-- Number the nodes of a plan from `n` in preorder; with the next free number. -/
def LPlan.ofPlan : Plan Sig → Nat → LPlan Sig × Nat
  | .close c, n => (.close n c, n + 1)
  | .reduce r cases, n =>
      let (cs, m) := LPlan.ofPlanList cases (n + 1)
      (.reduce n r cs, m)
/-- Companion of `LPlan.ofPlan`. -/
def LPlan.ofPlanList : List (Plan Sig) → Nat → List (LPlan Sig) × Nat
  | [], n => ([], n)
  | p :: ps, n =>
      let (q, m) := LPlan.ofPlan p n
      let (qs, k) := LPlan.ofPlanList ps m
      (q :: qs, k)
end

/-- The counts of a linear settling. -/
structure LinearStats where
  /-- Steps taken by the walks (`pendingStep` calls). -/
  walkSteps : Nat := 0
  /-- Steps taken while looking for the step a failure needs. -/
  blameSteps : Nat := 0
  /-- Leaves tested by the hinted closer, and by the whole test. -/
  hintTests : Nat := 0
  fullTests : Nat := 0
  /-- Failures of the walk, steps taken back for them, and failures where every step left out on
  the way was taken back. -/
  failures : Nat := 0
  repairs : Nat := 0
  wholeWay : Nat := 0
  /-- Steps taken at once because an equal step was taken back before. -/
  memoKept : Nat := 0
  /-- One-case steps left out at first, and at the end. -/
  guessed : Nat := 0
  leftAtEnd : Nat := 0
  /-- For each repair: the kind of the step taken back, its distance in frames from the
  failure, and the failure (diagnostics). -/
  notes : Array String := #[]
  deriving Inhabited, Repr

/-- The state of the walk: which steps are left out, the closer that closed each leaf, counts. -/
structure LinearState (Sig : GProtocolSignature) where
  left : Array Bool
  hints : Array (Option NamedCloser)
  /-- The steps taken back so far, as the plan has them: a step left out that is equal to one of
  them is taken at once (the cases of a step often repeat a chain). -/
  restored : Array (Reduction Sig) := #[]
  stats : LinearStats := {}

/-- A step on the walk's way down: `WalkFrame`, with the number of the node of a step left out. -/
abbrev LFrame (Sig : GProtocolSignature) := WalkFrame Sig × Nat

/-- Where the walk failed: a step refused (with its number of cases), or a leaf (with its node). -/
inductive LStop (Sig : GProtocolSignature) where
  | step (r : Reduction Sig) (n : Nat)
  | leaf (id : Nat)

abbrev LinearM (Sig : GProtocolSignature) := StateM (LinearState Sig)

section
variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)

/-- `pendingStep`, counted among the walk's steps (`blame := false`) or the repair's. -/
@[inline] def lStep (blame : Bool) (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) :
    LinearM Sig (Option (Reduction Sig × List (Supply × Ctx Sig))) := do
  modify fun s => { s with stats :=
    if blame then { s.stats with blameSteps := s.stats.blameSteps + 1 }
    else { s.stats with walkSteps := s.stats.walkSteps + 1 } }
  return pendingStep registry D pend next ctx r n

/-- **The leaf `id` closes at `ctx`**: by the closer that closed it in an earlier walk, else by the
search's whole test (`leafCloser?`), whose closer is kept for the next walks. -/
def lLeaf (id : Nat) (ctx : Ctx Sig) : LinearM Sig Bool := do
  let s ← get
  match s.hints[id]?.join with
  | some c =>
      set { s with stats := { s.stats with hintTests := s.stats.hintTests + 1 } }
      if closerTest registry D ctx c then return true
      full
  | none => full
where
  full : LinearM Sig Bool := do
    let s ← get
    match leafCloser? registry D ctx with
    | some c =>
        set { s with hints := s.hints.set! id (some c)
                     stats := { s.stats with fullTests := s.stats.fullTests + 1 } }
        return true
    | none =>
        set { s with stats := { s.stats with fullTests := s.stats.fullTests + 1 } }
        return false

/-- **The way again** (`retrace`), counted: from the substitutions left out `pend`, the supply
and the context where the first frame of `fs` stands (the outermost first), each step taken again
in its case, each step left out taken where `keep` is set. -/
def lRetrace (keep : Bool) :
    List (TermMetaId × Sig.GTermPattern) → Supply → Ctx Sig → List (WalkFrame Sig) →
      LinearM Sig (Option (List (TermMetaId × Sig.GTermPattern) × Supply × Ctx Sig))
  | pend, next, ctx, [] => return some (pend, next, ctx)
  | pend, next, ctx, .left r _ _ _ :: fs =>
      if keep then do
        match ← lStep registry D true pend next ctx r 1 with
        | some (r', [c]) => lRetrace keep (pendingAfter r' pend) c.1 c.2 fs
        | _ => return none
      else lRetrace keep (leftPend r pend) next ctx fs
  | pend, next, ctx, .taken r n k :: fs => do
      match ← lStep registry D true pend next ctx r n with
      | some (r', cs) =>
          match cs[k]? with
          | some c => lRetrace keep (pendingAfter r' pend) c.1 c.2 fs
          | none => return none
      | none => return none

/-- The failure is mended at `pend`, `next`, `ctx`: the step is taken, or the leaf closes. -/
def lMended (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    LStop Sig → LinearM Sig Bool
  | .step r n => return (← lStep registry D true pend next ctx r n).isSome
  | .leaf id => lLeaf registry D id ctx

/-- **The failure is mended by taking the step left out at `trail[i]`** (innermost first), the
way below it walked again, the other steps left out below it taken too where `keep` is set. -/
def lMendedAt (trail : List (WalkFrame Sig)) (stop : LStop Sig) (keep : Bool) (i : Nat) :
    LinearM Sig Bool := do
  match trail[i]? with
  | some (.left r next ctx pend) =>
      match ← lStep registry D true pend next ctx r 1 with
      | some (r', [c]) =>
          match ← lRetrace registry D keep (pendingAfter r' pend) c.1 c.2 (trail.take i).reverse with
          | some (pend', next', ctx') => lMended registry D pend' next' ctx' stop
          | none => return false
      | _ => return false
  | _ => return false

/-- `bisect` in the walk's monad: the first of `xs` that `t` holds of, where `t` holds of every
element after one it holds of. -/
def lBisect (t : Nat → LinearM Sig Bool) (xs : Array Nat) : LinearM Sig (Option Nat) := do
  if xs.isEmpty then return none
  if !(← t (xs.getD (xs.size - 1) 0)) then return none
  let mut lo := 0
  let mut hi := xs.size - 1
  for _ in [0:xs.size] do
    if hi ≤ lo then break
    let mid := (lo + hi) / 2
    if ← t (xs.getD mid 0) then hi := mid else lo := mid + 1
  return some (xs.getD hi 0)

/-- **The first of `xs` that `t` holds of**, where `t` holds of every element after one it holds
of, found from the front: `t` asked of the elements at `1, 3, 7, 15, …` until it holds, then by
bisection between the last two; the last element asked last.  Cheap where the element is near the
front, as the step a failure needs is near it. -/
def lGallop (t : Nat → LinearM Sig Bool) (xs : Array Nat) : LinearM Sig (Option Nat) := do
  if xs.isEmpty then return none
  let mut lo := 0
  let mut j := 1
  let mut hi? : Option Nat := none
  for _ in [0:64] do
    if j ≥ xs.size - 1 then break
    if ← t (xs.getD j 0) then
      hi? := some j
      break
    lo := j + 1
    j := 2 * j + 1
  let mut hi := 0
  match hi? with
  | some h => hi := h
  | none =>
      if !(← t (xs.getD (xs.size - 1) 0)) then return none
      hi := xs.size - 1
  for _ in [0:xs.size] do
    if hi ≤ lo then break
    let mid := (lo + hi) / 2
    if ← t (xs.getD mid 0) then hi := mid else lo := mid + 1
  return some (xs.getD hi 0)

/-- **The failure is mended by the step left out at `trail[i]` taken late**: at the failure's own
context (`pend`, `next`, `ctx`), as if it had been taken where it stands, without walking the way
again.  An estimate: the walk that restarts from the step confirms it. -/
def lLateMended (trail : List (WalkFrame Sig)) (stop : LStop Sig)
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) (i : Nat) :
    LinearM Sig Bool := do
  match trail[i]? with
  | some (.left r _ _ _) =>
      let pend₀ := match r with
        | .substitute x _ _ => pend.filter (·.1 != x)
        | _ => pend
      match ← lStep registry D true pend₀ next ctx r 1 with
      | some (r', [c]) => lMended registry D (pendingAfter r' pend₀) c.1 c.2 stop
      | _ => return false
  | _ => return false

/-- The parameters of the repair: how many steps left out, the deepest first, are taken late at a
failure (`lLateMended`), and then taken where they stand, one at a time (`lMendedAt`). -/
structure LCfg where
  late : Nat := 0
  tries : Nat := 1

/-- **The step a failure needs**, among the steps left out on the way `trail` (innermost first),
as the index of its frame: the first of the `tries` deepest whose taking mends the failure, else
by bisection the deepest from which taking every step left out mends it; `none` where none
does. -/
def lBlame (cfg : LCfg) (trail : List (WalkFrame Sig)) (stop : LStop Sig)
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    LinearM Sig (Option Nat) := do
  let lefts := (List.range trail.length).filter fun i => match trail[i]? with
    | some (.left ..) => true
    | _ => false
  -- first each step left out taken late, at the failure itself: two steps a candidate
  for i in lefts.take cfg.late do
    if ← lLateMended registry D trail stop pend next ctx i then return some i
  for i in lefts.take cfg.tries do
    if ← lMendedAt registry D trail stop false i then return some i
  lGallop (lMendedAt registry D trail stop true) lefts.toArray

/-- **What the walk does where it fails**: the frame depth (the number of frames above it) of the
step taken back for the failure, which the walk restarts from.  The step the failure needs
(`lBlame`) where one is found; else every step left out on the way is taken back, and the walk
restarts from the topmost; `none` where the way has no step left out. -/
def lFail (cfg : LCfg) (trail : List (LFrame Sig)) (stop : LStop Sig)
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    LinearM Sig (Option Nat) := do
  modify fun s => { s with stats := { s.stats with failures := s.stats.failures + 1 } }
  let frames := trail.map (·.1)
  let stopTag := match stop with
    | .step r n => s!"{reductionTag r}/{n}"
    | .leaf _ => "leaf"
  let b0 := (← get).stats.blameSteps
  let blamed ← lBlame registry D cfg frames stop pend next ctx
  let cost := (← get).stats.blameSteps - b0
  match blamed with
  | some i =>
      let id := (trail[i]?.map (·.2)).getD 0
      let tag := match trail[i]? with
        | some (.left r .., _) => reductionTag r
        | _ => "?"
      let restored := match trail[i]? with
        | some (.left r .., _) => #[r]
        | _ => #[]
      modify fun s => { s with left := s.left.set! id false
                               restored := s.restored ++ restored
                               stats := { s.stats with repairs := s.stats.repairs + 1
                                                       notes := s.stats.notes.push
                                                         s!"{tag} {i} {trail.length} {stopTag} {cost}" } }
      return some (trail.length - 1 - i)
  | none =>
      let lefts := (List.range trail.length).filter fun i => match trail[i]? with
        | some (.left .., _) => true
        | _ => false
      match lefts.getLast? with
      | none => return none
      | some top =>
          for i in lefts do
            let id := (trail[i]?.map (·.2)).getD 0
            modify fun s => { s with left := s.left.set! id false }
          modify fun s => { s with stats := { s.stats with wholeWay := s.stats.wholeWay + 1
                                                           repairs := s.stats.repairs + 1 } }
          return some (trail.length - 1 - top)

mutual
/-- **The walk of the plan** at `ctx`, whose supply is `next`, below the way `trail` (innermost
first) and the substitutions left out `pend`: a one-case step the state leaves out is left out,
and where the walk below it fails for want of it, it is taken back and the walk goes on below it
again; every other step is taken in the first spelling the context takes (`pendingStep`); each
leaf closed (`lLeaf`).  A failure that needs a step above is handed up with that step's depth. -/
partial def lWalk (cfg : LCfg) (trail : List (LFrame Sig))
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    LPlan Sig → LinearM Sig (Except (Option Nat) (Plan Sig))
  | .close id c => do
      if ← lLeaf registry D id ctx then return .ok (.close c)
      return .error (← lFail registry D cfg trail (.leaf id) pend next ctx)
  | .reduce id r cases => do
      let s ← get
      let isLeft := (s.left[id]?.getD false) && cases.length == 1
      -- a step equal to one taken back before is taken at once
      let isLeft ← if isLeft && s.restored.contains r then do
          set { s with left := s.left.set! id false
                       stats := { s.stats with memoKept := s.stats.memoKept + 1 } }
          pure false
        else pure isLeft
      if isLeft then
        let d := trail.length
        match ← lWalk cfg ((.left r next ctx pend, id) :: trail) (leftPend r pend) next ctx
            (cases.headD default) with
        | .ok q => return .ok q
        | .error (some d') =>
            if d' == d then lTake cfg trail pend next ctx id r cases
            else return .error (some d')
        | .error none => return .error none
      else lTake cfg trail pend next ctx id r cases
/-- The step `r` (node `id`) taken at `ctx`, and the walk of its cases. -/
partial def lTake (cfg : LCfg) (trail : List (LFrame Sig))
    (pend : List (TermMetaId × Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) (id : Nat)
    (r : Reduction Sig) (cases : List (LPlan Sig)) :
    LinearM Sig (Except (Option Nat) (Plan Sig)) := do
  match ← lStep registry D false pend next ctx r cases.length with
  | none => return .error (← lFail registry D cfg trail (.step r cases.length) pend next ctx)
  | some (r', cs) =>
      let pend' := pendingAfter r' pend
      let n := cases.length
      let mut qs : Array (Plan Sig) := #[]
      let mut k := 0
      for (c, p) in cs.zip cases do
        match ← lWalk cfg ((.taken r n k, id) :: trail) pend' c.1 c.2 p with
        | .ok q => qs := qs.push q
        | .error e => return .error e
        k := k + 1
      return .ok (.reduce r' qs.toList)
end

end

/-- **The kinds of one-case steps the guess leaves out**: those settling leaves out nearly always
(on WireGuard's `auth_resp` every `substituteSlot`, `edgeUnique`, `kuUnique`, `kdBeforeKu` and
`consumerCollide`, and four in five substitutions), and the merges and collisions it leaves out
about half the time. -/
def linearGuess : Reduction Sig → Bool
  | .substitute .. | .substituteSlot .. | .edgeUnique .. | .kuUnique .. | .kdUnique ..
  | .kdBeforeKu .. | .consumerCollide .. | .chainUnique .. | .freshUnique .. | .nodeEq ..
  | .variants .. => true
  | _ => false

mutual
/-- The decisions of the guess: each one-case step `guess` names with at most `maxBelow` nodes
below it is left out; with the nodes of the plan. -/
def LPlan.guessInto (guess : Reduction Sig → Bool) (maxBelow : Nat) :
    LPlan Sig → Array Bool → Array Bool × Nat
  | .close .., a => (a, 1)
  | .reduce id r cases, a =>
      let (a, n) := LPlan.guessIntoList guess maxBelow cases a
      let a := if cases.length == 1 && guess r && n ≤ maxBelow then a.set! id true else a
      (a, n + 1)
/-- Companion of `LPlan.guessInto`. -/
def LPlan.guessIntoList (guess : Reduction Sig → Bool) (maxBelow : Nat) :
    List (LPlan Sig) → Array Bool → Array Bool × Nat
  | [], a => (a, 0)
  | p :: ps, a =>
      let (a, n) := LPlan.guessInto guess maxBelow p a
      let (a, m) := LPlan.guessIntoList guess maxBelow ps a
      (a, n + m)
end

/-- **The found plan at `ctx` settled with one walk**, the guess `guess`, the `tries` deepest
steps left out tried one by one where the walk fails; with the counts.  The found plan where the
walk fails anyway, or where the settled plan's data do not pass the search's tests. -/
def linearSettle (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (guess : Reduction Sig → Bool) (cfg : LCfg) (ctx : Ctx Sig) (found : Plan Sig)
    (maxBelow : Nat := 300) :
    Plan Sig × LinearStats :=
  let (lp, n) := LPlan.ofPlan found 0
  let left := (lp.guessInto guess maxBelow (Array.replicate n false)).1
  let st : LinearState Sig :=
    { left, hints := Array.replicate n none, stats := { guessed := left.count true } }
  let (res, st) := (lWalk registry D cfg [] [] (Supply.ofCtx ctx) ctx lp).run st
  let stats := { st.stats with leftAtEnd := st.left.count true }
  match res with
  | .ok q => if dataKept q then (q, stats) else (found, stats)
  | .error _ => (found, stats)

/-- **A settling with one walk of the whole plan** (`linearSettle` with `linearGuess`), for
`tamalean.settleWith` (with `tamalean.settle "off"`, which hands it the plan as the search found
it), encoded as `settledPlan` encodes a plan, with the leaf hints computed with less work
(`leafPlanDataFast`, the same hints). -/
def linearSettledPlan (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) : Settling Sig := fun ctx p =>
  let plan := (linearSettle registry D linearGuess {} ctx p.get.toPlan).1
  { nodes := planSize plan
    encode := fun _ =>
      match leafPlanDataFast registry D ctx plan with
      | .ok d => .plan d
      | .error e => .failure s!"the synthesized plan: {e}" }

end Tamalean.Engine.Refutation.Search
