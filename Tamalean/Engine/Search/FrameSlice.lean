module

public import Tamalean.Engine.Search.LeafHints

/-!
# What a plan's nodes read: frames, and the slice they give (a prototype, for measurements)

Settling tests a one-case step by walking the plan below it again without the step
(`settleChain`).  The analysis here asks of each node what it reads instead.  The **frame** of a
node is a part of its context that is enough for it: a leaf's is the constraints its closer needs
(`leafHint`), and a reduction's is a part of the context on which the reduction still gives as
many cases, each with the frame of the node below it (`checkReductionFromG` on the part, which is
what a checker of frames would run: a weaker context is always sound).  A one-case step none of
whose additions is in the frame below it is not needed: the frame below it is a part of the
step's own context.  So one pass from the leaves up gives the steps a slice leaves out, with no
walk of the plan below a step.

Nothing here knows what a reduction reads.  The frame of a reduction is found by trial, on parts
of its context (`shrinkFrame`, as `shrinkMask` finds a closer's constraints), so the pass costs
several reductions a node, most of them on small contexts.  A reduction that reported its reads
would make it one walk.  The numbers are in `FrameStats`.

The slice is over the plan with an explicit leaf for every case, as the kernel checks it.  It is
a measurement of a design: the current checker runs each reduction on the whole context, where
a step left out changes the cases other steps give (a case the syntactic closer no longer
closes, a substitution's spelling), so the slice is also returned as a draft, the steps it
leaves out marked (`DraftPlan.left`), which `draftWalk` accepts or not.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The counts of the analysis. -/
structure FrameStats where
  /-- Reduction nodes of the plan. -/
  reductions : Nat := 0
  /-- Leaves of the plan with explicit leaves. -/
  leaves : Nat := 0
  /-- Reductions run on a part of a context, to find the frames. -/
  trials : Nat := 0
  /-- The constraints of the contexts those ran on, summed. -/
  trialSize : Nat := 0
  /-- The constraints of the reductions' contexts, summed. -/
  ctxSize : Nat := 0
  /-- The constraints of the frames of the reductions the slice keeps, summed. -/
  frameSize : Nat := 0
  /-- The reductions the slice keeps. -/
  kept : Nat := 0
  /-- The constraints of the leaves' contexts, and of their frames, summed. -/
  leafCtxSize : Nat := 0
  leafFrameSize : Nat := 0
  /-- One-case steps the slice leaves out. -/
  left : Nat := 0
  /-- Steps with several cases one of whose cases needs nothing the step adds, which a slice
  could replace by that case's plan, and the nodes of their other cases. -/
  multi : Nat := 0
  multiNodes : Nat := 0
  deriving Inhabited, Repr

/-- What the analysis gives for a sub-plan. -/
structure Framed (Sig : GProtocolSignature) where
  /-- The frame: the constraints of the context the sliced sub-plan needs. -/
  frame : Ctx Sig
  /-- The nodes of the sliced sub-plan, with explicit leaves. -/
  nodes : Nat
  /-- The sub-plan as a draft, the one-case steps the slice leaves out marked. -/
  draft : DraftPlan Sig

/-- Every constraint of `need` is in `ctx`. -/
def framedIn (need ctx : Ctx Sig) : Bool := need.all (ctx.contains ·)

/-- `shrinkMask`, counting the trials. -/
def shrinkFrame (holds : List Bool → Bool) (size : List Bool → Nat) (mask : List Bool) :
    StateM FrameStats (List Bool) :=
  (chunkSizes (mask.count true)).foldlM (fun mask size' =>
    let kept := (mask.zipIdx.filter (·.1)).map (·.2)
    (chunksOf size' kept).foldlM (fun mask chunk => do
      let mask' := maskWithout mask chunk
      modify fun s => { s with trials := s.trials + 1, trialSize := s.trialSize + size mask' }
      return if holds mask' then mask' else mask) mask) mask

/-- The frame of a leaf `ctx`: the constraints its closer needs; the whole leaf where no closer
closes it. -/
def leafFrame (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) : StateM FrameStats (Ctx Sig) := do
  let frame := match leafHint registry D ctx with
    | some (.closer _ keep, _) => ctx.atPositions keep
    | _ => ctx
  modify fun s => { s with leaves := s.leaves + 1, leafCtxSize := s.leafCtxSize + ctx.length
                           leafFrameSize := s.leafFrameSize + frame.length }
  return frame

mutual
/-- **The frames of a plan at `ctx`**, whose supply is `next`, from the leaves up; `none` where
the plan does not fit the context. -/
partial def framePlan (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → StateM FrameStats (Option (Framed Sig))
  | .close c => do
      let frame ← leafFrame registry D ctx
      return some { frame, nodes := 1, draft := .close c (leafCloser? registry D ctx) }
  | .reduce r subs => do
      let some cs := checkReductionFromG registry D next ctx r | return none
      let some kids ← frameCases registry D cs subs | return none
      modify fun s => { s with reductions := s.reductions + 1, ctxSize := s.ctxSize + ctx.length }
      let drafts := kids.filterMap (·.2)
      let total := (kids.map (·.1.nodes)).sum
      -- a one-case step none of whose additions the plan below it needs
      match subs, kids.filter (·.2.isSome) with
      | [_], [(k, some d)] =>
          if framedIn k.frame ctx then
            modify fun s => { s with left := s.left + 1 }
            return some { frame := k.frame, nodes := k.nodes, draft := .left r d }
      | _, _ => pure ()
      -- a step with several cases, one of which needs nothing the step adds: counted only
      if let some (k, _) := kids.find? (framedIn ·.1.frame ctx) then
        modify fun s => { s with multi := s.multi + 1
                                 multiNodes := s.multiNodes + (1 + total - k.nodes) }
      -- the frame: a part of the context on which the step gives its cases with their frames
      let holds := fun (m : List Bool) =>
        match checkReductionFromG registry D next (keptWhere m ctx) r with
        | some cs' =>
            cs'.length == cs.length &&
              (List.zip (List.zip cs' cs) kids).all fun ((c', c), k) =>
                c'.1 == c.1 && framedIn k.1.frame c'.2
        | none => false
      let mask ← shrinkFrame holds (·.count true) (ctx.map fun _ => true)
      let frame := keptWhere mask ctx
      modify fun s => { s with kept := s.kept + 1, frameSize := s.frameSize + frame.length }
      return some { frame, nodes := 1 + total, draft := .reduce r drafts }
/-- Companion of `framePlan`: the cases of a reduction, a case the syntactic closer closes a
leaf of its own (as `leafPlanOfList`), each with its draft where it has a sub-plan. -/
partial def frameCases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (Plan Sig) →
      StateM FrameStats (Option (List (Framed Sig × Option (DraftPlan Sig))))
  | [], [] => return some []
  | [], _ :: _ => return none
  | c :: cs, subs => do
      if prunedCase registry c.2 then
        let frame ← leafFrame registry D c.2
        let some rest ← frameCases registry D cs subs | return none
        return some (({ frame, nodes := 1, draft := .close .contra none }, none) :: rest)
      else
        match subs with
        | [] => return none
        | p :: ps =>
            let some k ← framePlan registry D c.1 c.2 p | return none
            let some rest ← frameCases registry D cs ps | return none
            return some ((k, some k.draft) :: rest)
end

/-- **The slice of a plan found at `ctx`**: its frames (`framePlan`), the counts, and the plan
without the steps the slice leaves out as the current checker takes it (`draftWalk`, with the
tests of a plan the search keeps, `dataKept`), `none` where it does not. -/
structure FrameSlice (Sig : GProtocolSignature) where
  stats : FrameStats
  /-- The nodes of the slice, with explicit leaves; `none` where the plan does not fit. -/
  nodes : Option Nat
  /-- The frame of the root. -/
  rootFrame : Nat
  /-- The slice as a plan the search's judgement accepts, if it does. -/
  plan : Option (Plan Sig)

/-- The slice of `plan` at `ctx`. -/
def frameSlice (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : Plan Sig) : FrameSlice Sig :=
  let next := Supply.ofCtx ctx
  match (framePlan registry D next ctx plan).run {} with
  | (some k, stats) =>
      { stats, nodes := some k.nodes, rootFrame := k.frame.length
        plan := (draftWalk registry D [] next ctx k.draft).filter dataKept }
  | (none, stats) => { stats, nodes := none, rootFrame := 0, plan := none }

end Tamalean.Engine.Refutation.Search
