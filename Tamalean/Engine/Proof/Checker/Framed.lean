module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker

/-!
# The plan checker, each reduction run on the constraints it reads

`checkLeafPlanFrom` runs every reduction of a plan on the whole context, and the reductions scan
it.  `checkFramedFrom` checks the same plan with a **frame** next to it (`Frame`), a tree of the
plan's shape that names, at each reduction, the positions of the constraints the reduction reads:
the kernel runs the reduction on those constraints only (`Ctx.pick`), and puts what its case adds
in front of the whole context.  A leaf's closer runs on the constraints the frame names.

Every reduction is sound in the extending form (`CaseExtends`), so it is sound on any part of a
realized context, and the constraints it did not read still hold (`FramedSound.lean`): the kernel
never verifies that a frame is complete.  A wrong frame makes the check fail, and nothing else.

Untrusted compiled code computes the frame (`Search.framePieces`, `FramePieces.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The constraints of `ctx` at ascending positions**, given by their gaps: `g :: gs` skips `g`
constraints, takes the next one, and goes on behind it with `gs`.  One pass over the context, to
the last position named. -/
def Ctx.pick : List Nat → Ctx Sig → Ctx Sig
  | [], _ => []
  | g :: gs, ctx =>
      match ctx.drop g with
      | [] => []
      | c :: rest => c :: Ctx.pick gs rest

/-- **The constraints of `ctx` a node of a frame names**: those at the ascending positions of the
gaps `gaps` (`Ctx.pick`), in the context's order where `perm` is empty, and otherwise in the order
`perm` gives, by positions among them (`Ctx.atPositions`).  One pass over the context, and
lookups among the few constraints picked. -/
def Ctx.reads (ctx : Ctx Sig) (gaps perm : List Nat) : Ctx Sig :=
  match perm with
  | [] => ctx.pick gaps
  | _ => (ctx.pick gaps).atPositions perm

/-- The number of constraints `Ctx.reads` gives, where every position is one of the context. -/
def readsLength (gaps perm : List Nat) : Nat :=
  match perm with
  | [] => gaps.length
  | _ => perm.length

/-- **What the plan checker reads at each node of a plan**: a tree of the plan's shape.

* `lean`: the plan's leaf is an obligation, the whole context.
* `close gaps perm`: the leaf's closer runs on `ctx.reads gaps perm`.
* `trim gaps f`: the context becomes `ctx.pick gaps`, and `f` goes on with the same plan.
* `bump term slot f`: the supply is raised to at least `term` and `slot`, and `f` goes on with the
  same plan: where a step that moved the supply is left out of a plan, the plan below it takes
  the names it took below the step.
* `reduce gaps perm whole fs`: the plan's reduction runs on `ctx.reads gaps perm`; each case goes
  in front of the context, whole (`whole`), or without its last constraints, as many as the
  reduction read: the copy of what it read, for a reduction that only adds. -/
inductive Frame where
  | lean
  | close (gaps perm : List Nat)
  | trim (gaps : List Nat) (f : Frame)
  | bump (term slot : Nat) (f : Frame)
  | reduce (gaps perm : List Nat) (whole : Bool) (cases : List Frame)
  deriving Inhabited, Repr

/-- **A case of a reduction run on `n` constraints of `ctx`, as a case of `ctx`**: the case's
constraints in front of the context, all of them (`whole`) or all but its last `n`. -/
def frameCase (whole : Bool) (n : Nat) (ctx : Ctx Sig) (c : Ctx Sig) : Ctx Sig :=
  (bif whole then c else c.take (c.length - n)) ++ ctx

mutual
/-- **The checker of a plan with a frame, from a supply**: the contexts of the leaves the frame
leaves to Lean's context, in the plan's order, or `none` if it rejects (the frame and the plan
differ in shape, a reduction does not apply to the constraints the frame names, a closer does
not close them). -/
def checkFramedFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) :
    Frame → LeafPlan Sig → Option (List (Ctx Sig))
  | .lean, _ => some [ctx]
  | .close gaps perm, .leaf (.closer c _) =>
      if c.check registry D (ctx.reads gaps perm) then some [] else none
  | .trim gaps f, p => checkFramedFrom registry D next (ctx.pick gaps) f p
  | .bump term slot f, p =>
      checkFramedFrom registry D ⟨max next.term term, max next.slot slot⟩ ctx f p
  | .reduce gaps perm whole fs, .reduce r ps =>
      match checkReductionFromG registry D next (ctx.reads gaps perm) r with
      | none => none
      | some cs => checkFramedListFrom registry D ctx (readsLength gaps perm) whole cs fs ps
  | _, _ => none
/-- Companion of `checkFramedFrom`: each case of a reduction run on `n` constraints of `ctx`,
from its supply, with its frame and its sub-plan. -/
def checkFramedListFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (n : Nat) (whole : Bool) :
    List (Supply × Ctx Sig) → List Frame → List (LeafPlan Sig) → Option (List (Ctx Sig))
  | [], [], [] => some []
  | c :: cs, f :: fs, p :: ps =>
      match checkFramedFrom registry D c.1 (frameCase whole n ctx c.2) f p,
          checkFramedListFrom registry D ctx n whole cs fs ps with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
  | _, _, _ => none
end

end Tamalean.Engine.Refutation.Checker
