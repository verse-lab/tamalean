module

public import Tamalean.Engine.Proof.Checker.RedundancyChecker
public import Tamalean.Engine.Proof.Constraints.FreshTwice
public import Tamalean.Engine.Proof.Constraints.GroupConflict
public import Tamalean.Engine.Proof.Constraints.Last
public import Tamalean.Engine.Proof.Constraints.SumAtoms

/-!
# The plan checker: plans with an explicit leaf for every case

The kernel checks every refutation plan with `checkLeafPlan`.  A `LeafPlan` has a sub-plan for
**every** case of every reduction, and at each leaf a **hint** (`LeafHint`) that says how that
leaf is closed:

* `lean`: the leaf is an obligation.  The checker collects its context, and the soundness theorem
  (`checkTree_sound`, in the proof library) asks for a proof that no valuation realizes it on
  the trace.  The tactics prove each such obligation in Lean's context, with `omega` and `grind`
  on the leaf's constraints as hypotheses (`Leaf.closeLeaf`, `LeafAutomation.lean`): a leaf of a
  plan by hand that no test of the search closes.
* `closer c keep`: the kernel evaluates the one reflected closer `c` the hint names
  (`NamedCloser.check`) on the leaf's constraints at the positions `keep` (`Ctx.atPositions`),
  and nothing else; a leaf it does not close so rejects the plan.  Every test the search closes a
  leaf by is such a closer.  The search names the constraints the closer needs
  (`Search.leafKeep`), one to eight on the examples' plans, of leaves of up to some two hundred:
  on a Diffie–Hellman leaf of 155 to 188 constraints `openContra`, and on a leaf of MinimalPSK's
  nonce secrecy of 168 constraints the syntactic closer, take far less time on the three they
  need than on the whole leaf.

The reductions are checked unpruned (`checkReductionFromG`): no closer runs on a case that is not
a leaf.  `solveAction` and `solvePremise` take the cases of the data's graph sources first, where
one applies (`CriteriaData.graphSources`), and every reduction is otherwise `checkReductionFromR`'s.
The checker returns the obligations in the order of the plan's leaves, or `none` when it rejects
the plan.  It takes the data `D` of the criteria and the evidence of the registry
(`RegistryEvidence`); over every trace, the data of no criteria.

**New names.**  The checker carries the supply of new slots and metavariables down the plan
(`checkTreeFrom`): each reduction takes its new names from the supply of its context and
gives each case its own (`Supply`, `Constraint.lean`), so no context is scanned for the next free
name while a plan is checked.  At the root the supply is the root context's ceilings, computed
once (`checkLeafPlan`): the root has names already, the bound names of a lemma's formula or the
parameters of a goal.

**A marking closes its branch.**  A reduction that marks a construction node irreducible
(`Reduction.constructionNormal`, `Reduction.marksConstruction`) is accepted only where every leaf
of its sub-plans is hinted to a reflected closer (`LeafPlan.closesAll`): the condition it writes
serves to close the branch, and no leaf the checker returns carries it.  Tamarin stores no such
condition in a constraint system either: it checks its normal-form condition N1 as a
contradiction of the system (`hasNonNormalTerms`, `Theory/Constraint/Solver/Contradictions.hs`,
lines 99–100 and 147–149).  The search marks a node only in a plan that closes the leaf at once
(`Search.constructionNormalCandidates`), so its plans meet the rule.  The leaves of every plan the
checker accepts, the cases of a source table among them, then have normal-form conditions only
where a split by variants or a graph source wrote them (`checkLeafPlan_reachedUnmarked`).

A plan as the search finds it or as it is written by hand (`Plan`, whose reductions omit the cases
the search judges closed at once) is given its explicit leaves and hints by untrusted code
(`Search.leafPlanOf`): the kernel runs only the closer a leaf's hint names, on the constraints
the hint names.

**Frames.**  The checker reads each node of the plan as a **frame** next to it says (`Frame`,
`checkTreeFrom`): a tree of the plan's shape that names, at each reduction, the constraints the
reduction reads.  The kernel runs the reduction on those only (`Ctx.pick`), and puts what its case
adds in front of the whole context; a leaf's closer runs on the constraints the frame names.
`checkLeafPlan` checks a plan with the frame that reads the whole context at every node
(`Frame.ofPlan`).  The soundness theorem holds whatever the frame, so the kernel never verifies
that a frame is complete: a wrong frame makes the check fail, and nothing else.  Untrusted compiled
code computes the frame (`Search.framePieces`, `FramePieces.lean`).  A reduction that marks a
construction node is checked for closed leaves below it only where the frame reads it whole;
source tables are checked with `checkLeafPlan`.

The proofs about these definitions are in `LeafPlanCheckerSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The named reflected closer**, on `ctx`: the search's test it is named for, as the search
defines it (`Search.leafCloses`), read through the context's expansion (`Ctx.expand`), next to which
the nodes stand.  The syntactic closer reads the expansion followed by the nodes
(`Ctx.sourceView`), whose rules it compares, with the freshness flags of the registry's theory.
A forbidden pattern (`pattern k`, the `k`-th of the criteria, false when there is none) is given
the context itself: it expands what it is given (`ForbiddenPattern`), and reads its nodes, which
say what stands at each position of a rule and which the expansion has no more; so is the closer
for a fresh name taken twice (`freshTwiceClash`), which reads the nodes' `Fr`
premises and the registry's evidence.  So the kernel's closer is, on every context, the test of
the search that it names. -/
def _root_.Tamalean.Engine.Refutation.NamedCloser.check (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) : NamedCloser → Bool
  | .syntactic =>
      checkCloserF registry.theory.freshSafe ctx.sourceView .contra
        registry.theory.constructorStructural
  | .clashEquation => clashEquation registry ctx.expand
  | .openContra => openContra registry ctx.expand
  | .sortedClash => sortedClash registry ctx.expand
  | .atomDistinct => atomDistinctClash registry ctx.expand
  | .timeGuard => timeGuardClash registry ctx.expand
  | .order => orderClash ctx.expand
  | .cyclic => cyclicOrder ctx.expand
  | .slotEq => slotEqClash ctx.expand
  | .adjacent => adjacentClash ctx.expand
  | .occurs => occursClash registry ctx.expand
  | .sortConflict => sortConflict registry ctx.expand
  | .freshTwice => freshTwiceClash registry ctx
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p (LeafView.of ctx) ctx
      | none => false
  | .irreducibleHead => irreducibleHead registry ctx.expand
  | .variantSort => variantSortClash registry ctx.expand
  | .irreducible => irreducibleClash registry ctx.expand
  | .groupConflict => groupConflict registry ctx.expand
  | .atomConflict => atomConflict registry ctx.expand
  | .sumAtom => sumAtomClash registry ctx.expand
  | .last => lastClash ctx.sourceView

/-- **The closer is sound on every trace**: every named closer but two reads of a trace only that
it realizes the context.  The closer for a fresh name taken twice reads the trace's validity, and a
forbidden pattern reads the traces the criteria keep (`NamedCloser.check_sound`).  What `rclose`
reads on a leaf stated without the trace's hypotheses (`NamedCloser.closes_anyTrace`). -/
def _root_.Tamalean.Engine.Refutation.NamedCloser.anyTrace : NamedCloser → Bool
  | .freshTwice | .pattern _ => false
  | _ => true

/-- **The constraints of `ctx` at the positions `keep`**, in the order of `keep`; a position
past the end of `ctx` gives none.  What a leaf hinted to a reflected closer gives the closer
(`LeafHint.closer`): constraints of the leaf, so a realization of the leaf realizes them
(`CtxRealized.atPositions`). -/
def Ctx.atPositions (ctx : Ctx Sig) (keep : List Nat) : Ctx Sig :=
  keep.filterMap (ctx[·]?)

/-- **The reduction marks a construction node irreducible** (`Reduction.constructionNormal`). -/
def _root_.Tamalean.Engine.Refutation.Reduction.marksConstruction : Reduction Sig → Bool
  | .constructionNormal _ => true
  | _ => false

mutual
/-- **Every leaf of the plan is hinted to a reflected closer**: none is left to Lean's context. -/
def _root_.Tamalean.Engine.Refutation.LeafPlan.closesAll : LeafPlan Sig → Bool
  | .leaf .lean => false
  | .leaf (.closer _ _) => true
  | .reduce _ ps => LeafPlan.closesAllList ps
/-- `LeafPlan.closesAll` of every plan of the list. -/
def _root_.Tamalean.Engine.Refutation.LeafPlan.closesAllList : List (LeafPlan Sig) → Bool
  | [] => true
  | p :: ps => p.closesAll && LeafPlan.closesAllList ps
end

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
* `hint`: the leaf's closer runs on the constraints its hint names (`Ctx.atPositions`).
* `close gaps perm`: the leaf's closer runs on `ctx.reads gaps perm`.
* `trim gaps f`: the context becomes `ctx.pick gaps`, and `f` goes on with the same plan.
* `bump term slot f`: the supply is raised to at least `term` and `slot`, and `f` goes on with the
  same plan: where a step that moved the supply is left out of a plan, the plan below it takes
  the names it took below the step.
* `whole fs`: the plan's reduction runs on the whole context, and each case is the context of its
  sub-plan; a reduction that marks a construction node needs every leaf below it hinted to a
  reflected closer (`LeafPlan.closesAll`).
* `reduce gaps perm whole fs`: the plan's reduction runs on `ctx.reads gaps perm`; each case goes
  in front of the context, whole (`whole`), or without its last constraints, as many as the
  reduction read: the copy of what it read, for a reduction that only adds. -/
inductive Frame where
  | lean
  | hint
  | close (gaps perm : List Nat)
  | trim (gaps : List Nat) (f : Frame)
  | bump (term slot : Nat) (f : Frame)
  | whole (cases : List Frame)
  | reduce (gaps perm : List Nat) (whole : Bool) (cases : List Frame)
  deriving Inhabited, Repr

/-- **A case of a reduction run on `n` constraints of `ctx`, as a case of `ctx`**: the case's
constraints in front of the context, all of them (`whole`) or all but its last `n`. -/
def frameCase (whole : Bool) (n : Nat) (ctx : Ctx Sig) (c : Ctx Sig) : Ctx Sig :=
  (bif whole then c else c.take (c.length - n)) ++ ctx

mutual
/-- **The frame that reads the whole context at every node of a plan**: each reduction on the
whole context, each closer on the constraints its leaf's hint names. -/
def Frame.ofPlan : LeafPlan Sig → Frame
  | .leaf .lean => .lean
  | .leaf (.closer _ _) => .hint
  | .reduce _ ps => .whole (Frame.ofPlanList ps)
/-- `Frame.ofPlan` of every plan of the list. -/
def Frame.ofPlanList : List (LeafPlan Sig) → List Frame
  | [] => []
  | p :: ps => Frame.ofPlan p :: Frame.ofPlanList ps
end

mutual
/-- **The plan checker, from a supply**, over the traces criteria with the data `D` keep, each
node read as the frame says: the contexts of the leaves the frame leaves to Lean's context, in
the plan's order, or `none` if it rejects (the frame and the plan differ in shape, a reduction
does not apply to the constraints the frame names, a closer does not close them, or a reduction
that marks a construction node, read whole, has a sub-plan with a leaf hinted `lean`).  `next` is
the supply of `ctx`; each case of a reduction is checked from its own. -/
def checkTreeFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) :
    Frame → LeafPlan Sig → Option (List (Ctx Sig))
  | .lean, _ => some [ctx]
  | .hint, .leaf (.closer c keep) =>
      if c.check registry D (ctx.atPositions keep) then some [] else none
  | .close gaps perm, .leaf (.closer c _) =>
      if c.check registry D (ctx.reads gaps perm) then some [] else none
  | .trim gaps f, p => checkTreeFrom registry D next (ctx.pick gaps) f p
  | .bump term slot f, p =>
      checkTreeFrom registry D ⟨max next.term term, max next.slot slot⟩ ctx f p
  | .whole fs, .reduce r ps =>
      match checkReductionFromG registry D next ctx r with
      | none => none
      | some cs =>
          if r.marksConstruction && !LeafPlan.closesAllList ps then none
          else checkTreeListFrom registry D cs fs ps
  | .reduce gaps perm whole fs, .reduce r ps =>
      match checkReductionFromG registry D next (ctx.reads gaps perm) r with
      | none => none
      | some cs =>
          checkTreeListFrom registry D
            (cs.map fun c => (c.1, frameCase whole (readsLength gaps perm) ctx c.2)) fs ps
  | _, _ => none
/-- Companion of `checkTreeFrom`: each case, from its supply, with its frame and its sub-plan, the
obligations appended. -/
def checkTreeListFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List Frame → List (LeafPlan Sig) → Option (List (Ctx Sig))
  | [], [], [] => some []
  | c :: cs, f :: fs, p :: ps =>
      match checkTreeFrom registry D c.1 c.2 f p, checkTreeListFrom registry D cs fs ps with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
  | _, _, _ => none
end

/-- **The checker of a plan with explicit, hinted leaves, from a supply**: `checkTreeFrom` with
the frame that reads the whole context (`Frame.ofPlan`). -/
def checkLeafPlanFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (p : LeafPlan Sig) :
    Option (List (Ctx Sig)) :=
  checkTreeFrom registry D next ctx (Frame.ofPlan p) p

/-- Companion of `checkLeafPlanFrom`: `checkTreeListFrom` with the frames that read the whole
context. -/
def checkLeafPlanListFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (cs : List (Supply × Ctx Sig)) (ps : List (LeafPlan Sig)) :
    Option (List (Ctx Sig)) :=
  checkTreeListFrom registry D cs (Frame.ofPlanList ps) ps

section
variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  (D : CriteriaData Sig)

/-- `checkLeafPlanFrom` at a leaf left to Lean's context. -/
theorem checkLeafPlanFrom_lean (next : Supply) (ctx : Ctx Sig) :
    checkLeafPlanFrom registry D next ctx (.leaf .lean) = some [ctx] := rfl

/-- `checkLeafPlanFrom` at a leaf hinted to a reflected closer. -/
theorem checkLeafPlanFrom_closer (next : Supply) (ctx : Ctx Sig) (c : NamedCloser)
    (keep : List Nat) :
    checkLeafPlanFrom registry D next ctx (.leaf (.closer c keep)) =
      if c.check registry D (ctx.atPositions keep) then some [] else none := rfl

/-- `checkLeafPlanFrom` at a reduction. -/
theorem checkLeafPlanFrom_reduce (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (ps : List (LeafPlan Sig)) :
    checkLeafPlanFrom registry D next ctx (.reduce r ps) =
      match checkReductionFromG registry D next ctx r with
      | none => none
      | some cs =>
          if r.marksConstruction && !LeafPlan.closesAllList ps then none
          else checkLeafPlanListFrom registry D cs ps := rfl

/-- `checkLeafPlanListFrom` of no case and no plan. -/
theorem checkLeafPlanListFrom_nil :
    checkLeafPlanListFrom registry D [] [] = some [] := rfl

/-- `checkLeafPlanListFrom` with more plans than cases. -/
theorem checkLeafPlanListFrom_nil_cons (p : LeafPlan Sig) (ps : List (LeafPlan Sig)) :
    checkLeafPlanListFrom registry D [] (p :: ps) = none := rfl

/-- `checkLeafPlanListFrom` with more cases than plans. -/
theorem checkLeafPlanListFrom_cons_nil (c : Supply × Ctx Sig) (cs : List (Supply × Ctx Sig)) :
    checkLeafPlanListFrom registry D (c :: cs) [] = none := rfl

/-- `checkLeafPlanListFrom` of a case and a plan in front. -/
theorem checkLeafPlanListFrom_cons (c : Supply × Ctx Sig) (cs : List (Supply × Ctx Sig))
    (p : LeafPlan Sig) (ps : List (LeafPlan Sig)) :
    checkLeafPlanListFrom registry D (c :: cs) (p :: ps) =
      match checkLeafPlanFrom registry D c.1 c.2 p, checkLeafPlanListFrom registry D cs ps with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none := rfl

end

/-- **The checker of a plan with explicit, hinted leaves**: `checkLeafPlanFrom`, from the
ceilings of the root context (`Supply.ofCtx`), which are computed once. -/
def checkLeafPlan (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : LeafPlan Sig) : Option (List (Ctx Sig)) :=
  checkLeafPlanFrom registry D (Supply.ofCtx ctx) ctx plan

/-- **The plan checker returns a table entry's leaves** for its plan on its goal with its seeds
in front (`SourceEntry.start`), with the criteria's data `D` (the data of no criteria:
the entry over every trace).  What the kernel evaluates once per entry. -/
def SourceEntry.checks (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (e : SourceEntry Sig) : Bool :=
  decide (checkLeafPlan registry D e.start e.plan = some e.leafCtxs)

end Tamalean.Engine.Refutation.Checker
