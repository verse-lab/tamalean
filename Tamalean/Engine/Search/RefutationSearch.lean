module

public import Tamalean.Engine.Syntax.Evaluated
public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Proof.Checker.RedundancyChecker
public import Tamalean.Engine.Proof.Uniqueness.LinearCollision
public import Tamalean.Engine.Search.LineageTable
import Tamalean.Engine.Search.PlanEncoding
public import Tamalean.Engine.Search.MatchModulo
public import Tamalean.Engine.Syntax.Shape
public import Tamalean.Engine.Proof.Constraints.FreshTwice
public import Tamalean.Engine.Proof.Constraints.GroupConflict
public import Tamalean.Engine.Proof.Constraints.SumAtoms
public import Tamalean.Engine.Proof.Constraints.Last
public import Tamalean.Engine.Theory.XorShapes

/-!
# Refutation search (Phase A) — the untrusted plan synthesizer

Constructs a `Refutation.Plan` by searching **in the verified checker's own
state space**: the search state is a context `Ctx Sig` with its supply of new names
(`Checker.Supply`), the sole transition function is `Checker.checkReductionFrom` (which
computes every successor context and its supply, including all fresh metavariables and
slots — the solver never invents them), and the sole leaf test is the checker's own leaf
closer `Checker.checkCloserT`.
Acceptance by `checkPlan` is therefore **by construction**: every emitted node
records a transition the checker itself performed.

The solver contributes only *choice*:
* a **move generator** proposing candidate `Reduction`s whose parameters are
  read off the context (observed actions, reachable facts, equations,
  formulas) — `chaseMoves` concatenates the per-family generators in priority
  order, so experimenting with the ranking is reordering those lines;
  the goal tiers (`goalTiers`) put the nonce splits (`splitAtoms`, then `splitEq`) and the
  chases first, then the rest, and the search computes the cases of the move it takes only
  (`pickedMove?`);
* **instantiation of guarded universals**: a new instance of a guarded universal of the
  context (`saturationMove?`) is taken before any other move, as Tamarin's simplifier
  instantiates every guarded universal, the negated goal's and the reuse lemmas' alike, before
  every proof step; an instance is new when no formula of the context already holds its
  residual's disjuncts (`coveredIn`), and where there is none, a stored disjunction the context
  has since refuted a disjunct of is simplified in place (`simplifyInPlace?`), as Tamarin's
  `insertImpliedFormulas` and `partialAtomValuation` do;
* **eager substitution of definitions**, for every model (`CriteriaData.eagerSubstitution`): a
  definition `?x = t` of the context is substituted as soon as it is there, before any other move (`substitutionMove?`, the checker's
  `substitute`), as Tamarin's simplifier applies the substitution of its equation store
  (`substSystem`), and the path's bookkeeping follows it; a substitution is dropped from the plan
  where the steps below it check without it, spelled as before (`respell`);
* **eager collisions of fresh values**: two steps that consume one fresh name are identified as
  soon as both are there, before any other move (`collisionMoves`), with the equations between
  their instances, as Tamarin's simplifier merges them (the constraint rules DG4 and DG3,
  `enforceNodeUniqueness` and `enforceEdgeUniqueness`), and unifies their rule instances
  (`nodeEqMoves`); a fact that is another under the two names a merged step's parameter
  then has, a premise of the younger step say, gets no chase of its own;
* **eager merging, ordering and splitting** over non-redundant traces: two slots logging one `KU`,
  or recording one conclusion `KD`, are merged before any other move (`mergeMoves`), as Tamarin's
  simplifier does (`enforceNodeUniqueness`, N5↑ and N5↓), and the logged `KU` of the younger slot
  is solved by the older one's; a logged `KU` of a message whose `KD` the context has elsewhere is
  ordered after it and solved by a `coerce` (`kdBeforeKuMoves`), as Tamarin's simplifier orders
  them (`exploitUniqueMsgOrder`, N6); then a logged `KU` of an application of a transparent
  constructor the model's criteria split (`CriteriaData.transparent`), a pair say, is split into
  its components' `KU`, and a logged `KU` of a union (`CriteriaData.unions`) into its elements'
  (`eagerSplitMoves`), as Tamarin's `insertAction` does, and neither it nor a reachable `KU` of
  such a term is ever solved as a goal;
* **moves for a leaf that is not yet a trace** (`completionMoves`), tried only where no other
  move is accepted: an equation solved on its substituted sides, an action observed at a step
  that is none of its instance's, a negated ordering left open, an occurrence of a fact
  that no step supplies, solved at its premise position, and two atoms of an equation in a
  group, split into equal or apart (`groupAtomMoves`);
* a **driver** (`Driver.lean`, above the goal reader `Goals.lean`, which reads readers of this
  module): the tiers that rank the moves, and one greedy search (Tamarin-style — commit to the
  first applicable candidate, only the checker's case splits branch; nothing is undone), run
  once: a failure is reported, never retried with another configuration.  The tactics run it
  compiled, in the elaborator, emitting a minimal plan (`synthPlanE`) that the kernel checks, and
  `certify` stops it at the first leaf with no move whose trace is accepted (`synthPlanUntil`);
  the step tactics ask it for one step (`tacticStep`) or for a refutation with open leaves
  (`outline`).

The search runs over the traces a model's redundancy criteria keep: every tactic but
`certify_all_traces` enters its goal over them, and that one runs the search over every trace.
It takes the data the checker reads from the criteria (`Checker.CriteriaData`, empty over every
trace), and uses of it the heads to split eagerly, the merges the evidence enables, and the
forbidden patterns' checks: `synthPlanE` closes a leaf one of them matches (`patternCloses`), as
Tamarin's solver rejects a constraint system with a forbidden `KD` (`hasForbiddenKD`), and checks
its plans as `checkPlanR` does (`planChecksR`).  With the empty data a plan neither splits nor
merges and closes no leaf by a pattern, so it is one `checkPlan` accepts.  The search's outline
(`outline`) closes leaves by the checker's closer only.

**Nodes.**  The search reads a step's rule, premises and conclusions off its node, and the rest of
a context through its expansion (`readCtx`, `Ctx.expand`), where a node's actions and side
conditions stand.  Its judgments read the expansion too: the leaf closers, the pruning of the
cases (`prunedCases`), and the plan checks of the minimization (`planChecks`, `planChecksR`).
The contexts it moves between, and the cases the checker computes, are the contexts as they are.

Being untrusted, nothing here carries a soundness obligation: a plan emitted here becomes one with
an explicit leaf for every case (`LeafHints`), which the kernel checks (`checkTree_sound`),
and each of whose leaves is closed by the reflected closer of the test that judged it closed.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Reading a context

A context records a step as a node (`Constraint.node`: a rule and an instance of it).  Every move
generator, every judgment of the search (its closers, its pruning, its plan checks), the solved
check, the trace's construction and the graph read a context through its expansion (`Ctx.expand`),
which drops its nodes; a step's rule, premises and conclusions are read off its node, whatever its
rule.  What the checker computes from a context, its cases, is
computed from the context as it is, and so are the search's states and its paths.  Its progress test
reads both: a node is new when the context lacks it, any other constraint when the expansion does
(`progresses`).

**New names.**  The plan checker carries a supply of new slots and metavariables down a plan,
from the ceilings of the plan's root (`Checker.Supply`, `checkLeafPlanFrom`), and so does the
search down a path: every function that asks the checker for the cases of a reduction, or that
names something above the names of its context, is given the supply `next` of the context, and a
case comes with its own.  Nothing here scans a context for the next free name but where a search
starts: `synthPlanE` and `synthPlanUntil`, and a step tactic's question about one context.  The functions a test calls
on one context (`acceptedMoves`, `saturationMove?`, `chaseMoves`, `producerMoves`, `Memo.update`,
`groupSolveMove?`, `substitutionMove?`) take the supply last, with the context's ceilings as its
default; the search passes it. -/

/-- **The context as the search reads it**: its expansion (`Ctx.expand`), every node dropped, so
that a scan sees the side conditions and the actions of a node, whose rule, premises and
conclusions are read off the node itself; the checker reads it so too.  A context
without a node is its own expansion, returned as it is (`Ctx.expand` tests first): the search reads
a context dozens of times at each of its nodes. -/
@[inline] def readCtx (ctx : Ctx Sig) : Ctx Sig := ctx.expand

/-- The context as the search reads it has the context's classes (`slotClasses_expand`). -/
theorem slotClasses_readCtx (ctx : Ctx Sig) : slotClasses (readCtx ctx) = slotClasses ctx :=
  slotClasses_expand ctx

/-! ### Group terms against atoms

A group term whose degree no term it is equated with or sorted as has is refuted by the group
conflict (`Checker.groupConflict`, `Engine/Proof/Constraints/GroupConflict.lean`), a reflected
closer.  A group term with an atom that may be anything, an unsorted metavariable say, is left to
the moves: `?x·~a = h(m)` has a solution. -/

/-- The pattern is an application of a symbol of the group `G`, with the arity the degree reads
(`SymbolGroup.degree`). -/
def groupShaped (G : SymbolGroup Sig.toGTermSignature) : Sig.GTermPattern → Bool
  | .func f [_, _] => f == G.op
  | .func f [_] => G.inv == some f
  | .func f [] => f == G.unit
  | _ => false

/-- **A forbidden pattern of the criteria matches the leaf**: no trace they keep realizes it
(`ForbiddenPattern`), so the checker over those traces closes it (`checkCloserR`).  Over every
trace (empty data) there is no pattern.  A pattern is given the context itself: it reads the
expansion (`Ctx.expand`), or the nodes, which say what stands at each position of a rule; and the
view of the leaf `v` (by default the context's, `LeafView.of`), in which it looks up the nodes and
the logged terms at a slot. -/
@[inline] def patternCloses (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : LeafView Sig := LeafView.of ctx) : Bool :=
  D.patterns.any fun p => p v ctx

/-- The nodes of a context, each with its slot, in context order. -/
def slotNodes (ctx : Ctx Sig) : List (TimeMetaId × Node Sig) :=
  ctx.filterMap fun c => match c with
    | .node s n => some (s, n)
    | _ => none

/-- The constraint is a positive equation between messages. -/
def isMsgEq : Constraint Sig → Bool
  | .formula (.atom true (.mEq _ _)) => true
  | _ => false

/-- **The syntactic closer, as the search runs it**: `checkCloserF … .contra`, the same seven
tests on the same constraints (`closerFast_eq`), three of them over the part of the context they
read, taken out of it once.  The checker pairs a node with every constraint, looks up the nodes at
the two slots of every time equation by a pass over the whole context (`nodesAt`), and pairs a
fresh name with every constraint; here a node is paired with the context's nodes (`slotNodes`),
the nodes at a slot are looked up among them, and a fresh name is paired with the context's
equations.  On WireGuard's forward secrecy the closer runs on every case of every move the search
considers, on contexts of 450 constraints of which 77 are nodes and some hundred are equations:
those three tests were most of its time. -/
@[nospecialize] def closerFast (fs : Bool) (ctx : Ctx Sig) (cs : Bool) : Bool :=
  let nodes := slotNodes ctx
  let at_ := fun (s : TimeMetaId) => nodes.filterMap fun x => if x.1 = s then some x.2 else none
  let eqs := ctx.filter isMsgEq
  (ctx.any fun c => match c with
      | .formula (.atom false atom) => ctx.contains (.formula (.atom true atom))
      | _ => false)
  || (ctx.any fun d => isUnivNegShape d && ctx.any fun c => match c with
      | .formula (.atom true (.action A _)) => checkUniversalNegativeAction A d
      | _ => false)
  || (nodes.any fun x => nodes.any fun y => decide (y.1 = x.1 ∧ y.2.rule ≠ x.2.rule))
  || (ctx.any fun c => match c with
      | .termCondition (.isFresh fresh) => eqs.any (checkFreshFunctionEqualityF fs cs fresh)
      | _ => false)
  || (ctx.any fun c => match c with
      | .formula (.atom true (.tEq left right)) =>
          (at_ left).any fun n => (at_ right).any fun m => decide (m.rule ≠ n.rule)
      | _ => false)
  || ctx.any (checkUniversalNegativeOrEscape ctx)
  || (ctx.any fun c => match c with
      | .termCondition (.isFresh fresh) => freshClashPattern fs cs fresh
      | _ => false)

/-- **The search's closer is the checker's.** -/
theorem closerFast_eq (fs : Bool) (ctx : Ctx Sig) (cs : Bool) :
    closerFast fs ctx cs = checkCloserF fs ctx .contra cs := by
  have hnodes : ∀ q : TimeMetaId × Node Sig → Bool,
      (slotNodes ctx).any q = ctx.any fun c => match c with
        | .node s n => q (s, n)
        | _ => false := by
    intro q
    simp only [slotNodes, List.any_filterMap]
    congr 1
    funext c
    cases c <;> rfl
  have hat : ∀ s : TimeMetaId,
      ((slotNodes ctx).filterMap fun x => if x.1 = s then some x.2 else none) = nodesAt ctx s := by
    intro s
    simp only [slotNodes, nodesAt, List.filterMap_filterMap]
    congr 1
    funext c
    cases c <;> simp [Option.bind]
  have heqs : ∀ fresh : Sig.GTermPattern,
      (ctx.filter isMsgEq).any (checkFreshFunctionEqualityF fs cs fresh) =
        ctx.any (checkFreshFunctionEqualityF fs cs fresh) := by
    intro fresh
    simp only [List.any_filter]
    congr 1
    funext c
    unfold checkFreshFunctionEqualityF isMsgEq
    split <;> simp_all
  unfold closerFast checkCloserF checkRuleMismatchAtEqualSlots
  simp only [hnodes, hat, heqs]
  rfl

/-- The search's leaf test: the checker's own leaf closer (`checkCloserT`), a sort condition no
term meets (`sortConflict`), a group term no term it is equated with or sorted as meets
(`groupConflict`), an equation whose sides count an atom differently (`atomConflict`), and an
equation one side of which keeps a name the other does not (`sumAtomClash`), all five on the
context's expansion (`readCtx`), the syntactic closer with the context's nodes too
(`Ctx.sourceView`), whose rules it compares; and a fresh name taken twice, by one step or by two
steps of different rules (`freshTwiceClash`), on the context itself, whose nodes it reads; and
a step after the last position (`lastClash`), with the nodes, on a context that has one.
Each disjunct is a reflected closer (`NamedCloser`).  A caller gives it the context, not its
expansion, which has no nodes.  The syntactic closer is read with its tests over the parts of the
context they read (`closerFast`, `closerFast_eq`), as the pruning reads it (`prunedCase`).

The order of the disjuncts is for speed alone.  First come the tests that read the context's
parts directly, or resolve only a few of its terms (its sort conditions, the equations of a
metavariable, the names its steps take): they are cheap, and one of them closes most leaves
(`freshTwiceClash` about 70% of them in the WireGuard and DH models).  Last come the six that
resolve the context's equations under its definitions and compare their sides (`sortedClash`,
`atomDistinctClash`, `irreducibleClash`, `groupConflict`, `atomConflict`, `sumAtomClash`): each
costs several times as much a leaf, and they close few.  The order changes neither the test's value
(`leafCloses_eq` states it in another order) nor the kernel's work: the kernel never evaluates
this test, but the closer `LeafHints.closerOrder` names at each leaf.  The two tests of the slots'
classes read them off the view of the leaf `v` (by default the context's, `LeafView.of`). -/
@[inline] def leafCloses (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (v : LeafView Sig := LeafView.of ctx) : Bool :=
  let whole := ctx
  let view := whole.sourceView
  let ctx := readCtx ctx
  closerFast registry.theory.freshSafe view registry.theory.constructorStructural
    || Checker.clashEquation registry ctx
    || Checker.openContra registry ctx
    || Checker.timeGuardClash registry ctx
    || Checker.orderClash ctx
    || Checker.cyclicOrder ctx v.cls
    || Checker.slotEqClash ctx v.cls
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
    || Checker.sumAtomClash registry ctx

/-- **The leaf test, with the checker's syntactic closer**: what the completeness and soundness
statements read (`closerFast_eq`). -/
theorem leafCloses_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    leafCloses registry ctx =
      let whole := ctx
      let view := whole.sourceView
      let ctx := readCtx ctx
      Checker.checkCloserF registry.theory.freshSafe view .contra
          registry.theory.constructorStructural
        || Checker.clashEquation registry ctx
        || Checker.openContra registry ctx
        || Checker.sortedClash registry ctx
        || Checker.atomDistinctClash registry ctx
        || Checker.timeGuardClash registry ctx
        || Checker.orderClash ctx
        || Checker.cyclicOrder ctx
        || Checker.slotEqClash ctx
        || Checker.adjacentClash ctx
        || Checker.occursClash registry ctx
        || Checker.irreducibleClash registry ctx
        || sortConflict registry ctx
        || Checker.variantSortClash registry ctx
        || groupConflict registry ctx
        || Checker.atomConflict registry ctx
        || Checker.sumAtomClash registry ctx
        || Checker.freshTwiceClash registry whole
        || Checker.lastClash view := by
  simp only [leafCloses, closerFast_eq, slotClasses_readCtx]
  ac_rfl

/-- **The syntactic closer closes the case**: the search prunes it, as `checkReductionPruned`
prunes it, giving a plan no sub-plan for it.  It reads the case's expansion and its nodes
(`Ctx.sourceView`), with the checker's closer as the search runs it (`closerFast`,
`prunedCase_eq`). -/
def prunedCase (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : Bool :=
  closerFast registry.theory.freshSafe ctx.sourceView registry.theory.constructorStructural

/-- The search prunes the cases the checker's syntactic closer closes. -/
theorem prunedCase_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    prunedCase registry ctx = checkCloserF registry.theory.freshSafe ctx.sourceView .contra
      registry.theory.constructorStructural :=
  closerFast_eq ..

/-- **The cases of `r` at `ctx` the search takes**, from the supply `next` of `ctx`: those
`checkReductionFrom` gives, each with its supply, without those the syntactic closer closes
(`prunedCase`): `checkReductionPrunedFrom`, with the closer read on the cases' expansions. -/
def prunedCases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFrom registry next ctx r).map (·.filter (!prunedCase registry ·.2))

/-- `prunedCases` over the traces the criteria keep, with their data `D`: the cases the plan
checker's reduction gives (`checkReductionFromG`: the data's graph sources first at `solveAction`
and `solvePremise`, then the rules, as `checkReductionFromR`), with the closer read
on the cases' expansions.  With no graph source it is `checkReductionFromR`'s
(`checkReductionFromG_of_nil`). -/
def prunedCasesR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFromG registry D next ctx r).map (·.filter (!prunedCase registry ·.2))

mutual
/-- **The search's judgment of a plan** at `ctx`, whose supply is `next`: `checkPlanFrom`, with
the search's pruning (`prunedCases`) and its leaf test (`leafCloses`), which read the contexts'
expansions.  The supply goes down the plan as the plan checker carries it. -/
def planChecks (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → Bool
  | .close _ => leafCloses registry ctx
  | .reduce r cases =>
      match prunedCases registry next ctx r with
      | none => false
      | some ctxs => ctxs.length == cases.length && planChecksList registry ctxs cases
/-- Companion of `planChecks`: each case from its supply. -/
def planChecksList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      planChecks registry c.1 c.2 plan && planChecksList registry ctxs plans
end

mutual
/-- `planChecks` over the traces the criteria keep, with their data `D` (`checkPlanFromR`): the
search's pruning `prunedCasesR`, and a leaf closed by the leaf test or a forbidden pattern
(`patternCloses`). -/
def planChecksR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close _ => leafCloses registry ctx || patternCloses D ctx
  | .reduce r cases =>
      match prunedCasesR registry D next ctx r with
      | none => false
      | some ctxs => ctxs.length == cases.length && planChecksListR registry D ctxs cases
/-- Companion of `planChecksR`: each case from its supply. -/
def planChecksListR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      planChecksR registry D c.1 c.2 plan && planChecksListR registry D ctxs plans
end

/-- **The criteria forbid deconstructing `t`**: a forbidden pattern of theirs closes the context
that only has a step that concludes `KD t`, the receipt of `t` (a node of `irecv`), so no trace
they keep has such a step (the fresh-names criterion's `kdFresh`, for a ground `t` without fresh
names).  Over every trace nothing is forbidden. -/
def kdForbidden (D : CriteriaData Sig) (t : Sig.GTermPattern) : Bool :=
  patternCloses D [.node ⟨0⟩ (Node.ofSubst (AttackerRules.irecv Sig) fun _ => t)]

/-! ## Context scans (read-only views of the constraint store)

A scan reads the context it is given.  The generators and the judgments below give it the
context's expansion (`readCtx`). -/

/-- Observed actions `A @ slot`, in context order (newest first). -/
def observedList (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) => some (A, s)
    | _ => none

/-- The facts in a state: the premises of the context's nodes, each at its node's slot, in
context order and the rules' order. -/
def stateFactList (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId) :=
  ctx.flatMap fun c => match c with
    | .node s n => n.premises.map (·, s)
    | _ => []

/-- Positive term equations `a = b`, in context order. -/
def eqTermList (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => some (a, b)
    | _ => none

/-- Formula constraints, in context order. -/
def formulaList (ctx : Ctx Sig) : List (NNFFormula Sig) :=
  ctx.filterMap fun c => match c with
    | .formula phi => some phi
    | _ => none

/-- The fresh names the context's nodes take (`Node.freshTaken`), each at its node's slot, in
context order and the rules' order. -/
def freshTakenList (ctx : Ctx Sig) : List (Sig.GTermPattern × TimeMetaId) :=
  ctx.flatMap fun c => match c with
    | .node s n => n.freshTaken.map (·, s)
    | _ => []

/-- Is some rule identity recorded at `slot`: a node there?  It reads the context itself, whose
nodes carry their rules; the expansion has none. -/
def hasRuleAt (ctx : Ctx Sig) (slot : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .node s _ => s = slot
    | _ => false

/-- Keep only the first occurrence per key (the checker's scans always take
the frontmost match). -/
def dedupFirstAux [BEq α] (seen : List α) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: rest =>
      if seen.contains a then dedupFirstAux seen rest
      else (a, b) :: dedupFirstAux (a :: seen) rest

def dedupFirst [BEq α] (l : List (α × β)) : List (α × β) :=
  dedupFirstAux [] l

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Per-path memos

Three move families produce always-fresh output (new slots / freshened
metas), so the generic progress guard cannot stop their repetition; they are
gated by memos instead. -/

/-- A fact's **skeleton**: every metavariable collapsed to one canonical hole,
so structurally-identical facts over different fresh metas (the attacker
regress `KU(?7), KU(?14), KU(?18), …`) share a key.  Concrete subterms are
kept, so different protocol facts stay distinct. -/
def factSkeleton (F : GFactPattern Sig) : GFactPattern Sig :=
  F.subst (fun _ => .metaVar ⟨0⟩)

structure Memo (Sig : GProtocolSignature) where
  /-- Exact facts already chased on this path (`solvePremise`).  Never chase the identical fact
  twice — a pure-waste repeat. -/
  chased : List (GFactPattern Sig) := []
  /-- Formulas already decomposed / opened. -/
  opened : List (NNFFormula Sig) := []
  /-- Formulas that instances added, and the parts opening them added: their disjunctions are
  split by `deferSplit`'s rule. -/
  residuals : List (NNFFormula Sig) := []
  /-- Instances of universals taken on this path.  The saturation does not read it: whether an
  instance adds something is read off the context (`usefulInstance`), whose formulas record what
  the instances taken said, as Tamarin's sets of formulas and of solved formulas do. -/
  applied : List (NNFFormula Sig × Bindings Sig × List (TimeMetaId × TimeMetaId)) := []
  /-- Constraints that instances added, and the steps on them added: moves on these rank after
  the goal's own. -/
  derived : List (Constraint Sig) := []
  /-- Formulas that instances of the induction hypothesis added (`CriteriaData.hypotheses`), and
  the parts opening them added: the moves on them work on the hypothesis
  (`Memo.hypothesisTarget`). -/
  hypResiduals : List (NNFFormula Sig) := []
  /-- Constraints that steps on those formulas added, and the steps on them added. -/
  hypDerived : List (Constraint Sig) := []
  /-- Saturation steps taken on this path; the first `freeSaturation` cost no fuel. -/
  saturationSteps : Nat := 0
  /-- Slots opened from existentials of instances. -/
  derivedSlots : List TimeMetaId := []
  /-- Instances taken whose matched slots were all such slots. -/
  chainCount : Nat := 0
  /-- Chases of `KU` facts no source abstracts, by the rules, taken on this path
  (`rawChaseBound`). -/
  rawChases : Nat := 0
  /-- The equations `l = r` whose side `l` this path split on its variants
  (`variantEquationMoves`): one split per side and path. -/
  variantSplit : List (Sig.GTermPattern × Sig.GTermPattern) := []
  /-- The pairs of atoms of a group equation this path split into equal or apart
  (`groupAtomMoves`): one split per pair and path. -/
  atomSplit : List (Sig.GTermPattern × Sig.GTermPattern) := []
  /-- **The equations and sort conditions of the source cases this path used, and of the moves
  that unify them**: those the path's case of a graph source (a model's table entry among them)
  added where the search used the source (`usesGraphSource`), and those the path's case of a move
  on one of them added (`Memo.caseTarget`), each once, and each replaced as the context's are
  under a substitution (`substituteCaseEqs`).  A case records its own, not its siblings'
  (`Memo.atCase`).  Recorded only for a heuristic that reads them
  (`Heuristic.readsSourceCases`), whose readers ask only whether a constraint is among them. -/
  caseEqs : List (Constraint Sig) := []
  /-- Substitutions of definitions taken on this path.  One costs no fuel while the path has
  taken fewer than its context has metavariables (`Memo.freeStep`). -/
  substitutions : Nat := 0
  /-- Steps that cost no fuel taken on this path since the last that cost some: one costs none
  only while they are fewer than `freeRunBound` (`Memo.freeStep`, `Memo.step`). -/
  freeRun : Nat := 0
  /-- Steps that cost fuel taken on this path: the depth a heuristic reads (`LeafInfo.depth`). -/
  depth : Nat := 0

/-- The times one fact-**skeleton** (metavariables erased) is chased on a path before the
search defers its further chases.  The corpus never chases a skeleton more than twice per path
(e.g. `psk` for the accepted registration and the honest-replay
registration); beyond that is, as a rule, the attacker fresh-meta regress, which Tamarin's
precomputed sources cut implicitly.  The search does not withhold a chase past the bound: it
takes the chase only where it accepts no other move (`PremiseGate.deferred`, the tier of
`goalTiers`).  The chase costs fuel, so a path that keeps chasing ends when its fuel does. -/
def chaseBound : Nat := 2

/-- The bound for protocol state facts under a carrier whose constructors are not
structural (DH, xor).  Their producers are protocol rules, whose lineages end at
registration and `Fr`, so they do not regress; injective agreement over DH needs three
sessions of one role on a path (measured; a fourth only made the search chase more).  Under
constructor-structural carriers (free, or destructor equations only, such as MinimalPSK)
the corpus never needs more than `chaseBound`, and a higher bound only makes the search
chase more.  The search does not withhold a chase past this bound: it takes the chase in its last
tier (`goalTiers`), which it consults only where no other tier offers a move.  The chase costs
fuel. -/
def protoChaseBound : Nat := 3

/-- Whether the search chases a reachable fact, and if not, why.  The move generators filter by
it (`premiseGate`), and the goal table (`SearchGoals.openGoals`) reports it, so the two cannot
disagree. -/
inductive PremiseGate where
  /-- It is chased. -/
  | chase
  /-- The identical fact was chased on this path already. -/
  | chased
  /-- The search chases the fact only where it accepts no other move.  This happens in two cases:
  * the path has chased facts of the fact's shape `chaseBound` times: the tier of
    `goalTiers` takes the chase;
  * the fact is a protocol state fact under a carrier whose constructors are not structural, and
    the path has chased facts of its shape `protoChaseBound` times: the last tier
    (`goalTiers`) takes the chase. -/
  | deferred
  /-- An attacker fact: the rules and the chains solve it (`rawAttackerMove?`). -/
  | noSource
  /-- A `KU` of an application of a transparent constructor, or of a union, the criteria split:
  its components' `KU` are logged instead (`eagerSplitMoves`), as Tamarin never solves it
  (`openGoals`). -/
  | split
  deriving Inhabited

/-- Whether the search may still chase `F`, given the facts the path has chased so far: `.chase`,
`.chased`, or, past `chaseBound`, `.deferred`.  With `wide`, the gate bounds protocol state facts
by `protoChaseBound` instead, and it defers them past that bound too.  The two flags lift the
bounds in the later tiers:
* with `bounded := false` (the gate of the tier of the deferred chases, `goalTiers`),
  `chaseBound` does not apply;
* with `backstops := false` as well (the gate of the search's last tier, `goalTiers`),
  `protoChaseBound` does not apply either. -/
def Memo.chaseGate (memo : Memo Sig) (F : GFactPattern Sig) (wide : Bool := false)
    (bounded : Bool := true) (backstops : Bool := true) : PremiseGate :=
  let proto := match F with
    | .ProtoFact _ _ => wide
    | _ => false
  if memo.chased.contains F then .chased
  else
    let count := memo.chased.countP (fun G => factSkeleton G == factSkeleton F)
    if proto then (if !backstops || count < protoChaseBound then .chase else .deferred)
    else if !bounded || count < chaseBound then .chase else .deferred

/-- The formulas a branch `c` of a step at `ctx` added. -/
def newFormulas (ctx c : Ctx Sig) : List (NNFFormula Sig) :=
  (c.take (c.length - ctx.length)).filterMap fun k => match k with
    | .formula ψ => some ψ
    | _ => none

/-- Record the opening of `phi` by `r`, at `ctx` whose supply is `next`; the parts of an
instance's residual stay residuals, and a slot opened from one, the supply's next, is recorded. -/
def Memo.opening (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig)
    (phi : NNFFormula Sig) (r : Reduction Sig) (opensSlot : Bool) : Memo Sig :=
  let memo := { memo with opened := phi :: memo.opened }
  if memo.residuals.contains phi then
    let kids := match checkReductionFrom registry next ctx r with
      | some cs => caseCtxs cs
      | none => []
    { memo with
      residuals := kids.flatMap (newFormulas ctx) ++ memo.residuals
      derivedSlots :=
        if opensSlot then ⟨next.slot⟩ :: memo.derivedSlots else memo.derivedSlots }
  else memo

/-- An instance matched at `ρ` is a link of a chain of instances: every matched slot was opened
from, or carries an action added by, an earlier instance. -/
def Memo.chainLink (memo : Memo Sig) (ρ : List (TimeMetaId × TimeMetaId)) : Bool :=
  !ρ.isEmpty && ρ.all fun b =>
    memo.derivedSlots.contains b.2 || memo.derived.any fun c => match c with
      | .formula (.atom true (.action _ s)) => s == b.2
      | _ => false

/-- **The members of `es` that `old` does not have**, each once, in their order. -/
def freshConstraints (old es : List (Constraint Sig)) : List (Constraint Sig) :=
  es.foldl (fun acc e => if old.contains e || acc.contains e then acc else acc ++ [e]) []

/-- **The source cases' equations under `?x := t`** (`Memo.caseEqs`), kept as a set: an entry that
does not mention `?x` stays as it is, as `Constraint.substituteNormal` leaves it, and each one that
does is replaced, unless it then equals another entry.  Only the entries that mention `?x` are
visited twice. -/
def substituteCaseEqs (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (es : List (Constraint Sig)) : List (Constraint Sig) :=
  let (moved, kept) := es.partition (·.mentions x)
  if moved.isEmpty then es
  else freshConstraints kept (moved.map (Constraint.substituteNormal T x t)) ++ kept

/-- **The memo under a substitution**: what the path's bookkeeping says, said of the context
with `?x` replaced by `t` (`Reduction.substitute`).  Every pattern it records is replaced as the
checker replaces it in the context, and written as the checker writes it there: in normal form
where the substitution changes it (`Constraint.substituteNormal`): a formula it has opened, an
instance it has taken (its formula and what its binders are bound to), what instances added.  So
what the path has opened stays opened under the new spelling, and gets no second opening.  A fact
this path has chased is replaced as written: the context reads it off a node, through the rule's
own pattern.  The source cases' equations are kept as a set, and only those that mention `?x` are
replaced (`substituteCaseEqs`).
Tamarin substitutes its goals with the rest of the constraint system, and a goal keeps its status
(`substGoals`, `Theory/Constraint/Solver/Reduction.hs`). -/
def Memo.substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (memo : Memo Sig) :
    Memo Sig :=
  let θ := substAt x t
  let fml := fun (φ : NNFFormula Sig) =>
    match (Constraint.formula φ).substituteNormal T x t with
    | .formula ψ => ψ
    | _ => φ
  let pat := fun (p : Sig.GTermPattern) =>
    let q := p.subst θ
    if q = p then p else normNodeTerm T q
  { memo with
    substitutions := memo.substitutions + 1
    chased := memo.chased.map (·.subst θ)
    opened := memo.opened.map fml
    residuals := memo.residuals.map fml
    applied := memo.applied.map fun (φ, σ, ρ) => (fml φ, σ.map fun (m, p) => (m, pat p), ρ)
    derived := memo.derived.map (Constraint.substituteNormal T x t)
    hypResiduals := memo.hypResiduals.map fml
    hypDerived := memo.hypDerived.map (Constraint.substituteNormal T x t)
    caseEqs := substituteCaseEqs T x t memo.caseEqs
    -- an equation split on its variants is replaced as the context's is: the defining equation
    -- stays; a side whose normal form has another head is no longer split, as its table is
    -- another (`hadd(henc(?1, ?3), henc(?2, ~3))` at `?3 := ~3` is `henc(padd(?1, ?2), ~3)`)
    variantSplit := memo.variantSplit.filterMap fun (l, r) =>
      if definesAt x t (.atom true (.mEq l r)) then some (l, r)
      else if patHead (pat l) = patHead l then some (pat l, pat r) else none }

/-- **The memo under the substitution of a slot**: what the path's bookkeeping says, said of the
context with the slot `t` renamed to `s` (`Reduction.substituteSlot`): a formula it has opened, an
instance it has taken (its formula and the slots its binders are bound to), what instances added,
and the slots opened from their existentials, each renamed as the checker renames the context's
(`Constraint.renameSlot`).  So an instance taken at `t` is one taken at `s`. -/
def Memo.substituteSlot (s t : TimeMetaId) (memo : Memo Sig) : Memo Sig :=
  let ρ := slotTo s t
  let fml := renameSlotFormula s t
  { memo with
    opened := memo.opened.map fml
    residuals := memo.residuals.map fml
    applied := memo.applied.map fun (φ, σ, bs) => (fml φ, σ, bs.map fun (i, u) => (i, ρ u))
    derived := memo.derived.map (Constraint.renameSlot s t)
    hypResiduals := memo.hypResiduals.map fml
    hypDerived := memo.hypDerived.map (Constraint.renameSlot s t)
    derivedSlots := (memo.derivedSlots.map ρ).eraseDups }

/-- The formula starts with a universal: the `instantiate` of it is an instance, and an
`instantiate` of any other formula, at no binding, simplifies it in place (`simplifyInPlace?`). -/
def leadsUniversal : NNFFormula Sig → Bool
  | .allM _ _ _ | .allT _ _ => true
  | _ => false

def Memo.updateBase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) : Reduction Sig → Memo Sig
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some F => { memo with chased := F :: memo.chased }
      | none => memo
  | .decomposeFormula phi => memo.opening registry next ctx phi (.decomposeFormula phi) false
  | .openExistsAction phi => memo.opening registry next ctx phi (.openExistsAction phi) true
  | .openExistsFormula phi => memo.opening registry next ctx phi (.openExistsFormula phi) true
  | .openExistsMsg phi => memo.opening registry next ctx phi (.openExistsMsg phi) false
  | .instantiate φ σ ρ =>
      let derived := memo.chainLink ρ
      let added := match checkInstantiateReduction registry next ctx φ σ ρ with
        | some [c] => newFormulas ctx c.2
        | _ => []
      -- an instance of a universal, whose residual is one; or a formula simplified in place
      -- (`simplifyInPlace?`), whose simplification is a residual where the formula is one
      let universal := leadsUniversal φ
      { memo with
        applied := if universal then (φ, σ, ρ) :: memo.applied else memo.applied
        residuals := if universal || memo.residuals.contains φ then added ++ memo.residuals
          else memo.residuals
        chainCount := if derived then memo.chainCount + 1 else memo.chainCount }
  | .variants l r => { memo with variantSplit := (l, r) :: memo.variantSplit }
  | .splitGroupAtoms _ _ u v => { memo with atomSplit := (u, v) :: memo.atomSplit }
  | .substitute x t _ => memo.substitute registry.theory x t
  | .substituteSlot s t => memo.substituteSlot s t
  | _ => memo

/-- Is an observation of `A` one that an instance led to? -/
def Memo.derivedObs (memo : Memo Sig) (A : GActionPattern Sig) : Bool :=
  memo.derived.any fun c => match c with
    | .formula (.atom true (.action A' _)) => A' == A
    | _ => false

/-- Is a reachable `F` one that an instance led to: a premise of a node it added? -/
def Memo.derivedFact (memo : Memo Sig) (F : GFactPattern Sig) : Bool :=
  memo.derived.any fun c => match c with
    | .node _ n => n.premises.contains F
    | _ => false

/-- The move, at the context `ctx`, works on what an instance led to. -/
def Memo.derivedTarget (memo : Memo Sig) (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solveAction _ A =>
      memo.derivedObs A
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some F => memo.derivedFact F
      | none => false
  | _ => false

/-- **The move, at the context `ctx`, works on the induction hypothesis**: it splits or opens a
formula an instance of the hypothesis added, or solves an action or a premise a step on one
added (`Memo.hypResiduals`, `Memo.hypDerived`), as `derivedTarget` reads every instance. -/
def Memo.hypothesisTarget (memo : Memo Sig) (ctx : Ctx Sig) : Reduction Sig → Bool
  | .decomposeFormula φ | .openExistsAction φ | .openExistsFormula φ | .openExistsMsg φ =>
      memo.hypResiduals.contains φ
  | .solveAction _ A => memo.hypDerived.any fun c => match c with
      | .formula (.atom true (.action A' _)) => A' == A
      | _ => false
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some F => memo.hypDerived.any fun c => match c with
          | .node _ n => n.premises.contains F
          | _ => false
      | none => false
  | _ => false

/-- **A graph source of the list applies at the action `A` logged at `s`**, in the context `ctx`
whose supply is `next`: `graphActionCases?` gives cases there (`graphActionApplies_eq`).  The test
is decided without building the cases: a source's use there, its cases and the check at the use
(`GraphSource.appliesAt`), not each case at the use (`GraphSource.caseAt`). -/
def graphActionApplies (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId)
    (A : GActionPattern Sig) : Bool :=
  match sources with
  | [] => false
  | _ :: _ =>
      if (nodesAt ctx s).isEmpty then
        sources.any fun g => match g.useAtAction? A s with
          | some u => match g.cases u ctx with
            | some cs => g.appliesAt registry next ctx u cs
            | none => false
          | none => false
      else false

/-- A list has a member at which `p` holds where `findSome? f` finds one, for `p` that says where
`f` gives something. -/
theorem any_eq_isSome_findSome? {α β : Type _} (p : α → Bool) (f : α → Option β)
    (h : ∀ a, p a = (f a).isSome) : ∀ l : List α, l.any p = (l.findSome? f).isSome
  | [] => rfl
  | a :: l => by
      rw [List.any_cons, List.findSome?_cons, h a]
      cases f a with
      | some b => rfl
      | none =>
          simp only [Option.isSome_none, Bool.false_or]
          exact any_eq_isSome_findSome? p f h l

/-- **`graphActionApplies` says where `graphActionCases?` gives cases.** -/
theorem graphActionApplies_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId)
    (A : GActionPattern Sig) :
    graphActionApplies registry sources next ctx s A =
      (graphActionCases? registry sources next ctx s A).isSome := by
  unfold graphActionApplies graphActionCases?
  cases sources with
  | nil => rfl
  | cons g₀ gs =>
      dsimp only
      split
      · apply any_eq_isSome_findSome?
        intro g
        cases g.useAtAction? A s with
        | none => rfl
        | some u =>
            simp only [Option.bind_some]
            rw [GraphSource.casesAt?_eq]
            cases g.cases u ctx with
            | none => rfl
            | some cs =>
                dsimp only
                split <;> simp_all
      · rfl

/-- **A graph source of the list applies at premise `l` of the node at `t`**, in the context `ctx`
whose supply is `next`: `graphPremiseCases?` gives cases there (`graphPremiseApplies_eq`).  The test
is decided without building the cases, as `graphActionApplies` decides it at an action. -/
def graphPremiseApplies (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId)
    (l : Nat) : Bool :=
  match sources with
  | [] => false
  | _ :: _ =>
      match (nodesAt ctx t).head? with
      | some n =>
          sources.any fun g => match g.useAtPremise? n t l with
            | some u => match g.cases u ctx with
              | some cs => g.appliesAt registry next ctx u cs
              | none => false
            | none => false
      | none => false

/-- **`graphPremiseApplies` says where `graphPremiseCases?` gives cases.** -/
theorem graphPremiseApplies_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId)
    (l : Nat) :
    graphPremiseApplies registry sources next ctx t l =
      (graphPremiseCases? registry sources next ctx t l).isSome := by
  unfold graphPremiseApplies graphPremiseCases?
  cases sources with
  | nil => rfl
  | cons g₀ gs =>
      dsimp only
      cases (nodesAt ctx t).head? with
      | none => rfl
      | some n =>
          dsimp only
          apply any_eq_isSome_findSome?
          intro g
          cases g.useAtPremise? n t l with
          | none => rfl
          | some u =>
              simp only [Option.bind_some]
              rw [GraphSource.casesAt?_eq]
              cases g.cases u ctx with
              | none => rfl
              | some cs =>
                  dsimp only
                  split <;> simp_all

/-- **A source of the data applies to the logged `KU t` at `s`**: a graph source
(`graphActionCases?`), an entry of the model's source table among them, whose cases `solveAction`
then takes, as the plan checker's reduction reads them (`checkReductionFromG`).  Decided without
building the cases (`graphActionApplies`, `sourceApplies_eq`). -/
def sourceApplies (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId)
    (t : Sig.GTermPattern) : Bool :=
  graphActionApplies registry D.graphSources next ctx s (.KU t)

/-- `sourceApplies` says where the data's graph sources give cases. -/
theorem sourceApplies_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId)
    (t : Sig.GTermPattern) :
    sourceApplies registry D next ctx s t =
      (graphActionCases? registry D.graphSources next ctx s (.KU t)).isSome :=
  graphActionApplies_eq ..

/-- **The cases of the graph source the move `r` takes** at `ctx`, whose supply is `next`: for
`solveAction`, those of the first source of the data with an action goal that applies there
(`graphActionCases?`), and for `solvePremise`, those of the first with a premise goal that
applies there (`graphPremiseCases?`), as the plan checker's reduction reads them
(`checkReductionFromG`); `none` where no source applies, and for every other move. -/
def sourceCases? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Supply × Ctx Sig))
  | .solveAction s A => graphActionCases? registry D.graphSources next ctx s A
  | .solvePremise t l => graphPremiseCases? registry D.graphSources next ctx t l
  | _ => none

/-- **The move `r` takes the cases of a graph source** at `ctx`, whose supply is `next`: a source
of the data applies at its action (`graphActionApplies`) or its premise (`graphPremiseApplies`),
so that `sourceCases?` gives cases (`usesGraphSource_eq`).  Decided without building them. -/
def usesGraphSource (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solveAction s A => graphActionApplies registry D.graphSources next ctx s A
  | .solvePremise t l => graphPremiseApplies registry D.graphSources next ctx t l
  | _ => false

/-- `usesGraphSource` says where `sourceCases?` gives cases. -/
theorem usesGraphSource_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) :
    usesGraphSource registry D next ctx r = (sourceCases? registry D next ctx r).isSome := by
  cases r
  case solveAction s A => exact graphActionApplies_eq ..
  case solvePremise t l => exact graphPremiseApplies_eq ..
  all_goals rfl

/-- **The equations and sort conditions of the case `c` of a move at `ctx` that `ctx` does not
have**: those the case added, or that it put in place of one of the context's. -/
def addedEqs (ctx c : Ctx Sig) : List (Constraint Sig) :=
  c.filter fun k => match k with
    | .formula (.atom true (.mEq _ _)) | .termCondition _ => !ctx.contains k
    | _ => false

/-- **`l = r` is an equation of the source cases on this path** (`Memo.caseEqs`), in either
orientation, or one below the symbols at which the carrier `T` normalizes argument-wise, as the
moves on equations read the context's (`ctxEqPairs`). -/
def Memo.caseEquation (T : GTheory Sig) (memo : Memo Sig) (l r : Sig.GTermPattern) : Bool :=
  (ctxEqPairs T memo.caseEqs).any fun p => p == (l, r) || p == (r, l)

/-- **The move works on an equation or a sort condition of the source cases on this path**
(`Memo.caseEqs`): the identification of the nonces of such an equation (`splitAtoms`, and
`splitEq` on two of its metavariables), of two atoms of it (`splitGroupAtoms`), its decomposition
under irreducibility (`irreducibleEq`), its solution in a group (`solveFor`), the split on the
variants of a side of it (`variants`) or of such a definition (`defVariants`), and the split on
the variants of such a sort condition's term (`sortVariants`) or its naming (`nameTerm`).  These
are the steps of the unification of a case with its use, which Tamarin makes as it applies the
source (`solveSubstEqs SplitNow`, `Theory/Constraint/Solver/Sources.hs`).  The split of an
application where it stands (`variants t t`) works on no equation, though a recorded equation
may have become `t = t` under a substitution. -/
def Memo.caseTarget (T : GTheory Sig) (memo : Memo Sig) : Reduction Sig → Bool
  | .variants l r => l != r && memo.caseEquation T l r
  | .irreducibleEq l r _ _ | .solveFor l r _ _ | .splitGroupAtoms l r _ _ | .root l r _ _ _
  | .cancel l r _ _ _ | .splitAtoms l r => memo.caseEquation T l r
  | .defVariants x t => memo.caseEquation T (.metaVar x) t
  | .splitEq a b => memo.caseEqs.any fun c => match c with
      | .formula (.atom true (.mEq l r)) =>
          let ms := l.metas ++ r.metas
          ms.contains a && ms.contains b
      | _ => false
  | .sortVariants c | .nameTerm c => memo.caseEqs.contains (.termCondition c)
  | _ => false

/-- Record the move `r` taken at `ctx`, whose supply is `next`, with the data `D`: the per-path
bookkeeping, and, when `r` is an instance (or the opening of its residual) or works on what one
led to, what it adds counts as derived from instances too, and, apart, from the induction
hypothesis where the instance is one of it (`CriteriaData.hypotheses`).  The origin of a logged
`KU` that no source of the data solves (`sourceApplies`), at a slot without a rule, is a chase by the rules
(`Memo.rawChases`).  The equations of the source cases are each case's, recorded where the case's
state is built (`Memo.atCase`). -/
def Memo.update (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig)
    (next : Supply := Supply.ofCtx ctx) : Memo Sig :=
  let memo' := memo.updateBase registry next ctx r
  let memo' := match r with
    | .instantiate _ _ _ | .decomposeTermEq _ _
    | .rewriteObserved _ _ _ =>
        { memo' with saturationSteps := memo'.saturationSteps + 1 }
    -- a logged `KU` solved by the rules (`rawAttackerMoves`)
    | .solveAction s (.KU t) =>
        if hasRuleAt ctx s || sourceApplies registry D next ctx s t then memo'
        else { memo' with rawChases := memo'.rawChases + 1 }
    | _ => memo'
  let instanceStep := match r with
    | .instantiate φ _ _ => leadsUniversal φ || memo.residuals.contains φ
    | .decomposeFormula φ | .openExistsAction φ | .openExistsFormula φ | .openExistsMsg φ =>
        memo.residuals.contains φ
    | _ => false
  let memo' := if instanceStep || memo.derivedTarget ctx r then
    let kids := caseCtxs ((checkReductionFrom registry next ctx r).getD [])
    -- what the step added, as the search reads it: its expansion and its nodes
    { memo' with
      derived := Ctx.sourceView (kids.flatMap (fun c => c.take (c.length - ctx.length)))
        ++ memo'.derived }
  else memo'
  -- the same, apart, for the instances of the induction hypotheses of a step case
  let hypStep := match r with
    | .instantiate φ _ _ => D.hypotheses.contains φ || memo.hypResiduals.contains φ
    | .decomposeFormula φ | .openExistsAction φ | .openExistsFormula φ | .openExistsMsg φ =>
        memo.hypResiduals.contains φ
    | _ => false
  if hypStep || memo.hypothesisTarget ctx r then
    let kids := caseCtxs ((checkReductionFrom registry next ctx r).getD [])
    { memo' with
      hypResiduals := (if hypStep then kids.flatMap (newFormulas ctx) else [])
        ++ memo'.hypResiduals
      hypDerived := Ctx.sourceView (kids.flatMap (fun c => c.take (c.length - ctx.length)))
        ++ memo'.hypDerived }
  else memo'

/-- **The move `r` at `ctx`, whose supply is `next`, records its cases' equations**, on the path
whose bookkeeping is `memo`: the heuristic reads them (`Heuristic.readsSourceCases`), and `r` takes
the cases of a graph source (`usesGraphSource`) or works on an equation of the source cases on this
path (`Memo.caseTarget`). -/
def Memo.recordsCases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) : Bool :=
  D.heuristic.readsSourceCases &&
    (usesGraphSource registry D next ctx r || memo.caseTarget registry.theory r)

/-- **The bookkeeping `memo` at the case `c` of a move at `ctx`**, where `record` says whether the
move records its cases' equations (`Memo.recordsCases`): the equations and sort conditions the case
added (`addedEqs`) and the source cases' do not have yet are recorded among them.  Only
`Memo.caseEqs` changes. -/
def Memo.atCaseIf (memo : Memo Sig) (record : Bool) (ctx : Ctx Sig) (c : Supply × Ctx Sig) :
    Memo Sig :=
  { memo with caseEqs :=
      if record then freshConstraints memo.caseEqs (addedEqs ctx c.2) ++ memo.caseEqs
      else memo.caseEqs }

/-- `Memo.atCaseIf` keeps the run of steps that cost no fuel. -/
@[simp] theorem Memo.atCaseIf_freeRun (memo : Memo Sig) (record : Bool) (ctx : Ctx Sig)
    (c : Supply × Ctx Sig) : (memo.atCaseIf record ctx c).freeRun = memo.freeRun := rfl

/-- **The path's bookkeeping at the case `c` of the move `r`** taken at `ctx`, whose supply is
`next`, where the move leaves `memo` (`Memo.step`): where the move records its cases' equations
(`Memo.recordsCases`), those the case `c` added (`addedEqs`) are among the source cases'
(`Memo.caseEqs`); else `memo`.  So a case records its own equations, not its siblings', which
are over names its context never has: Tamarin solves a source case's equations in that case only,
as it applies the source (`refineSubst`, `Theory/Constraint/Solver/Sources.hs:319-322`).  The
search decides whether the move records them once for all its cases (`Red.apply`).  Only
`Memo.caseEqs` changes (`Memo.atCase_freeRun`), which the heuristic's order
(`Candidate.sourceCase`) and this recording read, and no soundness or completeness statement. -/
def Memo.atCase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (c : Supply × Ctx Sig) : Memo Sig :=
  memo.atCaseIf (memo.recordsCases registry D next ctx r) ctx c

/-- **A case's bookkeeping has the move's run of steps that cost no fuel**: the termination measure
reads the move's (`Memo.step_lt`). -/
@[simp] theorem Memo.atCase_freeRun (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (c : Supply × Ctx Sig) :
    (Memo.atCase registry D next ctx memo r c).freeRun = memo.freeRun := rfl

/-! ## Terms after the context's definitions

The checker keeps the equations of a context and does not substitute them, so a context can
record one message under several patterns: `KU(?x)` logged at one slot and `KU(h(?y))` at
another, with `?x = h(?y)` among its equations.  Tamarin substitutes the equations it has solved
before its simplifier merges, orders or splits (`substSystem`,
`Theory/Constraint/Solver/Simplify.hs`), so it compares terms after them.  The eager moves below
do the same: they compare the terms of the context's `KU` and `KD` after its definitions are
substituted (`ctxDefs`, `resolveN`), and the checker's reductions accept what they then propose
(`RedundancyChecker.lean`, "Reading a context after its definitions").  The merges and the
ordering compare those terms in normal form, as Tamarin's are (`Resolved.norm`, `resolveNorm`); the
eager splits read them as the definitions leave them.  The definitions are read once per node, for
all of them (`Resolved`, `eagerMoves`). -/

/-- **A context's logged `KU` after its definitions**: the substitution of the definitions, and
the logged `KU`, newest first, each with the term its pattern resolves to, the pattern as
recorded, and its slot. -/
structure Resolved (Sig : GProtocolSignature) where
  res : Sig.GTermPattern → Sig.GTermPattern
  logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)
  /-- A term after the definitions read in normal form (`normNodeTerm`), as the merges and the
  ordering compare the terms of `KU` and `KD`. -/
  norm : Sig.GTermPattern → Sig.GTermPattern := id

/-- The logged `KU` of `ctx` after its definitions. -/
def Resolved.of (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Resolved Sig :=
  let ctx := readCtx ctx
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  ⟨res, (observedList ctx).filterMap fun (A, s) => match A with
    | .KU t => some (res t, t, s)
    | _ => none, normNodeTerm registry.theory⟩

/-- The logged `KU`, each with what it resolves to read in normal form (`Resolved.norm`), as the
merges compare them: read once per pass. -/
def Resolved.loggedN (v : Resolved Sig) : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId) :=
  v.logged.map fun (r, t, s) => (v.norm r, t, s)

/-- The reachable `KU` at `#s` of a pattern that resolves to `r` is logged: among the logged
`KU` of the context, `logged` (`Resolved.logged`), one resolves to `r` at a slot before `#s`. -/
def kuLoggedBefore (ctx : Ctx Sig)
    (logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) (r : Sig.GTermPattern)
    (s : TimeMetaId) : Bool :=
  logged.any fun (r', _, p) => r' == r && ctx.contains (Constraint.ltIdx p s)

/-! ## Eager splitting of transparent constructor applications, and of unions

Over non-redundant traces, a model's criteria may name transparent constructors whose logged
`KU` the checker splits into the components' `KU` (`Reduction.kuImplicit`), a pair's say, and
union symbols whose logged `KU` it splits into the elements' (the same reduction, at a union:
`checkKuUnionReduction`).  As Tamarin's `insertAction` (`Theory/Constraint/Solver/Reduction.hs`)
does, the search splits such a `KU` as soon as it appears, before any other move: a node's `KU`
premise is logged when the node is added (`withExploit`), so it is split too.  Neither is ever
solved as a goal: Tamarin's `openGoals` (`Goals.hs`) never offers the `KU` of a pair or of
a union ("handled by `insertAction`").

A `KU` is of such a term when its pattern is one after the context's definitions: `KU(?x)` with
`?x = <a, b>` among the equations is split into `KU(a)` and `KU(b)`, as Tamarin's `KU(<a, b>)`
after its substitution, and `KU(?x)` with `?x = a ++ b` into the `KU` of the elements among `a`
and `b`.

**A union is split on its elements, and again when it has more.**  The checker adds the `KU` of
the parts of a union pattern that denote an element under every valuation (`elementPattern`): a
part the context gives a sort, an application of another symbol, a closed term that is no union.
A message variable without a sort is no such part, since it may stand for a union
(`RedundancyChecker.lean`).  The context gives a variable its sort when
the step that binds it is found, and its definitions can put a union or a sorted variable in a
variable's place, both of which can be after the union's `KU` appears.  So the split of a union
is proposed whenever one of its element parts has no `KU` logged before it (`unionElementParts`,
`unionSplitDone`), and taken again when a part becomes an element; the elements it logs a second
time are merged with their first logging (`mergeMoves`).  It is proposed under the pattern as
recorded when that is an application with every element the resolved pattern has, and under the
resolved pattern otherwise (`unionSplitPattern`): `KU(?x ++ 'c')` with `?x = ~a ++ ~b` among the
equations is split into `KU(~a)`, `KU(~b)` and `KU('c')`, as Tamarin's flattened union after its
substitution.

**The splits end.**  A split adds no term that is not a proper part of the term it splits, as
recorded or after the definitions, and it is taken only when one of the parts it adds has no
logged `KU` before the slot.  After it, every part it adds has one.  So a logged `KU` of a
transparent application is split once, and a logged `KU` of a union at most once per part of
its resolved pattern: each further split needs a part that became an element since the last.
The `KU` a split logs are of smaller terms, so the splits of the splits end too, and between two
steps that cost fuel a path takes finitely many of them. -/

/-- `p` is an application of a head, with its arity, the criteria's data `D` names
(`CriteriaData.transparent`), at which the registry's normalizer is argument-wise (the checker's
gate, `checkKuImplicitReduction`). -/
def transparentApp (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    Sig.GTermPattern → Bool
  | .func f as =>
      D.transparent.any (fun p => p.1 == f && p.2 == as.length) &&
        registry.theory.argwise f
  | _ => false

/-- `p` is an application to two arguments of a union symbol the criteria's data `D` names
(`CriteriaData.unions`; the checker's gate, `checkKuUnionReduction`). -/
def unionApp (D : CriteriaData Sig) : Sig.GTermPattern → Bool
  | .func f as => D.unions.contains f && as.length == 2
  | _ => false

/-- **The product split the criteria take at `p`**, read off the context `ctx`: the atoms of `p`
that survive in every instance, where `p` is a product or an inverse in a group the data names
(`CriteriaData.splitGroups`) and the carrier records groups (`splitPatternAtoms`, the checker's
reading); none otherwise, and then the `KU` of `p` is left to the rules. -/
def groupSplitAtoms (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) : List Sig.GTermPattern :=
  if registry.theory.groups.isEmpty then [] else
  match D.splitGroups.find? (groupHeadedP · p) with
  | some G => splitPatternAtoms registry G ctx p
  | none => []

/-- The split of a product or an inverse has atoms at `p`, read after the context's
definitions. -/
def groupSplits (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) : Bool :=
  if D.splitGroups.isEmpty then false else
  let defs := ctxDefs registry.theory ctx
  !(groupSplitAtoms registry D ctx (resolveN defs (defs.length + 1) p)).isEmpty

/-- The criteria split the logged `KU p`: `p` is a transparent application (`transparentApp`) or
a union (`unionApp`) after the context's definitions, or a product or an inverse whose split has
atoms (`groupSplitAtoms`).  They keep the head of an application, so
they are read only for a metavariable, and only for one that an equation of the context
mentions: no other has a definition. -/
def splitsKU (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) : Bool :=
  let ctx := readCtx ctx
  match p with
  | .metaVar m =>
      !(D.transparent.isEmpty && D.unions.isEmpty) &&
        ((eqTermList ctx).any fun (a, b) => a.metas.contains m || b.metas.contains m) &&
        let defs := ctxDefs registry.theory ctx
        let r := resolveN defs (defs.length + 1) p
        transparentApp registry D r || unionApp D r || groupSplits registry D ctx r
  | p => transparentApp registry D p || unionApp D p || groupSplits registry D ctx p

/-- The logged `KU t` at `#j` is split: the `KU` of each of its arguments is logged, under a
pattern that resolves to what the argument resolves to, at a slot the context orders before
`#j`. -/
def splitDone (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) (t : Sig.GTermPattern)
    (j : TimeMetaId) : Bool :=
  match t with
  | .func _ as => as.all fun a => kuLoggedBefore ctx logged (res a) j
  | _ => true

/-- **The terms whose `KU` the split of the logged `KU` of the union `u` adds** in the context
`ctx` (`checkKuUnionReduction`): the parts under its nested unions that denote an element in
`ctx` (`unionPatternParts`, `elementPattern`). -/
def unionElementParts (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    Sig.GTermPattern → List Sig.GTermPattern
  | .func f as => (unionPatternParts f (.func f as)).filter (elementPattern registry f ctx)
  | _ => []

/-- **The pattern under which a logged `KU` of a union is split**, recorded as `t` and resolving
to `r`: `t` when it is an application with as many element parts as `r` has (the move the search
made before it read the definitions), and `r` otherwise, which has those of `t` and the ones the
definitions bring out: a union or a sorted variable in a variable's place. -/
def unionSplitPattern (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (t r : Sig.GTermPattern) :
    Sig.GTermPattern :=
  match t with
  | .func _ _ =>
      if (unionElementParts registry ctx t).length < (unionElementParts registry ctx r).length
      then r else t
  | _ => r

/-- The logged `KU` of the union `u` at `#j` is split: the `KU` of each of its element parts is
logged, under a pattern that resolves to what the part resolves to, at a slot the context orders
before `#j`. -/
def unionSplitDone (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (res : Sig.GTermPattern → Sig.GTermPattern)
    (ctx : Ctx Sig) (logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId))
    (u : Sig.GTermPattern) (j : TimeMetaId) : Bool :=
  (unionElementParts registry ctx u).all fun a => kuLoggedBefore ctx logged (res a) j

/-! ## Merging repeated knowledge

Over non-redundant traces, a model's criteria may make the attacker derive each `KU` and each
`KD` fact once (Tamarin's normal-form conditions N5↑ and N5↓), which the checker uses to merge two
slots logging one `KU` (`Reduction.kuUnique`) or recording one conclusion `KD`
(`Reduction.kdUnique`).  As Tamarin's simplifier does (`enforceNodeUniqueness`,
`Theory/Constraint/Solver/Simplify.hs`), the search merges them as soon as both are there, before
any other move: a younger slot is merged into the oldest of its kind, as Tamarin keeps the first
node of the ones it merges.  A logged `KU` merged into an older one is then solved by it: it gets
no origin of its own, and is not split again.

The terms are compared after the context's definitions, read in normal form (`Resolved`,
`Resolved.norm`): two loggings of `KU(?x)` and of `KU(h(?y))` are of one term once the context has
`?x = h(?y)`, and are merged then; so are `KD(('g'^~a)^~b)` and `KD('g'^(~a·~b))`. -/

/-- The logged `KU t` at `#s` is merged into an older logging of it: the criteria merge logged
`KU`, and the context has `KU` of `t`, as recorded or after its definitions, logged at an older
slot `#i` with `#i = #s` (`kuUnique`). -/
@[nospecialize] def kuMergedAway (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId) : Bool :=
  let ctx := readCtx ctx
  D.kuUnique &&
    -- the terms logged at the older slots the context identifies with `#s`
    let older := (observedList ctx).filterMap fun (A, i) => match A with
      | .KU t' => if i.val < s.val && ctx.contains (Constraint.eqIdx i s) then some t' else none
      | _ => none
    !older.isEmpty && (older.contains t ||
      let defs := ctxDefs registry.theory ctx
      older.any fun t' => resolveNorm registry.theory defs t' == resolveNorm registry.theory defs t)

/-- The pairs of slots of `slots` to merge: every slot with an older one of the same term, merged
into the oldest of them, unless the context already has their equality.  Each slot comes with the
term its pattern resolves to, by which the slots are compared, and with the pattern as recorded;
a pair comes with the pattern recorded at its older slot. -/
def mergePairs (ctx : Ctx Sig)
    (slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) :
    List (Sig.GTermPattern × TimeMetaId × TimeMetaId) :=
  slots.filterMap fun (r, _, j) =>
    let older := (slots.filter fun (r', _, i) => r' == r && decide (i.val < j.val)).map (·.2)
    match older.foldl (fun m (t, i) => match m with
        | some (u, k) => if i.val < k.val then some (t, i) else some (u, k)
        | none => some (t, i)) none with
    | some (t, i) => if ctx.contains (Constraint.eqIdx i j) then none else some (t, i, j)
    | none => none

/-- **The conclusions `KD` of the context's nodes**, whatever their rules, each with what it
resolves to under `v`, its pattern and its slot, in the context's order. -/
def concludedKD (v : Resolved Sig) (ctx : Ctx Sig) :
    List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId) :=
  ctx.flatMap fun c => match c with
    | .node s n => n.conclusions.filterMap fun F => match F with
      | .KD t => some (v.norm (v.res t), t, s)
      | _ => none
    | _ => []

/-- **The merge moves**: `kuUnique t i j` for every logged `KU` at `#j` with an older logging
`#i` of the same term after the context's definitions, `#i` the oldest and `t` the pattern
recorded there, not merged yet; and `kdUnique t i j` likewise for the conclusions `KD` of the
nodes, whatever their rule (`concludedKD`); each when the criteria's evidence enables it.  It is
given the context itself: it reads the expansion (`readCtx`), and the nodes. -/
def mergeMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let whole := ctx
  let ctx := readCtx ctx
  let ku := if D.kuUnique then
      (mergePairs ctx v.loggedN).map fun (t, i, j) => Reduction.kuUnique t i j
    else []
  let kd := if D.kdUnique then
      (mergePairs ctx (concludedKD v whole)).map fun (t, i, j) => Reduction.kdUnique t i j
    else []
  ku ++ kd

/-- **The eager splitting moves**: `kuImplicit` on every logged `KU` the criteria split and that
is not split yet (a union: on the elements it has in this context), nor merged into an older
one.  A logged `KU`
is split under its pattern as recorded when that is an application, and under what the context's
definitions resolve it to otherwise; a union also under the resolved pattern when that has more
elements (`unionSplitPattern`). -/
def eagerSplitMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if D.transparent.isEmpty && D.unions.isEmpty then [] else
  v.logged.filterMap fun (r, t, j) =>
    let u := match t with
      | .func _ _ => t
      | _ => r
    if transparentApp registry D r then
      if !splitDone v.res ctx v.logged u j && !kuMergedAway registry D ctx t j then
        some (.kuImplicit u j)
      else none
    else if unionApp D r then
      let u := unionSplitPattern registry ctx t r
      if !unionSplitDone registry v.res ctx v.logged u j && !kuMergedAway registry D ctx t j then
        some (.kuImplicit u j)
      else none
    else none

/-- **The eager splits of products and inverses**: `kuImplicit` on every logged `KU` of a product
or an inverse, read after the context's definitions, whose split has atoms (`groupSplitAtoms`)
of which one has no `KU` logged before it, and that is not merged into an older one.  Tamarin's
`insertAction` at a product and at an inverse. -/
def eagerGroupSplitMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if D.splitGroups.isEmpty || registry.theory.groups.isEmpty then [] else
  v.logged.filterMap fun (r, t, j) =>
    let atoms := groupSplitAtoms registry D ctx r
    if !atoms.isEmpty && !atoms.all (fun a => kuLoggedBefore ctx v.logged (v.res a) j) &&
        !kuMergedAway registry D ctx t j then
      some (.kuImplicit r j)
    else none

/-- **The `KD` the ordering moves read**, each with what it resolves to under `v` read in normal
form (`Resolved.norm`), its pattern, its slot, and whether it is in a state (a premise of a node)
or a conclusion of a node, whatever its rule, in the context's order. -/
def kdRecords (v : Resolved Sig) (ctx : Ctx Sig) :
    List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId × Bool) :=
  let kd := fun (inState : Bool) (F : GFactPattern Sig) (i : TimeMetaId) => match F with
    | .KD t => some (v.norm (v.res t), t, i, inState)
    | _ => none
  ctx.flatMap fun c => match c with
    | .node i n => n.premises.filterMap (kd true · i) ++ n.conclusions.filterMap (kd false · i)
    | _ => []

/-- **The ordering moves** (deconstruction before construction): `kdBeforeKu t i j` for every
logged `KU` at `#j` and every `KD` of the same term after the context's definitions that the
context has in a state, or as a conclusion of a node, at another slot `#i`, when the criteria's
evidence enables it, unless the context already has what the move adds.

* For a `KD` in a state, the term is an application the evidence says is no transparent one
  (`nonTransparentHead`).  The step at `#j` is then a `coerce`, as on Tamarin's normal
  dependency graphs (N6), where a node concluding `KD m` comes before the node with the action
  `KU m`, which is a `coerce`: the case puts the `coerce` at `#j`, whose premise is the `KD` in
  the state there.
* For a `KD` that a step concludes, the term is any: a message variable too, for which the move
  adds the order of the two steps and nothing else.  Tamarin orders every node with a `KD m`
  conclusion before the node with the action `KU m`, whatever `m` is (`exploitUniqueMsgOrder`),
  and that is how it closes a chain that reaches a message the attacker knew before: the order
  has a cycle.  Where the registry's evidence says that only `irecv` and the deconstruction
  rules conclude `KD`, only a step that the chain reductions add has such a conclusion
  (`stepRecord`).

The move is proposed at a slot whose step is known too, as Tamarin orders every `KD` conclusion
before every `KU` action of one message: a step there that is no `coerce` closes the branch, with
two rules at one slot, and a `coerce` gets the ordering.  `t` is the pattern as recorded where
the context has the `KU` and the `KD` under it, and what the definitions resolve it to
otherwise.

**The checker reads the facts as recorded first** (`checkKdBeforeKuReduction`): a `KU u` at `#j`
and a `KD u` in the state at `#i`, both under the move's pattern `u`, a term of a `coerce`, give
it the `coerce` at `#j`, before it looks for a conclusion `KD` at `#i` after the definitions.
Where the move means the order after a conclusion that a node at `#i` has under another pattern
only, it is proposed under that pattern (`misread`), so that the
checker adds the order (for a term of no `coerce` it adds the order under either pattern); and
for a term of a `coerce`, only where the step at `#j` is a `coerce` already, since otherwise the
`coerce` is what the move adds.  It is given the context itself: it reads the expansion
(`readCtx`), and the nodes, which say where a `coerce` is. -/
def kdBeforeKuMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (v : Resolved Sig := .of registry ctx) : List (Reduction Sig) :=
  let whole := ctx
  let ctx := readCtx ctx
  if !D.kdBeforeKu then [] else
  let kds := kdRecords v whole
  if kds.isEmpty then [] else
  -- those a step concludes: the ordering is for every term there
  let concluded := kds.filter fun (_, _, _, inState) => !inState
  -- the checker, under the pattern `u`, would read a `KD` in the state at `#i` where a node at `#i`
  -- has the conclusion under another pattern only
  let misread := fun (u : Sig.GTermPattern) (i j : TimeMetaId) =>
    ctx.contains (Constraint.observed (.KU u) j) && !whole.hasConclusion (.KD u) i &&
      whole.hasPremise (.KD u) i
  v.logged.flatMap fun (r, t, j) =>
    -- the `KD` and the `KU` are compared in normal form (`Resolved.norm`); the move is proposed
    -- under a pattern the checker reads the `KU` under as the context logs it
    let rN := v.norm r
    if !nonTransparentHead registry D.transparent r then
      concluded.filterMap fun (r', t', i, _) =>
        if r' != rN || i == j || ctx.contains (Constraint.ltIdx i j) then none
        else if misread r i j then
          if v.res t' == r then some (.kdBeforeKu t' i j) else none
        else some (.kdBeforeKu r i j)
    else
    let coerced := (nodesAt whole j).any (·.rule == AttackerRules.coerce Sig)
    kds.filterMap fun (r', t', i, inState) =>
      if r' != rN || i == j then none else
      -- what the move adds is there: the `coerce`, with its `KD` in the state at `#j`, or the order
      let done := coerced &&
        (if inState then kds.any fun (r'', _, i', st) => st && i' == j && r'' == rN
          else ctx.contains (Constraint.ltIdx i j))
      if done then none
      else
        let u := if t' == t && nonTransparentHead registry D.transparent t then t else r
        if !inState && coerced && misread u i j then
          if v.res t' == r then some (.kdBeforeKu t' i j) else none
        else some (.kdBeforeKu u i j)

/-- The logged `KU t` at `#s` is solved without an origin of its own: the criteria split `t`, or
merge the logging into an older one. -/
def kuSettled (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId) : Bool :=
  let ctx := readCtx ctx
  splitsKU registry D ctx t || kuMergedAway registry D ctx t s

/-- **The eager moves over non-redundant traces**, in the order the search tries them: the
merges, the orderings, then the eager splits.  They read the context's `KU` after its definitions, which are computed once for all of
them; with the data of no criteria there is none. -/
def eagerMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let whole := ctx
  let ctx := readCtx ctx
  if !D.kuUnique && !D.kdUnique && !D.kdBeforeKu && D.transparent.isEmpty && D.unions.isEmpty
  then [] else
  let v := Resolved.of registry ctx
  mergeMoves registry D whole v ++ kdBeforeKuMoves registry D whole v ++
    eagerSplitMoves registry D ctx v ++ eagerGroupSplitMoves registry D ctx v

/-! ## The data a move supplies

A reduction reads most of its patterns off the context.  What a plan supplies of its own, and
what then enters a case, are the bindings of an instance (`instantiate`), the term an equation
of a group is solved for (`solveFor`), the operation and the term of a change of variables in a
group (`changeVar`), the two sides of the root of an equation in a group (`root`), and the two
sides of a split by the variants of an equation (`variants`), which need not be the context's
where the two are one: an application split where it stands.  The completeness statements follow
only the reductions whose data pass
the shape tests of the scope (`ShapeTest.scope`, in `Search.Reached`): no destructor, every symbol
at its arity and no public name with a prime, so that a context that passes them keeps passing
(`Search.Invariant.shape`).  The search proposes no data with a destructor or with an application
off its arity (`acceptedMoves`), and none with a name with a prime where the context has none
(`Search.SearchNamesUnprimed`).  A reduction whose data fail a test is checked, and sound, all
the same: only outside those statements. -/

/-- **The data the reduction supplies pass the test** (`ShapeTest`): the bindings of an instance,
the term an equation is solved for, which the case defines a metavariable by, the binary
application of a change of variables, which the case defines a metavariable by, the two sides of
a root, which the case equates, and the two sides of a split by the variants of an equation, whose
case equates the arguments of the one and the variant's result with the other.  Every other
reduction adds only patterns it reads off the context, the registry's rules, the carrier's tables
of variants (whose cases `variants`, `defVariants` and `sortVariants` instantiate at new
metavariables and at the context's patterns), its graph sources, and new names, and passes. -/
def _root_.Tamalean.Engine.Refutation.Reduction.dataPasses (P : ShapeTest Sig) :
    Reduction Sig → Bool
  | .instantiate _ σ _ => σ.all fun b => b.2.passes P
  | .solveFor _ _ _ t => t.passes P
  | .changeVar _ f s => P.app f 2 && s.passes P
  | .root _ _ a b _ | .cancel _ _ _ a b => a.passes P && b.passes P
  | .variants l r => l.passes P && r.passes P
  | _ => true

/-- **The data the reduction supplies pass the two tests of the search** (`acceptedMoves`), each
on its own: they apply no destructor (`ShapeTest.noDestructor`) and every application in them is
at its symbol's arity (`ShapeTest.wellFormed`).  The generators that supply data of their own
skip any other (`saturationMove?`, `groupSolveMove?`, and the splits by
variants: `variantEquationMoves`, `kuSplit?`). -/
def _root_.Tamalean.Engine.Refutation.Reduction.dataChecked (r : Reduction Sig) : Bool :=
  r.dataPasses .noDestructor && r.dataPasses .wellFormed

mutual
/-- **The data of every reduction of the plan pass the test** (`Reduction.dataPasses`). -/
def _root_.Tamalean.Engine.Refutation.Plan.dataPasses (P : ShapeTest Sig) : Plan Sig → Bool
  | .close _ => true
  | .reduce r ps => r.dataPasses P && Plan.dataPassesList P ps
/-- `Plan.dataPasses` of every plan of the list. -/
def _root_.Tamalean.Engine.Refutation.Plan.dataPassesList (P : ShapeTest Sig) :
    List (Plan Sig) → Bool
  | [] => true
  | p :: ps => p.dataPasses P && Plan.dataPassesList P ps
end

/-! ## Move families

Pure enumeration: every proposed tuple is read off the context or the
registry; validity is always `checkReduction`'s to decide. -/

/-- **The formulas whose opening the search takes with progress wherever the leaf has not opened
them**: a conjunction, a disjunction, and an existential of a time point whose body is a
conjunction of atoms one of which mentions the bound slot (`∃#i. A@#i`, or `∃#j. B@#j ∧ #j < #i`):
the opening's case adds the parts the leaf lacks, or an atom at a new slot.  Of the others, an
existential of a message and an existential of a time point over another body are opened by a
substitution the checker asks to be capture-free, and their instance can be one the context has,
where the bound variable does not occur in the body. -/
def opensWithProgress : NNFFormula Sig → Bool
  | .and _ _ | .or _ _ => true
  | .exT i body =>
      match conjSignedAtoms body with
      | some atoms => atoms.any fun sa => (NNFFormula.atom sa.1 sa.2).timeMetas.contains i
      | none => false
  | _ => false

/-- The formula move on the context formula `phi`: `decomposeFormula` on ∧/∨,
`openExistsAction` on `∃#i. A@#i`, `openExistsFormula` on other time existentials,
`openExistsMsg` on message existentials.  `some none` when `phi` is such a formula and solved
(opened on this path, and opened as the check reads it); `none` when it is none of them (an atom,
a universal).  A formula is solved only where the context has opened it too, as the solved check
reads it (`openedIn`): a conjunction or a disjunction whose parts a reduction rewrote is opened
again; an existential the context records as opened (`Constraint.solved`) is not, whatever
became of its instance, as Tamarin never opens a solved existential again. -/
def formulaMove? (T : GTheory Sig) (ctx : Ctx Sig) (memo : Memo Sig) (phi : NNFFormula Sig) :
    Option (Option (Reduction Sig)) :=
  let ctx := readCtx ctx
  let solved := memo.opened.contains phi &&
    openedIn T ctx (ctx.flatMap Constraint.timeMetas).eraseDups phi
  let move := fun (r : Reduction Sig) => some (if solved then none else some r)
  match phi with
  | .and _ _ | .or _ _ => move (.decomposeFormula phi)
  | .exT bound (.atom true (.action _ bodySlot)) =>
      if bodySlot = bound then
        move (.openExistsAction phi)
      else move (.openExistsFormula phi)
  | .exT _ _ => move (.openExistsFormula phi)
  | .exM _ _ _ => move (.openExistsMsg phi)
  | _ => none

/-- `formulaMove?` on the expansion `ctx`, with its time metavariables `slots`, read once by the
caller for every formula (`formulaMoves_eq`). -/
def formulaMoveWith (T : GTheory Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (slots : Thunk (List TimeMetaId)) (phi : NNFFormula Sig) : Option (Option (Reduction Sig)) :=
  let solved := memo.opened.contains phi && openedIn T ctx slots.get phi
  let move := fun (r : Reduction Sig) => some (if solved then none else some r)
  match phi with
  | .and _ _ | .or _ _ => move (.decomposeFormula phi)
  | .exT bound (.atom true (.action _ bodySlot)) =>
      if bodySlot = bound then
        move (.openExistsAction phi)
      else move (.openExistsFormula phi)
  | .exT _ _ => move (.openExistsFormula phi)
  | .exM _ _ _ => move (.openExistsMsg phi)
  | _ => none

/-- `formulaMove?` on every formula of the context, in context order. -/
def formulaMoves (T : GTheory Sig) (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  -- the expansion and its time metavariables, read once for every formula (`formulaMoves_eq`)
  let rc := readCtx ctx
  let slots : Thunk (List TimeMetaId) := Thunk.mk fun _ => (rc.flatMap Constraint.timeMetas).eraseDups
  (formulaList ctx).filterMap fun phi => (formulaMoveWith T rc memo slots phi).join

/-- **`formulaMoves`, each formula by `formulaMove?`**: what the completeness proofs read. -/
theorem formulaMoves_eq (T : GTheory Sig) (ctx : Ctx Sig) (memo : Memo Sig) :
    formulaMoves T ctx memo =
      (formulaList (readCtx ctx)).filterMap fun phi => (formulaMove? T (readCtx ctx) memo phi).join :=
  rfl

/-- **A formula move Tamarin takes where it inserts the formula** (`insertFormula`,
`Theory/Constraint/Solver/Reduction.hs`): the split of a conjunction and the opening of an
existential.  A disjunction stays a goal. -/
def _root_.Tamalean.Engine.Refutation.Reduction.insertsFormula : Reduction Sig → Bool
  | .decomposeFormula (.and _ _) | .openExistsAction _ | .openExistsFormula _
  | .openExistsMsg _ => true
  | _ => false

/-- **The formula moves the simplification takes** (`Reduction.insertsFormula`), in context
order. -/
def formulaInsertMoves (T : GTheory Sig) (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  (formulaMoves T ctx memo).filter (·.insertsFormula)

/-- **A `⊥` of the context, closed**: its instance with no binding (`instantiate ⊥ [] []`), whose
one disjunct the context refutes, so that the checker gives it no case.  Tamarin's solver closes
such a system by the contradiction `FormulasFalse` (`Theory/Constraint/Solver/Contradictions.hs`);
no closer reads `⊥` here.  The negation `∃a #i. A(a) @ #i ∧ ⊥` of `All a #i. A(a) @ #i ==> T`
puts one into the context once its conjunction is split. -/
def falsumMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  if ctx.contains (.formula .ff) then [.instantiate .ff [] []] else []

/-! ## Instantiating guarded universals before any other move

Tamarin instantiates every guarded universal of the constraint system whose guard matches, in
its simplifier, before it picks the next goal: `insertImpliedFormulas`
(`Theory/Constraint/Solver/Simplify.hs`, the rule `S_∀`) runs over the system's formulas and its
reuse lemmas alike, at every step of every proof.  The search does the same with every guarded
universal of the context — the negated goal's own, the seeded lemmas', and the ones instances
leave — whether or not a lemma is seeded: at every node, before any other move, it applies the
first new, useful instance (`saturationMove?`), matching the whole guard at once
against the context's observations — also after substituting the context's definitions — and
then its equations, whatever their order (`matchEqGuards`).  An `In t` premise
has its sending step already, with its `K t` and its `KU t` logged (`withExploit`).  Under a
carrier with AC or rewrite equations, an observation is also matched modulo the theory, as
Tamarin matches modulo AC on normal forms (`matchActModE`), when it does not match syntactically
or its syntactic match leads nowhere; an instance is taken once, also when another matcher finds
it at bindings equal modulo the theory.  Instances whose matched slots all come from earlier
instances are bounded per path (`reuseChainBound`), so a lemma that feeds itself cannot stall the
search. -/

/-- A guarded universal `∀x̄ ∀#ī. ¬G₁@#i₁ ∨ … ∨ ¬Gₖ@#iₖ ∨ ¬E₁ ∨ … ∨ ¬Eₘ ∨ ψ`: its binders, its
action guards (the negated actions at bound slots), and its equation guards (the negated
message and time equalities `Eⱼ`, in order).  These are Tamarin's guards (`formulaToGuarded` in
`Theory/Constraint/System/Guarded.hs`): the actions and equalities among the conjuncts of a
universal's antecedent, or of the body of the existential whose negation it is. -/
structure Guarded (Sig : GProtocolSignature) where
  xs : List TermMetaId
  is : List TimeMetaId
  guards : List (GActionPattern Sig × TimeMetaId)
  eqs : List (FormulaAtom Sig) := []

/-- The binders `ugM`/`ugT` still unguarded once the equation guards are read, in order, after
the actions: an equation `s = t` one side of which mentions no unguarded binder guards the
binders of its other side; a time equality guards its other slot (`remainingUnguarded`, which
is Tamarin's). -/
def unguardedAfterEqs (ugM : List TermMetaId) (ugT : List TimeMetaId)
    (eqs : List (FormulaAtom Sig)) : List TermMetaId × List TimeMetaId :=
  (remainingUnguarded ugM (eqs.filterMap fun e => match e with
      | .mEq s t => some (s.metas, t.metas)
      | _ => none),
    remainingUnguarded ugT (eqs.filterMap fun e => match e with
      | .tEq i j => some ([i], [j])
      | _ => none))

/-- The negated equality a disjunct is, as an atom. -/
def negEqAtom? : NNFFormula Sig → Option (FormulaAtom Sig)
  | .atom false (.mEq s t) => some (.mEq s t)
  | .atom false (.tEq i j) => some (.tEq i j)
  | _ => none

/-- The equalities of `eqs`, in order, that guard a binder still unguarded (`ugM`/`ugT`) when
they are read, with the binders unguarded after them. -/
def bindingEqs (ugM : List TermMetaId) (ugT : List TimeMetaId) :
    List (FormulaAtom Sig) → List (FormulaAtom Sig) × List TermMetaId × List TimeMetaId
  | [] => ([], ugM, ugT)
  | e :: es =>
      let (ugM', ugT') := unguardedAfterEqs ugM ugT [e]
      if ugM'.length < ugM.length || ugT'.length < ugT.length then
        let (gs, ugM'', ugT'') := bindingEqs ugM' ugT' es
        (e :: gs, ugM'', ugT'')
      else bindingEqs ugM ugT es

/-- The guarded universal a context formula is, if it is one: it has a binder, and every binder
occurs in an action guard or is fixed by an equation guard (Tamarin's guardedness), so a match
of the actions and then of the equations fixes all of them.

Every negated action at a bound slot among the body's disjuncts is a guard.  An equality is one
when it is on the antecedent's side, the left of the body's disjunction (`TraceFormula.toNNF`
turns `A ⇒ C` into `¬A ∨ C`), or elsewhere among the disjuncts when it fixes a binder the
guards before it leave unguarded.  Negation normal form cannot tell `A ⇒ ¬E` from `¬(A ∧ E)`,
which Tamarin guards differently: the first by `A` alone, with `¬E` a consequence, the second by
`A` and `E`, as it guards every negated existential (a negated goal's, or one in a lemma's
consequence) by all the actions and equalities of its body.  An equality that fixes a binder has
only the second reading, since without it the first is unguarded, and it is a guard; any other
is a consequence and stays a disjunct of the instance, which is sound in either reading. -/
def guardedOf (φ : NNFFormula Sig) : Option (Guarded Sig) :=
  let (xs, is, body) := φ.peelAll
  if xs.isEmpty && is.isEmpty then none else
  let guards := body.disjuncts.filterMap fun d => match d with
    | .atom false (.action G i) => if is.contains i then some (G, i) else none
    | _ => none
  let (ante, rest) := match body with
    | .or l r => (l.disjuncts, r.disjuncts)
    | d => ([d], [])
  let ugM := xs.filter fun x => !guards.any fun (G, _) => G.metas.contains x
  let ugT := is.filter fun i => !guards.any fun (_, j) => j == i
  let anteEqs := ante.filterMap negEqAtom?
  let (ugM, ugT) := unguardedAfterEqs ugM ugT anteEqs
  let (restEqs, ugM, ugT) := bindingEqs ugM ugT (rest.filterMap negEqAtom?)
  let eqs := anteEqs ++ restEqs
  if guards.isEmpty && eqs.isEmpty then none
  else if ugM.isEmpty && ugT.isEmpty then some ⟨xs, is, guards, eqs⟩ else none

/-! ### The binders renamed apart

The saturation matches a guard modulo the theory with the guard's unbound binders as the
pattern's variables, after substituting the bindings so far and the leaf's definitions into it
(`matchActModE`, `matchEqGuard`).  A binder named like a variable of the leaf would then be read
as that variable.  So the saturation renames the binders apart first, to names above every name
of the leaf and of the universal, and renames the bindings back, as Tamarin opens a guarded
formula at fresh variables that avoid the formula's own (`openGuarded` in
`Theory/Constraint/System/Guarded.hs`, called by `impliedFormulas` in
`Theory/Constraint/System.hs`), its bound variables being de Bruijn indices (`BVar` in
`Term/LTerm.hs`), never names of free variables. -/

/-- **The new name of a binder**: a binder `x` of `xs` is renamed to `x + k`; every other variable
keeps its name. -/
def Guarded.apartName (xs : List TermMetaId) (k : Nat) (m : TermMetaId) : TermMetaId :=
  if xs.contains m then ⟨m.val + k⟩ else m

/-- **The guarded universal with its binders renamed to `x + k`** (`Guarded.apartName`), in its
guards and equation guards too. -/
def Guarded.apart (k : Nat) (g : Guarded Sig) : Guarded Sig :=
  let r : TermMetaId → Sig.GTermPattern := fun m => .metaVar (Guarded.apartName g.xs k m)
  { xs := g.xs.map fun x => ⟨x.val + k⟩
    is := g.is
    guards := g.guards.map fun (G, i) => (G.subst r, i)
    eqs := g.eqs.map (·.subst r id) }

/-- **Where the saturation renames a universal's binders to**: above the supply `next` of the
leaf, which bounds every variable of the leaf, and above every variable of the universal `φ`. -/
def apartBase (next : Supply) (φ : NNFFormula Sig) : Nat :=
  max next.term (metaCeil φ.termMetas)

/-- **The guarded universal as the saturation matches it**: renamed apart from `k` up
(`Guarded.apart`) where the carrier is matched modulo the theory (`modE`).  A syntactic match
reads every variable of the observation as a constant, so it needs no renaming. -/
def Guarded.toMatch (modE : Bool) (k : Nat) (g : Guarded Sig) : Guarded Sig :=
  if modE then g.apart k else g

/-- **The bindings of an instance**, from the bindings `σ` of a match of `g.toMatch modE k`, whose
binders are `xs`: those of the binders, each renamed back to the binder of the universal. -/
def bindingsBack (modE : Bool) (k : Nat) (xs : List TermMetaId) (σ : Bindings Sig) :
    Bindings Sig :=
  let σ := σ.filter fun b => xs.contains b.1
  if modE then σ.map fun b => (⟨b.1.val - k⟩, b.2) else σ

/-- What a guard can match: every observed action, also after substituting the context's
definitions.  (A node's `KU` premise is logged with the node, and the sending step of an `In`
premise, with its `K t` and its `KU t`, comes with the premise's node, `withExploit`.)  The flag
marks the entries to match modulo the theory: one per observation, the one with the definitions
substituted. -/
def reuseObs (ctx : Ctx Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    List (GActionPattern Sig × TimeMetaId × Bool) :=
  let ctx := readCtx ctx
  let obs := observedList ctx
  obs.flatMap fun (A, s) =>
    let A' := resolveAct defs n A
    if A' = A then [(A, s, true)] else [(A, s, false), (A', s, true)]

/-- The first match of the guards `gs`, extending `σ`/`ρ`, that `p` accepts.  An observation is
matched syntactically, and, when that leads to no match of the whole guard and the observation has a normal form (computed
at first use), by `modE` against its normal form, skipping the matchers that `same` equates with
the syntactic one already tried. -/
def findGuardMatch {α : Type}
    (obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig))))
    (modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig))
    (same : Bindings Sig → Bindings Sig → Bool)
    (p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α) :
    List (GActionPattern Sig × TimeMetaId) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      Option α
  | [], σ, ρ => p σ ρ
  | (G, i) :: gs, σ, ρ =>
      obs.findSome? fun (A, s, An) =>
        if !G.sameHead A || !(ρ.all fun b => b.1 != i || b.2 == s) then none else
        let next := fun σ' =>
          findGuardMatch obs modE same p gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ)
        let syn := matchActionPat G A σ
        match syn.bind next with
        | some r => some r
        | none => An.bind fun An =>
            ((modE G An.get σ).filter fun σ' => !(syn.any (same · σ'))).findSome? next

/-- **The matcher at one equation guard** `e`: every extension of the bindings `σ`/`ρ` to it, or
`none` where it cannot read the guard yet, both of its sides having a binder still unbound.  Once
one side of `s = t` has no unbound binder, the other side is matched against its value, as
Tamarin's `impliedFormulas` (`Theory/Constraint/System.hs`) extends a match (`candidateSubsts`):
syntactically, as it stands or with the context's definitions substituted, and, under a carrier
matched modulo the theory (`modE`), modulo AC on normal forms (`matchModAC`, as the action guards
are matched by `matchActModE`), skipping the matchers that equal a syntactic one modulo the
theory.  Once one side of `#i = #j` is fixed, the other is bound to the same slot.  A guard both
sides of which are fixed is left to the checker, which drops the negated guard only when the
context proves the equation (`refutedIn`).  The matchers are enumerated in order, so the caller
backtracks over them; like the action guards' matching modulo the theory, this one can miss
matchers (`matchModAC`, with `capped` as there), and it never admits one that the checker would
not accept. -/
def matchEqGuard (T : GTheory Sig) (acs : Thunk (List Sig.FunSym)) (modE : Bool)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (xs : List TermMetaId) (is : List TimeMetaId) (capped : Bool) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) :
    FormulaAtom Sig → Option (List (Bindings Sig × List (TimeMetaId × TimeMetaId)))
  | .mEq s t =>
      let unfixed := fun (p : Sig.GTermPattern) =>
        p.metas.any fun y => xs.contains y && (σ.lookup y).isNone
      if !unfixed s && !unfixed t then some [(σ, ρ)]
      else if unfixed s && unfixed t then none
      else
        let (pat, fixed) := if unfixed s then (s, t) else (t, s)
        let q := fixed.subst σ.toSubst
        let syn := ((matchTermPat pat q σ).toList
          ++ (matchTermPat pat (resolveN defs n q) σ).toList).eraseDups
        let viaE : List (Bindings Sig) :=
          if !modE then [] else
          let vars := xs.filter fun x => (σ.lookup x).isNone
          let p := normPat T (resolveN defs n (pat.subst σ.toSubst))
          (matchModAC acs.get vars (fun p q => decide (p = q) || openEq T p q) capped (patSize p)
            p (normPat T (resolveN defs n q)) σ).filter fun σ' =>
              !syn.any (sameBindingsModE T defs n · σ')
        some ((syn ++ viaE).map (·, ρ))
  | .tEq i j =>
      let fixed := fun (k : TimeMetaId) => !is.contains k || ρ.any (·.1 == k)
      if fixed i && fixed j then some [(σ, ρ)]
      else if fixed i then some [(σ, (j, lookupSlot ρ i) :: ρ)]
      else if fixed j then some [(σ, (i, lookupSlot ρ j) :: ρ)]
      else none
  | _ => some [(σ, ρ)]

/-- **One pass of the matcher over the equation guards `es`**, in order: every extension of the
bindings `σ`/`ρ` to the guards it can read when it reaches them (`matchEqGuard`), each with the
guards it cannot read yet, in order. -/
def matchEqGuardsPass (T : GTheory Sig) (acs : Thunk (List Sig.FunSym)) (modE : Bool)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (xs : List TermMetaId) (is : List TimeMetaId) (capped : Bool) :
    List (FormulaAtom Sig) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      List (List (FormulaAtom Sig) × Bindings Sig × List (TimeMetaId × TimeMetaId))
  | [], σ, ρ => [([], σ, ρ)]
  | e :: es, σ, ρ =>
      match matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          (matchEqGuardsPass T acs modE defs n xs is capped es σ ρ).map fun r => (e :: r.1, r.2)
      | some bs =>
          bs.flatMap fun b => matchEqGuardsPass T acs modE defs n xs is capped es b.1 b.2

/-- **At most `fuel` passes of the matcher over the equation guards `es`**
(`matchEqGuardsPass`): each pass reads the guards the passes before it could not read, until it
leaves none, or until it reads none of them, where they wait on each other and there is no
match. -/
def matchEqGuardsFrom (T : GTheory Sig) (acs : Thunk (List Sig.FunSym)) (modE : Bool)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (xs : List TermMetaId) (is : List TimeMetaId) (capped : Bool) :
    Nat → List (FormulaAtom Sig) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      List (Bindings Sig × List (TimeMetaId × TimeMetaId))
  | 0, _, _, _ => []
  | fuel + 1, es, σ, ρ =>
      (matchEqGuardsPass T acs modE defs n xs is capped es σ ρ).flatMap fun r =>
        if r.1.isEmpty then [r.2]
        else if r.1.length < es.length then
          matchEqGuardsFrom T acs modE defs n xs is capped fuel r.1 r.2.1 r.2.2
        else []

/-- **Every extension of a match `σ`/`ρ` of the action guards to the equation guards `es`,
whatever their order**: the matcher passes over the guards, each pass reading, in order, the
guards the passes before it could not read (`matchEqGuardsFrom`), until every guard is read.  A
guard is read once one of its sides has no unbound binder (`matchEqGuard`), so a guard both of
whose sides wait on binders that later guards bind is read by a later pass.  Where a pass reads
no guard, the guards left wait on each other, and there is no match.  Every pass but the last
reads a guard, so `es.length + 1` passes suffice.  For a universal that `guardedOf` reads as
guarded, at values of its binders at which its guards hold, the passes bind every binder to its
value (`SolvedForm.mem_matchEqGuards_of_guardedOf`). -/
def matchEqGuards (T : GTheory Sig) (acs : Thunk (List Sig.FunSym)) (modE : Bool)
    (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (xs : List TermMetaId) (is : List TimeMetaId) (capped : Bool := true)
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    List (Bindings Sig × List (TimeMetaId × TimeMetaId)) :=
  matchEqGuardsFrom T acs modE defs n xs is capped (es.length + 1) es σ ρ

/-- A disjunct the context already makes true (the dual of `refutedIn`, for the search only):
an instance with one says nothing new.  As `refutedIn` reads an atom whose complement the context
holds, every atom the context holds is true, an ordering among them: in the step case of an
induction, the hypothesis's instance at the counterexample's step has the disjunct `¬(#i < L)`,
which the context holds once that case is split, as Tamarin's `last(#i)` is true there. -/
def validIn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .tt => true
  | .atom b a =>
      (match b, a with
        | true, .tEq i j => decide (i = j)
        | true, .mEq p q =>
            decide (p = q) || decide (resolveN defs n p = resolveN defs n q) ||
              openEq registry.theory (resolveN defs n p) (resolveN defs n q)
        | true, .tLt i j => before ctx i j
        | false, .tLt i j => decide (i = j) || before ctx j i
        | _, _ => false)
      || ctx.any fun c => match c with
        | .formula (.atom b' a') => (b' == b) && atomEquiv registry.theory defs n a a'
        | _ => false
  | _ => false

/-- **The disjuncts of an instance before the context refutes any**: the body of the universal
`φ` at the bindings `σ`/`ρ`, each disjunct as `instantiateE` writes it, and the whole as the
checker writes a formula it adds (`Constraint.toNormal`).  What Tamarin's `S_∀` reads as the implied
formula (`impliedFormulas`, `Theory/Constraint/System.hs:1129`), before its simplifier evaluates
any atom of it. -/
def instanceDisjuncts (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (φ : NNFFormula Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) : List (NNFFormula Sig) :=
  let p := φ.peelAll
  let σs := instSubst p.1 σ
  let ρs := instSlots p.2.1 ρ
  match (Constraint.formula (orList (p.2.2.disjuncts.map
      (canonTEqAll ∘ (·.substApart σs ρs))))).toNormal registry.theory with
  | .formula ψ => ψ.disjuncts
  | _ => []

/-- **The context holds what an instance says**, whose residual has the disjuncts `ds` and whose
body, before the context refutes any of its disjuncts, has the disjuncts `full`
(`instanceDisjuncts`): a formula of the context has every disjunct of the residual, and each of
its disjuncts is one of the body's.  The residual itself; or the residual an earlier context left,
which had disjuncts that this one refutes.  The formulas of the context are the record of the
instances taken: Tamarin does not insert an implied formula that its formulas or its solved
formulas have (`insertImpliedFormulas`, `Theory/Constraint/Solver/Simplify.hs:413`, the test at
422–423), and the formula it simplifies in place stays among the solved ones
(`evalFormulaAtoms`, `Simplify.hs:318`). -/
def coveredIn (rc : Ctx Sig) (ds full : List (NNFFormula Sig)) : Bool :=
  (formulaList rc).any fun χ =>
    let es := χ.disjuncts
    ds.all es.contains && es.all full.contains

/-- An instance is useful when the checker accepts it, every guard is refuted (its residual is
the universal's consequence alone), and it adds something: it closes the branch, or adds a
formula the context neither holds nor already makes true, and the context has no formula that
says what the instance says (`coveredIn`): an instance taken at an earlier context, whose residual
this context would simplify further, is not taken again; its residual is simplified where it
stands (`simplifyInPlace?`).  An action guard is refuted when its
instance is not left in the residual; an equation guard when the checker refutes its instance
(`refutedIn`, as `instantiateE` does).  An instance whose residual is a disjunction is taken
too, as Tamarin inserts every implied formula; `deferSplit` decides when it is split. -/
def usefulInstance (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (φ : NNFFormula Sig) (g : Guarded Sig) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId)) : Bool :=
  match (checkInstantiateReduction registry next ctx φ σ ρ).map caseCtxs with
  | some [] => true
  | some [c] =>
      match c.head? with
      | some (.formula ψ) =>
          let rc := readCtx ctx
          let σs := instSubst g.xs σ
          let ρs := instSlots g.is ρ
          let defs := ctxDefs registry.theory rc
          let n := defs.length + 1
          let ds := ψ.disjuncts
          !rc.contains (.formula ψ) && !ds.any (validIn registry defs n rc)
            && (g.guards.all fun (G, i) =>
              !ds.contains (.atom false (.action (G.subst σs) (ρs i))))
            && (g.eqs.all fun a =>
              refutedIn registry defs n rc ((NNFFormula.atom false a).subst σs ρs))
            && !coveredIn rc ds (instanceDisjuncts registry φ σ ρ)
      | _ => false
  | _ => false

/-- How many instances the saturation tier takes on one path whose every matched slot comes from
an earlier instance (the slot was opened from the earlier instance's existential, or it carries an
action that the earlier instance added).  The bound stops chains of universals that feed
themselves.  The search does not withhold an instance past the bound: it takes the instance in
its last tier (`goalTiers`), which it consults only where no other tier offers a move. -/
def reuseChainBound : Nat := 2

/-- Saturation steps a path takes without spending search fuel. -/
@[no_expose] def freeSaturation : Nat := 16

/-- **The saturation move**: the first new, useful instance of a guarded universal of the
context.  Every guarded universal is a candidate, as
Tamarin's `S_∀` treats all of them: the negated goal's, the seeded lemmas', and the ones
instances leave.  The search's last tier (`goalTiers`) lifts two limits: with
`chainBound := false` the instances past `reuseChainBound` are candidates too, and with
`capped := false` the matcher matches a guard modulo AC past `dealCap` too.  `next` is the supply
of `ctx`.  Where the carrier is matched modulo the theory, a universal is matched with its binders
renamed apart from every name of the leaf and of the universal (`Guarded.toMatch`), and the
bindings are renamed back (`bindingsBack`): the instance is the universal's.

The universals of `exempt` are not instantiated, but they stay in the context: whether an
instance adds something, and what its residual keeps, is read off the whole context.  The solved
check exempts the seeded lemmas so (`SolvedForm.formulaGoals`): it does not ask that they be
saturated, and it reads an instance that says only what a seeded lemma says as not new, as the
search does. -/
def saturationMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (chainBound : Bool := true) (next : Supply := Supply.ofCtx ctx) (capped : Bool := true)
    (exempt : List (NNFFormula Sig) := []) : Option (Reduction Sig) :=
  -- the context as it is read; the checker's moves are computed on the context as it is
  let rc := readCtx ctx
  let clauses := (formulaList rc).filterMap fun φ => (guardedOf φ).map (φ, ·)
  -- only observations some guard could match are worth resolving
  let heads := clauses.flatMap fun (_, g) => g.guards.map (·.1)
  let candidate := fun (A : GActionPattern Sig) => heads.any (·.sameHead A)
  -- a universal guarded by equations alone needs no observation
  let anyCandidate := clauses.any (·.2.guards.isEmpty)
    || (observedList rc).any (fun (A, _) => candidate A)
  if !anyCandidate then none else
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  -- where terms are not kept in normal form (a carrier with AC or rewrite equations), a guard is
  -- also matched modulo the theory
  let T := registry.theory
  let modE := !T.constructorStructural
  let acs : Thunk (List Sig.FunSym) := Thunk.mk fun _ => acSymbols T
  let obs := ((reuseObs rc defs n).filter fun (A, _, _) => candidate A).map
    fun (A, s, e) => (A, s,
      if modE && e then some (Thunk.mk fun _ => normActPat T (resolveAct defs n A)) else none)
  -- the universals to instantiate: those `exempt` does not name
  (clauses.filter fun (φ, _) => !exempt.contains φ).findSome? fun (φ, g) =>
        -- the universal as it is matched: modulo the theory, with its binders renamed apart from
        -- every name of the leaf and of the universal (`Guarded.toMatch`)
        let k := apartBase next φ
        let ga := g.toMatch modE k
        -- a free metavariable of a guard stands for its value under the definitions, which the
        -- observations it is matched against may carry instead of it
        let free := ((ga.guards.flatMap (fun (G, _) => G.metas)
          ++ ga.eqs.flatMap (·.toTrace.termMetas)).filter fun y => !ga.xs.contains y).eraseDups
        findGuardMatch obs (fun G An σ => matchActModE T acs.get defs n ga.xs G An σ capped)
          (sameBindingsModE T defs n) (fun σ ρ =>
          (matchEqGuards T acs modE defs n ga.xs ga.is capped ga.eqs σ ρ).findSome? fun (σ, ρ) =>
            -- the bindings of the binders, under the universal's names
            let σx := bindingsBack modE k ga.xs σ
            if chainBound && memo.chainLink ρ && reuseChainBound ≤ memo.chainCount
            then none
            -- bindings that apply a destructor, or a symbol at another arity than its own, are
            -- skipped (`Reduction.dataChecked`)
            else if !σx.all (fun b => b.2.constructorOnly && b.2.wellFormed) then none
            else if usefulInstance registry next ctx φ g σx ρ then some (.instantiate φ σx ρ)
            else none)
          ga.guards (free.map fun y => (y, resolveN defs n (.metaVar y))) []

/-- **A formula simplified in place**: the first disjunction of the context that is not opened
(no part of it is in the context, `openedIn`), of which the context refutes a disjunct
(`refutedIn`), simplified to the disjunction of the others, which the context neither holds nor
makes true; or, where the context refutes every disjunct, closed.  The checker's `instantiate` at
no binding does it (`instantiateE`: a formula with no leading universal is its own body).  An
instance taken at an earlier context is not taken again where the context refutes more of its
disjuncts (`usefulInstance`): its residual is simplified here instead.  Tamarin's simplifier
evaluates the atoms of every formula it stores (`evalFormulaAtoms`,
`Theory/Constraint/Solver/Simplify.hs:318`, with `simplifyGuarded`,
`Theory/Constraint/System/Guarded.hs:688`), and inserts the simplified formula; the original
disjunction's goal is marked solved. -/
def simplifyInPlace? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig) :=
  let rc := readCtx ctx
  (formulaList ctx).findSome? fun χ =>
    match χ with
    | .or _ _ =>
        if openedIn registry.theory ctx [] χ then none else
        match (checkInstantiateReduction registry next ctx χ [] []).map caseCtxs with
        | some [] => some (.instantiate χ [] [])
        | some [c] =>
            match c.head? with
            | some (.formula ψ) =>
                let defs := ctxDefs registry.theory rc
                let n := defs.length + 1
                if ψ.disjuncts.length < χ.disjuncts.length && !rc.contains (.formula ψ)
                    && !ψ.disjuncts.any (validIn registry defs n rc)
                then some (.instantiate χ [] []) else none
            | _ => none
        | _ => none
    | _ => none

/-- **What a simplification in place is**: the `instantiate` at no binding of a disjunction, which
the checker accepts. -/
theorem simplifyInPlace?_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {next : Supply}
    {r : Reduction Sig} (h : simplifyInPlace? registry ctx next = some r) :
    ∃ a b, r = .instantiate (.or a b) [] [] ∧
      (checkInstantiateReduction registry next ctx (.or a b) [] []).isSome = true := by
  unfold simplifyInPlace? at h
  obtain ⟨χ, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i a b
    refine ⟨a, b, ?_⟩
    split at h
    · cases h
    · split at h
      · rename_i heq
        cases h
        obtain ⟨_, h1, -⟩ := Option.map_eq_some_iff.mp heq
        exact ⟨rfl, by rw [h1]; rfl⟩
      · rename_i heq
        obtain ⟨_, h1, -⟩ := Option.map_eq_some_iff.mp heq
        split at h
        · dsimp only at h
          split at h
          · cases h
            exact ⟨rfl, by rw [h1]; rfl⟩
          · cases h
        · cases h
      · cases h
  · cases h

/-- **The saturation step the search takes**: the first new, useful instance (`saturationMove?`),
or, where there is none, the first formula simplified in place (`simplifyInPlace?`).  In the
saturation tier the instance respects `reuseChainBound` and `dealCap`; with `chainBound := false`
(the last tier, `goalTiers`) it ignores the two limits. -/
def saturationStep? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig)
    (next : Supply := Supply.ofCtx ctx) (chainBound : Bool := true) : Option (Reduction Sig) :=
  (saturationMove? registry ctx memo chainBound next chainBound).orElse fun _ =>
    simplifyInPlace? registry ctx next

/-- A branch closes within `k` steps of opening its head formula's existentials and
conjunctions: the lookahead that decides whether an instance's disjunction is split at once.
The branch comes with its supply. -/
def closesSoon (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Nat → Supply → Ctx Sig → Bool
  | 0, _, ctx => leafCloses registry ctx
  | k + 1, next, ctx =>
      leafCloses registry ctx ||
        match ctx.head? with
        | some (.formula φ) =>
            let step : Option (Reduction Sig) := match φ with
              | .and _ _ => some (.decomposeFormula φ)
              | .exT _ _ => some (.openExistsFormula φ)
              | .exM _ _ _ => some (.openExistsMsg φ)
              | _ => none
            match step with
            | some r =>
                match checkReductionFrom registry next ctx r with
                | some [c] => closesSoon registry k c.1 c.2
                | some [] => true
                | _ => false
            | none => false
        | _ => false

/-- A split of a disjunction an instance left, with more than one branch surviving the lookahead,
waits until after the protocol moves; the others are split at once.  Splitting one at once is
Tamarin's simplification when every other disjunct is false (`evalFormulaAtoms`); waiting with
a disjunction that genuinely branches departs from Tamarin, which ranks it right after the chain
goals.  The departure is a temporary workaround (`chaseMoves` lists the evidence). -/
def deferSplit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (memo : Memo Sig) : Reduction Sig → Bool
  | .decomposeFormula (.or a b) =>
      memo.residuals.contains (.or a b) &&
        match checkReductionFrom registry next ctx (.decomposeFormula (.or a b)) with
        | some cs => 1 < (cs.filter fun c => !closesSoon registry 3 c.1 c.2).length
        | none => false
  | _ => false

/-- The pattern of an origin move on `KU`. -/
def kuOriginOf : Reduction Sig → Option Sig.GTermPattern
  | .solveAction _ (.KU p) => some p
  | _ => none

/-- `p` is, after substituting the definitions `defs`, a message variable that the fresh-sorted
metavariables `fresh` do not include: a variable nothing constrains, whose `KU` Tamarin never
solves (it is no open goal, `openGoals` in `Theory/Constraint/Solver/Goals.hs`). -/
def unconstrainedMeta (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (p : Sig.GTermPattern) : Bool :=
  match resolveN defs n p with
  | .metaVar m => !fresh.contains m
  | _ => false

/-- `p` is, after substituting the definitions `defs`, a public name: Tamarin never solves its
`KU` either (a goal of sort `LSortPub` is no open goal, `openGoals`). -/
def publicName (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (p : Sig.GTermPattern) :
    Bool :=
  match resolveN defs n p with
  | .const _ => true
  | _ => false

/-- The origin moves, in three classes.  An origin on `KU` of a message variable that nothing
constrains, or of a public name, is dropped: Tamarin never solves `KU` of such a term (it is no
open goal, `openGoals` in `Theory/Constraint/Solver/Goals.hs`).  An origin on `KU` of a variable the context
knows to be fresh solves what Tamarin's smart ranking calls a fresh-knows goal
(`isFreshKnowsGoal`), which it ranks before every other `KU` goal but a private function's; an
origin on `KU` of a fresh name, which Tamarin's constraint systems do not have (their fresh
values are fresh-sorted variables), is put in the same class.  Returns the origins not on `KU`,
those on `KU` of a fresh value, and the other origins on `KU`, each in the order given.
`chaseMoves` places the classes. -/
def kuDiscipline (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (moves : List (Reduction Sig)) :
    List (Reduction Sig) × List (Reduction Sig) × List (Reduction Sig) :=
  let ctx := readCtx ctx
  if moves.all fun r => (kuOriginOf r).isNone then (moves, [], []) else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let unconstrained := unconstrainedMeta defs n fresh
  let freshValue := fun (p : Sig.GTermPattern) => match resolveN defs n p with
    | .metaVar m => fresh.contains m
    | .fresh _ => true
    | _ => false
  let kept := moves.filter fun r => match kuOriginOf r with
    | some p => !unconstrained p && !publicName defs n p
    | none => true
  let (others, ku) := kept.partition fun r => (kuOriginOf r).isNone
  let (freshKU, restKU) := ku.partition fun r => (kuOriginOf r).any freshValue
  (others, freshKU, restKU)

/-- `freshUnique n` whenever two distinct steps hold a fresh premise on the
same nonce pattern. -/
def freshUniqueMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let frs := freshTakenList ctx
  ((frs.map (·.1)).eraseDups).filterMap fun n =>
    match (frs.filter fun (n', _) => n' == n).map (·.2) with
    | s :: rest => if rest.any (· ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- The pairs of distinct conclusions of one shape of the nodes at steps the context identifies
(the same slot, or `#s = #t`), one orientation per unordered pair, the newer conclusion first. -/
def identifiedConclusions (ctx : Ctx Sig) :
    List ((GFactPattern Sig × TimeMetaId) × (GFactPattern Sig × TimeMetaId)) :=
  let concls := ctx.flatMap fun c => match c with
    | .node s n => n.conclusions.map (·, s)
    | _ => []
  let ctx := readCtx ctx
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let slotEq : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s = t || teqs.contains (s, t) || teqs.contains (t, s)
  (concls.zipIdx).flatMap fun ((F, s), i) =>
    (concls.zipIdx).filterMap fun ((G, t), j) =>
      if i < j && slotEq s t && F ≠ G && (sourceFactEquations F G).isSome then
        some ((F, s), (G, t))
      else none

/-- **The renaming the merges of a context give**: once `nodeEq` has equated the parameters of
two nodes of one step (or the context equates two conclusions of steps it identifies,
`identifiedConclusions`), the metavariables at one position of the two, also under the heads at
which the carrier normalizes argument-wise, are two names of one parameter of one rule
instance.  The renaming sends each such metavariable to the oldest of its names, and lists only
those it moves. -/
def mergeRenaming (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    List (TermMetaId × TermMetaId) :=
  let raw := ctx
  let ctx := readCtx ctx
  let equated := fun (a b : Sig.GTermPattern) =>
    ctx.contains (Constraint.eqTerm a b) || ctx.contains (Constraint.eqTerm b a)
  let concluded := (identifiedConclusions raw).flatMap fun ((F, _), (G, _)) =>
    ((sourceFactEquations F G).getD []).filter fun (a, b) => equated a b
  -- the parameters of two nodes of one step, which `nodeEq` equated
  let nodes := raw.filterMap fun c => match c with
    | .node s n => some (s, n)
    | _ => none
  let params := if nodes.length < 2 then [] else
    let cls := slotClasses ctx
    (unorderedPairs nodes).flatMap fun ((s, n₁), (t, n₂)) =>
      if classRep cls s.val == classRep cls t.val && decide (n₁.rule = n₂.rule) then
        (n₁.paramEquations n₂).filter fun (a, b) => equated a b
      else []
  let pairs := (concluded ++ params).flatMap fun (a, b) =>
      (alignArgwise registry.theory.argwise alignDepth a b).filterMap fun (p, q) =>
        match p, q with
        | .metaVar x, .metaVar y => if x != y then some (x, y) else none
        | _, _ => none
  -- the classes of the pairs, each metavariable with the oldest of its class
  let classes := pairs.foldl (fun (cls : List (TermMetaId × TermMetaId)) (x, y) =>
    let rx := (cls.lookup x).getD x
    let ry := (cls.lookup y).getD y
    if rx == ry then cls
    else
      let (lo, hi) := if rx.val < ry.val then (rx, ry) else (ry, rx)
      let cls := if cls.any (·.1 == x) then cls else (x, rx) :: cls
      let cls := if cls.any (·.1 == y) then cls else (y, ry) :: cls
      cls.map fun (m, r) => if r == hi then (m, lo) else (m, r)) []
  classes.filter fun (m, r) => m != r

/-- `F` with each metavariable under the name the renaming `ρ` gives it (`mergeRenaming`). -/
def renameFact (ρ : List (TermMetaId × TermMetaId)) (F : GFactPattern Sig) : GFactPattern Sig :=
  if ρ.isEmpty then F else F.subst fun m => .metaVar ((ρ.lookup m).getD m)

/-! ### Premises by position

A node's premises are positions of its rule's premises (`Node.premise?`).  A premise of a
protocol fact that no source solves is solved by position (`solvePremise`): the
providing step's node, and an edge from its conclusion to the premise (`Constraint.edge`), which
solves the position.  Tamarin solves every premise of every node so (`PremiseG`). -/

/-- The premise positions of the context's nodes: each node's slot, the index of the premise in
its rule's premises, and the premise. -/
def nodePremisePositions (ctx : Ctx Sig) : List (TimeMetaId × Nat × GFactPattern Sig) :=
  ctx.flatMap fun c => match c with
    | .node t n => n.premises.zipIdx.map fun (P, l) => (t, l, P)
    | _ => []

/-- The premise positions the context's edges end at, by the class of their slot. -/
def edgeTargets (ctx : Ctx Sig) (cls : List (Nat × Nat)) : List (Nat × Nat) :=
  ctx.filterMap fun c => match c with
    | .edge _ _ t l => some (classRep cls t.val, l)
    | _ => none

/-- **The open position of an occurrence**: a premise position of a node at `slot` whose premise
is `F` and that no edge of the context ends at (in the class of `slot`). -/
def openPosition? (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : Option Nat :=
  let cls := slotClasses ctx
  let targets := edgeTargets ctx cls
  ((nodePremisePositions ctx).find? fun (t, l, P) =>
    t == slot && P == F && !targets.contains (classRep cls t.val, l)).map (·.2.1)

/-- **What `openPosition?` reads of the context**: its slot classes, the premise positions its
edges end at, by class (`edgeTargets`), and its nodes' premise positions
(`nodePremisePositions`), read once by the caller for all the facts it asks about. -/
abbrev PositionView (Sig : GProtocolSignature) :=
  List (Nat × Nat) × List (Nat × Nat) × List (TimeMetaId × Nat × GFactPattern Sig)

/-- The context's `PositionView`, computed where it is first read. -/
def positionView (ctx : Ctx Sig) : Thunk (PositionView Sig) :=
  Thunk.mk fun _ =>
    let cls := slotClasses ctx
    (cls, edgeTargets ctx cls, nodePremisePositions ctx)

/-- `openPosition?` from the context's `PositionView` (`openPositionIn_eq`). -/
def openPositionIn (v : Thunk (PositionView Sig)) (F : GFactPattern Sig) (slot : TimeMetaId) :
    Option Nat :=
  (v.get.2.2.find? fun (t, l, P) =>
    t == slot && P == F && !v.get.2.1.contains (classRep v.get.1 t.val, l)).map (·.2.1)

theorem openPositionIn_eq (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) :
    openPositionIn (positionView ctx) F slot = openPosition? ctx F slot :=
  rfl

/-- **The occurrences of the expansion an edge solves**: a fact `F` in the state at `slot` that is
a premise of the nodes there at positions every one of which an edge of the context ends at, and
that the context does not place there otherwise. -/
def solvedOccurrences (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId) :=
  if !ctx.any fun c => match c with | .edge _ _ _ _ => true | _ => false then [] else
  let cls := slotClasses ctx
  let targets := edgeTargets ctx cls
  let ps := nodePremisePositions ctx
  (ps.filter fun (t, l, _) => targets.contains (classRep cls t.val, l)).filterMap fun (t, _, P) =>
    let solvedAll := ps.all fun (t', l', P') =>
      !(t' == t && P' == P) || targets.contains (classRep cls t'.val, l')
    if solvedAll then some (P, t) else none

/-- **The reachable facts the search tracks as premises to chase**: one per fact pattern, at its
frontmost occurrence that no edge solves (`solvedOccurrences`), without the copies the merges of
the context leave.  A fact that is another fact of the context under a younger name of a merged
step's parameter (`mergeRenaming`) is that fact: a premise of the younger step, which the older
step has, or a fact of a step it feeds.  It gets no chase of its own, as the node Tamarin keeps
of two it merges has one set of premises, and as a logged `KU` merged into an older one gets no
origin of its own (`kuMergedAway`). -/
def openPremises (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    List (GFactPattern Sig × TimeMetaId) :=
  let solved := solvedOccurrences ctx
  let raw := ctx
  let occs := stateFactList ctx
  let facts := dedupFirst (if solved.isEmpty then occs else occs.filter (!solved.contains ·))
  match mergeRenaming registry raw with
  | [] => facts
  | ρ => facts.filter fun (F, _) =>
      let F' := renameFact ρ F
      F' == F || !facts.any (·.1 == F')

/-- `freshUniqueMoves`, with the nonce patterns compared as the checker's `sameNonce` does:
after substituting the context's definitions, under a carrier whose constructors are not
structural. -/
def freshUniqueMovesE (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  if registry.theory.constructorStructural then freshUniqueMoves ctx else
  let defs := ctxDefs registry.theory (readCtx ctx)
  let k := defs.length + 1
  let frs := (freshTakenList ctx).map fun (n, s) => (resolveN defs k n, n, s)
  ((frs.map (·.1)).eraseDups).filterMap fun r =>
    match frs.filter (fun x => x.1 == r) with
    | (_, n, s) :: rest => if rest.any (fun x => x.2.2 ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- `decomposeTermEq` on equations between same-headed, same-arity function
applications. -/
def decomposeTermEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  (eqTermList ctx).filterMap fun (l, r) =>
    match l, r with
    | .func f as, .func g bs =>
        if f = g && as.length == bs.length then some (.decomposeTermEq l r)
        else none
    | _, _ => none

/-- `rewriteObserved A src dst`, restricted to metaVar→metaVar oriented
toward the LOWER meta id (the antecedent side) — this both matches the
corpus and well-founds rewriting. -/
def rewriteObservedMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  let obs := observedList ctx
  let eqs := eqTermList ctx
  obs.flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      match a, b with
      | .metaVar i, .metaVar j =>
          if i.val = j.val then none
          else
            let (src, dst) : Sig.GTermPattern × Sig.GTermPattern :=
              if j.val < i.val then (a, b) else (b, a)
            if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst)
            else none
      | _, _ => none

/-- `chainUnique` for an action observed at two distinct slots: the chain certificate comes from
the untrusted lineage search, with the rules read once per action (`findChainCollisionFast`,
which returns `findChainCollision`'s chain), and the chain below the action's consumed fact read
from `first` (the lineage table, `LineageTable.first`, or its computation, `lineageFirst`).  The
chain's metavariables are named from the supply `next` of the context up.  None with `tamarin`
(`Heuristic.tamarinLineage`): Tamarin has no such move. -/
@[nospecialize] def chainUniqueMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (first : GFactPattern Sig → Nat → Option (Nat × List (Nat × Nat)))
    (ctx : Ctx Sig) (next : Supply) (tamarin : Bool := false) :
    List (Reduction Sig) :=
  if tamarin then [] else
  let obs := observedList (readCtx ctx)
  let collidable := (obs.filterMap fun (A, s) =>
    if obs.any fun (A', t) => A' == A && t ≠ s then some A else none).eraseDups
  collidable.filterMap fun A =>
    let off := max (metaCeil A.metas) next.term
    (findChainCollisionFast registry A A off fun Lk => first Lk off).map fun (mval, idxs) =>
      .chainUnique A (.metaVar ⟨mval⟩) (buildChain registry A off idxs) off

/-- **Every move of `chainUniqueMoves` is a `chainUnique`.** -/
theorem chainUniqueMoves_shape {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {first : GFactPattern Sig → Nat → Option (Nat × List (Nat × Nat))} {ctx : Ctx Sig}
    {next : Supply} {tamarin : Bool} {r : Reduction Sig}
    (h : r ∈ chainUniqueMoves registry first ctx next tamarin) :
    ∃ A nPat chain off, r = .chainUnique A nPat chain off := by
  unfold chainUniqueMoves at h
  split at h
  · cases h
  obtain ⟨A, -, hA⟩ := List.mem_filterMap.mp h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hA
  exact ⟨_, _, _, _, rfl⟩

/-- The origin move `r` (`solveAction s A`) for the observation `A` at `s`, unless the step at
`s` is known: a rule identity at `s` (the gate doubles as the anti-loop guard).  A `KU t` that
no source solves has no origin move here either: it is a goal of the attacker facts no source
abstracts, which the rules solve after the protocol's premises (`rawAttackerMoves`).  A `KU` the
criteria settle otherwise (`settled t s`) has no origin move: its split, or the older logging it
is merged into, solves it.  A `KU t` whose deconstruction the criteria forbid (`kdForbidden`) has
its origin taken: the rules that log it, whose `coerce` branch a forbidden pattern closes, as
Tamarin solves such a `KU` goal by its construction rules alone.  So does a `KU t` that a graph
source applies to (`bySource`, `sourceApplies`), an entry of the model's source table among them:
`solveAction` takes its cases, as Tamarin solves a goal by its precomputed sources first
(`solveWithSource`). -/
def originMove? (settled : Sig.GTermPattern → TimeMetaId → Bool) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (s : TimeMetaId) (r : Reduction Sig)
    (kdForbidden : Sig.GTermPattern → Bool := fun _ => false)
    (bySource : Sig.GTermPattern → TimeMetaId → Bool := fun _ _ => false) :
    Option (Reduction Sig) :=
  if hasRuleAt ctx s then none else
  match A with
  | .KU t =>
      if settled t s then none else
      -- a logged `KU t` that no source solves is a goal of the attacker facts no source
      -- abstracts, which the rules solve after the protocol's premises (`rawAttackerMoves`)
      if kdForbidden t || bySource t s then some r else none
  | _ => some r

/-- `solveAction s A` for the observations `A` at `s` whose slot carries no rule identity yet
(`originMove?`): the newest observation of each action first, then the older ones. -/
def actionOriginMoves (settled : Sig.GTermPattern → TimeMetaId → Bool) (ctx : Ctx Sig)
    (kdForbidden : Sig.GTermPattern → Bool := fun _ => false)
    (bySource : Sig.GTermPattern → TimeMetaId → Bool := fun _ _ => false) :
    List (Reduction Sig) :=
  let obs := observedList (readCtx ctx)
  let newest := dedupFirst obs
  (newest.filterMap fun (A, s) =>
    originMove? settled ctx A s (.solveAction s A) kdForbidden bySource)
  ++ (obs.filterMap fun (A, s) =>
    if newest.contains (A, s) then none
    else originMove? settled ctx A s (.solveAction s A) kdForbidden bySource)

/-- Is `F` attacker knowledge (`KU`/`KD`)?  These are the derivations that regress without bound,
so the search solves them as Tamarin does, by the sources, the rules and the chains
(`rawAttackerMove?`), and never chases them as a protocol fact. -/
def isAttackerFact : GFactPattern Sig → Bool
  | .KU _ | .KD _ => true
  | _ => false

/-- **The context has a step that concludes `KD t`**, after its definitions: a conclusion of a
node, whatever its rule.  `ctx` is the context itself; its definitions are read off its expansion
(`readCtx`). -/
def kdConcludedIn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (t : Sig.GTermPattern) : Bool :=
  let concluded := ctx.flatMap fun c => match c with
    | .node _ n => n.conclusions.filterMap fun F => match F with
      | .KD u => some u
      | _ => none
    | _ => []
  if concluded.isEmpty then false else
  let defs := ctxDefs registry.theory (readCtx ctx)
  let res := resolveN defs (defs.length + 1)
  concluded.any fun u => res u == res t

/-- Whether `producerMoves` chases the reachable fact `F`: a fact-skeleton chased `chaseBound`
times on the path is deferred (`Memo.chaseGate`, which receives `bounded` and `backstops`), and an
attacker fact is left to the rules and the chains (`rawAttackerMove?`).  A `KU` the criteria's
data `D` splits is never chased: its components' `KU` are logged instead.  A `KD` that a step of
the context concludes (`kdConcludedIn`) is no goal either: the step supplies it. -/
def premiseGate (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (F : GFactPattern Sig) (bounded : Bool := true)
    (backstops : Bool := true) : PremiseGate :=
  if (match F with | .KU t => splitsKU registry D (readCtx ctx) t | _ => false) then .split else
  if (match F with | .KD t => kdConcludedIn registry ctx t | _ => false) then .chased else
  match memo.chaseGate F (wide := !registry.theory.constructorStructural) bounded backstops with
  | .chase => if isAttackerFact F then .noSource else .chase
  | g => g

/-- **The move that chases the occurrence `F` at `slot`** of the expansion: `solvePremise` at
its open position (`openPosition?`); none where no node at `slot` has `F` at an open
position. -/
def premiseMove (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) :
    Option (Reduction Sig) :=
  (openPosition? ctx F slot).map (.solvePremise slot ·)

/-- The chase of each reachable fact `premiseGate` chases, frontmost-first, of those the search
tracks (`openPremises`), by `premiseMove`; `.Fr` facts are demoted last (their producer is the
attacker's `fr`, which logs only the built-in `Fresh`).  With `bounded := false` (the tier of the
deferred chases, `goalTiers`) the function also proposes the facts past `chaseBound`; with
`backstops := false` as well (the last tier, `goalTiers`) it also proposes the protocol state
facts past `protoChaseBound`. -/
def producerMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (bounded : Bool := true) (backstops : Bool := true) :
    List (Reduction Sig) :=
  let facts := openPremises registry ctx
  let raw := ctx
  -- the context's slot classes and premise positions, read once for every fact
  -- (`producerMoves_eq`)
  let pos := positionView raw
  let ctx := readCtx ctx
  let allowed := facts.filter fun (F, _) =>
    premiseGate registry D ctx memo F bounded backstops matches .chase
  let (frFacts, rest) := allowed.partition fun (F, _) =>
    match F with | .Fr _ => true | _ => false
  -- under a carrier with equations, solve protocol state facts first (Tamarin's ranking): they
  -- pin the sessions and their nonces' sorts, which the equation splits need, before the
  -- search follows network inputs into further sessions
  let rest := if registry.theory.constructorStructural then rest
    else (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => true | _ => false)
      ++ (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => false | _ => true)
  (rest ++ frFacts).filterMap fun (F, s) => (openPositionIn pos F s).map (.solvePremise s ·)

/-- **`producerMoves`, each chase by `premiseMove`**: what the completeness proofs read. -/
theorem producerMoves_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (bounded backstops : Bool) :
    producerMoves registry D ctx memo bounded backstops =
      let facts := openPremises registry ctx
      let raw := ctx
      let ctx := readCtx ctx
      let allowed := facts.filter fun (F, _) =>
        premiseGate registry D ctx memo F bounded backstops matches .chase
      let (frFacts, rest) := allowed.partition fun (F, _) =>
        match F with | .Fr _ => true | _ => false
      -- under a carrier with equations, solve protocol state facts first (Tamarin's ranking): they
      -- pin the sessions and their nonces' sorts, which the equation splits need, before the
      -- search follows network inputs into further sessions
      let rest := if registry.theory.constructorStructural then rest
        else (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => true | _ => false)
          ++ (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => false | _ => true)
      (rest ++ frFacts).filterMap fun (F, s) => premiseMove raw F s :=
  rfl

/-! ### Attacker facts no source abstracts, and chains

An attacker fact no source abstracts in the context is solved as Tamarin solves it,
by the rules and by chains (`solvePremise`, `solveChain`, `Theory/Constraint/Solver/Goals.hs`).
A `KU` that is no trivial goal (a message variable nothing constrains, a public name, an
application the criteria split) is solved by the origin of its logging (`solveAction`), whose
cases are the rules that log it: the construction rule of its head, or a `coerce` of the `KD` of
the term.
A `KD` premise of a node is solved by a chain (`solvePremise` on it: a node of `irecv` and the
chain from its conclusion to the premise, `Constraint.chain`), which is then unfolded forward,
one link at a time (`chainStep`).  So `KD` never regresses: a chain is walked from the output
it starts at.  A link of a destructor rule concludes a proper part of the term it reads, so a
chain of such links ends by itself; a link of a theory's deconstruction rule concludes an
application of the term it reads.  Past a bound on such links (`chainDepthBound`), the search
takes them only in its last tier (`goalTiers`).

These moves come where the search has no other (`rawAttackerMoves`, at the end of
`acceptedMoves`, after the moves for a leaf that is not yet a trace): a search that succeeds without them takes the moves it took before them, and a
model whose sources abstract its attacker facts keeps its plans.  A chain, once the context has
one, is a goal the search solves before every other chase (`chainMoves`), as Tamarin's ranking
puts chain goals first (`smartRanking`).  A chain whose start is a message variable is no goal:
it waits until the variable has a value (`openGoals`). -/

/-- **The chain from conclusion `k` of `#s` to premise `l` of `#t` is unfolded**: the context has
the edge that ends it, or an edge from its start into a premise of a step `#d` and the chain from
that step's conclusion to the same end (`chainStep`'s cases). -/
def chainUnfolded (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    Bool :=
  ctx.contains (.edge s k t l) || ctx.any fun c => match c with
    | .edge s' k' d _ => s' == s && k' == k && ctx.contains (.chain d 0 t l)
    | _ => false

/-- The chains of the context that are not unfolded, by their positions. -/
def openChains (ctx : Ctx Sig) : List (TimeMetaId × Nat × TimeMetaId × Nat) :=
  ctx.filterMap fun c => match c with
    | .chain s k t l => if chainUnfolded ctx s k t l then none else some (s, k, t, l)
    | _ => none

/-- **The step of the class of `#s`**, as the solved check reads a leaf's steps
(`SolvedForm.View.stepAt`): the first node of the context, in its order, at a slot of the class of
`#s` under the expansion's equations of slots, with its slot. -/
def classNode? (ctx : Ctx Sig) (s : TimeMetaId) : Option (TimeMetaId × Node Sig) :=
  let cls := slotClasses (readCtx ctx)
  (ctx.filterMap fun c => match c with
    | .node t n => some (t, n)
    | _ => none).find? fun x => classRep cls x.1.val == classRep cls s.val

/-- **The variables a leaf sorts public**: the metavariables its definitions `defs` leave open
that a condition `isConst` of the context is on, in order. -/
def publicVars (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (ctx : Ctx Sig) :
    List Nat :=
  (ctx.filterMap fun c => match c with
    | .termCondition (.isConst p) => match resolveN defs n p with
        | .metaVar m => some m.val
        | _ => none
    | _ => none).eraseDups |> sortLE

/-- **The start of a chain**: the term of the `KD` conclusion `k` of the step of the class of
`#s` (`classNode?`). -/
def chainStart? (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) : Option Sig.GTermPattern :=
  match (classNode? ctx s).bind (·.2.conclusion? k) with
  | some (.KD a) => some a
  | _ => none

/-- **The message variable a chain waits at**: its start, after the context's definitions, when
that is a metavariable the context sorts neither fresh nor public (`freshMetasR`, `publicVars`).
Tamarin does not extend such a chain, nor count it as an open goal: it waits until the variable
has a value (`openGoals`), and its solved systems have none, which its forbidden chain from a
message variable closes (`hasForbiddenChain`).  The search reads it as the solved check reads the
start of a chain (`SolvedForm.chainWaits`): at the step of the class of the chain's start, and
with the sorts the check reads. -/
def chainWaitsAt? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) :
    Option TermMetaId :=
  match chainStart? ctx s k with
  | some a =>
      let rc := readCtx ctx
      let defs := ctxDefs registry.theory rc
      let n := defs.length + 1
      match resolveN defs n a with
      | .metaVar m =>
          if (freshMetasR defs n rc).contains m || (publicVars defs n rc).contains m.val then none
          else some m
      | _ => none
  | none => none

/-- **The rule is a destructor rule**: a deconstruction rule (`DeconstructionFirst.destruction?`)
whose conclusion is a proper subterm of its `KD` premise, a pattern over symbols at which the
carrier normalizes argument-wise (`GTheory.splitsAt`).  The rules of a destructor equation are
(`AttackerRules.kdRulesOf`: of `sdec(senc(m, k), k) = m`, of `fst(<x, y>) = x`, of a model's own
equation, the rules below the root of its argument too), over the carrier of a model the frontend
generates: the right-hand side of such an equation is a variable of an argument, and its
arguments are over those symbols (but for the symbols of a model's ground equations, at which
the carrier normalizes).  The deconstruction rules at a symbol of an equational builtin are
not: a theory deconstruction rule (`AttackerRules.kdTheoryRule`) concludes an application of the
term it reads, and the `KD` premise of the union deconstruction (`AttackerRules.kdUnionRule`) is
a union.  The test reads the rule's shape, and no name.

A step of a destructor rule in a chain concludes less than it reads.  `chainStep` unifies the
rule's `KD` premise with the chain's start (`unifyTerm`), argument by argument at these symbols.
So the step's conclusion is a proper part of the start, or, where the start has a metavariable
or an application of another symbol in the place of an application of the premise, the rule's
conclusion over new metavariables: for a right-hand side that is a variable, a new message
variable, at which the chain waits (`chainWaitsAt?`). -/
def destructorRule (T : GTheory Sig) (r : GProtocolRule Sig) : Bool :=
  match DeconstructionFirst.destruction? r with
  | some (carrier, _, ρ) =>
      ρ != carrier && ρ.occursIn carrier && carrier.argwiseAlongCert T.splitsAt
  | none => false

/-- The most steps of a theory's deconstruction rules that the search takes of the chains toward
one premise: a loop backstop.  Such a step (`AttackerRules.kdTheoryRule`: `d_exp_0`, `d_xor_0`)
reads any term `x` and concludes the application of its symbol to it, so a chain through such
rules goes on from a term no smaller than its start, `x^?y`, `(x^?y)^?z`, …, and need not end;
the union deconstruction (`AttackerRules.kdUnionRule`), whose `KD` premise is equated with the
chain's start as a whole over every trace, is counted with them (over the criteria of a union
its step takes one element out, a proper part of the start, and is counted all the same).
Tamarin excludes such steps by its normal-form conditions (`forbiddenEdge`, and rule instances in
normal form).  A model with normal deduction
among its criteria has them as forbidden patterns, which close such a step; for any other model
over a theory with deconstruction rules, the search defers the next step of a chain that has taken
this many of them: it takes the step in its last tier (`goalTiers`), which it consults only
where no other tier offers a move.  The step costs fuel.

A step of a destructor rule (`destructorRule`) is not counted: it concludes a proper part of the
term it reads, or a new message variable, at which the chain waits, so a chain of such steps ends
by itself, however deep a message nests its parts. -/
def chainDepthBound : Nat := 3

/-- The steps the context has taken of the chains toward premise `l` of `#t` that count toward
`chainDepthBound`: its chains to that premise that start at a step of a deconstruction rule that
is no destructor rule (`destructorRule`).  The chain of `solvePremise` starts at a step of
`irecv`, and each chain of `chainStep` at the step it added, the first node at its slot. -/
def chainDepth (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) : Nat :=
  ctx.countP fun c => match c with
    | .chain s _ t' l' =>
        t' == t && l' == l && match (nodesAt ctx s).head? with
          | some n =>
              n.rule.rule.isDeconstruction && !destructorRule registry.theory n.rule.rule
          | none => false
    | _ => false

/-- **The chain goals**, Tamarin's first-ranked goals: for each chain of the context not unfolded,
the `Out` premise of the receiving node it starts at, while no edge solves it (`solvePremise`,
which Tamarin takes with the `KD` premise), else the chain's first link (`chainStep`).  The
function proposes no move for a chain in two cases, and the chain stays open:
* the chain waits at a message variable;
* with `backstops` (every tier but the last), the chains toward the chain's end have taken
  `chainDepthBound` steps of a theory's deconstruction rules (`chainDepth`, which counts no step
  of a destructor rule). -/
def chainMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (backstops : Bool := true) :
    List (Reduction Sig) :=
  (openChains ctx).filterMap fun (s, k, t, l) =>
    let out := ((nodesAt ctx s).head?).bind fun n =>
      if n.rule = AttackerRules.irecv Sig then
        match n.premise? 0 with
        | some P => if openPosition? ctx P s == some 0 then some P else none
        | none => none
      else none
    if out.isSome then some (.solvePremise s 0)
    else if (chainWaitsAt? registry ctx s k).isSome
        || (backstops && chainDepthBound ≤ chainDepth registry ctx t l)
    then none
    else some (.chainStep s k t l)

/-- **Where the `KU t` of a premise at `slot` is logged**: a logged `KU t'`, with `t'` equal to
`t` after the definitions `res`, at a slot without a rule that the context orders before `slot`,
with `t'` as logged.  A node's `KU` premise is logged so from its insertion on (`withExploit`), as
Tamarin logs a `KU` premise as an action (`exploitPrems`). -/
def loggedKUBefore? (ctx rc : Ctx Sig) (res : Sig.GTermPattern → Sig.GTermPattern)
    (t : Sig.GTermPattern) (slot : TimeMetaId) : Option (TimeMetaId × Sig.GTermPattern) :=
  rc.findSome? fun c => match c with
    | .formula (.atom true (.action (.KU t') p)) =>
        if res t' == res t && rc.contains (Constraint.ltIdx p slot) && !hasRuleAt ctx p
        then some (p, t') else none
    | _ => none

/-- **The chase of the occurrence `F` at `slot` by position** (`chase F`): a `KU t` premise by the
origin of its logging before `slot` (`loggedKUBefore?`, `solveAction`), as the search solves it
(`rawAttackerMove?`); any other premise of a node at `slot` by its solution at an open position
(`openPosition?`, `solvePremise`), a `KD` by its chain.  `none` for a fact that is no open premise
of a node at `slot` (an `In` or an `Fr` premise gets its supplier when its node is inserted). -/
def chaseByPosition? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (F : GFactPattern Sig)
    (slot : TimeMetaId) : Option (Reduction Sig) :=
  match F with
  | .KU t =>
      let rc := readCtx ctx
      let defs := ctxDefs registry.theory rc
      (loggedKUBefore? ctx rc (resolveN defs (defs.length + 1)) t slot).map fun (p, t') =>
        .solveAction p (.KU t')
  | _ => (openPosition? ctx F slot).map (.solvePremise slot ·)

/-- **The move for an attacker fact no source abstracts**, the occurrence `F` at `slot` of the
open premises, if it is a goal: a `KD` premise of a node, by the chain to it (`solvePremise` at
its open position); a `KU` that is no trivial goal, by the origin of its logging before `slot`
(`loggedKUBefore?`, `solveAction`), whose cases are the rules that log it, as Tamarin solves a `KU` goal (its construction rule, or a `coerce` with its
`KD` premise); none where the context logs it nowhere before `slot`.  A `KD` that a node of the
context concludes, whatever its rule, after the definitions, is no goal either. -/
def rawAttackerMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (slot : TimeMetaId) : Option (Reduction Sig) :=
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let res := resolveN defs n
  -- a node of the context concludes the `KD` of the term
  let concluded := fun (t : Sig.GTermPattern) => ctx.any fun c => match c with
    | .node _ n => n.conclusions.any fun F => match F with
      | .KD u => res u == res t
      | _ => false
    | _ => false
  match F with
  | .KD t => if concluded t then none else (openPosition? ctx F slot).map (.solvePremise slot ·)
  | .KU t =>
      if unconstrainedMeta defs n (freshMetasR defs n rc) t || publicName defs n t
        || splitsKU registry D rc t then none
      else
        match res t with
        | .const _ => none
        | _ => (loggedKUBefore? ctx rc res t slot).map fun (p, t') => .solveAction p (.KU t')
  | _ => none

/-- **The `KU` goals of the context's loggings**: each `KU t` the context logs at a slot without a
rule, but those that are the logging of a `KU t` premise in a state after it, whose chase solves
them (`rawAttackerMove?`).  A lemma's `KU(s) @ #j`, say. -/
def loggedKUGoals (ctx rc : Ctx Sig) : List (Sig.GTermPattern × TimeMetaId) :=
  rc.filterMap fun c => match c with
    | .formula (.atom true (.action (.KU t) s)) =>
        if hasRuleAt ctx s || ctx.any (fun c' => match c' with
            | .node p n => n.premises.contains (.KU t) && rc.contains (Constraint.ltIdx s p)
            | _ => false) then none
        else some (t, s)
    | _ => none

/-- **The move for a logged `KU t` at `s` that no source solves** (`loggedKUGoals`), if it is a
goal: its origin by the rules that log it (`solveAction`), as Tamarin solves a `KU` goal, for a
`KU` that is no trivial goal, as for a `KU` premise (`rawAttackerMove?`). -/
def rawLoggedKUMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId) : Option (Reduction Sig) :=
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let res := resolveN defs n
  if unconstrainedMeta defs n (freshMetasR defs n rc) t || publicName defs n t
    || splitsKU registry D rc t then none
  else
    match res t with
    | .const _ => none
    | _ => some (.solveAction s (.KU t))

/-- The number of chases by the rules, of `KU` facts that no source abstracts, that one path takes
before the search defers the others: a loop backstop.  Each such chase can add a construction step
whose arguments' `KU` are goals in turn, or a `coerce` whose chain starts at an output whose sending
step has premises of its own.  On the raw sources of a model over xor, a failing search grows with
the fuel like 2 to the power of a quarter of it.  The models whose attacker facts no source
abstracts need two such chases on a path.  The search takes a chase past the bound in its last
tier (`goalTiers`), which it consults only where no other tier offers a move.  The chase costs
fuel. -/
def rawChaseBound : Nat := 3

/-- **A `KU t` in the state at `slot` that its logging solves**: the context logs `KU t` before
`slot`, at a step it has, or where a graph source applies to it, an entry of the model's source
table among them (`sourceApplies`), whose `solveAction` then takes its cases (`originMove?`), as
Tamarin solves a `KU` premise as a `KU` goal by its sources.  That logging is the goal, and the
fact needs no chase of its own; without it, the fact is chased by the rules. -/
def kuLoggedBySource (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (slot : TimeMetaId) : Bool :=
  if D.graphSources.isEmpty then false else
  let rc := readCtx ctx
  rc.any fun c => match c with
    | .formula (.atom true (.action (.KU t') p)) =>
        t' == t && rc.contains (.ltIdx p slot) && (hasRuleAt ctx p
          || sourceApplies registry D next ctx p t)
    | _ => false

/-- **A part a sum's split may take off**: a name, a metavariable among `atoms` (sorted as a
name), an application at a symbol the carrier normalizes argument-wise or keeps at its arity
(`GTheory.splitsArgs`: the ballot `henc(~v, pk(~s))` of the monoid tally), or one at a head a group
merges (`SymbolGroup.keyed`: `henc(?2, ~3)` at `hadd`). -/
def boundedPart (T : GTheory Sig) (atoms : List TermMetaId) : Sig.GTermPattern → Bool
  | .fresh _ | .const _ => true
  | .metaVar m => atoms.contains m
  | .func g args => T.argwise g || T.groups.any (·.keyed.contains g) || T.splitsArgs g args.length

/-- **The search may split the application `t` on its table** (`t` after the definitions, `atoms`
the metavariables sorted as names): at a table with a case that may keep the application
(`Variant.mayKeep`, a sum's, which takes off one part at a time), only where the part it takes off,
the last argument, is a `boundedPart`; at any other table, always.  A sum on either side moves a
part out to a new metavariable, which bounds no further split until the context says what it is;
so the split follows what the context knows and does not unfold a sum of any length.  The bound
only leaves moves out: a split the search makes has all its cases. -/
def splitBounded (T : GTheory Sig) (atoms : List TermMetaId) : Sig.GTermPattern → Bool
  | .func f args =>
      match variantsOf T f args.length with
      | some V => !V.cases.any (·.mayKeep) || args.getLast?.all (boundedPart T atoms)
      | none => true
  | _ => true

/-- **`t` is the normal form of an irreducible pattern of `irrs` written out of order**, at a table
with a case that may keep the application (a sum's).  Such a case, evaluating a definition or a
sort condition on `t`, writes it back as `t`, in normal form, next to that pattern, so the search
does not evaluate it again (`evaluationMoves`). -/
def outOfOrder (T : GTheory Sig) (irrs : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .func f args =>
      match variantsOf T f args.length with
      | some V => V.cases.any (·.mayKeep) && irrs.any fun p => normPat T p == .func f args
      | none => false
  | _ => false

/-- **A graph source of the data is for applications of `f` in normal form**: a source whose
goal is `KU(f(…))` with the condition that the application is irreducible, as the entry of a
source table for such a symbol is (`tableGoals`).  Such a source applies at a use only where the
using context has that condition. -/
def sourceNeedsNormal (D : CriteriaData Sig) (f : Sig.FunSym) : Bool :=
  D.graphSources.any fun g => match g.goalAction? with
    | some (.KU (.func h _), _) => decide (h = f) && !g.normalMetas.isEmpty
    | _ => false

/-- **The split before a `KU t` is chased by the rules**: `variants t t`, where `t` is, after
the context's definitions, an application of a symbol with a table of variants in the carrier
(`variantsOf`) that no irreducible pattern of the context denotes (`sameValue`), that the path
has not split yet (`Memo.variantSplit`), and whose split is bounded (`splitBounded`).  The split
is made where the table splits more than equations (`splitVariantsOf`) and does not leave one
case by the sorts of its arguments (`oneCase`), or where a graph source is for the symbol's
applications in normal form (`sourceNeedsNormal`).  So with such a source it is made also at a
table that leaves one case, and at a table the search splits otherwise on equations only
(`SymbolVariants.equationsOnly`, the head of a ground equation): its case that keeps the
application adds the condition `irreducible t`, which the source asks of the using context
(`GraphSource.goalAt`).

The rules that conclude `KU` read the head of `t`: a construction rule concludes an application
of its symbol, and a `coerce` the `KD` of `t`, from a chain that ends at a term of `t`'s head.
An application at a symbol the carrier does not normalize argument-wise stands for every normal
form of its instances: `Y^~x`, with `Y` a message the attacker sends, is `DH-neutral` where `Y`
is, and an exponentiation of the base of `Y` where that is one.  So every rule may conclude it,
and a chase of it by the rules has a case for each, most of them for terms that are no instance
of `t`.  Tamarin's `KU` goal is a term in normal form: the rule instance that brought it is a
variant of its rule, one per shape (N1).  The split gives `t` its shapes first, each as a case:
the cases where it rewrites say to what (`DH-neutral`, a part of an argument), and those where
it keeps its symbol mark it irreducible (`Constraint.irreducible`), against which the leaf test
closes at once the cases of the rules whose conclusion never has its head
(`irreducibleClash`). -/
def kuSplit? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (t : Sig.GTermPattern) : Option (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty || memo.variantSplit.any (·.1 == t) then none else
  let rc := readCtx ctx
  let defs := ctxDefs T rc
  let n := defs.length + 1
  let res := resolveN defs n
  match res t with
  | .func f args =>
      if (variantsOf T f args.length).isNone
          || ((splitVariantsOf T f args.length).isNone && !sourceNeedsNormal D f)
          || (irreducibles rc).any (fun p => match p with
              | .func _ _ => sameValue T (res t) (res p)
              | _ => false)
          || (oneCase T (closeUnderDefs defs n (atomMetas rc)) f args
            && !sourceNeedsNormal D f)
          || !splitBounded T (closeUnderDefs defs n (atomMetas rc)) (res t)
          -- a term that applies a destructor, or a symbol at another arity than its own, is not
          -- split (`Reduction.dataChecked`)
          || !(Reduction.variants t t).dataChecked
      then none
      else some (.variants t t)
  | _ => none

/-- **The moves for the attacker facts no source abstracts** (`rawAttackerMove?`), at the open
premises whose gate says so (`premiseGate`: an attacker fact whose chase is not deferred, or
`bounded` is false).  The search chases a `KU` so at most `rawChaseBound` times on a path, unless
`backstops` is false (the last tier, `goalTiers`); it always chases a `KD` premise, which a
chase of a `KU` leads to.  Where the `KU` is of an application with a table of variants, the
function splits it on them first (`kuSplit?`).  Where the `KU`'s logging is one a graph source
solves, the fact has no move of its own (`kuLoggedBySource`).
`next` is the supply of `ctx`.  Then the `KU` the context logs at a slot without a rule that no source solves
(`loggedKUGoals`), by the rules that log them (`rawLoggedKUMove?`), split on their variants
first, under the same bound. -/
def rawAttackerMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply) (bounded : Bool := true) (backstops : Bool := true) :
    List (Reduction Sig) :=
  let rawBounded := backstops && rawChaseBound ≤ memo.rawChases
  ((openPremises registry ctx).filterMap fun (F, s) =>
    if rawBounded && (match F with | .KU _ => true | _ => false) then none else
    if !(premiseGate registry D ctx memo F bounded backstops matches .noSource) then none else
    match rawAttackerMove? registry D ctx F s, F with
    | some r, .KU t =>
        match kuSplit? registry D ctx memo t with
        | some split => some split
        | none => if kuLoggedBySource registry D next ctx t s then none else some r
    | r?, _ => r?) ++
  -- the logged `KU` that no source solves, after the premises, under the same bound
  (if rawBounded then [] else (loggedKUGoals ctx (readCtx ctx)).filterMap fun (t, s) =>
    (rawLoggedKUMove? registry D ctx t s).map fun r => (kuSplit? registry D ctx memo t).getD r)

/-! ### The attacker moves of the later tiers, read once per node

The later tiers ask for the attacker moves three times at a node, with three pairs of flags
(`laterTierMoves`): bounded, unbounded, and without the backstops.  What `rawAttackerMoves` reads
of an open premise, but for the flags, is the same each time: the premise gate's two tests on
the context (`premiseGate`: the criteria split the `KU`, a node concludes the `KD`) and the
premise's move (`rawAttackerMove?`, `kuSplit?`, `kuLoggedBySource`); and each of these reads the
context's expansion and its definitions afresh, for every premise.  `rawView` reads them once per
node, the definitions only where a premise needs them, and `rawMovesOf` gives the moves for each
pair of flags (`rawMovesOf_eq`). -/

/-- `groupSplits` from the context's definitions, read once by the caller (`groupSplitsWith_eq`). -/
def groupSplitsWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (defs : Thunk (List (TermMetaId × Sig.GTermPattern))) (p : Sig.GTermPattern) : Bool :=
  if D.splitGroups.isEmpty then false else
  !(groupSplitAtoms registry D ctx (resolveN defs.get (defs.get.length + 1) p)).isEmpty

theorem groupSplitsWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) :
    groupSplitsWith registry D ctx (Thunk.mk fun _ => ctxDefs registry.theory ctx) p =
      groupSplits registry D ctx p :=
  rfl

/-- `splitsKU` on the expansion `ctx`, from its equations and its definitions, read once by the
caller for all the terms it asks about (`splitsKUWith_eq`). -/
def splitsKUWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (eqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (defs : Thunk (List (TermMetaId × Sig.GTermPattern))) (p : Sig.GTermPattern) : Bool :=
  match p with
  | .metaVar m =>
      !(D.transparent.isEmpty && D.unions.isEmpty) &&
        (eqs.any fun (a, b) => a.metas.contains m || b.metas.contains m) &&
        let r := resolveN defs.get (defs.get.length + 1) p
        transparentApp registry D r || unionApp D r || groupSplitsWith registry D ctx defs r
  | p => transparentApp registry D p || unionApp D p || groupSplitsWith registry D ctx defs p

theorem splitsKUWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) :
    splitsKUWith registry D (readCtx ctx) (eqTermList (readCtx ctx))
        (Thunk.mk fun _ => ctxDefs registry.theory (readCtx ctx)) p = splitsKU registry D ctx p :=
  rfl

/-- The `KD` terms the nodes of `ctx` conclude, in context order. -/
def kdConclusions (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.flatMap fun c => match c with
    | .node _ n => n.conclusions.filterMap fun F => match F with
      | .KD u => some u
      | _ => none
    | _ => []

/-- `kdConcludedIn` from the terms the context's nodes conclude and its definitions, read once by
the caller for all the terms it asks about (`kdConcludedWith_eq`). -/
def kdConcludedWith (concluded : List Sig.GTermPattern)
    (defs : Thunk (List (TermMetaId × Sig.GTermPattern))) (t : Sig.GTermPattern) : Bool :=
  if concluded.isEmpty then false else
  let res := resolveN defs.get (defs.get.length + 1)
  concluded.any fun u => res u == res t

theorem kdConcludedWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (t : Sig.GTermPattern) :
    kdConcludedWith (kdConclusions ctx) (Thunk.mk fun _ => ctxDefs registry.theory (readCtx ctx)) t =
      kdConcludedIn registry ctx t :=
  rfl

/-- `premiseGate` from its two tests on the context, `split` (the criteria split the `KU`) and
`concluded` (a node concludes the `KD`), with `wide` as it passes it to `Memo.chaseGate`
(`premiseGate_eq`). -/
def premiseGateOf (split concluded : Bool) (memo : Memo Sig) (F : GFactPattern Sig)
    (wide bounded backstops : Bool) : PremiseGate :=
  if split then .split else
  if concluded then .chased else
  match memo.chaseGate F (wide := wide) bounded backstops with
  | .chase => if isAttackerFact F then .noSource else .chase
  | g => g

theorem premiseGate_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (F : GFactPattern Sig) (bounded backstops : Bool) :
    premiseGate registry D ctx memo F bounded backstops =
      premiseGateOf (match F with | .KU t => splitsKU registry D (readCtx ctx) t | _ => false)
        (match F with | .KD t => kdConcludedIn registry ctx t | _ => false) memo F
        (!registry.theory.constructorStructural) bounded backstops :=
  rfl

/-- `rawAttackerMove?` with the context's expansion `rc`, its definitions `defs`, their fresh
metavariables `fm` (`freshMetasR`) and the criteria's split `splits` (`splitsKU`), read once by
the caller (`rawAttackerMoveWith_eq`). -/
def rawAttackerMoveWith (ctx rc : Ctx Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (fm : Thunk (List TermMetaId)) (splits : Sig.GTermPattern → Bool)
    (pos : Thunk (PositionView Sig)) (F : GFactPattern Sig) (slot : TimeMetaId) : Option (Reduction Sig) :=
  let n := defs.length + 1
  let res := resolveN defs n
  let concluded := fun (t : Sig.GTermPattern) => ctx.any fun c => match c with
    | .node _ n => n.conclusions.any fun F => match F with
      | .KD u => res u == res t
      | _ => false
    | _ => false
  match F with
  | .KD t => if concluded t then none else (openPositionIn pos F slot).map (.solvePremise slot ·)
  | .KU t =>
      if unconstrainedMeta defs n fm.get t || publicName defs n t || splits t then none
      else
        match res t with
        | .const _ => none
        | _ => (loggedKUBefore? ctx rc res t slot).map fun (p, t') => .solveAction p (.KU t')
  | _ => none

theorem rawAttackerMoveWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) :
    rawAttackerMoveWith ctx (readCtx ctx) (ctxDefs registry.theory (readCtx ctx))
        (Thunk.mk fun _ => freshMetasR (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx))
        (splitsKU registry D (readCtx ctx)) (positionView ctx) F slot =
      rawAttackerMove? registry D ctx F slot :=
  rfl

/-- `rawLoggedKUMove?` with what `rawAttackerMoveWith` reads, read once by the caller
(`rawLoggedKUMoveWith_eq`). -/
def rawLoggedKUMoveWith (defs : List (TermMetaId × Sig.GTermPattern))
    (fm : Thunk (List TermMetaId)) (splits : Sig.GTermPattern → Bool)
    (t : Sig.GTermPattern) (s : TimeMetaId) : Option (Reduction Sig) :=
  let n := defs.length + 1
  let res := resolveN defs n
  if unconstrainedMeta defs n fm.get t || publicName defs n t || splits t then none
  else
    match res t with
    | .const _ => none
    | _ => some (.solveAction s (.KU t))

theorem rawLoggedKUMoveWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId) :
    rawLoggedKUMoveWith (ctxDefs registry.theory (readCtx ctx))
        (Thunk.mk fun _ => freshMetasR (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx))
        (splitsKU registry D (readCtx ctx)) t s =
      rawLoggedKUMove? registry D ctx t s :=
  rfl

/-- `kuSplit?` with the context's expansion `rc` and its definitions `defs`, read once by the
caller (`kuSplitWith_eq`). -/
def kuSplitWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (rc : Ctx Sig)
    (defs : List (TermMetaId × Sig.GTermPattern)) (memo : Memo Sig) (t : Sig.GTermPattern) :
    Option (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty || memo.variantSplit.any (·.1 == t) then none else
  let n := defs.length + 1
  let res := resolveN defs n
  match res t with
  | .func f args =>
      if (variantsOf T f args.length).isNone
          || ((splitVariantsOf T f args.length).isNone && !sourceNeedsNormal D f)
          || (irreducibles rc).any (fun p => match p with
              | .func _ _ => sameValue T (res t) (res p)
              | _ => false)
          || (oneCase T (closeUnderDefs defs n (atomMetas rc)) f args
            && !sourceNeedsNormal D f)
          || !splitBounded T (closeUnderDefs defs n (atomMetas rc)) (res t)
          || !(Reduction.variants t t).dataChecked
      then none
      else some (.variants t t)
  | _ => none

theorem kuSplitWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (t : Sig.GTermPattern) :
    kuSplitWith registry D (readCtx ctx) (ctxDefs registry.theory (readCtx ctx)) memo t =
      kuSplit? registry D ctx memo t := by
  rfl

/-- **An open premise as `rawAttackerMoves` reads it, whatever its flags**: the premise `fact` at
`slot`, the premise gate's two tests on the context (`premiseGateOf`), and the move the function
gives it where the gate lets it through, computed where some flags ask for it. -/
structure RawPremise (Sig : GProtocolSignature) where
  fact : GFactPattern Sig
  slot : TimeMetaId
  split : Bool
  concluded : Bool
  move : Thunk (Option (Reduction Sig))

/-- **The context as `rawAttackerMoves` reads it, whatever its flags**: its open premises
(`RawPremise`) and the moves for the `KU` it logs that no source solves, read once for every pair
of flags (`rawMovesOf_eq`).  `facts` are the open premises (`openPremises`) and `pos` the
context's `PositionView`, read once by the caller. -/
structure RawView (Sig : GProtocolSignature) where
  premises : List (RawPremise Sig)
  logged : Thunk (List (Reduction Sig))

/-- `rawAttackerMoves`' reading of `ctx`, whose supply is `next`, on the path whose bookkeeping
is `memo`, with its open premises `facts`. -/
def rawView (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (facts : List (GFactPattern Sig × TimeMetaId)) (pos : Thunk (PositionView Sig)) :
    RawView Sig :=
  let rc := readCtx ctx
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs registry.theory rc
  let fm : Thunk (List TermMetaId) :=
    Thunk.mk fun _ => freshMetasR defs.get (defs.get.length + 1) rc
  let rc2 := readCtx rc
  let eqs := eqTermList rc2
  let defs2 : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs registry.theory rc2
  let concluded := kdConclusions ctx
  { premises := facts.map fun (F, s) =>
      { fact := F, slot := s,
        split := match F with
          | .KU t => splitsKUWith registry D rc2 eqs defs2 t
          | _ => false,
        concluded := match F with
          | .KD t => kdConcludedWith concluded defs t
          | _ => false,
        move := Thunk.mk fun _ =>
          match rawAttackerMoveWith ctx rc defs.get fm (splitsKUWith registry D rc2 eqs defs2) pos
            F s, F with
          | some r, .KU t =>
              match kuSplitWith registry D rc defs.get memo t with
              | some split => some split
              | none => if kuLoggedBySource registry D next ctx t s then none else some r
          | r?, _ => r? },
    logged := Thunk.mk fun _ => (loggedKUGoals ctx rc).filterMap fun (t, s) =>
      (rawLoggedKUMoveWith defs.get fm (splitsKUWith registry D rc2 eqs defs2) t s).map fun r =>
        (kuSplitWith registry D rc defs.get memo t).getD r }

/-- **The attacker moves for the flags `bounded` and `backstops`** from `rawAttackerMoves`'
reading of the context (`rawView`), with `wide` as `premiseGate` passes it: `rawAttackerMoves`'
moves (`rawMovesOf_eq`). -/
def rawMovesOf (v : RawView Sig) (memo : Memo Sig) (wide bounded backstops : Bool) :
    List (Reduction Sig) :=
  let rawBounded := backstops && rawChaseBound ≤ memo.rawChases
  (v.premises.filterMap fun p =>
    if rawBounded && (match p.fact with | .KU _ => true | _ => false) then none else
    if !(premiseGateOf p.split p.concluded memo p.fact wide bounded backstops matches .noSource)
    then none else p.move.get) ++
  (if rawBounded then [] else v.logged.get)

theorem rawMovesOf_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply)
    (bounded backstops : Bool) :
    rawMovesOf (rawView registry D ctx memo next (openPremises registry ctx) (positionView ctx)) memo
        (!registry.theory.constructorStructural) bounded backstops =
      rawAttackerMoves registry D ctx memo next bounded backstops := by
  unfold rawMovesOf rawView rawAttackerMoves
  simp only [List.filterMap_map]
  congr 1

/-- `producerMoves` after its gate: the chases of the facts `allowed`, at their open positions in
the context whose `PositionView` is `pos`, in `producerMoves`' order
(`producerMoves_eq_filtered`). -/
def producerMovesFiltered (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (pos : Thunk (PositionView Sig)) (allowed : List (GFactPattern Sig × TimeMetaId)) :
    List (Reduction Sig) :=
  let (frFacts, rest) := allowed.partition fun (F, _) =>
    match F with | .Fr _ => true | _ => false
  let rest := if registry.theory.constructorStructural then rest
    else (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => true | _ => false)
      ++ (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => false | _ => true)
  (rest ++ frFacts).filterMap fun (F, s) => (openPositionIn pos F s).map (.solvePremise s ·)

theorem producerMoves_eq_filtered (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx : Ctx Sig) (memo : Memo Sig) (bounded backstops : Bool) :
    producerMoves registry D ctx memo bounded backstops =
      producerMovesFiltered registry (positionView ctx)
        ((openPremises registry ctx).filter fun (F, _) =>
        premiseGate registry D (readCtx ctx) memo F bounded backstops matches .chase) :=
  rfl

/-- `producerMoves` with the open premises `facts` (`openPremises`), read once by the caller, and
its gate read for the facts it lets through only: a protocol fact whose chase `Memo.chaseGate`
allows (`producerMovesWith_eq`).  The gate's tests on the context are on attacker facts, which it
never chases. -/
def producerMovesWith (registry : GRuleRegistry Sig) [RegistryCarrier registry] (memo : Memo Sig)
    (facts : List (GFactPattern Sig × TimeMetaId)) (pos : Thunk (PositionView Sig))
    (bounded : Bool := true) (backstops : Bool := true) : List (Reduction Sig) :=
  producerMovesFiltered registry pos (facts.filter fun (F, _) =>
    !isAttackerFact F && (memo.chaseGate F (wide := !registry.theory.constructorStructural)
      bounded backstops matches .chase))

/-- `premiseGate` chases a fact exactly where it is no attacker fact and the path's bookkeeping
allows its chase. -/
theorem premiseGate_chase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (F : GFactPattern Sig) (bounded backstops : Bool) :
    (premiseGate registry D ctx memo F bounded backstops matches .chase) =
      (!isAttackerFact F && (memo.chaseGate F (wide := !registry.theory.constructorStructural)
        bounded backstops matches .chase)) := by
  unfold premiseGate
  generalize memo.chaseGate F (!registry.theory.constructorStructural) bounded backstops = g
  cases F <;> cases g <;> dsimp only <;> (try rfl) <;> rename_i t <;>
    by_cases h1 : (splitsKU registry D (readCtx ctx) t = true) <;>
    by_cases h2 : (kdConcludedIn registry ctx t = true) <;> simp [h1, h2, isAttackerFact]

theorem producerMovesWith_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (bounded backstops : Bool) :
    producerMovesWith registry memo (openPremises registry ctx) (positionView ctx) bounded
        backstops =
      producerMoves registry D ctx memo bounded backstops := by
  rw [producerMoves_eq_filtered]
  unfold producerMovesWith
  congr 1
  apply List.filter_congr
  rintro ⟨F, s⟩ -
  exact (premiseGate_chase registry D (readCtx ctx) memo F bounded backstops).symm

/-- **The collision of the consumers of `top` adds an equation**: the checker finds two slots whose
nodes consume an instance of `top` (`collideSlots`), and the context does not have the equation of
the first two.  Where it does not, the checker refuses the collision
(`checkConsumerCollideReduction`), or its one case adds no constraint, and the search does not
take it (`collisionCases`: the equation is a formula, which the context's expansion has exactly
where the context has it, and the syntactic closer reads a context as a set of constraints, so it
prunes that case only where it closes the context itself, which the step's leaf test has
excluded). -/
def collideAdds (T : GTheory Sig) (top : GFactPattern Sig) (off : Nat) (ctx : Ctx Sig) :
    Bool :=
  match collideSlots top off ctx with
  | s :: rest =>
      match (rest.filter (· ≠ s)).head? with
      | some t => !ctx.contains ((Constraint.eqIdx s t).toNormal T)
      | none => false
  | [] => false

/-- `consumerCollide` for two consumed instances of one linear fact (premises of nodes), at
distinct slots, whose lineage bottoms at a fresh name they share.  Skipped for
constructor-structural carriers (free, or destructor equations only), where `chainUnique`
reads the nonce off the actions directly.

With `substituted`, the context has its definitions substituted (`substitutionMove?`), so an
argument of a consumed fact may be the application a metavariable was defined as, `'g'^~x` for
`?X`, where the fact as the step consumed it had the metavariable.  The lineage is then that of
the fact with such arguments as metavariables again (`lineageFact`).  The lineage is read from
`first` (the lineage table, `LineageTable.first`, or its computation, `lineageFirst`).  A
collision the search would not take, the checker refusing it or its case adding nothing, is not
proposed (`collideAdds`).  The chain's metavariables are named from the supply `next` of the
context up.  None with `tamarin` (`Heuristic.tamarinLineage`): Tamarin has no such move. -/
def consumerCollideMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (first : GFactPattern Sig → Nat → Option (Nat × List (Nat × Nat)))
    (ctx : Ctx Sig) (next : Supply)
    (substituted : Bool := false) (tamarin : Bool := false) : List (Reduction Sig) :=
  if tamarin || registry.theory.constructorStructural then [] else
  let prems := ctx.flatMap fun c => match c with
    | .node s n => n.consumed.filterMap fun F => if F.isLinear then some (F, s) else none
    | _ => []
  let off := next.term
  -- the two consumed facts must already share a metavariable at one argument position:
  -- the collision needs a common nonce, and this keeps the chain search off most nodes
  let args : GFactPattern Sig → List Sig.GTermPattern := fun F => match F with
    | .ProtoFact _ as => as
    | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => [t]
  let sharesMeta := fun (F G : GFactPattern Sig) =>
    (List.zip (args F) (args G)).any fun (p, q) => match p, q with
      | .metaVar a, .metaVar b => a == b
      | _, _ => false
  let found := prems.filterMap fun (F, s) =>
    if prems.any (fun (G, t) => t ≠ s && G.sameHead F && sharesMeta F G) then
      let F := lineageFact registry substituted off F
      (first F off).map fun (mval, tail) =>
        let top := generalizeExcept ⟨mval⟩ off F
        ((mval, top), Reduction.consumerCollide (.metaVar ⟨mval⟩)
          (top :: buildChainF registry off top tail) off)
    else none
  ((dedupFirst found).filter fun m => collideAdds registry.theory m.1.2 off ctx).map (·.2)

theorem mem_of_mem_dedupFirst {α β : Type} [BEq α] {x : α × β} :
    ∀ {seen : List α} {l : List (α × β)}, x ∈ dedupFirstAux seen l → x ∈ l
  | _, [], h => by simp [dedupFirstAux] at h
  | seen, (a, b) :: rest, h => by
      simp only [dedupFirstAux] at h
      split at h
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirst h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_mem_dedupFirst h)

/-- **Every move of `consumerCollideMoves` is a `consumerCollide`.** -/
theorem consumerCollideMoves_shape {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {first : GFactPattern Sig → Nat → Option (Nat × List (Nat × Nat))} {ctx : Ctx Sig}
    {next : Supply} {substituted tamarin : Bool} {r : Reduction Sig}
    (h : r ∈ consumerCollideMoves registry first ctx next substituted tamarin) :
    ∃ nPat chain off, r = .consumerCollide nPat chain off := by
  unfold consumerCollideMoves at h
  split at h
  · cases h
  · dsimp only at h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨F, s⟩, -, hx⟩ := List.mem_filterMap.mp
      (mem_of_mem_dedupFirst (List.mem_filter.mp hx).1)
    dsimp only at hx
    obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.mp hx
    obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨_, _, _, rfl⟩

/-- `splitEq a b` for two fresh-sorted metavariables of an equation the open comparison
cannot settle, not yet known equal or distinct: a binary counterpart of Tamarin's split on
the unifiers of an equation between terms over nonces (used when `splitAtoms` has too
many nonces).  Only an equation whose sides are fully resolved to fresh names qualifies,
so a split happens once both sides are known.  So does a sort condition on a term of a group
the carrier records, on its fresh metavariables and on its public ones, `~a·~b·~c⁻¹`,
`~a ⊕ <~b, ~c> ⊕ <~d, ~e>` sorted fresh, `~a ⊕ ~b ⊕ $c` sorted public or `~a ⊕ $b ⊕ $c` sorted
fresh: where they are pairwise distinct the closers refute it (`atomDistinctClash`,
`atomConflict`).  Skipped for
constructor-structural carriers (free, or destructor equations only), where equations decompose
instead.  So does a logged `KU` of a product or an inverse over fresh names with two atoms
counted with opposite signs: the product split reads an atom only where those that may cancel
it are known apart (`splitPatternAtoms`).  So do the fresh names among the summands of the sum
and the key of a node of the deconstruction of xor, which `kdUnadmittedKey` reads. -/
def splitEqMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let raw := ctx
  let ctx := readCtx ctx
  if registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let pubs := pubMetasR defs n ctx
  let neqs := negEqs ctx
  let decided := fun (a b : TermMetaId) =>
    decide (resolveN defs n (.metaVar a) = resolveN defs n (.metaVar b))
      || knownDistinct defs n neqs a b
  let pairsOf := fun (ms : List TermMetaId) =>
    ms.flatMap fun a => (ms.filter (fun b => a.val < b.val && !decided a b)).map fun b => (a, b)
  let pairs := (ctxEqPairs registry.theory ctx).flatMap fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    if openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || l'.freshCeil != 0 || r'.freshCeil != 0 then []
    else pairsOf ms
  let sorted := (sortConds ctx).flatMap fun c =>
    let p := resolveN defs n (condPattern c)
    if !registry.theory.groups.any (groupShaped · p) || p.freshCeil != 0 then []
    else pairsOf (p.metas.eraseDups.filter (fresh.contains ·))
      ++ pairsOf (p.metas.eraseDups.filter (pubs.contains ·))
  -- a logged `KU` of a product or an inverse of fresh names, in a group with an inverse: two of
  -- its atoms counted with opposite signs, which may cancel, so that the product split can not
  -- read either (`splitPatternAtoms`); Tamarin's unification identifies them or keeps them apart
  let products := (observedList ctx).flatMap fun (A, _) => match A with
    | .KU t =>
        let p := resolveN defs n t
        registry.theory.groups.flatMap fun G =>
          let us := (G.atomsP p).eraseDups
          let ms := us.filterMap fun u => match u with
            | .metaVar m => some m
            | _ => none
          if G.inv.isNone || !groupHeadedP G p || ms.length != us.length ||
              !(ms.all (fresh.contains ·)) then []
          else ms.flatMap fun a => (ms.filter fun b => a.val < b.val && !decided a b &&
            decide (patCoeff G (.metaVar a) p * patCoeff G (.metaVar b) p < 0)).map fun b => (a, b)
    | _ => []
  -- the fresh names among the summands of the sum and of the key of a `d_xor_0` node, in a group
  -- of elements their own inverses: whether two are equal decides whether the key is admitted
  -- (`Xor.unadmittedKey`), as Tamarin's unification of the key with the sum's summands does
  let xorKeys := registry.theory.groups.flatMap fun G =>
    if G.inv.isSome then [] else
    raw.flatMap fun c => match c with
      | .node _ nd =>
          if decide (nd.rule.rule = AttackerRules.kdTheoryRule Sig G.op 0) then
            pairsOf ((Theories.Xor.psummands G.op G.unit (resolveN defs n (nd.σ ⟨0⟩)) ++
                Theories.Xor.psummands G.op G.unit (resolveN defs n (nd.σ ⟨1⟩))).filterMap
              fun q => match q with
                | .metaVar x => if fresh.contains x then some x else none
                | _ => none).eraseDups
          else []
      | _ => []
  (pairs ++ sorted ++ products ++ xorKeys).eraseDups.map fun (a, b) => .splitEq a b

/-- The most nonces `splitAtoms` splits an equation on (its cases grow as the Bell numbers;
beyond this the binary `splitEq` takes over). -/
def maxSplitAtoms : Nat := 6

/-- `splitAtoms l r` for each equation of the context whose sides, after substituting the
definitions, still differ under the open comparison and are over metavariables sorted fresh, or
fresh and public where the carrier is generic and the sides apply no destructor, with at most
`maxSplitAtoms` of them and of the names that may join them (`nameTable`); or are split at a union
with at most `maxSplitAtoms` elements on the side that is distributed (`unionSide?`).  Where a
group heads a side, the equation is split here only over fresh-sorted metavariables and no name:
the split of two of its atoms (`groupAtomMoves`) separates the rest.  The splits that join a
public metavariable or a name are offered only where no other is. -/
def splitAtomsMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let pub := pubMetasR defs n ctx
  -- `some true` for a split over fresh-sorted metavariables and no name, or at a union;
  -- `some false` for one that joins public metavariables or names; `none` for no split
  let rank : Sig.GTermPattern × Sig.GTermPattern → Option Bool := fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    let sp := splitsPublic fresh l' r'
    let tbl := nameTable sp l' r'
    let grouped := registry.theory.groups.any fun G => G.headed l' || G.headed r'
    if openEq registry.theory l' r' then none
    else if ms.all (fun m => fresh.contains m || pub.contains m)
        && (!sp || (l'.constructorOnly && r'.constructorOnly && registry.theory.generic))
        && (!grouped || (!sp && tbl.isEmpty))
        && decide (ms.length + tbl.length ≤ maxSplitAtoms) then some (!sp && tbl.isEmpty)
    else match unionSide? registry.theory fresh pub l' r' with
      | some (u, _, r) => if decide ((unionParts u r).length ≤ maxSplitAtoms) then some true
          else none
      | none => none
  let eqs := (ctxEqPairs registry.theory ctx).eraseDups
  let plain := eqs.filter (rank · == some true)
  (if plain.isEmpty then eqs.filter (rank · == some false) else plain).map fun (l, r) =>
    .splitAtoms l r

/-- The **chase** moves, in priority order.  **The ranking is this
concatenation** — reorder the lines to experiment.  The saturation families
(`freshUnique`/`chainUnique`/`nodeEq`/`decomposeTermEq`/
`rewriteObserved`) are NOT chase moves: applied blindly they feed each other
(each rewrite spawns new pair-equations spawning new rewrites), so they live
in the closing-suffix pipeline below, mirroring the hand plans'
discipline; the collisions among them are also taken before any chase move, where they end
(`collisionMoves`).

The order:
* a `⊥` of the context first, closed by its instance with no binding (`falsumMoves`): it has no
  case, so it is an immediate win, as Tamarin's contradiction `FormulasFalse` closes the system
  before any goal;
* then the chain goals (`chainMoves`), as Tamarin ranks them;
* then formula moves: Tamarin's simplifier splits conjunctions and opens existentials at once,
  and ranks a disjunction right after the chain goals;
* then the goal's own constraints: the action goals (their origins), a `KU` of a fresh
  value among them (`kuDiscipline`), then the premises (`producerMoves`);
* then the other origins on `KU`;
* then the moves on what instances added;
* last, the disjunctions instances left whose split genuinely branches (`deferSplit`).
Within each class, moves come in context order, newest first.

This is not yet Tamarin's smart ranking (`smartRanking` in
`Theory/Constraint/Solver/ProofMethod.hs`), which sorts goals by class (`sortDecisionTree`):
chain goals, disjunctions, the protocol's premises, its action goals, `In` premises, then the
`KU` goals, a fresh value's among the first; and by age, oldest first, only within a class.  In
Tamarin every constraint-solving step is complete, so the order of goals can change only the
size of a proof and whether the search terminates, never whether a proof exists.  A goal that
this search proves under one order but not under another therefore shows that its sources or
closers are still incomplete on the path the other order takes.  The departures below are
temporary workarounds for that incompleteness, not design choices; the ranking is to be
re-evaluated, and ideally returned to Tamarin's order, once the completeness work (exact
sources, chain goals, a solved-form theorem) lands.  Measured on the corpus's certified goals,
each departure undone on its own (step counts of the synthesized plans; for a failure, where
measured, the dead end its report names, `SearchGoals`):
* **A fresh value's `KU` with the action goals, before the premises.**  In Tamarin's position,
  after the protocol's and the `In` premises and before the other `KU` goals, nothing fails,
  but the guided nonce-secrecy leaves of `TacticShowcase` grow from 22 and 21 steps to 36 and
  53, a `certify_leaf` leaf of `InteractiveRefutation` from 56 to 141, and `secrecy_KU` from 52
  to 56.
  After every premise, `KU` premises included, as this search ranked it before,
  `secrecy_KU_ordered` fails, at the chase bound on the `Fr` of a third `initA`, and so does
  `secrecy_KU_ordered_honest`: at the last-resort bound on `KU(h(n))` with `secrecy_KU` seeded,
  at the chase bound without; `secrecy_KU` grows from 52 to 91 and `Equalities.secrecy_KU_eq`
  from 55 to 92.  (These failures were first recorded as a missing source for `KU` of a public
  name; that was the earlier report, which named any attacker fact without a source.  `KU` of a
  public name is a trivial goal, as in Tamarin, and the dead ends are the search's bounds.)
* **The action goals before the protocol's premises.**  With the protocol's premises first
  nothing fails; the first guided nonce-secrecy leaf grows from 22 to 36 steps, DH's
  `iAgreementInit_base` from 89 to 90 and `iAgreementResp_base` from 116 to 117.  With every
  premise first, `KU` premises included, `secrecy_KU_ordered` and `secrecy_KU_ordered_honest`
  fail too, the other guided leaf grows from 21 to 53, `iAgreementInit_base` to 94 and
  `iAgreementResp_base` to 121.
* **Moves on what instances added after the other origins on `KU`, and newest first within a
  class.**  Without the tier nothing fails, but `secrecy_KU_ordered_honest` grows from 27 to 51
  steps (the responder's agreement with `first_message_KU` seeded shrinks from 27 to 25).  Oldest
  first within each class, as Tamarin orders by age, `secrecy_KU_ordered` and
  `secrecy_KU_ordered_honest` fail, with and without `secrecy_KU` seeded, at the last-resort
  bound on `KU(h(n))`, the hashed nonce, and the others grow:
  `iAgreementInit_base` from 89 to 115, `iAgreementResp_base` from 116 to 124, `secrecy_KU` from
  52 to 83, the guided leaves from 22 and 21 to 46 and 49 (nonce secrecy shrinks from 88 to 84).
* **A disjunction an instance left that genuinely branches split last.**  Split right after the
  chain goals, as Tamarin ranks it, nothing fails, but the responder's agreement with
  `first_message_KU` seeded grows from 27 steps to 53: a split taken early is paid for once per
  branch by every later step.
With Tamarin's order for the premises, the action goals and the `KU` goals at once, nothing
fails, and the plans are those of the first item's Tamarin position, except DH's two injective
agreements, one step larger each.

For the step case of a proof by induction, the default heuristic undoes the last two departures
for the instances of the induction hypothesis (`Heuristic.induction`): with them, the search of a
step case follows the earlier sessions' `KU` goals instead of the actions the hypothesis's branch
adds, and regresses through them, which the hypothesis is there to stop (NSLPK3's `types`,
`Tamalean/Test/Tactics/TraceInduction.lean`). -/
def chaseMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) : List (Reduction Sig) :=
  -- a disjunction an instance left that genuinely branches waits (`deferSplit`)
  let (late, early) :=
    (formulaMoves registry.theory ctx memo).partition (deferSplit registry next ctx memo)
  -- origins on `KU` as Tamarin ranks them (`kuDiscipline`)
  let (origins, freshKU, kuOrigins) :=
    kuDiscipline registry ctx
      (actionOriginMoves (kuSettled registry D ctx) ctx (kdForbidden D)
        (bySource := fun t s => sourceApplies registry D next ctx s t))
  let main :=
    origins
    ++ freshKU
    ++ producerMoves registry D ctx memo
  -- moves on what an instance led to come after the goal's own
  let (derivedMoves, goalMoves) := main.partition (memo.derivedTarget ctx)
  falsumMoves ctx ++ chainMoves registry ctx ++ early ++ goalMoves ++ kuOrigins ++ derivedMoves
    ++ late

/-- The context has taken no step yet: it holds the goal's own constraints (observations,
formulas, term conditions) and nothing a protocol or attacker step added. -/
def beforeFirstStep (ctx : Ctx Sig) : Bool :=
  let ctx := readCtx ctx
  ctx.all fun c => match c with
    | .formula _ | .termCondition _ => true
    | _ => false

/-- **A part of an equation that hides a definition the evaluation or the group solution reads**:
a metavariable facing an application of a symbol with a table the search splits on
(`splitVariantsOf`) or of a symbol of a group the carrier records (`SymbolGroup.headed`), in either
orientation, whose equation the context `ctx` (an expansion) does not have as it stands.  The
definitions read it off the equation it is part of (`ctxEqPairs`), but the evaluation of a
definition (`defVariants`) replaces the definition's own equation, and the group solution
(`groupSolveMove?`) solves only the context's equations as they stand. -/
def hidesDefinition (T : GTheory Sig) (ctx : Ctx Sig) (p q : Sig.GTermPattern) : Bool :=
  match p, q with
  | .metaVar _, .func h as | .func h as, .metaVar _ =>
      ((splitVariantsOf T h as.length).isSome || T.groups.any (·.headed (.func h as)))
        && !ctx.contains (Constraint.eqTerm p q) && !ctx.contains (Constraint.eqTerm q p)
  | _, _ => false

/-- **The equations between pairs to decompose past the first step**: `decomposeTermEq l r` for an
equation of the context `ctx` (an expansion) between two applications of one symbol at one arity
that the checker decomposes (`sharpTermGate`: a symbol at which the carrier normalizes
argument-wise, any constructor over a structural carrier), where

* an equation of two different arguments is not in the context, as it stands: every context the
  search reaches is in normal form (`OpenReachable.normal`), and the arguments of an equation in
  normal form between applications of an argument-wise symbol are normal forms
  (`toNormal_eqTerm_arg`), so the checker writes that equation as it stands, and the test is the
  search's progress test (`progresses`) on the case the checker would build, without normalizing
  a term;
* and the equation, split along argument-wise heads as the definitions read it (`alignArgwise`),
  hides a definition the evaluation or the group solution reads (`hidesDefinition`).

Tamarin keeps no equation between pairs: it solves an equation by unification where it adds it,
and solves the equation store again after every substitution (`solveTermEqs`, the store's
`simp`).  Here a substitution makes one: `?5 = <?0, ?1>` next to `?5 = <exp(?2, ?3), ?4>` becomes
`<exp(?2, ?3), ?4> = <?0, ?1>`.  The definitions read `?0 = exp(?2, ?3)` off it, but the
evaluation of a definition replaces the definition's own equation, which only the decomposition
writes.  Likewise `<?2·?3, ?1> = <?0, ?1>` defines `?0` by a product, and the group solution
solves only an equation the context has as it stands, here `?2·?3 = ?0`, for `?3`; its solution
is then substituted (`skippedSolutionMove?`).  Every other such equation is left as it is: the definitions read through it already, and
a decomposition adds the equations of the arguments next to it (`decomposeTermEq`), where
Tamarin's unification replaces it.  Decomposing every one, level by level, made the contexts of
WireGuard's searches grow, and their searches slower. -/
def argwiseEquationMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  (eqTermList ctx).filterMap fun (l, r) =>
    match l, r with
    | .func f as, .func g bs =>
        if f = g && as.length == bs.length && sharpTermGate registry (.func f as)
            && (as.zip bs).any (fun (a, b) =>
              a != b && !ctx.contains (Constraint.eqTerm a b))
            && (alignArgwise registry.theory.argwise alignDepth l r).any (fun (p, q) =>
              hidesDefinition registry.theory ctx p q)
        then some (.decomposeTermEq l r) else none
    | _, _ => none

/-- **The goal's equations, solved first.**  Before the first step, the equations of the
context — its antecedent's `s = t`, and those the negated consequent or an instance adds —
are applied to its observations, as Tamarin's simplifier solves the equations of a constraint
system by unification and substitutes the unifier before it solves any goal: an equation
between same-headed constructor applications is decomposed (`decomposeTermEq`), and an
observation is rewritten along an equation that defines a metavariable (one of `ctxDefs`,
which are acyclic), toward the definition (`rewriteObserved`).  Past the first step, an
equation between two applications of one symbol at which the carrier normalizes argument-wise
that is not decomposed yet, and that hides a definition the evaluation or the group solution
reads, is decomposed (`argwiseEquationMoves`), as Tamarin's equation store splits an equation
between pairs after every substitution.  A context without equations has none of these moves. -/
def equationMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  if !beforeFirstStep ctx then argwiseEquationMoves registry ctx else
  let eqs := eqTermList ctx
  if eqs.isEmpty then [] else
  let defs := ctxDefs registry.theory ctx
  let rewrites := (observedList ctx).flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      let defines := fun (p q : Sig.GTermPattern) => match p with
        | .metaVar m => defs.contains (m, q)
        | _ => false
      let oriented : Option (Sig.GTermPattern × Sig.GTermPattern) :=
        if defines a b then some (a, b) else if defines b a then some (b, a) else none
      match oriented with
      | some (src, dst) =>
          if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst) else none
      | none => none
  decomposeTermEqMoves ctx ++ rewrites

/-! ## Equations solved by the variants of a symbol

An equation that the closers neither refute nor solve, and whose side is an application of a
symbol with a table of variants in the carrier (`GTheory.variants`; Diffie–Hellman's
exponentiation), is solved as Tamarin solves it: by the variants of the application, with the
normal-form condition (`Reduction.variants`), and then by decomposing an equation between two
irreducible applications of one symbol (`Reduction.irreducibleEq`).  An equation that no table
reaches (Diffie–Hellman's between exponents: `mult`, `inv`, `one`) is one for the group the
carrier records (below).

The moves are proposed where the search has no other move (`acceptedMoves`), so a search that
finds a proof without them takes the steps it took before, and a carrier without tables gets
none. -/

/-- The irreducible pattern of the context that `t` denotes, after the definitions `res`. -/
def irreducibleCover (T : GTheory Sig) (irrs : List Sig.GTermPattern)
    (res : Sig.GTermPattern → Sig.GTermPattern) (t : Sig.GTermPattern) :
    Option Sig.GTermPattern :=
  irrs.find? fun p => match p with
    | .func _ _ => sameValue T (res t) (res p)
    | _ => false

/-- **The context has the equation of `a` and `b` already**, after the definitions `res`: the
two are one pattern there or the open comparison equates them, or they are the sides, in either
order, of an equation of `ctx`. -/
def heldEq (T : GTheory Sig) (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (a b : Sig.GTermPattern) : Bool :=
  res a == res b || openEq T (res a) (res b) || ctx.any fun c => match c with
    | .formula (.atom true (.mEq p q)) =>
        (res p == res a && res q == res b) || (res p == res b && res q == res a)
    | _ => false

mutual

/-- **The applications at which the occurs check stops on its way to `?x`** in a pattern: the
check follows `?x` below the symbols of `argwise` and below the applications among `irrs`
(`GTermPattern.occursInside`), and stops at an application that is neither and has `?x` inside. -/
def occursStops (argwise : Sig.FunSym → Bool) (irrs : List Sig.GTermPattern) (x : TermMetaId) :
    Sig.GTermPattern → List Sig.GTermPattern
  | .metaVar _ | .fresh _ | .const _ => []
  | .func f args =>
      if argwise f || irrs.contains (.func f args) then occursStopsList argwise irrs x args
      else if (GTermPattern.func f args).metas.contains x then [.func f args] else []

/-- `occursStops` in each of the patterns, one after the other. -/
def occursStopsList (argwise : Sig.FunSym → Bool) (irrs : List Sig.GTermPattern)
    (x : TermMetaId) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => occursStops argwise irrs x p ++ occursStopsList argwise irrs x ps

end

/-- **The applications below the root of `R` at which the occurs check stops on its way to `?x`**
(`occursStops`), where the check looks inside the root, at a symbol of `argwise` or an
application among `irrs`; none where it does not: there the equation is split at its side `R`. -/
def occursSplitTargets (argwise : Sig.FunSym → Bool) (irrs : List Sig.GTermPattern)
    (x : TermMetaId) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f args =>
      if argwise f || irrs.contains (.func f args) then occursStopsList argwise irrs x args
      else []
  | _ => []

/-- **The applications to split on the way to a metavariable**, for an equation whose sides
resolve to `a` and `b`: where one is a metavariable `?x`, the applications below the other's root
at which the occurs check stops on its way to `?x` (`occursSplitTargets`). -/
def occursTargetsOf (argwise : Sig.FunSym → Bool) (irrs : List Sig.GTermPattern) :
    Sig.GTermPattern → Sig.GTermPattern → List Sig.GTermPattern
  | .metaVar x, R => occursSplitTargets argwise irrs x R
  | R, .metaVar x => occursSplitTargets argwise irrs x R
  | _, _ => []

/-- **The atoms below a group's symbols** of the terms `ps` that are headed by a symbol of a group
the carrier records (`SymbolGroup.atomsP`), but for the terms `ps` themselves: for the two sides
of an equation, in `inv(exp(?0, ?1)) = ?2·~5`, `exp(?0, ?1)`, `?2` and `~5`; for the term of a
sort condition, in `isFresh(inv(exp(?0, ?1)))`, `exp(?0, ?1)`. -/
def groupTargets (T : GTheory Sig) (ps : List Sig.GTermPattern) : List Sig.GTermPattern :=
  T.groups.flatMap fun G =>
    ((ps.filter G.headed).flatMap G.atomsP).filter fun t => !ps.contains t

/-- **The moves on the equations the variants solve**: for every equation of the context
(`ctxEqPairs`) whose sides the definitions and the open comparison do not equate,
`irreducibleEq` when both sides denote irreducible applications of one symbol and the context
lacks an equation of their arguments (`heldEq`), and otherwise `variants` on each side that
resolves to an
application with a table of variants that no irreducible pattern covers yet, once per path and
side (`Memo.variantSplit`), where the split is bounded (`splitBounded`).  None under a carrier
without tables.

**An application inside a constraint at which a closer stops** is split where it stands
(`variants t t`), where it has a table of variants, its split is bounded, no irreducible pattern
covers it and the path has not split it.  The closers read an application with a table as a term
of its own only where the context marks it irreducible; otherwise its value may be any of its
variants' results.  Two closers stop there:

* **the occurs check** (`occursClash`), at an equation that fails where one side resolves to a
  metavariable `?x` and the other to a term `R` that has `?x` inside: it follows `?x` below
  argument-wise heads and the applications the context marks irreducible only, and stops below
  `R`'s root at an application that is neither (`occursSplitTargets`): in
  `?0 = <?1, exp(?0, ?3)>`, `exp(?0, ?3)`.  In a leaf the search reaches, the arguments of an
  application the leaf marks irreducible have no head but argument-wise ones
  (`Invariant.normalConditions`), so the check stops only at an application it reaches from the
  root through argument-wise heads;
* **the counts of a group** (`groupConflict`, `atomConflict`), at an equation that fails with a
  side headed by a symbol of a group the carrier records, or at a sort condition whose term is
  such a group term after the definitions: they read it over its atoms, and an atom below the
  group's symbols that is such an application (`groupTargets`) may be a product itself.  In
  `isFresh(?2)` with `inv(exp(?0, ?1)) = ?2`, which defines `?2`, `exp(?0, ?1)`: the case where
  the exponent is `one`, and the collapse of a tower, end where every equation holds; the base
  `DH_neutral` and the tower that does not collapse close once substituted; and the case that
  keeps the application closes, as the counts give `inv(exp(?0, ?1))` the degree `-1`, which no
  name has.  An atom that is a side is split as a side, above.

Its case that keeps the application marks it irreducible, so the closers look inside it or count
it; each other case says what it rewrites to.  Tamarin takes the variants of every reducible
subterm of a rule before the search (`variantsProtoRule`,
`lib/theory/src/Theory/Tools/RuleVariants.hs:60-80`), and its unification of normal forms modulo
AC fails an equation like the first by its occurs check (`elim`,
`lib/term/src/Term/Unification.hs:310-311`).

With `atGroups` false, the splits where the counts of a group stop are left out; the source
table's normal form (`normalFormMove?`) leaves them out, and a proof that uses a case gets them
from the search. -/
def variantEquationMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig) (atGroups : Bool := true) :
    List (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty then [] else
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    let res := resolveN defs n
    let irrs := irreducibles ctx
    let atoms := closeUnderDefs defs n (atomMetas ctx)
    let hasTable : Sig.GTermPattern → Bool := fun t => match res t with
      | .func g as => (variantsOf T g as.length).isSome && splitBounded T atoms (.func g as)
      | _ => false
    let pending := (ctxEqPairs T ctx).eraseDups.filter fun (l, r) =>
      !(res l == res r || openEq T (res l) (res r))
    let decompositions := pending.filterMap fun (l, r) =>
      match irreducibleCover T irrs res l, irreducibleCover T irrs res r with
      | some (.func f as), some (.func g bs) =>
          -- a decomposition whose argument equations the context has already, after its
          -- definitions, is left out: its case has the context's solutions, and a failing
          -- argument equation is the context's own, which the moves on it cover
          if f == g && as.length == bs.length
              && (as.zip bs).any (fun e => !heldEq T res ctx e.1 e.2) then
            some (Reduction.irreducibleEq l r (.func f as) (.func g bs))
          else none
      | _, _ => none
    -- an equation whose sides apply a destructor, or a symbol at another arity than its own, is
    -- not split (`Reduction.dataChecked`)
    let splits := pending.flatMap fun (l, r) =>
      (if hasTable l && (irreducibleCover T irrs res l).isNone
          && !memo.variantSplit.contains (l, r) && (Reduction.variants l r).dataChecked
        then [Reduction.variants l r] else [])
      ++ (if hasTable r && (irreducibleCover T irrs res r).isNone
          && !memo.variantSplit.contains (r, l) && (Reduction.variants r l).dataChecked
        then [Reduction.variants r l] else [])
    -- the applications inside a constraint at which a closer stops: the occurs check on its way
    -- to a metavariable, and the counts of a group at the atoms of an equation or a sort condition
    let insideSplits := ((pending.flatMap fun (l, r) =>
        occursTargetsOf T.argwise ((irreducibleApps ctx).map res) (res l) (res r)
          ++ (if atGroups then groupTargets T [res l, res r] else []))
      ++ (if atGroups then (sortConds ctx).flatMap fun c => groupTargets T [res (condPattern c)]
        else [])).filterMap
        fun t => match t with
          | .func g as =>
              if (variantsOf T g as.length).isSome && splitBounded T atoms t
                  && (irreducibleCover T irrs res t).isNone
                  && !memo.variantSplit.any (·.1 == t) && (Reduction.variants t t).dataChecked
              then some (Reduction.variants t t) else none
          | _ => none
    decompositions ++ splits ++ insideSplits

/-! ## Terms the variants of a symbol evaluate

An equation that defines a metavariable is solved, for the moves above: its sides are one term
once the definition is substituted.  Two constraints still ask what the normal form of a term is,
when it is an application of a symbol with a table of variants:

* a **sort condition**: `~x` with `~x = ('g'^~a)^?y`, the end of a chain of deconstruction steps
  equated with a fresh name (the search keeps such an equation unsubstituted, `substitutable`);
  or the condition on the application itself, `isFresh(('g'^~a)^?y)`, where a source case
  instantiates a rule's fresh parameter with it.  No closer decides an application with a
  variable in it;
* a **normal-form condition** whose pattern mentions a metavariable so defined:
  `irreducible (?b^?e)` with `?b = ('g'^~a)^~c`, where a split on the variants of an
  exponentiation named an argument that need not be a normal form.  The test on irreducible
  applications (`rewritingVariant`) asks whether `?b` is an irreducible exponentiation, and the
  context does not say.

The move is the split that replaces what asks: the definition (`Reduction.defVariants`), after
which the metavariable is defined by a variant's result, an irreducible application, a part of
an argument or a constant; or the sort condition on an application (`Reduction.sortVariants`),
after which the result is sorted.  The closers and the moves above then read that.  Tamarin's
sorted unification and its normal-form condition N1 leave neither question open; its solver also
rejects a chain whose end cannot be what it is unified with (`hasImpossibleChain`).

It is proposed where the search has no move on an equation (`acceptedMoves`), so a search that
finds a proof without it takes the steps it took before, and a carrier without tables gets
none.  It ends: a case has the constraint no more, and what it names instead are arguments of
the application, or, for a case that may keep it, the application next to an irreducible pattern
out of order, which is not evaluated again. -/

/-- `ms`, with the metavariables the definitions `defs` rename them to, link by link. -/
def renamedTo (defs : List (TermMetaId × Sig.GTermPattern)) :
    Nat → List TermMetaId → List TermMetaId
  | 0, ms => ms
  | k + 1, ms =>
      let more := (ms.filterMap fun m => match defsSubst defs m with
        | .metaVar m' => if ms.contains m' then none else some m'
        | _ => none).eraseDups
      if more.isEmpty then ms else renamedTo defs k (ms ++ more)

/-- **The terms to evaluate**: an application `t` that resolves to one of a symbol with a table
of variants that splits more than equations (`splitVariantsOf`; not a ground equation's head),
whose split is bounded (`splitBounded`), and to no irreducible pattern of the context as that
resolves, nor, at a table with a case that may keep the application, to the normal form of one
(`outOfOrder`), where

* the context records the equation of a metavariable `?x` with `t`, which is its definition
  (`ctxDefs`), and asks for the normal form of `?x`: it sorts `?x` (the expansion's sort
  conditions, `atomMetas`), or an irreducible pattern mentions it, or a metavariable of either
  kind is renamed to it (`renamedTo`): `defVariants x t`;
* or the context records a sort condition `c` on `t`: `sortVariants c`.  Where the symbol has a
  table for sort conditions (`SymbolVariants.forSorts`, a sum that never cancels), the split is
  made without the bound, and also on a metavariable the definitions resolve to such a sum: no
  case of that table moves a part out, and every case drops the condition.

A definition by an irreducible application is evaluated, and so is a sorted one.  An irreducible
pattern that denotes the same term only modulo the theory, `exp('g', ?z)` with `?z = ?y·~c` next
to `?x = exp(exp('g', ?y), ~c)`, does not make it one: the closers compare patterns as they
stand.  None under a carrier without tables. -/
def evaluationMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  if T.variants.isEmpty then [] else
    let defs := ctxDefs T ctx
    let res := resolveN defs (defs.length + 1)
    let irrs := irreducibles ctx
    let rirrs := irrs.map res
    let atoms := closeUnderDefs defs (defs.length + 1) (atomMetas ctx)
    let tabled : Sig.GTermPattern → Bool := fun t => match t, res t with
      | .func _ _, .func g as =>
          (splitVariantsOf T g as.length).isSome && !rirrs.contains (.func g as)
            && !outOfOrder T rirrs (.func g as) && splitBounded T atoms (.func g as)
      | _, _ => false
    let sortTabled : Sig.GTermPattern → Bool := fun t => match res t with
      | .func g as => (sortTableOf T g as.length).any (·.forSorts) && !rirrs.contains (.func g as)
          && !outOfOrder T rirrs (.func g as)
      | _ => false
    let asked := renamedTo defs defs.length
      (atomMetas (readCtx ctx) ++ irrs.flatMap (·.metas)).eraseDups
    let definitions := defs.reverse.filterMap fun (x, t) =>
      if tabled t && asked.contains x && ctx.any (isEquationOf t (.metaVar x)) then
        some (Reduction.defVariants x t)
      else none
    let sorts := ((sortConds ctx).eraseDups.filter fun c =>
      tabled (condPattern c) || sortTabled (condPattern c)).map Reduction.sortVariants
    definitions ++ sorts

/-- **The term the search evaluates**, with its cases: among the moves of `evaluationMoves` the
checker accepts, the one with the fewest cases (the first of those).  A case replaces a
constraint, so the progress test does not apply; every case differs from the context, which has
the constraint.  A case the syntactic closer closes is pruned, as every reduction's is
(`prunedCases`).  `next` is the supply of `ctx`. -/
def evaluationMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (evaluationMoves registry ctx).foldl (init := none) fun best r =>
    match prunedCases registry next ctx r with
    | some cases =>
        match best with
        | some (_, least) => if cases.length < least.length then some (r, cases) else best
        | none => some (r, cases)
    | none => best

/-! ## Equations solved in a group

An equation that the variants leave between the arguments of two irreducible exponentiations is
an equation between exponents: `?E·~y = ?F·~x`, from the keys `X^~y` and `Y^~x` of two parties.
Where a metavariable occurs in it once, at the level of a group the carrier records
(`GTheory.groups`: Diffie–Hellman's exponents, xor's sums), with coefficient `1` or `-1`, the
equation is solved for it (`Reduction.solveFor`): the equation is replaced by the definition,
which the substitution then applies.  Tamarin unifies such an equation modulo AC after its
variants; in a group the unifier is one definition.  Under xor the equation is one between two
sums, `?m ⊕ ~k = ~n ⊕ ~k` from a ciphertext read by the pattern `m ⊕ k`, and a coefficient is a
multiplicity modulo 2.

The solution is the normalizer's: `t` is the normal form of `?x · r · l⁻¹` (`normPat`), from which
`?x` cancels exactly when its coefficient in `l · r⁻¹` is `1`, and that of `?x · l · r⁻¹` for
`-1`, with the equation named the other way round.  A coefficient of another size, or an
occurrence of `?x` inside an application of another symbol, leaves `?x` in both: no move.  The
equations taken are those of the context with a side headed by a symbol of the group that are not
already a definition of an unsorted metavariable; the metavariable solved for is the newest such
one.

**Sorted metavariables.**  A metavariable with a sort condition (`~x`, `$A`), or one the
context's definitions identify with such a metavariable, is never solved for: it would be defined
as a product, which a fresh or public name is not, as `unifyTerm` keeps a sorted parameter's
equation with an application and `substitutable` keeps such a definition unsubstituted; that
equation, `~z = ?e·~y`, is solved for `?e` instead.  An equation whose only metavariables of
coefficient `±1` are sorted stays as it is, for the closers and the leaf tactics (`~z = ~x·~y`
has no solution, which the coefficients of the Diffie–Hellman group's lemma set show), or for the
split on the ways to identify its nonces (`splitAtoms`) when every metavariable in it is a fresh
name.

The case replaces an equation of the context, so it is not `newStuff ++ ctx` and the progress test
does not apply: the move is taken by a test of its own, that the case differs from the context.
It is proposed as soon as the equation appears, before the collisions of fresh values and the
other moves (`rankedMoves`), as Tamarin solves an equation when it is added (`addEqs`); a carrier
without groups gets none. -/

/-- The equation defines one of its sides' metavariables already, one that is not sorted
(`sorted`): a side is such a metavariable, which the other side does not mention.  The
substitution takes such a definition; that of a sorted metavariable by a product it leaves
(`substitutable`), and the equation is solved for another metavariable. -/
def isDefinition (sorted : TermMetaId → Bool) : Sig.GTermPattern × Sig.GTermPattern → Bool
  | (.metaVar x, r) => !sorted x && !r.metas.contains x
  | (l, .metaVar x) => !sorted x && !l.metas.contains x
  | _ => false

/-- **The solutions of an equation in a group**, for its unsorted metavariables, newest first:
`solveFor l r x t` where `?x` has coefficient `1` in `l · r⁻¹`, and `solveFor r l x t` where it
has `-1`, with `t` read off the normalizer (`normPat`). -/
def groupSolutions (T : GTheory Sig) (sorted : TermMetaId → Bool)
    (G : SymbolGroup Sig.toGTermSignature) (l r : Sig.GTermPattern) : List (Reduction Sig) :=
  let xs := sortBy (fun a b => b.val ≤ a.val) ((l.metas ++ r.metas).eraseDups.filter (!sorted ·))
  xs.filterMap fun x =>
    let t := normPat T (G.divP (.func G.op [.metaVar x, r]) l)
    if !t.metas.contains x then some (.solveFor l r x t) else
    let t' := normPat T (G.divP (.func G.op [.metaVar x, l]) r)
    if !t'.metas.contains x then some (.solveFor r l x t') else none

/-- **The moves on the equations a group solves**: for every equation of the context with a side
headed by a symbol of a group the carrier records, that is not already a definition of an unsorted
metavariable (`isDefinition`) and whose sides the open comparison does not equate, its solutions
for its unsorted metavariables (`groupSolutions`).  None under a carrier without groups. -/
def groupEquationMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  if T.groups.isEmpty then [] else
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    -- the sorted metavariables, and those the definitions identify with one
    let atoms := closeUnderDefs defs n (atomMetas ctx)
    let sorted := fun m => atoms.contains m || match resolveN defs n (.metaVar m) with
      | .metaVar m' => atoms.contains m'
      | _ => false
    let eqs := (eqTermList ctx).filter fun e => !isDefinition sorted e && !openEq T e.1 e.2
    T.groups.flatMap fun G =>
      eqs.flatMap fun (l, r) =>
        if G.headed l || G.headed r then groupSolutions T sorted G l r else []

/-! ## A common factor of a ring product, cancelled

A product in a commutative ring has no inverse, so `solveFor` does not solve
`mult(~b, ?y) = mult(~a, ~b)`, whose one solution is `?y = ~a`.  Where a factor common to every
monomial of both sides is never zero (`Checker.neverZero`: a name, a sorted metavariable), the
cancellation (`Reduction.cancel`) replaces the equation by the quotients' equation, which says the
same: `?y = ~a`.  The search reads the candidate factors and the quotients off the sides' normal
forms, one factor at a time.  Tamarin unifies the two products modulo AC, which gives that
solution for a monomial (`addEqs`, `lib/theory/src/Theory/Tools/EquationStore.hs`). -/

/-- The factors of the monomials of a ring term, read through its sums and negations. -/
def ringFactors (R : SymbolRing Sig.toGTermSignature) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [x, y] =>
      if f == R.mul || f == R.add then ringFactors R x ++ ringFactors R y else [.func f [x, y]]
  | .func f [x] => if f == R.neg then ringFactors R x else [.func f [x]]
  | .func f [] => if f == R.zero || f == R.one then [] else [.func f []]
  | p => [p]

/-- **The quotient of a ring term by the factor `c`**: every monomial, read through sums and
negations, with one copy of `c` removed; `none` where a monomial lacks it.  The zero is its own
quotient. -/
def ringQuotient (R : SymbolRing Sig.toGTermSignature) (c : Sig.GTermPattern) :
    Sig.GTermPattern → Option Sig.GTermPattern
  | .func f [x, y] =>
      if .func f [x, y] == c then some (.func R.one [])
      else if f == R.mul then
        if x == c then some y else if y == c then some x
        else ((ringQuotient R c x).map fun x' => .func f [x', y]) <|>
          (ringQuotient R c y).map fun y' => .func f [x, y']
      else if f == R.add then do
        let x' ← ringQuotient R c x
        let y' ← ringQuotient R c y
        some (.func f [x', y'])
      else none
  | .func f [x] =>
      if .func f [x] == c then some (.func R.one [])
      else if f == R.neg then (ringQuotient R c x).map fun x' => .func f [x'] else none
  | p => if p == c then some (.func R.one [])
      else if p == .func R.zero [] then some p else none

/-- **The cancellations the search proposes**: for every equation of the context with a side
headed by the product or the sum of a ring the carrier records, whose sides the open comparison
does not equate, every factor of its sides' normal forms that is never zero (`Checker.neverZero`)
and divides both (`ringQuotient`).  None under a carrier without rings. -/
def ringCancelMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  T.rings.flatMap fun R =>
    let inRing : Sig.GTermPattern → Bool := fun
      | .func f _ => f == R.mul || f == R.add
      | _ => false
    let eqs := (eqTermList ctx).filter fun (l, r) => (inRing l || inRing r) && !openEq T l r
    eqs.flatMap fun (l, r) =>
      let nl := normPat T l
      let nr := normPat T r
      ((ringFactors R nl ++ ringFactors R nr).eraseDups.filter (neverZero T ctx R)).filterMap
        fun c => match ringQuotient R c nl, ringQuotient R c nr with
          | some a, some b => some (.cancel l r c a b)
          | _, _ => none

/-- The move `r` with its one case, where the case changes the context (it replaces an equation,
so the progress test does not apply), pruned where the syntactic closer closes it. -/
def replacingMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (r : Reduction Sig) :
    Option (List (Supply × Ctx Sig)) → Option (Reduction Sig × List (Supply × Ctx Sig))
  | some [c] => if c.2 == ctx then none else some (r, if prunedCase registry c.2 then [] else [c])
  | _ => none

/-- **The first solution or cancellation the checker accepts**, with its case: one whose data
apply no destructor and have every application at its symbol's arity (`Reduction.dataChecked`),
and that changes the context (`replacingMove?`).  `next` is the supply of `ctx`; the case keeps it
at least, whatever metavariable leaves the context with the equation. -/
def groupSolveMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (groupEquationMoves registry ctx ++ ringCancelMoves registry ctx).findSome? fun r =>
    -- data that apply a destructor, or a symbol at another arity than its own, are skipped
    if !r.dataChecked then none else
    match r with
    | .solveFor l r' x t =>
        replacingMove? registry ctx r (checkSolveForReduction registry next ctx l r' x t)
    | .cancel l r' c a b =>
        replacingMove? registry ctx r (checkCancelReduction registry next ctx l r' c a b)
    | _ => none

/-! ## Two atoms of an equation in a group, equal or apart

An equation in a group without a metavariable of coefficient `1` or `-1` at the group's level
still has solutions where atoms of its sides are equal: `h(?0) = h(?3)·~a·~b⁻¹` where `?0 = ?3`
and `~a = ~b`, and `<~a, ~b> ⊕ ~c = <?x, ?y> ⊕ ~d` where `?x = ~a`, `?y = ~b` and `~c = ~d`.
Tamarin's unification modulo AC finds them by matching the factors of the two sides.  The search
splits two atoms of such an equation into equal or apart (`Reduction.splitGroupAtoms`), one pair
at a time: two applications of one symbol the carrier normalizes argument-wise with as many
arguments, whose equal case is the equations of their arguments; two applications of one symbol
with as many arguments that the context marks irreducible, whose equal case is their equation,
which the decomposition of two irreducible applications (`Reduction.irreducibleEq`) then takes
apart; or a name and a sorted metavariable of its sort, or two sorted metavariables of one sort,
whose equal case is their equation.  A pair is split once per path (`Memo.atomSplit`), and not
where the open comparison equates the two atoms already, or the context has their negated
equation, after its definitions.

Two irreducible applications are atoms that the variants of a symbol leave: from
`exp(?0, ?1) = ?0·?1`, the case where the base is itself an exponentiation that does not collapse
gives `exp(?2, ?1·?3) = ?1·exp(?2, ?3)` with both exponentiations marked irreducible, which holds
where `?1 = one`.  No metavariable can be solved for there (`?1` is inside an atom); the two
exponentiations equal give `?1·?3 = ?3`, which is.  Tamarin finds the solution in another variant
(where the exponent is `one`), as its normal-form condition drops a unifier that makes a term that
is no normal form (`substCreatesNonNormalTerms`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161`).

The move comes where no other does, at the end of the moves for a leaf that is not yet a trace
(`completionMoves`), so a search that finds a proof without it takes the steps it took before.
Down the equal case, the substitution makes the two atoms one and the normalizer cancels them;
down the apart case, the next pair is split.  An equation over atoms that are pairwise apart has
no move left: the degrees and the counts of the group close it where they differ
(`groupConflict`, `atomConflict`), and `solveFor` solves it where a metavariable of coefficient
`1` or `-1` remains. -/

/-- **The splits of two atoms of an equation in a group**, for every equation of the context with
a side headed by a symbol of a group the carrier records whose sides the open comparison does not
equate, after the context's definitions: every pair of its atoms (`SymbolGroup.atomsP`) of one of
the four kinds that are neither equated by the open comparison nor apart in the context, and that
this path has not split (`Memo.atomSplit`).  None under a carrier without groups. -/
def groupAtomMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  let T := registry.theory
  if T.groups.isEmpty then [] else
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    let res := resolveN defs n
    let sorted := closeUnderDefs defs n (atomMetas ctx)
    let fresh := freshMetasR defs n ctx
    -- the sort of a name or a sorted metavariable: fresh (`true`) or public (`false`)
    let sortOf : Sig.GTermPattern → Option Bool := fun p => match p with
      | .fresh _ => some true
      | .const _ => some false
      | .metaVar m => if sorted.contains m then some (fresh.contains m) else none
      | .func _ _ => none
    let rirrs := (irreducibleApps ctx).map res
    let kind := fun (u v : Sig.GTermPattern) => match u, v with
      | .func f as, .func g bs =>
          f == g && as.length == bs.length
            && (T.argwise f || rirrs.contains u && rirrs.contains v)
      | .metaVar _, _ | _, .metaVar _ => match sortOf u, sortOf v with
        | some a, some b => a == b
        | _, _ => false
      | _, _ => false
    let neqs := (negEqs ctx).map fun (a, b) => (res a, res b)
    let apart := fun (u v : Sig.GTermPattern) => neqs.any fun p => p == (u, v) || p == (v, u)
    let eqs := (eqTermList ctx).filter fun e => !openEq T (res e.1) (res e.2)
    T.groups.flatMap fun G =>
      eqs.flatMap fun (l, r) =>
        let l' := res l
        let r' := res r
        if !(G.headed l' || G.headed r') then [] else
        let as := (G.atomsP l' ++ G.atomsP r').eraseDups
        as.zipIdx.flatMap fun (u, i) => (as.drop (i + 1)).filterMap fun v =>
          if kind u v && !openEq T u v && !apart u v && !memo.atomSplit.contains (u, v) then
            some (.splitGroupAtoms l r u v)
          else none

/-- Every move of `groupAtomMoves` is a split of two atoms of an equation in a group. -/
theorem mem_groupAtomMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {memo : Memo Sig}
    {m : Reduction Sig} (h : m ∈ groupAtomMoves registry ctx memo) :
    ∃ l r u v, m = .splitGroupAtoms l r u v := by
  unfold groupAtomMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
  rw [Option.ite_none_right_eq_some] at h
  exact ⟨_, _, _, _, (Option.some.inj h.2).symm⟩

/-! ## Linear moves in a torsion-free group

An equation in a group whose unsorted metavariables all have coefficients other than `±1` is not
solved for any of them (`solveFor`): `?x·?x = ~a·~a`, or `?x·?x·?y·?y·?y = ~a`.  In a torsion-free
group (`GTheory.torsionFree`: Diffie–Hellman's exponents) it is a linear equation over the
integers, in the coefficients of the atoms of the normal form of `l · r⁻¹` (`groupCoefs`), and the
search solves it as one (`linearMove`):

* with **two or more** unsorted metavariables among those atoms, a change of variables
  (`Reduction.changeVar`) is a step of Euclid's algorithm: for `?x` of the least coefficient `a`
  in absolute value and the next `?y`, of coefficient `b`, the definition `?x = ?k·?y^(-q)` with
  `q = b / a` leaves `?y` the coefficient `b - q·a`, smaller than `a` in absolute value, once
  substituted;
* with **one**, `?x` of coefficient `g`, where `g` divides the coefficient of every other atom,
  the root (`Reduction.root`) replaces the equation by `?x = b`, `b` the product of the other
  atoms with their coefficients divided by `-g`: `?x·?x = ~a·~a` becomes `?x = ~a`.  Where `g`
  does not divide one (`?x·?x = ~a`), no move: the divisibility test closes such a leaf where its
  atoms are apart (`atomConflict`), and the splits of two atoms (`splitGroupAtoms`) separate them.

A metavariable sorted, or that the context defines (the substitution replaces it first), is no
variable here, and one that also occurs inside another atom (`?x·h(?x)`) leaves the equation alone,
as `solveFor` does.  Each change of variables makes the coefficients of the equation smaller, and
the root replaces the equation, so the moves on one equation end; a change of variables costs fuel
(`Memo.freeStep`), so moves across several equations end too.

The moves come with the naming of a sorted group term, before it (`nameTermMove?`): where the
chases and the equation splits have no move.  So a search that finds a proof without them takes
the steps it took before; a carrier without a torsion-free group gets none. -/

/-- **The atoms of a group term with their coefficients**: the atoms of the pattern below the
symbols of the group `G` (`SymbolGroup.atomsP`), each once, with its coefficient (`patCoeff`), and
those of coefficient `0` dropped.  Read off a normal form, these are the coefficients of the free
abelian group. -/
def groupCoefs (G : SymbolGroup Sig.toGTermSignature) (p : Sig.GTermPattern) :
    List (Sig.GTermPattern × Int) :=
  ((G.atomsP p).eraseDups.map fun a => (a, Checker.patCoeff G a p)).filter (·.2 != 0)

/-- `p` to the power `n + 1`, as a product of `n + 1` factors, without the unit. -/
def groupPow1 (G : SymbolGroup Sig.toGTermSignature) (p : Sig.GTermPattern) :
    Nat → Sig.GTermPattern
  | 0 => p
  | n + 1 => .func G.op [p, groupPow1 G p n]

/-- `p` to the power `n`, for `n ≠ 0`: a product of `|n|` factors of `p`, or of its inverse where
`n` is negative (`p` itself where every element is its own inverse). -/
def groupZPow (G : SymbolGroup Sig.toGTermSignature) (p : Sig.GTermPattern) (n : Int) :
    Sig.GTermPattern :=
  if n < 0 then groupPow1 G (match G.inv with | some i => .func i [p] | none => p) ((-n).toNat - 1)
  else groupPow1 G p (n.toNat - 1)

/-- The product of atoms with nonzero exponents (`groupZPow`), for a list that is not empty. -/
def groupProd (G : SymbolGroup Sig.toGTermSignature) (a : Sig.GTermPattern × Int) :
    List (Sig.GTermPattern × Int) → Sig.GTermPattern
  | [] => groupZPow G a.1 a.2
  | b :: rest => .func G.op [groupZPow G a.1 a.2, groupProd G b rest]

/-- The pair is an atom that is an unsorted metavariable, with its coefficient. -/
def isGroupVar (sorted : TermMetaId → Bool) : Sig.GTermPattern × Int → Bool
  | (.metaVar m, _) => !sorted m
  | _ => false

/-- **The variables of a linear equation**: the atoms that are unsorted metavariables
(`isGroupVar`), with their coefficients. -/
def linearVars (sorted : TermMetaId → Bool) (cs : List (Sig.GTermPattern × Int)) :
    List (TermMetaId × Int) :=
  (cs.filter (isGroupVar sorted)).filterMap fun (a, c) => match a with
    | .metaVar m => some (m, c)
    | _ => none

/-- **The other atoms of a linear equation**, with their coefficients. -/
def linearOthers (sorted : TermMetaId → Bool) (cs : List (Sig.GTermPattern × Int)) :
    List (Sig.GTermPattern × Int) :=
  cs.filter fun e => !isGroupVar sorted e

/-- **The term a root defines `?x` by**, for the other atoms `others` and the coefficient `g` of
`?x`, which divides theirs: the product of the other atoms with their coefficients divided by
`-g`; without other atoms, the unit, as the normalizer writes it (`?x · ?x⁻¹` normalized). -/
def linearRootTerm (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (x : TermMetaId)
    (g : Int) : List (Sig.GTermPattern × Int) → Sig.GTermPattern
  | [] => normPat T (G.divP (.metaVar x) (.metaVar x))
  | o :: os => groupProd G (o.1, -(o.2 / g)) (os.map fun e => (e.1, -(e.2 / g)))

/-- **The linear move on one equation `l = r`**, in the torsion-free group `G`: the atoms of the
normal form of `l · r⁻¹` with their coefficients (`groupCoefs`), those that are unsorted
metavariables (`sorted`, `linearVars`) and the others (`linearOthers`).  None where there is no
such metavariable, where one has coefficient `±1` (`solveFor`'s), is defined by the context
(`defined`: the substitution replaces it first), is not one of the equation's own or occurs inside
another atom.  With two or more, the change of variables of `?x`, of the least coefficient,
against the next `?y`; with one, `?x` of coefficient `g`, the root, where `g` divides every other
coefficient (`linearRootTerm`), named so that `g > 0`. -/
def linearMove (T : GTheory Sig) (sorted defined : TermMetaId → Bool)
    (G : SymbolGroup Sig.toGTermSignature) (l r : Sig.GTermPattern) : Option (Reduction Sig) :=
  let cs := groupCoefs G (normPat T (G.divP l r))
  let vars := linearVars sorted cs
  let others := linearOthers sorted cs
  if vars.isEmpty || vars.any (fun (m, c) => c.natAbs == 1 || defined m
        || !(l.metas ++ r.metas).contains m)
      || others.any (fun (a, _) => vars.any fun (m, _) => a.metas.contains m) then none else
  match sortBy (fun a b => a.2.natAbs ≤ b.2.natAbs) vars with
  | (x, a) :: (y, b) :: _ =>
      some (.changeVar x G.op (groupZPow G (.metaVar y) (-(b / a))))
  | [(x, g)] =>
      if !others.all (fun e => e.2 % g == 0) then none
      -- `l · r⁻¹` is `?xᵍ · Π aᶜ`, which is `(?x · b⁻¹)ᵍ` for `b = Π a^(-c/g)`
      else if 0 < g then some (.root l r (.metaVar x) (linearRootTerm T G x g others) g.toNat)
      else some (.root r l (.metaVar x) (linearRootTerm T G x g others) (-g).toNat)
  | [] => none

/-- **The linear moves**: for every equation of the context a group may solve (those of
`groupEquationMoves`) with a side headed by a symbol of a torsion-free group the carrier records,
its linear move (`linearMove`).  None under a carrier without a torsion-free group. -/
def linearMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  if T.groups.isEmpty then [] else
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    -- the sorted metavariables, and those the definitions identify with one
    let atoms := closeUnderDefs defs n (atomMetas ctx)
    let sorted := fun m => atoms.contains m || match resolveN defs n (.metaVar m) with
      | .metaVar m' => atoms.contains m'
      | _ => false
    let eqs := (eqTermList ctx).filter fun e => !isDefinition sorted e && !openEq T e.1 e.2
    (T.groups.filter T.torsionFree).flatMap fun G =>
      eqs.filterMap fun (l, r) =>
        if G.headed l || G.headed r then linearMove T sorted (hasDef defs) G l r else none

/-! ## The naming of a sorted group term

A sort condition on a group term, `isFresh(?x·?y)` or a sum sorted fresh with a metavariable among
its summands, has no closer and no move that decides it: where nothing else moves, the term is
named (`Reduction.nameTerm`), and the equation of the term with the new, sorted metavariable is
solved for an unsorted one (`solveFor`).  The condition is then on a metavariable, which no move
names again.

The naming, after the linear moves in a group (`linearMoves`), is the first of the search's
fallback tiers (`rankedMoves`): it comes where the chases
and the equation splits have no move, and before the splits and the evaluations by variants, the
moves that complete a trace, the raw attacker moves and the chases past the bounds.  So on a leaf
with a sorted group term and a move in one of those later tiers, the naming comes first.  A
heuristic that ranks across tiers is offered it with the moves of the other tiers
(`acrossTierMoves`); Tamarin's ranking ranks it with the moves that have no goal in Tamarin
(`moveGoalView`), as Tamarin answers a sort condition on a product inside its unification.  The
equation it adds is solved at once (`groupSolveMove?`, right after the rewriting into normal form);
a carrier without groups gets none. -/

/-- **The sort conditions on a group term**: `nameTerm c` for every sort condition `c` of the
context on an application of a symbol of a group the carrier records. -/
def nameTermMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let T := registry.theory
  if T.groups.isEmpty then [] else
    ((sortConds ctx).eraseDups.filter fun c => T.groups.any (·.headed (condPattern c))).map
      Reduction.nameTerm

/-- **The first linear move, or else naming, the checker accepts**, with its case: one that
changes the context (a root replaces an equation, so the progress test does not apply), and whose
data pass the search's tests (`Reduction.dataChecked`).  `next` is the supply of `ctx`. -/
def nameTermMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  -- the data a move supplies pass the search's tests, as `acceptedMoves` asks
  ((linearMoves registry ctx ++ nameTermMoves registry ctx).filter (·.dataChecked)).findSome?
    fun r =>
    let cases := match r with
      | .changeVar x f s => checkChangeVarReduction registry next ctx x f s
      | .root l r' a b g => checkRootReduction registry next ctx l r' a b g
      | .nameTerm c => checkNameTermReduction registry next ctx c
      | _ => none
    match cases with
    | some [c] =>
        if c.2 == ctx then none
        else some (r, if prunedCase registry c.2 then [] else [c])
    | _ => none

/-! ## Eager collisions of fresh values

A fresh name is generated once, and its `Fr` fact is linear, so two steps that consume `Fr(~n)`
are one step.  Tamarin enforces that in its simplifier, before every proof step
(`Theory/Constraint/Solver/Simplify.hs`): a rule instance with a premise `Fr(~n)` gets a `Fresh`
node for it when it is added (`exploitPrem`, `Reduction.hs`); the simplifier merges the `Fresh`
nodes that conclude one `Fr(~n)` (`enforceNodeUniqueness`, the constraint rule DG4), then the
nodes at the ends of the edges that leave that linear conclusion (`enforceEdgeUniqueness`, DG3),
and unifies the rule instances of two nodes so merged (`setNodes`, `Reduction.hs`).  It
substitutes the equations it has solved first (`substSystem`), so it compares the names after
them, and it keeps one node of the two: the merged node has one set of premises.

The search does the same at every node, before any other move (`collisionMoves`).  A collision
is pending when two fresh premises of the context have one nonce, compared after the context's
definitions are substituted, at steps the context does not identify (`pendingFresh`).  It is
taken with the checker's reductions: `freshUnique` identifies the steps; `chainUnique` and
`consumerCollide` identify two steps that consume one linear fact whose lineage ends at a fresh
name; and `nodeEq` equates the nodes of two steps so identified, parameter by parameter, which
gives the equations between their instances.  Under a constructor-structural carrier the
checker's `freshUnique` compares the patterns of the nodes' premises as they stand: eager
substitution substitutes a definition of a metavariable they mention (`substitutionMove?`), so
where the search has no other move they are what they resolve to.

The steps that generate a name are merged too, Tamarin's DG4 itself.  Two nodes that log the
built-in `Fresh` of one name, compared after the context's definitions, at slots of two classes
(`pendingGenerated`), are one step: `freshUnique` on the name equates them, as it equates the
steps that take it (the checker compares the generated names after the definitions, for every
carrier).  Usually the collision of the steps that take the name has merged them already, since
every step that takes `Fr(~n)` comes with the step of `fr` that generated it (`withExploit`), or
edge uniqueness has, which merges the two steps of `fr` whose conclusions supply one premise.
So the search takes this move last among the collisions: it only matters where neither did, as
where a lemma observes the built-in `Fresh` itself.

So an open leaf does not keep apart two steps that take one fresh name, or that generate one,
unless the checker refuses their collision there (a report lists those of the steps that take
one, `SearchGoals.pendingCollisions`): no trace has both, and no trace can be built from a leaf
that does (`SolvedForm.build`).

The moves cost no fuel (`Memo.freeStep`) and end: none of them adds a slot, a metavariable, a
node or an observation, each is taken only when it adds a constraint the context
does not hold, and what they can add is a finite set — the equations between the slots of the
context, and the equations between the arguments of its nodes' conclusions and premises and of
its observed actions.

**After a merge.**  The checker keeps equations and does not substitute them, so the younger of
two merged steps stays in the context, with the facts that mention its parameters, under its own
names.  The search reads facts up to the renaming the merges give (`mergeRenaming`: the two
names of a parameter of a merged step are one).  A fact that is another fact of the context
under a younger name is that fact, and gets no chase of its own (`openPremises`): so the
premises of the younger step are the older step's, as in Tamarin.

**Two instances of one rule at one step.**  Two steps so identified each came with a rule
instance, and the step has one.  Tamarin unifies the two (`setNodes`, `solveRuleEqs`): their
premises, their actions and their conclusions, position by position.  Here `nodeEq` equates
the two instances parameter by parameter, as part of the same eager moves (`nodeEqMoves`):
every step a reduction adds is a node, its rule with its instance.  It adds equations between the
parameters of nodes the context records, and nothing else, so the moves still end.

**Where this departs from Tamarin.**  Tamarin closes a branch in which one `Fr` fact is consumed
at two different premise positions (`enforceEdgeUniqueness` wants the premise indices of two
merged edges equal); here `freshUnique` identifies the two steps, and no closer sees that
contradiction. -/

/-- **The collisions of fresh values pending at `ctx`**: its fresh premises `Fr n` at `#s`,
grouped by nonce, the nonces compared after substituting the context's definitions (`ctxDefs`);
a group is pending when two of its steps are at slots the context does not identify (the same
slot, or `#s = #t`).  Each comes as the nonce its patterns resolve to, with its premises as the
context records them.  The eager collision moves (`collisionMoves`) and the report of a dead end
(`SearchGoals.pendingCollisions`) both read this. -/
def pendingFresh (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    List (Sig.GTermPattern × List (Sig.GTermPattern × TimeMetaId)) :=
  let frs := freshTakenList ctx
  let ctx := readCtx ctx
  if frs.length < 2 then [] else
  let defs := ctxDefs registry.theory ctx
  let k := defs.length + 1
  let resolved := frs.map fun (n, s) => (resolveN defs k n, n, s)
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let apart : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s ≠ t && !teqs.contains (s, t) && !teqs.contains (t, s)
  ((resolved.map (·.1)).eraseDups).filterMap fun r =>
    let members := (resolved.filter (·.1 == r)).map (·.2)
    if members.any fun (_, s) => members.any fun (_, t) => apart s t then some (r, members)
    else none

/-- **The fresh names that two steps generate, pending at `ctx`**: the names the context's nodes
generate (`freshGenerations`: a step of `fr` generates its parameter), compared after the
context's definitions, where two steps that generate one name are at slots of two classes of the
context's slot equations (`slotClasses`).  Each comes as the name its patterns resolve to;
`freshUnique` on it equates the slots of all the steps that generate it (`generatingSlots`).  It
reads the context itself, whose nodes carry their instances. -/
def pendingGenerated (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (v : LeafView Sig := LeafView.of ctx) : List Sig.GTermPattern :=
  let gens := freshGenerations ctx
  if gens.length < 2 then [] else
  let defs := ctxDefs registry.theory ctx
  let resolved := gens.map fun (t, s) => (resolveN defs (defs.length + 1) t, v.cls s.val)
  ((resolved.map (·.1)).eraseDups).filter fun r =>
    let reps := (resolved.filter (·.1 == r)).map (·.2)
    reps.any fun a => reps.any fun b => a != b

/-- The equation `a = b` is one the context has: its sides are one term once its definitions
`defs` are substituted, or equal modulo the theory then (the open comparison). -/
def equated (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (defs : List (TermMetaId × Sig.GTermPattern))
    (k : Nat) (a b : Sig.GTermPattern) : Bool :=
  let a' := resolveN defs k a
  let b' := resolveN defs k b
  a' == b' || openEq registry.theory a' b'

/-- **The pairs of rule instances of one step**: two slots with a node that are one time point
of the context (one class of its slot equations, `slotClasses`, read off the view of the leaf
`v`), the older first; and a slot at which it records two nodes, with itself.  It reads the
context's nodes. -/
@[nospecialize] def identifiedInstances (ctx : Ctx Sig) (v : LeafView Sig := LeafView.of ctx) :
    List (TimeMetaId × TimeMetaId) :=
  let ruled := ctx.filterMap fun c => match c with
    | .node s _ => some s
    | _ => none
  if ruled.length < 2 then [] else
  let slots := ruled.eraseDups
  let twice := (slots.filter fun s => 1 < ruled.count s).map fun s => (s, s)
  twice ++ slots.flatMap fun s => slots.filterMap fun t =>
    if s.val < t.val && v.cls s.val == v.cls t.val then some (s, t) else none

/-- `nodeEq s t`, when the nodes the context `ctx` records at `s` and at `t` (`nodePairs`) have
two rules, which the checker closes with no case (a step fires one rule), or have one rule and
their equations parameter by parameter (`Node.paramEquations`) include one the context does not
have yet (`equated`, under the definitions `defs` of its expansion).  The closers read two rules
at one slot, or at the two slots of one equality, and not at two slots a third identifies.  The
nodes at the two slots are read off the view of the leaf `v`. -/
def nodeEqMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (defs : List (TermMetaId × Sig.GTermPattern)) (s t : TimeMetaId)
    (v : LeafView Sig := LeafView.of ctx) : Option (Reduction Sig) :=
  match nodePairs ctx s t v.nodesAt with
  | [] => none
  | ps =>
      if !ps.all (fun p => decide (p.1.rule = p.2.rule)) ||
          ps.any fun p => (p.1.paramEquations p.2).any fun (a, b) =>
            !equated registry defs (defs.length + 1) a b
      then some (.nodeEq s t) else none

/-- **The instance moves**: `nodeEq s t` for two nodes of one step (`identifiedInstances`) that
the context does not equate yet (`nodeEqMove?`), which equates them parameter by parameter.  Both
read the view of the leaf `v`. -/
def nodeEqMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (v : LeafView Sig := LeafView.of ctx) : List (Reduction Sig) :=
  let rc := readCtx ctx
  match identifiedInstances ctx v with
  | [] => []
  | pairs =>
      let defs := ctxDefs registry.theory rc
      pairs.filterMap fun (s, t) => nodeEqMove? registry ctx defs s t v

/-- **Edge uniqueness, where it says something new** (`edgeUnique`): two edges of the context into
one premise (their targets one class, one premise index) whose sources the context does not
identify yet, or two edges out of one linear conclusion (their sources one class, one conclusion
index, linear by a node there) whose targets it does not identify yet.  Each pair once.  Tamarin
enforces edge uniqueness in its simplifier, before every proof step (`enforceEdgeUniqueness`).
The classes and the nodes at a slot are read off the view of the leaf `v`. -/
def edgeUniqueMoves (ctx : Ctx Sig) (v : LeafView Sig := LeafView.of ctx) :
    List (Reduction Sig) :=
  let edges : List EdgePos := ctx.filterMap fun c => match c with
    | .edge s k t l => some (s, k, t, l)
    | _ => none
  match edges with
  | [] | [_] => []
  | _ =>
    let same := fun (a b : TimeMetaId) => a == b || v.cls a.val == v.cls b.val
    (unorderedPairs edges).filterMap fun (e₁, e₂) =>
      let (s, k, t, l) := e₁
      let (s', k', t', l') := e₂
      if l == l' && same t t' then
        if k == k' && same s s' then none else some (.edgeUnique e₁ e₂)
      else if k == k' && same s s'
          && (linearConclusionAt ctx s k v.nodesAt || linearConclusionAt ctx s' k v.nodesAt) then
        some (.edgeUnique e₁ e₂)
      else none

/-- **A slot made the last position** (`splitNotBefore`, with one case): `splitNotBefore i j` for
a `¬(#i < #j)` of the context with `#j` a last slot (up to the context's slot equations), where
the slot equations do not identify `#i` and `#j` and the ordering with the last position puts
`#i` at or before `#j` (`atOrBeforeLast`, on the context with its nodes, `Ctx.sourceView`): `#i`
is a slot of the trace.  The checker's split then has the one case `#i = #j`, or none where nodes
of two rules stand at the two slots.  The checker gives the split one case wherever
`atOrBeforeLast` holds; the search takes it before the goals only at a last slot, where Tamarin's
simplifier does.

The induction hypothesis writes Tamarin's `last(#t)` as `¬(#t < L)` (`Induction.relativize`), and
`#t` is a slot of the trace, at or before the last slot `L` (`lastEdges`): so the search makes
`#t` the last position as soon as the hypothesis brings `¬(#t < L)`, with no case split and no
goal, as Tamarin's insertion of `last(#t)` into a system with a last node equates the two
(`insertLast`, `lib/theory/src/Theory/Constraint/Solver/Reduction.hs:406-411`), and as its
simplifier evaluates `L < #t` to false for a node `#t` of the trace (`partialAtomValuation`,
`Solver/Simplify.hs:381`).  The substitution of a slot then makes the two slots one
(`substituteSlotMove?`), as Tamarin's `solveNodeIdEqs` does. -/
def lastEqualityMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  match lastSlots ctx with
  | [] => []
  | lasts =>
      let negs := ctx.filterMap fun c => match c with
        | .formula (.atom false (.tLt i j)) => some (i, j)
        | _ => none
      match negs with
      | [] => []
      | negs =>
          let view := ctx.sourceView
          let cls := slotClasses view
          negs.eraseDups.filterMap fun (i, j) =>
            if classRep cls i.val == classRep cls j.val
                || !lasts.any (fun L => classRep cls L.val == classRep cls j.val)
                || !atOrBeforeLast view i j then none
            else some (.splitNotBefore i j)

/-- **A slot made the last position is a split of a negated ordering.** -/
theorem mem_lastEqualityMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ lastEqualityMoves ctx) : ∃ i j, r = .splitNotBefore i j := by
  unfold lastEqualityMoves at h
  split at h
  · cases h
  · try dsimp only at h
    split at h
    · cases h
    · obtain ⟨⟨i, j⟩, -, h⟩ := List.mem_filterMap.mp h
      try dsimp only at h
      split at h
      · cases h
      · cases h
        exact ⟨i, j, rfl⟩

/-- **The eager collision moves**, in the order they are tried.  For each pending collision of
fresh values (`pendingFresh`): `freshUnique` on its nonce, as its patterns resolve under a
constructor-structural carrier, where the checker compares the patterns as they stand (eager
substitution leaves them so where the search has no other move).  Then the collisions through a
linear lineage
(`chainUniqueMoves`, `consumerCollideMoves`).  Then `nodeEq` on two nodes of one step, which
closes the branch where their rules differ (`nodeEqMoves`).  Then edge uniqueness
(`edgeUniqueMoves`).  Then `freshUnique` on each name that two steps generate at slots of two
classes (`pendingGenerated`).  Last, a slot made the last position (`lastEqualityMoves`).  The
moves of one step, of two edges and of generated names read the view of the leaf `v`, and the
collisions through a lineage the chains `first` (by default computed, `lineageFirst`). -/
def collisionMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply)
    (substituted : Bool := false) (tamarin : Bool := false)
    (v : LeafView Sig := LeafView.of ctx) (first : LineageFirst Sig := lineageFirst registry) :
    List (Reduction Sig) :=
  -- the context as it is read; the collisions through a lineage name their chain's
  -- metavariables from the context's supply up
  let fresh := (pendingFresh registry ctx).flatMap fun (r, members) =>
    if registry.theory.constructorStructural then [.freshUnique r]
    else match members with
      | (n, _) :: _ => [.freshUnique n]
      | [] => []
  fresh ++ chainUniqueMoves registry first ctx next tamarin
    ++ consumerCollideMoves registry first ctx next substituted tamarin
    ++ nodeEqMoves registry ctx v ++ edgeUniqueMoves ctx v
    ++ (pendingGenerated registry ctx v).map .freshUnique
    ++ lastEqualityMoves ctx

/-- **The eager collision moves, kind by kind**, each kind computed only when it is read: the
collisions of fresh values (`pendingFresh`), through a lineage (`chainUniqueMoves`,
`consumerCollideMoves`), of two nodes of one step (`nodeEqMoves`), of two edges
(`edgeUniqueMoves`), of generated names (`pendingGenerated`), and of a slot with the last position
(`lastEqualityMoves`).  Together, in order, they are `collisionMoves` (`collisionKinds_flatMap`).
The search reads a kind only where the earlier kinds have no move it takes (`collisionMove?`), so
a collision of fresh values is taken without the lineage searches of the kinds after it. -/
def collisionKinds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply)
    (substituted : Bool := false) (tamarin : Bool := false)
    (v : LeafView Sig := LeafView.of ctx) (first : LineageFirst Sig := lineageFirst registry) :
    List (Thunk (List (Reduction Sig))) :=
  [Thunk.mk fun _ => (pendingFresh registry ctx).flatMap fun (r, members) =>
      if registry.theory.constructorStructural then [.freshUnique r]
      else match members with
        | (n, _) :: _ => [.freshUnique n]
        | [] => [],
    Thunk.mk fun _ => chainUniqueMoves registry first ctx next tamarin,
    Thunk.mk fun _ => consumerCollideMoves registry first ctx next substituted tamarin,
    Thunk.mk fun _ => nodeEqMoves registry ctx v,
    Thunk.mk fun _ => edgeUniqueMoves ctx v,
    Thunk.mk fun _ => (pendingGenerated registry ctx v).map .freshUnique,
    Thunk.mk fun _ => lastEqualityMoves ctx]

/-- **The collision kinds, in order, are the eager collision moves.** -/
theorem collisionKinds_flatMap (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply)
    (substituted tamarin : Bool) (v : LeafView Sig) (first : LineageFirst Sig) :
    (collisionKinds registry ctx next substituted tamarin v first).flatMap Thunk.get =
      collisionMoves registry ctx next substituted tamarin v first := by
  simp only [collisionKinds, collisionMoves, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]
  rfl

/-! ## Substituting definitions before any other move

The checker keeps the equations of a context, and every reader resolves the definitions among
them when it looks (`ctxDefs`).  A context with the definition `?X = 'g'^~x` still mentions `?X`
in its facts, its nodes and its formulas.  Without substitution the search restates an
observation along such an equation, one at a time (`equationMoves`): a search step each.

Tamarin applies the substitution of its equation store to the whole constraint system, in its
simplifier, before every proof step (`substSystem`, `Theory/Constraint/Solver/Reduction.hs`;
`simplifySystem`, `Simplify.hs`): to the nodes, the edges, the formulas and the goals, and a goal
keeps its status (`substGoals`).  With `CriteriaData.eagerSubstitution` the search does the same
at every node, before any other move (`substitutionMove?`): it substitutes the first definition
of the context (`ctxDefs`, oldest first) whose metavariable the context still mentions outside the
defining equation, with the checker's reduction (`Reduction.substitute`).  A node's premise is
then the same position of the same rule under the substituted instance, so the edge that solves
it still does; and the path's bookkeeping follows (`Memo.substitute`), so what it has explained
stays explained under the new spelling.  The moves that restate along an equation propose
nothing for a definition so substituted: no fact or observation mentions its metavariable.

**One exception.**  A metavariable with a sort condition (`~x`, `$A`) whose definition is an
application of a function symbol keeps its equation (`substitutable`).  Tamarin's sorted
unification rejects that pair for a term in normal form; here the closers decide it, and the ones
that compare a name with a term modulo the theory read a sorted metavariable and its equation,
not a sort condition on an application (`atomMetas`, `freshMetas`).  The reductions that add a
node keep that equation for the same reason (`unifyTerm`, `NodeBinding.lean`).

The steps end: a substitution adds no metavariable and leaves its own in its defining equation
only (or in a constraint the checker leaves as it is, a formula that would capture it or a
normal-form condition, where the search does not take it again: `substitutionMove?` takes a
substitution only when it changes the context).  So a path substitutes each metavariable of its
context once at most, and a substitution costs no fuel while the path has taken fewer than the
context has metavariable names (`Memo.freeStep`); the paths of the Diffie–Hellman corpus take
seven at most.

**Collisions through a lineage.**  A lineage certificate reads a fact or an action below
argument-wise symbols only (`certFactGate`), and a substituted context has `'g'^~x` where the
step had `?X`.  For two consumed facts the lineage is taken of the fact with such arguments as
metavariables again (`consumerCollideMoves`, `generalizeApplications`).  For two observations
of one action (`chainUniqueMoves`) there is no such form, the reduction naming the action as the
context has it: an action with an application of a symbol of the theory inside gets no such
collision under substitution, where it had one while a metavariable stood there.

The search substitutes for every model (`CriteriaData.eagerSubstitution`); without the flag, for
measurements, it takes the steps it took before it substituted. -/

mutual
/-- Some metavariable of the pattern satisfies `p`. -/
def patAnyMeta (p : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .metaVar m => p m
  | .fresh _ | .const _ => false
  | .func _ args => patAnyMetaList p args
/-- `patAnyMeta`, on one of the patterns. -/
def patAnyMetaList (p : TermMetaId → Bool) : List Sig.GTermPattern → Bool
  | [] => false
  | q :: qs => patAnyMeta p q || patAnyMetaList p qs
end

/-- Some metavariable of the formula, bound ones included, satisfies `p`. -/
def formulaAnyMeta (p : TermMetaId → Bool) : NNFFormula Sig → Bool
  | .tt | .ff => false
  | .atom _ (.action (.Fresh a) _) | .atom _ (.action (.K a) _) | .atom _ (.action (.KU a) _) =>
      patAnyMeta p a
  | .atom _ (.action (.ProtoAction _ as) _) => patAnyMetaList p as
  | .atom _ (.mEq a b) => patAnyMeta p a || patAnyMeta p b
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => false
  | .and l r | .or l r => formulaAnyMeta p l || formulaAnyMeta p r
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => formulaAnyMeta p b

/-- Some metavariable of the constraint's patterns satisfies `p`. -/
def constraintAnyMeta (p : TermMetaId → Bool) : Constraint Sig → Bool
  | .formula φ | .solved φ => formulaAnyMeta p φ
  | .termCondition (.isFresh a) | .termCondition (.isConst a)
  | .irreducible a | .irreducibleAC a => patAnyMeta p a
  | .node _ n => patAnyMetaList p n.inst
  | .edge _ _ _ _ | .chain _ _ _ _ | .last _ => false

/-- The pattern is an application of a function symbol. -/
def appliesSymbol : Sig.GTermPattern → Bool
  | .func _ _ => true
  | _ => false

/-- **The definitions of `ctx` the search substitutes** (`ctxDefs`, newest first): all but that
of a metavariable with a sort condition whose definition is an application of a function symbol,
which the closers read as a sorted metavariable and its equation. -/
def substitutable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    List (TermMetaId × Sig.GTermPattern) :=
  match ctxDefs registry.theory ctx with
  | [] => []
  | defs =>
      let sorted := atomMetas ctx
      defs.filter fun (x, t) => !(appliesSymbol t && sorted.contains x)

/-- The constraint is the equation of `?x` with `t`, in either orientation. -/
def definesIn (x : TermMetaId) (t : Sig.GTermPattern) : Constraint Sig → Bool
  | .formula φ => definesAt x t φ
  | _ => false

/-- **Where the context has the equation of `?x` with `t`**, for the plan to name it
(`Reduction.substitute`), read as the checker reads it: the first constraint that is the equation,
in either orientation (`isSubstEquation`); else the first that has it below symbols at which the
carrier normalizes argument-wise (`hasSubstEquationBelow`); else `0`. -/
def substitutePos (T : GTheory Sig) (ctx : Ctx Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Nat :=
  match ctx.findIdx? (isSubstEquation x t) with
  | some i => i
  | none => (ctx.findIdx? (hasSubstEquationBelow T x t)).getD 0

/-! ### The substitution in one pass, which shares what it leaves alone

The checker's case of `substitute x t` is the context with `?x` replaced in every constraint
(`ctx.map (Constraint.substituteNormal T x t)`), and the substitution move takes it only where it
changes the context.  The search computes the same case in one pass that says itself whether
anything changed (`substCtxShared?`, `none` for unchanged): a constraint that stays as it is, and
the part of the context after the last constraint that changes, are the context's own, not
rebuilt; in a node's instance, a sort condition or a normal-form condition that changes, the
patterns without `?x` are kept where the checker writes the constraint as it is (its normal form,
`Constraint.toNormal`, is rebuilt); a formula is read for `?x` without building the list of its
metavariables; and the case is not compared with the context.  Tamarin does the same when it
applies a substitution (`applyVTerm`, whose `go` returns `Nothing` for an unchanged term,
`lib/term/src/Term/Substitution/SubstVFree.hs:112-134`).  The pass is the checker's map, read
back (`substCtxShared?_getD`, `Metatheory/Search/SubstituteShared.lean`), so the search takes the moves
it took. -/

mutual
/-- **`p` with `?x` replaced by `t`, or `none` where `?x` does not occur in `p`**: the arguments
without `?x` are `p`'s own (`substShared?_spec`: read back, it is `p.subst (substAt x t)`). -/
def substShared? (x : TermMetaId) (t : Sig.GTermPattern) :
    (p : @& Sig.GTermPattern) → Option Sig.GTermPattern
  | .metaVar m => if m = x then some t else none
  | .fresh _ | .const _ => none
  | .func f args => (substSharedList? x t args).map (.func f)
/-- `substShared?` on each pattern of a list: `none` where none changes, and else the list with the
patterns that do not change kept, the tail after the last that changes among them. -/
def substSharedList? (x : TermMetaId) (t : Sig.GTermPattern) :
    (ps : @& List Sig.GTermPattern) → Option (List Sig.GTermPattern)
  | [] => none
  | p :: ps =>
      match substShared? x t p, substSharedList? x t ps with
      | none, none => none
      | some p', none => some (p' :: ps)
      | none, some ps' => some (p :: ps')
      | some p', some ps' => some (p' :: ps')
end

/-- **`Constraint.substituteNormal T x t c`, or `none` where it is `c`**.  A sort condition, a
node's instance and a normal-form condition change exactly where `?x` occurs in them, as `?x` does
not occur in `t`, and keep their patterns without `?x` (`substShared?`) where the checker needs no
normal form of them; a formula is replaced as the checker replaces it (`substFormula?`), and
compared with itself where it changes, since a formula may bind `?x`. -/
@[nospecialize]
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.substituteShared? (T : GTheory Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) : (c : @& Constraint Sig) → Option (Constraint Sig)
  | .formula φ =>
      -- `?x` among the formula's metavariables, bound ones included (`φ.termMetas`), read without
      -- building them
      if !formulaAnyMeta (· == x) φ then none else
      match substFormula? x t φ with
      | none => none
      | some ψ =>
          let c := if T.constructorStructural then Constraint.formula ψ
            else (Constraint.formula ψ).toNormal T
          if c == .formula φ then none else some c
  | .solved φ =>
      -- the record of an opened existential, replaced as its existential is
      if !formulaAnyMeta (· == x) φ then none else
      match substFormula? x t φ with
      | none => none
      | some ψ =>
          let c := if T.constructorStructural then Constraint.solved ψ
            else (Constraint.solved ψ).toNormal T
          if c == .solved φ then none else some c
  | .termCondition (.isFresh a) =>
      (substShared? x t a).map fun a =>
        if T.constructorStructural then .termCondition (.isFresh a)
        else (Constraint.termCondition (.isFresh a)).toNormal T
  | .termCondition (.isConst a) =>
      (substShared? x t a).map fun a =>
        if T.constructorStructural then .termCondition (.isConst a)
        else (Constraint.termCondition (.isConst a)).toNormal T
  | .node s n =>
      (substSharedList? x t n.inst).map fun inst =>
        if T.constructorStructural then .node s { n with inst }
        else (Constraint.node s { n with inst }).toNormal T
  | .irreducible p =>
      match substShared? x t p with
      | none => none
      | some p => if evalNormal T t then some (.irreducible p) else none
  | .irreducibleAC p =>
      match substShared? x t p with
      | none => none
      | some p => if evalNormal T t then some (.irreducibleAC p) else none
  | .edge _ _ _ _ | .chain _ _ _ _ | .last _ => none

/-- **The context with `?x` replaced by `t`, or `none` where no constraint changes**
(`Constraint.substituteShared?`): the constraints that do not change, and the part of the context
after the last that does, are the context's own (`substCtxShared?_getD`: read back, it is
`ctx.map (Constraint.substituteNormal T x t)`). -/
@[nospecialize] def substCtxShared? (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    (ctx : @& Ctx Sig) → Option (Ctx Sig)
  | [] => none
  | c :: cs =>
      match c.substituteShared? T x t, substCtxShared? T x t cs with
      | none, none => none
      | some c', none => some (c' :: cs)
      | none, some cs' => some (c :: cs')
      | some c', some cs' => some (c' :: cs')

/-- **The case of `substitute x t` at `ctx`, where it changes the context**: the one case of the
checker's reduction (`checkSubstituteReduction`), computed in one pass that shares what it leaves
alone (`substCtxShared?`), without the defining equation where nothing else reads `?x`
(`dropDefinition`), and `none` where the reduction does not apply or its case is the context
(`substituteCase?_eq_some`).  Where no constraint changes, the case is the context unless the drop
takes the equation, which shortens it.  Where the context has the equation below argument-wise
symbols only, the case states it in front; it is compared with the context only where the drop
leaves it as long. -/
def substituteCase? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) (pos : Nat) : Option (Supply × Ctx Sig) :=
  if t.metas.contains x then none
  else if (ctx[pos]?.any (isSubstEquation x t) || ctx.any (isSubstEquation x t)) then
    match substCtxShared? registry.theory x t ctx with
    | some c => some (next, dropDefinition x t c)
    | none =>
        let d := dropDefinition x t ctx
        if d.length == ctx.length then none else some (next, d)
  else if (ctx[pos]?.any (hasSubstEquationBelow registry.theory x t)
      || ctx.any (hasSubstEquationBelow registry.theory x t)) then
    let c := next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
      ((substCtxShared? registry.theory x t ctx).getD ctx)
    let d := dropDefinition x t c.2
    if d.length == ctx.length && d == ctx then none else some (c.1, d)
  else none

/-- **The substitution of the definition `?x = t`**, as the substitution tier takes it
(`substitutionMove?`): where the context mentions `?x` outside the defining equation,
`substitute x t` with the equation's position (`substitutePos`), and its case where it changes
the context (`substituteCase?`), pruned where the syntactic closer closes it (`prunedCase`). -/
def substitutionFor? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  if !ctx.any (fun c => !definesIn x t c && constraintAnyMeta (· == x) c) then none else
  let pos := substitutePos registry.theory ctx x t
  match substituteCase? registry next ctx x t pos with
  | some c => some (.substitute x t pos, if prunedCase registry c.2 then [] else [c])
  | none => none

/-- **The substitution move**, with its cases, when the criteria's data asks for eager
substitution (`CriteriaData.eagerSubstitution`): `substitute x t` for the oldest definition
`?x = t` of the context (`substitutable`) whose metavariable the context mentions outside the
defining equation, and whose substitution changes the context.  A case the syntactic closer
closes is pruned, as every reduction's is (`prunedCase`).

Most nodes have no such definition: one pass over the context finds that no metavariable with a
definition occurs outside it, and nothing is substituted.  Where one does, the case is computed
in one pass that says whether it changes the context (`substituteCase?`), and the case is not
compared with the context (`substitutionFor?`).  `next` is the supply of `ctx`, which the case
keeps. -/
def substitutionMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  if !D.eagerSubstitution then none else
  match substitutable registry ctx with
  | [] => none
  | defs =>
      -- a metavariable with a definition, in a constraint that is not its defining equation
      let pending := fun (c : Constraint Sig) (m : TermMetaId) =>
        match defs.find? (·.1 == m) with
        | some (x, t) => !definesIn x t c
        | none => false
      if !ctx.any (fun c => constraintAnyMeta (pending c) c) then none else
      defs.reverse.findSome? fun (x, t) => substitutionFor? registry next ctx x t

/-! ### One node per step: substituting a slot

A merge leaves two names for one step: `#s = #t`.  Tamarin applies a node equation as a
substitution to the whole constraint system (`solveNodeIdEqs`, `substSystem`,
`lib/theory/src/Theory/Constraint/Solver/Reduction.hs:763, :569`), and two nodes at one id become
one (`setNodes`, `:621`), with their rule instances equated.  The search renames the larger slot to
the smaller (`substituteSlot s t`), as Tamarin's unifier eliminates the larger of two variables of
one sort (`unifyRaw`, `lib/term/src/Term/Unification.hs:276`), once the renaming makes no second
node at `s`: the collision tier, which comes first, equates the two nodes' parameters (`nodeEq`),
and the substitution tier substitutes those equations, so that the two nodes are one instance and
the renaming makes them one node.  Two nodes equal only modulo the theory keep their two slots, as
before.

A last position keeps its name: of two slots one of which is a last slot, the other is renamed.
Tamarin's induction hypothesis does not name its last node: it reads the atom `last(#t)`, which
holds of the node its system marks last (`sLastAtom`, renamed with the rest by `substLastAtom`,
`Reduction.hs:599`).  The step case writes that atom as `¬(#t < L)`, so the hypothesis names `L`;
renaming `L` would rewrite the hypothesis, and its instances would no longer be seen as the
hypothesis's (`CriteriaData.hypotheses`, which `Heuristic.induction` ranks by).  Keeping `L`
leaves the hypothesis as Tamarin's is, unchanged by the merge.  A last position that two slots
share otherwise is renamed with the rest, the smaller kept. -/

/-- **The time equations of the context between two slots**, each as the slot the renaming keeps
and the slot it renames, in the context's order: a last slot kept (`lastSlots`), else the
smaller. -/
def slotEquationPairs (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  let lasts := lastSlots ctx
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq a b)) =>
        if a = b then none else
        if lasts.contains b && !lasts.contains a then some (b, a)
        else if lasts.contains a && !lasts.contains b then some (a, b)
        else if a.val ≤ b.val then some (a, b) else some (b, a)
    | _ => none

/-- **Renaming `t` to `s` changes the context and makes no second node at `s`**: a constraint other
than the equations of `s` and `t` changes under it (`Constraint.renameSlot`), and every node at `t`
is a node at `s` already, or there is none at `s`.  An opened existential stays opened: its record
(`Constraint.solved`) is renamed with the rest, as Tamarin substitutes its solved formulas with the
system (`substSystem`), and the check reads the existential as opened by the record (`openedIn`),
whatever became of its instance. -/
def slotRenamable (ctx : Ctx Sig) (s t : TimeMetaId) : Bool :=
  ctx.any (fun c => !isSlotEquation s t c && c.mentionsSlot t && !decide (c.renameSlot s t = c)) &&
    (let atS := nodesAt ctx s
     atS.isEmpty || (nodesAt ctx t).all atS.contains)

/-- **The substitution of a slot**, with its cases: `substituteSlot s t` for the first time
equation of the context, `s` the slot it keeps and `t` the one it renames (`slotEquationPairs`),
where the renaming changes the context and makes no second node at `s` (`slotRenamable`).  A case
the syntactic closer closes is pruned (`prunedCases`). -/
def substituteSlotMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  (slotEquationPairs ctx).findSome? fun (s, t) =>
    if slotRenamable ctx s t then
      (prunedCases registry next ctx (.substituteSlot s t)).map fun cs => (.substituteSlot s t, cs)
    else none

/-! ### Rounds of substitutions

Tamarin's simplifier applies the whole substitution of its equation store to the constraint
system in each of its rounds (`substSystem`, `lib/theory/src/Theory/Constraint/Solver/
Reduction.hs:569`, called first in each round of `simplifySystem`, `Simplify.hs:83`), and looks at
the system again only after it.  The search does the same: where the substitution tier takes a
definition, the step goes on with the definitions after it, in the tier's order, each as the tier
takes it at the context the earlier ones leave (`substitutionFor?`), with no other test in
between (`roundMove?`); the next test of the context is after the round.  For the plan and the
model a round is the tier's substitutions one after another: each is a substitution of an
equation of its context (`RoundMove`, which the search's model takes:
`SearchReachable.substitute`). -/

/-- **A substitution of a round** at `ctx`, whose supply is `next`: the substitution tier's move
for some equation `?x = t` of the context (`substitutionFor?`), whether or not
it is the definition the tier takes first there. -/
def RoundMove (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (m : Reduction Sig × List (Supply × Ctx Sig)) : Prop :=
  ∃ x t, substitutionFor? registry next ctx x t = some m

/-- **The first definition of `ds` the substitution tier takes**, with its move, and the
definitions after it. -/
def firstSubstitution (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) :
    List (TermMetaId × Sig.GTermPattern) →
      Option ((Reduction Sig × List (Supply × Ctx Sig)) × List (TermMetaId × Sig.GTermPattern))
  | [] => none
  | (x, t) :: ds =>
      match substitutionFor? registry next ctx x t with
      | some m => some (m, ds)
      | none => firstSubstitution registry next ctx ds

/-- **The substitution move, with the definitions after it** in the tier's order, which a round
takes next (`roundMove?`): the move is the substitution move (`substitutionRound?_fst`). -/
def substitutionRound? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) :
    Option ((Reduction Sig × List (Supply × Ctx Sig)) × List (TermMetaId × Sig.GTermPattern)) :=
  if !D.eagerSubstitution then none else
  match substitutable registry ctx with
  | [] => none
  | defs =>
      let pending := fun (c : Constraint Sig) (m : TermMetaId) =>
        match defs.find? (·.1 == m) with
        | some (x, t) => !definesIn x t c
        | none => false
      if !ctx.any (fun c => constraintAnyMeta (pending c) c) then none else
      firstSubstitution registry next ctx defs.reverse

/-- The first definition the tier takes, without the ones after it. -/
theorem firstSubstitution_fst (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) :
    ∀ ds : List (TermMetaId × Sig.GTermPattern),
      (firstSubstitution registry next ctx ds).map (·.1) =
        ds.findSome? fun (x, t) => substitutionFor? registry next ctx x t
  | [] => rfl
  | (x, t) :: ds => by
      rw [firstSubstitution, List.findSome?_cons]
      dsimp only
      cases substitutionFor? registry next ctx x t with
      | some m => rfl
      | none => exact firstSubstitution_fst registry next ctx ds

/-- **The round's first move is the substitution move.** -/
theorem substitutionRound?_fst (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (ctx : Ctx Sig) (next : Supply) :
    (substitutionRound? registry D ctx next).map (·.1) = substitutionMove? registry D ctx next := by
  unfold substitutionRound? substitutionMove?
  split
  · rfl
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · exact firstSubstitution_fst registry next ctx _

/-- The right side of an equation of `?x` the constraint states, in either orientation. -/
def defOf (x : TermMetaId) : Constraint Sig → Option Sig.GTermPattern
  | .formula (.atom true (.mEq a b)) =>
      if a == .metaVar x then some b else if b == .metaVar x then some a else none
  | _ => none

/-- What a round does with its next definition: it ends (`stop`), passes over the definition
(`skip`), or takes the substitution (`move`). -/
inductive RoundStep (Sig : GProtocolSignature) where
  | stop
  | skip
  | move (m : Reduction Sig × List (Supply × Ctx Sig))

/-- **The round's next substitution**, of the definition `?x = t` the tier read at the round's
first context `ctx₀`, at the context `ctx` the earlier substitutions of the round leave, whose
supply is `next`.  The definition's equation is where `ctx₀` has it (`ctx₀.findIdx?`): a
substitution replaces each constraint where it stands, and a round takes none that states an
equation in front.  Its right side is read off that position of `ctx`, as the earlier
substitutions wrote it, and the tier's move for it is taken (`substitutionFor?`).  The round ends
at a definition `ctx₀` has below argument-wise symbols only, whose case states the equation in
front, or whose equation no longer reads as one of `?x`; it passes over a definition the tier
would not take: one whose right side now has `?x`, or applies a symbol where `?x` has a sort
condition (`substitutable`), or whose substitution changes nothing. -/
def roundMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx₀ : Ctx Sig) (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) : RoundStep Sig :=
  match ctx₀.findIdx? (isSubstEquation x t) with
  | none => .stop
  | some p =>
      match ctx[p]?.bind (defOf x) with
      | none => .stop
      | some u =>
          if u.metas.contains x || (appliesSymbol u && (atomMetas ctx).contains x) then .skip
          else match substitutionFor? registry next ctx x u with
            | some m => .move m
            | none => .skip

/-- **The substitution a round takes is a substitution of a round** (`RoundMove`). -/
theorem roundMove?_move {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx₀ : Ctx Sig} {next : Supply}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : roundMove? registry ctx₀ next ctx x t = .move m) : RoundMove registry next ctx m := by
  unfold roundMove? at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i u _
  split at h
  · cases h
  split at h
  · rename_i m' hm'
    cases h
    exact ⟨x, u, hm'⟩
  · cases h

/-! ### The substitution of a group's solution the definitions skip

The group solution replaces an equation by the definition of an unsorted metavariable
(`groupSolveMove?`), `?x = t`.  The definitions read the context's equations oldest first, and
skip one that would make them cyclic (`addDef`): where an older equation defines a metavariable of
`t` by an application with `?x`, they keep that one and skip `?x = t`, so the substitution tier,
which substitutes the definitions (`substitutable`), leaves `?x` where it is.  This happens after
the decomposition of an equation between pairs that hides a definition by a group term
(`hidesDefinition`): from `isFresh(?0)` and `<?2·?3, ?1> = <?0, ?1>`, the decomposition adds
`?2·?3 = ?0`, which the group solution replaces by `?3 = ?0·?2⁻¹`; the definitions still read
`?0 = ?2·?3` off the pair, so `?0` stays a product to the sort check, and the decomposition is
proposed again.  Tamarin applies the unifier of an equation to the whole constraint system
(`solveTermEqs`, `substSystem`, `lib/theory/src/Theory/Constraint/Solver/Reduction.hs`), so here
too the solution is substituted, by the substitution the checker has for every equation of the
context as it stands (`substitutionFor?`): the pair becomes `<?0, ?1> = <?0, ?1>`, and the leaf has
a solution with `?0` a fresh name. -/

/-- **The substitution of a group's solution the definitions skip**, with its cases: the
substitution tier's move (`substitutionFor?`) for the first equation `?x = t` of the context as
it stands, in either orientation, of a metavariable `?x` without a sort condition (`atomMetas`)
and without a definition (`ctxDefs`), whose right side is headed by a symbol of a group the
carrier records.  None under a carrier without groups. -/
def skippedSolutionMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if T.groups.isEmpty then none else
  let defs := ctxDefs T ctx
  let sorted := atomMetas ctx
  let skipped := fun (x : TermMetaId) (t : Sig.GTermPattern) =>
    !sorted.contains x && !hasDef defs x && T.groups.any (·.headed t)
  (eqTermList ctx).findSome? fun (l, r) =>
    match l, r with
    | .metaVar x, t | t, .metaVar x =>
        if skipped x t then substitutionFor? registry next ctx x t else none
    | _, _ => none

/-- **The substitution of a group's solution the definitions skip is a substitution of a round**
(`RoundMove`). -/
theorem skippedSolutionMove?_roundMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : skippedSolutionMove? registry ctx next = some m) : RoundMove registry next ctx m := by
  unfold skippedSolutionMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨l, r⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h <;> (try split at h) <;> first | exact ⟨_, _, h⟩ | cases h

/-! ## Moves for a leaf that is not yet a trace

A leaf without a move is a candidate attack, and `certify` builds a trace from it
(`SolvedForm.build`).  The moves above leave four things undone that a trace needs, each of
which Tamarin's constraint solving does:

* **an equation whose sides differ once the definitions are substituted**
  (`resolvedEquationMoves`): `?y = h(h(?x))` next to the definition `?y = h(?x)`, say.  Tamarin
  keeps its equations solved by unification; here `decomposeTermEq` reads such an equation on
  its substituted sides;
* **an action observed at a step that is none of its instance's** (`stepActionMoves`): the
  search takes the origin of an observation only at a slot without a rule.  Tamarin solves an
  action goal at a node that has a rule by unifying it with an action of that node's instance
  (`solveAction`, `Theory/Constraint/Solver/Goals.hs`).  Here too: `solveAction` takes it at
  the slot, one case per action of the node that it can be, with their equations;
* **a negated ordering `¬(#i < #j)` that the context leaves open** (`notBeforeMoves`): the
  trace's layout follows the orderings, and reads no negated one.  Tamarin splits it when it
  is inserted (`S_{¬,⋖}`); the search splits it only here, where it is still undecided.  Where
  the context records nodes of different rules at the two slots, the split has one case, the
  ordering, and Tamarin's ranking takes it with the simplifier's moves (`goalClass`): Tamarin's
  simplifier evaluates the equation of the two to false (`evalFormulaAtoms`), and no split
  arises.  Where the ordering with a last position puts the first slot at or before the second,
  the split has one case too, the equality; where the second is a last slot, the collision tier
  takes it before any goal (`lastEqualityMoves`), as Tamarin equates a slot with the last node
  when it inserts `last`;
* **an occurrence of a fact that no step supplies** (`producerAtMoves`): the search chases a
  fact pattern once, at its frontmost occurrence, and solves the other open premise positions of
  the pattern here, as Tamarin solves every premise of every node; its last tier solves every
  such position (`supplyMoves`).

They are proposed only at a node where no other move is accepted (`acceptedMoves`), in this
order, so a search that succeeds without them takes the steps it took before they existed. -/

/-- **The equations to solve on their substituted sides**: `decomposeTermEq l r` for an
equation of the context whose sides differ once its definitions are substituted (and modulo the
theory), when the substituted sides are two applications of one symbol, or one of them is a
metavariable. -/
def resolvedEquationMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let ctx := readCtx ctx
  match eqTermList ctx with
  | [] => []
  | eqs =>
      let defs := ctxDefs registry.theory ctx
      let n := defs.length + 1
      eqs.eraseDups.filterMap fun (l, r) =>
        if equated registry defs n l r then none else
        match resolveN defs n l, resolveN defs n r with
        | .func f as, .func g bs =>
            if f = g && as.length == bs.length then some (.decomposeTermEq l r) else none
        | .metaVar _, _ | _, .metaVar _ => some (.decomposeTermEq l r)
        | _, _ => none

/-- **The actions the rule instances of a context brought**, each at its slot: its nodes'
instances' (`Node.actions`).  It reads the context itself, not its expansion. -/
def ownActions (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.flatMap fun c => match c with
    | .node p n => n.actions.map (·, p)
    | _ => []

/-- The actions `A` and `B` are one for the context: argument by argument, the context has
their equation (`equated`, or as a constraint). -/
def sameActionIn (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (defs : List (TermMetaId × Sig.GTermPattern)) (A B : GActionPattern Sig) : Bool :=
  match actionArgEquations A B with
  | some eqs => eqs.all fun (a, b) =>
      equated registry defs (defs.length + 1) a b || ctx.contains (Constraint.eqTerm a b)
        || ctx.contains (Constraint.eqTerm b a)
  | none => false

/-- **The moves for an action observed at a step that is none of its instance's**: the
observations at a slot with a rule that no action a rule instance brought to that step is
(`ownActions`, `sameActionIn`), each solved at its slot (`solveAction`).  An attacker's step has
one action: an action its rule can log gets no origin there. -/
def stepActionMoves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let own := ownActions ctx
  let whole := ctx
  let ctx := readCtx ctx
  let obs := (observedList ctx).eraseDups.filter fun (_, s) => hasRuleAt whole s
  if obs.isEmpty then [] else
  let defs := ctxDefs registry.theory ctx
  let cls := slotClasses ctx
  let foreign := obs.filter fun (A, s) =>
    !own.any fun (B, p) =>
      classRep cls p.val == classRep cls s.val && sameActionIn registry ctx defs A B
  foreign.filterMap fun (A, s) =>
    match ruleAtSlot? whole s with
    | some R =>
        if R.role matches .attacker
            && R.rule.actions.any (fun ap => !registry.theory.clashAction ap A) then none
        else some (.solveAction s A)
    | none => none

/-- **The negated orderings to split**: `splitNotBefore i j` for a `¬(#i < #j)` of the context
that it leaves undecided: its slot equations do not identify the two slots, and its orderings
put neither before the other (`before`). -/
def notBeforeMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let ctx := readCtx ctx
  let negs := ctx.filterMap fun c => match c with
    | .formula (.atom false (.tLt i j)) => some (i, j)
    | _ => none
  match negs with
  | [] => []
  | negs =>
      let cls := slotClasses ctx
      negs.eraseDups.filterMap fun (i, j) =>
        if classRep cls i.val == classRep cls j.val || before ctx j i || before ctx i j then none
        else some (.splitNotBefore i j)

/-- **A premise the solved check reads by its edge**: a protocol fact, linear or persistent, an
output, a received message or a fresh name, as Tamarin solves every premise but a `KU` by an edge
(`DG2`).  A `KU` premise is a `KU` action before the step, logged when the step is added
(`withExploit`), and a `KD` premise is read with the attacker facts, by its chain or its source
case.  A `K` premise, the textbook attacker's knowledge, is read by its edge too; no rule below
the textbook attacker concludes `K` (`GRuleRegistry.noKB`), so no edge reaches it, and the check
fails there. -/
def byEdge : GFactPattern Sig → Bool
  | .ProtoFact _ _ | .Out _ | .In _ | .Fr _ | .K _ => true
  | _ => false

/-- A fact pattern with the definitions substituted. -/
def resolveFact (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (F : GFactPattern Sig) :
    GFactPattern Sig :=
  F.subst fun m => resolveN defs n (.metaVar m)

/-- **The premise positions that no step of the context supplies**: every premise of a node that
the check reads by its edge (`byEdge`: a protocol fact, linear or persistent, an output, a
received message or a fresh name) at a position no edge of the context ends at (in the class of
its slot), with the premise, the node's slot and the position.  A node with the premise `St(x)`
twice has two positions, so two occurrences at one slot.  Tamarin: every premise has an incoming
edge (`DG2_2`).  The context is read with its nodes, not through its expansion. -/
def unsuppliedOccurrences (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId × Nat) :=
  let positions := (nodePremisePositions ctx).filter fun (_, _, P) => byEdge P
  if positions.isEmpty then [] else
  let cls := slotClasses ctx
  let targets := edgeTargets ctx cls
  positions.filterMap fun (t, l, P) =>
    if targets.contains (classRep cls t.val, l) then none else some (P, t, l)

/-! ## Search outcome

A search that fails returns every leaf it could not close, with the path of moves that led
there.  Whether a leaf is solved is the solved check's to say (`SolvedCheck`), and what keeps the
search from a leaf that is not — a missing source, a bound, the fuel, or nothing it has a move
for — the goal table's (`SearchGoals`), which reads the gates of the move generators above; the
report names the most telling one. -/

/-- One step of a path from the root: the move taken at `ctx`, whose supply is `next`, and which
of its `cases` successor cases (0-based) the path follows. -/
structure PathStep (Sig : GProtocolSignature) where
  next : Supply
  ctx : Ctx Sig
  move : Reduction Sig
  case : Nat
  cases : Nat

/-- A leaf the search could not close: the search accepts no move there, or the fuel ran out
(`fuelOut`).  The flag `unexplored` says that the search did not explore the leaf further.  This
happens below an attacker move by the rules or a chain, once the subtree has left `rawLeafBound`
open leaves:
* `certify`'s search explores each later case by the steps that cost no fuel, and fails at the
  first step that costs some, out of fuel;
* `refute`'s outline leaves the later case itself open.
`next` is the leaf's supply, `memo` its path's bookkeeping, `path` the moves from the root to
it. -/
structure OpenLeaf (Sig : GProtocolSignature) where
  next : Supply
  ctx : Ctx Sig
  memo : Memo Sig
  fuelOut : Bool
  path : List (PathStep Sig) := []
  unexplored : Bool := false

end Tamalean.Engine.Refutation.Search
