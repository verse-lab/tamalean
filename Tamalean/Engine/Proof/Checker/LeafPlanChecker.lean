module

public import Tamalean.Engine.Proof.Checker.RedundancyChecker
public import Tamalean.Engine.Proof.Constraints.FreshTwice
public import Tamalean.Engine.Proof.Constraints.GroupConflict
public import Tamalean.Engine.Proof.Constraints.Last

/-!
# The plan checker: plans with an explicit leaf for every case

The kernel checks every refutation plan with `checkLeafPlan`.  A `LeafPlan` has a sub-plan for
**every** case of every reduction, and at each leaf a **hint** (`LeafHint`) that says how that
leaf is closed:

* `lean`: the leaf is an obligation.  The checker collects its context, and the soundness theorem
  (`checkLeafPlan_sound`, in the proof library) asks for a proof that no valuation realizes it on
  the trace.  The tactics prove each such obligation in Lean's context, with `omega` and `grind`
  on the leaf's constraints as hypotheses (`Leaf.closeLeaf`, `LeafAutomation.lean`): a leaf of a
  plan by hand that no test of the search closes.
* `closer c keep`: the kernel evaluates the one reflected closer `c` the hint names
  (`NamedCloser.check`) on the leaf's constraints at the positions `keep` (`Ctx.atPositions`),
  and nothing else; a leaf it does not close so rejects the plan.  Every test the search closes a
  leaf by is such a closer.  The search names the constraints the closer needs
  (`Search.leafKeep`), one to eight on the examples' plans, of leaves of up to some two hundred:
  on a Diffie–Hellman leaf of 155 to 188 constraints `openContra` takes 28 to 34 ms on the whole
  leaf and 5 to 6 ms on the three it needs, and on a leaf of MinimalPSK's nonce secrecy of 168
  constraints the syntactic closer takes 5.0 s on the whole leaf and 2.6 ms on the three it
  needs.

The reductions are checked unpruned (`checkReductionFromG`): no closer runs on a case that is not
a leaf.  `solveAction` and `solvePremise` take the cases of the data's graph sources first, where
one applies (`CriteriaData.graphSources`), and every reduction is otherwise `checkReductionFromR`'s.
The checker returns the obligations in the order of the plan's leaves, or `none` when it rejects
the plan.  It takes the data `D` of the criteria and the evidence of the registry
(`RegistryEvidence`); over every trace, the data of no criteria (`checkLeafPlan_sound_all`).

**New names.**  The checker carries the supply of new slots and metavariables down the plan
(`checkLeafPlanFrom`): each reduction takes its new names from the supply of its context and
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

mutual
/-- **The checker of a plan with explicit, hinted leaves, from a supply**, over the traces
criteria with the data `D` keep: the contexts of its leaves hinted `lean`, in the plan's order,
or `none` if it rejects the plan (a reduction does not apply, a reduction's cases and the
sub-plans differ in number, a named closer does not close the constraints its leaf names, or a
reduction that marks a construction node has a sub-plan with a leaf hinted `lean`).
`next` is the supply of `ctx`; each case of a reduction is checked from its own. -/
def checkLeafPlanFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : LeafPlan Sig → Option (List (Ctx Sig))
  | .leaf .lean => some [ctx]
  | .leaf (.closer c keep) =>
      if c.check registry D (ctx.atPositions keep) then some [] else none
  | .reduce r cases =>
      match checkReductionFromG registry D next ctx r with
      | none => none
      | some ctxs =>
          if r.marksConstruction && !LeafPlan.closesAllList cases then none
          else checkLeafPlanListFrom registry D ctxs cases
/-- Companion of `checkLeafPlanFrom`: each case, from its supply, with its sub-plan, the
obligations appended. -/
def checkLeafPlanListFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (LeafPlan Sig) → Option (List (Ctx Sig))
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | c :: ctxs, plan :: plans =>
      match checkLeafPlanFrom registry D c.1 c.2 plan,
          checkLeafPlanListFrom registry D ctxs plans with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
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
