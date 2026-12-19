module

public import Tamalean.Engine.Search.SearchGoals
public import Tamalean.Engine.Search.LoopBreakers
public import Tamalean.Engine.Proof.Sources.SourceCases

/-!
# Unfolding a goal into a table of cases

Tamarin precomputes *sources*: it solves a goal such as `KU(senc(t1, t2))` or `KU(~t)` once, on an
empty constraint system, and stores the cases that leaves (`precomputeSources`,
`lib/theory/src/Theory/Constraint/Solver/Sources.hs`).  Here such a table entry is a **checked
plan**: a plan with an explicit leaf for every case (`LeafPlan`), run on the bare goal with the
reductions every plan uses (`Checker.SourceEntry`, `Proof/Sources/SourceCases.lean`).  The
contexts of its open leaves, which the plan checker returns (`checkLeafPlan`), are the entry's
cases, each with the nodes, the edges and the chains the reductions recorded.

This file is the untrusted part: the unfolding that builds an entry's plan.  Nothing here is
evaluated by the kernel; an entry is as good as its certificate (`SourceEntry.CheckedOn`): the
plan checker's verdict on its plan, and a proof of the contradiction of each leaf it marks
closed.

**The unfolding** of the bare goal `KU(q)` at the slot `entrySlot` (`unfoldMove?`), in this order:

* the simplification, at every step (`simplifyMove?`): a merge of two slots that log one `KU` or
  conclude one `KD`, the ordering of a deconstruction before a construction of one term, an eager
  split, where the criteria's data enable them, as Tamarin's simplifier runs before every step of
  its precomputation (`solveAllSafeGoals`);
* `solveAction` on the goal: the rules that log `KU(q)`, a construction rule, whose `KU` premises
  stay goals of the case, and `coerce`;
* `solvePremise` on a `KD` premise that no edge and no chain ends at (the `coerce`'s): the step
  that receives a new message, and the chain from it;
* `solvePremise` on the receiving step's `Out` premise: one case per rule and `Out` conclusion of
  it, the sending step (`chainMoves`);
* `solvePremise` on a protocol-fact premise of the sending step: with a premise depth `depth`
  above `0`, one that has at most one producer, and so on into the premises of that producer,
  through at most `depth` edges (`singleProducerMove?`, `premiseSteps`), unless that producer is
  a rule already on the path from the sending step (a loop breaker, which Tamarin leaves a goal
  too, `safeGoal`): only the depth would end such a loop, and pick the case.  The same for the
  premises of a step that solves an action a seed brings (see the refinement below), as for a
  sending step's.  A premise with several producers stays a goal of the case, and an `In`, `Fr`
  or `KU` premise is never solved: it is exploited when its node is inserted
  (`exploitPremises`).  Tamarin solves every protocol-fact premise of a source's case
  (`solveAllSafeGoals`), with a case split where several rules conclude the fact; the purpose
  here is the one a single producer already serves, a variable that gets its sort from the rule
  that produces it.  **With the premise depth `0`**, the default (`PremiseBound.breakers`), the
  unfolding does as Tamarin: every protocol-fact premise of every protocol step of the case,
  through any number of edges, one case per producer, but a loop breaker of the registry
  (`TamarinRanking.loopBreakers`, Tamarin's `useAutoLoopBreakersAC`);
* `chainStep` on the chain, until it ends or the search would not extend it (`chainMoves`): at a
  message variable the context sorts neither fresh nor public (`chainWaitsAt?`), where the leaf
  is a case with its chain, a partial deconstruction; or at the search's bound on a chain's
  steps (`chainDepthBound`).

A case one of the search's closers closes at once (`leafHint`) is a closed leaf, at every step.

**Goals in normal form.**  The goal of a symbol with a table of variants in the carrier says that
the application is irreducible (`tableGoals`): `KU(exp(?0, ?1))` with
`irreducible (exp(?0, ?1))`, Tamarin's goal in normal form, and at the head of a ground equation
`KU(verify(?0, …))` with `irreducible (verify(?0, …))`.  So the cases of an entry are those of an
application of its symbol: a branch in which a step concludes a term of another head, a pair, a
name, a signature, `true()`, is closed at once by the closer that compares the heads
(`irreducibleHead`), which the kernel evaluates; at `exp`, one in which a construction at `inv`
would conclude it is closed once the construction's node is marked irreducible too, as is one in
which a construction at `mult` would, once that node is marked irreducible up to the arrangement
of its factors (`constructionNormal`, by the closing suffix of the search that drops a branch).
The symbols of a group the carrier records (`mult`, `inv`, xor's `⊕`) get no entry.

**Cases in normal form.**  Where the unfolding has no other move on a branch, it splits the term
the case's step concludes on the variants of its symbol and decomposes the equation of that term
with the goal's (`normalFormMove?`: `variants`, then `irreducibleEq`), as the search would at
every use of the case.  So the entry of `KU(exp(?0, ?1))` stores its case of `d_exp` with
`?0 = $g` and `?1 = mult(~?3, ?6)`, printed `KU(exp($g, mult(~?3, ?6)))`, and its case of `ku_exp`
with the premises `KU(?0)` and `KU(?1)`; a case in which the step's term is no normal form is
closed there, once, in the table.  Tamarin precomputes its sources over the variants of the rules
and stores each case with the goal's variables substituted (`precomputeSources`,
`Theory/Constraint/Solver/Sources.hs:396`), and matches a use against them argument by argument
(`matchToGoal`, `Sources.hs:279`).  The same holds at every symbol with a table of variants, at
the head of a ground equation (`verify`) too.

**Dropping a branch.**  Where the unfolding has no move left, the bounded search
(`goGreedyFrom`, so that attacker facts no source abstracts go by the rules and by
chains) is run on the branch with `fuel`.  If it returns a plan, the branch is dropped: the plan,
with its explicit leaves (`leafPlanOf`), is that branch of the entry's plan.  Otherwise the branch
is a case, as it was before the attempt.  With no fuel the search takes only the steps that cost
none (`Memo.freeStep`).  On a branch with formulas other than atoms (the seeds, and what their
instances added) the search runs first on the branch without them, on which it would otherwise
spend its fuel, and the plan it finds is read on the whole branch (`dropPlan?`).

**Refining a partial deconstruction.**  A branch the search does not drop and whose chain waits at
a message variable is a partial deconstruction.  Tamarin refines such a case with its sources
lemmas (`refineWithSourceAsms`, `Theory/Constraint/Solver/Sources.hs`): it adds their formulas,
saturates again, and splits the disjunctions their instances bring, which it splits only where a
chain waits at a message variable (`splitAllowed`).  The unfolding does the same with the entry's
seeds (`refineMove?`): where a chain waits, the instance of a seed whose guard the case matches
(`saturationMove?`); on a path that took one, the opening of every formula (`formulaMoves`: a
disjunction split, an existential opened) and the action other than `KU` logged at a slot
without a node that a disjunct brings, solved by the rules (`actionGoalMove?`); then the
unfolding goes on as before, from each case, and solves the premises of the step that solved
such an action as it solves a sending step's (`premiseSteps`): Tamarin saturates a refined source
as it saturates a raw one (`saturateSources`, called by `refineWithSourceAsms`), and solves
every premise of that step that is no loop breaker (`safeGoal`).  So `OUT_R_1(m2)`, solved by
`R_1`, brings `R_1` with its `!Ltk` and `!Pk` premises solved by `Register_pk`, as in Tamarin's
refined source.  An entry without seeds has no formula to refine with, and its partial
deconstructions stay cases.

**What the plan checker returns.**  `checkLeafPlan` returns the leaves hinted to Lean's context:
the entry's cases, and the closed leaves that no reflected closer closes, which are obligations
Lean's automation proves, as in every plan.  An entry records both, in the plan's order
(`SourceEntry.leaves`), a leaf marked closed where a test of the search judged it closed; the
unfolding gives the test with it (`Unfolded.reasons`).

An entry is computed with a model's criteria data, or with the data of no criteria, where its
plan is one over every trace.

**Premise goals.**  A premise of a rule that is a protocol fact has an entry of its own
(`unfoldPremiseEntry`), Tamarin's source of a protocol fact (`protoGoals`): its goal is the rule's
node, its plan solves the premise first, and the unfolding then goes on as above, from the goal's
step as from a receiving step (`premiseGoalSlot`).

**Seeds.**  The unfolding may start from the goal with proved lemmas in front (`unfoldEntry` with
`seeds`, `SourceEntry.start`): the refinement takes their instances, and the bounded search that
ends a branch may take them too, as `certify`'s search takes those of the lemmas it seeds.  The
entry records them, and its cases leave them out, with every formula of a leaf but the atoms that
are not negated, as Tamarin's refined sources keep no formula (`SourceEntry.unseed`).  A model's
table is computed without seeds (`unfoldTable`); the entries of goals asked for one by one may be
refined by lemmas (`unfoldGoalsData`).

**For the elaborator.**  The command that emits a model's table (`source_table`,
`Tactics/SourceTables.lean`) gets the table as signature-independent data (`EntryData`,
`unfoldTableData`), as the tactics get a plan (`LeafPlanData`), and rebuilds it as literal
terms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Graph (Printer)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The bare goal -/

/-- The slot of an entry's goal. -/
@[expose] def entrySlot : TimeMetaId := ⟨0⟩

/-- **The bare goal** `KU(q)`: the action, logged at `entrySlot`, and nothing else; with
`normal`, the condition that `q` is in normal form (`Constraint.irreducible`); with `fresh`, the
condition that `q` is a fresh name. -/
@[expose] def bareGoal (q : Sig.GTermPattern) (fresh : Bool := false) (normal : Bool := false) : Ctx Sig :=
  Constraint.observed (.KU q) entrySlot ::
    ((if normal then [.irreducible q] else []) ++
      (if fresh then [.termCondition (.isFresh q)] else []))

/-- **The symbols of the groups the carrier records** (`GTheory.groups`): the operation and the
inverse of each (Diffie–Hellman's `mult` and `inv`, xor's `⊕`). -/
@[expose] def groupSymbols (T : GTheory Sig) : List Sig.FunSym :=
  T.groups.flatMap fun G => G.op :: G.inv.toList

/-- **The bare goal of the pattern `q`**, as a model's table has it: `KU(q)`; for a metavariable,
the goal of a fresh name; for an application of a symbol with a table of variants in the carrier
(`variantsOf`: Diffie–Hellman's `exp`, the head of a ground equation), with the condition that `q`
is irreducible (see `tableGoals`). -/
@[expose] def patternGoal (T : GTheory Sig) (q : Sig.GTermPattern) : Ctx Sig :=
  match q with
  | .metaVar _ => bareGoal q true
  | .func f ps => bareGoal q (normal := (variantsOf T f ps.length).isSome)
  | _ => bareGoal q

/-- **The goals of a model's table**: `KU(f(?0, …, ?(n−1)))` for every symbol `f` of the signature
that is no destructor, has an argument, is no head the criteria's data `D` splits (a transparent
head or a union, whose `KU` is never solved), and is no symbol of a group the carrier records
(`groupSymbols`); and `KU(?0)` for a fresh name `?0`.

**Goals in normal form.**  A pattern stands for the normal forms of its instances, so
`KU(exp(?0, ?1))` alone holds of every message: `exp(t, one)` is `t`; and `KU(verify(?0, …))`,
at the head of a ground equation, holds of `true()` too.  Where the carrier has a table of
variants for `f` (`variantsOf`: Diffie–Hellman's `exp`, the head of a ground equation), the goal
also says that `f(?0, …)` is irreducible, as Tamarin's goal is a term in normal form (its
normal-form condition N1): the entry then covers only the instances that are applications of
`f`, and a use supplies the condition from the variant split the search makes before it chases
the `KU` (`Search.kuSplit?`), also at the table of a ground equation's head, which the search
splits otherwise only where an equation has the application for a side
(`SymbolVariants.equationsOnly`).  A symbol without a table, at which the carrier normalizes
argument-wise, needs none.  A group's symbols get no entry: no use could establish their
condition, and Tamarin has no sources for its implicit symbols `*` and `inv` either; their `KU`
is solved by the rules. -/
@[expose] def tableGoals (T : GTheory Sig) (D : CriteriaData Sig) : List (Ctx Sig) :=
  let groups := groupSymbols T
  let apps := Sig.toGTermSignature.funSymbols.filterMap fun f =>
    let n := Sig.toGTermSignature.funArity f
    if Sig.toGTermSignature.isDestructor f || n == 0
        || D.transparent.any (fun p => p.1 == f && p.2 == n) || D.unions.contains f
        || groups.contains f then none
    else some (patternGoal T (.func f ((List.range n).map fun k => .metaVar ⟨k⟩)))
  apps ++ [patternGoal T (.metaVar ⟨0⟩)]

/-- **The theory is a destructor layer over free constructors, with ground equations or
without**, read off the theory itself: it is structural (`GTheory.constructorStructural`), or
every symbol that is no destructor and has an argument is argument-wise (`GTheory.argwise`) or has
a table of variants for equations only (`SymbolVariants.equationsOnly`), the table the layer
records for the head of each of its ground equations (`GroundRules.ruleVariants`).  The layer's
other symbols that are not argument-wise are the constants its ground equations return, which have
no argument.  The carrier of `builtins: signing` passes: `verify` has its table, `true` is a
constant, and every other symbol is argument-wise.  Diffie–Hellman's, xor's and multiset union's
fail, at `exp`, `⊕` and `+`.

A ground equation brings no deconstruction rule (`c_verify` and `c_true` are constructions, as in
Tamarin), so over such a theory the chains of a table are those of the destructor equations.  The
source-table commands read it to decide whether a table is worth making
(`Interactive.structuralOrGroundLayer`, the frontend's `emitSourceTables`); no certificate reads
it. -/
@[expose] def _root_.Tamalean.Engine.GTheory.structuralOrGroundLayerB (T : GTheory Sig) : Bool :=
  T.constructorStructural || Sig.toGTermSignature.funSymbols.all fun f =>
    let n := Sig.toGTermSignature.funArity f
    Sig.toGTermSignature.isDestructor f || n == 0 || T.argwise f
      || (variantsOf T f n).any (·.equationsOnly)

/-- The fresh name of a bare goal: the term its condition sorts fresh (`bareGoal` with `fresh`). -/
@[expose] def goalFreshName? (goal : Ctx Sig) : Option Sig.GTermPattern :=
  goal.findSome? fun c => match c with
    | .termCondition (.isFresh q) => some q
    | _ => none

/-- **The guard of the entry of a bare goal**: for a fresh name, the test of the atomic source
(`honestFreshGuard`); for another goal, none. -/
@[expose] def goalGuard (goal : Ctx Sig) : (TermMetaId → Sig.GTermPattern) → Ctx Sig → Bool :=
  match goalFreshName? goal with
  | some q => honestFreshGuard q
  | none => fun _ _ => true

/-! ## The moves of the unfolding -/

/-- **The goal's action**, while the context has no node at the goal's slot: `solveAction` on the
`KU` logged there. -/
def goalMove? (ctx : Ctx Sig) : Option (Reduction Sig) :=
  if (nodesAt ctx entrySlot).isEmpty then
    ctx.findSome? fun c => match c with
      | .formula (.atom true (.action (.KU q) s)) =>
          if s == entrySlot then some (.solveAction entrySlot (.KU q)) else none
      | _ => none
  else none

/-- **A `KD` premise of a node that no edge and no chain of the context ends at**, when only
`irecv` and deconstruction rules conclude `KD` (`GRuleRegistry.kdFromOutputsB`): `solvePremise`
on it has one case, the receiving step and the chain.  Without that fact about the registry the
premise has a case per rule that concludes `KD`, each with a `KD` premise of its own, and is left
a goal. -/
def kdPremiseMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Option (Reduction Sig) :=
  if !registry.kdFromOutputsB then none else
  let cls := slotClasses ctx
  let ends := edgeTargets ctx cls ++ ctx.filterMap fun c => match c with
    | .chain _ _ t l => some (classRep cls t.val, l)
    | _ => none
  (nodePremisePositions ctx).findSome? fun (t, l, P) => match P with
    | .KD _ => if ends.contains (classRep cls t.val, l) then none else some (.solvePremise t l)
    | _ => none

/-- The slots of the context's receiving steps, its nodes of `irecv`. -/
def receivingSteps (ctx : Ctx Sig) : List TimeMetaId :=
  ctx.filterMap fun c => match c with
    | .node s n => if n.rule = AttackerRules.irecv Sig then some s else none
    | _ => none

/-- **The steps that feed the steps `into`** through the context's edges, through at most `depth`
of them: the sources of the edges into `into`, then the sources of the edges into those, and so
on.  From the receiving steps, the first are the sending steps. -/
def feedingSteps (ctx : Ctx Sig) : Nat → List TimeMetaId → List TimeMetaId
  | 0, _ => []
  | depth + 1, into =>
      let srcs := (ctx.filterMap fun c => match c with
        | .edge p _ t _ => if into.contains t then some p else none
        | _ => none).eraseDups
      if srcs.isEmpty then [] else srcs ++ feedingSteps ctx depth srcs

/-- **The rules of the steps on the path from the step at `t`** toward the receiving steps: the
step at `t` and every step it feeds through the context's edges. -/
def pathRules (ctx : Ctx Sig) (t : TimeMetaId) : List (GLawfulProtocolRule Sig) :=
  let edges := ctx.filterMap fun c => match c with
    | .edge p _ u _ => some (p, u)
    | _ => none
  -- the steps fed from `t`, one edge further each round: no more rounds than edges
  let reach := (List.range edges.length).foldl (fun seen _ =>
    (seen ++ edges.filterMap fun (p, u) => if seen.contains p then some u else none).eraseDups)
    [t]
  reach.flatMap fun s => (nodesAt ctx s).map (·.rule)

/-- **The step of a premise goal**, as a root of the premise following: the entry's slot, where
the context's node there is of a protocol rule, the goal of a premise entry
(`unfoldPremiseEntry`).  A `KU` goal's step at that slot is the attacker's (a construction,
`coerce`, the generation of a fresh name), and none is a root: a protocol rule logs no `KU`
(`GProtocolRule.actionsProtocolOnly`). -/
def premiseGoalSlot (ctx : Ctx Sig) : List TimeMetaId :=
  if (nodesAt ctx entrySlot).any (·.rule.role == .protocol) then [entrySlot] else []

/-- **The protocol steps that feed no step**, but the step of a premise goal
(`premiseGoalSlot`): the steps that solve an action a seed's instance brings
(`actionGoalMove?`: `OUT_I_1(m1) @ #j`, solved by `I_1`).  Every other protocol step of a case
feeds one: a sending step the receiving step, and the producer of a premise the step whose
premise it solves.  So a table without seeds has none. -/
def unfedSteps (ctx : Ctx Sig) : List TimeMetaId :=
  let feeds := ctx.filterMap fun c => match c with
    | .edge p _ _ _ => some p
    | _ => none
  let goal := premiseGoalSlot ctx
  (ctx.filterMap fun c => match c with
    | .node s n =>
        if n.rule.role == .protocol && !feeds.contains s && !goal.contains s then some s
        else none
    | _ => none).eraseDups

/-- **How far the unfolding follows protocol-fact premises** (`singleProducerMove?`), read off
the premise depth of the table (`ofDepth`, `tamalean.sourceTableDepth`):

* `edges n`: a premise with at most one producer, through at most `n` edges from the receiving
  step, the step of a premise goal or a step that feeds none (`premiseSteps`); with `0`, none;
* `breakers bs`: as Tamarin precomputes its sources, every protocol-fact premise of every
  protocol step of the case that is no loop breaker, the premise at position `l` of a rule named
  `r` being one where `(r, l) ∈ bs`, with one case per rule that produces it (`safeGoal` in
  `solveAllSafeGoals`, `Theory/Constraint/Solver/Sources.hs:156-162`). -/
inductive PremiseBound where
  | edges (n : Nat)
  | breakers (bs : List (String × Nat))
  deriving Inhabited

/-- **The premise bound of the premise depth `depth`**: `0` until Tamarin's loop breakers of the
registry (`TamarinRanking.loopBreakers`), else through at most `depth` edges.  Every cycle of
the premise solving relation has a loop breaker on it (`Engine/Search/LoopBreakers.lean`), so
the unfolding until them ends. -/
def PremiseBound.ofDepth (registry : GRuleRegistry Sig) [RegistryCarrier registry] (depth : Nat) :
    PremiseBound :=
  if depth == 0 then .breakers (TamarinRanking.loopBreakers registry) else .edges depth

/-- **The steps whose premises the unfolding solves**, through at most `depth` edges (with the
bound `breakers`, through any number of them): those that
feed a receiving step or the step of a premise goal (`feedingSteps`, the sending steps first, one
edge away), and the steps that feed no step (`unfedSteps`, one edge away too, as a sending step)
with the steps that feed them.  Within `depth`, these are all the protocol steps of a case but
the step of a premise goal, whose premises, but the one its goal names, are those of the step
the entry is used at.  Tamarin solves the premises of every step of a source's case, those of the
steps a sources lemma brings in included, when it saturates the source after the refinement
(`safeGoal` in `solveAllSafeGoals`, called by `saturateSources` from `refineWithSourceAsms`,
`Theory/Constraint/Solver/Sources.hs`). -/
def premiseSteps (ctx : Ctx Sig) (bound : PremiseBound) : List TimeMetaId :=
  -- until the loop breakers, through any number of edges: a path of edges has fewer than the
  -- context has constraints
  let depth := match bound with
    | .edges n => n
    | .breakers _ => ctx.length
  let unfed := if depth == 0 then [] else unfedSteps ctx
  feedingSteps ctx depth (receivingSteps ctx ++ premiseGoalSlot ctx) ++ unfed ++
    feedingSteps ctx (depth - 1) unfed

/-- **A protocol-fact premise with at most one producer**, of a step whose premises the unfolding
solves (`premiseSteps`: a step that feeds a receiving step, the step of a premise goal or a step
that feeds none, through at most `depth` edges), at a position no edge ends at: `solvePremise` on
it, with its cases, when at most one of them is not closed at once (`leafHint`), and the rule of
that one is no rule already on the path from the premise's step to the receiving step, to the
step of the premise goal or to the step that feeds none (`pathRules`).  The first such premise of
the context.  A premise a rule on the path produces is a loop breaker: Tamarin does not solve it
when it precomputes its sources (`safeGoal`, `Theory/Constraint/Solver/Sources.hs`), and it stays
a goal of the case, as it would stay with `depth` reached, but at the first turn of the loop.

**With the bound `breakers`** (`PremiseBound`, the premise depth `0`): a premise of every protocol
step of the case, through any number of edges, that is no loop breaker of the registry, whatever
the number of its producers, one case each, as Tamarin solves every premise goal that is no loop
breaker when it precomputes a source (`safeGoal`, `Theory/Constraint/Solver/Sources.hs:156-162`).
The test of a rule on the path stays: where the loop breakers cut every cycle it never holds, and
it bounds the producers on a path by the rules all the same. -/
def singleProducerMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (bound : PremiseBound) (next : Supply) (ctx : Ctx Sig) :
    Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let steps := premiseSteps ctx bound
  if steps.isEmpty then none else
  let cls := slotClasses ctx
  let solved := edgeTargets ctx cls
  (nodePremisePositions ctx).findSome? fun (t, l, P) => match P with
    | .ProtoFact _ _ =>
        if !steps.contains t || solved.contains (classRep cls t.val, l) then none else
        let breaker := match bound with
          | .edges _ => false
          | .breakers bs => (nodesAt ctx t).any fun n => bs.contains (n.rule.name, l)
        if breaker then none else
        let r : Reduction Sig := .solvePremise t l
        (checkReductionFromR registry D next ctx r).bind fun cases =>
          let open_ := cases.filter fun c => (leafHint registry D c.2).isNone
          -- the producing step is the case's node at the supply's next slot
          let loop := open_.any fun c =>
            ((nodesAt c.2 ⟨next.slot⟩).head?.map (·.rule)).any (pathRules ctx t).contains
          let few := match bound with
            | .edges _ => open_.length ≤ 1
            | .breakers _ => true
          if few && !loop then some (r, cases) else none
    | _ => none

/-- **The simplification** at `ctx`, whose supply is `next`: the first of the moves the criteria's
data `D` enable before any other (`eagerMoves`: the merges of two slots that log one `KU` or
conclude one `KD`, the ordering of a deconstruction before a construction of one term, the eager
splits) that the checker accepts and that adds a constraint (`progresses`), or closes every case,
with its cases.  Tamarin's simplifier merges, orders and splits so before every step of its
precomputation (`solveAllSafeGoals`), as the search does before every move (`rankedMoves`).
With the data of no criteria there is none. -/
def simplifyMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let rc := readCtx ctx
  (eagerMoves registry D ctx).findSome? fun r =>
    (checkReductionFromR registry D next ctx r).bind fun cs =>
      if cs.isEmpty || progresses ctx cs rc then some (r, cs) else none

/-- **The next move of the unfolding** at `ctx`, whose supply is `next`, with its cases: the
simplification (`simplifyMove?`); else the goal's action (`goalMove?`); else an open `KD` premise
(`kdPremiseMove?`); else the `Out` premise of a receiving step a chain starts at (`chainMoves`);
else a protocol-fact premise with at most one producer (`singleProducerMove?`); else the first
link of a chain the search extends (`chainMoves`).  `none` where the unfolding ends. -/
def unfoldMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (bound : PremiseBound)
    (next : Supply) (ctx : Ctx Sig) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let cases := fun (r : Reduction Sig) =>
    (checkReductionFromR registry D next ctx r).map fun cs => (r, cs)
  match simplifyMove? registry D next ctx with
  | some m => some m
  | none =>
  match goalMove? ctx with
  | some r => cases r
  | none =>
  match kdPremiseMove? registry ctx with
  | some r => cases r
  | none =>
  let chains := chainMoves registry ctx
  match chains.find? fun r => r matches .solvePremise _ _ with
  | some r => cases r
  | none =>
  match singleProducerMove? registry D bound next ctx with
  | some m => some m
  | none => chains.head?.bind cases

/-- **An action other than `KU` logged at a slot without a node**, the first in the context's
order: `solveAction` on it, whose cases are the rules that log it.  A disjunct of a seed's instance
brings such an action (`OUT_BOB(m) @ #j`), which Tamarin solves as a safe goal when it saturates
a source (`safeGoal`, `Theory/Constraint/Solver/Sources.hs`).  The step that solves it feeds no
step, and the unfolding then solves its premises (`premiseSteps`). -/
def actionGoalMove? (ctx : Ctx Sig) : Option (Reduction Sig) :=
  (observedList (readCtx ctx)).findSome? fun (A, s) => match A with
    | .KU _ => none
    | _ => if (nodesAt ctx s).isEmpty then some (.solveAction s A) else none

/-- **The refinement** at `ctx`, whose supply is `next`, on a path whose bookkeeping is `memo`:
where a chain of the context waits at a message variable (`chainWaitsAt?`), or on a path that took
an instance already, the opening of a formula of the context (`formulaMoves`: a disjunction split,
an existential opened); on a path that took an instance, an action other than `KU` logged at a
slot without a node (`actionGoalMove?`); where a chain waits, the first new instance of a
guarded universal of the context (`saturationMove?`), a seed's.  Each with its cases, where the
checker accepts it.  So a seed is instantiated only in a partial deconstruction, and the
disjunctions of its instance split there, as Tamarin splits them only where a chain waits at a
message variable (`splitAllowed`). -/
def refineMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (memo : Memo Sig)
    (next : Supply) (ctx : Ctx Sig) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let cases := fun (r : Reduction Sig) =>
    (checkReductionFromR registry D next ctx r).map fun cs => (r, cs)
  let waiting := (openChains ctx).any fun (s, k, _, _) =>
    (chainWaitsAt? registry ctx s k).isSome
  let refined := !memo.applied.isEmpty
  if !waiting && !refined then none else
  match (formulaMoves registry.theory ctx memo).findSome? cases with
  | some m => some m
  | none =>
  match (if refined then actionGoalMove? ctx else none).bind cases with
  | some m => some m
  | none => if waiting then (saturationMove? registry ctx memo true next).bind cases else none

/-! ## The unfolding -/

/-- What the unfolding collects, in the plan's order: the leaves the plan checker returns, each a
case (`none`) or a closed leaf with the test that judged it closed; the branches closed at once,
and those the search dropped with a plan. -/
structure UnfoldAcc (Sig : GProtocolSignature) where
  leaves : Array (Ctx Sig × Option NamedCloser) := #[]
  closed : Nat := 0
  dropped : Nat := 0

instance : Inhabited (UnfoldAcc Sig) := ⟨{}⟩

instance : Inhabited (LeafPlan Sig) := ⟨.leaf .lean⟩

/-- Record a closed leaf, hinted `h` and judged closed by `c`: one the plan checker returns when
it is hinted to Lean's context. -/
def UnfoldAcc.close (acc : UnfoldAcc Sig) (h : LeafHint) (c : NamedCloser) (ctx : Ctx Sig) :
    UnfoldAcc Sig :=
  if h == .lean then { acc with leaves := acc.leaves.push (ctx, some c) } else acc

/-- Record the case `ctx`. -/
def UnfoldAcc.keep (acc : UnfoldAcc Sig) (ctx : Ctx Sig) : UnfoldAcc Sig :=
  { acc with leaves := acc.leaves.push (ctx, none) }

/-- **The plan that drops the branch at `ctx`**, whose supply is `next`, with its explicit
leaves, and what the unfolding collects with it: the plan the bounded search finds with `fuel`,
first on the branch without its formulas other than atoms (the seeds, and what their instances
added), on which the search would otherwise spend its fuel, then on the whole branch; the plan is
read on the whole branch either way (`leafPlanOf`), so the leaves it gives are the checker's
there.  `none` where neither attempt gives one. -/
def dropPlan? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat)
    (acc : UnfoldAcc Sig) (next : Supply) (ctx : Ctx Sig) :
    Option (LeafPlan Sig × UnfoldAcc Sig) :=
  let on := fun (c : Ctx Sig) =>
    match (goGreedyFrom (StateSpec.none registry D) (some rawLeafBound) fuel next c {}).1 with
    | .ok plan =>
      (leafPlanOf registry D false {} next ctx (settleChain registry D next c plan.get)).map
        fun (lp, found) =>
          let acc := found.leaves.foldl (fun acc (c, h, r) =>
            if h == .lean then { acc with leaves := acc.leaves.push (c, r) } else acc) acc
          (lp, { acc with dropped := acc.dropped + 1 })
    | .error _ => none
  let atoms := ctx.filter fun c => match c with
    | .formula (.atom _ _) => true
    | .formula _ => false
    | _ => true
  (if atoms.length < ctx.length then on atoms else none).orElse fun _ => on ctx

/-- **The branch at `ctx` where the unfolding ends**, whose supply is `next`: dropped, with the
plan the bounded search finds for it with `fuel`, given its explicit leaves (`dropPlan?`); or a
case. -/
def dropOrKeep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat)
    (acc : UnfoldAcc Sig) (next : Supply) (ctx : Ctx Sig) : LeafPlan Sig × UnfoldAcc Sig :=
  (dropPlan? registry D fuel acc next ctx).getD (.leaf .lean, acc.keep ctx)

/-- **The normal form of a case** at `ctx`, whose supply is `next`, on a path whose bookkeeping is
`memo`: the first move on an equation the variants of a symbol solve (`variantEquationMoves`)
that the checker accepts and that adds a constraint (`progresses`), or closes every case, with its
cases: `irreducibleEq` where both sides are irreducible applications of one symbol, else the split
of a side on the variants of its symbol, else the split of an application inside an equation at
which the occurs check stops on its way to a metavariable.  The splits where the counts of a group
stop are left out (`atGroups`): the search makes them where a proof needs them, and in a table
they would mark an exponentiation irreducible in most cases of a Diffie–Hellman entry, at three
times the plan.  Where the unfolding has no other move, the equation left
is the one between the term the case's step concludes and the goal's term: the case of `d_exp`
with `exp($g, mult(~?3, ?6)) = exp(?0, ?1)` gets `?0 = $g` and `?1 = mult(~?3, ?6)`, and the
cases in which the step's term is no normal form are closed here.  So a case is stored in normal
form with the goal's arguments defined, as Tamarin stores a precomputed source (`precomputeSources`,
`Theory/Constraint/Solver/Sources.hs:396`; its case's substitution `(~k.10*x.16) <~ {t.2}`), and a
use meets the goal's arguments one by one (`matchToGoal`, `Sources.hs:279`), with nothing left to
split or decompose at the entry's symbol.  None under a carrier without tables of variants. -/
def normalFormMove? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (memo : Memo Sig)
    (next : Supply) (ctx : Ctx Sig) : Option (Reduction Sig × List (Supply × Ctx Sig)) :=
  let rc := readCtx ctx
  (variantEquationMoves registry ctx memo (atGroups := false)).findSome? fun r =>
    (checkReductionFromR registry D next ctx r).bind fun cs =>
      if cs.isEmpty || progresses ctx cs rc then some (r, cs) else none

/-- **The unfolding from `ctx`**, whose supply is `next`, on a path whose bookkeeping is `memo`:
a leaf if a closer of the search closes `ctx` at once; else the next move (`unfoldMove?`); else
the case's normal form (`normalFormMove?`), with the path's bookkeeping after it; else the branch
dropped, where the bounded search finds a plan (`dropPlan?`); else the refinement
(`refineMove?`), with the path's bookkeeping after it, as the search keeps it (`Memo.update`);
else the branch is a case.  The cases of a move are each unfolded from their own supply.  It
ends: every move solves a goal of the context, the premises it follows are bounded by `bound`
(through so many edges, or until a loop breaker, which every cycle of the premise solving
relation has on it; and never through a rule already on the path),
the chains by the search's bound, the normal form splits a side of an equation once on a path
(`Memo.variantSplit`) and decomposes an equation into ones between arguments, and the refinement
takes each instance and opens each formula
once on a path, and an instance matched at what earlier instances added only up to the search's
bound (`reuseChainBound`). -/
partial def unfoldFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat) (bound : PremiseBound)
    (acc : UnfoldAcc Sig) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig := {}) :
    LeafPlan Sig × UnfoldAcc Sig :=
  let go := fun (r : Reduction Sig) (cases : List (Supply × Ctx Sig)) (memo : Memo Sig) =>
    let (subs, acc) := cases.foldl (fun (subs, acc) c =>
      let (p, acc) := unfoldFrom registry D fuel bound acc c.1 c.2 memo
      (subs.push p, acc)) ((#[] : Array (LeafPlan Sig)), acc)
    (.reduce r subs.toList, acc)
  match leafHint registry D ctx with
  | some (h, c) => (.leaf h, { acc.close h c ctx with closed := acc.closed + 1 })
  | none =>
      match unfoldMove? registry D bound next ctx with
      | some (r, cases) => go r cases memo
      | none =>
      match normalFormMove? registry D memo next ctx with
      | some (r, cases) => go r cases (memo.update registry D ctx r next)
      | none =>
      match dropPlan? registry D fuel acc next ctx with
      | some dropped => dropped
      | none =>
      match refineMove? registry D memo next ctx with
      | some (r, cases) => go r cases (memo.update registry D ctx r next)
      | none => (.leaf .lean, acc.keep ctx)

/-- **What the unfolding gives for a bare goal**: the table entry (`Checker.SourceEntry`), a leaf
of it marked closed where a test of the search judged it closed; for each leaf, in the entry's
order, that test (`none`: a case); the branches closed at once, and those the search closed
with a plan. -/
structure Unfolded (Sig : GProtocolSignature) where
  entry : SourceEntry Sig
  reasons : List (Option NamedCloser)
  closed : Nat
  dropped : Nat

/-- **The entry of the bare goal `goal`**, with the criteria's data `D` (the data of no criteria:
the entry over every trace): the unfolding from the goal with the seeds `seeds` in front
(`SourceEntry.start`; none by default), from its ceilings, the supply the plan checker starts
from.  The seeds are closed formulas, proved lemmas seeded above the goal's names
(`ReusableLemma.seeded`, `goalSeeds`), whose instances refine a partial deconstruction
(`refineMove?`) and which the bounded search may instantiate where it drops a branch.
`fuel` is the bounded search's on each branch where the unfolding ends, and `bound` says how far
protocol-fact premises are followed (`PremiseBound`).  The entry of a fresh name has the guard
of the atomic source (`goalGuard`). -/
@[expose] def unfoldEntryWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (goal : Ctx Sig) (fuel : Nat) (bound : PremiseBound) (seeds : List (NNFFormula Sig) := []) :
    Unfolded Sig :=
  let start := ({ goal, plan := .leaf .lean, leaves := [], seeds } : SourceEntry Sig).start
  let (plan, acc) := unfoldFrom registry D fuel bound {} (Supply.ofCtx start) start
  let leaves := acc.leaves.toList
  { entry := { goal, plan, leaves := leaves.map fun l => (l.1, l.2.isSome),
               guard := goalGuard goal, seeds }
    reasons := leaves.map (·.2), closed := acc.closed, dropped := acc.dropped }

/-- **The entry of the bare goal `goal`** with the premise depth `depth` (`PremiseBound.ofDepth`:
`0` until the loop breakers), as `unfoldEntryWith`. -/
@[expose] def unfoldEntry (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (goal : Ctx Sig)
    (fuel : Nat := 0) (depth : Nat := 0) (seeds : List (NNFFormula Sig) := []) : Unfolded Sig :=
  unfoldEntryWith registry D goal fuel (PremiseBound.ofDepth registry depth) seeds

/-- **A model's table** with the premise bound `bound`: the entry of each of its goals
(`tableGoals`). -/
@[expose] def unfoldTableWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat)
    (bound : PremiseBound) : List (Unfolded Sig) :=
  (tableGoals registry.theory D).map fun goal => unfoldEntryWith registry D goal fuel bound

/-- **A model's table** with the premise depth `depth` (`PremiseBound.ofDepth`: `0` until the
loop breakers, computed once for the table). -/
@[expose] def unfoldTable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat := 0)
    (depth : Nat := 0) : List (Unfolded Sig) :=
  unfoldTableWith registry D fuel (PremiseBound.ofDepth registry depth)

/-! ## Premise goals

Tamarin precomputes a source for every protocol fact as well as for `KU` goals: the goal
`F(t.1, …, t.n) ▶₀ #i`, a premise of some step, for every fact tag and arity in the rules but `KU`,
`KD`, `Out`, `In` and `Fr` (`protoGoals`, `absProtoFacts`,
`Theory/Constraint/Solver/Sources.hs`).  Its raw cases are the rules that conclude the fact
(`initialSource`), and each case is saturated: every premise of a producer that is no `KU` and no
loop breaker is solved too (`solveAllSafeGoals`), so that the source of a session's state brings
the session's earlier steps and their set-up premises.

Here a **premise goal** is a premise of a rule: the rule's node at the entry's slot, a
metavariable for each of its parameters (`premiseGoal`), and the position of the premise.  Its
entry's plan starts by solving that premise (`solvePremise`), and the unfolding goes on as for a
`KU` goal, the goal's step a root of the premise following (`premiseGoalSlot`), so the premises
of the producers are solved as there: by default each that is no loop breaker; with a depth
above `0`, where they have one producer, through `depth` edges, but at a loop.
An entry is for one rule's premise, where Tamarin's source is for a fact: a use matches the goal's
node against the node at the premise (`GraphSource.useAtPremise?`), as the constraint language
names a step's rule.  So there is an entry per premise position of a protocol fact in a rule
(`premiseGoals`), and the consumer's pattern is unified with the producers' conclusions when the
entry is computed, where Tamarin unifies it at a use. -/

/-- **The goal of a premise of the rule `lr`**: its node at the entry's slot, its parameters
metavariables (`Node.ofSubst` with `.metaVar`), and nothing else.  The position of the premise is
the entry's plan's (`SourceEntry.premise?`). -/
@[expose] def premiseGoal (lr : GLawfulProtocolRule Sig) : Ctx Sig :=
  [.node entrySlot (Node.ofSubst lr .metaVar)]

/-- **The premise goals of a registry**: for every rule and every position of a premise that is a
protocol fact (no `In`, `Out`, `Fr`, `KU` or `KD`), the rule's goal (`premiseGoal`) and the
position, in the registry's order.  Only protocol rules have such premises
(`GProtocolRule.premisesProtocolOnly`). -/
@[expose] def premiseGoals (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List (Ctx Sig × Nat) :=
  registry.rules.flatMap fun lr =>
    lr.rule.premises.zipIdx.filterMap fun (P, l) => match P with
      | .ProtoFact _ _ => some (premiseGoal lr, l)
      | _ => none

/-- **The entry of the premise `l` of the goal's step**, with the criteria's data `D`: the plan
solves that premise first (`solvePremise` at the entry's slot), one case per rule conclusion
that unifies with it, Tamarin's `initialSource`, and each case is unfolded as an entry's
(`unfoldFrom`), the goal's step a root of the premise following (`premiseGoalSlot`).  No seeds,
and no guard. -/
@[expose] def unfoldPremiseEntryWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (goal : Ctx Sig) (l : Nat) (fuel : Nat) (bound : PremiseBound) : Unfolded Sig :=
  let r : Reduction Sig := .solvePremise entrySlot l
  let (plan, acc) : LeafPlan Sig × UnfoldAcc Sig :=
    match checkReductionFromR registry D (Supply.ofCtx goal) goal r with
    | some cases =>
        let (subs, acc) := cases.foldl (fun (subs, acc) c =>
          let (p, acc) := unfoldFrom registry D fuel bound acc c.1 c.2
          (subs.push p, acc)) ((#[] : Array (LeafPlan Sig)), ({} : UnfoldAcc Sig))
        (.reduce r subs.toList, acc)
    | none => (.leaf .lean, ({} : UnfoldAcc Sig).keep goal)
  let leaves := acc.leaves.toList
  { entry := { goal, plan, leaves := leaves.map fun l => (l.1, l.2.isSome) }
    reasons := leaves.map (·.2), closed := acc.closed, dropped := acc.dropped }

/-- **The entry of the premise `l` of the goal's step** with the premise depth `depth`
(`PremiseBound.ofDepth`), as `unfoldPremiseEntryWith`. -/
@[expose] def unfoldPremiseEntry (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (goal : Ctx Sig) (l : Nat) (fuel : Nat := 0) (depth : Nat := 0) : Unfolded Sig :=
  unfoldPremiseEntryWith registry D goal l fuel (PremiseBound.ofDepth registry depth)

/-- **A model's table of premise goals**: the entry of each of its premise goals
(`premiseGoals`), with the premise depth `depth` (`PremiseBound.ofDepth`, computed once for the
table). -/
@[expose] def unfoldPremiseTable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (fuel : Nat := 0) (depth : Nat := 0) : List (Unfolded Sig) :=
  let bound := PremiseBound.ofDepth registry depth
  (premiseGoals registry).map fun (goal, l) => unfoldPremiseEntryWith registry D goal l fuel bound

/-- **The lemmas seeded in front of a goal**, as `certify` seeds them (`Seed.seedLemmas`): each in
its turn above the names of the context so far, the last in front.  Each seed with the position
of its lemma in `lemmas` and the offsets it is seeded at (`ReusableLemma.seeded`), in the order of
the context it starts. -/
@[expose] def goalSeeds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (lemmas : List (ReusableLemma registry))
    (goal : Ctx Sig) : List (NNFFormula Sig × Nat × Nat × Nat) :=
  (lemmas.zipIdx.foldl (fun (ctx, seeds) (L, k) =>
    let offM := ctxTermCeil ctx
    let offT := ctxSlotCeil ctx
    let φ := L.seeded offM offT
    (.formula φ :: ctx, (φ, k, offM, offT) :: seeds)) (goal, [])).2

/-! ## A case, for a comparison

What a case of an entry is, in the terms Tamarin prints a source's case in: the rule that sent
the message, the message, the `KU` goals left open, the deconstruction steps of the chain, and
whether a chain is left. -/

/-- A case of an entry, printed. -/
structure CaseView where
  /-- The goal's term, after the case's equations. -/
  goal : String
  /-- The rule of the step at the goal's slot: a construction rule, or `coerce`. -/
  rule : String
  /-- The rules of the sending steps, each with the output's pattern after the case's
  equations. -/
  sent : List (String × String)
  /-- The rules of the other protocol steps of the case, the producers of solved premises. -/
  producers : List String
  /-- The rules of the chain's deconstruction steps, in the chain's order. -/
  deconstructions : List String
  /-- The `KU` goals left open: logged at a slot without a node, and no `KU` of a message
  variable nothing sorts, nor of a public name. -/
  keys : List String
  /-- The other `KU` logged at a slot without a node, which are no goals to Tamarin. -/
  trivial : List String
  /-- The protocol-fact premises no edge ends at. -/
  premises : List String
  /-- The chains not unfolded: each with the metavariable it waits at, or stopped by the
  search's bound on a chain's steps. -/
  chains : List String
  deriving Repr, Inhabited

/-- **The view of the case `ctx`** (`CaseView`), its patterns printed after its definitions, each
metavariable marked with its sort (`leafPrinter`). -/
def caseView (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : CaseView :=
  let pr := leafPrinter registry ctx
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let fresh := freshMetasR defs n rc
  let nodes := ctx.filterMap fun c => match c with
    | .node s nd => some (s, nd)
    | _ => none
  let receivers := receivingSteps ctx
  let sent := ctx.filterMap fun c => match c with
    | .edge p k t _ =>
        if receivers.contains t then
          (nodes.find? (·.1 == p)).bind fun (_, nd) =>
            (nd.conclusion? k).map fun F => (nd.rule.rule.name, pr.fact F)
        else none
    | _ => none
  let senders := ctx.filterMap fun c => match c with
    | .edge p _ t _ => if receivers.contains t then some p else none
    | _ => none
  let cls := slotClasses ctx
  let solved := edgeTargets ctx cls
  -- a premise goal's step, and the step and position of the edge into it
  let goalStep := (nodesAt ctx entrySlot).head?.filter (·.rule.role == .protocol)
  let into := ctx.findSome? fun c => match c with
    | .edge p _ t l => if t == entrySlot then some (p, l) else none
    | _ => none
  let premiseCase : Option (Node Sig × TimeMetaId × Nat) := match goalStep, into with
    | some n, some (p, l) => some (n, p, l)
    | _, _ => none
  let logged := (observedList rc).filterMap fun (A, s) => match A with
    | .KU t => if (nodesAt ctx s).isEmpty then some t else none
    | _ => none
  let isGoal := fun (t : Sig.GTermPattern) =>
    !(unconstrainedMeta defs n fresh t || publicName defs n t)
  { goal := match premiseCase with
      | some (n, _, l) => ((n.premise? l).map pr.fact).getD ""
      | none => (ctx.reverse.findSome? fun c => match c with
        | .formula (.atom true (.action (.KU q) s)) =>
            if s == entrySlot then some (pr.act (.KU q)) else none
        | _ => none).getD ""
    rule := match premiseCase with
      | some (_, p, _) => ((nodesAt ctx p).head?.map (·.rule.rule.name)).getD ""
      | none => ((nodesAt ctx entrySlot).head?.map (·.rule.rule.name)).getD ""
    sent := sent.reverse
    producers := (nodes.filterMap fun (s, nd) =>
      if nd.rule.role matches .attacker then none
      else if senders.contains s then none
      else if premiseCase.isSome && (s == entrySlot || premiseCase.any (·.2.1 == s)) then none
      else some nd.rule.rule.name).reverse
    deconstructions := (nodes.filterMap fun (_, nd) =>
      if nd.rule.rule.isDeconstruction then some nd.rule.rule.name else none).reverse
    keys := ((logged.filter isGoal).map pr.pat).reverse
    trivial := ((logged.filter (!isGoal ·)).map pr.pat).reverse
    premises := ((nodePremisePositions ctx).filterMap fun (t, l, P) => match P with
      | .ProtoFact _ _ =>
          if solved.contains (classRep cls t.val, l) || (premiseCase.isSome && t == entrySlot)
          then none else some (pr.fact P)
      | _ => none).reverse
    chains := (openChains ctx).map fun (s, k, t, l) =>
      let ends := s!"(#{s.val}, {k}) ~~> (#{t.val}, {l})"
      match chainWaitsAt? registry ctx s k with
      | some m => s!"{ends} waits at ?{m.val}"
      | none => s!"{ends} stopped after {chainDepth registry ctx t l} steps" }

/-- **The name Tamarin gives such a case** when it prints a precomputed source: `c_f` for the
construction at `f` (here `ku_f`), `fresh` for the generation of a fresh name (`gen_fresh`), and
else the rule of the step that sent the message the case receives (`Alice_recvAndSend`), or, for
a premise goal, the rule of the step that produced the premise (`Send_First_Init`). -/
def CaseView.tamarinName (v : CaseView) : String :=
  if v.rule == "gen_fresh" then "fresh"
  else if v.rule.startsWith "ku_" then "c_" ++ (v.rule.drop 3).toString
  else match v.sent.head? with
    | some (r, _) => r
    | none => v.rule

/-- A case's view on one line. -/
def CaseView.render (v : CaseView) : String :=
  let list := fun (xs : List String) => if xs.isEmpty then "—" else String.intercalate ", " xs
  let sent := v.sent.map fun (r, o) => s!"{r} sends {o}"
  s!"{v.goal} by {v.rule}" ++
    (if v.sent.isEmpty then "" else s!" | {String.intercalate "; " sent}") ++
    (if v.producers.isEmpty then "" else s!" | premises from {list v.producers}") ++
    (if v.deconstructions.isEmpty then "" else s!" | chain {list v.deconstructions}") ++
    s!" | open KU: {list v.keys}" ++
    (if v.trivial.isEmpty then "" else s!" | KU that is no goal: {list v.trivial}") ++
    (if v.premises.isEmpty then "" else s!" | open premises: {list v.premises}") ++
    (if v.chains.isEmpty then "" else s!" | chain left: {list v.chains}")

/-- The goal of an entry, printed: its action, a fresh name marked. -/
@[expose] def goalText (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (goal : Ctx Sig) : String :=
  ((goal.filterMap fun c => match c with
    | .formula (.atom true (.action A _)) => some ((leafPrinter registry goal).act A)
    | _ => none).head?).getD ""

/-- A number as subscript digits, as Tamarin prints a premise's position (`▶₀`). -/
def subscript (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c =>
    Char.ofNat (c.toNat - '0'.toNat + '₀'.toNat))

/-- **The goal of an entry, printed**: for a premise goal (`SourceEntry.premise?`), the premise
with its position and its rule, as Tamarin prints a premise goal (`St_I_1(…) ▶₀ I_2`); else its
action (`goalText`). -/
@[expose] def entryText (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (e : SourceEntry Sig) : String :=
  match e.premise?, e.goal with
  | some l, .node _ n :: _ =>
      let P := ((n.premise? l).map (leafPrinter registry e.goal).fact).getD "?"
      s!"{P} ▶{subscript l} {n.rule.rule.name}"
  | _, _ => goalText registry e.goal

/-- **An entry in the comparison form**: its goal, what the unfolding closed and dropped, and one
line per case. -/
def Unfolded.render (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (u : Unfolded Sig) : List String :=
  let e := u.entry
  s!"{entryText registry e}: {plural e.cases.length "case" "cases"}, {u.closed} closed at \
      once, {u.dropped} dropped by the search, plan of {leafPlanSize e.plan} nodes" ::
    e.cases.map fun c => s!"  {(caseView registry c).render}"

/-! ## A table for the elaborator

The table as the command that emits it reads it: signature-independent data, evaluated compiled
and rebuilt there as literal terms, as a plan is (`LeafPlanData`). -/

/-- **An entry for the elaborator**: its goal, its seeds as formula constraints, and for each seed
the position of its lemma among those the entry is refined by with the offsets it is seeded at
(`goalSeeds`), from which the elaborator states that it holds; its plan and its leaves, encoded,
in the plan's order; for each leaf the test that judged it closed (`none`: a case) and the mask of
the constraints a proof of its contradiction reads (`leafKeepWide`); the fresh name of the goal,
whose entry has the atomic source's guard; the goal printed; and the unfolding's counters. -/
structure EntryData where
  goal : List Checker.ConstraintD
  seeds : List Checker.ConstraintD := []
  seedLemmas : List (Nat × Nat × Nat) := []
  plan : Checker.LeafPlanD
  leaves : List (List Checker.ConstraintD)
  reasons : List (Option NamedCloser)
  keep : List (List Bool)
  fresh : Option Checker.PatD
  text : String
  closed : Nat
  dropped : Nat
  nodes : Nat
  deriving Inhabited

/-- An unfolded entry, encoded; `none` if a part of it cannot be. -/
@[expose] def Unfolded.data? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (u : Unfolded Sig) :
    Option EntryData := do
  let e := u.entry
  let goal ← Checker.encodeCtx registry e.goal
  let seeds ← Checker.encodeCtx registry (e.seeds.map Constraint.formula)
  let plan ← Checker.encodeLeafPlan registry e.plan
  let leaves ← e.leafCtxs.mapM (Checker.encodeCtx registry)
  let fresh ← match goalFreshName? e.goal with
    | some q => (Checker.encPat Sig q).map some
    | none => some none
  some { goal, seeds, plan, leaves, reasons := u.reasons
         keep := (e.leafCtxs.zip u.reasons).map fun (l, r) => leafKeepWide registry D r l
         fresh, text := entryText registry e, closed := u.closed, dropped := u.dropped
         nodes := leafPlanSize e.plan }

/-- **The cases of a table's entries, encoded** (`SourceEntry.cases`), in the table's order, for a
table with seeds; `none` for a table without seeds, whose cases are its open leaves as they are,
or if one does not encode.  What `source_table` writes out for a table with seeds, whose cases the
kernel would otherwise compute in every declaration that reads them (`graphSourcesWith`). -/
@[expose] def tableCasesData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (table : List (SourceEntry Sig)) :
    Option (List (List (List Checker.ConstraintD))) :=
  if table.all (·.seeds.isEmpty) then none
  else table.mapM fun e => e.cases.mapM (Checker.encodeCtx registry)

/-- **Data of cases, encoded** (`Checker.CaseData`: what each case adds, what the check at a use
asks, the two ceilings), for each list of them, or `none` if one does not encode.  What
`source_case_data` writes out as literals. -/
@[expose] def encodeCaseData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (datas : List (List (Checker.CaseData Sig))) :
    Option (List (List (List Checker.ConstraintD × List Checker.ConstraintD × Nat × Nat))) :=
  datas.mapM fun ds => ds.mapM fun d => do
    pure (← Checker.encodeCtx registry d.kept, ← Checker.encodeCtx registry d.asked,
      d.termCeil, d.slotCeil)

/-- **A model's table for the elaborator** (`unfoldTable`, encoded), or why there is none. -/
@[expose] def unfoldTableData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat := 0)
    (depth : Nat := 0) : Except String (List EntryData) :=
  match (unfoldTable registry D fuel depth).mapM (·.data? registry D) with
  | some t => .ok t
  | none => .error "an entry of the table could not be encoded"

/-- **A model's table of premise goals for the elaborator** (`unfoldPremiseTable`, encoded), or
why there is none. -/
@[expose] def unfoldPremiseTableData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (fuel : Nat := 0) (depth : Nat := 0) : Except String (List EntryData) :=
  match (unfoldPremiseTable registry D fuel depth).mapM (·.data? registry D) with
  | some t => .ok t
  | none => .error "an entry of the table could not be encoded"

/-- **The entries of the bare goals `goals`, refined by the lemmas `lemmas`, for the elaborator**:
for each goal, its entry unfolded with the lemmas seeded in front (`goalSeeds`), so that its partial
deconstructions are refined by them (`refineMove?`), encoded, with the lemma and the offsets of
each seed; or why there is none. -/
@[expose] def unfoldSeededData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (goals : List (Ctx Sig)) (lemmas : List (ReusableLemma registry)) (fuel : Nat := 0)
    (depth : Nat := 0) : Except String (List EntryData) :=
  let bound := PremiseBound.ofDepth registry depth
  let entry := fun (goal : Ctx Sig) => do
    let seeds := goalSeeds lemmas goal
    let d ← (unfoldEntryWith registry D goal fuel bound (seeds.map (·.1))).data? registry D
    some { d with seedLemmas := seeds.map (·.2) }
  match goals.mapM entry with
  | some t => .ok t
  | none => .error "an entry of the table could not be encoded"

/-- **The entries of the goals `goals`, refined by the lemmas `lemmas`, for the elaborator**: for
each pattern `q`, the entry of `KU(q)` (`patternGoal`), refined by the lemmas
(`unfoldSeededData`). -/
@[expose] def unfoldGoalsData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (goals : List Sig.GTermPattern) (lemmas : List (ReusableLemma registry)) (fuel : Nat := 0)
    (depth : Nat := 0) : Except String (List EntryData) :=
  unfoldSeededData registry D (goals.map (patternGoal registry.theory)) lemmas fuel depth

/-- **A model's table refined by the lemmas `lemmas`, for the elaborator**: the entry of each of
its goals (`tableGoals`), refined by the lemmas (`unfoldSeededData`), as Tamarin refines every
precomputed source by the model's sources lemmas. -/
@[expose] def unfoldRefinedTableData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat := 0) (depth : Nat := 0) :
    Except String (List EntryData) :=
  unfoldSeededData registry D (tableGoals registry.theory D) lemmas fuel depth

end Tamalean.Engine.Refutation.Search
