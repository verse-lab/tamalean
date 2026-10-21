import Tamalean.Engine.Search.Goals

/-!
# The search's driver: its tiers, its fuel and its loop

The move generators and the readers of a context are in `RefutationSearch.lean`; the open goals
of a leaf, which the solved check reports, in `Goals.lean`.  This module is above both: it ranks
the generators' moves in tiers (`rankedMoves`, `acceptedMoves`), from the eager moves to the
moves a leaf that is not yet a trace still needs (`completionMoves`), the chases the bounds
deferred (`deferredMoves`) and the moves the loop backstops deferred (`backstopMoves`); it counts
the fuel (`Memo.freeStep`, `Memo.step`); and it runs the greedy search (`goGreedyBudget`,
`synthPlanE`), which emits a minimal plan, and the step tactics' outline (`outline`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The later tiers: a leaf that is not yet a trace, and the deferred moves -/

/-- **The occurrence moves**, for the goals of the reader that no step supplies an occurrence
(`SolvedForm.unsuppliedGoals`, which the solved check reports from), of a fact pattern this path
has chased: the frontmost occurrence of a pattern is `producerMoves`' to chase, under its gates,
and the others are chased here.  They are not chased through a last-resort schema.

**A premise position is solved once per path**, whether or not the path chased its occurrence.
A protocol fact that the search solves by position (`positional`) is chased at its position, by
`solvePremise`: the goal's position for a fact the check reads by edges, else an open position
of a node (`openPosition?`), and the case's edge closes the position.  So a node with two
premises of one linear fact, `[St(x), St(x)]`, gets both positions solved: they are two goals.

**An occurrence that the path chased already is chased again only in the last tier.**  The path's
bookkeeping records the occurrence each chase takes (`Memo.chasedAt`: by `producer`, at the
frontmost occurrence, or here), and this tier does not chase such an occurrence again: the
search's last tier does (`supplyMoves`), where the search has no other move.  A chase gives an
occurrence a producer in each of its source cases.  An occurrence that still has no supplier after
it lacks something else, which another chase, adding the same cases at fresh names, does not give
it either: a path that chases it again does so until the fuel runs out.  Two such cases:
* an equation between the producer's conclusion and the fact that holds only modulo the
  theory, which no move solves: under xor, one between two sums with no metavariable among the
  summands, as for the output of a covering exposure case
  (`Tamalean/Test/Attacker/XorGap.lean`); or `Out(~x' ++ $A)` against `Out(~x ++ ?y)` under
  multiset union.  Tamarin unifies the two modulo the theory;
* two steps that consume one linear fact that one step concludes, with no fresh name to
  identify the two: the new producer is identified with the first.  Tamarin identifies the two
  consumers (a linear conclusion has one outgoing edge, `enforceEdgeUniqueness`).
Such a leaf gives no trace: no step of it supplies the occurrence. -/
def producerAtMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  if memo.chased.isEmpty then [] else
  (SolvedForm.unsuppliedGoals registry ctx ctx).filterMap fun g => match g with
    | .unsupplied F s position =>
        if memo.chased.contains F && !chasedLast refs F then
          match (if positional refs F then position.or (openPosition? ctx F s) else none) with
          | some l => some (.solvePremise s l)
          | none => if memo.chasedAt.contains (F, s) then none else some (.producerAt F s)
        else none
    | _ => none

/-- **The moves for a leaf that is not yet a trace**, in the order they are tried: the
equations on their substituted sides, the negated orderings, the actions observed at a step,
and the occurrences without a supplier. -/
def completionMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  resolvedEquationMoves registry ctx ++ notBeforeMoves ctx ++ stepActionMoves registry ctx
    ++ producerAtMoves registry refs ctx memo

/-- **A step of the context supplies the occurrence of `F` at `#s` modulo the theory**, where the
check counts the occurrence (it is not a linear fact that the step at `#s` consumes): a
conclusion that the context records, at a class other than the class of `#s` that the orderings
let come before it, is `F` with every argument `equated` after the definitions.  The check
counts the steps that supply an occurrence by the facts as they are after the definitions
(`unsuppliedOccurrences`), so such an occurrence can be a goal of the reader: `'g'^~a` where the
step concludes `'g'^(~a·~k·~k⁻¹)`, say.  Another chase adds the same source cases at fresh names,
and supplies it no better. -/
def suppliedModulo (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (F : GFactPattern Sig)
    (s : TimeMetaId) : Bool :=
  let rc := readCtx ctx
  !(F.isLinear && rc.contains (.premiseAt F s)) &&
    let defs := ctxDefs registry.theory rc
    let cls := slotClasses rc
    rc.any fun c => match c with
      | .conclusionAt G p =>
          classRep cls p.val != classRep cls s.val && !before rc s p &&
            match sourceFactEquations G F with
            | some eqs => eqs.all fun (a, b) => equated registry defs (defs.length + 1) a b
            | none => false
      | _ => false

/-- **The move that answers a goal of the reader that no step supplies an occurrence**: for the
premise position `l` of the node at `#s` of a fact the search solves by position (`positional`),
its solution there (`solvePremise s l`); otherwise the chase of the occurrence (`premiseMove`:
the solution of an open position of a node for a fact solved by position, else `producer F` at
the frontmost occurrence of `F` and `producerAt F s` at another).  None for an occurrence that a
step of the context supplies modulo the theory (`suppliedModulo`): the chase supplies it no
better. -/
def supplyMove {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) : SolvedForm.Goal Sig → Option (Reduction Sig)
  | .unsupplied F s (some l) =>
      some (if positional refs F then .solvePremise s l else premiseMove refs ctx F s)
  | .unsupplied F s none =>
      if suppliedModulo registry ctx F s then none else some (premiseMove refs ctx F s)
  | _ => none

/-- **The moves for every occurrence that no step supplies**, one for each goal of the reader
(`SolvedForm.unsuppliedGoals`), whatever the path's bookkeeping says (`supplyMove`), but for an
occurrence that a step supplies modulo the theory (`suppliedModulo`).  The search's last tier
proposes them last: the earlier tiers propose the moves for the goals that the bookkeeping does
not defer (`producerMoves`, `producerAtMoves`), so these are the goals that it defers: an
occurrence the path chased already, and a fact that the search does not track (`openPremises`:
an edge solves every occurrence of the fact as the search reads the edges, or the fact is a copy
under the renaming that the merges give). -/
def supplyMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  (SolvedForm.unsuppliedGoals registry ctx ctx).filterMap (supplyMove refs ctx)

/-- **The moves for the observed actions at a step that no instance of the step's class logs**,
one for each such goal of the reader (`SolvedForm.actionGoals`) at a slot with a rule: its origin
there (`solveAction`), whose cases equate it with an action of the slot's node.  The earlier tiers
propose the origin of such an action (`stepActionMoves`), except where an attacker's rule at its
slot could log it; the search's last tier proposes these moves last.  (A `KU` or a `K` at a slot
without a rule gets its origin from `originMove?`, as Tamarin solves it, through the reachable
`KU`.)  The reader reads no certificate for these goals but the instances of the context's
nodes. -/
def actionMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let rc := readCtx ctx
  (SolvedForm.actionGoals registry
      (SolvedForm.View.of registry rc (({} : SolvedForm.Certificate Sig).withNodes ctx)) rc).filterMap
    fun g => match g with
      | .foreignAction A s => if hasRuleAt rc s then some (.solveAction s A) else none
      | _ => none

/-- **The moves for a `KU` that nothing explains**, which the leaf needs at `#s`: the chase of
the `KU t`, or of the `In t`, that the expansion `rc` of `ctx` places in a state at `#s`
(`premiseMove`); and, at a slot where the expansion records no rule, the origin of the `KU t`
logged there, the fact it comes from (`kuFact`), and of the `K t` of a sending step logged there
(`solveAction`). -/
def explainKUMoves {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry))
    (ctx rc : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId) : List (Reduction Sig) :=
  (if rc.contains (.factInState (.KU t) s) then [premiseMove refs ctx (.KU t) s] else []) ++
    (if rc.contains (.factInState (.In t) s) then [premiseMove refs ctx (.In t) s] else []) ++
    if hasRuleAt rc s then [] else
      (if rc.contains (.observed (.KU t) s) then [.kuFact t s] else []) ++
        (if rc.contains (.observed (.K t) s) then [.solveAction s (.K t)] else [])

/-- **The moves for a `KD` that nothing explains**, which the leaf needs at `#s` as `need` says:
the chase of the `KD t` that the expansion `rc` of `ctx` places in a state at `#s`
(`premiseMove`: by its source refinement, or by the rules, whose cases are a step of `irecv` or
of a deconstruction rule); and, for the premise `l` of the step at `#s`, its solution by a chain
(`solvePremise`), first where no refinement engages for the `KD`, as `rawAttackerMoves` solves
it. -/
def explainKDMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx rc : Ctx Sig) (next : Supply) (t : Sig.GTermPattern) (s : TimeMetaId)
    (need : SolvedForm.Need) : List (Reduction Sig) :=
  let chase := if rc.contains (.factInState (.KD t) s) then [premiseMove refs ctx (.KD t) s]
    else []
  match need with
  | .premise l =>
      if hasRefinement registry refs ctx (.KD t) next then chase ++ [.solvePremise s l]
      else .solvePremise s l :: chase
  | _ => chase

/-- **The moves for every `KU` and `KD` that nothing explains**, one group for each such goal of
the reader (`SolvedForm.attackerGoals`), read as the solved check reads the leaf: with the
certificate that the path's bookkeeping records (`Memo.explanations`, the explanations of the
path's source cases, which the check recovers from the path), whatever else the bookkeeping says
(`explainKUMoves`, `explainKDMoves`).  The search's last tier proposes them last: the earlier
tiers propose the moves for the goals that the bookkeeping, the criteria and the search's readings
do not defer, so these are the goals that they defer: a fact the path chased already, or that the
search does not track (`openPremises`), a `KU` that the search reads as trivial or concluded
where the check does not, a `KD` in a state at no open position of a node, and a source table,
whose entries the earlier tiers take instead. -/
def explainMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (memo : Memo Sig) (next : Supply) :
    List (Reduction Sig) :=
  let rc := readCtx ctx
  let cert := ({ explanations := memo.explanations } : SolvedForm.Certificate Sig).withNodes ctx
  let v := SolvedForm.View.of registry rc cert
  (SolvedForm.attackerGoals registry D v rc cert).flatMap fun g => match g with
    | .unexplained (.KU t) s _ => explainKUMoves refs ctx rc t s
    | .unexplained (.KD t) s need => explainKDMoves registry refs ctx rc next t s need
    | _ => []

/-- **The moves that record where a message variable comes from**, at a leaf with a `KD` of a
message variable that nothing constrains: the reader's goals of that kind
(`SolvedForm.orderGoals`, where the criteria order deconstruction before construction).  In a
model whose rules bind the variables of their conclusions in their premises
(`GRuleRegistry.Grounded`), such a variable came into the protocol in a message the attacker
sent, so a `KU` of it comes before the step that concludes its `KD`.  Once the leaf records that
way, the ordering moves close it: they order the step before the `KU`, and the orderings have a
cycle (Tamarin's forbidden chain from a message variable).  The check does not need the whole
way, so the leaf can lack it.  For every variable of these goals, the search proposes
* the solution (`solvePremise`) of a premise of a step that carries the variable, where no edge
  and no chain ends at the premise: an output or a persistent protocol fact, whose suppliers the
  check counts, or an `Fr` or a `KD`, which the check takes as supplied by any step of the leaf
  that concludes it.  Each case adds the edge, which orders the supplier before the step;
* the sending (`inLog`) of a received message that carries the variable, where the leaf has no
  sending of that message, with its `KU` in the state, before the step that receives it.  The case
  adds that `KU`, which the eager moves log, and split where the message is a pair, so that the
  `KU` of the pair's components is logged before the step.  A step that a reduction inserts by a
  rule has its `In` premises sent already (`withExploit`), so the move is for an `In` that the
  leaf has otherwise.
The search's last tier proposes these moves after every other move (`backstopMoves`). -/
def provenanceMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let rc := readCtx ctx
  let v := SolvedForm.View.of registry rc (({} : SolvedForm.Certificate Sig).withNodes ctx)
  -- the variables of the reader's goals of a `KD` of a message variable
  let vars := (SolvedForm.orderGoals registry D v rc (Resolved.of registry rc)).filterMap
    fun g => match g with
      | .kdOfVariable t _ =>
          match v.res t with
          | .metaVar m => some m
          | _ => none
      | _ => none
  if vars.isEmpty then [] else
  let carries := fun (F : GFactPattern Sig) => (v.resFact F).metas.any vars.contains
  let cls := slotClasses rc
  -- an edge or a chain ends at premise `l` of the step at `#s`
  let linked := fun (s : TimeMetaId) (l : Nat) => rc.any fun c => match c with
    | .edge _ _ t l' | .chain _ _ t l' => l' == l && classRep cls t.val == classRep cls s.val
    | _ => false
  -- the leaf sends `t` before `#s`, with the `KU` of `t` in the state of the sending
  let sent := fun (t : Sig.GTermPattern) (s : TimeMetaId) =>
    (observedList rc).any fun (A, q) => match A with
      | .K u =>
          v.res u == v.res t && rc.contains (Constraint.ltIdx q s) &&
            (factInStateList rc).any fun (G, q') => match G with
              | .KU w => q' == q && v.res w == v.res t
              | _ => false
      | _ => false
  ((nodePremisePositions ctx).filterMap fun (s, l, P) =>
    let kind := match P with
      | .Out _ | .Fr _ | .KD _ => true
      | .ProtoFact _ _ => !P.isLinear
      | _ => false
    if kind && carries P && !linked s l then some (Reduction.solvePremise s l) else none) ++
  (factInStateList rc).filterMap fun (F, s) => match F with
    | .In t => if carries F && !sent t s then some (Reduction.inLog t s) else none
    | _ => none

/-- **The moves the loop backstops deferred**, the search's last tier.  The search consults this
tier only where no other tier offers a move.  The tier proposes, in this order, and returns the
first group in which `accept` keeps a move:
* an instance of a guarded universal past `reuseChainBound`, or an instance whose guard matches
  modulo AC only past `dealCap` (`saturationStep?` with `chainBound := false`); the tier takes it
  alone, as the saturation tier does;
* the next step of a chain past `chainDepthBound` (`chainMoves` with `backstops := false`);
* the chase of a protocol state fact past `protoChaseBound` (`producerMoves` and
  `lastResortMoves` with `backstops := false`);
* the chase of a `KU` by the rules past `rawChaseBound` (`rawAttackerMoves`, likewise);
* the move for each occurrence that no step supplies, which the path's bookkeeping deferred
  (`supplyMoves`);
* the origin of each action observed at a step that no instance of the step's class logs, at a
  slot with a rule, which the earlier tiers did not propose (`actionMoves`);
* the move for each `KU` and `KD` that nothing explains, read with the explanations of the path's
  source cases, which the bookkeeping, the criteria or the search's readings deferred
  (`explainMoves`);
* the moves that record where a message variable comes from, at a leaf with a `KD` of a message
  variable that nothing constrains (`provenanceMoves`): no earlier tier proposes them.
An earlier tier has already refused every move that these generators propose with the backstops,
so a move that this tier accepts is one that a backstop, the bookkeeping or an earlier tier's
reading deferred, or one of the last group.  So no bound of the search withholds a move, and no
move for a supply, an observed action or an attacker fact that nothing explains is withheld: past
each bound, this tier takes the move, and a search that takes a move in another tier takes the
move it took before.
Every such move costs fuel (`Memo.freeStep`; an instance costs fuel after the first
`freeSaturation` saturation steps of its path), so a path that keeps taking these moves ends when
its fuel does. -/
def backstopMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply)
    (accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  match (saturationStep? registry ctx memo next (chainBound := false)).bind fun r =>
      (prunedCases registry refs next ctx r).map fun ctxs => (r, ctxs) with
  | some m => [m]
  | none =>
  match (chainMoves registry ctx (backstops := false)).filterMap accept with
  | [] =>
      match ((producerMoves registry refs D ctx memo next (bounded := false)
          (backstops := false)).filter (notSent memo)).filterMap accept with
      | [] =>
          match (lastResortMoves registry refs D ctx memo next (bounded := false)
              (backstops := false)).filterMap accept with
          | [] =>
              match (rawAttackerMoves registry refs D ctx memo next (bounded := false)
                  (backstops := false)).filterMap accept with
              | [] =>
                  -- the occurrences that no step supplies, which the bookkeeping deferred, then
                  -- the observed actions that the steps do not account for
                  match (supplyMoves registry refs ctx).filterMap accept with
                  | [] =>
                      match (actionMoves registry ctx).filterMap accept with
                      -- the attacker facts that nothing explains
                      | [] =>
                          match (explainMoves registry refs D ctx memo next).filterMap accept with
                          -- where a message variable comes from, last
                          | [] => (provenanceMoves registry D ctx).filterMap accept
                          | ms => ms
                      | ms => ms
                  | ms => ms
              | ms => ms
          | ms => ms
      | ms => ms
  | ms => ms

/-- **The chases the bounds deferred** (`PremiseGate.deferred`): the moves of `producerMoves`
(those `notSent` keeps, as `chaseMoves` keeps them), else of `lastResortMoves`, else of
`rawAttackerMoves`, with `bounded := false`, where neither `chaseBound` nor `lastResortBound`
applies: the first of the three of which `accept` keeps a move.  Where `accept` keeps none, the
function returns the moves the loop backstops deferred (`backstopMoves`), the last tier.
`acceptedMoves` asks for these moves only where it accepts no other move, so a move it accepts
here is a deferred one: `acceptedMoves` has already refused every move that the three generators
propose with the bounds.  Every chase costs fuel (`Memo.freeStep`), so a path that keeps chasing
past the bounds ends when its fuel does. -/
def deferredMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply)
    (accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  match ((producerMoves registry refs D ctx memo next (bounded := false)).filter
      (notSent memo)).filterMap accept with
  | [] =>
      match (lastResortMoves registry refs D ctx memo next (bounded := false)).filterMap
          accept with
      | [] =>
          match (rawAttackerMoves registry refs D ctx memo next (bounded := false)).filterMap
              accept with
          -- the moves the loop backstops deferred, last
          | [] => backstopMoves registry refs D ctx memo next accept
          | ms => ms
      | ms => ms
  | ms => ms

/-! ## Driver -/

/-- Progress guard: at least one successor contributes a constraint the context does not
have: a node it does not have, or another constraint that is not in its expansion, where a node
is its loose record (`readCtx`, which a caller that has it passes as `rc`).  A loose fact a node
of the context records is no progress.  Sound because every checker branch has the shape
`newStuff ++ ctx`, but that of `substitute`, which the search takes by a test of its own
(`substitutionMove?`: the case differs from the context). -/
def progresses (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) (rc : Ctx Sig := readCtx ctx) :
    Bool :=
  cases.any fun c => (c.2.take (c.2.length - ctx.length)).any fun k =>
    if k.isNode then k ∉ ctx else k ∉ rc

/-- The cases of the eager collision move `r` at `ctx`, when the search takes it: the checker
accepts it, and it adds a constraint the context does not hold.  A restating `splitEq` is taken
only when its case `?a ≠ ?b` closes at once. -/
def collisionCases (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (rc : Ctx Sig := readCtx ctx) : Option (List (Supply × Ctx Sig)) :=
  let closes := match r with
    | .splitEq _ _ =>
        match checkReductionFrom registry refs next ctx r with
        | some [_, distinct] => leafCloses registry distinct.2
        | _ => false
    | _ => true
  if !closes then none else
  match prunedCasesR registry refs D next ctx r with
  | some [] => some []
  | some cases => if progresses ctx cases rc then some cases else none
  | none => none

/-- Apply each (single-case) move once, in order, keeping those the checker
accepts with progress.  Returns the final context, with its supply, and the applied moves. -/
def applyPhase (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (node : Supply × Ctx Sig)
    (moves : List (Reduction Sig)) : (Supply × Ctx Sig) × List (Reduction Sig) :=
  moves.foldl (init := (node, [])) fun (cur, acc) r =>
    match checkReductionFrom registry refs cur.1 cur.2 r with
    | some [c] => if progresses cur.2 [c] then (c, acc ++ [r]) else (cur, acc)
    | _ => (cur, acc)

/-- Iterate a phase, recomputing its candidates each round (bounded by `fuel`).
Used for observation rewriting: a chain `Running(?10,?8) → Running(?0,?8) →
Running(?0,?1)` needs the once-rewritten observation as the next round's
candidate.  Termination is structural (`fuel`); the rewrites themselves are
oriented toward strictly lower metavariable ids, so a small fuel suffices. -/
def applyPhaseIter (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    (gen : Ctx Sig → List (Reduction Sig)) :
    Nat → Supply × Ctx Sig → (Supply × Ctx Sig) × List (Reduction Sig)
  | 0, node => (node, [])
  | fuel + 1, node =>
      match applyPhase registry refs node (gen node.2) with
      | (c, []) => (c, [])
      | (c, ms) =>
          let (c', ms') := applyPhaseIter registry refs gen fuel c
          (c', ms ++ ms')

/-! The closing-suffix pipeline: a reveal-escape chase followed by three
saturation phases.

Phase 0 (**reveal escape**) applies every *single-branch* producer move —
notably `psk → registerPsk`, which surfaces the second protocol registration
whose fresh premise `freshUnique` needs to collide with the antecedent's.
`applyPhase` keeps only single-successor moves, so branching producers
(`Out`, `KU`/`KD`) are skipped and this stays a linear, terminating pass over
finite protocol-fact producers.

Phases 1–3 then saturate the bookkeeping families — collisions first (adding
the `eqIdx` links), then step-action / term-equation decomposition (adding the
`eqTerm`s), then observation rewriting (toward antecedent metas).  Each phase's
candidates are computed once from its entry context, so rewritten copies can
never breed further saturation.  Commits only if the leaf closer fires at the end.
The syntactic closer is monotone in the context; the open-equality disjunct reads
definitions oldest first, so added constraints only add definitions, and the final check
suffices in practice (a miss only costs this shortcut, never soundness).  `tryCloseSuffixMin`
(below) runs this pipeline and minimizes the chain it builds. -/

/-- Assemble a pruned linear chain from the applied suffix moves: walk them again,
stopping at the first context the leaf closer discharges.  If the syntactic closer
discharges it, branch pruning drops it and that reduce node carries **no** sub-plan (the
checker infers the closure); otherwise it carries one explicit `.close` leaf.
Kernel-reducible (structural). -/
def buildSuffixChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Supply → Ctx Sig → List (Reduction Sig) → Option (Plan Sig)
  | _, _, [] => none
  | next, ctx, r :: rest =>
    match checkReductionFrom registry refs next ctx r with
    | some [c] =>
        -- the leaf test first, and the pruning closer only on a branch it closes: the pruning
        -- closer is the leaf test's first disjunct, which every step of the chain would
        -- otherwise run twice (`leafCloses` is pinned to the checker's closer by the tripwire
        -- above).  A branch the pruning closer discharges is dropped by `prunedCases`; one only
        -- the full leaf closer discharges keeps an explicit leaf
        if leafCloses registry c.2 then
          if prunedCase registry c.2 then some (.reduce r []) else some (.reduce r [.close .contra])
        else (buildSuffixChain registry refs c.1 c.2 rest).map (fun p => .reduce r [p])
    | _ => none

/-- The ranked chase moves at `ctx`, whose supply is `next`: those `checkReductionFrom` admits
with progress, paired with their successor contexts and supplies, in ranking order.  The
substitution of a definition (`substitutionMove?`, where the criteria's data `D` asks for it) is
returned first and alone; then the rewriting of a term that a substitution left reducible
(`normalizationMove?`), alone; then a collision of fresh values
(`collisionMoves`), alone; then a merge or an eager split the
criteria's data `D` enables (`eagerMoves`); then,
before the first step, a
move that applies the goal's equations (`equationMoves`); then a saturation move
(`saturationStep?`).  The solution of an equation in a group (`groupSolveMove?`, alone), then the
moves on an equation the variants of a symbol solve (`variantEquationMoves`), and then the
term those variants evaluate (`evaluationMove?`, alone), come only
when nothing else is accepted, the chases of last-resort schemas only when none of those is,
the moves for a leaf that is not yet a trace (`completionMoves`) only when none of those is,
the moves on attacker facts no source abstracts (`rawAttackerMoves`) only when none of those
is, the chases that `chaseBound` and `lastResortBound` deferred (`deferredMoves`) only when
none of those is either, and the moves that the loop backstops deferred (`backstopMoves`) last: a
search that succeeds without them takes the moves it took before them. -/
def rankedMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  -- a definition of the context, substituted, first and alone: Tamarin's simplifier applies the
  -- substitution of its equation store before anything else
  match substitutionMove? registry D ctx next with
  | some m => [m]
  | none =>
  -- then a term that the last rewriting step left reducible, into its normal form, and alone:
  -- Tamarin's constraint systems have every term in normal form
  match normalizationMove? registry ctx memo next with
  | some m => [m]
  | none =>
  -- the context's expansion, which the progress test reads, computed once
  let rc := readCtx ctx
  -- collisions of fresh values next, and alone: Tamarin's simplifier merges the steps that
  -- take one fresh name before every proof step
  let collided := (collisionMoves registry ctx next D.eagerSubstitution).findSome? fun r =>
    (collisionCases registry refs D next ctx r rc).map fun ctxs => [(r, ctxs)]
  match collided with
  | some m => m
  | none =>
  -- then merges, orderings and eager splits, and alone: Tamarin merges repeated knowledge and
  -- orders deconstruction before construction in its simplifier, and splits a pair's `KU` as
  -- soon as it appears
  let eager := (eagerMoves registry D ctx).findSome? fun r =>
    match prunedCasesR registry refs D next ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs rc then some [(r, ctxs)] else none
    | none => none
  match eager with
  | some m => m
  | none =>
  -- the goal's equations first, and alone: Tamarin solves them before any goal
  let solved := (equationMoves registry ctx).findSome? fun r =>
    match prunedCases registry refs next ctx r with
    | some [] => some [(r, [])]
    | some ctxs => if progresses ctx ctxs rc then some [(r, ctxs)] else none
    | none => none
  match solved with
  | some m => m
  | none =>
  -- a matching universal first, and alone: instantiation does not branch (Tamarin's simplifier)
  let saturated := (saturationStep? registry ctx memo next).bind fun r =>
    (prunedCases registry refs next ctx r).map fun ctxs => [(r, ctxs)]
  match saturated with
  | some m => m
  | none =>
  -- the cases with the criteria's data, whose source table `solveAction` reads; the moves here
  -- are none the criteria's evidence alone allows, which come first (`eagerMoves`)
  let accept := fun r =>
    match prunedCasesR registry refs D next ctx r with
    | some [] => some (r, [])   -- every branch closes syntactically: an immediate win
    | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
    | none => none
  let all := (chaseMoves registry refs D ctx memo next).filterMap accept
  let wins := all.filter (·.2.isEmpty)
  if !wins.isEmpty then wins ++ all.filter (fun m => !m.2.isEmpty)
  else
    -- an equation fully resolved to nonces is split before chasing further facts: on all
    -- the ways to identify its nonces at once, or pairwise when it has too many
    let splits := match (splitAtomsMoves registry ctx).filterMap accept with
      | [] => (splitEqMoves registry ctx).filterMap accept
      | s => s
    match splits ++ all with
    | [] =>
        -- an equation in a group with a metavariable of coefficient `1` or `-1`: its solution,
        -- alone (the case replaces the equation, which the progress test does not see)
        match groupSolveMove? registry ctx next with
        | some m => [m]
        | none =>
        -- an equation with a side the variants of its symbol solve, that nothing else
        -- solves: its variants, or its decomposition under irreducibility
        match (variantEquationMoves registry ctx memo).filterMap accept with
        | [] =>
            -- a term whose normal form a sort or a normal-form condition asks for, evaluated
            -- by the variants of its symbol, alone (its case replaces what asks)
            match evaluationMove? registry refs ctx next with
            | some m => [m]
            | none =>
            match (lastResortMoves registry refs D ctx memo next).filterMap accept with
            | [] =>
                -- what a leaf with no other move still lacks to be a trace
                match (completionMoves registry refs ctx memo).filterMap accept with
                | [] =>
                    -- an attacker fact no source abstracts, by the rules and by chains
                    match (rawAttackerMoves registry refs D ctx memo next).filterMap accept with
                    -- the chases the bounds deferred, and last those the backstops deferred
                    | [] => deferredMoves registry refs D ctx memo next accept
                    | ms => ms
                | ms => ms
            | ms => ms
        | ms => ms
    | ms => ms

/-- **The accepted chase moves** at `ctx`, whose supply is `next`: the ranked ones
(`rankedMoves`) whose data apply no destructor (`Reduction.dataConstructorOnly`).  The two
generators that supply data of their own skip such data already (`saturationMove?`,
`normalizationMove?`), so the filter drops nothing they propose; it is what the completeness
statements read (`Search.SearchReachable.reached`). -/
def acceptedMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (memo : Memo Sig) (next : Supply := Supply.ofCtx ctx) :
    List (Reduction Sig × List (Supply × Ctx Sig)) :=
  (rankedMoves registry refs D ctx memo next).filter (·.1.dataConstructorOnly)

/-- Fold sibling branch results (AND): all must succeed; otherwise the open leaves of every
branch that fails, with the step `r` taken at `ctx`, whose supply is `next` (with `n` cases),
prepended to their paths.  `k` is the index of the first result. -/
def combineBranches (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat) :
    Nat → List (Except (List (OpenLeaf Sig)) (Plan Sig)) →
      Except (List (OpenLeaf Sig)) (List (Plan Sig))
  | _, [] => .ok []
  | k, res :: rest =>
      match res, combineBranches next ctx r n (k + 1) rest with
      | .ok p, .ok ps => .ok (p :: ps)
      | .ok _, .error ls => .error ls
      | .error ls, .ok _ =>
          .error (ls.map fun l => { l with path := ⟨next, ctx, r, k, n⟩ :: l.path })
      | .error ls, .error ls' =>
          .error (ls.map (fun l => { l with path := ⟨next, ctx, r, k, n⟩ :: l.path }) ++ ls')

/-! ## Fuel -/

/-- **The longest run of steps that cost no fuel**: a path takes at most this many in a row, and
the next step costs fuel, whatever it is (`Memo.freeStep`).  Each kind of step that costs none
ends by itself, as `Memo.freeStep` argues kind by kind; the bound makes every run end by
construction, so that a path that goes on spends fuel, and the search is a total function,
structural on its fuel and on this run (`goGreedyBudget`). -/
def freeRunBound : Nat := 1024

/-- A saturation step (an instance, the `kuLog`/`inLog` a match needs first, or a step
applying the goal's equations, `equationMoves`) that costs no search fuel: one of the first
`freeSaturation` on the path.  Instantiating a universal and solving an equation are
simplification, as in Tamarin's simplifier, not proof steps.  (A search takes `decomposeTermEq`
and `rewriteObserved` only from `equationMoves`; the closing suffix builds its own.)  The eager
splits, merges and orderings cost none either, nor do the collisions of fresh values, at the
context `ctx` where the step is taken.  None costs none once the path has taken `freeRunBound`
such steps in a row (`Memo.freeRun`). -/
def Memo.freeStep (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (memo : Memo Sig)
    (r : Reduction Sig) : Bool :=
  decide (memo.freeRun < freeRunBound) && match r with
  | .instantiate _ _ _ | .kuLog _ _ | .inLog _ _ | .decomposeTermEq _ _
  | .rewriteObserved _ _ _ => memo.saturationSteps < freeSaturation
  -- eager splitting, merging and ordering are simplification too, and end: every split logs the
  -- `KU` of smaller terms, and is taken only when one of them is not logged yet (a union's again
  -- for a part that became an element, at most once per part), every merge equates two slots
  -- the context has, and every ordering gives a slot without a step its `coerce`
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _ => true
  -- and the normal-form condition of a construction node (`constructionNormalMove?`): the
  -- search takes it at a node whose condition the context does not have, so once per node
  | .constructionNormal _ => true
  -- so are the collisions of fresh values (`collisionMoves`), the only moves of these kinds a
  -- search takes, and they end too: each equates two slots, or two arguments of recorded
  -- conclusions, that the context has
  | .freshUnique _ | .chainUnique _ _ _ _ | .consumerCollide _ _ _ => true
  -- and the equations between what the context records of one step, at two slots or twice at
  -- one: each equates arguments of facts, or parameters of nodes, the context has
  | .nodeEq _ _ => true
  -- and edge uniqueness: it equates two slots the context has, or closes the branch
  | .edgeUnique _ _ => true
  -- and the substitution of a definition (`substitutionMove?`): it leaves `?x` in its defining
  -- equation only and adds no metavariable, so a path needs one per metavariable of its
  -- context at most.  It is free while the path has taken fewer than the context has
  -- metavariable names (`ctxTermCeil`: here a measure of the context, read where a substitution
  -- is taken, and no name), so a path that kept substituting would run out of fuel
  | .substitute _ _ => memo.substitutions < ctxTermCeil ctx
  -- and the solution of an equation in a group (`groupSolveMove?`): it replaces an equation of
  -- the context by a definition, and adds no metavariable
  | .solveFor _ _ _ _ => true
  -- and the rewriting of a term into its normal form (`normalizationMove?`): it adds nothing,
  -- and is taken only where it changes the context.  That a carrier's normal form is one the
  -- search finds normal again is not proved of it, so it is free while the path has taken
  -- fewer than the context has constraints: a path that kept rewriting would run out of fuel
  | .normalize _ _ => memo.normalizations < ctx.length
  -- a `splitEq` that restates a fresh premise for a collision, not one that splits an equation
  -- (`splitEqMoves`, on metavariables the context does not equate)
  | .splitEq a b => restates registry ctx a b
  | _ => false

/-- **The path's bookkeeping after the move `r`** at `ctx`, whose supply is `next`: what the move
records (`Memo.update`), and the run of steps that cost no fuel, which the move extends where it
costs none and ends where it costs some (`Memo.freeStep`).  The search takes it, and so does
`SearchReachable`. -/
def Memo.step (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (memo : Memo Sig) (r : Reduction Sig) (next : Supply) : Memo Sig :=
  { Memo.update registry refs ctx memo r next with
    freeRun := if memo.freeStep registry ctx r then memo.freeRun + 1 else 0 }

/-- **The fuel left after a step**: all of it after one that costs none (`free`), one less after
one that costs some, and `none` where such a step finds none left: the search stops there, out
of fuel. -/
def fuelAfter (free : Bool) (fuel : Nat) : Option Nat :=
  if free then some fuel else
  match fuel with
  | 0 => none
  | f + 1 => some f

/-- **Each step of the search goes down**, in its fuel, and else in what is left of its run of
steps that cost no fuel (`freeRunBound`): the measure the search is a total function by, the
first two of four (the drivers order a step's cases by the last two). -/
theorem Memo.step_lt {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig} {next : Supply} {fuel fuel' : Nat}
    (h : fuelAfter (memo.freeStep registry ctx r) fuel = some fuel') (c c' d d' : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (fuel', freeRunBound - (Memo.step registry refs ctx memo r next).freeRun, c', d')
      (fuel, freeRunBound - memo.freeRun, c, d) := by
  unfold fuelAfter at h
  cases hf : memo.freeStep registry ctx r with
  | true =>
      rw [hf] at h
      cases h
      have hlt : memo.freeRun < freeRunBound := by
        simp only [Memo.freeStep, Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hf.1
      refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
      simp only [Memo.step, hf, ite_true]
      omega
  | false =>
      rw [hf] at h
      cases fuel with
      | zero => cases h
      | succ f =>
          cases h
          exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

/-! ## Debug aids (test-file only) -/

mutual
/-- Node count of a plan. -/
def planSize : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planSizeList cases
def planSizeList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => planSize p + planSizeList ps
end

mutual
/-- Depth of a plan. -/
def planDepth : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planDepthList cases
def planDepthList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => max (planDepth p) (planDepthList ps)
end

/-- One-word tag per reduction, for compact plan rendering. -/
def reductionTag : Reduction Sig → String
  | .producer _ => "producer"
  | .freshUnique _ => "freshUnique"
  | .openExistsAction _ => "openExistsAction"
  | .decomposeFormula _ => "decomposeFormula"
  | .rewriteObserved _ _ _ => "rewriteObserved"
  | .rewriteFact _ _ _ => "rewriteFact"
  | .decomposeTermEq _ _ => "decomposeTermEq"
  | .openExistsFormula _ => "openExistsFormula"
  | .chainUnique _ _ _ _ => "chainUnique"
  | .splitEq _ _ => "splitEq"
  | .consumerCollide _ _ _ => "consumerCollide"
  | .splitAtoms _ _ => "splitAtoms"
  | .instantiate _ _ _ => "instantiate"
  | .openExistsMsg _ => "openExistsMsg"
  | .kuLog _ _ => "kuLog"
  | .kuFact _ _ => "kuFact"
  | .inLog _ _ => "inLog"
  | .kuImplicit _ _ => "kuImplicit"
  | .kuUnique _ _ _ => "kuUnique"
  | .kdUnique _ _ _ => "kdUnique"
  | .kdBeforeKu _ _ _ => "kdBeforeKu"
  | .producerAt _ _ => "producerAt"
  | .splitNotBefore _ _ => "splitNotBefore"
  | .chainStep _ _ _ _ => "chainStep"
  | .constructionNormal _ => "constructionNormal"
  | .nodeEq _ _ => "nodeEq"
  | .solvePremise _ _ => "solvePremise"
  | .solveAction _ _ => "solveAction"
  | .edgeUnique _ _ => "edgeUnique"
  | .variants _ _ => "variants"
  | .irreducibleEq _ _ _ _ => "irreducibleEq"
  | .substitute _ _ => "substitute"
  | .solveFor _ _ _ _ => "solveFor"
  | .defVariants _ _ => "defVariants"
  | .sortVariants _ => "sortVariants"
  | .normalize _ _ => "normalize"

mutual
/-- Compact structural rendering: reduction tags with nested branch lists. -/
def planRender : Plan Sig → String
  | .close _ => "•"
  | .reduce r [sub] => s!"{reductionTag r} → {planRender sub}"
  | .reduce r cases => s!"{reductionTag r} [{planRenderList cases}]"
def planRenderList : List (Plan Sig) → String
  | [] => ""
  | [p] => planRender p
  | p :: ps => s!"{planRender p} | {planRenderList ps}"
end

mutual
/-- The tags of a plan's steps, in pre-order. -/
def planTags : Plan Sig → List String
  | .close _ => []
  | .reduce r cases => reductionTag r :: planTagsList cases
def planTagsList : List (Plan Sig) → List String
  | [] => []
  | p :: ps => planTags p ++ planTagsList ps
end

/-! ## Emitting a minimal plan

The greedy driver commits to the first applicable move at every node, and the
closing suffix applies every saturation move that sticks.  Both overshoot: on
nonce secrecy the plan comes out at 217 nodes where 61 suffice, and the kernel's
cost grows steeply with plan length.  Rather than shrink the result afterwards,
the two places that *create* the slack decide it as they build:

* a step whose continuation already checks without it is not emitted at all —
  at any position in a chain, tail first, so dropping one exposes the next
  (`minimizeChain`);
* the greedy driver applies that to every node as it returns, and because
  children are finished first a single bottom-up pass reaches the fixpoint
  (`goGreedyMin`).

Measured on this corpus: nonce secrecy 217 nodes → 61, injective agreement
51 → 24 (the hand-written plan has 27 nodes), which is exactly what a separate
post-hoc minimizer finds — but produced directly, in one pass.

Both tests are the *verified* checker run on the candidate, so this is choice,
not trust: whatever is emitted is checked again. -/

/-- Drop every step a linear chain does not need — at any position, not just at
the head: the tail is minimized first, then this step is tested against the
minimized tail.  The tail is not minimized again once the step is dropped: a tail
step needed with the step's constraints present is still needed without them (the
checker only accepts more with more constraints), so that pass would find nothing,
and repeating it after each drop made the cost grow with every dropped step.
(`goGreedyMin` applies `dropStep` at every node; a suffix chain is assembled by
`buildSuffixChain` and needs this.) -/
partial def minimizeChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → Plan Sig
  | .reduce r [sub] =>
      match prunedCases registry refs next ctx r with
      | some [c] =>
          let sub' := minimizeChain registry refs c.1 c.2 sub
          if planChecks registry refs next ctx sub' then sub' else .reduce r [sub']
      | _ => .reduce r [sub]
  | p => p

/-- **A plan the search keeps where it minimises one** at `ctx`, whose supply is `next`: one the
checker over the traces the criteria keep, with their data `D`, accepts there (`planChecksR`), and
whose steps' data apply no destructor (`Plan.dataConstructorOnly`), have no public name with a
prime (`Plan.dataUnprimed`) and write names only as concrete terms (`Plan.dataNamesOnly`), as
those of the moves the search takes do, the second and the third where the context has no such
name and writes names only.  The test by which a minimised plan is kept (`tryCloseSuffixMin`,
`dropStep`), so that the minimisation needs no proof. -/
def planKept (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (p : Plan Sig) : Bool :=
  planChecksR registry refs D next ctx p && p.dataConstructorOnly && p.dataUnprimed &&
    p.dataNamesOnly

/-- **The plans the closing suffix proposes** at `ctx`, whose supply is `next`: none where it does
not close the leaf, the leaf closed where it closes without a move, and else the chain it builds,
minimised (`minimizeChain`), and then as built.  Untrusted: `tryCloseSuffixMin` keeps the first
the search keeps (`planKept`). -/
def suffixCandidates (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig)
    (substituted : Bool := false) : List (Plan Sig) :=
  -- the closing suffix is the same over every trace and over non-redundant traces
  let (n0, ms0) := applyPhase registry refs (next, ctx)
    (producerMoves registry refs {} ctx {} next)
  let (n1a, ms1a) := applyPhase registry refs n0
    (freshUniqueMovesE registry n0.2 ++ chainUniqueMoves registry n0.2 n0.1
      ++ consumerCollideMoves registry n0.2 n0.1 substituted)
  -- steps the collisions identified are merged: their nodes are one instance
  let (n1, ms1b) := applyPhase registry refs n1a (nodeEqMoves registry n1a.2)
  let ms1 := ms1a ++ ms1b
  let (n2, ms2) := applyPhaseIter registry refs decomposeTermEqMoves 4 n1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (n3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry refs rewriteObservedMoves 4 n2 else (n2, [])
  if leafCloses registry n3.2 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then [.close .contra]
    else match buildSuffixChain registry refs next ctx ms with
      | some chain => [minimizeChain registry refs next ctx chain, chain]
      | none => []
  else []

/-- **The construction nodes the context can mark irreducible**: `constructionNormal s` for each
slot `s` with a node of the construction rule of a symbol the criteria's data name
(`CriteriaData.constructionNormal`, and `CriteriaData.constructionNormalAC` for the condition up
to the arrangement of AC factors), whose normal-form condition the context does not have yet
(`Checker.constructionNormalAt?`).  None over a carrier without a table of variants. -/
def constructionNormalMoves (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  if (D.constructionNormal.isEmpty && D.constructionNormalAC.isEmpty)
    || registry.theory.variants.isEmpty then [] else
  let slots := (ctx.filterMap fun c => match c with
    | .node s _ => some s
    | _ => none).eraseDups
  slots.filterMap fun s =>
    match Checker.constructionNormalAt? registry D.constructionNormal D.constructionNormalAC ctx
        s with
    | some c => if ctx.contains c then none else some (Reduction.constructionNormal s)
    | none => none

/-- **The plans that close `ctx` by marking a construction node irreducible**, Tamarin's
normal-form condition N1 for the instances of a construction rule: `constructionNormal s`
(`constructionNormalMoves`) where the leaf closer closes its one case.  The node then concludes
an irreducible application of its symbol, or one up to the arrangement of AC factors, which the
context equates with a term of another head (`Checker.irreducibleHead`): a `ku_inv` or a `ku_mult`
node that would conclude `KU(exp(?0, ?1))`, say. -/
def constructionNormalCandidates (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : List (Plan Sig) :=
  (constructionNormalMoves registry D ctx).filterMap fun r =>
    match checkReductionFromR registry refs D next ctx r with
    | some [c] => if leafCloses registry c.2 then some (.reduce r [.close .contra]) else none
    | _ => none

/-- **The closing suffix** at `ctx`, whose supply is `next`, if it closes the leaf, emitting only
the moves the closure needs: the first plan the suffix proposes (`suffixCandidates`: its chain
minimised, then as built) that the search keeps at `ctx` (`planKept`: the checker over the traces
the criteria keep, with their data `D`, accepts it, the test by which the search drops a step,
`dropStep`, and its steps' data apply no destructor); where it proposes none, a plan that marks a
construction node irreducible (`constructionNormalCandidates`).  So the minimisation needs no
proof, and stays untrusted: a minimised chain the test refuses gives way to the chain as built,
and the plan is one the test accepts by construction (`tryCloseSuffixMin_kept`).  `D` also says
whether the context's definitions are substituted (`CriteriaData.eagerSubstitution`). -/
def tryCloseSuffixMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Option (Plan Sig) :=
  match (suffixCandidates registry refs next ctx D.eagerSubstitution).find?
      (planKept registry refs D next ctx) with
  | some p => some p
  | none => (constructionNormalCandidates registry refs D next ctx).find?
      (planKept registry refs D next ctx)

/-- **The closing suffix's plan is one the checker accepts** at the context, over the traces the
criteria keep, and its steps' data apply no destructor: it is chosen by that test. -/
theorem tryCloseSuffixMin_kept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {p : Plan Sig} (h : tryCloseSuffixMin registry refs D next ctx = some p) :
    planKept registry refs D next ctx p = true := by
  unfold tryCloseSuffixMin at h
  split at h
  · rename_i q hq
    cases h
    exact List.find?_some hq
  · exact List.find?_some h

/-! ### A substitution the kernel does not need

The search substitutes a definition as soon as the context has it, and finds the rest of its
plan on the substituted context, so the steps below name what they are about under the new
spelling: `KU('g'^~x)` where the context had `KU(?X)`.  As a plan, the substitution is then
needed by every such step, and each definition would cost a node, where Tamarin's substitution
costs none.  Most of those steps do the same on the context as it was, named under the old
spelling: the checker's readers resolve definitions themselves.  So a substitution is dropped
from the plan when the plan below it checks without it, once each step that the context then
refuses is spelled with `?x` for `t` again (`respell`).  The substitution stays where a step
needs the substituted context itself: the chase of `KU('g'^~x)`, which the context has only as
`KU(?X)`.  The test is the checker's, as for every step the search drops (`dropStep`). -/

/-- The formula with the pattern `t` spelled `?x`. -/
def respellFormula (x : TermMetaId) (t : Sig.GTermPattern) : NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b (.action A i) => .atom b (.action (A.replaceP t (.metaVar x)) i)
  | .atom b (.mEq p q) => .atom b (.mEq (p.replaceP t (.metaVar x)) (q.replaceP t (.metaVar x)))
  | .atom b a => .atom b a
  | .and l r => .and (respellFormula x t l) (respellFormula x t r)
  | .or l r => .or (respellFormula x t l) (respellFormula x t r)
  | .allM s y b => .allM s y (respellFormula x t b)
  | .exM s y b => .exM s y (respellFormula x t b)
  | .allT i b => .allT i (respellFormula x t b)
  | .exT i b => .exT i (respellFormula x t b)

/-- **The reduction with the pattern `t` spelled `?x`**, in every pattern it names: the step a
plan found after `substitute x t` takes, as it is named before the substitution. -/
def respellReduction (x : TermMetaId) (t : Sig.GTermPattern) : Reduction Sig → Reduction Sig :=
  let rp := fun (p : Sig.GTermPattern) => p.replaceP t (.metaVar x)
  let rf := fun (F : GFactPattern Sig) => F.replaceP t (.metaVar x)
  let ra := fun (A : GActionPattern Sig) => A.replaceP t (.metaVar x)
  let rφ := respellFormula x t
  let rm := fun (m : TermMetaId) => match rp (.metaVar m) with
    | .metaVar m' => m'
    | _ => m
  fun r => match r with
  | .producer F => .producer (rf F)
  | .freshUnique n => .freshUnique (rp n)
  | .openExistsAction φ => .openExistsAction (rφ φ)
  | .decomposeFormula φ => .decomposeFormula (rφ φ)
  | .rewriteObserved A src dst => .rewriteObserved (ra A) (rp src) (rp dst)
  | .rewriteFact F src dst => .rewriteFact (rf F) (rp src) (rp dst)
  | .decomposeTermEq l r => .decomposeTermEq (rp l) (rp r)
  | .openExistsFormula φ => .openExistsFormula (rφ φ)
  | .chainUnique A n chain off => .chainUnique (ra A) (rp n) (chain.map rf) off
  | .splitEq a b => .splitEq (rm a) (rm b)
  | .consumerCollide n chain off => .consumerCollide (rp n) (chain.map rf) off
  | .splitAtoms l r => .splitAtoms (rp l) (rp r)
  | .instantiate φ σ ρ => .instantiate (rφ φ) (σ.map fun (m, p) => (m, rp p)) ρ
  | .openExistsMsg φ => .openExistsMsg (rφ φ)
  | .kuLog p s => .kuLog (rp p) s
  | .kuFact p j => .kuFact (rp p) j
  | .inLog p s => .inLog (rp p) s
  | .kuImplicit p j => .kuImplicit (rp p) j
  | .kuUnique p i j => .kuUnique (rp p) i j
  | .kdUnique p i j => .kdUnique (rp p) i j
  | .kdBeforeKu p i j => .kdBeforeKu (rp p) i j
  | .producerAt F s => .producerAt (rf F) s
  | .chainStep s k u l => .chainStep s k u l
  | .constructionNormal s => .constructionNormal s
  | .solveAction s A => .solveAction s (ra A)
  | .variants l r => .variants (rp l) (rp r)
  | .irreducibleEq l r p q => .irreducibleEq (rp l) (rp r) (rp p) (rp q)
  | .substitute y u => .substitute (rm y) (rp u)
  | .solveFor l r y u => .solveFor (rp l) (rp r) (rm y) (rp u)
  | .defVariants y u => .defVariants (rm y) (rp u)
  | .sortVariants (.isFresh u) => .sortVariants (.isFresh (rp u))
  | .sortVariants (.isConst u) => .sortVariants (.isConst (rp u))
  | .normalize p q => .normalize (rp p) (rp q)
  | .splitNotBefore i j => .splitNotBefore i j
  | .nodeEq s u => .nodeEq s u
  | .solvePremise s l => .solvePremise s l
  | .edgeUnique e₁ e₂ => .edgeUnique e₁ e₂

mutual
/-- **A plan found after `substitute x t`, as a plan of `ctx`, which lacks the substitution**:
each step as the plan has it where the checker takes it at the context reached, with as many
cases as the plan has sub-plans, and otherwise with `t` spelled `?x` (`respellReduction`); each
leaf closed as the search closes one.  `none` when a step is taken neither way, or a leaf does
not close: the plan needs the substitution.  A plan that checks at `ctx` as it is, is returned
as it is.  Below a substitution `substitute y u` that the plan keeps, `t` is spelled with `?y`
replaced too. -/
partial def respell (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Option (Plan Sig)
  | .close c => if leafCloses registry ctx || patternCloses D ctx then some (.close c) else none
  | .reduce r cases =>
      let attempt := fun (r : Reduction Sig) =>
        match prunedCasesR registry refs D next ctx r with
        | some ctxs => if ctxs.length == cases.length then some (r, ctxs) else none
        | none => none
      match (attempt r).orElse fun _ => attempt (respellReduction x t r) with
      | none => none
      | some (r', ctxs) =>
          let t' := match r' with
            | .substitute y u => t.subst (substAt y u)
            | _ => t
          (respellList registry refs D x t' ctxs cases).map (.reduce r' ·)
/-- Companion of `respell`. -/
partial def respellList (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Option (List (Plan Sig))
  | [], [] => some []
  | c :: ctxs, plan :: plans =>
      match respell registry refs D x t c.1 c.2 plan with
      | some p => (respellList registry refs D x t ctxs plans).map (p :: ·)
      | none => none
  | _, _ => none
end

/-- Drop a single-branch step whose continuation checks without it.  One test per node:
the continuation is already minimal where it stands, so re-minimizing it here (as
`minimizeChain` does for a closing suffix) would re-check the same subtree once per
ancestor, which on a deep plan costs more than the search.  The test is the checker over the
traces the criteria keep, with the data `D` it is given: `goGreedyMin`, which closes a leaf by a
pattern, passes the criteria's data, and `outline`, which does not, passes it without the
patterns (`CriteriaData.withoutPatterns`).  A substitution is tested with the steps below it
spelled as before it where the context without it refuses them (`respell`), and the respelled
plan is kept only where the same test accepts it at `ctx`, its steps' data applying no destructor
(`planKept`): so every plan `dropStep` returns in place of its argument is one that test accepts,
and the minimisation, `respell` too, stays untrusted. -/
def dropStep (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Plan Sig → Plan Sig
  -- a substitution is dropped when the plan below it checks without it, its steps spelled as
  -- before the substitution where they have to be (`respell`)
  | .reduce (.substitute x t) [sub] =>
      ((respell registry refs D x t next ctx sub).filter (planKept registry refs D next ctx)).getD
        (.reduce (.substitute x t) [sub])
  | .reduce r [sub] =>
      if planChecksR registry refs D next ctx sub then sub else .reduce r [sub]
  | p => p

/-- The number of open leaves that one subtree below an attacker move by the rules or a chain may
leave before the search explores the subtree's later cases by the steps that cost no fuel only
(`goGreedyBudget`).  Such a subtree explores sessions that a source would have summarized.  A
search that fails in such a subtree fails with leaves in the hundreds as the fuel grows (on
LAK06's reader agreement, over xor, 146 leaves at fuel 10 and 322 at fuel 14, by the search
alone).  A search that succeeds leaves no open leaf, so the budget changes no plan. -/
def rawLeafBound : Nat := 8

/-- The move works on an attacker fact no source abstracts, by the rules or by a chain
(`rawAttackerMoves`, `chainMoves`), at `ctx` whose supply is `next`. -/
def rawMove (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (next : Supply) : Reduction Sig → Bool
  | .producer F | .producerAt F _ =>
      (match F with | .KU _ | .KD _ => true | _ => false) &&
        match (registry.resolveSources refs F).refined with
        | some rs => (rs.alternatives next (readCtx ctx)).isNone
        | none => true
  | .solvePremise t l =>
      match ((nodesAt ctx t).head?).bind (·.premise? l) with
      | some (.KD _) | some (.Out _) => true
      | _ => false
  | .chainStep _ _ _ _ => true
  | _ => false

/-- **The fuel with which the search explores a case**, under the budget of open leaves `budget`
(`goGreedyBudget`): the fuel that the step left, or none once the budget is spent. -/
def caseFuel (budget : Option Nat) (fuel : Nat) : Nat :=
  if budget == some 0 then 0 else fuel

/-- The search explores a case with no more fuel than its step left. -/
theorem caseFuel_le (budget : Option Nat) (fuel : Nat) : caseFuel budget fuel ≤ fuel := by
  unfold caseFuel
  split <;> omega

/-- **A case is smaller than its step's list of cases** in the measure that makes the search a
total function: its fuel is smaller, or its fuel is equal and the last two components are
smaller. -/
theorem caseFuel_lex (budget : Option Nat) (fuel x n : Nat) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
      (caseFuel budget fuel, x, 0, 0) (fuel, x, 1, n) := by
  rcases Nat.lt_or_ge (caseFuel budget fuel) fuel with h | h
  · exact Prod.Lex.left _ _ h
  · rw [show caseFuel budget fuel = fuel from Nat.le_antisymm (caseFuel_le budget fuel) h]
    exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one))

/-- **What the search does at a leaf**, the context `ctx` with its supply `next` and its path's
bookkeeping `memo`: it closes it at once, by a plan; it has no move there; or it takes a move,
and goes to each of its cases. -/
inductive SearchStep (Sig : GProtocolSignature) where
  /-- It closes the leaf at once, by this plan. -/
  | closes (plan : Plan Sig)
  /-- No move is accepted there. -/
  | stuck
  /-- It takes the move `r`, whose cases, each with its supply, are `cases`. -/
  | move (r : Reduction Sig) (cases : List (Supply × Ctx Sig))

/-- **The search's step at a leaf**: it closes the leaf at once, by its leaf test or a forbidden
pattern of the criteria (`patternCloses`), and else by the closing suffix (`tryCloseSuffixMin`);
or it takes the first move `acceptedMoves` offers; or it has none.  One function for the search
(`goGreedyBudget`) and for its model (`SearchReachable`, `searchStep_eq_move`): the model takes
the same steps. -/
def searchStep (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) : SearchStep Sig :=
  -- the leaf closer reads the expansion, which it computes, and the nodes; a pattern is given
  -- the context, with its nodes
  if leafCloses registry ctx || patternCloses D ctx then .closes (.close .contra)
  else match tryCloseSuffixMin registry refs D next ctx with
    | some suffix => .closes suffix
    | none =>
      match acceptedMoves registry refs D ctx memo next with
      | [] => .stuck
      | (r, cases) :: _ => .move r cases

/-- **What a step's cases give it**: the plan of the move `r` at `ctx`, whose supply is `next`,
with the `n` plans of its cases, minimal (`dropStep`); or the open leaves of the cases that fail,
each with the step on its path (`combineBranches`); or none, where a case was not explored. -/
def stepResult (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (n : Nat)
    (results : List (Except (List (OpenLeaf Sig)) (Plan Sig))) :
    Except (List (OpenLeaf Sig)) (Plan Sig) :=
  match combineBranches next ctx r n 0 results with
  | .error ls => .error ls
  | .ok subs =>
      if subs.length == n then .ok (dropStep registry refs D next ctx (.reduce r subs))
      else .error []

mutual
/-- **The greedy search**, emitting a minimal plan: steps its own continuation does not need are
dropped as the node returns.  At a context with its supply and its path's bookkeeping it takes
the search's step (`searchStep`): a leaf it closes at once is closed; at one where it has no move
it fails with the leaf; else it takes the move, with the fuel the move leaves (`fuelAfter`: a
step that costs none, `Memo.freeStep`, is taken with none left too, and one that costs some,
without any, is not: the search fails with the leaf, out of fuel), records it (`Memo.step`), and
goes to each case of the move with the case's supply, as the plan checker will.

**A budget of open leaves.**  Below an attacker move by the rules or a chain (`rawMove`) the
cases share a budget of `rawLeafBound` open leaves, which `budget` is (`none` outside such a
subtree): they are explored in turn, each with what the earlier ones left of it; once it is
spent, the search still explores the later cases, but by the steps that cost no fuel only
(`goGreedyCases`).  The search drops no case.  Each later case ends in one of three ways: the
search closes it; it reaches a leaf with no move; or it reaches a leaf whose move costs fuel, and
the search fails there, out of fuel, and marks the leaf as not explored (`OpenLeaf.unexplored`).
Returns what is left of the budget.

The search is a total function: each step goes down in its fuel, and else in what is left of its
run of steps that cost none (`Memo.step_lt`). -/
def goGreedyBudget (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (next : Supply) (ctx : Ctx Sig) (memo : Memo Sig) :
    Except (List (OpenLeaf Sig)) (Plan Sig) × Option Nat :=
  match searchStep registry refs D next ctx memo with
  | .closes plan => (.ok plan, budget)
  | .stuck => (.error [{ next, ctx, memo, fuelOut := false }], budget.map (· - 1))
  | .move r cases =>
      -- a simplification is not a proof step and costs no fuel (`Memo.freeStep`), so it is
      -- taken without any left too
      match h : fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          -- past the budget, the search explores a case with no fuel and does not take its move
          (.error [{ next, ctx, memo, fuelOut := true, unexplored := budget == some 0 }],
            budget.map (· - 1))
      | some fuel' =>
          -- below an attacker move by the rules or a chain, the cases share a budget of open
          -- leaves, unless they share one already
          let inner := if budget.isNone && rawMove registry refs ctx next r then some rawLeafBound
            else budget
          let res := goGreedyCases registry refs D inner fuel'
            (Memo.step registry refs ctx memo r next)
            (SolvedForm.caseExplanations registry refs next ctx r) cases
          (stepResult registry refs D next ctx r cases.length res.1,
            -- a budget this step opened is its cases' alone
            if budget.isNone then none else res.2)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt h _ _ _ _

/-- The search explores the cases of a step, each with its supply, in turn, under the budget of
`goGreedyBudget`.  Once the budget is spent, it explores a case with no fuel (`caseFuel`), that is,
by the steps that cost none.  Each case gets the step's bookkeeping `memo` with the explanation it
adds to the certificate, the head of `anns` (`SolvedForm.caseExplanations`, `Memo.withCase`). -/
def goGreedyCases (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (budget : Option Nat)
    (fuel : Nat) (memo : Memo Sig) (anns : List (Option (SolvedForm.Explanation Sig))) :
    List (Supply × Ctx Sig) → List (Except (List (OpenLeaf Sig)) (Plan Sig)) × Option Nat
  | [] => ([], budget)
  | c :: cs =>
      let res := goGreedyBudget registry refs D budget (caseFuel budget fuel) c.1 c.2
        (memo.withCase anns.head?.join)
      let rest := goGreedyCases registry refs D res.2 fuel memo anns.tail cs
      (res.1 :: rest.1, rest.2)
termination_by cs => (fuel, freeRunBound - memo.freeRun, 1, cs.length)
decreasing_by
  · exact caseFuel_lex budget fuel _ _
  · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _)))
end

/-- **The greedy search `certify` runs** (`synthPlanE`): `goGreedyBudget` with no budget, which
it opens below an attacker move by the rules or a chain. -/
def goGreedyMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat) (next : Supply)
    (ctx : Ctx Sig) (memo : Memo Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) :=
  (goGreedyBudget registry refs D none fuel next ctx memo).1

/-- The plan `certify` and `certify_leaf` hand to the kernel: the one greedy search, from the empty
memo and the context's ceilings, the supply the plan checker starts from (`checkLeafPlan`),
emitting a minimal plan (`goGreedyMin`).  Every guarded universal of the context is
instantiated as soon as its guard matches, the negated goal's and the seeded lemmas' alike, as
Tamarin's simplifier does.  The search runs once: when it fails, it returns the leaves it could
not close, the report names the most telling (`SearchGoals.pickFailure`), and no other search
runs.  A lemma can cost plan size: every useful instance is taken, and one that the proof turns
out not to need stays in the plan when later steps open what it added. -/
def synthPlanE (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Except (List (OpenLeaf Sig)) (Plan Sig) :=
  goGreedyMin registry refs D fuel (Supply.ofCtx ctx) ctx {}

/-- `synthPlanE`'s plan, minimal and encoded. -/
def synthPlanData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Option Checker.PlanD :=
  match synthPlanE registry refs D fuel ctx with
  | .ok plan => Checker.encodePlan registry plan
  | .error _ => none

/-- The plan `synthPlanE` finds, if any. -/
def synthPlan? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Option (Plan Sig) :=
  (synthPlanE registry refs D fuel ctx).toOption

/-! ## What the step tactics ask

The step tactics take one step at a time, or build a refutation whose stuck leaves stay open.
Each asks the search, compiled, what to do at its leaf, and puts only the answer into the
proof, rebuilt as a literal term: a reduction, which the kernel re-derives with
`checkReductionR_step`, or a plan, which it checks, with an explicit leaf for every case,
with `checkLeafPlan_sound` (`LeafHints`).  The answers are encoded (`Checker.RedD`,
`Search.LeafPlanData`) in `LeafHints` (`closingPlanData`) and, with the reports of their dead ends,
in `SearchGoals` (`nodeStep`, `outlineData`, `certifyData`). -/

/-- The plan that closes the leaf `ctx`, whose supply is `next`, at once, if there is one: the
checker's leaf closer, or else the closing suffix, chosen with the criteria's data `D`. -/
def closingPlan? (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Option (Plan Sig) :=
  if leafCloses registry ctx then some (.close .contra)
  else tryCloseSuffixMin registry refs D next ctx

/-- A refutation whose stuck leaves stay open: what `refute` builds.  A subtree the search
closes is one plan, which the kernel checks at once; the steps above an open leaf are taken one
by one. -/
inductive Outline (Sig : GProtocolSignature) where
  /-- The context, and the plan that closes it. -/
  | closed (ctx : Ctx Sig) (plan : Plan Sig)
  | stuck (leaf : OpenLeaf Sig)
  | step (r : Reduction Sig) (cases : List (Outline Sig))

instance : Inhabited (Outline Sig) :=
  ⟨.stuck { next := ⟨0, 0⟩, ctx := [], memo := {}, fuelOut := false }⟩

/-- The plans of `os`, if every one is closed. -/
def Outline.allClosed : List (Outline Sig) → Option (List (Plan Sig))
  | [] => some []
  | .closed _ p :: os => (allClosed os).map (p :: ·)
  | _ :: _ => none

/-- `outline` with an optional budget of stuck leaves, as `goGreedyBudget` has below an attacker
move by the rules or a chain: once it is spent, a later case is left stuck, unexplored, for the
step tactics to continue from by hand.  Returns what is left of the budget.  Every node, the
unexplored ones too, starts from its context's ceilings, as in `outline`. -/
def outlineB (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (outer : Option Nat)
    (fuel : Nat) (ctx : Ctx Sig) (memo : Memo Sig) : Outline Sig × Option Nat :=
    let spend := outer.map (· - 1)
    let next := Supply.ofCtx ctx
    match closingPlan? registry refs D.withoutPatterns next ctx with
    | some p => (.closed ctx p, outer)
    | none =>
      match acceptedMoves registry refs D ctx memo next with
      | [] => (.stuck { next, ctx, memo, fuelOut := false }, spend)
      | (r, cases) :: _ =>
        match _h : fuelAfter (memo.freeStep registry ctx r) fuel with
        | none => (.stuck { next, ctx, memo, fuelOut := true }, spend)
        | some fuel' =>
        let memo' := Memo.step registry refs ctx memo r next
        let anns := SolvedForm.caseExplanations registry refs next ctx r
        let budget := if outer.isNone && rawMove registry refs ctx next r then some rawLeafBound
          else outer
        let (subs, left) := cases.zipIdx.foldl
          (fun (acc : List (Outline Sig) × Option Nat) (c, k) =>
          -- each case with the explanation it adds to the certificate, as the search has it
          let memo'' := memo'.withCase anns[k]?.join
          match acc.2 with
          | some 0 =>
              (acc.1 ++ [.stuck { next := Supply.ofCtx c.2, ctx := c.2, memo := memo'',
                                  fuelOut := false, unexplored := true }],
                some 0)
          | b =>
              let (o, b') := outlineB registry refs D b fuel' c.2 memo''
              (acc.1 ++ [o], b')) ([], budget)
        -- a budget this step opened is its cases' alone
        let left := if outer.isNone then none else left
        let plans := (Outline.allClosed subs).filter fun _ =>
          cases.all fun c => c.1 == Supply.ofCtx c.2
        match plans with
        | some ps =>
            (.closed ctx (dropStep registry refs D.withoutPatterns next ctx (.reduce r ps)), left)
        | none => (.step r subs, left)
termination_by (fuel, freeRunBound - memo.freeRun, 0, 0)
decreasing_by exact Memo.step_lt (refs := refs) (next := next) _h _ _ _ _

/-- `goGreedyMin`, keeping the leaves it cannot close open instead of failing: a leaf where no
move is accepted, or where the fuel runs out, is `stuck` (the path of an outline's leaf is the
outline itself, so it is not recorded), and a node whose cases all close is
one minimal plan (so when every leaf closes, the whole outline is `goGreedyMin`'s plan, but for
the leaves `goGreedyMin` closes by a forbidden pattern of the criteria: an outline closes a leaf
by the checker's closer only, and minimizes without the patterns, so that each of its plans
checks where the step tactics check it).  Fuel is spent as there: the first `freeSaturation`
saturation steps on a path cost none, and below an attacker move by the rules or a chain the
stuck leaves share a budget (`outlineB`).

**New names.**  A step tactic checks one reduction on a context by itself, from the context's
ceilings (`checkReductionR`), and a closed subtree's plan from its root's (`checkLeafPlan`).  So
every node of an outline starts from its context's ceilings, and a node whose cases all close
becomes one plan only where each case's supply, as the plan checker will carry it, is the case's
ceilings, from which the case's plan was found: that is so unless the step dropped the last
occurrence of a name.  Otherwise the node stays a step, and its cases are checked one by one. -/
def outline (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    Nat → Ctx Sig → Memo Sig → Outline Sig
  | fuel, ctx, memo => (outlineB registry refs D none fuel ctx memo).1

end Tamalean.Core.Refutation.Search
