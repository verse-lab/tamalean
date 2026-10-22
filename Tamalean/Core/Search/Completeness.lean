import Tamalean.Core.Search.SolvedFormSound
import Tamalean.Core.Search.RealizationSound
import Tamalean.Core.Search.LayoutSound
import Tamalean.Core.Search.GraphProgress
import Tamalean.Core.Search.InstanceProgress
import Tamalean.Core.Search.QuietSlots
import Tamalean.Core.Search.CoveredSlots
import Tamalean.Core.Search.SearchNames
import Tamalean.Core.Search.Invariant.ConsumptionsTied
import Tamalean.Core.Search.Invariant.TakersCover
import Tamalean.Core.Search.Invariant.WellFormed
import Tamalean.Core.Search.PathReplays
import Tamalean.Core.Search.EquationMoves
import Tamalean.Core.Search.Invariant.SidesRecorded
import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Search.Invariant.DecidedFormulas
import Tamalean.Core.Search.Invariant.SeedRealized
import Tamalean.Core.Search.Invariant.ChainStarts
import Tamalean.Core.Search.Invariant.ChainsAtKD
import Tamalean.Core.Search.ProvidersSound
import Tamalean.Core.Search.FormulasHold
import Tamalean.Core.Search.UniversalsHold
import Tamalean.Core.Search.GuardsMatch
import Tamalean.Core.Search.Invariant.Unified
import Tamalean.Core.Search.Driver
import Tamalean.Core.Search.CertifyData
import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.ProvenanceMoves
import Tamalean.Core.Search.OpeningMoves
import Tamalean.Core.Proof.Derivations.DerivationSound
import Tamalean.Core.Proof.Sources.DestructorFreeSources
import Tamalean.Core.Search.SeedSound
import Tamalean.Core.Search.GuardedSeed
import Tamalean.Core.Proof.Checker.LemmaReuseSound

/-!
# Where the search ends: four statements, with their gaps as hypotheses

The aim is a `certify` that, on every model of the class it supports, ends in a proof the kernel
checks, an attack the kernel checks, or out of fuel: never at a leaf it has no move for, nor at a
solved leaf that gives no attack.  Two statements say so, over the leaves the search reaches
(`SearchReachable`) and does not close at once (`searchCloses`), a third, of the search itself,
from them, and a fourth, of what `certify` gets, from the third:

* **A solved leaf yields an attack**, in two forms.  At an open leaf that passes the solved
  check (`SolvedForm.leafFailure` is `.ok none`), the construction builds a trace.  The general
  form, whatever the criteria the search runs with (`SearchReachable.attack_of_solved_anyCriteria`,
  on `AnyCriteriaScope`): the trace passes the witness check against the lemma's negation
  (`Witness.check`), and it is a valid trace that realizes the leaf; so the lemma is false over
  every trace, and, where the bridge applies, over the traces any criteria keep
  (`SearchReachable.not_holds_of_solved_anyCriteria`).  The strong form, where the search runs
  with the built-in criteria (`SearchReachable.attack_of_solved`, on `Scope`): the trace also
  passes the built-in criteria (`Witness.nonRedundantB`), the conjunction the kernel evaluates
  before `certify` reports an attack over them, and is a valid trace the criteria keep that
  realizes the leaf (`Builtin.realized_of_realizesB`); so the lemma is false over those traces,
  whatever its formula (`SearchReachable.not_holds_of_solved`).
* **Progress** (`SearchReachable.move_of_unsolved`).  At an open leaf that fails the solved
  check, `acceptedMoves` offers a move, which the search takes (`HasMove`).
* **The search is never stuck** (`synthPlanE_never_stuck`).  With any fuel, `certify`'s search
  finds a plan, or fails at leaves, at least one, each of which it stopped at for want of fuel
  (`OutOfFuel`: it has a move there, which costs fuel) or gives an attack (`AttackAt`).
* **`certify` is never stuck** (`certifyData_never_stuck`).  With any fuel, what the search answers
  `certify` (`certifyData`) is the plan it found, converted with a hinted leaf for every case
  (`leafPlanData`); or a trace on which the Boolean the kernel evaluates before an attack is
  reported is true (`Wanted.accepts`); or a failure only where every leaf it failed with ran out
  of fuel.  What `certifyData` takes of the search is proved (`CertifyData.lean`), with no gap
  more.
* **`certify` is never stuck on a lemma** (`certify_never_stuck`).  The four statements above start
  from any seed `ctx₀`.  `certify` searches from the seed of the lemma `φ` it is given
  (`Seed.certifySeed`: `Seed.seedOf φ`, with the reused lemmas seeded into it), which a trace of
  the model realizes exactly where it violates `φ` (`Seed.seedOf_spec`).  So the last statement
  holds of the lemma, the gap between the seed and the lemma closed
  (`EvaluatorGap.of_certifySeed`), and the seed covering its slots (`SlotsCovered.of_certifySeed`),
  for a lemma of the scope (`LemmaScope`: the seed's part of the scope read as checks the kernel
  decides on the lemma, and the lemma guarded as Tamarin asks, `TraceFormula.guardedB`) whose
  reused lemmas hold on every valid trace.

All three are stated over total functions only: the search's steps (`searchStep`,
`acceptedMoves`, `Memo.step`, the closing tests), the solved check (`SolvedForm.leafFailure`,
`firstFailure`), the construction (`SolvedForm.build`, `buildRealized`), the checks on a witness,
and the search itself (`goGreedyBudget`), which goes down in its fuel, and else in its run of
steps that cost none (`Memo.step_lt`), and takes the steps of `SearchReachable`
(`synthPlanE_leaves`, in `Driver.lean`).

**The scope** (`Scope`): conditions on a model, on its criteria and on a seed, each decided once per
model or on the seed (the sources' by instances, as `ExactSources` is).  The model: a carrier
without an equational builtin (structural, argument-wise at every constructor, no table of variants,
no group), rules that apply no destructor and whose side conditions are sort conditions on
variables, the attacker's rules the checker and the source cases build nodes of, sources that record
derivations and the attacker steps of them (a construction's step as a node), keep a context
without destructors and its names without a prime, and have no
last-resort schema of a protocol fact or an output, graph sources that are the entries of a
source table of checked plans whose goals are as a seed is, but for a sort condition, and whose
cases record a step at their goal's slot, and no table on the table path (`TableScope`,
`GraphTable`), symbol tables with every fact and action symbol (`TablesComplete`), no
public name of a rule with a prime, which no quoted name of Tamarin has and every name the
construction gives an open public variable has (`ModelScope`).  The seed, the context the search
starts from: it records every step as a node, has no constraint but formulas, applies no
destructor, its universals are guarded by actions other than `KU` and `Fresh`, its existentials
and universals are guarded as the witness evaluator reads them, every binder of its formulas
occurs in its body, and no public name of it has a prime (`SeedScope`):
with the universals, Tamarin's guardedness, read on the seed.  The model and the seed are the scope
over any criteria (`AnyCriteriaScope`), on which the invariant and the general form of the attack
hold; the criteria: the four built-in ones with their forbidden patterns, with a search that
substitutes definitions as soon as it has them, as `certify`'s does by default (`CriteriaScope`),
which the strong form and the statements built on it read.  A later theory relaxes a field of the
carrier, and adds its own.

**The invariant** (`Invariant`): what holds of every context the checker reaches from such a
seed (`Reached`: by any reduction the checker accepts, in any plan, written by hand or not, whose
data, what a plan supplies of its own, apply no destructor and have no public name with a prime:
`Reduction.dataConstructorOnly`, `Reduction.dataUnprimed`, as the search's do, the second where
the context has no such name, `SearchNamesUnprimed.of_scope`), and what the solved check rests
on.  Each of its conjuncts is a definition of
its own, proved by induction over `Reached`, one lemma per checker, from the scope
(`Invariant/`): no step outside a node (`Reached.noRule`), no destructor
(`Reached.noDestructor`), no normal-form condition without a table of variants
(`Reached.noNormalForm`), every node of a rule of the registry (`Reached.nodesOfRegistry`),
every node's side conditions recorded (`Reached.sidesRecorded`), every universal one the check
decides (`Reached.guardedUniversals`), every edge between facts, and every node's action and its
observation at the node's slot, that every solution of the equations makes one
(`Reached.edgesUnified`, `Reached.actionsUnified`), every chain from a step of `irecv` or of a
deconstruction rule (`Reached.chainStarts`), every chain between two positions that carry `KD`
(`Reached.chainsAtKD`), every premise the context records loosely, a
premise of a node at its slot that every solution makes one with it
(`Reached.consumptionsTied`), no public name with a prime, of a pattern or of a rule of a node
(`Reached.namesUnprimed`), so that the names the construction gives the variables a solved leaf
leaves open, `A'`, `B'`, …, are faithful, and every node that takes a fresh name with an instance
that covers its rule's parameters (`Reached.takersCover`).  The edges, the actions and the
premises recorded loosely are stated over the solutions of the equations, not after the
context's definitions, which change as the context grows; at a solved leaf they give the forms
the construction reads
(`SolvedForm.edgesJoin_of_edgesUnified`, `SolvedForm.actionsObserved_of_actionsUnified`), and one
fact after the definitions (`SolvedForm.resFact_eq_of_factsUnified`).  Every conjunct is proved:
the invariant holds at every context the checker reaches (`Reached.invariant`), which follows the
plan checker, the model's graph sources first.  The source table's leaves are such contexts,
reached from the entries' goals (`TableScope.reached`), so the invariant holds there too, which a
case of the table, as a graph source, renames into the using context: where the graph sources
are a table's entries, the plan checker is the checker with the table
(`GraphTable.checkReductionFromG_eq`).

**The gaps.**  No statement is proved outright.  Each is proved from hypotheses, one for each gap
between what the code does and what the statement needs, collected in structures by what they are
about: the construction (`ConstructionGaps`), and the moves, one structure for each group of failures
of the check (`EquationMoves`, `GraphMoves`, `GoalMoves`, `NormalFormMoves`, `AssemblyMoves`).  The
statements from a seed take the witness evaluator's step from the seed to the lemma as a hypothesis
too (`EvaluatorGap`), and that the seed covers the free slots of its formulas with an action
(`SlotsCovered`), which the statement about the lemma does not need; and every statement takes
the precondition that the seeded lemmas hold on every valid trace (`LemmasHold`).  Each field's docstring starts with `TODO (completeness gap):`
and says what the gap is, the smallest model where it fails today, if one is known, and what would
discharge it.  A field is about one thing: one conjunct of the invariant, one check of the trace
built from a solved leaf, or one way an open leaf fails the solved check (`SolvedForm.Failure`), and
then that a move answers it, that a closer of the search closes it (so that the leaf is not open),
or that no open leaf fails so.  A gap is closed by proving its field and removing it, which shows in
the statement.  The test `Tamalean/Test/Search/Completeness.lean` pins the number of fields of each
structure and that each is marked, and `LIMITATIONS.md` lists them.

**What is proved here.**  That the construction runs on a solved leaf
(`SolvedForm.built_of_leafFailure`): the last condition of the check runs it on the leaf, and
asks it to place every class (`SolvedForm.constructPlaced`), so every slot of a solved leaf's
steps, facts, observed actions, orderings, negated time equalities, edges and chains has a time
point (`BuiltFromSolved.timed`, `SolvedForm.needsTimePoint`).  That it does so
wherever some order of the classes gives every class a time point
(`SolvedForm.constructPlaced_of_placedInOrder`, in `LayoutSound.lean`): the layout backtracks
over the orders, so a leaf fails the check at the assembly only where every order leaves a class
without a time point (`SolvedForm.leafFailure_ne_assembly`).  That the trace it builds, from any leaf,
replays, generates each fresh name once and meets the built-in criteria
(`SolvedForm.sound_of_buildRealized`, in `SolvedForm.lean`): the construction adds a step only
where it fires in the state it threads and generates no name the trace has generated, and keeps
the criteria by design, where a step would break them it reuses the step that concluded the
fact, puts a `coerce` in its place or leaves it out (`SolvedForm.admission`), an invariant its
state carries with its proof (`SolvedForm.Built.Sound`).  That at those time points the trace
realizes the leaf's nodes, premises, conclusions, observed actions, sort conditions, and facts in
the state, and an edge goes forward between two facts that are one (`BuiltFromSolved.holdsB`,
`BuiltFromSolved.states`, `BuiltFromSolved.edge_lt`, `BuiltFromSolved.edge_facts`, from
`RealizationSound.lean`): the construction records a time point only where it places the slot's
class, at the class's own step or, without one, at a step that logs the class's actions and
concludes what it records, where the state has the facts the class places there
(`SolvedForm.Group.placedB`), keeps the context's orderings with the time points recorded
before (`SolvedForm.orderedB`), is none of a class the context separates from the slot's by a
negated time equality (`SolvedForm.apartB`), and leaves no step between two slots the context says
are adjacent (`SolvedForm.adjacentB`), all carried by its state; it reads a solved leaf as
the check does (`SolvedForm.instanceEquations_eq_nil`), and the solved check's conditions on
equations and sorts, classes and instances, the steps' instances and observed actions relate the
leaf's patterns to that step's values.  That the layout's depth-first order of a leaf's
orderings lays out the class of each ordering's earlier slot before its later one's on a leaf the
search reaches and leaves open (`OpenReachable.layoutOrder_lt`): such a leaf has no cycle of
orderings, which `cyclicOrder` would close, and without one the order follows every ordering
(`SolvedForm.layoutOrder_follows`, in `LayoutSound.lean`); the construction's order of
preference adds the orderings its source cases' derivations rely on
(`SolvedForm.derivationEdges`).  That the realization's providers are a provider assignment of
the trace, which names every edge's provider, where some assignment names the providers of the
leaf's edges (`BuiltFromSolved.providers`, from `ProvidersSound.lean`): the greedy choice the
construction makes after the edges keeps an assignment it can be completed to.  That a chain
that was unfolded holds where the edges do (`BuiltFromSolved.holdsB_chain`): every chain of a
context the checker reaches starts at a step of `irecv` or of a deconstruction rule
(`Reached.chainStarts`, in `Invariant/ChainStarts.lean`), so the edge of an unfolding goes into
the `KD` premise of a deconstruction step (`BuiltFromSolved.deconKdAt?_of_unfolding`), and the
chain holds along its unfoldings.  That the realization check
finds a formula of a leaf the search reaches true where it holds (`BuiltFromSolved.formulas`):
every formula of a context the checker reaches from a seed of the scope is one the witness
evaluator decides, or a statement that no step lies between two slots
(`Reached.decidedFormulas`, in `Invariant/DecidedFormulas.lean`).  That the formulas of a solved
leaf hold on the built trace, but for the seeded lemmas: its connectives and existentials from the
parts and instances the check finds in it, its orderings, time equalities, negated time equalities
and statements that no step lies between two slots from the construction's time points, a negated
ordering from the check's condition on the layout and the closer `orderClash`, its disequations
and negated actions from the construction's names, which are faithful at every leaf the search
reaches, and its guarded universals where the saturation reads a match at every value of the
binders at which the guards hold: there it proposes nothing, so the leaf has the instance's
residual or makes one of its disjuncts true (`BuiltFromSolved.evalT_formulas`, from
`FormulasHold.lean` and `UniversalsHold.lean`).  That a realization of such a
context realizes the seed (`Reached.holds_seed`, in `Invariant/SeedRealized.lean`): every case
of a reduction keeps its context, so that the built trace satisfies the lemma's negation where a
trace that realizes the seed does (`BuiltFromSolved.violates`).  That every leaf the search
reaches is a context the checker reaches (`SearchReachable.reached`, in `ReachedSound.lean`), so
that the invariant covers it.
In `GraphProgress.lean`, that some failures of the check are answered: two instances of one rule
at one class whose parameters are not `equated` have a move, the eager `nodeEq`; a negated
equation whose sides the check finds `equated`, and a negated action that its slot's class logs,
in a class with a node or an observed action, are closed by `openContra`; a constraint the check
finds at no step's instance is one of the leaf itself, not of a node's record.  In
`InstanceProgress.lean`, that the check reports no such constraint that is a fact of a node at
its slot: so no premise the leaf records loosely, by the invariant.
In `CoveredSlots.lean`, that without a source table, from a seed that covers the free slots of its
formulas with an action, every leaf the search reaches covers them (`SearchReachable.slotsCovered`):
the search opens an existential of a slot at a slot its body guards, and instantiates a universal
only at the slots of observations and of the free slots of its equation guards, where the checker
may take any slot.  So at a leaf that has opened all its formulas, a negated action is in a class
with a node or an observed action (`SlotsCovered.anchored`), which `openContra` closes.  In
`GuardedSeed.lean`, that the seed of a closed lemma guarded as Tamarin asks covers them
(`SlotsCovered.of_certifySeed`): each time point of its prefix has an action of the antecedent, or
a time equation of it to one, so that its slot is an observation's.
That no open leaf has a universal guarded by `KU` or `Fresh`, and that an instance the search's
saturation finds, the opening of a formula the leaf has not opened where it progresses, and
the closing of a `⊥`, are moves the search takes (`FormulaMoves.lean`); and so is the opening of
every other existential the leaf has not opened (`OpeningMoves.lean`): the search reads a
formula as opened only where the check does (`formulaMove?`, `openedIn`), so that a formula
whose instance its eager substitution changed is opened again, and the binders of a context the
checker reaches occur in their bodies (`Reached.bindersOccur`), so the opening is capture-free
and adds an instance at the supply's next name.
In `AttackerMoves.lean`, that the search's moves are those of its tiers (`rankedMoves`: every
generator proposes moves whose data apply no destructor), so that a move a tier proposes and the
search accepts is a move, and that an open chain has one unless the search withholds the
chain's next step, and an occurrence that no step supplies has one, which the last tier proposes
for every such goal of the reader: a premise position's solution
(`acceptedMoves_ne_nil_of_unsuppliedAt`), and the chase of a fact at a slot without a node that no
step supplies modulo the theory (`acceptedMoves_ne_nil_of_unsupplied`); and that no bound of the
search withholds a move: past `chainDepthBound`,
`rawChaseBound`, `reuseChainBound` and `protoChaseBound` the search takes the move in its last tier
(`acceptedMoves_ne_nil_of_backstop`, `…_of_backstopInstance`).  In `ProgressMoves.lean`, that the search reads a chain as waiting where the
check reads it as settled, at the step of the class of its start (`chainWaitsAt?_eq_none`).
That the path of every leaf the search reaches replays, so that the check recovers its
certificate (`SearchReachable.certificate`, in `PathReplays.lean`), which is the one the leaf's
bookkeeping records, case by case (`SearchReachable.certificate_eq`), and whose every explanation
records a derivation where the sources are exact, as the scope asks
(`SolvedForm.certificateOf_derivation`): no open leaf has a fact solved only by a case without
one (`leafFailure_ne_inexact`).  That an undecided negated ordering has its split
(`acceptedMoves_ne_nil_of_notBefore`), and an action other than a `KU` at a slot whose class has
no step has its origin, by the rules or by an entry of the source table, whose every case records
a step at its goal's slot (`acceptedMoves_ne_nil_of_actionWithoutStep`), both in
`ProgressMoves.lean`, with the eager tier
(`acceptedMoves_ne_nil_of_eager`).  That a pending merge or eager split has a move
(`hasMove_of_unmerged`, `hasMove_of_unsplit`): the check calls
the generators of the eager moves on the leaf's expansion as the search does, and the search
accepts every move they propose, with progress (`EagerMoves.lean`; a split under the resolved
pattern needs that the definitions leave it alone, `resolveN_ctxDefs_resolveN`, from
`Resolution.lean`); and so has a pending ordering, which the search proposes under the pattern
the checker reads as it means it (`hasMove_of_unordered`, `OrderMoves.lean`).  That a `KD` of a
message variable concluded after a `KU` of it, as the leaf orders them, is closed: the ordering of
the conclusion before the logging closes a cycle (`leafCloses_of_kuBeforeKD`, Tamarin's forbidden
chain); and that, where a move that records where such a variable comes from is pending, the
search has a move: its last tier proposes the move, and the checker accepts it with progress
(`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`, `ProvenanceMoves.lean`).  That a sort
condition the leaf does not meet is closed (`leafCloses_of_sort`): it is one
the leaf records, since every node's side conditions are (`sort_of_firstFailure`), and the
search's closers judge its term after the same definitions (`not_sortUndecided`).  That a fresh
name nodes of two classes take has a move, under a structural carrier, where the leaf records no
consumption of it under a pattern the search does not restate (`hasMove_of_freshTwice`,
`FreshMoves.lean`); and that, where the search substitutes definitions, as the scope asks, a leaf
with no move records none (`not_unrestatedFresh_of_eager`): the nodes that take a fresh name
cover their rules' parameters (`Reached.takersCover`).  That an equation the leaf does not satisfy
has a move, the decomposition of
the smallest that fails, or is closed, unless one is of a shape the search does not answer
(`not_equation_of_noMove`, `EquationMoves.lean`): a metavariable's equation that the definitions
do not read has the metavariable inside its other side, which the occurs check closes
(`occursPair_of_unread`), and, where the search substitutes definitions, as the scope asks, every
equation that fails at a leaf without a move is between sides they leave alone
(`resolved_of_eager`), which the closers close but for two applications of one head with two
arities that the carrier's clash test does not tell apart.  That
an action observed at a step
that no instance of its class logs has a move, its origin, which the search's last tier proposes
for every such goal of the reader at a slot with a node, unless it is a `KU` or a `K` at a slot
without a rule (`hasMove_of_foreignAction`).  That two rules at one class of slots have a move: at one slot the
closer closes the leaf, at two the eager collision tier takes `nodeEq`, which the checker accepts
with no case (`hasMove_of_twoRules`).  And, in `Driver.lean`, that the leaves the search fails with
are leaves of `SearchReachable`, at which it has no move or a move that costs fuel, and that a
failure has one (`synthPlanE_leaves`); and that with more fuel it gives the same answer unless it
ran out of fuel (`synthPlanE_more_fuel`): the same plan, or the same failure at leaves without a
move.

**Outside the statements.**  They stop where the tactic takes `certifyData`'s answer: that the
kernel accepts the plan, its leaves closed in Lean's context by `omega` and `grind` or by their
fallback closers (`LeafHints`), is assumed of `certify`, not stated, and so are the resources the
search and the kernel take.  `certifyData` picks a trace by the Boolean the kernel evaluates
(`SearchGoals.leafTrace`, `Wanted.accepts`), so nothing is assumed of that choice.

**Other classes.**  The statements are for the scope above.  Beyond it, the gaps change:
* *a ground equation* (`signing`, `revealing-signing`): the carrier is not structural, the model
  has no default sources, and its criteria are pairing, the merges and eager splitting only;
* *multiset union*: the criteria add union elements, which `Witness.nonRedundantB` does not
  decide (the general form of the attack, `SearchReachable.attack_of_solved_anyCriteria`, needs
  no criteria), and the exposure sources record a derivation only where deconstructions that
  need no key bring the name out of an output, not through a union;
* *xor* and *Diffie–Hellman*: equations and sorts between sums or products, chains through
  `d_xor_0` and `d_exp_0`, and tables of variants and groups in the carrier;
* *a lemma that applies a destructor* (`fst(x)`): its seed is outside the scope, and its search
  can stop at a leaf with a term that is no normal form (`LIMITATIONS.md` §6.1).
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The construction runs on a solved leaf -/

/-- An expansion adds no instance to a certificate: it has no node. -/
theorem Certificate.withNodes_readCtx (cert : Certificate Sig) (ctx : Ctx Sig) :
    cert.withNodes (readCtx ctx) = cert := by
  unfold Certificate.withNodes
  rw [List.filterMap_eq_nil_iff.mpr fun c hc => ?_]
  · simp
  · have := isNode_of_mem_readCtx hc
    cases c <;> simp_all [Constraint.isNode]

/-- **The construction runs on a solved leaf**: a leaf that passes the solved check gives a
trace (`build`), and the same trace with its realization (`buildRealized`).  The last condition
of the check is that the construction runs on the leaf, with the instances its nodes give, and
places every class (`constructPlaced`). -/
theorem built_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (h : leafFailure registry refs D lemmas l = .ok none) :
    ∃ w rz, build registry refs D l = .ok w ∧
      buildRealized registry refs D l = .ok (w, rz) := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => simp [hc, Except.map] at h
  | ok cert =>
      simp only [hc, Except.map, Except.ok.injEq] at h
      -- the construction backtracks on a leaf that passes the conditions before the assembly
      have hready := readyForAssembly_of_firstFailure h
      simp only [firstFailure, firstOf_cons_eq_none] at h
      obtain ⟨-, -, -, -, -, -, -, -, -, hb, -⟩ := h
      split at hb
      · rename_i s hs
        refine ⟨s.steps.reverse, s.realization registry l.ctx (valuation registry
          (instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx) ++
            readCtx l.ctx)), ?_, ?_⟩
        · simp only [build, hc]
          show buildFrom registry D l.ctx cert (readyForAssembly registry D l.ctx cert) = _
          rw [hready]
          exact (by simp [buildFrom, (constructPlaced_ok hs).1, Except.map] :
            buildFrom registry D l.ctx cert = .ok s.steps.reverse)
        · simp only [buildRealized, hc]
          show buildRealizedFrom registry D l.ctx cert (readyForAssembly registry D l.ctx cert) = _
          rw [hready]
          have : buildRealizedFrom registry D l.ctx cert = .ok (s.steps.reverse,
              s.realization registry l.ctx (valuation registry
                (instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx) ++
                  readCtx l.ctx))) := by
            simp [buildRealizedFrom, hs, Except.map]
          exact this
      · cases hb

/-- **A context fails the solved check at the assembly only where the construction refuses it**
(`constructPlaced`): every earlier condition reports a failure of another kind. -/
theorem constructPlaced_error_of_firstFailure {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig}
    {cert : Certificate Sig} {next : Supply} {why : String}
    (h : firstFailure registry D lemmas ctx cert next = some (.assembly why)) :
    constructPlaced registry D ctx cert = .error why := by
  unfold firstFailure at h
  dsimp only at h
  obtain ⟨t, ht, htv⟩ := exists_of_firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, hg⟩ := equationFailure_eq_some htv
    cases hg
  · rcases classFailure_eq_some htv with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, hg⟩ <;> cases hg
  · obtain ⟨_, _, hg⟩ := layoutFailure_eq_some htv
    cases hg
  · rcases instanceFailure_eq_some htv with ⟨_, hg⟩ | ⟨_, hg⟩ <;> cases hg
  · obtain ⟨_, hg⟩ := supplyFailure_eq_some htv
    cases hg
  · obtain ⟨_, hg⟩ := actionFailure_eq_some htv
    cases hg
  · obtain ⟨_, hg⟩ := explainedFailure_eq_some htv
    cases hg
  · obtain ⟨_, hg⟩ := formulaFailure_eq_some htv
    cases hg
  · obtain ⟨u, hu, huf⟩ := exists_of_firstOf_eq_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · obtain ⟨_, hg⟩ := pairingFailure_eq_some huf
      cases hg
    · obtain ⟨_, hg⟩ := mergeFailure_eq_some huf
      cases hg
    · obtain ⟨_, hg⟩ := orderFailure_eq_some huf
      cases hg
  · dsimp only at htv
    split at htv
    · cases htv
    · rename_i why' hw
      cases htv
      exact hw

/-- **A leaf on which some order of the classes gives every class a time point does not fail the
solved check at the assembly**: the construction backtracks over the orders and finds one
(`constructPlaced_of_placedInOrder`, in `LayoutSound.lean`). -/
theorem leafFailure_ne_assembly {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {why : String}
    {cert : Certificate Sig} (hc : certificate registry refs l = .ok cert)
    (h : ∃ choices, PlacedInOrder registry D l.ctx cert choices) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.assembly why)) := by
  intro hf
  obtain ⟨cert', hc', hff⟩ := firstFailure_of_leafFailure hf
  rw [hc] at hc'
  cases hc'
  obtain ⟨choices, hp⟩ := h
  obtain ⟨s, hs⟩ := constructPlaced_of_placedInOrder hp
  rw [constructPlaced_error_of_firstFailure hff] at hs
  cases hs

end Tamalean.Core.Refutation.SolvedForm

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The invariant of reached contexts

Each conjunct is a property of a context, and each is meant to hold of every context the checker
reaches from a seed of the scope (`Reached`).  A conjunct is proved by induction over `Reached`:
the seed has it (`SeedScope`), and every case of every reduction the checker accepts keeps it.
A later theory adds conjuncts, or relaxes the guard of a conditional one. -/

/-- **The invariant of the contexts the checker reaches**, conjunct by conjunct: what the solved
check rests on.  With it, a leaf records every step as a node of a rule of the registry, with
the node's instance, observes every action a step logs at its slot, and records every side
condition, so the check does not test those; its universals are those the check decides; its
patterns are normal forms; its edges join facts that every solution of its equations makes one;
its chains start at steps of `irecv` or of a deconstruction rule, and run between positions of
its nodes that carry `KD`; every premise it records loosely is a premise of a node at its
slot; no public name of it, nor of a rule of its nodes, has a prime, so that the names the
construction gives the variables it leaves open are none it or the rules mention;
every node of it that takes a fresh name has an instance that covers its rule's parameters, so
that the node's premises mention only metavariables of its instance; and every application of it
is at its symbol's arity, so that two applications of one symbol have one number of arguments.
The edges, the actions and the premises recorded
loosely are stated over every solution of the equations (`Unifies`), and not after the context's
definitions, which change as the context grows: at a leaf that passes the check's condition on
equations they give that edges join and actions are observed after the definitions, as the
construction reads the leaf (`SolvedForm.edgesJoin_of_edgesUnified`,
`SolvedForm.actionsObserved_of_actionsUnified`), and that a premise recorded loosely is one of
its node's instance (`SolvedForm.leafFailure_ne_notOfStep_of_ofNodeAt`). -/
structure Invariant (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop where
  noRule : NoRule ctx
  noDestructor : NoDestructor ctx
  nodesOfRegistry : NodesOfRegistry registry ctx
  actionsUnified : ActionsUnified ctx
  sidesRecorded : SidesRecorded ctx
  guardedUniversals : GuardedUniversals ctx
  edgesUnified : EdgesUnified ctx
  noNormalForm : registry.theory.variants = [] → NoNormalFormCondition ctx
  chainStarts : ChainStarts ctx
  chainsAtKD : ChainsAtKD ctx
  consumptionsTied : ConsumptionsTied ctx
  namesUnprimed : NamesUnprimed ctx
  takersCover : TakersCover ctx
  wellFormed : WellFormed ctx

/-! ## The scope -/

/-- **The redundancy criteria of the scope**, of a model `registry` whose search runs with the
data `D`: the four built-in ones, pairing on the transparent heads `heads`, fresh names
(`fresh`), both merges, and deconstruction before construction (`order`), without union elements
and without normal construction (`Builtin.criteria registry heads fresh order`).  `D` is their
data, as `RedundancyCriteria.checkerData` reads it off them (`CriteriaScope.of_builtin`), with a
source table or not; the fields below are what the statements read of it.  The search
substitutes definitions as soon as it has them (`eagerSubstitution`), as `certify` does by
default: a condition on the tool's configuration, not on a model.  Its forbidden patterns
include those of pairing and of fresh names (`illegalCoerce`, `kdFresh`), with which the search
closes a leaf, so that the solved check does not test them. -/
structure CriteriaScope (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (heads : List (TransparentHead registry)) (fresh : Option (FreshNames.Requirements registry))
    (order : Option (DeconstructionFirst.Requirements registry)) : Prop where
  /-- The data's transparent heads are those of the criteria's pairing. -/
  transparent : D.transparent = heads.map fun h => (h.f, h.arity)
  /-- Pairing splits at least one head. -/
  pairing : heads ≠ []
  /-- The merge of two loggings of one `KU`. -/
  kuUnique : D.kuUnique = true
  /-- The merge of two conclusions of one `KD`. -/
  kdUnique : D.kdUnique = true
  /-- Fresh names, in the criteria and in their data. -/
  freshNames : fresh.isSome = true ∧ D.freshNames = true
  /-- Deconstruction before construction, in the criteria and in their data. -/
  kdBeforeKu : order.isSome = true ∧ D.kdBeforeKu = true
  /-- No union elements. -/
  unions : D.unions = []
  /-- Pairing's forbidden pattern, a `coerce` of a transparent application, among the data's. -/
  illegalCoerce : ForbiddenPattern.resolvedStepCheck registry.theory
    (illegalCoerceShape registry heads) ∈ D.patterns
  /-- The fresh-names criterion's forbidden pattern, a `KD` of a term without a fresh name,
  among the data's. -/
  kdFresh : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns
  /-- The search substitutes a context's definitions as soon as it has them
  (`CriteriaData.eagerSubstitution`), as `certify` does by default, for every model.  This is a
  condition on the tool's configuration, not on a model: the criteria's own data have it
  (`RedundancyCriteria.checkerData`), and only `set_option tamalean.certifySubstitution false`
  takes it away, for measurements.  Without it, a leaf can record the consumption of a fresh
  name that steps of two classes take under a pattern that the search does not restate
  (`UnrestatedFresh`), and the proof that the leaf has a move does not apply
  (`not_unrestatedFresh_of_eager`). -/
  eagerSubstitution : D.eagerSubstitution = true

/-- **The criteria's part of the scope reads neither the table nor the graph sources**: it holds
of the data with the model's tables as graph sources, as `certify` runs, where it holds of the
criteria's own data. -/
theorem CriteriaScope.withSources {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (h : CriteriaScope registry D heads fresh order)
    (T : List (SourceEntry Sig)) (S : List (GraphSource Sig)) :
    CriteriaScope registry ((D.withTable T).withGraphSources S) heads fresh order where
  transparent := h.transparent
  pairing := h.pairing
  kuUnique := h.kuUnique
  kdUnique := h.kdUnique
  freshNames := h.freshNames
  kdBeforeKu := h.kdBeforeKu
  unions := h.unions
  illegalCoerce := h.illegalCoerce
  kdFresh := h.kdFresh
  eagerSubstitution := h.eagerSubstitution

/-- A check of a forbidden pattern of criteria is one of the criteria extended. -/
theorem mem_patterns_extend_left {registry : GRuleRegistry Sig} {R : RedundancyCriteria registry}
    {S : RedundancyStep registry R.NonRedundant} {c : Ctx Sig → Bool}
    (h : c ∈ R.patterns.map fun p => p.check) :
    c ∈ (R.extend S).patterns.map fun p => p.check := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩

/-- A check of a forbidden pattern of a step is one of the criteria the step extends. -/
theorem mem_patterns_extend_right {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} {S : RedundancyStep registry R.NonRedundant}
    {c : Ctx Sig → Bool} (h : c ∈ S.patterns.map fun p => p.check) :
    c ∈ (R.extend S).patterns.map fun p => p.check := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_, List.mem_append_right _ hp, rfl⟩

/-- **The data of the four built-in criteria are in the scope**: those a model of the frontend
declares, with their evidence (`Builtin.evidence`), when its rules pass the requirements of
fresh names and of deconstruction before construction. -/
theorem CriteriaScope.of_builtin {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} (hm : MergeFacts registry)
    (fresh : FreshNames.Requirements registry) (order : DeconstructionFirst.Requirements registry)
    (hh : heads ≠ []) :
    CriteriaScope registry
      (@RedundancyCriteria.checkerData Sig registry
        (Builtin.criteria registry heads (some fresh) (some order))
        (Builtin.evidence registry heads hm (some fresh) (some order)))
      heads (some fresh) (some order) where
  transparent := rfl
  pairing := hh
  kuUnique := rfl
  kdUnique := rfl
  freshNames := ⟨rfl, rfl⟩
  kdBeforeKu := ⟨rfl, rfl⟩
  unions := rfl
  illegalCoerce := by
    refine mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_left
      (mem_patterns_extend_left (mem_patterns_extend_right ?_))))
    simp [pairingStep, ForbiddenPattern.weaken, Core.illegalCoerce, ForbiddenPattern.ofStepResolved]
  kdFresh := by
    refine mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_left
      (mem_patterns_extend_right ?_)))
    simp [freshNamesStep, Core.kdFresh, ForbiddenPattern.ofFactResolved]
  eagerSubstitution := rfl

/-- **An entry of a source table of the scope**: its goal is as the scope asks a seed to be, with
no constraint but formulas and sort conditions (`Ctx.formulasAndSortsB`), no destructor, its
universals decided, no public name with a prime and every application at its arity (`SeedScope`),
and the data of its plan's reductions apply no destructor (`LeafPlan.dataConstructorOnly`), have
no name with a prime (`LeafPlan.dataUnprimed`) and have every application at its arity
(`LeafPlan.dataWellFormed`), so that the completeness statements are about its leaves
(`checkLeafPlan_reached`).  Each case of the
entry also contains a node at the slot of the goal (`SourceEntry.recordsGoalStepB`), as each case
of a precomputed source of Tamarin does.  So a case of the table at an action goal adds the step
that the goal lacks (`accept_solveAction_table`).  The test is decided once per entry. -/
def _root_.Tamalean.Core.Refutation.Checker.SourceEntry.inScopeB (e : SourceEntry Sig) : Bool :=
  e.goal.formulasAndSortsB && e.goal.constructorOnlyB && e.goal.guardedUniversalsB &&
    e.plan.dataConstructorOnly && e.recordsGoalStepB && e.goal.unprimedNamesB &&
    e.plan.dataUnprimed && e.goal.wellFormedB && e.plan.dataWellFormed

/-- **The source table's part of the scope**: each entry is a checked plan, the kernel's verdict
on its plan from its goal (`checkLeafPlan`, the first part of the entry's certificate,
`SourceEntry.CheckedOn.checks`, which `source_table` emits), with no sources and with criteria
data without a table or graph sources (as a table is computed: with its criteria's own data,
`RedundancyCriteria.checkerData`, or the data of no criteria), under any evidence of the
registry; each entry is in the scope (`SourceEntry.inScopeB`); and every binder of each entry's
goal occurs in its body (`Ctx.bindersOccurB`).  So an entry's leaves are
contexts the checker reaches from its goal (`TableScope.reached`), and the invariant's conjuncts
hold there, in the forms a case renames into a using context (`TableScope.noRule`, …,
`TableScope.unified`).  Each case of an entry at an action goal adds a step at the slot of the
goal (`TableScope.recordsGoalStepB`).  A case leaves out the goal's constraints, which the using
context has: its formulas, and its sort conditions as they are (`Constraint.foundIn`), so a
node's side condition that is the goal's stays recorded (`termCondition_mem_caseAt`); the goal of
a fresh name's entry, `KU(?0)` with `isFresh ?0`, is in the scope.  The empty table is in it. -/
structure TableScope (registry : GRuleRegistry Sig) (table : List (SourceEntry Sig)) : Prop where
  /-- Each entry's leaves are the plan checker's on its plan from its goal, with no sources and
  criteria data without a table or graph sources. -/
  checked : ∀ e ∈ table, ∃ (E : RegistryEvidence registry) (D : CriteriaData Sig),
    D.table = [] ∧ D.graphSources = [] ∧
      @checkLeafPlan Sig registry E [] D e.goal e.plan = some e.leafCtxs
  /-- Each entry is in the scope (`SourceEntry.inScopeB`). -/
  entries : ∀ e ∈ table, e.inScopeB = true
  /-- Each entry's goal has the existentials and universals the witness evaluator decides, as
  the scope asks of a seed (`Ctx.guardedExistentialsB`, `Ctx.decidedUniversalsB`). -/
  decided : ∀ e ∈ table, e.goal.guardedExistentialsB registry.theory = true ∧
    e.goal.decidedUniversalsB registry.theory = true
  /-- Every binder of each entry's goal occurs in its body (`Ctx.bindersOccurB`), as a seed's
  does. -/
  binders : ∀ e ∈ table, e.goal.bindersOccurB = true

/-- An open leaf of an entry is one of the leaves the plan checker returns for it. -/
theorem _root_.Tamalean.Core.Refutation.Checker.SourceEntry.mem_leafCtxs_of_mem_cases
    {e : SourceEntry Sig} {leaf : Ctx Sig} (h : leaf ∈ e.cases) : leaf ∈ e.leafCtxs := by
  obtain ⟨⟨l, b⟩, hl, hlb⟩ := List.mem_filterMap.mp h
  cases b
  · cases hlb
    exact List.mem_map_of_mem hl
  · cases hlb

section TableScope

variable {registry : GRuleRegistry Sig} {table : List (SourceEntry Sig)}

theorem TableScope.goal_formulasAndSortsB (ht : TableScope registry table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.goal.formulasAndSortsB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.1.1

theorem TableScope.goal_constructorOnlyB (ht : TableScope registry table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.goal.constructorOnlyB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.1.2

theorem TableScope.goal_guardedUniversalsB (ht : TableScope registry table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.goal.guardedUniversalsB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.2

/-- Every case of an entry of a table of the scope contains a node at the slot of the goal. -/
theorem TableScope.recordsGoalStepB (ht : TableScope registry table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.recordsGoalStepB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.2

theorem TableScope.goal_unprimedNamesB (ht : TableScope registry table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.goal.unprimedNamesB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.2

theorem TableScope.goal_wellFormedB (ht : TableScope registry table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.goal.wellFormedB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.2

/-- **The leaves of an entry of a table of the scope are contexts the checker reaches from the
entry's goal**, with no sources and criteria data without a table or graph sources (the data of
the empty table, `GraphTable`): the plan checker returns them for the entry's plan
(`TableScope.checked`), whose data apply no destructor
(`checkLeafPlan_reached`). -/
theorem TableScope.reached (ht : TableScope registry table) {e : SourceEntry Sig} (he : e ∈ table)
    {leaf : Ctx Sig} (hl : leaf ∈ e.cases) :
    ∃ (E : RegistryEvidence registry) (D : CriteriaData Sig),
      GraphTable D [] ∧ @Reached Sig registry E [] D e.goal leaf := by
  obtain ⟨E, D, hD, hS, hchk⟩ := ht.checked e he
  have hin := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at hin
  exact ⟨E, D, GraphTable.nil hD hS, checkLeafPlan_reached hin.1.1.1.1.1.2 hin.1.1.2 hin.2 hchk leaf
    (SourceEntry.mem_leafCtxs_of_mem_cases hl)⟩

/-- No leaf of a table of the scope applies a destructor (`Reached.noDestructor`, from the entry's
goal). -/
theorem TableScope.noDestructor (ht : TableScope registry table)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableNoDestructor table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.noDestructor hreg hv hg DestructorFreeSources.nil
    hD (fun _ h => nomatch h) (ht.goal_constructorOnlyB he)

/-- The contexts the checker reaches from the goal of an entry of a table of the scope apply no
destructor. -/
theorem TableScope.reached_noDestructor (ht : TableScope registry table)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) {e : SourceEntry Sig}
    (he : e ∈ table) {E : RegistryEvidence registry} {D : CriteriaData Sig}
    (hD : GraphTable D []) :
    ∀ ctx, @Reached Sig registry E [] D e.goal ctx → NoDestructor ctx := fun _ hr =>
  hr.noDestructor hreg hv hg DestructorFreeSources.nil hD (fun _ h => nomatch h)
    (ht.goal_constructorOnlyB he)

/-- No leaf of a table of the scope records a step loosely (`Reached.noRule`). -/
theorem TableScope.noRule (ht : TableScope registry table) : TableNoRule table :=
  fun e he leaf hl => by
    obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
    exact hr.noRule (noRule_of_noRuleB (List.all_eq_true.mpr fun c hc => by
        have := List.all_eq_true.mp (ht.goal_formulasAndSortsB he) c hc
        cases c <;> simp_all [Constraint.isFormulaOrSort]))
      hD (fun _ h => nomatch h)

/-- No leaf of a table of the scope has a normal-form condition (`Reached.noIrreducible`). -/
theorem TableScope.noNormalForm (ht : TableScope registry table)
    (hv : registry.theory.variants = []) : TableNoNormalForm table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.noIrreducible (noIrreducible_of_formulasAndSortsB (ht.goal_formulasAndSortsB he))
    hD (fun _ h => nomatch h) hv

/-- Every node of a leaf of a table of the scope is of a rule of the registry
(`Reached.nodesIn`). -/
theorem TableScope.nodesOfRegistry (ht : TableScope registry table)
    (ha : registry.attackerRulesB = true)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableNodesOfRegistry registry table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.nodesIn ha hv DestructorFreeSources.nil StepRecordingSources.nil
    (nodesIn_of_formulasAndSortsB (ht.goal_formulasAndSortsB he)) hD
    (fun _ h => nomatch h)
    (ht.reached_noDestructor hreg hv hg he hD)

/-- Every node of a leaf of a table of the scope has its side conditions recorded
(`Reached.selfSided`). -/
theorem TableScope.sidesRecorded (ht : TableScope registry table)
    (hsv : registry.sidesOnVariablesB = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) : TableSidesRecorded table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.selfSided hsv hv hg DestructorFreeSources.nil StepRecordingSources.nil
    (selfSided_of_formulasAndSortsB (ht.goal_formulasAndSortsB he))
    hD (fun _ h => nomatch h)

/-- Every universal of a leaf of a table of the scope is one the check decides
(`Reached.guardedUniversals`). -/
theorem TableScope.guarded (ht : TableScope registry table)
    (hT : registry.theory.constructorStructural = true)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableGuarded table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact guardedIn_iff.mpr (hr.guardedUniversals hT hv (ht.goal_guardedUniversalsB he)
    hD (fun _ h => nomatch h) (ht.reached_noDestructor hreg hv hg he hD))

/-- Every formula of a leaf of a table of the scope is one the evaluators decide
(`Reached.decidedFormulas`, from the entry's goal). -/
theorem TableScope.decidedFormulas (ht : TableScope registry table)
    (hT : registry.theory.constructorStructural = true)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableDecided registry.theory table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.decidedFormulas hT hv (decidedIn_of_seed (ht.decided e he).1 (ht.decided e he).2)
    hD (fun _ h => nomatch h) (ht.reached_noDestructor hreg hv hg he hD)

/-- Every leaf of a table of the scope keeps the conjuncts on edges and actions, and the goals have
no constraint but formulas (`Reached.unified`). -/
theorem TableScope.unified (ht : TableScope registry table)
    (hT : registry.theory.constructorStructural = true)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableUnified table := fun e he => by
  refine ⟨ht.goal_formulasAndSortsB he, fun leaf hl => ?_⟩
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.unified hT hv hg (unifiedIn_of_formulasAndSortsB (ht.goal_formulasAndSortsB he))
    hD (fun _ h => nomatch h) (ht.reached_noDestructor hreg hv hg he hD)

/-- Every chain of a leaf of a table of the scope starts at a step of `irecv` or of a
deconstruction rule, and the goals have no constraint but formulas (`Reached.chainStarts`). -/
theorem TableScope.chainStarts (ht : TableScope registry table)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableChainStarts table := fun e he => by
  refine ⟨ht.goal_formulasAndSortsB he, fun leaf hl => ?_⟩
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.chainStarts hv hg (chainStarts_of_formulasAndSortsB (ht.goal_formulasAndSortsB he))
    hD (fun _ h => nomatch h)

/-- Every chain of a leaf of a table of the scope runs between positions that carry `KD`, and the
goals have no constraint but formulas (`Reached.chainsAtKD`). -/
theorem TableScope.chainsAtKD (ht : TableScope registry table)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableChainsAtKD table := fun e he => by
  refine ⟨ht.goal_formulasAndSortsB he, fun leaf hl => ?_⟩
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.chainsAtKD hv hg (chainsAtKD_of_formulasAndSortsB (ht.goal_formulasAndSortsB he))
    hD (fun _ h => nomatch h)

/-- Every binder of a leaf of a table of the scope occurs in its body (`Reached.bindersOccur`). -/
theorem TableScope.bindersOccur (ht : TableScope registry table)
    (hT : registry.theory.constructorStructural = true)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableBinders table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.bindersOccur hT hv (ht.binders e he) hD (fun _ h => nomatch h)
    (ht.reached_noDestructor hreg hv hg he hD)

/-- Every leaf of a table of the scope keeps the conjunct on premises recorded loosely, and the
goals have no constraint but formulas (`Reached.consumptionsTied`). -/
theorem TableScope.tied (ht : TableScope registry table)
    (hT : registry.theory.constructorStructural = true)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableTied table := fun e he => by
  refine ⟨ht.goal_formulasAndSortsB he, fun leaf hl => ?_⟩
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.consumptionsTied hT hv hg
    (consumptionsTied_of_formulasAndSortsB (ht.goal_formulasAndSortsB he))
    hD (fun _ h => nomatch h) (ht.reached_noDestructor hreg hv hg he hD)

/-- No name of a leaf of a table of the scope has a prime (`Reached.namesUnprimed`, from the
entry's goal, whose names have none). -/
theorem TableScope.namesUnprimed (ht : TableScope registry table) (hreg : RulesUnprimed registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableNamesUnprimed table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.namesUnprimed hreg hv hg PrimeFreeSources.nil
    hD (fun _ h => nomatch h)
    (namesUnprimed_of_unprimedNamesB (ht.goal_formulasAndSortsB he) (ht.goal_unprimedNamesB he))

/-- Every leaf of a table of the scope is well formed (`Reached.wellFormed`, from the entry's
goal, which is). -/
theorem TableScope.wellFormed (ht : TableScope registry table)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = []) :
    TableWellFormed table := fun e he leaf hl => by
  obtain ⟨E, D, hD, hr⟩ := ht.reached he hl
  exact hr.wellFormed hv hg WellFormedSources.nil hD (fun _ h => nomatch h)
    (ht.goal_wellFormedB he)

/-- The empty table is in the scope. -/
theorem TableScope.nil : TableScope registry [] :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩

/-- **An entry is in the scope, as one test** over the carrier `T`: `SourceEntry.inScopeB`, the
goal's existentials and universals decided as the witness evaluator reads them, and every binder
of the goal occurring in its body.  What `source_table` asks the kernel of every entry before it
emits the entry in a table (decision A): an entry that fails is left out, and the search solves
its goal by the rules. -/
def _root_.Tamalean.Core.Refutation.Checker.SourceEntry.scopeB (T : GTheory Sig)
    (e : SourceEntry Sig) : Bool :=
  e.inScopeB && e.goal.guardedExistentialsB T && e.goal.decidedUniversalsB T &&
    e.goal.bindersOccurB

/-- **A table of checked entries that pass the test is in the scope** (`SourceEntry.scopeB`):
each entry's leaves are the plan checker's with data without a table or graph sources, as
`source_table` computes and certifies them. -/
theorem TableScope.of_scopeB {E : RegistryEvidence registry} {D : CriteriaData Sig}
    (hD : D.table = []) (hS : D.graphSources = [])
    (hc : ∀ e ∈ table, @checkLeafPlan Sig registry E [] D e.goal e.plan = some e.leafCtxs)
    (hs : table.all (·.scopeB registry.theory) = true) : TableScope registry table where
  checked e he := ⟨E, D, hD, hS, hc e he⟩
  entries e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact this.1.1.1
  decided e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact ⟨this.1.1.2, this.1.2⟩
  binders e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact this.2

end TableScope

/-- **The model's part of the scope**: the registry `registry`, with its sources `refs` and the
data `D` its search runs with, whatever criteria they are the data of (those are `CriteriaScope`,
which `Scope` adds).  Each field is decided once per model. -/
structure ModelScope (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) : Prop where
  /-- The carrier: no equational builtin, so its constructors are structural, and it has no
  table of variants and no group.  A later theory relaxes this field. -/
  theory : registry.theory.constructorStructural = true ∧ registry.theory.variants = [] ∧
    registry.theory.groups = []
  /-- No rule applies a destructor, in its facts and actions (`GRuleRegistry.constructorOnlyB`)
  and in its side conditions (`GRuleRegistry.sidesConstructorOnlyB`), which a node records as
  sort conditions. -/
  rules : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true
  /-- Every side condition of a rule is a sort condition on a variable
  (`GRuleRegistry.sidesOnVariablesB`), as the frontend writes them. -/
  sides : registry.sidesOnVariablesB = true
  /-- The carrier is argument-wise at every symbol that is no destructor (`GTheory.argwise`), as
  the frontend's structural carriers are (`GTheory.ofRTheoryCS`, at its opaque symbols), so
  that a sort condition on an application is closed (`sortedClash`). -/
  argwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true
  /-- The registry has the attacker's rules the checker builds nodes of, and the construction rule
  of every constructor, whose node a source case records (`GRuleRegistry.attackerRulesB`). -/
  attacker : registry.attackerRulesB = true
  /-- Only `isend` concludes `In`. -/
  inFromSend : registry.inOnlyFromSendB = true
  /-- Every rule that logs a `KU` concludes it, as the attacker's rules do, so that a logged `KU`
  is in a state right after its step (`kuFact`). -/
  kuConcluded : registry.kuConcludedB = true
  /-- Only `fr` concludes `Fr` or logs `Fresh`. -/
  frFromFresh : registry.frFromFreshB = true
  /-- The sources record a derivation in every case (`ExactSources`), record the attacker steps
  of their derivations, a construction's step as a node of `ku_f` (`StepRecordingSources`), keep
  a context without destructors (`DestructorFreeSources`), keep a context's names without a
  prime (`PrimeFreeSources`), and keep a context's applications at their arities
  (`WellFormedSources`). -/
  sources : ExactSources refs ∧ StepRecordingSources refs ∧ DestructorFreeSources refs ∧
    PrimeFreeSources refs ∧ WellFormedSources refs
  /-- No protocol fact and no output has a last-resort schema
  (`AttackerMoves.noStepFactLastResortB`).  The check counts the occurrences of such a fact one by
  one, and the search chases them one by one, but not through a last-resort schema.  The
  last-resort schemas of the frontend have a `KU` pattern (`compoundKUSchemas`). -/
  lastResort : AttackerMoves.noStepFactLastResortB refs = true
  /-- **The model's source table reaches the search as its graph sources**: the data's graph
  sources are the entries of a table of the scope, checked plans whose leaves keep the invariant
  and each of whose cases records a step at the goal's slot (`TableScope`), and the data has no
  table on the table path (`GraphTable`), as the frontend registers a model's tables
  (`SourceEntry.graphSources`).  A model without tables has the empty one.  The models that
  register other graph sources, the invariant sources of Diffie–Hellman, xor and multiset union,
  are outside the scope. -/
  graphTable : ∃ table, TableScope registry table ∧ GraphTable D table
  /-- The registry's tables have every fact and action symbol of the signature
  (`Checker.TablesComplete`): every one occurs in a rule, as for the frontend's models, whose
  enums are their rules' symbols.  So the plan the search finds is transported to the tactic
  (`Checker.encodeLeafPlan_isSome`). -/
  tables : TablesComplete registry
  /-- No public name of a rule has a prime (`GRuleRegistry.unprimedNamesB`), as no quoted name
  of Tamarin has: its lexer reads `'…'` up to the next prime or newline, and so does the `.spthy`
  reader.  The construction gives the public variables a solved leaf leaves open the names `A'`,
  `B'`, … (`SolvedForm.publicName`), so these names are none the rules mention.  A rule written
  in the frontend with a Lean string such as `"A'"` for a name is outside. -/
  names : registry.unprimedNamesB = true
  /-- Every rule that logs a `KU` or a `K` logs no other action
  (`GRuleRegistry.attackerActionsAloneB`), as Tamarin's reserved names make it: no protocol rule
  may log `K` or `KU` (`GProtocolRule.actionsProtocolOnly`), and each of the attacker's rules logs
  one action.  So the step at a class of a solved leaf without a node, whose action the leaf
  observes as a `KU` or a `K`, logs nothing else, and a negated action at the class holds.  A
  registry with an attacker rule of its own that logs `K(x)` and `Leak(x)` is outside. -/
  actionsAlone : registry.attackerActionsAloneB = true

/-- The source table whose entries are the model's graph sources (`ModelScope.graphTable`). -/
noncomputable def ModelScope.table {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    (M : ModelScope registry refs D) :
    List (SourceEntry Sig) :=
  Classical.choose M.graphTable

/-- The model's table is in the scope. -/
theorem ModelScope.tableScope {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    (M : ModelScope registry refs D) :
    TableScope registry M.table :=
  (Classical.choose_spec M.graphTable).1

/-- The model's graph sources are its table's entries, and it has no table on the table path. -/
theorem ModelScope.graphTableOf {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    (M : ModelScope registry refs D) :
    GraphTable D M.table :=
  (Classical.choose_spec M.graphTable).2

/-- **The seed's part of the scope**: the context the search starts from, the lemma's negation
with the lemmas seeded into it, as the tactic builds it (`Seed.certifySeed`, `enterSeed`), over the
registry `registry`, whose theory the witness evaluator reads.  Each field is decided on the seed
(`Ctx.seedScopeB`). -/
structure SeedScope (registry : GRuleRegistry Sig) (ctx₀ : Ctx Sig) : Prop where
  /-- It records every step as a node (`Ctx.noRuleB`). -/
  noRule : ctx₀.noRuleB = true
  /-- It has no constraint but formulas (`Ctx.formulasOnlyB`), as `enterSeed` builds it: no
  node and no normal-form condition. -/
  formulas : ctx₀.formulasOnlyB = true
  /-- It applies no destructor (`Ctx.constructorOnlyB`): a lemma such as
  `All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)` is outside. -/
  noDestructor : ctx₀.constructorOnlyB = true
  /-- Its universals are guarded by actions other than `KU` and `Fresh`
  (`Ctx.guardedUniversalsB`): a lemma that mentions `KU` is outside. -/
  guarded : ctx₀.guardedUniversalsB = true
  /-- Its existentials are guarded as the witness evaluator decides them
  (`Ctx.guardedExistentialsB`): by an action in which the variable occurs, an equation whose
  other side is fixed further out, or one through a variable bound inside it.
  `All a #i. Act(a) @ #i ==> not (Ex y. not (Other(y) @ #i))`, whose seed has
  `∃y. ¬ Other(y) @ #i`, is outside. -/
  guardedExistentials : ctx₀.guardedExistentialsB registry.theory = true
  /-- Its universals are guarded as the witness evaluator decides them too
  (`Ctx.decidedUniversalsB`): by an action in which the variable occurs at an argument-wise
  position, an equation whose other side is fixed further out, or one through a variable bound
  inside it, the evaluator's own negative guards.  The check reads a universal's guards
  otherwise (`guarded`): an action in which the variable occurs anywhere, and a statement that
  no step lies between two slots, which the evaluator does not decide inside a formula.  So the
  evaluator decides every formula of the seed, and, the reductions keeping that, of every leaf
  (`Reached.decidedFormulas`). -/
  decidedUniversals : ctx₀.decidedUniversalsB registry.theory = true
  /-- Every binder of its formulas occurs in the binder's body (`Ctx.bindersOccurB`), as in a
  guarded formula, whose bound variables occur in its guards.  The negation `∃x. ⊥` of the lemma
  `All x. T` is outside. -/
  bindersOccur : ctx₀.bindersOccurB = true
  /-- No public name of it has a prime (`Ctx.unprimedNamesB`), as no quoted name of Tamarin
  has, in the lemma or in the lemmas seeded with it.  The construction gives the public variables
  a solved leaf leaves open the names `A'`, `B'`, … (`SolvedForm.publicName`), so these names are
  none the seed mentions.  A lemma stated in the frontend with a Lean string such as `"A'"` for a
  name is outside. -/
  names : ctx₀.unprimedNamesB = true
  /-- Every application of it is at its symbol's arity (`Ctx.wellFormedB`), as the frontend
  checks of every lemma, so that every context the checker reaches is (`Reached.wellFormed`).  A
  lemma written in Lean that applies `pair` to one argument is outside. -/
  wellFormed : ctx₀.wellFormedB = true

/-- **The scope over any criteria**: a model (`ModelScope`) and a seed (`SeedScope`), with no
condition on the criteria whose data `D` the search runs with.  The invariant holds on it
(`Reached.invariant`), and so does that a solved leaf yields a trace that refutes the lemma over
every trace, and over the traces any criteria keep where the bridge applies
(`SearchReachable.attack_of_solved_anyCriteria`,
`SearchReachable.not_holds_of_solved_anyCriteria`). -/
structure AnyCriteriaScope (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : Prop where
  model : ModelScope registry refs D
  seed : SeedScope registry ctx₀

/-- **The scope of the completeness statements**: a model (`ModelScope`) and a seed
(`SeedScope`), the scope over any criteria (`AnyCriteriaScope`), and the four built-in criteria,
with their forbidden patterns, as the criteria the search runs with (`CriteriaScope`). -/
structure Scope (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry))
    (order : Option (DeconstructionFirst.Requirements registry)) : Prop
    extends AnyCriteriaScope registry refs D ctx₀ where
  criteria : CriteriaScope registry D heads fresh order

/-- **On the sources of the scope, every case of a chase adds a fact or a step**
(`AttackerMoves.SourcesAddSlots`), so that the chase progresses.  Every case records a derivation
(`ExactSources`) and the attacker steps of the derivation (`StepRecordingSources`).  So an
extraction or a lift adds its first ingredient, and a construction adds the node of its step
(`FactSourceCase.addsSlot_of_recordsSteps`). -/
theorem sourcesAddSlots_of_scope {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} (hx : ExactSources refs)
    (hr : StepRecordingSources refs) (next : Supply) (ctx : Ctx Sig) (F : GFactPattern Sig) :
    AttackerMoves.SourcesAddSlots registry refs next ctx F := by
  intro refined hrefined cases hcases c hc
  obtain ⟨d, hd, -⟩ := registry.resolveSources_exact hx.exact F refined hrefined next
    ctx.sourceView cases hcases c hc
  exact c.addsSlot_of_recordsSteps (by simp [hd])
    (registry.resolveSources_recordsSteps hr.recorded F refined hrefined next ctx.sourceView
      cases hcases c hc)

/-- **The invariant holds at every context the checker reaches**, on a model and a seed of the
scope, whatever the criteria (`AnyCriteriaScope`): every conjunct is proved (`Reached.noRule`,
`Reached.noDestructor`, `Reached.noNormalForm`, `Reached.nodesOfRegistry`,
`Reached.sidesRecorded`, `Reached.guardedUniversals`, `Reached.edgesUnified`,
`Reached.actionsUnified`, `Reached.chainStarts`, `Reached.chainsAtKD`,
`Reached.consumptionsTied`, `Reached.namesUnprimed`, `Reached.takersCover`,
`Reached.wellFormed`), with the source table's leaves keeping it because they are contexts the checker reaches from their goals
(`TableScope.reached`). -/
theorem Reached.invariant {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (S : AnyCriteriaScope registry refs D ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : Invariant registry ctx :=
  have M := S.model
  have hfs := formulasAndSortsB_of_formulasOnlyB S.seed.formulas
  have hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx := fun _ hc =>
    hc.noDestructor M.rules M.theory.2.1 M.theory.2.2 M.sources.2.2.1
      M.graphTableOf (M.tableScope.noDestructor M.rules M.theory.2.1 M.theory.2.2)
      S.seed.noDestructor
  { noRule := h.noRule (noRule_of_noRuleB S.seed.noRule) M.graphTableOf M.tableScope.noRule
    noDestructor := hnd _ h
    nodesOfRegistry := h.nodesOfRegistry M.attacker M.theory.2.1 M.sources.2.2.1 M.sources.2.1
      (nodesIn_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.nodesOfRegistry M.attacker M.rules M.theory.2.1 M.theory.2.2)
      hnd
    sidesRecorded := h.sidesRecorded M.sides M.theory.2.1 M.theory.2.2 M.sources.2.2.1
      M.sources.2.1 (selfSided_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.sidesRecorded M.sides M.theory.2.1 M.theory.2.2)
    guardedUniversals := h.guardedUniversals M.theory.1 M.theory.2.1 S.seed.guarded
      M.graphTableOf (M.tableScope.guarded M.theory.1 M.rules M.theory.2.1 M.theory.2.2) hnd
    edgesUnified := h.edgesUnified M.theory.1 M.theory.2.1 M.theory.2.2
      (unifiedIn_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.unified M.theory.1 M.rules M.theory.2.1 M.theory.2.2) hnd
    actionsUnified := h.actionsUnified M.theory.1 M.theory.2.1 M.theory.2.2
      (unifiedIn_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.unified M.theory.1 M.rules M.theory.2.1 M.theory.2.2) hnd
    noNormalForm := h.noNormalForm (noIrreducible_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.noNormalForm M.theory.2.1)
    chainStarts := h.chainStarts M.theory.2.1 M.theory.2.2
      (chainStarts_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.chainStarts M.theory.2.1 M.theory.2.2)
    chainsAtKD := h.chainsAtKD M.theory.2.1 M.theory.2.2
      (chainsAtKD_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.chainsAtKD M.theory.2.1 M.theory.2.2)
    consumptionsTied := h.consumptionsTied M.theory.1 M.theory.2.1 M.theory.2.2
      (consumptionsTied_of_formulasAndSortsB hfs)
      M.graphTableOf (M.tableScope.tied M.theory.1 M.rules M.theory.2.1 M.theory.2.2) hnd
    namesUnprimed := h.namesUnprimed (rulesUnprimed_of_unprimedNamesB M.names M.sides)
      M.theory.2.1 M.theory.2.2 M.sources.2.2.2.1
      M.graphTableOf (M.tableScope.namesUnprimed (rulesUnprimed_of_unprimedNamesB M.names M.sides)
        M.theory.2.1 M.theory.2.2)
      (namesUnprimed_of_unprimedNamesB hfs S.seed.names)
    takersCover := h.takersCover M.theory.2.1 M.sources.2.1
      (takersCoverIn_of_formulasAndSortsB hfs) M.graphTableOf
    wellFormed := h.wellFormed M.theory.2.1 M.theory.2.2 M.sources.2.2.2.2 M.graphTableOf
      (M.tableScope.wellFormed M.theory.2.1 M.theory.2.2) S.seed.wellFormed }

/-- **The search's moves supply no name with a prime at the contexts the checker reaches**, on a
model and a seed of the scope, whatever the criteria (`SearchNamesUnprimed`): no such context has
a name with a prime or applies a destructor (`Reached.invariant`), and over a structural carrier
the search's moves there supply no such name (`SearchNames.dun_of_mem_acceptedMoves`).  So the
leaves the search reaches are contexts the checker reaches (`SearchReachable.reached`). -/
theorem SearchNamesUnprimed.of_scope {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (S : AnyCriteriaScope registry refs D ctx₀) : SearchNamesUnprimed registry refs D ctx₀ :=
  fun _ _ _ _ hr hm =>
    SearchNames.dun_of_mem_acceptedMoves S.model.theory.1 (hr.invariant S).namesUnprimed
      (hr.invariant S).noDestructor hm

/-- **Every formula of a context the checker reaches is one the evaluators decide**, on a model
and a seed of the scope, whatever the criteria (`Reached.decidedFormulas`): the seed's
existentials and universals have the guards the witness evaluator reads
(`SeedScope.guardedExistentials`, `SeedScope.decidedUniversals`), and so have the goals of the
source table, whose leaves keep it (`TableScope.decidedFormulas`). -/
theorem Reached.decided {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (S : AnyCriteriaScope registry refs D ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : DecidedIn registry.theory ctx :=
  have M := S.model
  h.decidedFormulas M.theory.1 M.theory.2.1
    (decidedIn_of_seed S.seed.guardedExistentials S.seed.decidedUniversals)
    M.graphTableOf (M.tableScope.decidedFormulas M.theory.1 M.rules M.theory.2.1 M.theory.2.2)
    (fun _ hc => hc.noDestructor M.rules M.theory.2.1 M.theory.2.2 M.sources.2.2.1
      M.graphTableOf (M.tableScope.noDestructor M.rules M.theory.2.1 M.theory.2.2)
      S.seed.noDestructor)

/-- **A realization of a context the checker reaches realizes the seed**, on a model and a seed
of the scope, whatever the criteria (`Reached.holds_seed`): every case of a reduction keeps its
context, the reached contexts' and the source table's leaves' universals decided. -/
theorem Reached.holds_seed_of_scope {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (S : AnyCriteriaScope registry refs D ctx₀) (h : Reached registry refs D ctx₀ ctx)
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ c ∈ ctx₀, c.holds registry dt tv iv π :=
  have M := S.model
  h.holds_seed M.theory.2.1 M.theory.2.2
    M.graphTableOf (M.tableScope.guarded M.theory.1 M.rules M.theory.2.1 M.theory.2.2)
    (fun _ hc => guardedIn_iff.mpr (hc.invariant S).guardedUniversals) hall

/-- **Every binder of a context the checker reaches occurs in its body**, on a model and a seed
of the scope, whatever the criteria (`Reached.bindersOccur`): the seed's binders occur, and so
do those of the source table's leaves (`TableScope.bindersOccur`). -/
theorem Reached.bindersIn {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (S : AnyCriteriaScope registry refs D ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : BindersIn ctx :=
  have M := S.model
  h.bindersOccur M.theory.1 M.theory.2.1 S.seed.bindersOccur
    M.graphTableOf (M.tableScope.bindersOccur M.theory.1 M.rules M.theory.2.1 M.theory.2.2)
    fun _ hc => hc.noDestructor M.rules M.theory.2.1 M.theory.2.2 M.sources.2.2.1
      M.graphTableOf (M.tableScope.noDestructor M.rules M.theory.2.1 M.theory.2.2)
      S.seed.noDestructor

/-! ## The leaves the statements are about -/

/-- **A leaf the search reaches from `ctx₀` and leaves open, at which the invariant holds**: the
search does not close it at once (`searchCloses`), so it asks `acceptedMoves` for a move there,
or, when there is none, reports the leaf; and the invariant holds at it, as at every context the
checker reaches.  Every leaf `certify`'s search fails with is one, with its fuel left or not, on
a model and a seed of the scope. -/
structure OpenReachable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig) : Prop where
  reachable : SearchReachable registry refs D ctx₀ l
  isOpen : searchCloses registry refs D l.next l.ctx = false
  invariant : Invariant registry l.ctx

/-- **A leaf the search reaches and leaves open is one the statements are about**: the invariant
holds at it, from the scope, whatever the criteria (`Reached.invariant`), since the search's
leaves are contexts the checker reaches (`SearchReachable.reached`). -/
theorem OpenReachable.of_search {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (S : AnyCriteriaScope registry refs D ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false) :
    OpenReachable registry refs D ctx₀ l :=
  ⟨hl, hopen, (hl.reached (SearchNamesUnprimed.of_scope S)).invariant
    S⟩

/-! ## A solved leaf yields an attack -/

/-- **The trace built from a solved leaf**: `l` is a leaf the search reaches from `ctx₀` and
leaves open, it passes the solved check with the seeded lemmas `lemmas`, and the construction
builds the witness `w` from it, with the realization `rz` (`SolvedForm.buildRealized`). -/
def BuiltFromSolved (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig)
    (w : List (StepD Sig)) (rz : Realization Sig) : Prop :=
  OpenReachable registry refs D ctx₀ l ∧ leafFailure registry refs D lemmas l = .ok none ∧
    buildRealized registry refs D l = .ok (w, rz)

/-- **The trace built from a solved leaf, with what its realization reads**: the state the
construction ends with keeps its invariant for the leaf's classes, the leaf passes the conditions
of the solved check that the realization reads (`SolvedForm.SolvedBuilt`), the witness is the
state's trace, and the realization is the one the state records under the valuation of the leaf
as the check reads it: on a leaf that passes the condition on classes and instances, the
construction adds no equation between the instances of one step
(`SolvedForm.instanceEquations_eq_nil`). -/
theorem BuiltFromSolved.solvedBuilt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    ∃ cert gs s, SolvedBuilt registry D l.ctx cert gs s ∧ w = s.steps.reverse ∧
      rz = s.realization registry l.ctx (valuation registry (readCtx l.ctx)) := by
  obtain ⟨ho, hsolved, hbr⟩ := hB
  unfold buildRealized at hbr
  cases hc : certificate registry refs l with
  | error e => simp [hc, bind, Except.bind] at hbr
  | ok cert =>
      simp only [hc, bind, Except.bind] at hbr
      unfold leafFailure at hsolved
      rw [hc] at hsolved
      simp only [Except.map, Except.ok.injEq] at hsolved
      simp only [firstFailure, firstOf_cons_eq_none] at hsolved
      obtain ⟨he, hcl, -, hi, -, hact, -⟩ := hsolved
      have hnil := instanceEquations_eq_nil hcl
      unfold buildRealizedFrom at hbr
      cases hs : constructPlaced registry D l.ctx cert (readyForAssembly registry D l.ctx cert) with
      | error e => simp [hs, Except.map] at hbr
      | ok s =>
          simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl⟩ := hbr
          obtain ⟨gs, hgs, hsound⟩ := constructFrom_sound (constructPlaced_ok hs).1
          rw [hnil, List.nil_append] at hgs
          refine ⟨cert, gs, s, ⟨certificateOf_nodes hc, hgs, hsound, hT,
            ho.invariant.noDestructor, he, hcl, hi, hact⟩, rfl, ?_⟩
          rw [hnil, List.nil_append]

/-- **Every slot of a solved leaf's constraints that needs a time point has one** in the
realization of the built trace (`needsTimePoint`: its steps, facts, observed actions, orderings,
negated time equalities, edges and chains): the construction fails where it places the class of
such a slot nowhere (`SolvedForm.constructPlaced`), and the realization gives each slot its
class's time point. -/
theorem BuiltFromSolved.timed {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    ∀ c ∈ l.ctx, needsTimePoint c = true → ∀ t ∈ c.timeMetas, t ∈ rz.times.map Prod.fst := by
  obtain ⟨-, -, hbr⟩ := hB
  unfold buildRealized at hbr
  cases hc : certificate registry refs l with
  | error e => simp [hc, bind, Except.bind] at hbr
  | ok cert =>
      simp only [hc, bind, Except.bind] at hbr
      unfold buildRealizedFrom at hbr
      cases hs : constructPlaced registry D l.ctx cert (readyForAssembly registry D l.ctx cert) with
      | error e => simp [hs, Except.map] at hbr
      | ok s =>
          simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨-, rfl⟩ := hbr
          have hu := (constructPlaced_ok hs).2
          intro c hc hk t ht
          unfold Built.unplaced at hu
          have hpt := List.find?_eq_none.mp hu t
            (List.mem_flatMap.mpr ⟨c, hc, by simp only [hk, ↓reduceIte]; exact ht⟩)
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at hpt
          exact Built.mem_realization_times s l.ctx _
            (List.mem_flatMap.mpr ⟨c, hc, ht⟩) hpt

/-- **Every slot of a solved leaf's steps, facts and observed actions has a time point** in the
realization of the built trace (`placesAtSlots`): each needs one (`BuiltFromSolved.timed`). -/
theorem BuiltFromSolved.placed {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas, t ∈ rz.times.map Prod.fst :=
  fun c hc hk => hB.timed c hc (by simp [needsTimePoint, hk])

/-- **The trace built from a solved leaf realizes its constraints of steps and sorts**, under
the realization the construction records, where their slots have time points: a node, a premise
or a conclusion at a slot, an observed action, a fact in the state at a slot of a class with a
node, and a sort condition (`SolvedForm.SolvedBuilt`, `RealizationSound.lean`). -/
theorem BuiltFromSolved.holdsB {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hplaced : ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ rz.times.map Prod.fst)
    {c : Constraint Sig} (hc : c ∈ l.ctx)
    (hk : placesAtSlots c = true ∨ ∃ cond, c = .termCondition cond)
    (hrule : ∀ R t, c ≠ .ruleAt R t)
    (hstate : ∀ F s, c = .factInState F s → ∃ t n, Constraint.node t n ∈ l.ctx ∧
      classRep (slotClasses l.ctx) t.val = classRep (slotClasses l.ctx) s.val) :
    c.holdsB registry w rz.tv rz.iv rz.π = true := by
  obtain ⟨cert, gs, s, h, rfl, rfl⟩ := hB.solvedBuilt hT
  have hp : placesAtSlots c = true → ∀ t ∈ c.timeMetas, (classRep (slotClasses l.ctx) t.val,
      (s.realization registry l.ctx (valuation registry (readCtx l.ctx))).iv t) ∈ s.points :=
    fun hk t ht => Built.realization_iv s l.ctx _ (hplaced c hc hk t ht)
  have htv : ∀ m ∈ c.termMetas,
      (s.realization registry l.ctx (valuation registry (readCtx l.ctx))).tv m =
        valuation registry (readCtx l.ctx) m := fun m hm =>
    Built.realization_tv s l.ctx _ (List.mem_flatMap.mpr ⟨c, hc, hm⟩)
  cases c with
  | formula ψ =>
      cases ψ with
      | atom pos a =>
          cases pos <;> cases a <;> first
            | exact h.holdsB_action hc (hp rfl _ (by simp [Constraint.timeMetas,
                NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
                TraceFormula.timeMetas]))
                (fun m hm => htv m (by simpa [Constraint.termMetas, NNFFormula.termMetas,
                  NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hm)) _
            | (rcases hk with hk | ⟨_, hk⟩ <;> cases hk)
      | _ => rcases hk with hk | ⟨_, hk⟩ <;> cases hk
  | frPremise u t => exact h.holdsB_frPremise hc (hp rfl t (by simp [Constraint.timeMetas])) htv _
  | factInState F t =>
      exact h.holdsB_factInState hc (hp rfl t (by simp [Constraint.timeMetas]))
        (hstate F t rfl) htv _
  | premiseAt F t => exact h.holdsB_premiseAt hc (hp rfl t (by simp [Constraint.timeMetas])) htv _
  | termCondition cond => exact h.holdsB_termCondition hc htv _ _
  | ruleAt R t => exact absurd rfl (hrule R t)
  | conclusionAt F t =>
      exact h.holdsB_conclusionAt hc (hp rfl t (by simp [Constraint.timeMetas])) htv _
  | node t n => exact h.holdsB_node hc (hp rfl t (by simp [Constraint.timeMetas])) htv _
  | edge | chain | irreducible | irreducibleAC => rcases hk with hk | ⟨_, hk⟩ <;> cases hk

/-- **A fact a solved leaf places in the state at a class without a node is in the state of the
built trace at its time point**: a time point places such a class only where the state has its
facts (`SolvedForm.Group.placedB`, `SolvedForm.SolvedBuilt.holdsB_factInState_stepless`), and
the slot has one (`BuiltFromSolved.placed`). -/
theorem BuiltFromSolved.states {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) {F : GFactPattern Sig}
    {s : TimeMetaId} (hc : Constraint.factInState F s ∈ l.ctx)
    (hnone : ∀ t n, Constraint.node t n ∈ l.ctx →
      classRep (slotClasses l.ctx) t.val ≠ classRep (slotClasses l.ctx) s.val) :
    (Constraint.factInState F s).holdsB registry w rz.tv rz.iv rz.π = true := by
  have hpl := hB.placed _ hc rfl s (by simp [Constraint.timeMetas])
  obtain ⟨cert, gs, st, h, rfl, rfl⟩ := hB.solvedBuilt hT
  exact h.holdsB_factInState_stepless hc (Built.realization_iv st l.ctx _ hpl) hnone
    (fun m hm => Built.realization_tv st l.ctx _ (List.mem_flatMap.mpr ⟨_, hc, by
      simpa [Constraint.termMetas] using hm⟩)) _

/-- **An edge of a solved leaf joins two facts of one value on the built trace**, where the
slots of the leaf's nodes have time points: conclusion `k` of the step at its source's time point
is premise `l` of the step at its target's (`SolvedForm.SolvedBuilt.edge_facts`, from the
invariant of reached contexts, `Reached.edgesUnified`). -/
theorem BuiltFromSolved.edge_facts {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hplaced : ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ rz.times.map Prod.fst)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) :
    (stepB registry w (rz.iv s) fun r ρ => stepB registry w (rz.iv t) fun r' ρ' =>
      match (conclusionsOf registry.theory r ρ)[k]?, (premisesOf registry.theory r' ρ')[i]? with
      | some f, some g => decide (f = g)
      | _, _ => false) = true := by
  have hu := hB.1.invariant.edgesUnified
  obtain ⟨n, n', -, -, hn, hn', -⟩ := hu s k t i he
  obtain ⟨cert, gs, st, h, rfl, rfl⟩ := hB.solvedBuilt hT
  have hp : ∀ u m, Constraint.node u m ∈ l.ctx → (classRep (slotClasses l.ctx) u.val,
      (st.realization registry l.ctx (valuation registry (readCtx l.ctx))).iv u) ∈ st.points :=
    fun u m hm => Built.realization_iv st l.ctx _
      (hplaced _ hm rfl u (by simp [Constraint.timeMetas]))
  exact h.edge_facts hu he (hp s n hn) (hp t n' hn')

/-- **The slots of an edge of a solved leaf have time points**: they have nodes (the invariant,
`Reached.edgesUnified`), whose slots the construction places (`BuiltFromSolved.placed`). -/
theorem BuiltFromSolved.edge_placed {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) :
    s ∈ rz.times.map Prod.fst ∧ t ∈ rz.times.map Prod.fst := by
  obtain ⟨n, n', -, -, hn, hn', -⟩ := hB.1.invariant.edgesUnified s k t i he
  exact ⟨hB.placed _ hn rfl s (by simp [Constraint.timeMetas]),
    hB.placed _ hn' rfl t (by simp [Constraint.timeMetas])⟩

/-- An edge of a context with a node is followed in its expansion by the ordering it implies. -/
theorem ltIdx_mem_expand_of_edge {ctx : Ctx Sig} {s t : TimeMetaId} {k i : Nat}
    (he : Constraint.edge s k t i ∈ ctx) {u : TimeMetaId} {n : Checker.Node Sig}
    (hn : Constraint.node u n ∈ ctx) : Constraint.ltIdx s t ∈ ctx.expand := by
  unfold Ctx.expand
  have hany : ctx.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, hn, rfl⟩
  simp only [hany, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨_, he, by simp [Constraint.expandOne]⟩

/-- **An edge of a solved leaf goes forward on the built trace**: the time point of its source is
before its target's.  The leaf's expansion orders the two slots (`ltIdx_mem_expand_of_edge`), so
the class of the source is one the context orders before the target's (`SolvedForm.Group.before`),
and the construction records a time point only where it keeps those orderings with the time points
recorded so far (`SolvedForm.orderedB`), an invariant of its state
(`SolvedForm.Built.Sound.ordered`); both slots have time points (`BuiltFromSolved.edge_placed`). -/
theorem BuiltFromSolved.edge_lt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) : rz.iv s < rz.iv t := by
  obtain ⟨hps, hpt⟩ := hB.edge_placed he
  obtain ⟨n, -, -, -, hn, -⟩ := hB.1.invariant.edgesUnified s k t i he
  obtain ⟨cert, gs, st, h, rfl, rfl⟩ := hB.solvedBuilt hT
  have hs := Built.realization_iv st l.ctx _ hps
  have ht := Built.realization_iv st l.ctx _ hpt
  rw [← slotClasses_readCtx] at hs ht
  have hlt : Constraint.ltIdx s t ∈ readCtx l.ctx := ltIdx_mem_expand_of_edge he hn
  obtain ⟨nodes, -, rfl⟩ := groups_eq h.groups
  have hr : classRep (slotClasses (readCtx l.ctx)) t.val ∈
      classReps (readCtx l.ctx) (slotClasses (readCtx l.ctx)) := by
    unfold classReps
    rw [List.mem_mergeSort, List.mem_eraseDups]
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hlt, by
      simp [Constraint.ltIdx, constraintSlots]⟩)
  refine h.sound.ordered _ hs _ ht _ (List.mem_map_of_mem hr) rfl ?_
  exact List.mem_filterMap.mpr ⟨_, hlt, by simp [Constraint.ltIdx]⟩

/-- **The classes the construction lays out are those of the context it reads** (`groups`), in
the order of their least slots. -/
theorem groups_reps {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    {tv : Sig.TermValuation} {gs : List (Group Sig)} (h : groups registry ctx cert tv = .ok gs) :
    gs.map (·.rep) = classReps ctx (slotClasses ctx) := by
  obtain ⟨nodes, -, rfl⟩ := groups_eq h
  rw [List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

/-- **The layout lays out the class of each ordering's earlier slot before its later one's**, on
a leaf the search reaches and leaves open: the leaf has no cycle of orderings, which `cyclicOrder`
would close, so the depth-first order of the classes of its expansion follows every ordering of
the expansion (`SolvedForm.layoutOrder_follows`, in `LayoutSound.lean`).  The construction
prefers to assemble the classes it groups (`groups_reps`) in the depth-first order of these
orderings and of those its source cases' derivations rely on (`SolvedForm.derivationEdges`),
which is this order where the derivations add none. -/
theorem OpenReachable.layoutOrder_lt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry refs D ctx₀ l) {a b : TimeMetaId}
    (hab : Constraint.ltIdx a b ∈ readCtx l.ctx) :
    (layoutOrder (classReps (readCtx l.ctx) (slotClasses (readCtx l.ctx)))
        (classEdges (readCtx l.ctx))).idxOf (classRep (slotClasses (readCtx l.ctx)) a.val) <
      (layoutOrder (classReps (readCtx l.ctx) (slotClasses (readCtx l.ctx)))
        (classEdges (readCtx l.ctx))).idxOf (classRep (slotClasses (readCtx l.ctx)) b.val) := by
  have hc : cyclicOrder (readCtx l.ctx) = false := by
    have h := ho.isOpen
    simp only [searchCloses, Bool.or_eq_false_iff] at h
    revert h
    simp only [leafCloses]
    cases cyclicOrder (readCtx l.ctx) <;> simp
  refine layoutOrder_follows hc ?_
  unfold classEdges classOrderings
  exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hab, rfl⟩)

/-- **The layout lays out the class of an edge's source before its target's**, on a leaf the
search reaches and leaves open: the leaf's expansion orders the two slots of an edge, whose source
is a node (`Reached.edgesUnified`, `ltIdx_mem_expand_of_edge`), and the layout follows every
ordering (`OpenReachable.layoutOrder_lt`). -/
theorem OpenReachable.layoutOrder_edge {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry refs D ctx₀ l)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat} (he : Constraint.edge s k t i ∈ l.ctx) :
    (layoutOrder (classReps (readCtx l.ctx) (slotClasses (readCtx l.ctx)))
        (classEdges (readCtx l.ctx))).idxOf (classRep (slotClasses (readCtx l.ctx)) s.val) <
      (layoutOrder (classReps (readCtx l.ctx) (slotClasses (readCtx l.ctx)))
        (classEdges (readCtx l.ctx))).idxOf (classRep (slotClasses (readCtx l.ctx)) t.val) := by
  obtain ⟨n, -, -, -, hn, -⟩ := ho.invariant.edgesUnified s k t i he
  exact ho.layoutOrder_lt (ltIdx_mem_expand_of_edge he hn)

/-- **The realization's providers are a provider assignment of the built trace**
(`providersB`), **and name the provider of every edge of the leaf**, where the slots of the
leaf's nodes have time points and some provider assignment names the providers of the leaf's
edges at them: the construction takes the leaf's edges for the premises they go into, each a
premise of the trace (`BuiltFromSolved.edge_facts`), and chooses greedily for the other premises,
which succeeds where an assignment names the edges' providers (`SolvedForm.providersD_sound`). -/
theorem BuiltFromSolved.providers {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hplaced : ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ rz.times.map Prod.fst)
    (hedge : ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k)) :
    Core.providersB (traceOfD registry w) rz.π = true ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → rz.π (rz.iv t) i = some (rz.iv s, k) := by
  obtain ⟨π₀, hπ₀, hfix⟩ := hedge
  obtain ⟨cert, gs, st, -, hw, hrz⟩ := hB.solvedBuilt hT
  -- the realization's providers are the greedy choice, from the leaf's edges at their time points
  have hπ : rz.π = SolvedForm.lookup (providersD registry w (l.ctx.filterMap fun c => match c with
      | .edge src k tgt i =>
          match (rz.times.find? (·.1 == src)).map (·.2),
              (rz.times.find? (·.1 == tgt)).map (·.2) with
          | some a, some b => some ((b, i), (a, k))
          | _, _ => none
      | _ => none)) := by
    subst hrz hw
    rfl
  -- a slot with a time point is found in the realization's list
  have hfind : ∀ u ∈ rz.times.map Prod.fst,
      (rz.times.find? (·.1 == u)).map (·.2) = some (rz.iv u) := by
    intro u hu
    cases hf : rz.times.find? (·.1 == u) with
    | none =>
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
        exact absurd (List.find?_eq_none.mp hf q hq) (by simp)
    | some p => simp [Realization.iv, hf]
  rw [hπ]
  refine (fun H => ⟨H.1, fun s k t i hc hs ht => H.2 ((rz.iv t, i), (rz.iv s, k))
    (List.mem_filterMap.mpr ⟨_, hc, by simp only [hfind s hs, hfind t ht]⟩)⟩)
    (providersD_sound hπ₀ fun e he => ?_)
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp he
  cases c with
  | edge src k tgt i =>
      simp only at hce
      cases hs : (rz.times.find? (·.1 == src)).map (·.2) with
      | none => simp [hs] at hce
      | some a =>
          cases ht : (rz.times.find? (·.1 == tgt)).map (·.2) with
          | none => simp [hs, ht] at hce
          | some b =>
              simp only [hs, ht, Option.some.injEq] at hce
              subst hce
              -- the slots have these time points
              obtain ⟨⟨src', a'⟩, hfs, rfl⟩ := Option.map_eq_some_iff.mp hs
              obtain ⟨⟨tgt', b'⟩, hft, rfl⟩ := Option.map_eq_some_iff.mp ht
              have hsrc : src' = src := by simpa using List.find?_some hfs
              have htgt : tgt' = tgt := by simpa using List.find?_some hft
              subst hsrc htgt
              have hivs : rz.iv src' = a' := by simp [Realization.iv, hfs]
              have hivt : rz.iv tgt' = b' := by simp [Realization.iv, hft]
              refine ⟨?_, ?_⟩
              · have := hfix src' k tgt' i hc
                  (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hfs, rfl⟩)
                  (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hft, rfl⟩)
                rw [hivs, hivt] at this
                exact this
              · -- the edge goes into a premise of the trace
                have hef := hB.edge_facts hT hplaced hc
                rw [hivs, hivt] at hef
                unfold stepB at hef
                cases hi₁ : (instances registry w)[a']? with
                | none => simp [hi₁] at hef
                | some p₁ =>
                    simp only [hi₁] at hef
                    cases hi₂ : (instances registry w)[b']? with
                    | none => simp [hi₂] at hef
                    | some p₂ =>
                        simp only [hi₂] at hef
                        cases hp : (premisesOf registry.theory p₂.1 p₂.2)[i]? with
                        | none =>
                            simp only [hp] at hef
                            split at hef <;> simp_all
                        | some g =>
                            refine ⟨g, ?_⟩
                            simp only [GDetailedTrace.premise?, traceOfD, GRuleRegistry.traceOf,
                              List.getElem?_map, hi₂, Option.map_some, Option.bind_some,
                              GStep.premise?, GRuleRegistry.stepOf]
                            simpa [premisesOf] using hp
  | _ => simp at hce

/-- **The realization's providers are a provider assignment of the built trace**
(`providersB`), where the slots of the leaf's nodes have time points and some provider
assignment names the providers of the leaf's edges at them (`BuiltFromSolved.providers`). -/
theorem BuiltFromSolved.providersB {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hplaced : ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ rz.times.map Prod.fst)
    (hedge : ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k)) :
    Core.providersB (traceOfD registry w) rz.π = true :=
  (hB.providers hT hplaced hedge).1

/-- **The realization check finds a formula of the leaf true where it holds on the built
trace**: the evaluators decide every formula of a leaf the search reaches, on a model and a seed
of the scope (`Reached.decided`), the witness evaluator a formula whose quantifiers have its
guards (`TraceEval.evalG_of_evalT`), and the constraint evaluator a statement that no step lies
between two slots by its shape (`Witness.formulaB_of_evalT`). -/
theorem BuiltFromSolved.formulas {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (S : AnyCriteriaScope registry refs D ctx₀)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) {ψ : NNFFormula Sig}
    (hψ : Constraint.formula ψ ∈ l.ctx)
    (hhold : ψ.evalT registry.theory (traceOfD registry w) rz.tv rz.iv) :
    (Constraint.formula ψ).holdsB registry w rz.tv rz.iv rz.π = true := by
  have hd := (hB.1.reachable.reached (SearchNamesUnprimed.of_scope S)
   ).decided S _ hψ
  simp only [Constraint.decOK, Bool.or_eq_true] at hd
  show formulaB registry.theory (labelsD registry w) rz.tv rz.iv ψ = true
  rw [← labelsOf_traceOfD]
  exact formulaB_of_evalT hd hhold

/-- **An equation of a solved leaf holds on the built trace** under the realization: the solved
check finds its sides equal after the definitions, or as open terms (the condition on equations
and sorts), and the construction's valuation, which the realization records, gives them one
value (`SolvedForm.eval_eq_of_equated`). -/
theorem BuiltFromSolved.holdsB_equation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) {a b : Sig.GTermPattern}
    (hc : Constraint.formula (.atom true (.mEq a b)) ∈ l.ctx) :
    (Constraint.formula (.atom true (.mEq a b))).holdsB registry w rz.tv rz.iv rz.π = true := by
  obtain ⟨cert, gs, s, h, rfl, rfl⟩ := hB.solvedBuilt hT
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have hn := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hc rfl)
  have heq : equated registry (leafView registry l.ctx cert).defs
      ((leafView registry l.ctx cert).defs.length + 1) a b = true := by
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    simp [hne] at hn
  have hnd := h.noDestructor _ hc
  simp only [Constraint.constructorOnly, NNFFormula.constructorOnly, FormulaAtom.toTrace,
    TraceFormula.constructorOnly, Bool.and_eq_true] at hnd
  have hv : a.eval (valuation registry (readCtx l.ctx)) =
      b.eval (valuation registry (readCtx l.ctx)) :=
    eval_eq_of_equated (read := readCtx l.ctx) hT h.noDestructor.expand hnd.1 hnd.2 heq
  have htv : ∀ m ∈ a.metas ++ b.metas,
      (s.realization registry l.ctx (valuation registry (readCtx l.ctx))).tv m =
        valuation registry (readCtx l.ctx) m := fun m hm =>
    Built.realization_tv s l.ctx _ (List.mem_flatMap.mpr ⟨_, hc, by
      simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm⟩)
  have ha := GTermPattern.eval_congr a fun m hm => htv m (List.mem_append_left _ hm)
  have hb := GTermPattern.eval_congr b fun m hm => htv m (List.mem_append_right _ hm)
  simp only [Constraint.holdsB, formulaB, adjacentSlots?, TraceEval.evalG, TraceEval.atomB,
    ↓reduceIte, ha, hb]
  rw [hv]
  simp

/-- **A leaf the search leaves open has no negated ordering its orderings refute**: the closer
`orderClash`, which the search's leaf test runs (`leafCloses`), does not close it. -/
theorem OpenReachable.orderClash_eq_false {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry refs D ctx₀ l) :
    orderClash (readCtx l.ctx) = false := by
  have h := ho.isOpen
  cases hc : orderClash (readCtx l.ctx)
  · rfl
  · simp [searchCloses, leafCloses, hc] at h

/-- **A leaf the search leaves open has no action and negated action of one value**, as the
closer `openContra`, which the search's leaf test runs (`leafCloses`), compares them: it does not
close the leaf. -/
theorem OpenReachable.openContra_eq_false {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry refs D ctx₀ l) :
    openContra registry (readCtx l.ctx) = false := by
  have h := ho.isOpen
  cases hc : openContra registry (readCtx l.ctx)
  · rfl
  · simp [searchCloses, leafCloses, hc] at h

/-- **The formulas of a solved leaf hold on the built trace** under the realization, where the
seeded lemmas the leaf has do, and where the saturation reads a match of each of its guarded
universals at every value of the binders at which the guards hold (`SolvedForm.MatchRead`;
`SolvedForm.SolvedBuilt.evalT_formulas`, `SolvedForm.SolvedBuilt.evalT_universal`; its statements
that no step lies between two slots hold, `SolvedForm.SolvedBuilt.adjacent`): the universals of
the leaf are guarded, or such statements (the invariant, `Reached.guardedUniversals`), and the
leaf passes the check's conditions on formulas and on the layout
(`SolvedForm.formulas_of_leafFailure`), the search does not close it by `orderClash` or
`openContra` (`OpenReachable.orderClash_eq_false`, `OpenReachable.openContra_eq_false`), its
nodes' actions are observed at their slots (the invariant, `Reached.actionsUnified`), every slot
of its constraints that needs a time point has one (`BuiltFromSolved.timed`), no name of the
rules has a prime (`ModelScope.names`), nor one of the leaf (the invariant,
`Reached.namesUnprimed`), and every rule that logs a `KU` or a `K` logs nothing else
(`ModelScope.actionsAlone`). -/
theorem BuiltFromSolved.evalT_formulas {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hnames : registry.unprimedNamesB = true) (halone : registry.attackerActionsAloneB = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx l.ctx →
      ψ.evalT registry.theory (traceOfD registry w) rz.tv rz.iv)
    (hmatch : ∀ ψ g, Constraint.formula ψ ∈ readCtx l.ctx → lemmas.contains ψ = false →
      guardedOf ψ = some g → ∀ v w', GuardsHoldAt registry.theory (traceOfD registry w) g rz.tv
        rz.iv v w' → MatchRead registry (readCtx l.ctx) ψ g rz.tv rz.iv v w') :
    ∀ ψ, Constraint.formula ψ ∈ readCtx l.ctx →
      ψ.evalT registry.theory (traceOfD registry w) rz.tv rz.iv := by
  have htimed := hB.timed
  have hclash := hB.1.orderClash_eq_false
  have hopen := hB.1.openContra_eq_false
  have hu := hB.1.invariant.actionsUnified
  have hnx := hB.1.invariant.namesUnprimed.expand.unprimedNamesB
  have hguard := hB.1.invariant.guardedUniversals
  obtain ⟨hform, hlay⟩ := formulas_of_leafFailure hB.2.1
  obtain ⟨cert, gs, s, h, rfl, rfl⟩ := hB.solvedBuilt hT
  exact h.evalT_formulas hform hlay hclash hopen hu htimed hnames hnx halone hlem h.adjacent
    fun ψ hψ hl hun ha ih =>
      h.evalT_universal hform htimed hguard hlem h.adjacent hmatch hψ hl hun ha ih

/-- **The trace built from a solved leaf is a valid trace of the model**: it replays and generates
each fresh name once (`SolvedForm.sound_of_buildRealized`).  So a lemma that holds on every valid
trace holds on it (`LemmasHold`). -/
theorem BuiltFromSolved.validTrace {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    registry.ValidTrace (traceOfD registry w) := by
  obtain ⟨_, s, hs, hw⟩ := sound_of_buildRealized hB.2.2
  have hreplay : (replayD registry w).isSome = true := by rw [hw, hs.replays]; rfl
  have hfresh : freshUniqueB (labelsD registry w) = true := hw ▸ hs.freshUnique
  exact ⟨traces_of_replayD hreplay,
    freshUnique_of_freshUniqueB (by rw [labelsOf_traceOfD]; exact hfresh)⟩

/-- **The seeded lemmas hold on every valid trace of the model**: the precondition the statements
take for the lemmas `certify` seeds into the context it searches from, which the solved check
exempts (`SolvedForm.firstFailure`).  It holds where no lemma is reused (`LemmasHold.nil`), and for
the lemmas seeded from reused lemmas with their certificates (`LemmasHold.of_reused`). -/
def LemmasHold (registry : GRuleRegistry Sig) (lemmas : List (NNFFormula Sig)) : Prop :=
  ∀ ψ ∈ lemmas, ∀ dt, registry.ValidTrace dt → ∀ tv iv, ψ.evalT registry.theory dt tv iv

/-- No lemma is reused. -/
theorem LemmasHold.nil (registry : GRuleRegistry Sig) : LemmasHold registry [] :=
  fun _ h => nomatch h

/-- **The gaps between a solved leaf and a trace that realizes it**, for the search from `ctx₀` with
the seeded lemmas `lemmas`.  Each field is a check of the trace the construction builds from a
solved leaf, on that trace.  The construction keeps three of the five checks
`Builtin.realized_of_realizesB` composes by design, from any leaf: the trace replays, generates each
fresh name once and meets the built-in criteria (`SolvedForm.sound_of_buildRealized`).  The
realization's providers are a provider assignment, and name the provider of every edge of the
leaf, where some assignment names the leaf's edges' providers (`BuiltFromSolved.providers`).
Every slot of the leaf's constraints that needs a time point has one (`BuiltFromSolved.timed`:
its steps, facts, observed actions, orderings, negated time equalities, edges and chains; the
construction fails where it places a class nowhere, `SolvedForm.constructPlaced`), and there the
realization at the leaf's steps, observed actions and sort conditions is proved
(`BuiltFromSolved.holdsB`), so is that an edge's two facts are one
(`BuiltFromSolved.edge_facts`), and that the realization check finds a formula of the leaf true
where it holds (`BuiltFromSolved.formulas`), and that the facts in a state at a class without a
node are in the state there (`BuiltFromSolved.states`: the construction places such a class only
where they are), and that an edge goes forward (`BuiltFromSolved.edge_lt`: the construction
records a time point only where it keeps the context's orderings), and that the leaf's formulas
hold where its seeded lemmas do and the saturation reads a match of each guarded universal at the
values at which its guards hold (`BuiltFromSolved.evalT_formulas`), and the seeded lemmas hold
where the statements' precondition says they hold on every valid trace (`LemmasHold`): the built
trace is one (`BuiltFromSolved.validTrace`); the saturation reads those matches where what is
left of them holds (`BuiltFromSolved.matchRead`).  So what is left of it is that the leaf's edges
name an assignment's providers (`edgeProviders`), what is left of the saturation's reading of
those matches (`guardsMatched`), and the chains that were neither ended nor unfolded
(`chainsWaiting`: one
that has ended holds with its edge, `BuiltFromSolved.holdsB_chain_of_edge`, and one that was
unfolded along the unfoldings, `BuiltFromSolved.holdsB_chain`).  Each is a gap, to be proved and
removed. -/
structure ConstructionGaps (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) : Prop where
  /-- TODO (completeness gap): **the leaf's edges name the providers of a provider assignment of
  the built trace**, at the time points the realization gives their slots: some provider
  assignment `π₀` of the trace (`Providers`) gives premise `i` of the step at an edge's target
  conclusion `k` of the step at its source.  The construction takes the leaf's edges for the
  premises they go into and chooses greedily for the others (`SolvedForm.providersD`), which
  succeeds wherever an assignment names the edges' providers (proved:
  `SolvedForm.providersD_sound`, so the realization's providers are a provider assignment that
  names every edge's provider, `BuiltFromSolved.providers`), and need not otherwise: an edge
  into a later premise may take the only linear conclusion an earlier premise has, whatever the
  replay consumed, and two edges into one premise name one provider only where their sources
  are one.  What is left is that the replay consumes along the leaf's edges: they go forward
  between facts that are one (both proved, `BuiltFromSolved.edge_lt`,
  `BuiltFromSolved.edge_facts`), a linear conclusion into one premise, and the other premises
  keep providers.  No model is known where it fails.  Discharged by a proof that the replay
  follows the leaf's edges. -/
  edgeProviders : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k)
  /-- TODO (completeness gap): **what is left of the saturation's reading of a match of a guarded
  universal of the leaf, at every value of its binders at which its guards hold on the built
  trace** (`SolvedForm.GuardsLeft`), the universals that are no seeded lemma, where the
  construction's names for the variables the leaf leaves open are faithful
  (`SolvedForm.OpenNamesFaithful`), as they are at every leaf the search reaches (proved: no name
  of such a leaf has a prime, `Reached.namesUnprimed`, nor one of the rules, `ModelScope.names`,
  so `SolvedForm.openNamesFaithful_of_unprimedNamesB` applies), and where the seeded lemmas hold
  on every valid trace (`LemmasHold`, the precondition of the statements).
  A match the saturation reads (`MatchRead`) is a run of the guards' matcher through the leaf's
  observations, after its definitions too, extended to the equation guards, whose instance binds
  no destructor and has every guard refuted, at bindings with the binders' values.  The universal
  then holds (proved, `SolvedForm.SolvedBuilt.evalT_universal`): the solved check finds the saturation proposing nothing (`saturationMove?`), so the instance at
  the match is not useful (`SolvedForm.usefulInstance_eq_false`), and the leaf has its residual,
  whose disjuncts are instances of the universal's body, or one of the residual's disjuncts holds
  in the leaf (`validIn`, `SolvedForm.validIn_evalT`); at values at which a guard is false, its
  negation, a disjunct of the body, holds.  The check reads the seeded lemmas, as the search does,
  as formulas the leaf has (`saturationMove?`, whose `exempt` it gives them): where the leaf has
  the residual, or the disjunct that holds, only as a seeded lemma, it holds on the built trace, a
  valid trace (`BuiltFromSolved.validTrace`), since the seeded lemmas hold on every valid trace,
  which the field takes (`LemmasHold`).  The saturation matches a guard after the context's
  definitions: it binds a free variable of a guard to what they resolve it to (`resolveN`), as
  the observations are matched after them (`reuseObs`).  Before it did, the universals failed in
  the scope (`SolvedUniversal` in `Tamalean/Test/Search/SolvedFormulas.lean`): with the rules
  `P: [ ] --[ Pa('c') ]-> [ S('c') ]` and `Q: [ S(n) ] --[ E(n) ]-> [ ]`, the search on
  `All n #i #j #a #b. E(n) @ #i & E(n) @ #j & Pa(n) @ #a & Pa(n) @ #b ==> #a = #b | (Ex #p.
  Pa(n) @ #p & not(#p = #a) & not(#p = #b))` reached a solved leaf with five steps of `P` and
  the universal `∀#4. ¬Pa(?0) @ #4 ∨ #4 = #2 ∨ #4 = #3`, where `?0 = 'c'`, which the built trace
  falsified at the three steps of `P` chased for `S`.  They also failed in the scope through the
  construction's names, before they had primes: with the rule
  `Pub: [ ] --[ Got($x), Cs('A', …, 'Z', 'A1', 'P0') ]-> [ ]`, the search on the false lemma
  `All x #i. Got(x) @ #i ==> Ex #j. Got('P0') @ #j` reaches a solved leaf with the observation
  `Got(?0)` and the universal `∀#1. ¬Got('P0') @ #1`, which the guard does not match, since `?0`
  has no definition.  The construction gave `?0` the name `P0`, which the rules mention, and the
  built trace falsified the universal.  It now gives `?0` the name `A'`
  (`SolvedForm.publicName`: no quoted name of Tamarin has a prime), and `certify` reports the
  attack (`SolvedUniversalNames` in `Tamalean/Test/Search/SolvedFormulas.lean`).
  The match at the binders' values is proved from what is left (`BuiltFromSolved.matchRead`, from
  `SolvedForm.matchRead_of_guardsLeft`): two resolved patterns of the leaf with one value under the
  construction's faithful names are one (`SolvedForm.eq_of_eval_openNames`), and the syntactic
  matcher finds the
  bindings, through the action guards (`SolvedForm.realRun_of_observed`) and then the equation
  guards, whatever their order (`SolvedForm.mem_matchEqGuards_of_guardedOf`): the matcher reads
  them in passes (`matchEqGuards`), each pass reading the guards one side of which has its
  binders bound, and the equation guards of a universal `guardedOf` reads as guarded bind its
  binders from the binders of its action guards, in some order
  (`SolvedForm.eqsBind_of_guardedOf`); every binder is in a guard
  (`SolvedForm.binders_of_guardedOf`).  While the matcher read the equation guards
  in one pass, in order, this failed in the scope (`SolvedGuardOrder` in
  `Tamalean/Test/Search/SolvedFormulas.lean`): with the rules `P: [ ] --[ A('d'), B('c') ]-> [ ]`
  and `Q: [ ] --[ C('e') ]-> [ ]`, the true lemma `All a #i. A(a) @ #i ==> Ex x y z #j. B(x) @ #j
  & y = z & y = x & z = x` has the universal `∀x y z #j. ¬B(x) @ #j ∨ y ≠ z ∨ y ≠ x ∨ z ≠ x` in
  its negation, whose equation `y = z` the matcher read before `y = x` and `z = x` bound its
  sides; the saturation never took the instance at `x = y = z = 'c'`, and `certify` ended at a
  solved leaf whose built trace falsified the universal.  `certify` now proves the lemma in both
  orders.  What is left (`GuardsLeft`):
  * every step of the built trace with an action that a guard can match is the step of a class
    with a node, whose actions the leaf observes at its slot (`Reached.actionsUnified`): an
    `isend` too, whose node comes with every `In` premise (`withExploit`), or answers a `K` the
    leaf observes at a slot without a step (`solveAction`); the construction adds no `isend` of
    its own, and an `fr` only for a fresh name of the attacker's own, whose `Fresh` no guard of
    the scope reads; so the leaf observes each action guard's action at a slot of its binder's
    time point, one slot for each binder (`SolvedForm.GuardsObservedAt`).  `Built.Sound`
    records none of this, so the construction's invariant needs a field for it;
  * the checker refutes each guard at the instance at such a match (`SolvedForm.InstanceRead`,
    `refutedIn`).  The checker gives every instance a residual: where a binder of the universal's
    body would capture a variable of the match, it renames the binders apart first
    (`NNFFormula.substApart`).  While it rejected such an instance, the saturation skipped it, and
    seeds that the statements from a seed admit missed an attack and a proof
    (`Tamalean/Test/Search/CaptureAvoiding.lean`).  The checker refutes a time equality between
    two slots where the leaf's time equalities make them one class (`sameSlot`), as Tamarin,
    which substitutes such slots into one.  The guard holds on the built trace where its two
    slots have one time point, so what is left of it is that the construction gives the slots a
    guard compares two time points where they are two classes.  It need not: a class takes the position
    of a step that stands for it, which can be another class's (a class without a step, or one
    whose attacker step the trace has already), a class that only places facts in a state takes
    its cut, a slot without a time point has `0`, and `Built.Sound` keeps two classes apart only
    where a negated time equality of the leaf separates them (`Built.Sound.apart`).  This needs an
    invariant that the construction gives a class with a node of a protocol rule or of `isend` a
    step of its own, and that the slots a guard compares are of such classes.
  Discharged by those proofs. -/
  guardsMatched : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    OpenNamesFaithful registry (readCtx l.ctx) → LemmasHold registry lemmas →
    ∀ ψ g, Constraint.formula ψ ∈ readCtx l.ctx → lemmas.contains ψ = false →
      guardedOf ψ = some g → ∀ v w', GuardsHoldAt registry.theory (traceOfD registry w) g rz.tv
        rz.iv v w' → GuardsLeft registry (readCtx l.ctx) ψ g rz.tv rz.iv v w'
  /-- TODO (completeness gap): **the built trace realizes the leaf's chains that were neither
  ended nor unfolded** under the realization: a path of deconstruction steps from the chain's
  start to its end (`pathB`).  The others hold where the edges do (proved): a chain that has
  ended, the leaf having the edge from its start to its end
  (`BuiltFromSolved.holdsB_chain_of_edge`), and a chain that was unfolded, an edge from its
  start into a step and the chain from that step on (`BuiltFromSolved.holdsB_chain`: every chain
  starts at a step of `irecv` or of a deconstruction rule, `Reached.chainStarts`, so the edge goes
  into the `KD` premise of a deconstruction step, the one `deconKdAt?` reads, and the induction
  goes along the unfoldings).  On a solved leaf the chains left start at a message variable they
  wait at (the solved check's condition on chains, `SolvedForm.chainSettled`), which the
  construction derives by the source cases' derivations, not along the chain, and which the
  trace need not follow.  No model is known where it fails.  Discharged by a proof that the
  derivations follow such a chain, or a realization of a chain that does not read the trace's
  path. -/
  chainsWaiting : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    ∀ s k t i, Constraint.chain s k t i ∈ l.ctx → chainUnfolded l.ctx s k t i = false →
      (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv rz.π = true

/-- **The step from a trace that realizes a solved leaf to an attack**: the witness evaluator on
the lemma's negation, for the search from `ctx₀`, the seed of the negation of `φ`, with the
seeded lemmas `lemmas`.  The statements from a seed take it as a hypothesis, since they do not
relate the seed to the lemma; for the seed of a lemma it is proved (`EvaluatorGap.of_certifySeed`),
and the statement about the lemma does not take it (`certify_never_stuck`). -/
structure EvaluatorGap (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig)
    (φ : TraceFormula Sig) : Prop where
  /-- **A trace that realizes the seed satisfies the lemma's negation, as the witness evaluator
  finds** (`Witness.satisfiesB`), the last part of the witness check `certify` has the kernel run.
  The built trace realizes the leaf (the gaps of the construction), and so the seed: every case of
  a reduction keeps its context, under the same valuations (proved: `Reached.holds_seed`, so the
  built trace passes the check, `BuiltFromSolved.violates`).  The seed `ctx₀` of the statements
  from a seed is any context, so they take this as a hypothesis.  For the context `certify`
  searches from (`Seed.certifySeed`: the seed of the lemma, `Seed.seedOf φ`, with the reused
  lemmas seeded into it), it is proved where the lemma is closed and the witness evaluator decides
  its negation (`EvaluatorGap.of_certifySeed`): a trace that realizes the seed of a closed lemma
  violates it (`Seed.violates_of_seedOf`), and the evaluator finds a negation it decides true
  where it holds (`TraceEval.evalG_of_evalT`). -/
  seedNegation : ∀ dt, registry.ValidTrace dt → CtxRealized registry dt ctx₀ →
    satisfiesB registry.theory (TraceEval.labelsOf dt) φ.neg = true

/-- **An edge of a solved leaf holds on the built trace** under the realization, where some
provider assignment names the providers of the leaf's edges (`ConstructionGaps.edgeProviders`):
it goes forward (`BuiltFromSolved.edge_lt`), the realization names its provider
(`BuiltFromSolved.providers`), and its two facts are one (`BuiltFromSolved.edge_facts`). -/
theorem BuiltFromSolved.holdsB_edge {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hedge : ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k))
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.edge s k t i ∈ l.ctx) :
    (Constraint.edge s k t i).holdsB registry w rz.tv rz.iv rz.π = true := by
  have hlt := hB.edge_lt hT hc
  have hπ := (hB.providers hT hB.placed hedge).2 s k t i hc (hB.edge_placed hc).1
    (hB.edge_placed hc).2
  simp only [Constraint.holdsB, edgeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlt, hπ⟩, hB.edge_facts hT hB.placed hc⟩

/-- **A chain of a solved leaf that has ended holds on the built trace**: the leaf has the edge
from its start to its end, which holds (`BuiltFromSolved.holdsB_edge`), and a chain holds where
the end's provider is its start (`pathB`). -/
theorem BuiltFromSolved.holdsB_chain_of_edge {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hedge : ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k))
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) :
    (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv rz.π = true := by
  have h := hB.holdsB_edge hT hedge he
  simp only [Constraint.holdsB] at h ⊢
  simp only [pathB, h, Bool.true_or]

/-! ## A chain that was unfolded -/

section Paths

variable {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
  {π : Nat → Nat → Option (Nat × Nat)} {i k : Nat}

/-- A chain found walking back `n` links is found walking back `n + 1`. -/
theorem pathB_succ : ∀ (n j l : Nat), pathB registry w π i k n j l = true →
    pathB registry w π i k (n + 1) j l = true
  | 0, _, _, h => by simp [pathB] at h
  | n + 1, j, l, h => by
      rw [pathB] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      refine h.imp id fun h => ?_
      cases hp : π j l with
      | none => simp [hp] at h
      | some p =>
          obtain ⟨d, c⟩ := p
          cases c with
          | succ c => simp [hp] at h
          | zero =>
              simp only [hp, Bool.and_eq_true] at h ⊢
              refine ⟨h.1, ?_⟩
              have h2 := h.2
              cases hkd : deconKdAt? registry w d with
              | none => simp [hkd] at h2
              | some kd =>
                  simp only [hkd] at h2 ⊢
                  exact pathB_succ n d kd h2

theorem pathB_mono {n m j l : Nat} (hnm : n ≤ m) (h : pathB registry w π i k n j l = true) :
    pathB registry w π i k m j l = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact pathB_succ _ _ _ ih

/-- **`j + 1` links are enough** to find a chain that ends at a premise of the step at `j`: each
link goes to an earlier step. -/
theorem pathB_fuel : ∀ (n j l : Nat), pathB registry w π i k n j l = true →
    pathB registry w π i k (j + 1) j l = true
  | 0, _, _, h => by simp [pathB] at h
  | n + 1, j, l, h => by
      rw [pathB] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      refine h.imp id fun h => ?_
      cases hp : π j l with
      | none => simp [hp] at h
      | some p =>
          obtain ⟨d, c⟩ := p
          cases c with
          | succ c => simp [hp] at h
          | zero =>
              simp only [hp, Bool.and_eq_true] at h ⊢
              refine ⟨h.1, ?_⟩
              have hdj : d < j := by
                have := h.1
                simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at this
                exact this.1.1
              have h2 := h.2
              cases hkd : deconKdAt? registry w d with
              | none => simp [hkd] at h2
              | some kd =>
                  simp only [hkd] at h2 ⊢
                  exact pathB_mono hdj (pathB_fuel n d kd h2)

/-- **A chain through a deconstruction step**: where conclusion `k` of the step at `i` supplies
the `KD` premise of the deconstruction step at `i'` (`deconKdAt?`), a chain from that step's
conclusion is one from conclusion `k` of `i`, one link longer. -/
theorem pathB_through {i' kd : Nat} (he : edgeB registry w π i k i' kd = true)
    (hkd : deconKdAt? registry w i' = some kd) :
    ∀ (n j l : Nat), pathB registry w π i' 0 n j l = true →
      pathB registry w π i k (n + 1) j l = true
  | 0, _, _, h => by simp [pathB] at h
  | n + 1, j, l, h => by
      rw [pathB] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      right
      rcases h with h | h
      · have hπ : π j l = some (i', 0) := by
          have := h
          simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1.2
        simp only [hπ, h, hkd, Bool.true_and]
        rw [pathB]
        simp [he]
      · cases hp : π j l with
        | none => simp [hp] at h
        | some p =>
            obtain ⟨d, c⟩ := p
            cases c with
            | succ c => simp [hp] at h
            | zero =>
                simp only [hp, Bool.and_eq_true] at h ⊢
                refine ⟨h.1, ?_⟩
                have h2 := h.2
                cases hkd' : deconKdAt? registry w d with
                | none => simp [hkd'] at h2
                | some kd' =>
                    simp only [hkd'] at h2 ⊢
                    exact pathB_through he hkd n d kd' h2

end Paths

/-! ## The step a chain is unfolded into -/

/-- The first position of `L` whose element `f` takes to some value is `l`, where `f` takes one
element of `L` only to a value, the one at `l`. -/
theorem findIdx?_of_filterMap_singleton {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {c : β} {l : Nat} {a : α}, L.filterMap f = [c] → L[l]? = some a →
      (f a).isSome = true → L.findIdx? (fun x => (f x).isSome) = some l
  | [], _, _, _, _, ha, _ => by simp at ha
  | x :: L, c, l, a, hL, ha, hfa => by
      cases hfx : f x with
      | none =>
          rw [List.filterMap_cons_none hfx] at hL
          cases l with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
              subst ha
              simp [hfx] at hfa
          | succ l =>
              simp only [List.getElem?_cons_succ] at ha
              rw [List.findIdx?_cons]
              simp [hfx, findIdx?_of_filterMap_singleton hL ha hfa]
      | some y =>
          rw [List.filterMap_cons_some hfx] at hL
          simp only [List.cons.injEq] at hL
          cases l with
          | zero => simp [List.findIdx?_cons, hfx]
          | succ l =>
              simp only [List.getElem?_cons_succ] at ha
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hfa
              have := List.filterMap_eq_nil_iff.mp hL.2 a (List.mem_of_getElem? ha)
              rw [hb] at this
              cases this

/-- A fact pattern whose evaluation is a `KD` fact is a `KD` pattern. -/
theorem eq_KD_of_evalT {T : GTheory Sig} {F : GFactPattern Sig}
    {tv : Sig.TermValuation} {m : Sig.GTerm} (h : F.evalT T tv = .KD m) :
    ∃ p, F = .KD p := by
  cases F <;> simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms] at h ⊢

/-- The evaluation of a `KD` pattern is a `KD` fact. -/
theorem evalT_KD (T : GTheory Sig) (p : Sig.GTermPattern) (tv : Sig.TermValuation) :
    ∃ m, (GFactPattern.KD p).evalT T tv = .KD m := by
  simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]

/-- **The conclusions of a rule a chain starts at are `KD` patterns**: `irecv`'s, and a
deconstruction rule's one conclusion. -/
theorem ChainStartRule.conclusion_KD {lr : GLawfulProtocolRule Sig} (h : ChainStartRule lr)
    {C : GFactPattern Sig} (hC : C ∈ lr.rule.conclusions) : ∃ p, C = .KD p := by
  rcases h with rfl | h
  · simp only [AttackerRules.irecv, List.mem_singleton] at hC
    exact ⟨_, hC⟩
  · unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
    split at h
    · split at h
      · rename_i ρ c hconc _
        rw [hconc, List.mem_singleton] at hC
        exact ⟨_, hC⟩
      · cases h
    · cases h

/-- **A `KD` premise of a rule a chain starts at is the one `KD` premise of a deconstruction
rule**, the one `deconKdAt?` reads: `irecv`'s premise is an `Out`. -/
theorem ChainStartRule.kdPremise {lr : GLawfulProtocolRule Sig} (h : ChainStartRule lr)
    {l : Nat} {p : Sig.GTermPattern} (hl : lr.rule.premises[l]? = some (.KD p)) :
    lr.rule.isDeconstruction = true ∧
      lr.rule.premises.findIdx? (fun P => (DeconstructionFirst.kdArg? P).isSome) = some l := by
  rcases h with rfl | h
  · cases l <;> simp [AttackerRules.irecv] at hl
  · refine ⟨h, ?_⟩
    unfold GProtocolRule.isDeconstruction DeconstructionFirst.destruction? at h
    split at h
    · split at h
      · rename_i ρ c _ hkd
        exact findIdx?_of_filterMap_singleton hkd hl rfl
      · cases h
    · cases h

/-- **The step at `d` is a deconstruction step whose `KD` premise is `l`**, where conclusion `k`
of the step at `i` is premise `l` of the step at `d` and both steps are of rules a chain starts
at: the conclusion is a `KD` fact, so the premise is a `KD` pattern of the rule at `d`, which is
then a deconstruction rule (`ChainStartRule.kdPremise`). -/
theorem deconKdAt?_of_link {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {i k d l : Nat}
    (hi : ∀ p, (instances registry w)[i]? = some p → ChainStartRule p.1)
    (hd : ∀ p, (instances registry w)[d]? = some p → ChainStartRule p.1)
    (he : (stepB registry w i fun r ρ => stepB registry w d fun r' ρ' =>
      match (conclusionsOf registry.theory r ρ)[k]?, (premisesOf registry.theory r' ρ')[l]? with
      | some f, some g => decide (f = g)
      | _, _ => false) = true) :
    deconKdAt? registry w d = some l := by
  unfold stepB at he
  cases hpi : (instances registry w)[i]? with
  | none => simp [hpi] at he
  | some pi =>
      simp only [hpi] at he
      cases hpd : (instances registry w)[d]? with
      | none => simp [hpd] at he
      | some pd =>
          simp only [hpd] at he
          split at he
          · rename_i f g hf hg
            have hfg : f = g := of_decide_eq_true he
            subst hfg
            simp only [conclusionsOf, List.getElem?_map, Option.map_eq_some_iff] at hf
            obtain ⟨C, hC, rfl⟩ := hf
            obtain ⟨c, rfl⟩ := (hi pi hpi).conclusion_KD (List.mem_of_getElem? hC)
            obtain ⟨m, hm⟩ := evalT_KD registry.theory c pi.2
            simp only [premisesOf, List.getElem?_map, Option.map_eq_some_iff] at hg
            obtain ⟨P, hP, hPe⟩ := hg
            rw [hm] at hPe
            obtain ⟨q, rfl⟩ := eq_KD_of_evalT hPe
            obtain ⟨hdec, hidx⟩ := (hd pd hpd).kdPremise hP
            simp [deconKdAt?, hpd, hdec, hidx]
          · cases he

/-- The step a test at position `k` reads is of the rule it tests for. -/
theorem stepB_rule {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {k : Nat}
    {R : GLawfulProtocolRule Sig} {b : GLawfulProtocolRule Sig → Sig.TermValuation → Bool}
    (h : stepB registry w k (fun r ρ => decide (r = R) && b r ρ) = true) :
    ∀ p, (instances registry w)[k]? = some p → p.1 = R := by
  intro p hp
  unfold stepB at h
  rw [hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- A test at position `k` that holds reads a step of the witness. -/
theorem lt_of_stepB {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {k : Nat}
    {test : GLawfulProtocolRule Sig → Sig.TermValuation → Bool}
    (h : stepB registry w k test = true) : k < (instances registry w).length := by
  unfold stepB at h
  split at h
  · rename_i p hp
    exact (List.getElem?_eq_some_iff.mp hp).1
  · cases h

/-- **The step a chain of a solved leaf starts at is of a rule a chain starts at**, on the built
trace: the leaf records it as a node there (`ChainStarts`), and the node holds. -/
theorem BuiltFromSolved.chainStartRule {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) (hstarts : ChainStarts l.ctx)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.chain s k t i ∈ l.ctx) :
    ∀ p, (instances registry w)[rz.iv s]? = some p → ChainStartRule p.1 := by
  obtain ⟨n, hn, hr⟩ := hstarts s k t i hc
  have h := hB.holdsB hT hB.placed hn (.inl rfl) (fun _ _ => nofun) (fun _ _ => nofun)
  simp only [Constraint.holdsB] at h
  intro p hp
  rw [stepB_rule h p hp]
  exact hr

/-- **The edge of an unfolding of a chain of a solved leaf goes into the `KD` premise of a
deconstruction step**, on the built trace: the chain starts at a step of `irecv` or of a
deconstruction rule, and so does the chain from the unfolding's step (`ChainStarts`), and the
edge joins a conclusion of the first to a premise of the second
(`BuiltFromSolved.edge_facts`). -/
theorem BuiltFromSolved.deconKdAt?_of_unfolding {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) (hstarts : ChainStarts l.ctx)
    {s : TimeMetaId} {k : Nat} {d : TimeMetaId} {kd : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k d kd ∈ l.ctx) (hcs : Constraint.chain s k t i ∈ l.ctx)
    (hcd : Constraint.chain d 0 t i ∈ l.ctx) :
    deconKdAt? registry w (rz.iv d) = some kd :=
  deconKdAt?_of_link (hB.chainStartRule hT hstarts hcs) (hB.chainStartRule hT hstarts hcd)
    (hB.edge_facts hT hB.placed he)

/-- **A chain of a solved leaf that was unfolded holds on the built trace**, where some
assignment names the providers of the leaf's edges and the chains that were not unfolded hold:
the edge from its start goes forward into the `KD` premise of a deconstruction step
(`BuiltFromSolved.deconKdAt?_of_unfolding`), and the chain from that step's conclusion holds, by
induction along the unfoldings, each of which starts at a later step; a chain that has ended
holds with its edge (`BuiltFromSolved.holdsB_chain_of_edge`). -/
theorem BuiltFromSolved.holdsB_chain {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) (hstarts : ChainStarts l.ctx)
    (hedge : ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k))
    (hwaits : ∀ s k t i, Constraint.chain s k t i ∈ l.ctx → chainUnfolded l.ctx s k t i = false →
      (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv rz.π = true)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.chain s k t i ∈ l.ctx) :
    (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv rz.π = true := by
  suffices H : ∀ m s k, (instances registry w).length - rz.iv s = m →
      Constraint.chain s k t i ∈ l.ctx →
      (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv rz.π = true from H _ s k rfl hc
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s k hm hc
    cases hu : chainUnfolded l.ctx s k t i
    · exact hwaits s k t i hc hu
    · unfold chainUnfolded at hu
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hu
      rcases hu with he | ⟨c, hcm, hcp⟩
      · exact hB.holdsB_chain_of_edge hT hedge he
      · cases c with
        | edge s' k' d kd =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcp
            obtain ⟨⟨hs, hk⟩, hcd⟩ := hcp
            subst hs hk
            have hlt := hB.edge_lt hT hcm
            have hedgeB := hB.holdsB_edge hT hedge hcm
            have hkd := hB.deconKdAt?_of_unfolding hT hstarts hcm hc hcd
            have hlen : rz.iv s' < (instances registry w).length := by
              have := hedgeB
              simp only [Constraint.holdsB, edgeB, Bool.and_eq_true] at this
              exact lt_of_stepB this.2
            have htail := ih _ (by omega) d 0 rfl hcd
            simp only [Constraint.holdsB] at htail hedgeB ⊢
            exact pathB_fuel _ _ _ (pathB_through hedgeB hkd _ _ _ htail)
        | _ => simp at hcp

/-- **The saturation reads a match of a guarded universal of a solved leaf at every value of its
binders at which its guards hold on the built trace** (`MatchRead`), where what is left of it holds
(`GuardsLeft`, what `ConstructionGaps.guardsMatched` asks): the leaf applies no destructor
(`Invariant`), the construction's names are faithful, and the
realization gives each variable of the leaf the construction's value
(`SolvedForm.matchRead_of_guardsLeft`). -/
theorem BuiltFromSolved.matchRead {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hT : registry.theory.constructorStructural = true)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hfaith : OpenNamesFaithful registry (readCtx l.ctx)) {ψ : NNFFormula Sig} {g : Guarded Sig}
    (hψ : Constraint.formula ψ ∈ readCtx l.ctx) (hg : guardedOf ψ = some g)
    {v : TermMetaId → Sig.GTerm} {w' : TimeMetaId → Nat}
    (hG : GuardsHoldAt registry.theory (traceOfD registry w) g rz.tv rz.iv v w')
    (hleft : GuardsLeft registry (readCtx l.ctx) ψ g rz.tv rz.iv v w') :
    MatchRead registry (readCtx l.ctx) ψ g rz.tv rz.iv v w' := by
  have hinv := hB.1.invariant
  obtain ⟨cert, gs, s, -, rfl, rfl⟩ := hB.solvedBuilt hT
  exact matchRead_of_guardsLeft hT hinv.noDestructor hinv.wellFormed hfaith
    (fun m hm => Built.realization_tv s l.ctx _ hm) hψ hg hG hleft

/-- **The trace built from a solved leaf realizes the leaf** under the realization the
construction records (`Witness.realizesB`): its steps, observed actions, facts in a state and
sort conditions are proved (`BuiltFromSolved.holdsB`, `BuiltFromSolved.states`), so are its
edges, and the chains that have ended or were unfolded, where some assignment names the edges'
providers (`BuiltFromSolved.holdsB_edge`, `BuiltFromSolved.holdsB_chain`), and that its formulas
are found true where they hold (`BuiltFromSolved.formulas`); the rest are the gaps of the
construction (`ConstructionGaps`), the seeded lemmas hold on the built trace, a valid trace
(`LemmasHold`, `BuiltFromSolved.validTrace`), and the leaf has no loose step and no normal-form
condition (`Invariant`).  On a model and a seed of the scope, whatever the
criteria. -/
theorem BuiltFromSolved.realizesB {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (S : AnyCriteriaScope registry refs D ctx₀)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    realizesB registry w rz.tv rz.iv rz.π l.ctx = true := by
  have hT := S.model.theory.1
  have hv := S.model.theory.2.1
  have hinv := hB.1.invariant
  have hfaith : OpenNamesFaithful registry (readCtx l.ctx) :=
    openNamesFaithful_of_unprimedNamesB S.model.names hinv.namesUnprimed.expand.unprimedNamesB
  exact List.all_eq_true.mpr fun c hc => by
    cases c with
    | formula ψ =>
        exact hB.formulas S hc (hB.evalT_formulas hT S.model.names S.model.actionsAlone
          (fun ψ hψ _ => hlem ψ hψ _ hB.validTrace rz.tv rz.iv)
          (fun ψ g hψ hl hg v w' hG => hB.matchRead hT hfaith hψ hg hG
            (cons.guardsMatched l w rz hB hfaith hlem ψ g hψ hl hg v w' hG)) ψ
          (Ctx.mem_expand_of_mem hc rfl))
    | edge s k t i => exact hB.holdsB_edge hT (cons.edgeProviders l w rz hB) hc
    | chain s k t i =>
        exact hB.holdsB_chain hT hinv.chainStarts (cons.edgeProviders l w rz hB)
          (cons.chainsWaiting l w rz hB) hc
    | irreducible p => exact absurd hc (hinv.noNormalForm hv p).1
    | irreducibleAC p => exact absurd hc (hinv.noNormalForm hv p).2
    | ruleAt R t => exact absurd hc (hinv.noRule.not_mem R t)
    | factInState F s =>
        by_cases hstep : ∃ t n, Constraint.node t n ∈ l.ctx ∧
            classRep (slotClasses l.ctx) t.val = classRep (slotClasses l.ctx) s.val
        · exact hB.holdsB hT hB.placed hc (.inl rfl) (fun _ _ => nofun)
            fun _ _ h => by cases h; exact hstep
        · exact hB.states S.model.theory.1 hc fun t n hn hrep => hstep ⟨t, n, hn, hrep⟩
    | termCondition cond =>
        exact hB.holdsB hT hB.placed hc (.inr ⟨cond, rfl⟩) (fun _ _ => nofun)
          (fun _ _ => nofun)
    | _ =>
        exact hB.holdsB hT hB.placed hc (.inl rfl) (fun _ _ => nofun)
          (fun _ _ => nofun)

/-- **The built trace satisfies the lemma's negation, as the witness evaluator finds**, where a
trace that realizes the seed does (`EvaluatorGap.seedNegation`): the built trace realizes the
leaf under the realization's valuations and providers (`BuiltFromSolved.realizesB`,
`BuiltFromSolved.providersB`, from the gaps of the construction), so it realizes the seed
(`Reached.holds_seed`), and it is a valid trace (`SolvedForm.sound_of_buildRealized`). -/
theorem BuiltFromSolved.violates {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig} {l : OpenLeaf Sig}
    {w : List (StepD Sig)} {rz : Realization Sig} (S : AnyCriteriaScope registry refs D ctx₀)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    satisfiesB registry.theory (labelsD registry w) φ.neg = true := by
  obtain ⟨_, s, hs, hw⟩ := sound_of_buildRealized hB.2.2
  have hreplay : (replayD registry w).isSome = true := by rw [hw, hs.replays]; rfl
  have hfresh : freshUniqueB (labelsD registry w) = true := hw ▸ hs.freshUnique
  have hπ := hB.providersB S.model.theory.1 hB.placed (cons.edgeProviders l w rz hB)
  have hreal := hB.realizesB S cons hlem
  have hseed := (hB.1.reachable.reached (SearchNamesUnprimed.of_scope S)
   ).holds_seed_of_scope S
    (fun c hc => Constraint.holds_of_holdsB (List.all_eq_true.mp hreal c hc))
  rw [← labelsOf_traceOfD]
  exact eval.seedNegation _
    ⟨traces_of_replayD hreplay,
      freshUnique_of_freshUniqueB (by rw [labelsOf_traceOfD]; exact hfresh)⟩
    ⟨rz.tv, rz.iv, rz.π, providers_of_providersB hπ, hseed⟩

/-- **A solved leaf yields an attack, whatever the criteria.**  At a leaf the search reaches
from `ctx₀`, the seed of the negation of the lemma `φ`, and leaves open, and that passes the
solved check, the construction builds a trace and its realization (`SolvedForm.build`,
`buildRealized`); the trace passes the witness check against `φ`'s negation, the Boolean the
kernel evaluates before `certify` reports an attack over criteria `Witness.nonRedundantB` does
not decide (`Wanted.accepts`); and it is a valid trace that realizes the leaf.  So the lemma is
false over every trace (`Witness.not_holds_of_check`), and, where the bridge applies, over the
traces any criteria keep (`SearchReachable.not_holds_of_solved_anyCriteria`).

The general form: the scope asks nothing of the criteria the search runs with
(`AnyCriteriaScope`), so it is the statement for models whose criteria
`Witness.nonRedundantB` does not decide (normal deduction and normal construction for
Diffie–Hellman and xor, commutative deconstruction, union elements for multiset), once their
carriers are in the scope.  Where the criteria are the built-in ones (`Scope`), the strong form,
`SearchReachable.attack_of_solved`, also gives that they keep the trace.  Proved from the
scope over any criteria and the gaps of the construction (`ConstructionGaps`) and of the
evaluator (`EvaluatorGap`), as the strong form. -/
theorem SearchReachable.attack_of_solved_anyCriteria {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    (S : AnyCriteriaScope registry refs D ctx₀)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false)
    (hsolved : leafFailure registry refs D lemmas l = .ok none) :
    ∃ w rz, build registry refs D l = .ok w ∧ buildRealized registry refs D l = .ok (w, rz) ∧
      check registry φ.neg w = true ∧
      ∃ dt, registry.ValidTrace dt ∧ CtxRealized registry dt l.ctx := by
  obtain ⟨w, rz, hb, hbr⟩ := built_of_leafFailure hsolved
  have hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz :=
    ⟨OpenReachable.of_search S hl hopen, hsolved, hbr⟩
  obtain ⟨_, s, hs, hw⟩ := sound_of_buildRealized hbr
  have hreplay : (replayD registry w).isSome = true := by rw [hw, hs.replays]; rfl
  have hfresh : freshUniqueB (labelsD registry w) = true := hw ▸ hs.freshUnique
  have hreal := hB.realizesB S cons hlem
  obtain ⟨dt, hv, -, hr⟩ := Witness.realized_of_realizesB (R := RedundancyCriteria.none)
    hreplay hfresh trivial (hB.providersB S.model.theory.1 hB.placed
      (cons.edgeProviders l w rz hB)) hreal
  refine ⟨w, rz, hb, hbr, ?_, dt, hv, hr⟩
  simp [check, hreplay, hfresh, hB.violates S cons hlem eval]

/-- **A solved leaf yields an attack the criteria keep**, the strong form, for the built-in
criteria.  At a leaf the search reaches from `ctx₀`, the seed of the negation of the lemma `φ`,
and leaves open, and that passes the solved check, the construction builds a trace and its
realization (`SolvedForm.build`, `buildRealized`); the trace passes the witness check against
`φ`'s negation and the built-in criteria, the conjunction the kernel evaluates before `certify`
reports an attack over criteria `Witness.nonRedundantB` decides (`Wanted.accepts`); and it is a
valid trace the criteria keep that realizes the leaf (`Builtin.realized_of_realizesB`).

It applies where the search runs with the four built-in criteria (`Scope`, `CriteriaScope`),
which `Witness.nonRedundantB` decides, and needs no bridge: the lemma is false over the traces
they keep whatever its formula (`SearchReachable.not_holds_of_solved`).  For any other criteria,
the general form (`SearchReachable.attack_of_solved_anyCriteria`) gives the trace without them,
and the bridge the rest.

Proved from the scope (`Scope`), from which the invariant holds at the leaf
(`Reached.invariant`), and the gaps of the construction (`ConstructionGaps`) and of the evaluator
(`EvaluatorGap`); that the construction runs on a solved leaf is proved
(`SolvedForm.built_of_leafFailure`), and so is that its trace replays, generates each fresh name
once and meets the built-in criteria (`SolvedForm.sound_of_buildRealized`). -/
theorem SearchReachable.attack_of_solved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false)
    (hsolved : leafFailure registry refs D lemmas l = .ok none) :
    ∃ w rz, build registry refs D l = .ok w ∧ buildRealized registry refs D l = .ok (w, rz) ∧
      (check registry φ.neg w && nonRedundantB registry D w) = true ∧
      ∃ dt, registry.ValidTrace dt ∧
        (Builtin.criteria registry heads fresh order).NonRedundant dt ∧
        CtxRealized registry dt l.ctx := by
  obtain ⟨w, rz, hb, hbr⟩ := built_of_leafFailure hsolved
  have hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz :=
    ⟨OpenReachable.of_search S.toAnyCriteriaScope hl hopen, hsolved, hbr⟩
  have hc := S.criteria
  obtain ⟨_, s, hs, hw⟩ := sound_of_buildRealized hbr
  have hreplay : (replayD registry w).isSome = true := by rw [hw, hs.replays]; rfl
  have hfresh : freshUniqueB (labelsD registry w) = true := hw ▸ hs.freshUnique
  have hn : nonRedundantB registry D w = true := hw ▸ hs.nonRedundantB
  have hreal := hB.realizesB S.toAnyCriteriaScope cons hlem
  refine ⟨w, rz, hb, hbr, ?_, Builtin.realized_of_realizesB hc.transparent hc.kuUnique
    hc.kdUnique (fun _ => hc.freshNames.2) (fun _ => hc.kdBeforeKu.2) hreplay hfresh hn
    (hB.providersB S.model.theory.1 hB.placed (cons.edgeProviders l w rz hB))
    hreal⟩
  simp [check, hreplay, hfresh, hB.violates S.toAnyCriteriaScope cons hlem eval, hn]

/-- **The lemma is false over the traces any criteria keep, where the bridge applies**, at a
solved leaf of its search (`SearchReachable.attack_of_solved_anyCriteria`): the built trace
refutes the lemma over every trace (`Witness.not_holds_of_check`), and, its formula bridgeable
(`TraceFormula.bridgeableB`), over the traces any criteria `R` keep
(`RedundancyCriteria.not_holds_iff`, `Witness.not_holdsNonRedundant_of_check_of_bridgeable`),
whether they keep the built trace or not.  The general form, for criteria
`Witness.nonRedundantB` does not decide; for the built-in criteria the strong form,
`SearchReachable.not_holds_of_solved`, needs no bridge. -/
theorem SearchReachable.not_holds_of_solved_anyCriteria {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    (S : AnyCriteriaScope registry refs D ctx₀)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false)
    (hsolved : leafFailure registry refs D lemmas l = .ok none)
    (hb : φ.bridgeableB = true) :
    ∀ R : RedundancyCriteria registry, ¬ φ.HoldsNonRedundant registry R := by
  obtain ⟨w, -, -, -, hc, -⟩ := hl.attack_of_solved_anyCriteria S cons hlem eval hopen hsolved
  exact fun _ => Witness.not_holdsNonRedundant_of_check_of_bridgeable hc hb

/-- **The lemma is false over the traces the built-in criteria keep**, at a solved leaf of its
search, whatever its formula: the strong form (`SearchReachable.attack_of_solved`), where the
search runs with the built-in criteria (`Scope`): the built trace refutes the lemma, and the
criteria keep it (`Witness.not_holdsNonRedundant_of_check`).  For other criteria, the general
form, `SearchReachable.not_holds_of_solved_anyCriteria`, takes the bridge. -/
theorem SearchReachable.not_holds_of_solved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false)
    (hsolved : leafFailure registry refs D lemmas l = .ok none) :
    ¬ φ.HoldsNonRedundant registry (Builtin.criteria registry heads fresh order) := by
  obtain ⟨w, -, -, -, hc, -⟩ := hl.attack_of_solved S cons hlem eval hopen hsolved
  have hs := S.criteria
  simp only [Bool.and_eq_true] at hc
  exact Witness.not_holdsNonRedundant_of_check hc.1
    (Builtin.nonRedundant_of_nonRedundantB hs.transparent hs.kuUnique hs.kdUnique
      (fun _ => hs.freshNames.2) (fun _ => hs.kdBeforeKu.2) hc.2)

/-! ## Progress: every other open leaf has a move -/

/-- **The search has a move at the leaf**: `acceptedMoves` offers one, and the search takes its
first. -/
def HasMove (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Prop :=
  acceptedMoves registry refs D l.ctx l.memo l.next ≠ []

/-- A leaf the search does not close at once is not closed by its leaf test. -/
theorem leafCloses_eq_false {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} (h : searchCloses registry refs D next ctx = false) :
    leafCloses registry ctx = false := by
  simp only [searchCloses, Bool.or_eq_false_iff] at h
  exact h.1.1

/-! ## No open leaf has a normal-form condition without a table of variants -/

theorem orElse_eq_some {α : Type} {o : Option α} {f : Unit → Option α} {a : α}
    (h : o.orElse f = some a) : o = some a ∨ f () = some a := by
  cases o with
  | none => exact .inr h
  | some b => exact .inl h

theorem firstOf_eq_some {α : Type} :
    ∀ {ts : List (Unit → Option α)} {a : α}, firstOf ts = some a → ∃ t ∈ ts, t () = some a
  | [], _, h => by simp [firstOf] at h
  | t :: ts, a, h => by
      simp only [firstOf] at h
      split at h
      · rename_i b hb
        cases h
        exact ⟨t, List.mem_cons_self, hb⟩
      · obtain ⟨t', ht', h'⟩ := firstOf_eq_some h
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- **The check reports a reducible instance only at a normal-form condition** of the leaf: no
condition but the equations' reads one, and those of the equations, other than at a normal-form
condition, are equations, negated equations and sort conditions. -/
theorem firstFailure_ne_reducible {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {p : Sig.GTermPattern} (h : NoNormalFormCondition ctx) :
    firstFailure registry D lemmas ctx cert next ≠ some (.equations (.reducible p)) := by
  intro hf
  unfold firstFailure at hf
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- the equations: a normal-form condition of the expansion, so of the leaf
    simp only [equationFailure, Option.map_eq_some_iff, Failure.equations.injEq] at htv
    obtain ⟨y, hy, rfl⟩ := htv
    obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some hy
    cases c with
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a <;> simp only at hcv <;> (try split at hcv) <;> cases hcv
        | _ => cases hcv
    | termCondition c => simp only at hcv; split at hcv <;> cases hcv
    | irreducible q =>
        simp only at hcv
        split at hcv
        · cases hcv
        · cases hcv
          rcases Ctx.mem_expand hc with hc | ⟨s, n, -, hc⟩ | ⟨s, k, t, l, -, he⟩
          · exact (h _).1 hc
          · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap,
              List.mem_map, reduceCtorEq, false_or] at hc
            rcases hc with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
            · cases F <;> simp [Node.recordPremise] at hF
            · cases hF
          · cases he
    | irreducibleAC q =>
        simp only at hcv
        split at hcv
        · cases hcv
        · cases hcv
          rcases Ctx.mem_expand hc with hc | ⟨s, n, -, hc⟩ | ⟨s, k, t, l, -, he⟩
          · exact (h _).2 hc
          · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap,
              List.mem_map, reduceCtorEq, false_or] at hc
            rcases hc with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
            · cases F <;> simp [Node.recordPremise] at hF
            · cases hF
          · cases he
    | _ => cases hcv
  · simp only [classFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · rw [layoutFailure_eq] at htv
    obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
    cases c with
    | formula φ =>
        cases φ with
        | atom b a => cases b <;> cases a <;> simp only at hcv <;> (try split at hcv) <;> cases hcv
        | _ => cases hcv
    | _ => cases hcv
  · simp only [instanceFailure] at htv
    rcases orElse_eq_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [explainedFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [formulaFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [pairingFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure_eq, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · rw [orderFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

/-- **No open leaf of the search has a reducible instance of a normal-form condition**, on a
model and a seed of the scope: the carrier has no table of variants, so the leaf has no
normal-form condition (`Reached.noNormalForm`), and the check reports the failure only at
one. -/
theorem leafFailure_ne_reducible {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order) {l : OpenLeaf Sig}
    (ho : OpenReachable registry refs D ctx₀ l) (p : Sig.GTermPattern) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.equations (.reducible p))) := by
  intro hf
  unfold leafFailure at hf
  cases hc : certificate registry refs l with
  | error e => rw [hc] at hf; cases hf
  | ok cert =>
      rw [hc] at hf
      simp only [Except.map, Except.ok.injEq] at hf
      exact firstFailure_ne_reducible (ho.invariant.noNormalForm S.model.theory.2.1) hf

/-! ## No fact of an open leaf is solved only by a case without a derivation -/

/-- Where every explanation of the certificate records a derivation, no fact stands solved only
by a case without one. -/
theorem recordedStanding_ne_inexact {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    {F : GFactPattern Sig} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    recordedStanding v ctx cert F ≠ .inexact c := by
  unfold recordedStanding
  split
  · nofun
  · dsimp only
    split
    · nofun
    · rename_i e es hfind hes
      have he : e ∈ cert.explanations.filter
          (fun e => v.resFact e.fact == F && e.recordedIn ctx) := by
        rw [hes]
        exact List.mem_cons_self
      have := List.find?_eq_none.mp hfind e he
      exact absurd (h e (List.mem_filter.mp he).1) this
    · nofun

/-- Where every explanation of the certificate records a derivation, no `KU` stands solved only
by a case without one: `kuStanding` returns what the leaf records, or trivial. -/
theorem kuStanding_ne_inexact {registry : GRuleRegistry Sig} {split : Sig.FunSym → Nat → Bool}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    ∀ fuel r, kuStanding registry split v ctx cert fuel r ≠ .inexact c
  | 0, _ => nofun
  | fuel + 1, r => by
      have hr := recordedStanding_ne_inexact (v := v) (ctx := ctx) (F := .KU r) (c := c) h
      unfold kuStanding
      split
      · nofun
      · split <;> (repeat' split) <;> first | exact hr | (intro he; cases he)

/-- **No attacker fact is solved only by a case without a derivation** where every explanation
of the certificate records one: the condition on attacker facts reads how each fact stands
(`recordedStanding`, `kuStanding`), and neither is then `inexact`. -/
theorem explainedFailure_ne_inexact {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {F : GFactPattern Sig}
    {s : TimeMetaId} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    explainedFailure registry D v ctx cert ≠ some (.goal (.attacker (.inexact F s c))) := by
  intro hf
  rw [explainedFailure_eq] at hf
  dsimp only at hf
  obtain ⟨a, ha, heq⟩ := Option.map_eq_some_iff.mp hf
  cases heq
  rcases orElse_eq_some ha with ha | ha
  · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some ha
    split at hx <;> (repeat' split at hx) <;> (try cases hx) <;>
      first
      | exact absurd ‹kuStanding _ _ _ _ _ _ _ = _› (kuStanding_ne_inexact h _ _)
      | exact absurd ‹recordedStanding _ _ _ _ = _› (recordedStanding_ne_inexact h)
  · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some ha
    obtain ⟨y, -, hy⟩ := List.exists_of_findSome?_eq_some hx
    split at hy <;> (repeat' split at hy) <;> (try cases hy) <;>
      first
      | exact absurd ‹kuStanding _ _ _ _ _ _ _ = _› (kuStanding_ne_inexact h _ _)
      | exact absurd ‹recordedStanding _ _ _ _ = _› (recordedStanding_ne_inexact h)

/-- **The check reports a fact solved only by a case without a derivation only where the
certificate has such a case**: only the condition on attacker facts reports it. -/
theorem firstFailure_ne_inexact {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {F : GFactPattern Sig} {s : TimeMetaId} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    firstFailure registry D lemmas ctx cert next ≠ some (.goal (.attacker (.inexact F s c))) := by
  intro hf
  unfold firstFailure at hf
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [equationFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [classFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · rw [layoutFailure_eq] at htv
    obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
    cases c with
    | formula φ =>
        cases φ with
        | atom b a => cases b <;> cases a <;> simp only at hcv <;> (try split at hcv) <;> cases hcv
        | _ => cases hcv
    | _ => cases hcv
  · simp only [instanceFailure] at htv
    rcases orElse_eq_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · exact explainedFailure_ne_inexact (cert := cert.withNodes ctx) h htv
  · simp only [formulaFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [pairingFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure_eq, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · rw [orderFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

/-- **No open leaf of the search has a fact solved only by a source case without a
derivation**, on a model of the scope: its certificate is recovered from its path, whose
explanations are cases of the model's sources (`SearchReachable.certificate`), and the sources
are exact (`ModelScope.sources`), so every one records a derivation
(`SolvedForm.certificateOf_derivation`); the check reports the failure only at a case without
one. -/
theorem leafFailure_ne_inexact {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order) {l : OpenLeaf Sig}
    (F : GFactPattern Sig) (s : TimeMetaId) (c : String) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.goal (.attacker (.inexact F s c)))) := by
  intro hf
  unfold leafFailure at hf
  cases hc : certificate registry refs l with
  | error e => rw [hc] at hf; cases hf
  | ok cert =>
      rw [hc] at hf
      simp only [Except.map, Except.ok.injEq] at hf
      have := S.model.sources.1
      exact firstFailure_ne_inexact (certificateOf_derivation hc) hf

/-! ## Which condition reports a failure -/

/-- **The condition a failure of the check comes from**, on the leaf as the check reads it: its
expansion, with the instances its nodes give, and the resolution of its `KU` and `KD`. -/
theorem firstFailure_cases {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : SolvedForm.Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some f ∨
      classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) = some f ∨
      layoutFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some f ∨
      instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
        (cert.withNodes ctx) = some f ∨
      supplyFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
        ctx = some f ∨
      actionFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some f ∨
      explainedFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) (cert.withNodes ctx) = some f ∨
      formulaFailure registry lemmas (readCtx ctx) next = some f ∨
      pairingFailure registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = some f ∨
      mergeFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
        (Resolved.of registry (readCtx ctx)) = some f ∨
      orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
        (Resolved.of registry (readCtx ctx)) = some f ∨
      ∃ why, f = .assembly why := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl htv
  · exact .inr (.inl htv)
  · exact .inr (.inr (.inl htv))
  · exact .inr (.inr (.inr (.inl htv)))
  · exact .inr (.inr (.inr (.inr (.inl htv))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl htv)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl htv))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl htv)))))))
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl htv'))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl htv')))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl htv'))))))))))
  · simp only at htv
    split at htv
    · cases htv
    · cases htv
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))))))

/-- Pairing fails with a pending split. -/
theorem pairingFailure_group {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Resolved Sig} {f : SolvedForm.Failure Sig}
    (h : pairingFailure registry D ctx r = some f) : ∃ m, f = .normalForm (.unsplit m) := by
  rw [pairingFailure_eq] at h
  split at h
  · cases h
  · obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨m, rfl⟩

/-- The merges fail with a pending merge. -/
theorem mergeFailure_group {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : SolvedForm.Failure Sig}
    (h : mergeFailure registry D v ctx r = some f) : ∃ m, f = .normalForm (.unmerged m) := by
  rw [mergeFailure_eq] at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨m, rfl⟩

/-- Deconstruction before construction fails with a pending ordering, or a `KD` of a free
variable. -/
theorem orderFailure_group {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : SolvedForm.Failure Sig}
    (h : orderFailure registry D v ctx r = some f) :
    ∃ g, f = .normalForm g ∧ (∀ m, g ≠ .unsplit m) ∧ ∀ m, g ≠ .unmerged m := by
  rw [orderFailure_eq] at h
  split at h
  · cases h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨g, rfl, ?_, ?_⟩ <;> intro m hm <;> subst hm <;>
      rcases orElse_eq_some hg with hg | hg
    · obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp hg; cases hg
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
      cases c <;> (try simp only at hcv) <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp hg; cases hg
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
      cases c <;> (try simp only at hcv) <;> (repeat' split at hcv) <;> cases hcv

/-- Close a goal from a hypothesis that a condition of the check fails with a failure of another
group than the goal's: each condition fails with failures of its own group
(`SolvedForm.equationFailure_eq_some`, …, `pairingFailure_group`, …). -/
macro "failure_of_other_condition " h:ident : tactic => `(tactic| first
  | (obtain ⟨_, h'⟩ := SolvedForm.equationFailure_eq_some $h; cases h'; done)
  | (rcases SolvedForm.classFailure_eq_some $h with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;>
      cases h' <;> done)
  | (obtain ⟨_, _, h'⟩ := SolvedForm.layoutFailure_eq_some $h; cases h'; done)
  | (rcases SolvedForm.instanceFailure_eq_some $h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h' <;>
      done)
  | (obtain ⟨_, h'⟩ := SolvedForm.supplyFailure_eq_some $h; cases h'; done)
  | (obtain ⟨_, h'⟩ := SolvedForm.actionFailure_eq_some $h; cases h'; done)
  | (obtain ⟨_, h'⟩ := SolvedForm.explainedFailure_eq_some $h; cases h'; done)
  | (obtain ⟨_, h'⟩ := SolvedForm.formulaFailure_eq_some $h; cases h'; done)
  | (obtain ⟨_, h'⟩ := pairingFailure_group $h; cases h'; done)
  | (obtain ⟨_, h'⟩ := mergeFailure_group $h; cases h'; done)
  | (obtain ⟨_, h', h₁, h₂⟩ := orderFailure_group $h
     cases h'
     first | exact absurd rfl (h₁ _) | exact absurd rfl (h₂ _) | done)
  | (revert $h; intro h''; cases h''; done))

/-! ## Pending merges and splits

The check's conditions on pairing and on the merges call the generators of the eager moves on
the leaf's expansion as the search does (`eagerMoves`), and the search accepts every move they
propose (`EagerMoves.lean`): a pending split or merge is a move. -/

/-- **A pending split is pairing's failure**, on the leaf's expansion. -/
theorem pairingFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {m : Reduction Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.normalForm (.unsplit m))) :
    pairingFailure registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) =
      some (.normalForm (.unsplit m)) := by
  rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  all_goals first | exact h | failure_of_other_condition h

/-- **A pending merge is the merges' failure**, on the leaf's expansion. -/
theorem mergeFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {m : Reduction Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.normalForm (.unmerged m))) :
    mergeFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
      (Resolved.of registry (readCtx ctx)) = some (.normalForm (.unmerged m)) := by
  rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  all_goals first | exact h | failure_of_other_condition h

/-- **A pending eager split has a move**: the check proposes the first of the eager splits the
search proposes, on the leaf's expansion, and the search accepts every one of them. -/
theorem hasMove_of_unsplit {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {m : Reduction Sig} (hun : D.unions = []) (hD : D.kuUnique = true)
    (hku : registry.kuLoggedB = true)
    (h : pairingFailure registry D (readCtx l.ctx) (Resolved.of registry (readCtx l.ctx)) =
      some (.normalForm (.unsplit m))) :
    HasMove registry refs D l := by
  rw [pairingFailure_eq] at h
  split at h
  · cases h
  obtain ⟨m', hm', hmm⟩ := Option.map_eq_some_iff.mp h
  cases hmm
  have hmem := List.mem_of_head? hm'
  unfold HasMove
  exact (accept_of_eagerSplitMoves hun hku hmem).elim fun _ ha =>
    acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inr (.inr hmem))) ha

/-- **A pending merge has a move**: the check proposes the first of the merges or of the loggings
they need that the search proposes, on the leaf's expansion, and the search accepts every one of
them; or it finds two loggings of one `KU` at two classes of slots without a step, which the
search merges too (`exists_mergeMove_of_twoLoggings`). -/
theorem hasMove_of_unmerged {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {v : View Sig} {m : Reduction Sig} (hD : D.kuUnique = true)
    (hku : registry.kuLoggedB = true) (hv : v.cls = slotClasses (readCtx l.ctx))
    (h : mergeFailure registry D v (readCtx l.ctx) (Resolved.of registry (readCtx l.ctx)) =
      some (.normalForm (.unmerged m))) :
    HasMove registry refs D l := by
  unfold HasMove
  rw [mergeFailure_eq] at h
  obtain ⟨m', hm', hmm⟩ := Option.map_eq_some_iff.mp h
  cases hmm
  rcases orElse_eq_some hm' with hm' | h
  · rcases orElse_eq_some hm' with hm' | hm'
    · have hmem := List.mem_of_head? hm'
      exact (accept_of_mergeMoves hmem).elim fun _ ha =>
        acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inl hmem)) ha
    · have hmem := List.mem_of_head? hm'
      exact (accept_of_mergeLogMoves hku hmem).elim fun _ ha =>
        acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inr (.inl hmem))) ha
  · obtain ⟨⟨⟨t, x, s⟩, ⟨t', p', s'⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hcf
    split at hcf
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨rfl, hcls⟩ := hc
      obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨m₀, hm₀, ha⟩ := exists_mergeMove_of_twoLoggings (refs := refs) (next := l.next) hD
        (List.mem_filter.mp h₁).1 (List.mem_filter.mp h₂).1
        (by simpa [View.rep, hv] using hcls)
      exact ha.elim fun _ ha => acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inl hm₀)) ha
    · cases hcf

/-- **A pending ordering is the failure of deconstruction before construction**, on the leaf's
expansion. -/
theorem orderFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {m : Reduction Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.normalForm (.unordered m))) :
    orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx)
      (Resolved.of registry (readCtx ctx)) = some (.normalForm (.unordered m)) := by
  rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  all_goals first | exact h | failure_of_other_condition h

/-- **A pending ordering has a move**: the check proposes the first of the orderings, or of the
loggings they need, that the search proposes, on the leaf's expansion, and the search accepts
every one of them (`accept_of_kdBeforeKuMoves`, `accept_of_orderLogMoves`), where every rule that
concludes `KU` logs it. -/
theorem hasMove_of_unordered {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {v : View Sig} {m : Reduction Sig} (hD : D.kuUnique = true)
    (hku : registry.kuLoggedB = true)
    (h : orderFailure registry D v (readCtx l.ctx) (Resolved.of registry (readCtx l.ctx)) =
      some (.normalForm (.unordered m))) :
    HasMove registry refs D l := by
  unfold HasMove
  rw [orderFailure_eq] at h
  split at h
  · cases h
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨m', hm', hmm⟩ := Option.map_eq_some_iff.mp hg
    cases hmm
    rcases orElse_eq_some hm' with hm' | hm'
    · have hmem := List.mem_of_head? hm'
      exact (accept_of_kdBeforeKuMoves hmem).elim fun _ ha =>
        acceptedMoves_ne_nil_of_eager (mem_eagerMoves_of_order hD (.inl hmem)) ha
    · have hmem := List.mem_of_head? hm'
      exact (accept_of_orderLogMoves hku hmem).elim fun _ ha =>
        acceptedMoves_ne_nil_of_eager (mem_eagerMoves_of_order hD (.inr hmem)) ha
  · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
    cases c <;> (try simp only at hcv) <;> (repeat' split at hcv) <;> cases hcv

/-- **A `KD` of a message variable is the last failure of deconstruction before construction**:
the criteria order deconstruction first, no ordering and no logging the ordering needs is
pending, on the leaf's expansion, and the `KD`'s pattern resolves to a message variable. -/
theorem kdOfVariable_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next =
      some (.normalForm (.kdOfVariable t s))) :
    D.kdBeforeKu = true ∧
      kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [] ∧
      orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [] ∧
      ∃ m, (Resolved.of registry (readCtx ctx)).res t = .metaVar m := by
  have h' : orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) (Resolved.of registry (readCtx ctx)) =
        some (.normalForm (.kdOfVariable t s)) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  rw [orderFailure_eq] at h'
  split at h'
  · cases h'
  rename_i hen
  have hen : D.kdBeforeKu = true := by simpa using hen
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h'
  cases heq
  rcases orElse_eq_some_cases hg with hg | ⟨hnone, hg⟩
  · obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp hg
    cases hg
  · rw [Option.map_eq_none_iff] at hnone
    have hboth : kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) =
        [] ∧ orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [] := by
      cases h₁ : (kdBeforeKuMoves registry D (readCtx ctx)
          (Resolved.of registry (readCtx ctx))).head? with
      | some _ => rw [h₁] at hnone; cases hnone
      | none =>
          rw [h₁] at hnone
          exact ⟨List.head?_eq_none_iff.mp h₁, List.head?_eq_none_iff.mp hnone⟩
    refine ⟨hen, hboth.1, hboth.2, ?_⟩
    obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
    rw [Resolved.of_res]
    cases c <;> (try simp only at hcv) <;> (repeat' split at hcv) <;> (try cases hcv)
    all_goals exact ⟨_, ‹_›⟩

/-- **A `KD` of a message variable concluded after a `KU` of it closes the leaf** (Tamarin's
forbidden chain): where the check fails the leaf with a `KD` of a message variable, no ordering
move is pending, so a recorded conclusion of the variable's `KD` comes before every logging of its
`KU` at another slot, and every `KU` of it in a state has a logging before it; a `KU` that the
leaf orders before the conclusion, or with it (`KUBeforeKD`), closes a cycle of orderings
(`cyclicOrder_of_kuBeforeKD`). -/
theorem leafCloses_of_kuBeforeKD {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hf : leafFailure registry refs D lemmas l = .ok (some (.normalForm (.kdOfVariable t s))))
    (h : KUBeforeKD registry (readCtx l.ctx) t) : leafCloses registry l.ctx = true := by
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨hen, hmoves, hlogs, m, hm⟩ := kdOfVariable_of_firstFailure hff
  have hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx l.ctx)).res t) = false := by
    rw [hm]; rfl
  have hc := cyclicOrder_of_kuBeforeKD hen hmoves hlogs hnt h
  unfold leafCloses
  simp [hc]

/-! ## A sort condition the leaf does not meet

The check fails a leaf whose sort condition's term, after the definitions, is not of the sort
(`EquationFailure.sort`).  A condition the leaf records is one the search's closers read after
the same definitions: a variable sorted both fresh and public, or a name of the other sort, is
closed by `sortConflict`, an application of a head the carrier normalizes argument-wise by
`sortedClash` (`leafCloses_of_sort`), unless neither judges its term (`SortUndecided`), which a
carrier argument-wise at every constructor and a leaf without destructors exclude
(`not_sortUndecided`).  A side condition of a step's instance the check tests too is
recorded (`Reached.sidesRecorded`), so the condition on equations, which comes first, has met it
already (`sort_of_firstFailure`). -/

/-- The normal form of the closed term `t` is a name of the other sort than the condition `c`
asks for. -/
def otherSortName (T : GTheory Sig) (c : GTermCondition Sig.toGTermSignature) (t : Sig.GTerm) :
    Bool :=
  match c, T.normTerm t with
  | .isFresh _, .const _ | .isConst _, .fresh _ => true
  | _, _ => false

/-- **A sort condition whose term the search's closers do not judge**: after the leaf's
definitions, an application of a head the carrier does not normalize argument-wise, a
destructor's say. -/
def SortUndecided (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Prop :=
  match resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) with
  | .func f _ => registry.theory.argwise f = false
  | .metaVar _ | .fresh _ | .const _ => False

/-- The definitions the check reads are its context's. -/
theorem View.of_defs (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig) :
    (View.of registry ctx cert).defs = ctxDefs registry.theory ctx := rfl

/-- The leaf test closes a leaf `sortConflict` closes. -/
theorem leafCloses_of_sortConflict {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : sortConflict registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  unfold leafCloses
  simp [h]

/-- The leaf test closes a leaf `sortedClash` closes. -/
theorem leafCloses_of_sortedClash {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : sortedClash registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  unfold leafCloses
  simp [h]

/-- `sortedClash` closes a context with a sort condition whose term, after its definitions, is
never an atom (`neverAtom`). -/
theorem sortedClash_of_neverAtom {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    (h : neverAtom registry.theory (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (condPattern c)) = true) :
    sortedClash registry ctx = true := by
  unfold sortedClash sortedClashWith
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, h⟩

/-- `sortConflict` closes a context that sorts one term both fresh and public, after its
definitions. -/
theorem sortConflict_of_both {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.termCondition (.isFresh p) ∈ ctx)
    (hq : Constraint.termCondition (.isConst q) ∈ ctx)
    (hpq : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p =
      resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) q) :
    sortConflict registry ctx = true := by
  have hmem : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p ∈
      ctx.filterMap fun c => match c with
        | .termCondition (.isFresh p) =>
            some (resolveN (ctxDefs registry.theory ctx)
              ((ctxDefs registry.theory ctx).length + 1) p)
        | _ => none := List.mem_filterMap.mpr ⟨_, hp, rfl⟩
  unfold sortConflict
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.any_eq_true]
  refine .inl ⟨List.ne_nil_of_mem hmem, _, hq, ?_⟩
  simp only [List.contains_iff_mem]
  rw [← hpq]
  exact hmem

/-- `sortConflict` closes a context with a sort condition whose term, after its definitions, is
closed, and whose normal form is a name of the other sort. -/
theorem sortConflict_of_closed {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} {t : Sig.GTerm}
    (hc : Constraint.termCondition c ∈ ctx)
    (ht : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = t.toPattern)
    (hn : otherSortName registry.theory c t = true) :
    sortConflict registry ctx = true := by
  unfold sortConflict
  simp only [Bool.or_eq_true, List.any_eq_true]
  refine .inr ⟨_, hc, ?_⟩
  dsimp only
  rw [ht]
  simp only [GTerm.metas_toPattern, List.isEmpty_nil, Bool.true_and, GTerm.eval_toPattern]
  unfold otherSortName at hn
  revert hn
  cases c <;> cases registry.theory.normTerm t <;> simp

/-- **A sort condition the leaf records, whose term after the definitions is not of its sort,
is closed**, unless neither closer judges it (`SortUndecided`): a variable sorted both fresh and
public, or a name of the other sort, by `sortConflict`; an application of an argument-wise
head by `sortedClash`. -/
theorem leafCloses_of_sort {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {c : GTermCondition Sig.toGTermSignature}
    (hs : registry.theory.constructorStructural = true)
    (hc : Constraint.termCondition c ∈ readCtx ctx)
    (hm : sortMet (View.of registry (readCtx ctx) cert) c = false)
    (hu : ¬SortUndecided registry ctx c) : leafCloses registry ctx = true := by
  obtain ⟨hfr, hco, -⟩ := registry.theory.constructorStructural_sound hs
  -- the variables the leaf sorts public: those of its conditions `isConst`
  have hpub : ∀ (q : Sig.GTermPattern) (m : TermMetaId),
      Constraint.termCondition (.isConst q) ∈ readCtx ctx →
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = .metaVar m →
      (View.of registry (readCtx ctx) cert).pub.contains m.val = true := by
    intro q m hq hqm
    simp only [View.of, publicVars, List.contains_iff_mem, List.mem_mergeSort,
      List.mem_eraseDups]
    exact List.mem_filterMap.mpr ⟨_, hq, by simp [hqm]⟩
  have hpub' : ∀ m : TermMetaId,
      (View.of registry (readCtx ctx) cert).pub.contains m.val = true →
      ∃ q, Constraint.termCondition (.isConst q) ∈ readCtx ctx ∧
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = .metaVar m := by
    intro m hm'
    simp only [View.of, publicVars, List.contains_iff_mem, List.mem_mergeSort,
      List.mem_eraseDups] at hm'
    obtain ⟨d, hd, hdm⟩ := List.mem_filterMap.mp hm'
    split at hdm
    · rename_i q
      split at hdm
      · rename_i m' hm''
        simp only [Option.some.injEq] at hdm
        have hmm : m' = m := by
          cases m; cases m'
          simp only at hdm
          subst hdm
          rfl
        exact ⟨q, hd, hmm ▸ hm''⟩
      · cases hdm
    · cases hdm
  -- a name of the other sort
  have hclosed : ∀ t, resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) = t.toPattern →
      otherSortName registry.theory c t = true → leafCloses registry ctx = true :=
    fun _ ht h => leafCloses_of_sortConflict (sortConflict_of_closed hc ht h)
  unfold SortUndecided at hu
  cases c with
  | isFresh p =>
      simp only [sortMet, View.res, View.of_defs] at hm
      simp only [condPattern] at hu hclosed
      have hsc : ∀ f as, resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = .func f as →
          registry.theory.argwise f = true → leafCloses registry ctx = true := fun f as hq ha =>
        leafCloses_of_sortedClash (sortedClash_of_neverAtom hc (by simpa [condPattern, hq,
          neverAtom] using ha))
      generalize hq : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = q at hm hu hclosed hsc
      cases q with
      | metaVar m =>
          simp only [Bool.not_eq_false'] at hm
          obtain ⟨q, hq', hqm⟩ := hpub' m hm
          exact leafCloses_of_sortConflict (sortConflict_of_both hc hq' (hq.trans hqm.symm))
      | fresh k => simp at hm
      | const k => exact hclosed (.const k) rfl (by simp [otherSortName, hco])
      | func f as =>
          exact hsc f as rfl (by simpa using hu)
  | isConst p =>
      simp only [sortMet, View.res, View.of_defs] at hm
      simp only [condPattern] at hu hclosed
      have hsc : ∀ f as, resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = .func f as →
          registry.theory.argwise f = true → leafCloses registry ctx = true := fun f as hq ha =>
        leafCloses_of_sortedClash (sortedClash_of_neverAtom hc (by simpa [condPattern, hq,
          neverAtom] using ha))
      have hpm := hpub p
      generalize hq : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = q at hm hu hclosed hsc hpm
      cases q with
      | metaVar m =>
          have h₁ := hpm m hc rfl
          simp only at hm
          rw [h₁] at hm
          cases hm
      | fresh k => exact hclosed (.fresh k) rfl (by simp [otherSortName, hfr])
      | const k => simp at hm
      | func f as =>
          exact hsc f as rfl (by simpa using hu)

/-- **No sort condition of a leaf without destructors is undecided**, over a carrier argument-wise
at every constructor: its term, after the definitions, applies no destructor, so an application's
head is no destructor's, at which the carrier is argument-wise. -/
theorem not_sortUndecided {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature}
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hnd : NoDestructor ctx) (hc : Constraint.termCondition c ∈ readCtx ctx) :
    ¬SortUndecided registry ctx c := by
  have hco : (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c)).constructorOnly =
        true := by
    refine hnd.expand.resolveN registry.theory _ ?_
    have := hnd.expand _ hc
    cases c <;> exact this
  unfold SortUndecided
  intro hu
  generalize hq : resolveN (ctxDefs registry.theory (readCtx ctx))
    ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) = q at hu hco
  cases q with
  | metaVar _ | fresh _ | const _ => exact hu
  | func f as =>
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
      simp only at hu
      rw [hargwise f (by simpa using hco.1)] at hu
      cases hu

/-- **A step the check keeps for its class is a step of its view.** -/
theorem View.mem_steps_of_mem_distinctSteps {v : View Sig}
    {e : TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig} (he : e ∈ v.distinctSteps) :
    ∃ r, (r, e.2.1, e.1, e.2.2) ∈ v.steps := by
  have key : ∀ (l : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig))
      (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig)),
      (∀ x ∈ l, x ∈ v.steps) → (∀ y ∈ acc, (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps) →
      ∀ y ∈ l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
          SolvedForm.Node Sig)) x =>
        match x with
        | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) acc,
        (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
        intro acc hl hacc
        rw [List.foldl_cons]
        refine ih _ (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) ?_
        obtain ⟨r, R, s, n⟩ := x
        dsimp only
        split
        · exact hacc
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hacc y hy
          · rw [List.mem_singleton] at hy
            subst hy
            exact hl _ List.mem_cons_self
  unfold View.distinctSteps at he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact ⟨y.1, key _ [] (fun _ h => h) nofun y hy⟩

/-- **A sort failure is a condition the leaf records and does not meet**, at a leaf whose
certificate has no instance of its own and whose nodes have their side conditions recorded: a
side condition of a step's instance is then a condition of the leaf, which the condition on
equations, tested first, has met. -/
theorem sort_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {c : GTermCondition Sig.toGTermSignature} (hcert : cert.nodes = [])
    (hsides : SidesRecorded ctx)
    (h : firstFailure registry D lemmas ctx cert next = some (.equations (.sort c))) :
    Constraint.termCondition c ∈ readCtx ctx ∧
      sortMet (View.of registry (readCtx ctx) (cert.withNodes ctx)) c = false := by
  -- what the condition on equations reports
  have heq : ∀ f, equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = some f → f = .equations (.sort c) := by
    intro f hf
    unfold firstFailure at h
    simp only [firstOf, hf, Option.some.injEq] at h
    exact h
  cases hE : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) with
  | some f =>
      have hf := heq f hE
      subst hf
      simp only [equationFailure, Option.map_eq_some_iff] at hE
      obtain ⟨e, he, hee⟩ := hE
      cases hee
      obtain ⟨d, hd, hdv⟩ := List.exists_of_findSome?_eq_some he
      cases d with
      | formula φ =>
          cases φ with
          | atom b a =>
              cases b <;> cases a <;> simp only at hdv <;> (try split at hdv) <;> cases hdv
          | _ => cases hdv
      | termCondition cond =>
          simp only at hdv
          split at hdv
          · cases hdv
          · rename_i hs
            cases hdv
            exact ⟨hd, by simpa using hs⟩
      | irreducible q | irreducibleAC q =>
          simp only at hdv
          split at hdv <;> cases hdv
      | _ => cases hdv
  | none =>
      exfalso
      rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
      · rw [hE] at h; cases h
      all_goals try failure_of_other_condition h
      -- a side condition of a step's instance
      simp only [instanceFailure] at h
      rcases orElse_eq_some h with h1 | h2
      · obtain ⟨c', -, hcv⟩ := List.exists_of_findSome?_eq_some h1
        cases c' <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
      · obtain ⟨e, he, h3⟩ := List.exists_of_findSome?_eq_some h2
        obtain ⟨c₀, hc₀, h4⟩ := List.exists_of_findSome?_eq_some h3
        split at h4
        · cases h4
        rename_i hm
        cases h4
        obtain ⟨r, hst⟩ := View.mem_steps_of_mem_distinctSteps he
        simp only [View.of, View.instances, List.mem_map, List.mem_reverse] at hst
        obtain ⟨⟨R, u, n⟩, ⟨n', hn', hn'e⟩, hrn⟩ := hst
        simp only [Prod.mk.injEq] at hn'e hrn
        obtain ⟨rfl, rfl, rfl⟩ := hn'e
        obtain ⟨-, hR, hs, hn⟩ := hrn
        obtain ⟨nn, hnn, hn'e⟩ := withNodes_node hcert hn'
        obtain ⟨s', R', ps⟩ := n'
        cases hn'e
        -- the node's side condition, recorded
        have hrec := hsides s' nn hnn (c₀.subst nn.σ) (List.mem_map.mpr ⟨c₀, by
          rw [← hR] at hc₀; exact hc₀, rfl⟩)
        have hsub : c₀.subst (⟨s', nn.rule, paramPatterns nn.rule nn.σ⟩ :
            SolvedForm.Node Sig).inst = c₀.subst nn.σ := by
          have hpar : ∀ m ∈ c₀.metas, m ∈ nn.rule.rule.params := fun m hm =>
            Node.mem_params (by
              simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
              exact .inr ⟨c₀, by rw [← hR] at hc₀; exact hc₀, hm⟩)
          cases c₀ <;> simp only [GTermCondition.subst] <;>
            exact congrArg _ (GTermPattern.subst_congr _ fun m hm =>
              inst_of_paramPatterns (hpar m (by simpa [GTermCondition.metas] using hm)))
        rw [← hn, hsub] at hm
        unfold equationFailure at hE
        have := List.findSome?_eq_none_iff.mp (Option.map_eq_none_iff.mp hE) _
          (Ctx.mem_expand_of_mem hrec rfl)
        simp only [hm] at this
        cases this

/-! ## A fresh name two steps take -/

/-- **The steps the check keeps, one for each class of slots** (`View.distinctSteps`), are of
classes each once. -/
theorem View.distinctSteps_classes {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} :
    ((View.of registry ctx cert).distinctSteps.map
      fun e => classRep (slotClasses ctx) e.1.val).Nodup := by
  -- the fold's state: the class of each entry is its slot's, each class once
  have key : ∀ (l : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig))
      (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig)),
      (∀ x ∈ l, x.1 = classRep (slotClasses ctx) x.2.2.1.val) →
      (∀ y ∈ acc, y.1 = classRep (slotClasses ctx) y.2.1.val) → (acc.map (·.1)).Nodup →
      let r := l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
          SolvedForm.Node Sig)) x =>
        match x with
        | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) acc
      (∀ y ∈ r, y.1 = classRep (slotClasses ctx) y.2.1.val) ∧ (r.map (·.1)).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ _ h₁ h₂ => ⟨h₁, h₂⟩
    | cons x l ih =>
        intro acc hl hacc hnd
        rw [List.foldl_cons]
        obtain ⟨r, R, s, n⟩ := x
        refine ih _ (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) ?_ ?_
        · dsimp only
          split
          · exact hacc
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hacc y hy
            · rw [List.mem_singleton] at hy
              subst hy
              exact hl _ List.mem_cons_self
        · dsimp only
          split
          · exact hnd
          · rename_i hany
            rw [List.map_append, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
            rw [List.map_singleton, List.mem_singleton] at hb
            subst hb
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
            intro he
            exact hany (List.any_eq_true.mpr ⟨y, hy, by simp [he]⟩)
  obtain ⟨hcl, hnd⟩ := key (View.of registry ctx cert).steps [] (fun x hx => by
      simp only [View.of, List.mem_map] at hx
      obtain ⟨_, -, rfl⟩ := hx
      rfl) nofun List.nodup_nil
  have nodup_classes : ∀ L : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
      SolvedForm.Node Sig), (∀ y ∈ L, y.1 = classRep (slotClasses ctx) y.2.1.val) →
      (L.map (·.1)).Nodup →
      ((L.map (·.2)).map fun e => classRep (slotClasses ctx) e.1.val).Nodup := by
    intro L hL hnd
    have : ((L.map (·.2)).map fun e => classRep (slotClasses ctx) e.1.val) = L.map (·.1) := by
      simp only [List.map_map]
      exact List.map_congr_left fun y hy => (hL y hy).symm
    rw [this]
    exact hnd
  unfold View.distinctSteps
  exact nodup_classes _ hcl hnd

/-- **Two steps of the check that take one fresh name, or generate it, are of two classes**: the
check keeps one step for each class (`View.distinctSteps_classes`), and compares the names of
two of them. -/
theorem freshTwice_classes {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next =
      some (.goal (.premise (.freshTwice n s t)))) :
    classRep (slotClasses (readCtx ctx)) s.val ≠ classRep (slotClasses (readCtx ctx)) t.val := by
  have h : supplyFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) ctx = some (.goal (.premise (.freshTwice n s t))) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  rw [supplyFailure_eq] at h
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨_, -, hf⟩ := Option.map_eq_some_iff.mp hg
    cases hf
  dsimp only at hg
  obtain ⟨⟨⟨x, s₁⟩, ⟨y, s₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some hg
  dsimp only at hcf
  split at hcf
  swap
  · cases hcf
  rename_i hne
  cases hcf
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
  -- an entry of either list is at the slot of a step the check keeps
  have hslot : ∀ z u, (z, u) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).taken ∨
      (z, u) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps.flatMap
        (fun x => match x with
          | (s, R, n) => if R ≠ AttackerRules.fr Sig then [] else
              ((View.of registry (readCtx ctx) (cert.withNodes ctx)).conclusions R n).filterMap
                fun F => match F with
                  | .Fr t => some (t, s)
                  | _ => none) →
      ∃ e ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps, e.1 = u := by
    intro z u hzu
    rcases hzu with hzu | hzu
    · unfold View.taken at hzu
      obtain ⟨⟨s', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
      obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hz
      cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
      exact ⟨_, he, hF.2⟩
    · obtain ⟨⟨s', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
      dsimp only at hz
      split at hz
      · cases hz
      · obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hz
        cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
        exact ⟨_, he, hF.2⟩
  have hboth : ∃ e₁ ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps,
      e₁.1 = s ∧
      ∃ e₂ ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps, e₂.1 = t := by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨e₁, he₁, rfl⟩ := hslot _ _ (.inl h₁)
      obtain ⟨e₂, he₂, rfl⟩ := hslot _ _ (.inl h₂)
      exact ⟨e₁, he₁, rfl, e₂, he₂, rfl⟩
    · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨e₁, he₁, rfl⟩ := hslot _ _ (.inr h₁)
      obtain ⟨e₂, he₂, rfl⟩ := hslot _ _ (.inr h₂)
      exact ⟨e₁, he₁, rfl, e₂, he₂, rfl⟩
  obtain ⟨e₁, he₁, rfl, e₂, he₂, rfl⟩ := hboth
  intro hcls
  exact hne.2 (congrArg (·.1) (List.inj_on_of_nodup_map View.distinctSteps_classes he₁ he₂ hcls))

/-- **Two steps of the check that take one fresh name are nodes that take it, and two that
generate it are nodes that generate it**, at a leaf whose certificate has no instance of its own:
the check reads its steps off the leaf's nodes (`withNodes_node`), and the names their `Fr`
premises take, or that a step of `fr` concludes, after the leaf's definitions, which are its
expansion's (`ctxDefs_expand`). -/
theorem freshTwice_takesOrGenerates {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {n : Sig.GTermPattern} {s t : TimeMetaId} (hcert : cert.nodes = [])
    (h : firstFailure registry D lemmas ctx cert next =
      some (.goal (.premise (.freshTwice n s t)))) :
    (TakesAt registry ctx n s ∧ TakesAt registry ctx n t) ∨
      (GeneratesAt registry ctx n s ∧ GeneratesAt registry ctx n t) := by
  have h : supplyFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) ctx = some (.goal (.premise (.freshTwice n s t))) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  rw [supplyFailure_eq] at h
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨_, -, hf⟩ := Option.map_eq_some_iff.mp hg
    cases hf
  dsimp only at hg
  obtain ⟨⟨⟨x, s₁⟩, ⟨y, s₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some hg
  dsimp only at hcf
  split at hcf
  swap
  · cases hcf
  rename_i hxy
  cases hcf
  simp only [Bool.and_eq_true, beq_iff_eq] at hxy
  obtain ⟨rfl, -⟩ := hxy
  -- a step the check keeps is a node of the leaf, with the patterns of its rule's parameters
  have hnode : ∀ u R nd, (u, R, nd) ∈
      (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps →
      ∃ nn, Constraint.node u nn ∈ ctx ∧ R = nn.rule ∧
        nd = ⟨u, nn.rule, paramPatterns nn.rule nn.σ⟩ := by
    intro u R nd he
    obtain ⟨r, hr⟩ := View.mem_steps_of_mem_distinctSteps he
    obtain ⟨hn, hR, hsl, -⟩ := View.mem_nodes_of_mem_steps hr
    dsimp only at hn hR hsl
    obtain ⟨nn, hnn, hne⟩ := withNodes_node hcert hn
    subst hsl hR
    refine ⟨nn, hnn, ?_, hne⟩
    rw [hne]
  -- a pattern of a node's rule under the check's instance is the pattern under the node's
  have hinst : ∀ (nn : Checker.Node Sig) (u : TimeMetaId) (p : Sig.GTermPattern),
      (∀ m ∈ p.metas, m ∈ nn.rule.rule.params) →
      p.subst (⟨u, nn.rule, paramPatterns nn.rule nn.σ⟩ : SolvedForm.Node Sig).inst =
        p.subst nn.σ := fun nn u p hp =>
    GTermPattern.subst_congr p fun m hm => inst_of_paramPatterns (hp m hm)
  -- the check's definitions are the leaf's
  have hdefs : ctxDefs registry.theory (readCtx ctx) = ctxDefs registry.theory ctx :=
    ctxDefs_expand registry.theory ctx
  -- every name the check reads as taken is a node's
  have htaken : ∀ z u, (z, u) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).taken →
      TakesAt registry ctx z u := by
    intro z u hzu
    obtain ⟨⟨u', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
    obtain ⟨F, hF, hFz⟩ := List.mem_filterMap.mp hz
    cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hFz
    obtain ⟨rfl, rfl⟩ := hFz
    obtain ⟨nn, hnn, rfl, rfl⟩ := hnode _ _ _ he
    obtain ⟨P, hP, hPF⟩ := List.mem_map.mp hF
    cases P with
    | Fr p =>
        refine ⟨nn, hnn, List.mem_map.mpr ⟨p.subst nn.σ, List.mem_filterMap.mpr ⟨_, hP, rfl⟩, ?_⟩⟩
        simp only [View.resFact, View.of, resolveFact, GFactPattern.subst,
          GFactPattern.Fr.injEq] at hPF
        rw [← hPF, ← resolveN_eq_subst, hinst nn u' p fun m hm =>
          Checker.Node.mem_params_of_premise hP m (by simpa using hm)]
    | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
        simp [View.resFact, resolveFact, GFactPattern.subst] at hPF
  -- every name the check reads as generated is a node's
  have hgen : ∀ z u, (z, u) ∈
      (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps.flatMap (fun x =>
        match x with
        | (s, R, n) => if R ≠ AttackerRules.fr Sig then [] else
            ((View.of registry (readCtx ctx) (cert.withNodes ctx)).conclusions R n).filterMap
              fun F => match F with
                | .Fr t => some (t, s)
                | _ => none) →
      GeneratesAt registry ctx z u := by
    intro z u hzu
    obtain ⟨⟨u', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
    dsimp only at hz
    split at hz
    · cases hz
    rename_i hfr
    have hfr : R = AttackerRules.fr Sig := Classical.not_not.mp hfr
    obtain ⟨F, hF, hFz⟩ := List.mem_filterMap.mp hz
    cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hFz
    obtain ⟨rfl, rfl⟩ := hFz
    obtain ⟨nn, hnn, rfl, rfl⟩ := hnode _ _ _ he
    obtain ⟨C, hC, hCF⟩ := List.mem_map.mp hF
    have hC' := hC
    rw [hfr] at hC'
    simp only [AttackerRules.fr, List.mem_singleton] at hC'
    subst hC'
    refine ⟨nn, hnn, List.mem_map.mpr ⟨(GTermPattern.metaVar AttackerRules.x_id).subst nn.σ,
      ?_, ?_⟩⟩
    · unfold Checker.Node.freshGenerated
      rw [hfr]
      simp [AttackerRules.fr]
    · simp only [View.resFact, View.of, resolveFact, GFactPattern.subst,
        GFactPattern.Fr.injEq] at hCF
      rw [← hdefs, ← hCF, ← resolveN_eq_subst, hinst nn u' _ fun m hm =>
        Checker.Node.mem_params_of_conclusion hC m (by simpa using hm)]
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    exact .inl ⟨htaken _ _ h₁, htaken _ _ h₂⟩
  · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    exact .inr ⟨hgen _ _ h₁, hgen _ _ h₂⟩

/-- **A fresh name that nodes of two classes take has a move**, under a structural carrier, where
the leaf records no consumption of it under a pattern the search does not restate: the leaf then
records the name, as it resolves, at both slots (`frPremise_of_resolved`), and the search takes
`freshUnique` on it (`collisionCases_freshUnique`). -/
theorem hasMove_of_freshTwice {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hs : registry.theory.constructorStructural = true) (hfr : registry.frFromFreshB = true)
    (hopen : leafCloses registry l.ctx = false)
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val ≠
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hns : TakesAt registry l.ctx n s) (hnt : TakesAt registry l.ctx n t)
    (hun : ¬UnrestatedFresh registry l.ctx n) : HasMove registry refs D l := by
  unfold HasMove
  intro hm
  have hst : s ≠ t := fun h => hcls (by rw [h])
  -- the consumptions the two nodes record
  have hcons : ∀ u, TakesAt registry l.ctx n u → ∃ p, Constraint.frPremise p u ∈ readCtx l.ctx ∧
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n := by
    rintro u ⟨nu, hnu, hn⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    refine ⟨p, AttackerMoves.mem_readCtx_of_record hnu ?_, rfl⟩
    obtain ⟨F, hF, hFp⟩ := List.mem_filterMap.mp hp
    cases F <;> simp only [Option.some.injEq, reduceCtorEq] at hFp
    subst hFp
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_map.mpr ⟨_, hF, rfl⟩, ?_⟩))
    simp [Node.recordPremise, GFactPattern.subst]
  obtain ⟨ps, hps, hrs⟩ := hcons s hns
  obtain ⟨pt, hpt, hrt⟩ := hcons t hnt
  -- the two slots are apart, so the name is pending
  have hapart : ∀ x y, Constraint.formula (.atom true (.tEq x y)) ∈ readCtx l.ctx →
      classRep (slotClasses (readCtx l.ctx)) x.val =
        classRep (slotClasses (readCtx l.ctx)) y.val := fun _ _ h => classRep_eq_of_tEq h
  obtain ⟨members, hp, hmem⟩ := mem_pendingFresh (registry := registry) hps hpt
    (hrs.trans hrt.symm) hst (fun h => hcls (hapart _ _ h))
    (fun h => hcls (hapart _ _ h).symm)
  rw [hrs] at hp hmem
  -- the leaf records the name, as it resolves, at both slots
  have hfix := frPremise_of_resolved hs hopen hm hp hmem hun
    (ctxDefs registry.theory (readCtx l.ctx)).length
  have hs' := hfix ps s hps hrs
    (by rw [← resolveN_eq_substIter_length (ctxDefs_acyclic _ _)]; exact hrs)
  have ht' := hfix pt t hpt hrt
    (by rw [← resolveN_eq_substIter_length (ctxDefs_acyclic _ _)]; exact hrt)
  obtain ⟨cs, hc⟩ := collisionCases_freshUnique (refs := refs) (D := D) (next := l.next) hfr
    hs' ht' hst hcls
  exact SolvedForm.acceptedMoves_ne_nil_of_collision
    (mem_collisionMoves_of_pendingFresh (next := l.next) (sub := D.eagerSubstitution) hs hp).1
    hc hm

/-- **A fresh name that nodes of two classes generate has a move**: the eager `freshUnique` on
the name, which equates the slots of the steps that generate it, as it equates those of the
steps that take it (`acceptedMoves_ne_nil_of_generated`).  It needs nothing of the carrier: the
checker compares the names the nodes generate after the leaf's definitions, as the check does. -/
theorem hasMove_of_freshGenerated {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val ≠
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hns : GeneratesAt registry l.ctx n s) (hnt : GeneratesAt registry l.ctx n t) :
    HasMove registry refs D l :=
  acceptedMoves_ne_nil_of_generated hns hnt hcls

/-! ## An equation the leaf does not satisfy -/

/-- **An equation the check finds unsatisfied is one of the leaf's expansion**, whose sides
differ after the definitions as the search reads them (`equated`). -/
theorem equation_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : Sig.GTermPattern}
    (h : firstFailure registry D lemmas ctx cert next = some (.equations (.equation a b))) :
    Constraint.eqTerm a b ∈ readCtx ctx ∧
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b = false := by
  have h : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = some (.equations (.equation a b)) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    · exact h
    all_goals failure_of_other_condition h
  simp only [equationFailure, Option.map_eq_some_iff] at h
  obtain ⟨e, he, hee⟩ := h
  cases hee
  obtain ⟨d, hd, hdv⟩ := List.exists_of_findSome?_eq_some he
  cases d with
  | formula φ =>
      cases φ with
      | atom bo fa =>
          cases bo <;> cases fa <;> (try simp only at hdv)
          all_goals first
            | (split at hdv
               · cases hdv
               · rename_i hne
                 cases hdv
                 exact ⟨hd, by simpa [View.of] using hne⟩)
            | (split at hdv <;> cases hdv)
            | cases hdv
      | _ => cases hdv
  | termCondition cond =>
      simp only at hdv
      split at hdv <;> cases hdv
  | irreducible q | irreducibleAC q =>
      simp only at hdv
      split at hdv <;> cases hdv
  | _ => cases hdv

/-! ## An action observed at a step that no instance logs

The check fails a leaf with an action observed at a slot whose class has a step, that no instance
of the class logs as the search reads the actions a step brought (`ActionFailure.foreignAction`,
`logsAction`).  At a slot with a node, the search finds the action foreign too
(`stepActionMoves`: no action that a node of the class brought is the same for the context,
`sameActionIn`, which `logsAction` reads alike), and proposes its origin, `solveAction`, which
the checker reads off the slot's node: each case equates the action with one of the node's,
argument by argument, and adds an equation the leaf lacks, since the node's instance does not
log it.  At a slot without a rule, the action's origin is a chase
(`acceptedMoves_ne_nil_of_actionWithoutStep`). -/

/-- A pattern is equated with itself. -/
theorem equated_self {registry : GRuleRegistry Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {k : Nat} (a : Sig.GTermPattern) : equated registry defs k a a = true := by
  simp [equated]

/-- A node of a context is one `nodesAt` returns at its slot. -/
theorem mem_nodesAt_of_mem {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ ctx) : n ∈ nodesAt ctx s :=
  List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- **An action the search reads as a step's own** was brought by a node of the context. -/
theorem mem_ownActions {ctx : Ctx Sig} {B : GActionPattern Sig} {p : TimeMetaId}
    (h : (B, p) ∈ ownActions ctx) : ∃ n, Constraint.node p n ∈ ctx ∧ B ∈ n.actions := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
  cases c with
  | node q n =>
      obtain ⟨B', hB', he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨n, hc, hB'⟩
  | _ => cases h

/-- Zipping two lists the other way round swaps the pairs. -/
theorem zip_swap_map {α β : Type} : ∀ (as : List α) (bs : List β),
    bs.zip as = (as.zip bs).map Prod.swap
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [zip_swap_map as bs]

/-- The argument equations of two actions, the other way round, are the pairs swapped. -/
theorem actionArgEquations_swap (A B : GActionPattern Sig) :
    actionArgEquations B A = (actionArgEquations A B).map (·.map Prod.swap) := by
  cases A <;> cases B <;> try rfl
  rename_i x as y bs
  simp only [actionArgEquations]
  by_cases h : x = y ∧ as.length = bs.length
  · obtain ⟨rfl, hl⟩ := h
    simp only [hl, decide_true, Bool.and_self, ↓reduceIte, Option.map_some]
    rw [zip_swap_map]
  · have h₁ : (decide (x = y) && decide (as.length = bs.length)) = false := by
      by_cases hxy : x = y <;> by_cases hl : as.length = bs.length <;> simp_all
    have h₂ : (decide (y = x) && decide (bs.length = as.length)) = false := by
      by_cases hxy : x = y <;> by_cases hl : as.length = bs.length <;> simp_all [eq_comm]
    simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- **A node of the leaf is an instance the check reads in the class of its slot.** -/
theorem View.mem_stepsAt_of_node {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} {t s : TimeMetaId} {n : Checker.Node Sig}
    (hn : Constraint.node t n ∈ X)
    (hcls : classRep (slotClasses (readCtx X)) t.val = classRep (slotClasses (readCtx X)) s.val) :
    (n.rule, (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : SolvedForm.Node Sig)) ∈
      (View.of registry (readCtx X) (cert.withNodes X)).stepsAt s := by
  have hs := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hn)
  simp only [View.stepsAt, List.mem_filterMap]
  exact ⟨_, hs, by simp [View.rep, View.of, hcls]⟩

/-- **A node's instance logs an action whose arguments are `equated` with those of one of the
node's actions**, as the check reads it (`logsAction`). -/
theorem logsAction_of_node {registry : GRuleRegistry Sig} {v : View Sig} {t : TimeMetaId}
    {n : Checker.Node Sig} {A B : GActionPattern Sig} (hB : B ∈ n.actions)
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (he : actionArgEquations B A = some eqs)
    (heq : ∀ e ∈ eqs, equated registry v.defs (v.defs.length + 1) e.1 e.2 = true) :
    logsAction registry v n.rule ⟨t, n.rule, paramPatterns n.rule n.σ⟩ A = true := by
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hB
  refine List.any_eq_true.mpr ⟨P, hP, ?_⟩
  rw [GActionPattern.subst_congr P fun m hm =>
    inst_of_paramPatterns (Checker.Node.mem_params_of_action hP m hm), he]
  exact List.all_eq_true.mpr heq

/-- **The condition on equations passes where the first failure is of another group.** -/
theorem equationFailure_eq_none {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : SolvedForm.Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hf : ∀ e, f ≠ .equations e) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none := by
  cases hE : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) with
  | none => rfl
  | some f' =>
      unfold firstFailure at h
      simp only [firstOf, hE, Option.some.injEq] at h
      obtain ⟨e, rfl⟩ := SolvedForm.equationFailure_eq_some hE
      exact absurd h.symm (hf e)

/-- **The search does not answer the action `A` observed at `#s`**, which no instance of its
class logs: a `KU` or a `K` at a slot without a rule, or an action at a class without a node.
Everywhere else the search proposes its origin (`hasMove_of_foreignAction`). -/
def ForeignUnanswered (ctx : Ctx Sig) (A : GActionPattern Sig) (s : TimeMetaId) : Prop :=
  ((∀ R, Constraint.ruleAt R s ∉ readCtx ctx) ∧ ((∃ t, A = .KU t) ∨ (∃ t, A = .K t))) ∨
    (∀ t n, Constraint.node t n ∈ ctx →
      classRep (slotClasses (readCtx ctx)) t.val ≠ classRep (slotClasses (readCtx ctx)) s.val)

/-- **An action observed at a step, none of whose instances logs it, has a move**, unless the
search does not answer it (`ForeignUnanswered`), where every entry of the source table has a goal
of formulas and records a step at its goal's slot in every case.  At a slot with a node, the move
is its origin, which the search's last tier proposes for every such goal of the reader
(`actionMoves`), whatever the earlier tiers propose: the checker reads the origin off the node,
and each of its cases adds an equation that the leaf lacks.  At a slot without a rule, the origin
of an action other than a `KU` or a `K` is a chase, by the rules or by an entry of the table. -/
theorem hasMove_of_foreignAction {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {table : List (SourceEntry Sig)}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {A : GActionPattern Sig} {s : TimeMetaId} (hnr : NoRule l.ctx)
    (htable : ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ e.recordsGoalStepB = true)
    (hD : GraphTable D table) (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next =
      some (.goal (.action (.foreignAction A s))))
    (hu : ¬ForeignUnanswered l.ctx A s) : HasMove registry refs D l := by
  intro hm
  have he := equationFailure_eq_none hff fun _ => nofun
  have ha : actionFailure registry (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx))
      (readCtx l.ctx) = some (.goal (.action (.foreignAction A s))) := by
    rcases firstFailure_cases hff with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  -- the reader's goal, whose origin the search's last tier proposes at a slot with a rule
  have hmem : hasRuleAt (readCtx l.ctx) s = true →
      Reduction.solveAction s A ∈ actionMoves registry l.ctx := fun hrule => by
    have hv : View.of registry (readCtx l.ctx) (cert.withNodes l.ctx) =
        View.of registry (readCtx l.ctx) (({} : Certificate Sig).withNodes l.ctx) := by
      simp only [View.of, View.instances, Certificate.withNodes, hcert]
    have ha' := ha
    unfold actionFailure at ha'
    rw [hv] at ha'
    obtain ⟨g, hg, hge⟩ := Option.map_eq_some_iff.mp ha'
    cases g <;> simp only [Goal.failure, Failure.goal.injEq, GoalFailure.action.injEq,
      ActionFailure.foreignAction.injEq, reduceCtorEq] at hge
    obtain ⟨rfl, rfl⟩ := hge
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_head? hg, by simp [hrule]⟩
  -- every equation of the leaf is equated
  have heq : ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = true :=
    fun p q hpq => equated_of_equationFailure he hpq
  -- the failing observation
  rw [actionFailure_eq] at ha
  obtain ⟨g, hg, hge⟩ := Option.map_eq_some_iff.mp ha
  cases hge
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some hg
  split at hcf
  · rename_i A' s'
    split at hcf
    · rename_i st hst
      split at hcf
      · cases hcf
      rename_i hany
      cases hcf
      -- no instance of the class logs an action equated with the observed one
      have hnot : ∀ t (n : Checker.Node Sig), Constraint.node t n ∈ l.ctx →
          classRep (slotClasses (readCtx l.ctx)) t.val =
            classRep (slotClasses (readCtx l.ctx)) s.val →
          ∀ B ∈ n.actions, ∀ eqs, actionArgEquations B A = some eqs →
            ∃ e ∈ eqs, equated registry (ctxDefs registry.theory (readCtx l.ctx))
              ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) e.1 e.2 = false := by
        intro t n hn hcls B hB eqs heqs
        by_contra hall
        simp only [not_exists, not_and, Bool.not_eq_false] at hall
        exact hany (List.any_eq_true.mpr ⟨_, View.mem_stepsAt_of_node hn hcls,
          logsAction_of_node hB heqs hall⟩)
      by_cases hr : ∃ R, Constraint.ruleAt R s ∈ readCtx l.ctx
      · -- a rule at the slot: a node's
        obtain ⟨R, hR⟩ := hr
        obtain ⟨n₀, hn₀⟩ : ∃ n₀, Constraint.node s n₀ ∈ l.ctx := by
          rcases Ctx.mem_expand hR with h | ⟨u, n, hn, hr'⟩ | ⟨_, _, _, _, _, hr'⟩
          · exact absurd h (hnr.not_mem R s)
          · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_map,
              List.mem_flatMap] at hr'
            rcases hr' with hr' | ⟨F, -, hF⟩ | ⟨_, -, hr'⟩
            · cases hr'
              exact ⟨n, hn⟩
            · unfold Node.recordPremise at hF
              split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
                rcases hF with hF | hF <;> cases hF
            · cases hr'
          · cases hr'
        have hrule : hasRuleAt (readCtx l.ctx) s = true :=
          List.any_eq_true.mpr ⟨_, hR, by simp⟩
        -- the checker reads the origin off the slot's node, and each case adds what the leaf
        -- lacks
        obtain ⟨n₁, hn₁⟩ : ∃ n₁, (nodesAt l.ctx s).head? = some n₁ := by
          cases h : (nodesAt l.ctx s).head? with
          | some n₁ => exact ⟨n₁, rfl⟩
          | none =>
              have := mem_nodesAt_of_mem hn₀
              rw [List.head?_eq_none_iff.mp h] at this
              cases this
        have hn₁m : Constraint.node s n₁ ∈ l.ctx := mem_nodesAt (List.mem_of_mem_head? hn₁)
        have htab : tableSolveActionCases? registry table l.next l.ctx s A = none := by
          unfold tableSolveActionCases?
          split
          · rfl
          · simp [List.isEmpty_iff, List.ne_nil_of_mem (mem_nodesAt_of_mem hn₀)]
        have hcases : prunedCasesR registry refs D l.next l.ctx (.solveAction s A) =
            some ((nodeActionBranches registry l.next l.ctx n₁ A).filter
              fun br => !prunedCase registry br.2) := by
          have hob : l.ctx.expand.contains (Constraint.observed A s) = true :=
            List.contains_iff_mem.mpr hc
          simp only [prunedCasesR, hD.checkReductionFromG_eq, checkReductionFromR,
            CriteriaData.withTable, htab, Option.orElse_none, checkSolveActionReduction, hob,
            ite_true, hn₁, Option.map_some]
        refine (Option.isSome_iff_exists.mp (FormulaMoves.searchAccept_isSome hcases
          (FormulaMoves.progresses_filter (fun c hcase => ?_) _))).elim fun _ ha =>
            AttackerMoves.acceptedMoves_ne_nil_of_actionMoves (hmem hrule) ha hm
        obtain ⟨a, ha, hca⟩ := List.mem_filterMap.mp hcase
        split at hca
        · cases hca
        obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hca
        by_contra hnp
        obtain ⟨e, he, hne⟩ := hnot s n₁ hn₁m rfl a ha eqs heqs
        by_cases hee : e.1 = e.2
        · rw [hee, equated_self] at hne
          cases hne
        · -- the case adds the equation, which the leaf has, so it is equated
          have hk : Constraint.eqTerm e.1 e.2 ∈ readCtx l.ctx := by
            by_contra hkr
            refine hnp ?_
            simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel,
              List.take_left', List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
            refine ⟨Constraint.eqTerm e.1 e.2, List.mem_map.mpr ⟨e, List.mem_filter.mpr
              ⟨he, by simpa using hee⟩, rfl⟩, ?_⟩
            simp only [Constraint.eqTerm, Constraint.isNode] at hkr ⊢
            simp [hkr]
          rw [heq _ _ hk] at hne
          cases hne
      · -- no rule at the slot: its origin is a chase
        replace hr : ∀ R, Constraint.ruleAt R s ∉ readCtx l.ctx := fun R h => hr ⟨R, h⟩
        have hku : ∀ t, A ≠ .KU t := fun t h => hu (.inl ⟨hr, .inl ⟨t, h⟩⟩)
        exact acceptedMoves_ne_nil_of_actionWithoutStep hc hku hr htable hD hm
    · -- no step in the class: the class has no node
      rename_i hst
      have hs' : s' = s := by
        split at hcf
        · split at hcf
          · cases hcf
          · cases hcf
            rfl
        · cases hcf
      subst hs'
      refine hu (.inr fun t n hn hrep => ?_)
      have hmem := mem_withNodes_of_node (cert := cert) hn
      unfold View.stepAt at hst
      rw [Option.map_eq_none_iff, List.find?_eq_none] at hst
      refine hst (classRep (slotClasses (readCtx l.ctx)) t.val, n.rule, t,
        ⟨t, n.rule, paramPatterns n.rule n.σ⟩) ?_ (by simp [View.rep, View.of, hrep])
      simp only [View.of, View.instances, List.mem_map, List.mem_reverse]
      exact ⟨_, ⟨_, hmem, rfl⟩, rfl⟩
  · split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · cases hcf

/-! ## Two rules at one class of slots

A leaf whose two slots of one class have two rules fails the solved check
(`GraphFailure.twoRules`).  At one slot the checker's closer closes it.  At two slots the search
closes it by `nodeEq`, which the checker accepts with no case: the eager collision tier proposes
it (`nodeEqMoves`, `nodeEqMove?`), so the search has a move (`hasMove_of_twoRuleNodes`). -/

/-- **Two rules at one class, as the check reads them**: a leaf that fails the solved check with
two rules `R ≠ R'` at `#s` and `#t`, where the certificate has no instance of its own, has nodes
of them there, at two slots of one class. -/
theorem twoRules_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {R R' : GLawfulProtocolRule Sig} {s t : TimeMetaId} (hcert : cert.nodes = [])
    (h : firstFailure registry D lemmas ctx cert next = some (.graph (.twoRules R R' s t))) :
    ∃ n n', Constraint.node s n ∈ ctx ∧ Constraint.node t n' ∈ ctx ∧ n.rule ≠ n'.rule ∧
      classRep (slotClasses (readCtx ctx)) s.val = classRep (slotClasses (readCtx ctx)) t.val := by
  have h : classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) =
      some (.graph (.twoRules R R' s t)) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  rw [classFailure_eq] at h
  obtain ⟨g, hg, hge⟩ := Option.map_eq_some_iff.mp h
  cases hge
  obtain ⟨⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some hg
  simp only at hcf
  split at hcf
  · cases hcf
  rename_i hr
  split at hcf
  swap
  · split at hcf <;> cases hcf
  rename_i hR
  cases hcf
  obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
  -- a step of the view is a node's instance, of its slot's class
  have hstep : ∀ {r R u nd}, (r, R, u, nd) ∈ (View.of registry (readCtx ctx)
      (cert.withNodes ctx)).steps → ∃ n, Constraint.node u n ∈ ctx ∧ n.rule = R ∧
        r = classRep (slotClasses (readCtx ctx)) u.val := by
    intro r R u nd hx
    simp only [View.of, View.instances, List.mem_map, List.mem_reverse] at hx
    obtain ⟨⟨lr, u', c'⟩, ⟨a, ha, hae⟩, hrs⟩ := hx
    simp only [Prod.mk.injEq] at hae hrs
    obtain ⟨rfl, rfl, rfl⟩ := hae
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs
    obtain ⟨n, hn, hae⟩ := withNodes_node hcert ha
    obtain ⟨u, R, ps⟩ := a
    cases hae
    exact ⟨n, hn, rfl, rfl⟩
  obtain ⟨n, hn, rfl, rfl⟩ := hstep h₁
  obtain ⟨n', hn', rfl, hr₂⟩ := hstep h₂
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
  exact ⟨n, n', hn, hn', hR, hr.trans hr₂⟩

/-- Two nodes at two slots are a pair `nodeEq` compares. -/
theorem mem_nodePairs_of_mem {ctx : Ctx Sig} {s t : TimeMetaId} {n n' : Checker.Node Sig}
    (hst : s ≠ t) (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx) :
    (n, n') ∈ nodePairs ctx s t := by
  simp only [nodePairs, instancePairs, decide_eq_false hst, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨n, mem_nodesAt_of_mem hn,
    List.mem_map.mpr ⟨n', mem_nodesAt_of_mem hn', rfl⟩⟩

/-- **Two nodes at two slots of one class, with two rules**: the checker's `nodeEq` closes the
branch, with no case. -/
theorem checkNodeEqReduction_of_twoRules {next : Supply} {ctx : Ctx Sig} {s t : TimeMetaId}
    {n n' : Checker.Node Sig}
    (hcls : classRep (slotClasses (readCtx ctx)) s.val = classRep (slotClasses (readCtx ctx)) t.val)
    (hst : s ≠ t) (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx)
    (hne : n.rule ≠ n'.rule) : checkNodeEqReduction next ctx s t = some [] := by
  have hp := mem_nodePairs_of_mem hst hn hn'
  rw [slotClasses_readCtx] at hcls
  have hc : (decide (s = t) ||
      classRep (slotClasses ctx) s.val == classRep (slotClasses ctx) t.val) = true := by
    simp [hcls]
  unfold checkNodeEqReduction
  simp only [hc, ↓reduceIte]
  split
  · rename_i h
    rw [h] at hp
    cases hp
  · have hall : (nodePairs ctx s t).all (fun p => decide (p.1.rule = p.2.rule)) = false :=
      List.all_eq_false.mpr ⟨_, hp, by simpa using hne⟩
    unfold nodeEqBranches
    simp only [hall, Bool.false_eq_true, ↓reduceIte]

/-- **The collision moves propose `nodeEq`** on two nodes of different rules at a pair of
instances of one step. -/
theorem nodeEq_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {s t : TimeMetaId} {n n' : Checker.Node Sig}
    (hpair : (s, t) ∈ identifiedInstances (readCtx ctx)) (hst : s ≠ t)
    (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx)
    (hne : n.rule ≠ n'.rule) : Reduction.nodeEq s t ∈ collisionMoves registry ctx next b := by
  have hp := mem_nodePairs_of_mem hst hn hn'
  have hmem : Reduction.nodeEq s t ∈ nodeEqMoves registry ctx := by
    refine nodeEq_mem_nodeEqMoves hpair ?_
    unfold nodeEqMove?
    split
    · rename_i h
      rw [h] at hp
      cases hp
    · have hall : (nodePairs ctx s t).all (fun p => decide (p.1.rule = p.2.rule)) = false :=
        List.all_eq_false.mpr ⟨_, hp, by simpa using hne⟩
      simp [hall]
  unfold collisionMoves
  simp only [List.mem_append]
  exact .inl (.inl (.inr hmem))

/-- **Two nodes of one class of slots, with two rules, give a move**: `nodeEq` on them, in the
order of their slots' numbers, which the eager collision tier proposes and the checker accepts
with no case. -/
theorem hasMove_of_twoRuleNodes {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {s t : TimeMetaId} {n n' : Checker.Node Sig} (hlt : s.val < t.val)
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val =
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hn : Constraint.node s n ∈ l.ctx) (hn' : Constraint.node t n' ∈ l.ctx)
    (hne : n.rule ≠ n'.rule) : HasMove registry refs D l := by
  have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  have hpair := mem_identifiedInstances_of_lt (X := readCtx l.ctx)
    (by rw [readCtx_idem]; exact ruleAt_mem_readCtx hn)
    (by rw [readCtx_idem]; exact ruleAt_mem_readCtx hn') hlt (by rw [readCtx_idem]; exact hcls)
  unfold HasMove
  exact acceptedMoves_ne_nil_of_collision (cases := [])
    (nodeEq_mem_collisionMoves hpair hst hn hn' hne)
    (by simp [collisionCases, prunedCasesR, checkReductionFromG, checkReductionFromR,
      checkReductionFrom, checkNodeEqReduction_of_twoRules hcls hst hn hn' hne])

/-- **Two rules at one class of slots have a move**, the leaf's steps all nodes.  At one slot
the closer closes the leaf (`SolvedForm.rule_eq_of_leafCloses`), so it is not open; at two, `nodeEq`
on the two nodes (`hasMove_of_twoRuleNodes`). -/
theorem hasMove_of_twoRules {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {R R' : GLawfulProtocolRule Sig} {s t : TimeMetaId} (hopen : leafCloses registry l.ctx = false)
    (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next =
      some (.graph (.twoRules R R' s t))) :
    HasMove registry refs D l := by
  obtain ⟨n, n', hn, hn', hne, hcls⟩ := twoRules_of_firstFailure hcert hff
  rcases Nat.lt_trichotomy s.val t.val with hlt | heq | hlt
  · exact hasMove_of_twoRuleNodes hlt hcls hn hn' hne
  · have hst : s = t := by cases s; cases t; simp_all
    subst hst
    exact absurd (rule_eq_of_leafCloses hopen (ruleAt_mem_readCtx hn) (ruleAt_mem_readCtx hn'))
      hne
  · exact hasMove_of_twoRuleNodes hlt hcls.symm hn' hn (Ne.symm hne)

/-! ## A negated ordering left undecided, and an action at a slot without a step -/

/-- **A negated ordering the check finds undecided**: the leaf's expansion has it, keeps its two
slots in two classes, and orders them neither way.  Only the layout's condition reports it. -/
theorem notBefore_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {i j : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.graph (.notBefore i j))) :
    Constraint.formula (.atom false (.tLt i j)) ∈ readCtx ctx ∧
      classRep (slotClasses (readCtx ctx)) i.val ≠ classRep (slotClasses (readCtx ctx)) j.val ∧
      before (readCtx ctx) j i = false ∧ before (readCtx ctx) i j = false := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [equationFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [classFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨g, hg, h'⟩ := htv
    cases h'
    obtain ⟨_, -, hp⟩ := List.exists_of_findSome?_eq_some hg
    repeat' split at hp
    all_goals cases hp
  · rw [layoutFailure_eq] at htv
    obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some htv
    split at hcv
    · split at hcv
      · cases hcv
      · rename_i hund
        cases hcv
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hund
        exact ⟨hc, hund.1.1, hund.1.2, hund.2⟩
    · cases hcv
  · simp only [instanceFailure] at htv
    rcases orElse_eq_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [explainedFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [formulaFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [pairingFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure_eq, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · rw [orderFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

/-- **An action the check finds at a slot without a step**: the leaf's expansion observes it,
it is no `KU`, and the class of its slot has no step.  Only the condition on observed actions
reports it. -/
theorem actionWithoutStep_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {A : GActionPattern Sig} {s : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next =
      some (.goal (.action (.actionWithoutStep A s)))) :
    Constraint.observed A s ∈ readCtx ctx ∧ (∀ t, A ≠ .KU t) ∧
      (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepAt s = none := by
  unfold firstFailure at h
  obtain ⟨t, ht, htv⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [equationFailure, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [classFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · rw [layoutFailure_eq] at htv
    obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some htv
    split at hcv
    · split at hcv <;> cases hcv
    · cases hcv
  · simp only [instanceFailure] at htv
    rcases orElse_eq_some htv with h1 | h2
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some h1
      cases c <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
    · obtain ⟨_, -, h3⟩ := List.exists_of_findSome?_eq_some h2
      obtain ⟨_, -, h4⟩ := List.exists_of_findSome?_eq_some h3
      split at h4 <;> cases h4
  · simp only [supplyFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [actionFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨g, hg, h'⟩ := htv
    cases h'
    obtain ⟨c, hc, hcv⟩ := List.exists_of_findSome?_eq_some hg
    split at hcv
    · rename_i A' s'
      split at hcv
      · split at hcv <;> cases hcv
      · rename_i hstep
        cases A' with
        | KU _ => (repeat' split at hcv) <;> cases hcv
        | _ =>
            cases hcv
            exact ⟨hc, fun _ => nofun, hstep⟩
    · split at hcv <;> (repeat' split at hcv) <;> cases hcv
    · cases hcv
  · simp only [explainedFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · simp only [formulaFailure_eq, Option.map_eq_some_iff] at htv
    obtain ⟨_, -, h'⟩ := htv; cases h'
  · obtain ⟨t', ht', htv'⟩ := firstOf_eq_some htv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [pairingFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
    · simp only [mergeFailure_eq, Option.map_eq_some_iff] at htv'
      obtain ⟨_, -, h'⟩ := htv'; cases h'
    · rw [orderFailure_eq] at htv'
      split at htv'
      · cases htv'
      · obtain ⟨_, -, h'⟩ := Option.map_eq_some_iff.mp htv'; cases h'
  · simp only at htv
    split at htv <;> cases htv

/-- **A slot whose class has no step in the check's view has no rule in the expansion**, at a
leaf that records every step as a node (`NoRule`): a rule of the expansion at the slot is the
record of a node there, whose instance the view reads, in the slot's class. -/
theorem ruleAt_not_mem_of_stepAt {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {s : TimeMetaId} (hr : NoRule ctx)
    (h : (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepAt s = none) :
    ∀ R, Constraint.ruleAt R s ∉ readCtx ctx := by
  intro R hR
  rcases Ctx.mem_expand hR with hR | ⟨u, n, hn, hR⟩ | ⟨_, _, _, _, -, he⟩
  · exact hr.not_mem R s hR
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      Constraint.ruleAt.injEq] at hR
    rcases hR with ⟨-, rfl⟩ | ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · -- the node's instance is a step of the view, in the slot's class
      have hmem : (⟨s, n.rule, paramPatterns n.rule n.σ⟩ : SolvedForm.Node Sig) ∈
          (cert.withNodes ctx).nodes := by
        simp only [Certificate.withNodes, List.mem_append, List.mem_reverse, List.mem_filterMap]
        exact .inr ⟨_, hn, rfl⟩
      unfold View.stepAt at h
      rw [Option.map_eq_none_iff, List.find?_eq_none] at h
      refine h (classRep (slotClasses (readCtx ctx)) s.val, n.rule, s,
        ⟨s, n.rule, paramPatterns n.rule n.σ⟩) ?_ (by simp [View.rep, View.of])
      simp only [View.of, View.instances, List.mem_map, List.mem_reverse]
      exact ⟨_, ⟨_, hmem, rfl⟩, rfl⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · cases he

/-- **The first nodes at a chain's slots carry `KD` at its positions** (`AttackerMoves.ChainAtKD`),
at a leaf whose chains run between positions of its nodes that carry `KD` (`ChainsAtKD`) and that
the leaf test leaves open.  The nodes at one slot are then of one rule
(`AttackerMoves.ruleAt_unique_of_leafCloses`), and whether a node carries `KD` at a position
depends on its rule alone. -/
theorem chainAtKD_of_leafCloses {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {s : TimeMetaId}
    {k : Nat} {t : TimeMetaId} {l : Nat} (hcl : leafCloses registry ctx = false)
    (hk : ChainsAtKD ctx) (hc : Constraint.chain s k t l ∈ ctx) :
    AttackerMoves.ChainAtKD ctx s k t l := by
  -- the first node at a slot with a node is of that node's rule
  have hhead : ∀ u (n : Checker.Node Sig), Constraint.node u n ∈ ctx →
      ∃ n₀, (nodesAt ctx u).head? = some n₀ ∧ n₀.rule = n.rule := fun u n hn => by
    cases h : nodesAt ctx u with
    | nil =>
        have := mem_nodesAt_of_mem hn
        rw [h] at this
        cases this
    | cons n₀ ns =>
        refine ⟨n₀, rfl, ?_⟩
        have h₀ : Constraint.node u n₀ ∈ ctx := mem_nodesAt (h ▸ List.mem_cons_self)
        exact AttackerMoves.ruleAt_unique_of_leafCloses hcl
          (AttackerMoves.mem_readCtx_of_record (c := .ruleAt n.rule u) hn (by simp [Node.record]))
          (AttackerMoves.mem_readCtx_of_record (c := .ruleAt n₀.rule u) h₀
            (by simp [Node.record]))
  obtain ⟨⟨n, hn, a, ha⟩, m, hm, u, hu⟩ := hk s k t l hc
  obtain ⟨n₀, hn₀, hr⟩ := hhead s n hn
  obtain ⟨m₀, hm₀, hr'⟩ := hhead t m hm
  refine ⟨a.subst n₀.σ, u.subst m₀.σ, ?_, ?_⟩
  · simp [hn₀, Node.conclusion?, hr, ha, GFactPattern.subst]
  · simp [hm₀, Node.premise?, hr', hu, GFactPattern.subst]

/-- **The leaf places every `KU` the check reports unexplained** (`AttackerMoves.KUPlaced`), at a
leaf that records every step as a node (`NoRule`).  The check reads the constraints of the
expansion first: a `KU` or an `In` in a state, or a `KU` or a `K` logged at a slot without a
step, where the expansion then records no rule (`ruleAt_not_mem_of_stepAt`).  It then reads the
premises of the steps.  The certificate has no instance of its own (`certificateOf_nodes`), so a
step is a node of the leaf (`withNodes_node`), whose record places its `KU` and `In` premises in a
state at its slot (`Node.recordPremise`). -/
theorem kuPlaced_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hr : NoRule l.ctx)
    (h : leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.unexplained (.KU t) s))))) :
    AttackerMoves.KUPlaced l t s := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure h
  have hcert := certificateOf_nodes hc
  have he := AttackerMoves.explainedFailure_of_firstFailure hff
  -- a slot without a step has no rule in the expansion
  have hnr : ∀ u, ¬((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepAt u).isSome =
      true → hasRuleAt (readCtx l.ctx) u = false := fun u hu => by
    refine Bool.eq_false_iff.mpr fun h' => ?_
    obtain ⟨c, hcm, hcv⟩ := List.any_eq_true.mp h'
    cases c with
    | ruleAt R u' =>
        simp only [decide_eq_true_eq] at hcv
        subst hcv
        exact ruleAt_not_mem_of_stepAt hr (by simpa using hu) R hcm
    | _ => cases hcv
  rw [explainedFailure_eq] at he
  dsimp only at he
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
  cases hfe
  rcases AttackerMoves.orElse_eq_some' hf with h1 | h2
  · -- a constraint of the expansion
    obtain ⟨c, hcm, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | factInState G s' =>
        cases G <;> simp only at hcv <;> (repeat' split at hcv) <;>
          first
            | (cases hcv; done)
            | (cases hcv; exact .inl hcm)
            | (cases hcv; exact .inr (.inl hcm))
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a with
            | action A s' =>
                cases A <;> (try simp only at hcv) <;> (repeat' split at hcv) <;>
                  first
                    | (cases hcv; done)
                    | (cases hcv; exact .inr (.inr (.inl ⟨hcm, hnr _ (by assumption)⟩)))
                    | (cases hcv; exact .inr (.inr (.inr ⟨hcm, hnr _ (by assumption)⟩)))
            | _ => simp at hcv
        | _ => cases hcv
    | chain _ _ _ _ =>
        dsimp only at hcv
        split at hcv <;> cases hcv
    | _ => cases hcv
  · -- a premise of a step, which is a node of the leaf
    obtain ⟨e, he, h3⟩ := List.exists_of_findSome?_eq_some h2
    obtain ⟨⟨F, i⟩, hFi, h4⟩ := List.exists_of_findSome?_eq_some h3
    obtain ⟨P, hP, hPF⟩ := List.mem_map.mp
      (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hFi))
    obtain ⟨r, hst⟩ := View.mem_steps_of_mem_distinctSteps he
    simp only [View.of, View.instances, List.mem_map, List.mem_reverse] at hst
    obtain ⟨⟨R, u, n⟩, ⟨n', hn', hn'e⟩, hrn⟩ := hst
    simp only [Prod.mk.injEq] at hn'e hrn
    obtain ⟨rfl, rfl, rfl⟩ := hn'e
    obtain ⟨-, hR, hs, hn⟩ := hrn
    obtain ⟨nn, hnn, hn'e⟩ := withNodes_node hcert hn'
    obtain ⟨s', R', ps⟩ := n'
    cases hn'e
    obtain ⟨u, R, n⟩ := e
    dsimp only at hR hs hn hP hPF h4
    subst hR hs hn
    -- the premise under the node's substitution, which its record places in a state
    have hPσ : P.subst nn.σ = F := (GFactPattern.subst_congr P fun m hm =>
      inst_of_paramPatterns (Node.mem_params_of_premise (n := nn) hP m hm)).symm.trans hPF
    have hmem : Constraint.factInState F s' ∈ readCtx l.ctx := by
      refine AttackerMoves.mem_readCtx_of_record hnn ?_
      simp only [Node.record, Node.premises, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_map]
      refine .inr (.inl ⟨F, ⟨P, hP, hPσ⟩, ?_⟩)
      cases F <;> simp [Node.recordPremise]
    cases F <;> simp only at h4 <;> (repeat' split at h4) <;>
      first
        | (cases h4; done)
        | (cases h4; exact .inl hmem)
        | (cases h4; exact .inr (.inl hmem))

/-- **The leaf places every `KD` the check reports unexplained in a state at its slot.**  The
check reads the constraints of the expansion first, where the `KD` is in a state, and then the
premises of the steps.  The certificate has no instance of its own (`certificateOf_nodes`), so a
step is a node of the leaf (`withNodes_node`), whose record places its premises in a state at its
slot (`Node.recordPremise`). -/
theorem kdPlaced_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : leafFailure registry refs D lemmas l =
      .ok (some (.goal (.attacker (.unexplained (.KD t) s))))) :
    Constraint.factInState (.KD t) s ∈ readCtx l.ctx := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure h
  have hcert := certificateOf_nodes hc
  have he := AttackerMoves.explainedFailure_of_firstFailure hff
  rw [explainedFailure_eq] at he
  dsimp only at he
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
  cases hfe
  rcases AttackerMoves.orElse_eq_some' hf with h1 | h2
  · -- a constraint of the expansion
    obtain ⟨c, hcm, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | factInState G s' =>
        cases G <;> simp only at hcv <;> (repeat' split at hcv) <;>
          first
            | (cases hcv; done)
            | (cases hcv; exact hcm)
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a with
            | action A s' =>
                -- a logged `KU` or `K` is reported as a `KU`
                cases A <;> (try simp only at hcv) <;> (repeat' split at hcv) <;> cases hcv
            | _ => simp at hcv
        | _ => cases hcv
    | chain _ _ _ _ =>
        dsimp only at hcv
        split at hcv <;> cases hcv
    | _ => cases hcv
  · -- a premise of a step, which is a node of the leaf
    obtain ⟨e, he, h3⟩ := List.exists_of_findSome?_eq_some h2
    obtain ⟨⟨F, i⟩, hFi, h4⟩ := List.exists_of_findSome?_eq_some h3
    obtain ⟨P, hP, hPF⟩ := List.mem_map.mp
      (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hFi))
    obtain ⟨r, hst⟩ := View.mem_steps_of_mem_distinctSteps he
    simp only [View.of, View.instances, List.mem_map, List.mem_reverse] at hst
    obtain ⟨⟨R, u, n⟩, ⟨n', hn', hn'e⟩, hrn⟩ := hst
    simp only [Prod.mk.injEq] at hn'e hrn
    obtain ⟨rfl, rfl, rfl⟩ := hn'e
    obtain ⟨-, hR, hs, hn⟩ := hrn
    obtain ⟨nn, hnn, hn'e⟩ := withNodes_node hcert hn'
    obtain ⟨s', R', ps⟩ := n'
    cases hn'e
    obtain ⟨u, R, n⟩ := e
    dsimp only at hR hs hn hP hPF h4
    subst hR hs hn
    -- the premise under the node's substitution, which its record places in a state
    have hPσ : P.subst nn.σ = F := (GFactPattern.subst_congr P fun m hm =>
      inst_of_paramPatterns (Node.mem_params_of_premise (n := nn) hP m hm)).symm.trans hPF
    have hmem : Constraint.factInState F s' ∈ readCtx l.ctx := by
      refine AttackerMoves.mem_readCtx_of_record hnn ?_
      simp only [Node.record, Node.premises, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_map]
      refine .inr (.inl ⟨F, ⟨P, hP, hPσ⟩, ?_⟩)
      cases F <;> simp [Node.recordPremise]
    cases F <;> simp only at h4 <;> (repeat' split at h4) <;>
      first
        | (cases h4; done)
        | (cases h4; exact hmem)

/-! ## Eager substitution leaves no consumption of a fresh name to restate

Where the search substitutes a context's definitions as soon as it has them
(`CriteriaData.eagerSubstitution`), a leaf at which it has no move has no definition left to
substitute: the substitution is the search's first tier (`substitutionMove?`).  A consumption of
a fresh name that the leaf records under a pattern its definitions change mentions a defined
metavariable `?x`.  Where a node records the consumption, its instance mentions `?x`: a node
that takes a fresh name has an instance that covers its rule's parameters, at every context the
checker reaches (`Reached.takersCover`).  Then either the substitution of `?x`'s definition `t`
is pending, a move, or `?x` is a sorted metavariable defined as an application, which the closers
close (`leafCloses_of_sort`). -/

/-- A pattern that its definitions change has a defined metavariable. -/
theorem exists_hasDef_of_resolveN_ne {defs : List (TermMetaId × Sig.GTermPattern)}
    {p : Sig.GTermPattern} {k : Nat} (h : resolveN defs k p ≠ p) :
    ∃ x ∈ p.metas, hasDef defs x = true := by
  refine Classical.byContradiction fun hno => h (resolveN_of_fixed ?_ k)
  refine subst_eq_self p fun m hm => defsSubst_of_hasDef_eq_false ?_
  exact Bool.eq_false_iff.mpr fun hd => hno ⟨m, hm, hd⟩

/-- A defined metavariable's definition is among the definitions. -/
theorem mem_defs_of_hasDef {defs : List (TermMetaId × Sig.GTermPattern)} {x : TermMetaId}
    (h : hasDef defs x = true) : (x, defsSubst defs x) ∈ defs := by
  unfold hasDef at h
  obtain ⟨d, hd, hdx⟩ := List.any_eq_true.mp h
  unfold defsSubst
  cases hf : defs.find? (fun d => d.1 == x) with
  | none => exact absurd (List.find?_eq_none.mp hf d hd) (by simpa using hdx)
  | some e =>
      have he := List.mem_of_find?_eq_some hf
      have hex := List.find?_some hf
      obtain ⟨a, b⟩ := e
      simp only [beq_iff_eq] at hex
      subst hex
      exact he

/-- A defined metavariable is no metavariable of its definition: the definitions have no
cycle. -/
theorem not_mem_metas_defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) {x : TermMetaId} (h : hasDef defs x = true) :
    x ∉ (defsSubst defs x).metas :=
  fun hx => hac x (Relation.TransGen.single ⟨h, hx⟩)

/-- A definition reads one equation of the context, in one orientation or the other. -/
theorem orientWith_eq_some {defs : List (TermMetaId × Sig.GTermPattern)}
    {p : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (h : orientWith defs p = some d) : p = (.metaVar d.1, d.2) ∨ p = (d.2, .metaVar d.1) := by
  obtain ⟨a, b⟩ := p
  unfold orientWith at h
  split at h <;> (repeat' split at h) <;> first | (cases h; done) | (cases h; simp_all)

/-- The definitions read off a list of equations, after those already read, are those, or
definitions of equations of the list. -/
theorem mem_foldl_addDef :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern)) (defs : List (TermMetaId × Sig.GTermPattern))
      (d : TermMetaId × Sig.GTermPattern), d ∈ ps.foldl addDef defs →
      d ∈ defs ∨ ((.metaVar d.1 : Sig.GTermPattern), d.2) ∈ ps ∨ (d.2, .metaVar d.1) ∈ ps
  | [], defs, d, h => .inl h
  | p :: ps, defs, d, h => by
      rw [List.foldl_cons] at h
      rcases mem_foldl_addDef ps _ d h with h | h | h
      · unfold addDef at h
        split at h
        · exact .inl h
        · rename_i d' hd'
          split at h
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | h
            · rcases orientWith_eq_some hd' with rfl | rfl
              · exact .inr (.inl List.mem_cons_self)
              · exact .inr (.inr List.mem_cons_self)
            · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · exact .inr (.inr (List.mem_cons_of_mem _ h))

/-- **A definition of a context is one of its equations**, below the symbols at which the
carrier normalizes argument-wise (`ctxEqPairs`), in one orientation or the other. -/
theorem mem_ctxEqPairs_of_mem_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : (x, t) ∈ ctxDefs T ctx) :
    (.metaVar x, t) ∈ ctxEqPairs T ctx ∨ (t, .metaVar x) ∈ ctxEqPairs T ctx := by
  unfold ctxDefs at h
  rcases mem_foldl_addDef _ [] _ h with h | h | h
  · cases h
  · exact .inl (List.mem_reverse.mp h)
  · exact .inr (List.mem_reverse.mp h)

/-- A metavariable of a pattern makes `patAnyMeta` hold of it. -/
theorem patAnyMeta_of_mem {x : TermMetaId} :
    ∀ p : Sig.GTermPattern, x ∈ p.metas → patAnyMeta (· == x) p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; simp at h; subst h; simp [patAnyMeta]
  | fresh _ | const _ => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at h
      obtain ⟨a, ha, hx⟩ := h
      have key : ∀ as : List Sig.GTermPattern, a ∈ as → patAnyMetaList (· == x) as = true := by
        intro as has
        induction as with
        | nil => cases has
        | cons b bs ihb =>
            simp only [patAnyMetaList, Bool.or_eq_true]
            rcases List.mem_cons.mp has with rfl | has
            · exact .inl (ih _ ha hx)
            · exact .inr (ihb has)
      simpa [patAnyMeta] using key args ha

/-- A metavariable of a pattern of a list makes `patAnyMetaList` hold of it. -/
theorem patAnyMetaList_of_mem {x : TermMetaId} :
    ∀ (as : List Sig.GTermPattern) (a : Sig.GTermPattern), a ∈ as → x ∈ a.metas →
      patAnyMetaList (· == x) as = true
  | [], _, h, _ => by cases h
  | b :: bs, a, h, hx => by
      simp only [patAnyMetaList, Bool.or_eq_true]
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl (patAnyMeta_of_mem _ hx)
      · exact .inr (patAnyMetaList_of_mem bs a h hx)

/-- `patAnyMeta` holds of a stronger test where it holds of a weaker one. -/
theorem patAnyMeta_mono {p q : TermMetaId → Bool} (hpq : ∀ m, p m = true → q m = true) :
    ∀ a : Sig.GTermPattern, patAnyMeta p a = true → patAnyMeta q a = true := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar m => simpa [patAnyMeta] using hpq m
  | fresh _ | const _ => simp [patAnyMeta]
  | func f args ih =>
      have key : ∀ as : List Sig.GTermPattern, (∀ b ∈ as, b ∈ args) →
          patAnyMetaList p as = true → patAnyMetaList q as = true := by
        intro as has
        induction as with
        | nil => simp [patAnyMetaList]
        | cons b bs ihb =>
            simp only [patAnyMetaList, Bool.or_eq_true]
            rintro (h | h)
            · exact .inl (ih b (has b List.mem_cons_self) h)
            · exact .inr (ihb (fun c hc => has c (List.mem_cons_of_mem _ hc)) h)
      simpa [patAnyMeta] using key args (fun _ h => h)

theorem patAnyMetaList_mono {p q : TermMetaId → Bool} (hpq : ∀ m, p m = true → q m = true) :
    ∀ as : List Sig.GTermPattern, patAnyMetaList p as = true → patAnyMetaList q as = true
  | [], h => h
  | b :: bs, h => by
      simp only [patAnyMetaList, Bool.or_eq_true] at h ⊢
      exact h.imp (patAnyMeta_mono hpq b) (patAnyMetaList_mono hpq bs)

/-- With `?x` replaced by a term without it, a pattern mentions `?x` no more. -/
theorem not_mem_metas_subst_substAt {x : TermMetaId} {t : Sig.GTermPattern} (hxt : x ∉ t.metas)
    (p : Sig.GTermPattern) : x ∉ (p.subst (substAt x t)).metas := by
  intro hx
  obtain ⟨m, -, hm⟩ := exists_of_mem_metas_subst (substAt x t) p hx
  unfold substAt at hm
  split at hm
  · exact hxt hm
  · rename_i hne
    simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
    exact hne hm.symm

/-- A pattern that mentions `?x` changes when `?x` is replaced by a term without it. -/
theorem subst_substAt_ne {x : TermMetaId} {t : Sig.GTermPattern} (hxt : x ∉ t.metas)
    {p : Sig.GTermPattern} (hx : x ∈ p.metas) : p.subst (substAt x t) ≠ p := by
  intro h
  apply not_mem_metas_subst_substAt hxt p
  rw [h]
  exact hx

/-- A list with a member a function moves is no fixed point of the function's map. -/
theorem map_ne_self_of_mem {α : Type} {f : α → α} {l : List α} {a : α} (ha : a ∈ l)
    (hf : f a ≠ a) : l.map f ≠ l := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
      intro h
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf h.1
      · exact ih ha h.2

/-- `formulaAnyMeta` holds of a stronger test where it holds of a weaker one. -/
theorem formulaAnyMeta_mono {p q : TermMetaId → Bool} (hpq : ∀ m, p m = true → q m = true) :
    ∀ φ : NNFFormula Sig, formulaAnyMeta p φ = true → formulaAnyMeta q φ = true
  | .tt, h | .ff, h => by simp [formulaAnyMeta] at h
  | .atom _ (.action (.Fresh a) _), h | .atom _ (.action (.K a) _), h
  | .atom _ (.action (.KU a) _), h => by
      simp only [formulaAnyMeta] at h ⊢
      exact patAnyMeta_mono hpq a h
  | .atom _ (.action (.ProtoAction _ as) _), h => by
      simp only [formulaAnyMeta] at h ⊢
      exact patAnyMetaList_mono hpq as h
  | .atom _ (.mEq a b), h => by
      simp only [formulaAnyMeta, Bool.or_eq_true] at h ⊢
      exact h.imp (patAnyMeta_mono hpq a) (patAnyMeta_mono hpq b)
  | .atom _ (.tLt _ _), h | .atom _ (.tEq _ _), h => by simp [formulaAnyMeta] at h
  | .and l r, h | .or l r, h => by
      simp only [formulaAnyMeta, Bool.or_eq_true] at h ⊢
      exact h.imp (formulaAnyMeta_mono hpq l) (formulaAnyMeta_mono hpq r)
  | .allM _ _ b, h | .exM _ _ b, h | .allT _ b, h | .exT _ b, h => by
      simp only [formulaAnyMeta] at h ⊢
      exact formulaAnyMeta_mono hpq b h

/-- `constraintAnyMeta` holds of a stronger test where it holds of a weaker one. -/
theorem constraintAnyMeta_mono {p q : TermMetaId → Bool} (hpq : ∀ m, p m = true → q m = true) :
    ∀ c : Constraint Sig, constraintAnyMeta p c = true → constraintAnyMeta q c = true := by
  intro c h
  cases c with
  | formula φ => exact formulaAnyMeta_mono hpq φ h
  | frPremise a _ => exact patAnyMeta_mono hpq a h
  | termCondition cond => cases cond <;> exact patAnyMeta_mono hpq _ h
  | irreducible a => exact patAnyMeta_mono hpq a h
  | irreducibleAC a => exact patAnyMeta_mono hpq a h
  | factInState F _ | premiseAt F _ | conclusionAt F _ =>
      cases F <;> simp only [constraintAnyMeta] at h ⊢ <;>
        first | exact patAnyMeta_mono hpq _ h | exact patAnyMetaList_mono hpq _ h
  | node _ n => exact patAnyMetaList_mono hpq _ h
  | ruleAt _ _ | edge _ _ _ _ | chain _ _ _ _ => exact h

/-- **A context's definitions define each metavariable once**: `addDef` adds a definition only of
a metavariable without one. -/
theorem ctxDefs_nodup (T : GTheory Sig) (ctx : Ctx Sig) :
    ((ctxDefs T ctx).map Prod.fst).Nodup := by
  have key : ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (defs.map Prod.fst).Nodup → ((ps.foldl addDef defs).map Prod.fst).Nodup := by
    intro ps
    induction ps with
    | nil => exact fun _ h => h
    | cons e ps ih =>
        intro defs h
        refine ih _ ?_
        unfold addDef
        split
        · exact h
        · rename_i d _
          split
          · exact h
          · rename_i hc
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
            rw [List.map_cons]
            refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
            obtain ⟨d', hd', hd'e⟩ := List.mem_map.mp hm
            have hd1 : hasDef defs d.1 = true := List.any_eq_true.mpr ⟨d', hd', by simp [hd'e]⟩
            rw [hc.1] at hd1
            cases hd1
  exact key _ [] List.nodup_nil

/-- **A metavariable has one definition among a context's.** -/
theorem eq_of_mem_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t u : Sig.GTermPattern} (ht : (x, t) ∈ ctxDefs T ctx) (hu : (x, u) ∈ ctxDefs T ctx) :
    t = u := by
  have := List.inj_on_of_nodup_map (ctxDefs_nodup T ctx) ht hu rfl
  simpa using this

/-- **The substitution of a pending definition is a move**: where the search substitutes
definitions, `(x, t)` is a definition it substitutes (`substitutable`), and a constraint of the
context other than that definition's equation mentions `?x` and changes when `?x` is replaced,
the substitution move offers something (`substitutionMove?`). -/
theorem substitutionMove?_isSome {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} (he : D.eagerSubstitution = true) {x : TermMetaId}
    {t : Sig.GTermPattern} (hs : (x, t) ∈ substitutable registry ctx)
    (hd : (x, t) ∈ ctxDefs registry.theory ctx) (hxt : x ∉ t.metas)
    {c : Constraint Sig} (hc : c ∈ ctx) (hdef : definesIn x t c = false)
    (hxc : constraintAnyMeta (· == x) c = true)
    (hch : Constraint.substitute registry.theory x t c ≠ c) :
    (substitutionMove? registry D ctx next).isSome = true := by
  -- the definition of `?x` the search substitutes is `t`
  have hsub : ∀ u, (x, u) ∈ substitutable registry ctx → u = t := fun u hu => by
    have hu' : (x, u) ∈ ctxDefs registry.theory ctx := by
      unfold substitutable at hu
      split at hu
      · cases hu
      · exact (List.mem_filter.mp hu).1
    exact eq_of_mem_ctxDefs hu' hd
  -- the checker substitutes `t` for `?x`, and the case changes the context
  have hcs : ∃ c', checkSubstituteReduction registry next ctx x t = some [c'] ∧ c'.2 ≠ ctx := by
    unfold checkSubstituteReduction
    have hxt' : t.metas.contains x = false := by simpa using hxt
    simp only [hxt', Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨_, rfl, map_ne_self_of_mem hc hch⟩
    · have hpair : ((ctxEqPairs registry.theory ctx).any fun e =>
          decide (e = (.metaVar x, t)) || decide (e = (t, .metaVar x))) = true := by
        rcases mem_ctxEqPairs_of_mem_ctxDefs hd with h | h
        · exact List.any_eq_true.mpr ⟨_, h, by simp⟩
        · exact List.any_eq_true.mpr ⟨_, h, by simp⟩
      simp only [hpair, ↓reduceIte]
      refine ⟨_, rfl, fun h => ?_⟩
      have := congrArg List.length h
      simp [Supply.case] at this
  obtain ⟨c', hc', hc'ne⟩ := hcs
  unfold substitutionMove?
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  generalize substitutable registry ctx = defs at hs hsub ⊢
  cases defs with
  | nil => cases hs
  | cons d ds =>
    dsimp only
    split
    · -- the context mentions a defined metavariable outside its defining equation: `?x`
      rename_i hcond
      exfalso
      simp only [Bool.not_eq_true', List.any_eq_false] at hcond
      refine hcond c hc (constraintAnyMeta_mono (fun m hm => ?_) c hxc)
      simp only [beq_iff_eq] at hm
      subst hm
      split
      · -- the definition found is the one of `?x`, which is `t`
        rename_i y u hf
        have hyx : y = m := by simpa using List.find?_some hf
        subst hyx
        rw [hsub u (List.mem_of_find?_eq_some hf)]
        simp [hdef]
      · rename_i hf
        exact absurd (List.find?_eq_none.mp hf _ hs) (by simp)
    · refine List.findSome?_isSome_iff.mpr ⟨(x, t), List.mem_reverse.mpr hs, ?_⟩
      dsimp only
      split
      · rename_i hcond
        exfalso
        simp only [Bool.not_eq_true', List.any_eq_false] at hcond
        exact hcond c hc (by simp [hdef, hxc])
      · rw [hc']
        simp [hc'ne]

/-- **Where the substitution move offers something, the search has a move**: it takes it
first and alone, and its data apply no destructor. -/
theorem acceptedMoves_ne_nil_of_substitutionMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : (substitutionMove? registry D ctx next).isSome = true) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  unfold acceptedMoves rankedMoves
  rw [hm]
  simp [FormulaMoves.dck_of_substitutionMove? hm]

/-- The constraints of the expansion that record a consumption of a fresh name: a consumption the
context records, or the premise of one of its nodes. -/
theorem frPremise_of_mem_readCtx {ctx : Ctx Sig} {p : Sig.GTermPattern} {u : TimeMetaId}
    (h : Constraint.frPremise p u ∈ readCtx ctx) :
    Constraint.frPremise p u ∈ ctx ∨
      ∃ n, Constraint.node u n ∈ ctx ∧ GFactPattern.Fr p ∈ n.premises := by
  rcases Ctx.mem_expand h with h | ⟨s, n, hn, hr⟩ | ⟨_, _, _, _, _, h⟩
  · exact .inl h
  · right
    simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
      List.mem_map, false_or] at hr
    rcases hr with ⟨F, hF, hFr⟩ | ⟨_, _, h⟩
    · unfold Node.recordPremise at hFr
      split at hFr
      · simp only [List.mem_cons, Constraint.frPremise.injEq, reduceCtorEq, List.not_mem_nil,
          or_false, false_or] at hFr
        obtain ⟨rfl, rfl⟩ := hFr
        exact ⟨n, hn, hF⟩
      · simp at hFr
    · cases h
  · cases h

/-- **The leaf has a constraint that mentions a defined metavariable of a consumption it
records, and that a substitution changes**: the consumption itself, or the node that records
it, whose instance covers the parameters of its rule, as the instance of every node that takes a
fresh name does (`TakersCover`). -/
theorem exists_constraint_of_frPremise {ctx : Ctx Sig} {p : Sig.GTermPattern} {u : TimeMetaId}
    (h : Constraint.frPremise p u ∈ readCtx ctx) (hcov : TakersCover ctx)
    {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern} (hxt : x ∉ t.metas)
    (hxp : x ∈ p.metas) :
    ∃ c ∈ ctx, (∀ φ, c ≠ .formula φ) ∧ constraintAnyMeta (· == x) c = true ∧
      Constraint.substitute T x t c ≠ c := by
  rcases frPremise_of_mem_readCtx h with h | ⟨n, hn, hF⟩
  · refine ⟨_, h, (fun _ h => nomatch h), ?_, ?_⟩
    · simpa [constraintAnyMeta] using patAnyMeta_of_mem p hxp
    · simp only [Constraint.substitute, ne_eq, Constraint.frPremise.injEq, and_true]
      exact subst_substAt_ne hxt hxp
  · obtain ⟨P, hP, hPe⟩ := List.mem_map.mp hF
    cases P with
    | Fr q =>
        simp only [GFactPattern.subst, GFactPattern.Fr.injEq] at hPe
        subst hPe
        obtain ⟨m, hm, hxm⟩ := exists_of_mem_metas_subst n.σ q hxp
        -- the parameter is one of the rule's, which the instance of a node that takes a fresh
        -- name covers
        have hmp : m ∈ n.rule.rule.params :=
          Node.mem_params_of_premise (n := n) hP m (by simpa [GFactPattern.metas] using hm)
        have hlt : m.val < n.inst.length := hcov u n hn ⟨q, hP⟩ m hmp
        have hσ : n.σ m = n.inst[m.val] := by
          simp [Node.σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hσ] at hxm
        refine ⟨_, hn, (fun _ h => nomatch h), ?_, ?_⟩
        · simp only [constraintAnyMeta]
          exact patAnyMetaList_of_mem _ _ (List.getElem_mem hlt) hxm
        · simp only [Constraint.substitute, ne_eq, Constraint.node.injEq, true_and]
          intro hns
          have hinst := congrArg Checker.Node.inst hns
          simp only [Checker.Node.subst] at hinst
          have := congrArg (·[m.val]?) hinst
          simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
            Option.some.injEq] at this
          exact subst_substAt_ne hxt hxm this
    | _ => simp [GFactPattern.subst] at hPe

/-- **A sorted metavariable that the definitions define as an application closes the leaf**, in a
context without destructors over a structural carrier argument-wise at every constructor: its sort
condition is one no application meets, which the closers judge (`leafCloses_of_sort`).  The
search's substitution leaves such a definition alone (`substitutable`). -/
theorem leafCloses_of_sortedApplication {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hs : registry.theory.constructorStructural = true)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hnd : NoDestructor ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : defsSubst (ctxDefs registry.theory (readCtx ctx)) x = t)
    (hsort : (appliesSymbol t && (atomMetas ctx).contains x) = true) :
    leafCloses registry ctx = true := by
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hsort
  obtain ⟨happ, hatom⟩ := hsort
  obtain ⟨c', hc', hc'e⟩ := List.mem_filterMap.mp hatom
  have hres' : resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar x) =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) t := by
    rw [resolveN_metaVar_step (ctxDefs_acyclic _ _) x, ht]
  have hnotmet : ∀ cert, ∀ cond, (cond = .isFresh (.metaVar x) ∨ cond = .isConst (.metaVar x)) →
      sortMet (View.of registry (readCtx ctx) cert) cond = false := by
    intro cert cond hcond
    have hv : (View.of registry (readCtx ctx) cert).res (.metaVar x) =
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) t := hres'
    unfold appliesSymbol at happ
    split at happ
    · rename_i f as
      rw [resolveN_func_map] at hv
      rcases hcond with rfl | rfl <;> simp [sortMet, hv]
    · cases happ
  cases c' with
  | termCondition cond =>
      have hcr : Constraint.termCondition cond ∈ readCtx ctx :=
        Ctx.mem_expand_of_mem hc' rfl
      have hcond : cond = .isFresh (.metaVar x) ∨ cond = .isConst (.metaVar x) := by
        cases cond with
        | isFresh q => cases q <;> simp at hc'e; subst hc'e; exact .inl rfl
        | isConst q => cases q <;> simp at hc'e; subst hc'e; exact .inr rfl
      exact leafCloses_of_sort hs hcr (hnotmet {} cond hcond) (not_sortUndecided hargwise hnd hcr)
  | _ => simp at hc'e

/-- **Eager substitution leaves no consumption of a fresh name that the search does not
restate** (`UnrestatedFresh`), at a leaf where the search has no move and that the leaf test
leaves open, without destructors over a structural carrier argument-wise at every constructor,
where every node that takes a fresh name has an instance that covers its rule's parameters
(`TakersCover`, at every context the checker reaches: `Reached.takersCover`).  The consumption is
recorded under a pattern its definitions change, so it mentions a defined metavariable `?x`
(`exists_hasDef_of_resolveN_ne`), whose definition `t` does not mention it.  Where the search
substitutes the definition (`substitutable`), the substitution is pending, a move
(`substitutionMove?_isSome`).  Else `?x` is sorted and `t` is an application, a sort condition
that the closers close (`leafCloses_of_sortedApplication`). -/
theorem not_unrestatedFresh_of_eager {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {n : Sig.GTermPattern} (he : D.eagerSubstitution = true)
    (hs : registry.theory.constructorStructural = true)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hnd : NoDestructor l.ctx) (hopen : leafCloses registry l.ctx = false)
    (hm : acceptedMoves registry refs D l.ctx l.memo l.next = [])
    (hcov : TakersCover l.ctx) : ¬UnrestatedFresh registry l.ctx n := by
  rintro ⟨p, u, hfp, hres, hpn, -⟩
  have hdefs : ctxDefs registry.theory (readCtx l.ctx) = ctxDefs registry.theory l.ctx :=
    ctxDefs_expand _ _
  obtain ⟨x, hxp, hdef⟩ := exists_hasDef_of_resolveN_ne
    (defs := ctxDefs registry.theory (readCtx l.ctx)) (p := p)
    (k := (ctxDefs registry.theory (readCtx l.ctx)).length + 1)
    (fun h => hpn (h.symm.trans hres))
  have hmem := mem_defs_of_hasDef hdef
  have hxt := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
  generalize ht : defsSubst (ctxDefs registry.theory (readCtx l.ctx)) x = t at hmem hxt
  rw [hdefs] at hmem
  obtain ⟨c, hc, hcf, hxc, hch⟩ := exists_constraint_of_frPremise (T := registry.theory) hfp hcov
    hxt hxp
  cases hsort : (appliesSymbol t && (atomMetas l.ctx).contains x)
  · -- the substitution is pending
    have hsub : (x, t) ∈ substitutable registry l.ctx := by
      unfold substitutable
      split
      · rename_i hnil; rw [hnil] at hmem; cases hmem
      · refine List.mem_filter.mpr ⟨hmem, ?_⟩
        cases happ : appliesSymbol t
        · simp [happ]
        · simpa [happ] using hsort
    have hdefines : definesIn x t c = false := by
      cases c with
      | formula φ => exact absurd rfl (hcf φ)
      | _ => rfl
    exact acceptedMoves_ne_nil_of_substitutionMove? (substitutionMove?_isSome he hsub hmem hxt hc
      hdefines hxc hch) hm
  · -- a sorted metavariable defined as an application: closed
    exact absurd (leafCloses_of_sortedApplication hs hargwise hnd ht hsort) (by rw [hopen]; simp)

/-- **Where the search substitutes definitions, an equation that fails at a leaf without a move is
between sides the definitions leave alone**, at a leaf the leaf test leaves open, without
destructors, over a structural carrier argument-wise at every constructor.  A side they change
mentions a defined metavariable `?x` (`exists_hasDef_of_resolveN_ne`), whose definition `t` does
not mention it.  The equation is not `?x`'s defining one: its two sides would resolve alike.  So
where the search substitutes the definition (`substitutable`), the substitution changes the
equation and is a move (`substitutionMove?_isSome`); else `?x` is sorted and `t` is an
application, which the closers close (`leafCloses_of_sortedApplication`). -/
theorem resolved_of_eager {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    (hs : registry.theory.constructorStructural = true)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hnd : NoDestructor ctx) (hopen : leafCloses registry ctx = false)
    (hm : acceptedMoves registry refs D ctx memo next = [])
    {p q : Sig.GTermPattern} (hpq : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false) :
    resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q := by
  have hc := eqTerm_mem_of_mem_readCtx hpq
  have hdefs : ctxDefs registry.theory (readCtx ctx) = ctxDefs registry.theory ctx :=
    ctxDefs_expand _ _
  have side : ∀ r, (r = p ∨ r = q) → resolvedIn registry ctx r = r := by
    intro r hr
    by_contra hrr
    obtain ⟨x, hxr, hdef⟩ := exists_hasDef_of_resolveN_ne hrr
    have hmem := mem_defs_of_hasDef hdef
    have hxt := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
    generalize ht : defsSubst (ctxDefs registry.theory (readCtx ctx)) x = t at hmem hxt
    rw [hdefs] at hmem
    cases hsort : (appliesSymbol t && (atomMetas ctx).contains x)
    · -- the substitution is pending
      have hsub : (x, t) ∈ substitutable registry ctx := by
        unfold substitutable
        split
        · rename_i hnil; rw [hnil] at hmem; cases hmem
        · refine List.mem_filter.mpr ⟨hmem, ?_⟩
          cases happ : appliesSymbol t
          · simp [happ]
          · simpa [happ] using hsort
      -- the equation is not the definition of `?x`: its sides would resolve alike
      have hres : resolvedIn registry ctx (.metaVar x) = resolvedIn registry ctx t := by
        simp only [resolvedIn]
        rw [resolveN_metaVar_step (ctxDefs_acyclic _ _) x, ht]
      have hdefines : definesIn x t (Constraint.eqTerm p q) = false := by
        cases hd : definesIn x t (Constraint.eqTerm p q)
        · rfl
        · exfalso
          simp only [definesIn, Constraint.eqTerm, definesAt, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hd
          rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [equated_of_resolvedIn hres] at hne
            cases hne
          · rw [equated_of_resolvedIn hres.symm] at hne
            cases hne
      have hxc : constraintAnyMeta (· == x) (Constraint.eqTerm p q) = true := by
        simp only [Constraint.eqTerm, constraintAnyMeta, formulaAnyMeta, Bool.or_eq_true]
        rcases hr with rfl | rfl
        · exact .inl (patAnyMeta_of_mem _ hxr)
        · exact .inr (patAnyMeta_of_mem _ hxr)
      have hch : Constraint.substitute registry.theory x t (Constraint.eqTerm p q) ≠
          Constraint.eqTerm p q := by
        have hda : definesAt x t (.atom true (.mEq p q)) = false := hdefines
        intro h
        simp only [Constraint.eqTerm, Constraint.substitute, substFormula, hda,
          Bool.false_eq_true, ↓reduceIte, NNFFormula.captureFree, NNFFormula.subst,
          FormulaAtom.subst, Constraint.formula.injEq, NNFFormula.atom.injEq,
          FormulaAtom.mEq.injEq, true_and] at h
        rcases hr with rfl | rfl
        · exact subst_substAt_ne hxt hxr h.1
        · exact subst_substAt_ne hxt hxr h.2
      exact acceptedMoves_ne_nil_of_substitutionMove?
        (substitutionMove?_isSome he hsub hmem hxt hc hdefines hxc hch) hm
    · -- a sorted metavariable defined as an application: closed
      exact absurd (leafCloses_of_sortedApplication hs hargwise hnd ht hsort)
        (by rw [hopen]; simp)
  exact ⟨side p (.inl rfl), side q (.inr rfl)⟩

/-- **The gaps on equations and sorts** (`SolvedForm.EquationFailure`), for the search from
`ctx₀` with the seeded lemmas `lemmas`: for each way an open leaf fails the condition, that a
move answers it, that a closer of the search closes it, or that no such leaf fails so. -/
structure EquationMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) : Prop where
  /-- TODO (completeness gap): **an equation the search does not answer has a move**
  (`EquationUnanswered`): as the leaf records it, an equation of two applications of one head
  with two arities that the carrier's clash test does not tell apart (`GTheory.clashTerm`).
  Every other equation whose sides differ after the definitions has a move or is closed
  (`not_equation_of_noMove`).  The search proposes its decomposition (`decomposeTermEq`, from
  `resolvedEquationMoves`), whose case adds the equations of the arguments of two applications of
  one argument-wise head, or the equation of a side that is a metavariable after the definitions
  with the other side as resolved; where the leaf has those already, one argument equation fails
  and is smaller.  A metavariable's equation that the leaf has already is one the definitions do
  not read, so the other side mentions the metavariable, below constructors only, and the occurs
  check closes the leaf (`occursPair_of_unread`).  The search substitutes definitions, so at a
  leaf without a move every equation that fails is between sides the definitions leave alone
  (`resolved_of_eager`): heads that clash close the leaf (`sortedClash`), and so do two different
  names, under every carrier (`atomDistinctClash`, which compares two sides without metavariables
  by their values: `leafCloses_of_names`).  No model is known where it fails, and none of the
  frontend can: the clash test of its carriers tells two arities of one constructor apart
  (`GTermPattern.clashGated`), as the free theory's does (`GTermPattern.clash`), and the frontend
  checks every arity.  Left is a carrier whose clash test misses it, with a seed or the data of a
  plan written in Lean that applies a symbol at a wrong arity.  Discharged by the invariant that
  every pattern of a reached context is well formed (`GTermPattern.wellFormed`: every application
  at its symbol's arity), from seeds, sources, table entries and plan data that are, which the
  arity work plans. -/
  equation : ∀ l a b, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = .ok (some (.equations (.equation a b))) →
    EquationUnanswered registry l.ctx → HasMove registry refs D l

/-- **The gaps on the constraint graph** (`SolvedForm.GraphFailure`), for the search from `ctx₀`
with the seeded lemmas `lemmas`. -/
structure GraphMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) : Prop where
  /-- TODO (completeness gap): **no open leaf has a fact in a state or a conclusion of its own
  that no instance of a step of its slot's class has, where no node at its slot has it and the
  search has a source table, or the fact is a conclusion** (`NotOfStepLeft`).  Everywhere else it
  is proved (`notOfStepLeft_of_leafFailure`).  The check reports only a constraint of the leaf
  itself (`SolvedForm.mem_of_notOfStep`).  It reports none that is a fact of a node at its slot
  under every solution of the equations (`OfNodeAt`): such a fact and the node's have one pattern
  after the definitions, which is how the check compares facts
  (`SolvedForm.resFact_eq_of_factsUnified`).  Such facts are a conclusion that a chain records
  next to its step's node, a copy of a node's premise along an equation (`rewriteFact`), and
  every premise and fresh name taken that the leaf records loosely, the copies that `splitEq` and
  `splitAtoms` make (the invariant's `ConsumptionsTied`).  It reports a fact in a state only at a
  slot in the class of a node's slot.  Without a source table, every fact that a leaf the search
  reaches places in a state is a premise of a node at its slot (the `KD` that `kdBeforeKu` places
  at the slot of a logged `KU` is the premise of the `coerce` it adds there: the checker adds that
  `KD` only with its `coerce`, as Tamarin does), or is at a slot that no constraint mentions but
  facts in a state, orderings and statements that no step lies between two slots
  (`SearchReachable.factsPlaced`).  Such a slot is in a class of its own, without a node
  (`QuietSlot.classRep_ne`).  So the facts that `kuFact` and the source cases put at fresh slots,
  and their copies, are never reported: the search instantiates a universal only at the slots of
  observations, and no other move of it equates such a slot with another or adds a node there.
  A received message brings its sending step, with the `KU` of the message logged, as a node
  (`withExploit`), so no `KU` is in a state at a slot that observes a sending.  What is left:
  * with a source table, on the table path or as graph sources: the leaves of its entries are
    any checked plan's, whose facts at fresh slots a merge of the plan may have put in a node's
    class.  Every structural model of the frontend has one, its tables as graph sources;
  * a conclusion that a source case records at a slot of its own, read through the case
    (`concludedOnTheWay`), which the check does not report where the certificate has the case and
    no merge puts the slot in a step's class.
  No model is known where it fails.  Discharged by the certificate's source cases as graphs: a
  case's steps as nodes, its facts at positions of their premises. -/
  notOfStep : ∀ l c, OpenReachable registry refs D ctx₀ l → c ∈ l.ctx →
    NotOfStepLeft D.table D.graphSources l.ctx c →
    leafFailure registry refs D lemmas l ≠ .ok (some (.graph (.notOfStep c)))

/-- **The gaps on the open goals** (`SolvedForm.GoalFailure`): premises, actions and attacker
facts, for the search from `ctx₀` with the seeded lemmas `lemmas`.  Every failure on formulas has
a move, or does not occur at an open leaf the search reaches (`FormulaMoves.lean`). -/
structure GoalMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) : Prop where
  /-- TODO (completeness gap): **a fact at a slot without a node that no step supplies, which a
  step of the leaf supplies modulo the theory, has a move** (`suppliedModulo`).  Everywhere else
  the move is proved.  The check reads every premise of a node but a `KU` and a `KD` by its edge
  (`byEdge`: a protocol fact, linear or persistent, an output, a received message, a fresh name),
  and the failure names the position: the search's last tier proposes its solution
  (`supplyMoves`, `solvePremise`), whose every case adds the edge into it
  (`AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt`).  It counts the steps that supply a fact
  at a slot without a node, a source case's ingredient: the last tier proposes the chase of every
  such goal of the reader, whatever the path's bookkeeping says, and the search accepts it with
  progress: every case of the sources of the scope adds a step or a fact at a new slot
  (`AttackerMoves.acceptedMoves_ne_nil_of_unsupplied`, `sourcesAddSlots_of_scope`).

  What is left: such a fact (no linear fact that a step at its slot consumes), of which a
  conclusion the leaf records, at a class other than the fact's that the orderings let come
  before it, is the fact modulo the theory, its arguments `equated`, and not as a pattern after
  the definitions, which is how the check counts the steps that supply it
  (`unsuppliedOccurrences`).  The search does not chase such a fact again: another chase adds
  the same source cases at fresh names, and supplies it no better.  No model in the scope is
  known where it fails: the scope's carriers compare the leaf's patterns modulo the theory as
  patterns; the cases known are outside it (over Diffie-Hellman, `!Mix('g'^~n)` against a step
  that concludes `!Mix('g'^(~a·~k·~k⁻¹))`, `Tamalean/Test/Spthy/ProductAtoms.lean`, is now a
  premise position, which the check reads by its edge).  Discharged by source cases as graphs,
  whose ingredients are premise positions of their nodes, read by edges like every other. -/
  unsupplied : ∀ l F s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = .ok (some (.goal (.premise (.unsupplied F s none)))) →
    suppliedModulo registry l.ctx F s = true → HasMove registry refs D l
  /-- TODO (completeness gap): **an action observed at a step that no instance of its class logs
  has a move, where the search does not answer it** (`ForeignUnanswered`).  Otherwise the move is
  proved (`hasMove_of_foreignAction`).  At a slot with a node, the search's last tier proposes the
  action's origin (`solveAction`) for every such goal of the reader (`actionMoves`), whatever the
  earlier tiers propose, and each of the checker's cases, which equate it with one of the node's
  actions, adds an equation the leaf lacks.  At a slot without a rule, the origin of an action
  other than a `KU` or a `K` is a chase, by the rules or by an entry of the source table, which
  the scope asks to record a step at its goal's slot.  What is left: a `KU` or a `K` at a slot
  without a rule, whose class has a step or another observed action that differs from it.  The
  search takes the origin of such a `KU` through the reachable `KU` (`originMove?`, `kuFact`), as
  Tamarin does, and takes no origin of it where the leaf has that `KU` after the slot already.
  The checker accepts the origin by the rules (`solveAction`) there too.  With that origin in the
  search's last tier, `certify` no longer finds the attack on `known_late`
  (`Test/Search/ReportedTraces.lean`): the search closes the case where the leaf logs the `KU`
  at the slot of the `Start` step, from whose leaf the construction builds the attack today, and
  the leaf of the other case fails the check on two loggings of one `KU`, which the search does
  not merge where the criteria do not.  No model is known in the scope where it fails.
  Discharged by that origin in the last tier, once the search answers two loggings of one `KU`
  whatever the criteria. -/
  foreignAction : ∀ l A s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = .ok (some (.goal (.action (.foreignAction A s)))) →
    ForeignUnanswered l.ctx A s → HasMove registry refs D l
  /-- TODO (completeness gap): **a negated action whose slot's class has neither a node nor an
  observed action, at a leaf that has opened all its formulas, has a move, where the search has a
  source table**.  Everywhere else the leaf is closed or has a move, from a seed that covers the
  free slots of its formulas with an action (`SlotsCovered`, a hypothesis of the statements from a
  seed), which the seed of a lemma of the scope does (`SlotsCovered.of_certifySeed`).
  * In a class with a node or an observed action, the leaf is closed
    (`SolvedForm.openContra_of_negatedLogged`).  The class's step is a node of the leaf, whose
    action the leaf observes at its slot, or the leaf observes the action in the class, and
    `openContra` compares the two at two slots of one class.
  * At a leaf with a formula that the leaf has not opened, the formula's opening is a move
    (`acceptedMoves_ne_nil_of_not_openedIn_any`).  The check tests the negated actions before it
    tests whether the leaf has opened its formulas, and such a formula can hold the slot's
    guard.  For example, the search opens the seed
    `∃#j. (Reveal('a')@#j ∨ Reveal('b')@#j) ∧ ¬Finish()@#j` of MinimalPSK and splits the
    conjunction.  Its leaf then has `¬Finish()@#p`, and the leaf has not split the disjunction
    yet.
  * At a leaf that has opened all its formulas, without a source table, on the table path or as
    graph sources, from a seed that covers
    the free slots of its formulas with an action (`SlotsCovered`), the class has a node or an
    observed action, and the first case applies.  Every leaf the search reaches then covers them
    too (`SearchReachable.slotsCovered`, in `CoveredSlots.lean`): a slot is covered when its class
    has a node or an observed action, or a formula of the leaf guards it, every way of opening the
    formula giving the slot an action or an equality with a covered slot (`Guards`).  The search
    opens an existential of a slot at a fresh slot that its body guards, the existential being one
    the witness evaluator decides, and so one with positive guards (`Guards.of_posTimeGuards`); and
    it instantiates a universal only at the slots of observations its guards match and the free
    slots of its equation guards (`instanceObs_of_binds`).  At a leaf that has opened all its
    formulas, a covered slot is in a class with a node or an observed action
    (`SlotsCovered.anchored`).  The checker instantiates a universal at any slot, so the
    invariant does not hold of every context it reaches.
  What is left: a search with a source table, on the table path or as graph sources, as every
  structural model of the frontend has its table.  An entry's leaves are any checked plan's, which can
  instantiate a universal at any slot, so a case of the entry can bring a negated action at a slot
  that nothing guards.  For example, an entry goal `[A()@#0, ∀#k. ¬B()@#k ∨ ¬C()@#k]` meets
  `TableScope`, and a plan that instantiates the universal at a fresh `#5` leaves `¬B()@#5` at a
  slot that nothing anchors.  A seed
  that does not cover its slots reaches the case with no move: the seed `[¬Finish()@#0]` of
  MinimalPSK meets every condition the scope asks of a seed, and the search has no move at its
  root; the statements from a seed take `SlotsCovered` for that.  The seed of a closed lemma
  covers its slots where the lemma is guarded as Tamarin asks (`TraceFormula.guardedB`,
  `LemmaScope.guarded`): the seed of `All #i #j. A()@#i & not (B()@#j) ==> F` has `¬B()@#1` at a
  slot that nothing guards, and Tamarin reports `#j` unguarded (in
  `Tamalean/Test/Search/Completeness.lean`).  No model in the scope is known where it fails.
  Discharged by a source table whose leaves cover their slots, or by no source table in the
  scope. -/
  negatedLogged : ∀ l A s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = .ok (some (.goal (.action (.negatedLogged A s)))) →
    ((∀ t N, Constraint.node t N ∈ l.ctx → sameSlot l.ctx t s = false) ∧
      ∀ B t, Constraint.observed B t ∈ readCtx l.ctx → sameSlot l.ctx t s = false) →
    (∀ φ, Constraint.formula φ ∈ readCtx l.ctx →
      openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups φ =
        true) →
    (D.table ≠ [] ∨ D.graphSources ≠ []) → HasMove registry refs D l

/-- **The gaps on the normal forms of the criteria** (`SolvedForm.NormalFormFailure`), for the
search from `ctx₀` with the seeded lemmas `lemmas`. -/
structure NormalFormMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) : Prop where
  /-- TODO (completeness gap): **a `KD` of a message variable nothing constrains has a move, at a
  leaf that orders no `KU` of the variable before a step that concludes the `KD`, where the moves
  that record where such variables come from are done** (`KUBeforeKD`, `provenanceMoves`).  Two
  cases are proved.
  * Where the leaf orders a `KU` of the variable, logged at another slot or in a state, before a
    step that it records concluding the `KD` (`conclusionAt`), or with it, the leaf is closed
    (`leafCloses_of_kuBeforeKD`).  No ordering move is pending, so the conclusion is ordered before
    every logging of the `KU` (`kdBeforeKuMoves`), and every `KU` in a state after a logging
    (`orderLogMoves`), which closes a cycle (`cyclicOrder`).  This is Tamarin's forbidden chain
    from a message variable (`hasForbiddenChain`).
  * Where a move that records where a variable of such a `KD` comes from is pending, the search
    takes it (`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`).  The search's last tier proposes
    the solution of a premise of a step that carries the variable, where no edge and no chain ends
    at the premise (an output, a persistent protocol fact, an `Fr` or a `KD`)
    (`provenanceMoves`).  The checker accepts each move with progress
    (`accept_of_provenanceMoves`).  A received message has its sending step, with its `KU`
    logged, from the moment its node is added (`withExploit`).
  What is left is a leaf where these moves are done.  There, every premise of a step that carries
  such a variable has an edge or a chain into it, or is a linear protocol fact, which the check
  reads by edges, or a `KU`.  The claim is that such a leaf orders a `KU` of a variable of these goals before a step that
  concludes its `KD`, so that the leaf test closes it.  The argument walks back from such a step
  along the leaf's orderings, which have no cycle at an open leaf.  The scope's rules bind every
  variable of a conclusion in a premise, or sort it (`GRuleRegistry.Grounded`, which the
  fresh-names criterion asks of the model), so a premise of each step on the way carries the
  variable.  Its edge or its chain leads back to an earlier step that carries the variable, or that
  concludes the `KD` of another such variable, until the walk reaches a received message.  The eager
  moves then log the variable's `KU` before the message's sending: the ordering's loggings for the
  variable itself, the splits for a pair, and the merges for a message that a step builds.  The
  proof is not written.  Along the walk it needs that the facts at the two ends of an edge are one
  after the definitions, and how each rule of the attacker concludes a `KU`.  It also needs a way
  through the source cases of the certificate: their ingredients and the steps they record are at
  slots without a node, where no edge leads, and the moves do not order a producer before them.  No
  model of the scope is known where it fails: the search finds a plan for echoes that receive a
  pair, that store what they receive in a persistent fact, or that bind the variable by an `Fr`
  (`Tamalean/Test/Search/ProvenanceMoves.lean`).  A rule that binds a variable of an output in no
  premise, `[] --> [!St(x)]`, makes the search stop at such a leaf, and the scope excludes such a
  rule.  Discharged by the proof of the walk, with a move that orders a producer before a source
  case's ingredient where the proof needs one. -/
  kdOfVariable : ∀ l t s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = .ok (some (.normalForm (.kdOfVariable t s))) →
    ¬KUBeforeKD registry (readCtx l.ctx) t → provenanceMoves registry D l.ctx = [] →
    HasMove registry refs D l

/-- **The gap on the assembly**, for the search from `ctx₀` with the seeded lemmas `lemmas`. -/
structure AssemblyMoves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) : Prop where
  /-- TODO (completeness gap): **on a leaf whose constraints pass the check, some order of the
  classes gives every class a time point** (`SolvedForm.PlacedInOrder`), **or the leaf has a
  move**.  The construction
  backtracks over the orders of the classes, its order of preference first, and keeps the first
  order that gives every class a time point (`SolvedForm.scheduleBack`).  So where some order
  does, the construction succeeds (`SolvedForm.constructPlaced_of_placedInOrder`), and the leaf
  does not fail the check at the assembly (`SolvedForm.leafFailure_ne_assembly`): the progress
  statement reads its conclusion off this field.  The field also accepts a move at the leaf, so
  that the field as it was before, which asked for a move, implies it.  Before the backtracking, the construction tried
  one order, and the field asked, in effect, that this order succeed.  On a model of the scope,
  that order refused a leaf that describes a trace: with `[In(x)] --[Got(x)]-> [Out(h(x))]`,
  `[In(h(y))] --[Fin(y)]-> []` and the lemma `All y #i #j. Fin(y) @ #i & Got(y) @ #j ==> #i < #j`,
  an open leaf with two `Got` steps of one instance takes the output of the second, at a slot
  without a step, for the attacker's `KU(h(y))`; the depth-first order of the leaf's orderings ran
  the case's derivation from the first step's output, so the step that sends `h(y)` landed on the
  position of the slot's cut, without a time point (`SolvedForm.orderedB`).  The backtracking
  finds another order there, and so does the order of preference, which now also follows the
  orderings a source case's derivation relies on (`SolvedForm.derivationEdges`;
  `Tamalean/Test/Search/SolvedCheck.lean` has both).  What the field still covers is a leaf that
  every order refuses, for which no model is known: the leaves of `PlacementProbes` there, which
  extract twice from one output, receive a pair the attacker could build, forward a ciphertext
  with its key, or use a persistent fact whose only producer the leaf could order after the use,
  get every class placed in every order the construction tries.  An order is refused where the assembly of
  a class throws (a case the conditions do not cover, such as an output that a source case
  extracts from although the attacker built the message himself), or where a class gets no time
  point: the trace had what the class's step concludes from another step (the assembly adds no
  step: `known` in `SolvedForm.assemble`), or the criteria put a `coerce` in its place or left it
  out (`SolvedForm.admission`); for a class without a step, the state at its time point lacks a
  fact the leaf places there (a linear fact the trace consumed before the cut,
  `SolvedForm.Built.cut`); and the time point would break another ordering of the context
  (`SolvedForm.orderedB`), be that of a class the context separates from it (`SolvedForm.apartB`),
  or leave a step between two slots the context says are adjacent (`SolvedForm.adjacentB`).  Every solved leaf of the corpus realizes its leaf.  Discharged by an
  order for each leaf that passes the other conditions, with a proof that the assembly in that
  order adds each class's step as it is, or finds that the earlier step is the class's own (the
  solved check's conditions on attacker facts, the merges and the ordering, read against the
  knowledge the construction threads), and that a slot without a step has a step after its cut
  before every class the leaf orders after it. -/
  blocked : ∀ l why, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = .ok (some (.assembly why)) →
    ∀ cert, certificate registry refs l = .ok cert →
      (∃ choices, PlacedInOrder registry D l.ctx cert choices) ∨ HasMove registry refs D l

/-- **Progress.**  At a leaf the search reaches from `ctx₀` and leaves open, that fails the
solved check, `acceptedMoves` offers a move, which the search takes: the search is never stuck
there.  So a leaf the search fails with is out of fuel, or solved, and then gives an attack
(`SearchReachable.attack_of_solved`, `synthPlanE_never_stuck`).

The proof is the case analysis of the leaf's failure (`SolvedForm.Failure`), group by group: each
case is a gap of the group's structure, read at a leaf at which the invariant holds
(`OpenReachable`, from the scope), or is proved: no open leaf has a reducible instance of a
normal-form condition (`leafFailure_ne_reducible`), nor a fact solved only by a case without a
derivation (`leafFailure_ne_inexact`); an undecided negated ordering has a move
(`acceptedMoves_ne_nil_of_notBefore`), and so have an action at a slot without a step, by the
rules or by the source table (`acceptedMoves_ne_nil_of_actionWithoutStep`), a pending eager
split (`hasMove_of_unsplit`), a pending merge (`hasMove_of_unmerged`), and a pending
ordering (`hasMove_of_unordered`); a `KD` of a message variable that the leaf concludes after a
`KU` of it is closed (`leafCloses_of_kuBeforeKD`), and one where a move that records where the
variable comes from is pending has that move (`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`);
a sort condition the leaf does not meet is
closed (`leafCloses_of_sort`); and a fresh name nodes of two classes take has a move, where the
search restates every consumption of it (`hasMove_of_freshTwice`), which it does where it
substitutes definitions, as the scope asks (`not_unrestatedFresh_of_eager`, with the invariant's
`Reached.takersCover`); and an equation the leaf does
not satisfy has one, or is closed, where the search answers every equation
(`not_equation_of_noMove`), every equation that fails being between sides the definitions leave
alone where the search substitutes them, as the scope asks (`resolved_of_eager`); and an
action observed at a step that no instance logs has its origin, which the search's last tier
proposes at a slot with a node, where the search answers it (`hasMove_of_foreignAction`); and two
rules at one class of slots have `nodeEq`
(`hasMove_of_twoRules`); and a formula the leaf has not opened has its opening
(`FormulaMoves.acceptedMoves_ne_nil_of_unopened`, `acceptedMoves_ne_nil_of_unopened_msg`),
also where the leaf fails the check first with a negated action
(`acceptedMoves_ne_nil_of_not_openedIn_any`); and a guarded universal with an instance the check
finds has a move: the search's saturation takes an instance
(`FormulaMoves.acceptedMoves_ne_nil_of_saturation`), past `reuseChainBound` in its last tier
(`AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance`), and that tier finds one wherever the
check does, the seeded lemmas being formulas of the leaf for both
(`FormulaMoves.saturationMove?_isSome_of_uninstantiated`).  A failure a closer answers
contradicts the leaf being open.
Some cases are proved (`GraphProgress.lean`): two instances of one rule at one class have a move
(`SolvedForm.acceptedMoves_ne_nil_of_twoInstances`); a negated equation the check finds
`equated` (`SolvedForm.leafFailure_ne_disequation`), and a negated action in a class with a node
or an observed action (`SolvedForm.openContra_of_negatedLogged`), are closed, which every negated
action is at a leaf that has opened all its formulas, where the search has no source table and the
seed covers its slots (`SearchReachable.slotsCovered`, `SlotsCovered.anchored`); and a constraint the
check finds at no step's instance is one of the leaf itself (`SolvedForm.mem_of_notOfStep`), and
a fact in a state or a conclusion that no node at its slot has
(`SolvedForm.notOfStepUnanswered_of_leafFailure`, in `InstanceProgress.lean`), which, without a
source table, is no fact in a state
(`notOfStepLeft_of_leafFailure`, from `SearchReachable.factsPlaced`, in `QuietSlots.lean`).  The
first two gaps are removed; the others are narrowed to what is left.  Others in
`AttackerMoves.lean`: an open chain has a move
(`AttackerMoves.acceptedMoves_ne_nil_of_openChainAt`), because the first nodes at its slots carry
`KD` at its positions (`chainAtKD_of_leafCloses`, from the invariant's `ChainsAtKD`), and the
search does not read it as waiting (`chainWaitsAt?_eq_none`); that gap is removed.  An occurrence
no step supplies has a move, which the search's last tier proposes for every goal of the reader
that no step supplies an occurrence, whatever the path's bookkeeping says: the solution of a
premise position without an edge (`AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt`), and the
chase of a fact at a slot without a node (`AttackerMoves.acceptedMoves_ne_nil_of_unsupplied`),
but for one that a step of the leaf supplies modulo the theory, to which that gap is
narrowed.  A `KD` or a `KU`
nothing explains has a move, which the search's last tier proposes for every such goal of the
reader, read with the explanations the path's bookkeeping records, which are the certificate the
check recovers from the path (`SearchReachable.certificate_eq`)
(`acceptedMoves_ne_nil_of_unexplainedKD`, `…_of_unexplained`, in `ProgressMoves.lean`): nothing
else is reported unexplained (`AttackerMoves.unexplained_KU_or_KD`), the leaf places every `KD`
reported in a state (`kdPlaced_of_leafFailure`) and every `KU` reported in a state or logged at a
slot without a rule (`kuPlaced_of_leafFailure`); those two gaps are removed.  No bound of
the search withholds a move: past each bound, the search
takes the move in its last tier (`AttackerMoves.acceptedMoves_ne_nil_of_backstop`, and for an
instance past `reuseChainBound`,
`AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance`).
The scope (`S`) is read for the invariant; it is also what the gaps are claimed in, and what the
proofs that discharge them will read. -/
theorem SearchReachable.move_of_unsolved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order)
    (eqs : EquationMoves registry refs D lemmas ctx₀)
    (graph : GraphMoves registry refs D lemmas ctx₀) (goal : GoalMoves registry refs D lemmas ctx₀)
    (nf : NormalFormMoves registry refs D lemmas ctx₀)
    (asm : AssemblyMoves registry refs D lemmas ctx₀) (covers : SlotsCovered ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false) {f : SolvedForm.Failure Sig}
    (hf : leafFailure registry refs D lemmas l = .ok (some f)) : HasMove registry refs D l := by
  have ho := OpenReachable.of_search S.toAnyCriteriaScope hl hopen
  -- every rule that concludes `KU` logs it: deconstruction before construction asks so
  have hkuLogged : registry.kuLoggedB = true := by
    obtain ⟨hr, -⟩ := Option.isSome_iff_exists.mp S.criteria.kdBeforeKu.1
    exact kuLoggedB_of_deconstructionFirst hr
  -- every case of the sources adds a fact or a step: a chase progresses
  have hsrc : ∀ F, AttackerMoves.SourcesAddSlots registry refs l.next l.ctx F :=
    sourcesAddSlots_of_scope S.model.sources.1 S.model.sources.2.1 l.next l.ctx
  -- a leaf the leaf test closes is not open
  have closed : leafCloses registry l.ctx = true → HasMove registry refs D l := fun h => by
    rw [leafCloses_eq_false hopen] at h
    cases h
  cases f with
  | equations f =>
      cases f with
      | equation a b =>
          by_cases hu : EquationUnanswered registry l.ctx
          · exact eqs.equation l a b ho hf hu
          · obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
            obtain ⟨hab, hne⟩ := equation_of_firstFailure hff
            -- the search substitutes definitions: an equation that fails is between sides they
            -- leave alone
            exact fun hm => not_equation_of_noMove hm (leafCloses_eq_false hopen) S.model.argwise
              ho.invariant.noDestructor
              (fun _ _ hp hne' => resolved_of_eager S.criteria.eagerSubstitution
                S.model.theory.1 S.model.argwise ho.invariant.noDestructor
                (leafCloses_eq_false hopen) hm hp hne')
              hu _ a b hab hne le_rfl
      | disequation a b =>
          exact absurd hf (leafFailure_ne_disequation (leafCloses_eq_false hopen) a b)
      | sort c =>
          obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
          obtain ⟨hc', hm⟩ := sort_of_firstFailure (certificateOf_nodes hc)
            ho.invariant.sidesRecorded hff
          exact closed (leafCloses_of_sort S.model.theory.1 hc' hm
            (not_sortUndecided S.model.argwise ho.invariant.noDestructor hc'))
      | reducible p => exact absurd hf (leafFailure_ne_reducible S ho p)
  | graph f =>
      cases f with
      | twoRules R R' s t =>
          obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_twoRules (leafCloses_eq_false hopen) (certificateOf_nodes hc) hff
      | twoInstances R s t =>
          exact acceptedMoves_ne_nil_of_twoInstances (leafCloses_eq_false hopen) hf
      | notOfStep c =>
          exact absurd hf (graph.notOfStep l c ho (mem_of_notOfStep hf)
            (notOfStepLeft_of_leafFailure S.model.theory.1 ho.invariant.noDestructor
              ho.invariant.consumptionsTied
              (fun ht hS => hl.factsPlaced S.model.theory.1 S.model.theory.2.2
                S.model.theory.2.1 ht hS
                (fun _ hc => (hc.invariant S.toAnyCriteriaScope).noDestructor)
                (SearchNamesUnprimed.of_scope S.toAnyCriteriaScope)
                S.seed.formulas) hf))
      | notBefore i j =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          obtain ⟨hφ, hcls, hji, hij⟩ := notBefore_of_firstFailure hff
          exact acceptedMoves_ne_nil_of_notBefore hφ hcls hji hij
  | goal f =>
      cases f with
      | premise f =>
          cases f with
          | unsupplied F s pos =>
              cases pos with
              | some k =>
                  -- a premise position without an edge: its solution adds one
                  exact AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt hl.bounds
                    (leafCloses_eq_false hopen) hf S.model.graphTableOf
              | none =>
                  cases hm : suppliedModulo registry l.ctx F s
                  · exact AttackerMoves.acceptedMoves_ne_nil_of_unsupplied hl.bounds
                      (leafCloses_eq_false hopen) hf (hsrc F) hm S.model.graphTableOf
                  · exact goal.unsupplied l F s ho hf hm
          | freshTwice n s t =>
              obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
              rcases freshTwice_takesOrGenerates (certificateOf_nodes hc) hff with
                ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
              · by_cases hun : UnrestatedFresh registry l.ctx n
                · -- with eager substitution, no such consumption is left where the search has no
                  -- move
                  intro hm
                  exact not_unrestatedFresh_of_eager S.criteria.eagerSubstitution S.model.theory.1
                    S.model.argwise ho.invariant.noDestructor (leafCloses_eq_false hopen) hm
                    ho.invariant.takersCover hun
                · exact hasMove_of_freshTwice S.model.theory.1 S.model.frFromFresh
                    (leafCloses_eq_false hopen) (freshTwice_classes hff) h₁ h₂ hun
              · exact hasMove_of_freshGenerated (freshTwice_classes hff) h₁ h₂
      | action f =>
          cases f with
          | foreignAction A s =>
              by_cases hu : ForeignUnanswered l.ctx A s
              · exact goal.foreignAction l A s ho hf hu
              · obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
                exact hasMove_of_foreignAction ho.invariant.noRule
                  (fun e he => ⟨S.model.tableScope.goal_formulasAndSortsB he,
                    S.model.tableScope.recordsGoalStepB he⟩) S.model.graphTableOf
                  (certificateOf_nodes hc) hff hu
          | actionWithoutStep A s =>
              obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
              obtain ⟨hobs, hku, hstep⟩ := actionWithoutStep_of_firstFailure hff
              exact acceptedMoves_ne_nil_of_actionWithoutStep hobs hku
                (ruleAt_not_mem_of_stepAt ho.invariant.noRule hstep) (fun e he =>
                  ⟨S.model.tableScope.goal_formulasAndSortsB he, S.model.tableScope.recordsGoalStepB he⟩)
                S.model.graphTableOf
          | negatedLogged A s =>
              by_cases hcls : (∃ t N, Constraint.node t N ∈ l.ctx ∧ sameSlot l.ctx t s = true) ∨
                  ∃ B t, Constraint.observed B t ∈ readCtx l.ctx ∧ sameSlot l.ctx t s = true
              · exact closed (leafCloses_of_openContra (openContra_of_negatedLogged
                  S.model.theory.1 ho.invariant.noDestructor ho.invariant.actionsUnified hf hcls))
              · by_cases hall : ∀ φ, Constraint.formula φ ∈ readCtx l.ctx →
                    openedIn (readCtx l.ctx) ((readCtx l.ctx).flatMap Constraint.timeMetas).eraseDups
                      φ = true
                · by_cases htable : D.table ≠ [] ∨ D.graphSources ≠ []
                  · refine goal.negatedLogged l A s ho hf ⟨fun t N hN => ?_, fun B t hB => ?_⟩
                      hall htable
                    · exact Bool.eq_false_iff.mpr fun h => hcls (.inl ⟨t, N, hN, h⟩)
                    · exact Bool.eq_false_iff.mpr fun h => hcls (.inr ⟨B, t, hB, h⟩)
                  · -- without a source table and without graph sources, from a seed that covers
                    -- its slots, the leaf covers the negated action's slot, which at a leaf that
                    -- has opened all its formulas is in a class with a node or an observed action
                    simp only [ne_eq, not_or, Decidable.not_not] at htable
                    obtain ⟨htable, hS⟩ := htable
                    obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
                    obtain ⟨-, -, hact⟩ := actionFailure_of_negatedLogged hff
                    obtain ⟨hneg, -⟩ := actionFailure_negatedLogged hact
                    have hcov := hl.slotsCovered S.model.theory.2.2 S.model.theory.2.1 htable
                      hS (fun _ hc => Reached.decided S.toAnyCriteriaScope hc)
                      (SearchNamesUnprimed.of_scope S.toAnyCriteriaScope) covers
                    rcases hcov.anchored hall hneg with ⟨t, N, hN, hts⟩ | ⟨B, t, hB, hts⟩
                    · exact absurd (.inl ⟨t, N, hN, hts⟩) hcls
                    · exact absurd (.inr ⟨B, t, Ctx.mem_expand_of_mem hB rfl, hts⟩) hcls
                · -- a formula the leaf has not opened: its opening
                  simp only [not_forall, Bool.not_eq_true] at hall
                  obtain ⟨φ, hmem, hop⟩ := hall
                  exact acceptedMoves_ne_nil_of_not_openedIn_any
                    (fun _ h => h.bindersIn S.toAnyCriteriaScope)
                    (SearchNamesUnprimed.of_scope S.toAnyCriteriaScope)
                    hl hmem hop
      | attacker f =>
          cases f with
          | unexplained F s =>
              cases F with
              | KD t =>
                  exact acceptedMoves_ne_nil_of_unexplainedKD hl.bounds (leafCloses_eq_false hopen)
                    (hsrc (.KD t)) hl.certificate_eq hf (kdPlaced_of_leafFailure hf)
                    S.model.graphTableOf
              | KU t =>
                  exact acceptedMoves_ne_nil_of_unexplained hl.bounds (leafCloses_eq_false hopen)
                    hsrc S.model.kuConcluded
                    (fun e he => ⟨S.model.tableScope.goal_formulasAndSortsB he,
                      S.model.tableScope.recordsGoalStepB he⟩) S.model.graphTableOf
                    hl.certificate_eq hf (kuPlaced_of_leafFailure ho.invariant.noRule hf)
              | _ =>
                  rcases AttackerMoves.unexplained_KU_or_KD hf with ⟨_, h⟩ | ⟨_, h⟩ <;>
                    cases h
          | inexact F s c => exact absurd hf (leafFailure_ne_inexact S F s c)
          | openChainAt s k t i =>
              obtain ⟨cert, he⟩ := AttackerMoves.explainedFailure_of_leafFailure hf
              have hc := AttackerMoves.chain_mem_readCtx.mp
                (AttackerMoves.chain_of_explainedFailure he).1
              exact AttackerMoves.acceptedMoves_ne_nil_of_openChainAt hf (chainWaitsAt?_eq_none hf)
                (chainAtKD_of_leafCloses (leafCloses_eq_false hopen) ho.invariant.chainsAtKD hc)
                S.model.graphTableOf
      | formula f =>
          cases f with
          | unopened φ =>
              by_cases hφ : φ = .ff
              · subst hφ
                exact FormulaMoves.acceptedMoves_ne_nil_of_falsum hf
              · cases hp : opensWithProgress φ
                · exact acceptedMoves_ne_nil_of_unopened_msg
                    (fun _ h => h.bindersIn S.toAnyCriteriaScope)
                    (SearchNamesUnprimed.of_scope S.toAnyCriteriaScope)
                    hl hf hφ hp
                · exact FormulaMoves.acceptedMoves_ne_nil_of_unopened hl.bounds hf hp
          | uninstantiated r =>
              cases hs : saturationStep? registry l.ctx l.memo l.next with
              | some r' => exact FormulaMoves.acceptedMoves_ne_nil_of_saturation hs
              | none =>
                  -- past `reuseChainBound`, the search's last tier
                  cases hs' : saturationStep? registry l.ctx l.memo l.next (chainBound := false) with
                  | some r' => exact AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance hs'
                  | none =>
                      -- the check's instance is one the search's last tier finds
                      have h := FormulaMoves.saturationMove?_isSome_of_uninstantiated
                        S.model.theory.1 hf
                      rw [FormulaMoves.saturationMove?_unbooked_eq_none hs'] at h
                      cases h
          | unrecordedGuard φ =>
              exact absurd hf (leafFailure_ne_unrecordedGuard ho.invariant.guardedUniversals φ)
  | normalForm f =>
      cases f with
      | unsplit r =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_unsplit S.criteria.unions S.criteria.kuUnique hkuLogged
            (pairingFailure_of_firstFailure hff)
      | unmerged r =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_unmerged S.criteria.kuUnique hkuLogged rfl
            (mergeFailure_of_firstFailure hff)
      | unordered r =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_unordered S.criteria.kuUnique hkuLogged
            (orderFailure_of_firstFailure hff)
      | kdOfVariable t s =>
          by_cases hk : KUBeforeKD registry (readCtx l.ctx) t
          · exact closed (leafCloses_of_kuBeforeKD hf hk)
          · -- a move that records where a variable comes from, where one is pending
            by_cases hp : provenanceMoves registry D l.ctx = []
            · exact nf.kdOfVariable l t s ho hf hk hp
            · exact acceptedMoves_ne_nil_of_provenanceMoves_ne_nil S.model.graphTableOf hl.bounds
                (leafCloses_eq_false hopen) hp
  | assembly why =>
      obtain ⟨cert, hc, -⟩ := firstFailure_of_leafFailure hf
      rcases asm.blocked l why ho hf cert hc with hp | hm
      · exact absurd hf (leafFailure_ne_assembly hc hp)
      · exact hm

/-! ## Where the search ends -/

/-- **An attack from the leaf**: the construction builds a trace and its realization from it
(`SolvedForm.build`, `buildRealized`), the trace passes the witness check against `φ`'s negation
and the built-in criteria, the conjunction the kernel evaluates before `certify` reports an
attack, and it is a valid trace the criteria keep that realizes the leaf. -/
def AttackAt (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (φ : TraceFormula Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry))
    (order : Option (DeconstructionFirst.Requirements registry)) (l : OpenLeaf Sig) : Prop :=
  ∃ w rz, build registry refs D l = .ok w ∧ buildRealized registry refs D l = .ok (w, rz) ∧
    (check registry φ.neg w && nonRedundantB registry D w) = true ∧
    ∃ dt, registry.ValidTrace dt ∧ (Builtin.criteria registry heads fresh order).NonRedundant dt ∧
      CtxRealized registry dt l.ctx

/-- **The search `certify` runs is never stuck.**  On a model and a seed of the scope, with any
fuel, the search from the seed `ctx₀` of the negation of the lemma `φ` (`synthPlanE`) finds a
plan, which the kernel checks; or it fails, at a leaf at least, and at every leaf it fails with
it has a move that costs fuel (`OutOfFuel`: it stopped there for want of fuel), or the leaf
gives an attack (`AttackAt`).  Never at a leaf with no move that gives none.  The seed covers the
free slots of its formulas with an action (`SlotsCovered`), as the seed of a lemma of the scope
does (`SlotsCovered.of_certifySeed`): progress reads it at a negated action (`move_of_unsolved`).

Proved from the leaves the search fails with, which are leaves of its model at which it has no
move or a move that costs fuel (`synthPlanE_leaves`), and the two statements on its model: a leaf
without a move is solved (`SearchReachable.move_of_unsolved`, and its path replays, so that the
check runs, `SearchReachable.certificate`), and a solved leaf yields an attack
(`SearchReachable.attack_of_solved`).  No bound of the search withholds a move: past each bound,
the search defers the move to a later tier.  So each gap is a leaf at which the search has no move
at all, not a leaf at which a bound stopped it. -/
theorem synthPlanE_never_stuck {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ) (covers : SlotsCovered ctx₀)
    (eqs : EquationMoves registry refs D lemmas ctx₀)
    (graph : GraphMoves registry refs D lemmas ctx₀) (goal : GoalMoves registry refs D lemmas ctx₀)
    (nf : NormalFormMoves registry refs D lemmas ctx₀)
    (asm : AssemblyMoves registry refs D lemmas ctx₀) (fuel : Nat) :
    (∃ p, synthPlanE registry refs D fuel ctx₀ = .ok p) ∨
      ∃ ls, synthPlanE registry refs D fuel ctx₀ = .error ls ∧ ls ≠ [] ∧
        ∀ l ∈ ls, OutOfFuel registry refs D l ∨ AttackAt registry refs D φ heads fresh order l := by
  cases h : synthPlanE registry refs D fuel ctx₀ with
  | ok p => exact .inl ⟨p, rfl⟩
  | error ls =>
      obtain ⟨hne, hleaves⟩ := synthPlanE_leaves h
      refine .inr ⟨ls, rfl, hne, fun l hl => ?_⟩
      obtain ⟨hreach, ⟨hstuck, -⟩ | ⟨hfuel, -⟩⟩ := hleaves l hl
      · obtain ⟨hopen, hnone⟩ := searchStep_eq_stuck hstuck
        refine .inr ?_
        cases hf : leafFailure registry refs D lemmas l.reset with
        | error e =>
            -- the path replays: the check has the leaf's certificate
            obtain ⟨cert, hc⟩ := hreach.certificate
            simp [leafFailure, hc, Except.map] at hf
        | ok f =>
            cases f with
            | some f =>
                exact absurd hnone
                  (hreach.move_of_unsolved S eqs graph goal nf asm covers hopen hf)
            | none =>
                exact hreach.attack_of_solved S cons hlem eval hopen hf
      · exact .inl hfuel

/-! ## What `certify` takes from the search -/

/-- **The leaves the plan hands to Lean's context name the registry's rules**, on a model and a
seed of the scope: they are contexts the checker reaches (`synthPlanE_leaves_reached`), which
record no loose step and whose nodes are of the registry's rules (`Reached.noRule`,
`Reached.nodesOfRegistry`). -/
theorem synthPlanE_leaves_ruleIn {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order) {p : Plan Sig} {lp : LeafPlan Sig}
    {acc : LeafAcc Sig} (h : synthPlanE registry refs D fuel ctx₀ = .ok p)
    (hlp : leafPlanOf registry refs D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc)) :
    ∀ x ∈ acc.leanLeaves, ∀ c ∈ x.1, c.RuleIn registry := by
  intro x hx c hc
  have hi := (synthPlanE_leaves_reached (SearchNamesUnprimed.of_scope S.toAnyCriteriaScope)
    h hlp x hx).invariant S.toAnyCriteriaScope
  cases c with
  | ruleAt rule s =>
      have := hi.noRule _ hc
      simp [Constraint.isRuleAt] at this
  | node s n => exact hi.nodesOfRegistry s n hc
  | _ => trivial

/-- **The plan `certify`'s search finds reaches the tactic**, on a model and a seed of the scope:
`leafPlanOf` converts it (`synthPlanE_leafPlanOf`), and it and its leaves in Lean's context encode
(`leafPlanData_ok_of_tables`): the registry's tables have every symbol (`ModelScope.tables`), and
the leaves name the registry's rules (`synthPlanE_leaves_ruleIn`). -/
theorem synthPlanE_leafPlanData {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {fuel : Nat}
    {ctx₀ : Ctx Sig} {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order) {p : Plan Sig}
    (h : synthPlanE registry refs D fuel ctx₀ = .ok p) :
    ∃ d, leafPlanData registry refs D ctx₀ p = .ok d := by
  obtain ⟨lp, acc, hlp⟩ :=
    synthPlanE_leafPlanOf (SearchNamesUnprimed.of_scope S.toAnyCriteriaScope) h
  exact leafPlanData_ok_of_tables S.model.tables hlp (synthPlanE_leaves_ruleIn S h hlp)

/-- **`certify` is never stuck.**  On a model and a seed of the scope, with any fuel, what the search
answers `certify` when asked for an attack on the lemma `φ` (`certifyData`, with a trace of `φ`'s
negation wanted, that the built-in criteria keep where `builtinCriteria`) is

* a plan, `leafPlanData`'s of the plan the search found, with an explicit leaf for every case and
  every leaf hinted, which the tactic hands the kernel's plan checker;
* or a trace, encoded, on which the Boolean the kernel evaluates before the tactic reports it is
  true (`Wanted.accepts`: the witness check against `φ`'s negation, and the built-in criteria
  where `builtinCriteria`), so that the lemma is false: over every trace
  (`Witness.not_holds_of_check`), over the traces the built-in criteria keep where
  `builtinCriteria` (`Witness.not_holdsNonRedundant_of_check`, the strong form), and over the
  traces any criteria keep where its formula is bridgeable
  (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`, the general form, which the tactic
  takes over criteria `Witness.nonRedundantB` does not decide);
* or a failure, and then only where the search failed at leaves, one at least, at every one of
  which it stopped for want of fuel (`OutOfFuel`).

Proved from the search's statement (`synthPlanE_never_stuck`), with no gap more (its seed covers its
slots, `SlotsCovered`, as there), and from what
`certifyData` is proved to take of the search: its plan, converted and encoded
(`synthPlanE_leafPlanData`), and the trace of a leaf that gives an attack (`certifyData_trace`).

**Nothing is assumed of `grind` here**: `certifyData` only produces data.  That the kernel accepts
the plan, its leaves closed in Lean's context by `omega` and `grind` (or by their fallback
closers), is the tactic's (`closeWithLeafPlan`), outside the statement: the claim that `certify`
proves the lemma, reports a kernel-checked attack, or runs out of fuel rests on it, and on the
resources the search and the kernel take (`LIMITATIONS.md` §6.1). -/
theorem certifyData_never_stuck {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : Scope registry refs D ctx₀ heads fresh order)
    (cons : ConstructionGaps registry refs D lemmas ctx₀) (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry refs D lemmas ctx₀ φ) (covers : SlotsCovered ctx₀)
    (eqs : EquationMoves registry refs D lemmas ctx₀)
    (graph : GraphMoves registry refs D lemmas ctx₀) (goal : GoalMoves registry refs D lemmas ctx₀)
    (nf : NormalFormMoves registry refs D lemmas ctx₀)
    (asm : AssemblyMoves registry refs D lemmas ctx₀) (fuel : Nat)
    (seeded : List (ReusableLemma registry)) (raise : String) (builtinCriteria : Bool)
    (noun : String) (probablyFalse : List String) :
    (∃ p d, synthPlanE registry refs D fuel ctx₀ = .ok p ∧
        leafPlanData registry refs D ctx₀ p = .ok d ∧
        certifyData registry refs D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .plan d) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry refs D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .trace d text) ∨
      (∃ ls msg, synthPlanE registry refs D fuel ctx₀ = .error ls ∧ ls ≠ [] ∧
        (∀ l ∈ ls, OutOfFuel registry refs D l) ∧
        certifyData registry refs D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .failure msg) := by
  cases hc : certifyData registry refs D seeded fuel ctx₀ raise
      (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse with
  | plan d =>
      obtain ⟨p, hp, hd⟩ := certifyData_plan hc
      exact .inl ⟨p, d, hp, hd, rfl⟩
  | trace d text =>
      obtain ⟨w, hw, ha⟩ := certifyData_trace_accepts hc
      exact .inr (.inl ⟨w, d, text, hw, ha, rfl⟩)
  | failure msg =>
      refine .inr (.inr ?_)
      rcases synthPlanE_never_stuck S cons hlem eval covers eqs graph goal nf asm fuel with
        ⟨p, hp⟩ | ⟨ls, hls, hne, hall⟩
      · -- a plan the search finds is converted and encoded: the answer is a plan
        obtain ⟨d, hd⟩ := synthPlanE_leafPlanData S hp
        simp [certifyData, hp, hd] at hc
      · refine ⟨ls, msg, hls, hne, fun l hl => ?_, rfl⟩
        rcases hall l hl with hfuel | ⟨w, rz, hb, -, hck, -⟩
        · exact hfuel
        · -- a leaf that gives an attack: the answer is a trace
          have ha : Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true := by
            simp only [Bool.and_eq_true] at hck
            cases builtinCriteria <;> simp [Wanted.accepts, hck.1, hck.2]
          obtain ⟨_, _, _, -, -, ht⟩ := certifyData_trace (lemmas := seeded) (raise := raise)
            (probablyFalse := probablyFalse) hls hl hb ha
          rw [hc] at ht
          cases ht

/-! ## The statement about the lemma

`certify` searches from the seed of the lemma `φ` it is given, with the reused lemmas seeded into
it (`Seed.certifySeed`), and that seed means the lemma's negation (`Seed.seedOf_spec`).  So the
statements from a seed hold of the lemma, the gap between the seed and the lemma closed
(`EvaluatorGap.of_certifySeed`), the seed covering its slots (`SlotsCovered.of_certifySeed`, for a
lemma guarded as Tamarin asks), and the seed's part of the scope a check on the lemma
(`LemmaScope`). -/

/-- **The checks the scope asks of a seed** (`SeedScope`), as one Boolean the kernel evaluates:
among them, that no public name of the seed has a prime (`Ctx.unprimedNamesB`), so that the
names the construction gives open public variables are none of the lemma's, and that every
application of it is at its symbol's arity (`Ctx.wellFormedB`). -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.seedScopeB (T : GTheory Sig) (ctx : Ctx Sig) :
    Bool :=
  ctx.noRuleB && ctx.formulasOnlyB && ctx.constructorOnlyB && ctx.guardedUniversalsB &&
    ctx.guardedExistentialsB T && ctx.decidedUniversalsB T && ctx.bindersOccurB &&
    ctx.unprimedNamesB && ctx.wellFormedB

/-- A seed that passes the checks is in the seed's part of the scope. -/
theorem SeedScope.of_seedScopeB {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : ctx.seedScopeB registry.theory = true) : SeedScope registry ctx := by
  simp only [Ctx.seedScopeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

/-- **The seeded lemmas of the context `certify` searches from**, for the lemma `φ` with the reused
lemmas `lemmas`: its formulas that are one of `lemmas`, seeded, which the solved check exempts
(`ReusableLemma.seededFormulas`). -/
def certifyLemmas {registry : GRuleRegistry Sig} (φ : TraceFormula Sig)
    (lemmas : List (ReusableLemma registry)) : List (NNFFormula Sig) :=
  ReusableLemma.seededFormulas lemmas (Seed.certifySeed φ lemmas)

/-- **The seeded lemmas hold on every valid trace** where the reused lemmas hold
(`ReusableLemma.Holds`, the certificate `certify` takes for each lemma it seeds): each is a reused
lemma with its variables moved up, which a closed lemma does not notice
(`NNFFormula.evalT_shift_closed`). -/
theorem LemmasHold.of_reused {registry : GRuleRegistry Sig} {lemmas : List (ReusableLemma registry)}
    (hL : ∀ L ∈ lemmas, L.Holds) (ctx : Ctx Sig) :
    LemmasHold registry (ReusableLemma.seededFormulas lemmas ctx) := by
  intro ψ hψ dt hv tv iv
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hψ
  cases c with
  | formula χ =>
      simp only at hc
      split at hc
      · rename_i hany
        obtain rfl := Option.some.inj hc
        obtain ⟨L, hLmem, hL'⟩ := List.any_eq_true.mp hany
        have : ∃ a b, χ = L.seeded a b := by
          unfold ReusableLemma.seededAs at hL'
          split at hL'
          split at hL'
          exact ⟨_, _, beq_iff_eq.mp hL'⟩
        obtain ⟨a, b, rfl⟩ := this
        exact (NNFFormula.evalT_shift_closed registry.theory dt L.closed a b tv iv).mpr
          (hL L hLmem hv.1 hv.2 tv iv)
      · cases hc
  | _ => cases hc

/-- The context `certify` searches from has the seed's constraints. -/
theorem mem_seedLemmas {registry : GRuleRegistry Sig} {c : Constraint Sig} :
    ∀ {lemmas : List (ReusableLemma registry)} {ctx : Ctx Sig}, c ∈ ctx →
      c ∈ Seed.seedLemmas lemmas ctx
  | [], _, h => h
  | L :: lemmas, ctx, h => by
      unfold Seed.seedLemmas
      rw [List.foldl_cons]
      refine mem_seedLemmas (lemmas := lemmas) ?_
      split
      · exact h
      · exact List.mem_cons_of_mem _ h

/-- **The gap between the seed and the lemma is closed for the seed of the lemma**: a trace that
realizes the context `certify` searches from realizes the seed of the lemma, so it violates the
lemma, where the lemma is closed (`Seed.violates_of_seedOf`); and the witness evaluator finds the
lemma's negation true there, where it decides it (`TraceEval.evalG_of_evalT`). -/
theorem EvaluatorGap.of_certifySeed {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmasF : List (NNFFormula Sig)} {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)} (hc : (φ.toNNF true).closed = true)
    (hd : TraceEval.decidesB registry.theory (φ.toNNF false) = true) :
    EvaluatorGap registry refs D lemmasF (Seed.certifySeed φ lemmas) φ := by
  refine ⟨fun dt hv hr => ?_⟩
  obtain ⟨tv, iv, π, hπ, hall⟩ := hr
  have hn := Seed.violates_of_seedOf hc hv.1 ⟨tv, iv, π, hπ, fun c hc => hall c (mem_seedLemmas hc)⟩
  have hneg : (φ.neg.toNNF true).evalT registry.theory dt (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV := (Seed.toNNF_false_evalT registry.theory dt φ _ _).mpr hn
  have hd' : TraceEval.decidesB registry.theory (φ.neg.toNNF true) = true := hd
  unfold satisfiesB
  rw [TraceEval.evalG_of_evalT hd' hneg]

/-- **The scope of the statement about a lemma**: a model (`ModelScope`) whose search runs with
the four built-in criteria (`CriteriaScope`), and a lemma `φ` with reused lemmas `lemmas`, each
condition on them a Boolean the kernel evaluates:
* `φ` is closed, as a Tamarin lemma is;
* the context `certify` searches from, the seed of `φ` with the lemmas seeded into it
  (`Seed.certifySeed`), passes the checks of the seed's part of the scope (`Ctx.seedScopeB`,
  `SeedScope`), among them that none of its public names has a prime (`Ctx.unprimedNamesB`);
* the witness evaluator decides `φ`'s negation (`TraceEval.decidesB`): every quantifier of it has
  the guards the evaluator reads, as the antecedent's actions guard the outer ones;
* `φ` is guarded as Tamarin asks of a lemma (`TraceFormula.guardedB`, Tamarin's
  `formulaToGuarded`): each block of universals is an implication whose antecedent's actions and
  equations guard its variables, each block of existentials has a body whose actions and equations
  guard them, and so on in every subformula.  Tamarin refuses an unguarded lemma when it loads it.
  So the seed covers its slots (`SlotsCovered.of_certifySeed`): each time point of the lemma's
  prefix has an action of the antecedent, or a time equation of it to one, and its slot is an
  observation's.  `All #i #j. A()@#i & not (B()@#j) ==> F` is outside (`#j`), and so is
  `All #i. A()@#i | B()@#i ==> C()@#i`, whose antecedent is no conjunction of guards.

Tamarin's guardedness implies none of the other conditions: a lemma's closedness is another of
Tamarin's checks; the witness evaluator reads a variable of an action at an argument-wise position
only, as in `All x #i. A(h(x))@#i ==> B(x)@#i`, which is guarded; and the seed's part of the scope
excludes a guard `KU`, which Tamarin admits.  That every binder of the seed's formulas occurs in its
body (`Ctx.bindersOccurB`) follows from guardedness, through the seed's construction, which is not
proved: the condition stays. -/
structure LemmaScope (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (φ : TraceFormula Sig) (lemmas : List (ReusableLemma registry))
    (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry))
    (order : Option (DeconstructionFirst.Requirements registry)) : Prop where
  model : ModelScope registry refs D
  criteria : CriteriaScope registry D heads fresh order
  closed : (φ.toNNF true).closed = true
  seed : (Seed.certifySeed φ lemmas).seedScopeB registry.theory = true
  negationDecided : TraceEval.decidesB registry.theory (φ.toNNF false) = true
  guarded : φ.guardedB = true

/-- A lemma of the scope gives a seed of the scope. -/
theorem LemmaScope.scope {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : LemmaScope registry refs D φ lemmas heads fresh order) :
    Scope registry refs D (Seed.certifySeed φ lemmas) heads fresh order :=
  { model := S.model, seed := SeedScope.of_seedScopeB S.seed, criteria := S.criteria }

/-- **`certify` is never stuck on a lemma of the scope.**  For a model and a lemma `φ` of the scope
(`LemmaScope`), with reused lemmas that hold on every valid trace (`ReusableLemma.Holds`, the
certificates `certify` takes; trivially where none is reused), and with any fuel, what the search
from the seed of `φ` (`Seed.certifySeed`, which `certify` searches from) answers `certify`
(`certifyData`) is

* a plan, which the tactic hands the kernel's plan checker, and which proves `φ`;
* or a trace on which the Boolean the kernel evaluates before the tactic reports an attack is true
  (`Wanted.accepts`: the witness check against `φ`'s negation, and the built-in criteria where
  `builtinCriteria`), so that `φ` is false;
* or a failure, and then only where the search ran out of fuel at every leaf it failed with: with
  enough fuel, it finds a plan or an attack.

The gap between the seed and the lemma is closed (`EvaluatorGap.of_certifySeed`), the seed covers its
slots (`SlotsCovered.of_certifySeed`), and the seeded lemmas hold on every valid trace (`LemmasHold.of_reused`); the other gaps are hypotheses, as in
the statement from a seed (`certifyData_never_stuck`, from which this one follows). -/
theorem certify_never_stuck {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (S : LemmaScope registry refs D φ lemmas heads fresh order) (hL : ∀ L ∈ lemmas, L.Holds)
    (cons : ConstructionGaps registry refs D (certifyLemmas φ lemmas) (Seed.certifySeed φ lemmas))
    (eqs : EquationMoves registry refs D (certifyLemmas φ lemmas) (Seed.certifySeed φ lemmas))
    (graph : GraphMoves registry refs D (certifyLemmas φ lemmas) (Seed.certifySeed φ lemmas))
    (goal : GoalMoves registry refs D (certifyLemmas φ lemmas) (Seed.certifySeed φ lemmas))
    (nf : NormalFormMoves registry refs D (certifyLemmas φ lemmas) (Seed.certifySeed φ lemmas))
    (asm : AssemblyMoves registry refs D (certifyLemmas φ lemmas) (Seed.certifySeed φ lemmas))
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    (∃ p d, synthPlanE registry refs D fuel (Seed.certifySeed φ lemmas) = .ok p ∧
        leafPlanData registry refs D (Seed.certifySeed φ lemmas) p = .ok d ∧
        certifyData registry refs D lemmas fuel (Seed.certifySeed φ lemmas) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .plan d) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry refs D lemmas fuel (Seed.certifySeed φ lemmas) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .trace d text) ∨
      (∃ ls msg, synthPlanE registry refs D fuel (Seed.certifySeed φ lemmas) = .error ls ∧
        ls ≠ [] ∧ (∀ l ∈ ls, OutOfFuel registry refs D l) ∧
        certifyData registry refs D lemmas fuel (Seed.certifySeed φ lemmas) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) :=
  certifyData_never_stuck S.scope cons (LemmasHold.of_reused hL _)
    (EvaluatorGap.of_certifySeed S.closed S.negationDecided)
    (SlotsCovered.of_certifySeed S.closed S.guarded) eqs graph goal nf asm fuel lemmas
    raise builtinCriteria noun probablyFalse

end Tamalean.Core.Refutation.Search
