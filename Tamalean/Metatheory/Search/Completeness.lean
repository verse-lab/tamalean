module

import Tamalean.Metatheory.Search.SolvedFormSound
public import Tamalean.Metatheory.Search.RealizationSound
public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Search.NormalHeads
public import Tamalean.Metatheory.Search.NormalOrigins
import Tamalean.Metatheory.Search.LaidReplay
import Tamalean.Metatheory.Search.SteplessSupplied
import Tamalean.Metatheory.Search.LaidFresh
import Tamalean.Metatheory.Search.LaidKD
import Tamalean.Metatheory.Search.LaidRules
import Tamalean.Metatheory.Search.LaidCriteria
public import Tamalean.Metatheory.Search.LaidFreshOrigin
import Tamalean.Metatheory.Search.CollapsedPremise
public import Tamalean.Metatheory.Search.LaidDeconstruction
import Tamalean.Metatheory.Search.LayoutSound
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.UnifiedFacts
import Tamalean.Metatheory.Search.EdgeMoves
import Tamalean.Metatheory.Search.CoveredSlots
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Instance
public import Tamalean.Metatheory.Textbook.Layers
public import Tamalean.Metatheory.Search.SearchConcrete
public import Tamalean.Metatheory.Search.Invariants
public import Tamalean.Metatheory.Search.PremiseSources
public import Tamalean.Metatheory.Search.NormalInvariant
public import Tamalean.Metatheory.Search.Invariant.TakersCover
public import Tamalean.Metatheory.Search.EquationMoves
public import Tamalean.Metatheory.Search.GroundProgress
public import Tamalean.Metatheory.Search.BaseProgress
public import Tamalean.Metatheory.Search.BaseGroupProgress
import Tamalean.Metatheory.Normalized.NodeNormalSound
public import Tamalean.Metatheory.Search.Invariant.SidesRecorded
import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
import Tamalean.Metatheory.Search.Invariant.DecidedFormulas
import Tamalean.Metatheory.Search.Invariant.SeedRealized
public import Tamalean.Metatheory.Search.Invariant.NoLast
public import Tamalean.Metatheory.Search.Invariant.ChainStarts
public import Tamalean.Metatheory.Search.Invariant.ChainsAtKD
public import Tamalean.Metatheory.Search.FormulasHold
public import Tamalean.Metatheory.Search.UniversalsHold
import Tamalean.Metatheory.Search.GuardsMatch
public import Tamalean.Metatheory.Search.GuardsMatchModulo
import Tamalean.Metatheory.Search.GuardsObserved
import Tamalean.Metatheory.Search.Invariant.Unified
public import Tamalean.Metatheory.Search.Driver
import Tamalean.Metatheory.Search.CertifyData
import Tamalean.Metatheory.Search.FormulaMoves
public import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Search.ProvenanceMoves
import Tamalean.Metatheory.Search.EncodedMatch
import Tamalean.Metatheory.Proof.Constraints.IrreducibleClashSound
public import Tamalean.Metatheory.Search.RenamedNormal
public import Tamalean.Metatheory.Search.HeadsKeptMatch
import Tamalean.Metatheory.Search.EvaluationProgress
public import Tamalean.Metatheory.Search.SortProgress
import Tamalean.Metatheory.Search.PairProgress
import Tamalean.Metatheory.Search.VariableWalk
import Tamalean.Metatheory.Search.OpeningMoves
import Tamalean.Metatheory.Search.SeedSound
import Tamalean.Metatheory.Search.GuardedSeed
public import Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrderFree
public import Tamalean.Metatheory.Search.ProgressMoves
public import Tamalean.Metatheory.Search.OrderMoves
public import Tamalean.Metatheory.Search.FreshMoves
public import Tamalean.Engine.Search.SearchGoals
public import Tamalean.Metatheory.Search.ReachedSound
public import Tamalean.Metatheory.Normalized.ConstraintEvalSound
public import Tamalean.Engine.Search.Guarded
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
public import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
import Tamalean.Metatheory.Search.EagerMoves
import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
import Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge
import Tamalean.Metatheory.Search.SubstituteShared

/-!
# Where the search ends: four statements

The aim is a `certify` that, on every model of the class it supports, ends in a proof the kernel
checks, an attack the kernel checks, or out of fuel: never at a leaf it has no move for, nor at a
solved leaf that gives no attack.  Two statements say so, over the leaves the search reaches
(`SearchReachable`) and does not close at once (`searchCloses`), a third, of the search itself,
from them, and a fourth, of what `certify` gets, from the third:

* **A solved leaf yields an attack**, in two forms.  At an open leaf that passes the solved
  check (`SolvedForm.leafFailure` is `.ok none`), the construction builds a trace.  The general
  form, whatever the criteria the search runs with (`SearchReachable.attack_of_solved_anyCriteria`,
  on `AnyCriteriaScope`): the trace passes the witness check against the lemma's negation
  (`Witness.check`), and it is a valid trace that realizes the leaf, but its last position, which
  only the step case of an induction has and the trace need not end at; so the lemma is false over
  every trace, and, where the bridge applies, over the traces any criteria keep
  (`SearchReachable.not_holds_of_solved_anyCriteria`).  Where the search runs with the built-in criteria
  (`SearchReachable.attack_of_solved`, on `Scope`), the trace also passes the checks of the
  criteria's data (`Witness.nonRedundantB`), the conjunction the kernel evaluates before
  `certify` reports an attack over criteria it decides; and where the built-in criteria's theory has no
  symbols (`NoTheorySymbols`), the strong form: the built-in criteria keep the trace
  (`Builtin.nonRedundant_of_nonRedundantB`), so the lemma is false over
  those traces, whatever its formula (`SearchReachable.not_holds_of_solved`).  Over
  Diffie-Hellman and xor, the general form.
* **Progress** (`SearchReachable.move_of_unsolved`).  At an open leaf that fails the solved
  check, `acceptedMoves` offers a move, which the search takes (`HasMove`).
* **The search is never stuck** (`synthPlanE_never_stuck`).  With any fuel, `certify`'s search
  finds a plan, or fails at leaves, at least one, each of which it stopped at for want of fuel
  (`OutOfFuel`: it has a move there, which costs fuel) or gives an attack, its last position
  aside (`AttackAtButLast`): every leaf it stopped at for want of a move does
  (`synthPlanE_stuck_attack`).  From a seed without a last position, as `certify`'s seed of a
  lemma is, and with graph sources whose cases have none, the attack realizes the whole leaf
  (`AttackAt`, `synthPlanE_stuck_attackAt`).
* **`certify` is never stuck** (`certifyData_never_stuck`).  With any fuel, what the search answers
  `certify` (`certifyData`) is the plan it found, converted with a hinted leaf for every case
  (`leafPlanData`), which hands no leaf to Lean's context (`leafPlanOf_leanLeaves_nil`: every
  test of the search is a reflected closer) and which the kernel's plan
  checker accepts with no obligation (`checkLeafPlan_leafPlanOf`), so that the plan refutes the
  seed over the traces the criteria keep, with nothing proved in Lean's context
  (`certifyData_plan_refutes`); or a trace on which the Boolean the kernel evaluates before
  an attack is reported is true (`Wanted.accepts`), the trace of the first leaf the search stopped
  at for want of a move, where it stops (`certifyData_first_stuck`), as Tamarin stops at its first
  solved constraint system; or a failure only where every leaf it failed with ran out of fuel.  What `certifyData` takes of the search is proved (`CertifyData.lean`),
  with no gap more.
* **`certify` is never stuck on a lemma** (`certify_never_stuck`).  The four statements above start
  from any seed `ctx₀`.  `certify` searches from the seed of the lemma `φ` it is given, with the
  reused lemmas seeded into it (`Seed.certifySeed`), in normal form (`Ctx.toNormal`), which a
  trace of the model realizes exactly where it violates `φ` (`Seed.seedOf_spec`,
  `CtxRealized.toNormal_iff`).  So the last statement
  holds of the lemma, the gap between the seed and the lemma closed
  (`EvaluatorGap.of_certifySeed`), for a lemma of the scope (`LemmaScope`: the seed's part of the
  scope read as checks the kernel decides on the lemma, and the lemma guarded as Tamarin asks,
  `TraceFormula.guardedB`) whose reused lemmas hold on every valid trace.  So `certify` proves
  the lemma, over the traces the criteria keep, reports an attack, or runs out of fuel
  (`certify_proves`), with nothing assumed of `omega` or `grind`.
* **`certify` proves a `.spthy` lemma** (`certify_proves_lemma`).  On the data `certify` builds for
  a model without theory symbols (`builtinData`: the built-in criteria's own data, with the graph
  sources the frontend registers: the model's source table, or the table refined by its sources
  lemmas, followed by its table of premise goals where it has one), the plan checker's soundness
  premises are the scope's: the scope asks that each entry of the table be checked with the
  criteria's own data and have no leaf closed in Lean's context, which with the proofs of its seeds
  over the traces the criteria keep is the entry's certificate (`TableScope.checkedOn`,
  `SeedsCertified`), and that every other graph source be certified over those traces
  (`LemmaScope.sourcesCertified`).  For a lemma whose bridges the kernel decides
  (`TraceFormula.stuckInvariantB`), the lemma then holds as the `.spthy` file states it, over every
  trace against the textbook attacker.  What is left are the kernel's decisions and the model's
  declarations: its facts about its rules (`MergeFacts`), the requirements of the built-in criteria
  (`DeductionOrder.Requirements`, `DeductionOrder.FreshRequirements`), of fresh names and of
  deconstruction before construction, and those of the bridge from the textbook attacker
  (`TextbookRequirements`), which the frontend declares.

All three are stated over total functions only: the search's steps (`searchStep`,
`acceptedMoves`, `Memo.step`, the closing tests), the solved check (`SolvedForm.leafFailure`,
`firstFailure`), the construction (`SolvedForm.build`, `buildRealized`), the checks on a witness,
and the search itself (`goUntil`), which goes down in its fuel, and else in its run of
steps that cost none (`Memo.step_lt`), and takes the steps of `SearchReachable`
(`synthPlanE_leaves`, in `Driver.lean`).

**The scope** (`Scope`): conditions on a model, on its criteria and on a seed, each decided once per
model or on the seed.  The model: rules
that apply no destructor and whose side conditions are sort conditions on variables, Tamarin's
intruder (the attacker's rules the checker builds nodes of, `pub` and `gen_fresh`, each rule concluding a `KU`
logging it and each logging a `KU` concluding it, `fr` the only rule concluding `Fr`), graph
sources that are the entries of a source table of checked plans whose starts (their seeds, none
an atom, in front of their goals) are as a seed is, but for a sort condition, and whose cases
record a step at their goal's slot (`TableScope`), or
action sources whose cases keep the invariant and record a step at their goal's slot, or premise
sources, Tamarin's sources of protocol facts, whose cases keep it with their goal's body behind
them and have a step at a slot of their own, the cases of either bringing their normal-form
conditions at heads where the carrier keeps a normal application under renaming
(`GraphScope`, `GraphSource.InScope`, `GraphSource.HeadsKept`), such as the
entries of a table of premise goals the kernel checks (`PremiseTableScope`), symbol tables with
every fact and action
symbol (`TablesComplete`), no public name
of a rule with a prime, which no quoted name of Tamarin has and every name the construction gives
an open public variable has (`ModelScope`).  The seed, the context the search
starts from: it has no constraint but formulas, so it records every step as a node, applies no
destructor, its universals are guarded by actions other than the built-in `Fresh`, its existentials
and universals are guarded as the witness evaluator reads them, every binder of its formulas
occurs in its body, and no public name of it has a prime (`SeedScope`):
with the universals, Tamarin's guardedness, read on the seed.  The model and the seed are the scope
over any criteria (`AnyCriteriaScope`), whose criteria include the four built-in ones and no union
elements (`BuiltinIncluded`), on which the invariant and the general form of the attack hold; the
criteria: the built-in criteria (`Builtin.criteria`) with its forbidden patterns, with a search
that substitutes definitions as soon as it has them, as `certify`'s does by default
(`CriteriaScope`), which the strong form and the statements built on it read.

**The carrier's certificate** (`CarrierCertificate`): the scope asks nothing of the carrier; the
statements take its certificate beside the scope.  It holds the laws the frontend proves for every
model (`TableLaws`, `SearchFacts`, `Normalization.Generic`, `GTheory.NamesKept`,
`GTheory.TableHeadsKept`, `GTheory.TableHeadsTabled`) and the gaps (`CarrierGaps`): each the
conclusion that a step of the proofs draws from a fact of the carrier that holds on a structural
carrier and is false over Diffie–Hellman, stated for any carrier: that the trace read off a solved
leaf realizes it at a residual case of its proof (`RealizedResidual`: a carrier without the
construction laws, or criteria that split a head at which the carrier is not argument-wise;
elsewhere the realization is proved over the certificate's laws,
`CarrierCertificate.builtRealized`); and, for
each kind of failure whose move reads such a fact, that an open leaf failing so has a move.  A
pending ordering has its move on every carrier (`movesAt_unordered`): a
`coerce` the checker writes in normal form reads as the move's pattern, which the definitions
leave alone where the search has no other move.  So has a `KD` of a message variable
(`movesAt_kdOfVariable`), where normalization invents no name.  That the contexts the checker
reaches keep the invariant, have no last position and realize the seed is proved for every carrier whose tables of
variants have their laws
(`TableLaws.invariantOnReached`, `TableLaws.noLastOnReached`, `TableLaws.seedRealizedOnReached`):
the checker writes what it adds in normal form, and the invariant is kept so
(`Invariant.respells`).  A carrier without an equational builtin (structural, argument-wise
at every constructor, no table of variants, no group) has the certificate from the proofs
(`CarrierCertificate.of_structural`); WireGuard's carrier has it modulo the gaps, and the
statements apply to its lemmas (`Tamalean/Examples/Native/WireGuard/Completeness.lean`).

**The invariant** (`Invariant`): what holds of every context the checker reaches from such a
seed (`Reached`: by any reduction the checker accepts, in any plan, written by hand or not, whose
data, what a plan supplies of its own, pass the shape tests of the scope: no destructor, every
application at its arity, no public name with a prime, `Reduction.dataPasses`, as the search's
do, the last where the context has no such name, `SearchNamesUnprimed.of_scope`), and what the
solved check rests on.  It is the central list of the
invariants the search maintains, one documented field per invariant (`Invariant`,
`Invariants.lean`), proved by induction over `Reached` from the scope: one run of the framework's
generic theorem on their conjunction (`Reached.invariantOn`).  The edges, the actions and the
loggings of the `KU` premises are stated over the solutions of the equations modulo the carrier's
theory, not after the context's definitions, which change as the context grows; at a solved leaf they give the forms the construction reads
(`SolvedForm.edgesJoin_of_edgesUnified`, `SolvedForm.actionsObserved_of_actionsUnified`), and one
fact after the definitions (`SolvedForm.resFact_eq_of_factsUnified`).  Every field is proved:
the invariant holds at every context the checker reaches (`Reached.invariant`), which follows the
plan checker, the model's graph sources first.  A case of the plan checker is a case of an action
source, a case of a premise source, or a case of the checker (`checkReductionFromG_cases`), and a
case of an action source renames its leaf into the using context, with the goal it reads there
(`Piece.imported`), so the invariant holds there where every case of every action source keeps it
with its goal behind it (`GraphSource.KeepsInvariant`).  A premise source's goal is a node,
whose actions and side conditions the case reads from the using context's node: a case keeps the
invariant in front of the using context where it keeps it with the goal's body behind it
(`PremiseImported.invariant`, `GraphSource.PremiseKeepsInvariant`), as the entries of a table of
premise goals the kernel checks a second time from the goal with its body do
(`PremiseTableScope.premiseKeepsInvariant`).  The source table's leaves are contexts the
checker reaches from the entries' starts (`TableScope.reached`), and its cases leave out the
seeds, and with seeds every formula but the atoms that are not negated, which no field reads, and
add atoms that only the shape tests constrain (`SourceEntry.invariant_unseed`), so its entries keep
it (`TableScope.keepsInvariant`);
a source that gives no case keeps it trivially (`GraphSource.KeepsInvariant.of_noCases`), and a
source each of whose cases, with its goal behind it, is built of parts that fit keeps it field by
field (`GraphSource.KeepsInvariant.ofParts`), as the exposure analysis does where its table is the
analysis's and its witnesses log an action or read no `KD` (`Exposure.graphSource_keepsInvariant`,
`Exposure.witnessesFollowedB`).

**The gaps.**  The gaps of the carrier's certificate (`CarrierGaps`) are the only ones, and none is
left for a carrier that has it from the proofs (`CarrierCertificate.of_structural`).  There every
way an open leaf fails the solved check has a
move, a closer that closes it, or does not occur (`SearchReachable.move_of_unsolved`), the trace
check included: at a leaf that fails only it, the trace read off the leaf replays, generates each
fresh name once and meets the built-in criteria (`OpenReachable.nonRedundantB_eq_false`,
`OpenReachable.nonRedundantB_of_trace`).  The construction has none left either: the trace built
from a solved leaf realizes it, its providers read off the leaf's edges
(`BuiltFromSolved.edgeProviders`).  The statements from a seed take the witness evaluator's step
from the seed to the lemma as a hypothesis (`EvaluatorGap`), which the statement about the lemma
does not need (`EvaluatorGap.of_certifySeed`); and every statement takes the precondition that the
seeded lemmas hold on every valid trace (`LemmasHold`).  A gap found later is a hypothesis of the
statements, a field of a structure by what it is about, whose docstring starts with
`TODO (completeness gap):` and says what the gap is, the smallest model where it fails, if one is
known, and what would discharge it; `LIMITATIONS.md` lists such fields, and the test
`Tamalean/Test/Search/Completeness.lean` pins which are left: the certificate's.

**What is proved here.**  That the construction runs on every leaf (`SolvedForm.built_of_leaf`):
it reads a trace off the leaf's graph (`SolvedForm.laidTrace`), one step for each class of slots,
at a position of its own (`SolvedForm.laidPos`), and gives every slot the leaf names its class's
position (`SolvedForm.laidRealization_iv`, `BuiltFromSolved.timed`); two classes have two
(`SolvedForm.laidPos_inj`).  The check's last condition decides that the trace replays,
generates each fresh name once, meets the criteria and keeps the leaf's statements that no step
lies between two slots (`SolvedForm.traceFailure`, `SolvedForm.trace_of_traceFailure`); the last
holds whatever the trace, since no context the checker reaches from a seed of the scope has such
a statement (`Invariant.noAdjacency`): the witness evaluator decides none, so neither a seed nor
a source table's goal of the scope has one, and no reduction adds one.  That
at those time points the trace realizes the leaf's nodes, premises, conclusions, observed
actions, sort conditions, and facts in the state, and an edge goes forward between two facts that
are one (`BuiltFromSolved.holdsB`, `BuiltFromSolved.edge_lt`, `BuiltFromSolved.edge_facts`, from
`RealizationSound.lean`): a node's facts are read off its rule instance; the step of a
class with a node is its node's (`SolvedForm.classStep`), one rule instance with every other node
of the class (the check's condition on classes and instances), so that the solved check's
conditions on equations and sorts, classes and instances and observed actions relate the leaf's
patterns to that step's values; the step of a class without a node that observes an action logs
it, or the trace does not replay (`SolvedForm.loggingStep`); and the layout's depth-first order
follows every ordering of the leaf's expansion, an edge's and a chain's too, on a leaf the search
leaves open: such a leaf has no cycle of orderings, which `cyclicOrder` would close
(`SolvedForm.layoutOrder_follows`, in `LayoutSound.lean`).  That every chain
of a solved leaf has ended or was unfolded (`chainUnfolded_of_solved`): the check reads a chain
that starts at a message variable as a `KD` of one, Tamarin's forbidden chain.  That such a chain
holds where the edges do (`BuiltFromSolved.holdsB_chain`): every chain of a context the checker
reaches starts at a step of `irecv` or of a deconstruction rule (`Invariant.chainStarts`, in
`Invariant/ChainStarts.lean`), so the edge of an unfolding goes into the `KD` premise of a
deconstruction step (`BuiltFromSolved.deconKdAt?_of_unfolding`), and the chain holds along its
unfoldings, under every provider assignment that names the providers of the leaf's edges
(`EdgesProvided`).  That the providers the construction reads off a solved leaf are such a
provider assignment (`BuiltFromSolved.edgeProviders`, from `SolvedForm.SolvedLaid.providers` and
`SolvedForm.SolvedLaid.edgesProvided`, in `LaidReplay.lean`), where the criteria include the
built-in ones and no union elements.  That at a leaf that fails only the check's last condition
the trace meets pairing, fresh names, the `KU` merge and the second half of deconstruction before
construction (`OpenReachable.nonRedundantB_of_trace`, from `SolvedForm.SolvedLaid.nonRedundantB_of`,
in `LaidCriteria.lean`): two steps of one value are two patterns of the leaf one after the
definitions, through the construction's faithful names, which the leaf's merges, its orderings or
the forbidden patterns of pairing and of fresh names rule out.  That the realization check
finds a formula of a leaf the search reaches true where it holds (`BuiltFromSolved.formulas`):
every formula of a context the checker reaches from a seed of the scope is one the witness
evaluator decides, or a statement that no step lies between two slots
(`Invariant.decidedFormulas`, in `Invariant/DecidedFormulas.lean`).  That the formulas of a solved
leaf hold on the built trace, but for the seeded lemmas: its connectives and existentials from the
parts and instances the check finds in it, its orderings, time equalities, negated time equalities
and statements that no step lies between two slots from the layout's positions, a negated
ordering from the check's condition on the layout and the closer `orderClash`, its disequations
and negated actions from the construction's names, which are faithful at every leaf the search
reaches (a negated action at a class with neither a node nor an observed action from the dummy
`fr` the class gets, `SolvedForm.dummyStep`), and its guarded universals where the saturation reads a match at every value of the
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
equation whose sides the check finds `equated`, and a negated action that its slot's class logs
or observes, are closed by `openContra`.  In `EdgeMoves.lean`,
that two edges that edge uniqueness makes one, and the leaf does not, have a move, the eager
`edgeUnique`.
That no open leaf has a universal guarded by the built-in `Fresh`, and that an instance the search's
saturation finds, the opening of a formula the leaf has not opened where it progresses, and
the closing of a `⊥`, are moves the search takes (`FormulaMoves.lean`); and so is the opening of
every other existential the leaf has not opened (`OpeningMoves.lean`): the search reads a
formula as opened only where the check does (`formulaMove?`, `openedIn`), so that a formula
whose instance its eager substitution changed is opened again, and the binders of a context the
checker reaches occur in their bodies (`Invariant.bindersOccur`), so the opening is capture-free
and adds an instance at the supply's next name.
In `AttackerMoves.lean`, that the search's moves are those of its tiers (`rankedMoves`: every
generator proposes moves whose data apply no destructor), so that a move a tier proposes and the
search accepts is a move, and that an open chain has one unless the search withholds the
chain's next step, and an occurrence that no step supplies has one, which the last tier proposes
for every such goal of the reader: a premise position's solution
(`acceptedMoves_ne_nil_of_unsuppliedAt`); and that no bound of the
search withholds a move: past `chainDepthBound`,
`rawChaseBound`, `reuseChainBound` and `protoChaseBound` the search takes the move in its last tier
(`acceptedMoves_ne_nil_of_backstop`, `…_of_backstopInstance`).  In `ProgressMoves.lean`, that the search reads a chain as waiting where the
check reads it as settled, at the step of the class of its start (`chainWaitsAt?_eq_none`).
That an undecided negated ordering has its split
(`acceptedMoves_ne_nil_of_notBefore`), and an action other than a `KU` at a slot whose class has
no step has its origin, by the rules or by a graph source, whose every case records
a step at its goal's slot (`acceptedMoves_ne_nil_of_actionWithoutStep`), both in
`ProgressMoves.lean`, with the eager tier
(`acceptedMoves_ne_nil_of_eager`).  That a pending merge or eager split has a move
(`hasMove_of_unmerged`, `hasMove_of_unsplit`): the check calls
the generators of the eager moves on the leaf's expansion as the search does, and the search
accepts every move they propose, with progress (`EagerMoves.lean`; a split under the resolved
pattern needs that the definitions leave it alone, `resolveN_ctxDefs_resolveN`, from
`Resolution.lean`); and so has a pending ordering, which the search proposes under the pattern
the checker reads as it means it (`hasMove_of_unordered`, `OrderMoves.lean`).  That a `KD` of a
message variable has a move or is closed: where a move that records where such a variable comes
from is pending, its last tier proposes the move, and the checker accepts it with progress
(`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`, `ProvenanceMoves.lean`); where these moves are
done, the leaf has a cycle of orderings, which the leaf test closes
(`VariableWalk.cyclicOrder_of_kdOfVariable`, `VariableWalk.lean`).  A walk back from a step that
carries the variable modulo the theory (in the normal form of its fact, `Carries`), along the
leaf's edges, chains and loggings, reaches the variable's `KU` before the step: the rules keep the
variable in a subterm a premise keeps (`GRuleRegistry.argwiseGroundedB`), the premise has its
edge, its chain or its logging, and a logged `KU` of a term with the variable is split, merged or
built by a step.  The ordering of a node's conclusion `KD` of the variable before that logging
(Tamarin's forbidden chain), or the merge of two loggings of its `KU`, closes the cycle.  It holds
on every carrier whose normal forms invent no name (`GTheory.NamesKept`), Diffie–Hellman's
included, whose deconstructions read the `KD` of a variable.  That a sort
condition the leaf does not meet is closed (`leafCloses_of_sort`): it is one
the leaf records, since every node's side conditions are (`sort_of_firstFailure`), and the
search's closers judge its term after the same definitions (`not_sortUndecided`).  Over every
carrier, at a head where it is not argument-wise, such a condition is closed, or the leaf has a
move, or the condition is a residual case (`sort_residual`, from `SortProgress.lean`).  That a fresh
name nodes of two classes take has a move, under a structural carrier, where no node takes it
under another pattern (`hasMove_of_freshTwice`, `FreshMoves.lean`); and that, where the search
substitutes definitions, as the scope asks, a leaf with no move has no such node
(`not_unrestatedFresh_of_eager`): every node covers its rule's parameters
(`Invariant.takersCover`), and the leaf meets every sort condition, which the check tests before
the supplies.  On every carrier, the nodes of a leaf take fresh names in normal form, since every
context the checker reaches is in normal form and every `Fr` takes a name or a variable, so the
check and the search compare the same names (`movesAt_freshTwice`); a name a step of `fr`
generates is an atom, by its rule's side condition.  That an equation the leaf does not satisfy
has a move, the decomposition of
the smallest that fails, or is closed (`not_equation_of_noMove`, `EquationMoves.lean`): a
metavariable's equation that the definitions do not read has the metavariable inside its other
side, which the occurs check closes (`occursPair_of_unread`), and, where the search substitutes
definitions, as the scope asks, every equation that fails at a leaf without a move is between
sides they leave alone (`resolved_of_eager`), which the closers close: two applications of one
head have one arity, the leaf being well formed (`Invariant.shape`).  Over every carrier, such an
equation is closed, or the leaf has a move, or the equation is a residual case
(`equation_residual`, `EquationResidual`), the moves and closers at the heads of ground equations
answering those at a ground head (`groundEquation_of_noMove`, `GroundProgress.lean`).  That
an action observed at a step
that no instance of its class logs has a move, its origin, which the search's last tier proposes
for every such goal of the reader at a slot with a node, and, where the criteria merge two
loggings of one `KU`, as the built-in ones do, for a `KU` or a `K` at a slot without a rule
(`hasMove_of_foreignAction`).  That two rules at one class of slots have a move: at one slot the
closer closes the leaf, at two the eager collision tier takes `nodeEq`, which the checker accepts
with no case (`hasMove_of_twoRules`).  And, in `Driver.lean`, that the leaves the search fails with
are leaves of `SearchReachable`, at which it has no move or a move that costs fuel, and that a
failure has one (`synthPlanE_leaves`); and that with more fuel it gives the same answer unless it
ran out of fuel (`synthPlanE_more_fuel`): the same plan, or the same failure at leaves without a
move.

**Outside the statements.**  The oracle hints every leaf to the reflected closer of the test that
closes it, which the checker evaluates (`LeafHints`), so the plan of a lemma hands no leaf to
Lean's context (`leafPlanOf_leanLeaves_nil`), and nothing is assumed of `omega` or `grind`.
Outside the statements are the tactic's rebuilding of
the data as the terms the kernel checks and the resources the search and the kernel take.
`certifyData` picks a trace by the Boolean the kernel evaluates (`SearchGoals.leafTrace`,
`Wanted.accepts`), so nothing is assumed of that choice.

**Other classes.**  The statements are for the scope above.  Beyond it, the gaps change:
* *a ground equation* (`signing`, `revealing-signing`): the carrier is not structural, and its
  criteria are pairing, the merges and eager splitting only;
* *multiset union*: the criteria add union elements, which `Witness.nonRedundantB` does not
  decide (the general form of the attack, `SearchReachable.attack_of_solved_anyCriteria`, needs
  no criteria), and its exposure source is a graph source the scope does not have;
* *xor* and *Diffie–Hellman*: equations and sorts between sums or products, chains through
  `d_xor_0` and `d_exp_0`, and tables of variants and groups in the carrier;
* *a lemma that applies a destructor* (`fst(x)`): its seed is outside the scope, and its search
  can stop at a leaf with a term that is no normal form (`LIMITATIONS.md` §6.1).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The trace of a solved leaf -/

/-- **The construction runs on every leaf**: the trace read off its graph, and the same trace with
its realization (`build`, `buildRealized`).  The construction is total; whether the trace is one
is the check's last condition, and the witness check's. -/
theorem built_of_leaf {registry : GRuleRegistry Sig} [RegistryCarrier registry] (l : OpenLeaf Sig) :
    build registry l = .ok (laidTrace registry l.ctx {}) ∧
      buildRealized registry l = .ok (laidTrace registry l.ctx {},
        laidRealization registry l.ctx {}) :=
  ⟨rfl, rfl⟩

/-- **A solved context passes the check's last condition**: the trace read off its graph. -/
theorem traceFailure_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    (h : firstFailure registry D lemmas ctx cert next = none) :
    traceFailure registry D ctx cert = none := by
  simp only [firstFailure, firstOf_cons_eq_none] at h
  exact h.2.2.2.2.2.2.2.2.2.1

/-- **What the check's last condition decides of the trace read off a leaf's graph**: it
replays, generates each fresh name once, meets the criteria `D` names, and keeps the leaf's
statements that no step lies between two slots, at the time points the realization gives them. -/
theorem trace_of_traceFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {cert : Certificate Sig} (h : traceFailure registry D ctx cert = none) :
    (replayD registry (laidTrace registry ctx cert)).isSome = true ∧
      freshUniqueB (labelsD registry (laidTrace registry ctx cert)) = true ∧
      nonRedundantB registry D (laidTrace registry ctx cert) = true ∧
      ∀ e ∈ adjEdges (readCtx ctx), (laidRealization registry ctx cert).iv e.2 ≤
        (laidRealization registry ctx cert).iv e.1 + 1 := by
  unfold traceFailure at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hr
    split at h
    · cases h
    · rename_i hf
      split at h
      · cases h
      · rename_i hn
        refine ⟨Option.ne_none_iff_isSome.mp (by simpa using hr), by simpa using hf,
          by simpa using hn, fun e he => ?_⟩
        rw [Option.map_eq_none_iff, List.find?_eq_none] at h
        simpa using h e he

/-- **A context fails the solved check at its last condition only where the trace read off its
graph fails it** (`traceFailure`): every earlier condition reports a failure of another kind. -/
theorem traceFailure_of_firstFailure_trace {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig}
    {cert : Certificate Sig} {next : Supply} {why : String}
    (h : firstFailure registry D lemmas ctx cert next = some (.trace why)) :
    traceFailure registry D ctx cert = some (.trace why) := by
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
  · obtain ⟨_, hg⟩ := instanceFailure_eq_some htv
    cases hg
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
  · exact htv

/-- `firstOf` passes over a test that reports no failure of the kind it returns. -/
theorem firstOf_cons_of_ne {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)}
    {a : α} (h : firstOf (t :: ts) = some a) (hne : ∀ b, t () = some b → b ≠ a) :
    t () = none ∧ firstOf ts = some a := by
  rcases firstOf_cons_eq_some_iff.mp h with h' | h'
  · exact absurd rfl (hne a h')
  · exact h'

private theorem eq_nil_of_head?_map_eq_none' {α β : Type} {g : α → β} {l : List α}
    (h : l.head?.map g = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => cases h

/-- **A context that fails the solved check at its last condition only passes every other
one**: each earlier condition reports a failure of another kind (`traceFailure_of_firstFailure_trace`),
so none reports one, and the context has no open goal (as `openGoals_eq_nil` reads a solved one). -/
theorem conditions_of_firstFailure_trace {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig}
    {cert : Certificate Sig} {next : Supply} {why : String}
    (h : firstFailure registry D lemmas ctx cert next = some (.trace why)) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) = none ∧
      classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) = none ∧
      instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) = none ∧
      supplyFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx = none ∧
      actionFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
        (readCtx ctx) = none ∧
      explainedFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
        ctx (cert.withNodes ctx) = none ∧
      pairingFailure registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = none ∧
      mergeFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
        ctx (Resolved.of registry (readCtx ctx)) = none ∧
      orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
        ctx (Resolved.of registry (readCtx ctx)) = none ∧
      SolvedForm.openGoals registry D lemmas ctx cert next = [] := by
  unfold firstFailure at h
  dsimp only at h
  obtain ⟨he, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, hg⟩ := equationFailure_eq_some hb; cases hg
  obtain ⟨hc, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba
    rcases classFailure_eq_some hb with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, hg⟩ <;> cases hg
  obtain ⟨hl, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, _, hg⟩ := layoutFailure_eq_some hb; cases hg
  obtain ⟨hi, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, hg⟩ := instanceFailure_eq_some hb; cases hg
  obtain ⟨hs, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, hg⟩ := supplyFailure_eq_some hb; cases hg
  obtain ⟨ha, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, hg⟩ := actionFailure_eq_some hb; cases hg
  obtain ⟨hx, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, hg⟩ := explainedFailure_eq_some hb; cases hg
  obtain ⟨hf, h⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba; obtain ⟨_, hg⟩ := formulaFailure_eq_some hb; cases hg
  obtain ⟨hn, -⟩ := firstOf_cons_of_ne h fun b hb hba => by
    subst hba
    obtain ⟨u, hu, huf⟩ := exists_of_firstOf_eq_some hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · obtain ⟨_, hg⟩ := pairingFailure_eq_some huf; cases hg
    · obtain ⟨_, hg⟩ := mergeFailure_eq_some huf; cases hg
    · obtain ⟨_, hg⟩ := orderFailure_eq_some huf; cases hg
  obtain ⟨hp, hn⟩ := firstOf_cons_eq_none.mp hn
  obtain ⟨hm, hn⟩ := firstOf_cons_eq_none.mp hn
  obtain ⟨ho, -⟩ := firstOf_cons_eq_none.mp hn
  refine ⟨he, hc, hi, hs, ha, hx, hp, hm, ho, ?_⟩
  simp only [classFailure, layoutFailure, supplyFailure, actionFailure, explainedFailure,
    formulaFailure, pairingFailure, mergeFailure, orderFailure] at hc hl hs ha hx hf hp hm ho
  simp only [SolvedForm.openGoals, eq_nil_of_head?_map_eq_none' hc, eq_nil_of_head?_map_eq_none' hl,
    eq_nil_of_head?_map_eq_none' hs, eq_nil_of_head?_map_eq_none' ha,
    eq_nil_of_head?_map_eq_none' hx, eq_nil_of_head?_map_eq_none' hf,
    eq_nil_of_head?_map_eq_none' hp, eq_nil_of_head?_map_eq_none' hm,
    eq_nil_of_head?_map_eq_none' ho, List.append_nil]

end Tamalean.Metatheory.Refutation.SolvedForm

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The scope -/

/-- **The redundancy criteria of the scope**, of a model `registry` whose search runs with the
data `D`: the built-in criteria (`Builtin.criteria registry heads R F`), normal
construction, normal deduction, pairing on the transparent heads `heads`, both merges, the
commutative criterion, and deconstruction before construction with fresh names, for a registry
that passes their requirements (`R`, `F`), without union elements.  `D` is their data, as
`RedundancyCriteria.checkerData` reads it off them (`CriteriaScope.of_builtin`), with a source
table or not; the fields below are what the statements read of it.  The search
substitutes definitions as soon as it has them (`eagerSubstitution`), as `certify` does by
default: a condition on the tool's configuration, not on a model.  Its forbidden patterns
include those of pairing and of fresh names (`illegalCoerce`, `kdFresh`), with which the search
closes a leaf, so that the solved check does not test them. -/
structure CriteriaScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (heads : List (TransparentHead registry)) (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) : Prop where
  /-- The data's transparent heads are those of the criteria's pairing. -/
  transparent : D.transparent = heads.map fun h => (h.f, h.arity)
  /-- Pairing splits at least one head. -/
  pairing : heads ≠ []
  /-- The merge of two loggings of one `KU`. -/
  kuUnique : D.kuUnique = true
  /-- The merge of two conclusions of one `KD`. -/
  kdUnique : D.kdUnique = true
  /-- Fresh names, in the data. -/
  freshNames : D.freshNames = true
  /-- Deconstruction before construction, in the data. -/
  kdBeforeKu : D.kdBeforeKu = true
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
  takes it away, for measurements.  Without it, a node of a leaf can take a fresh name that
  steps of two classes take under a pattern other than the name (`UnrestatedFresh`), which the
  checker's `freshUnique` does not compare after the definitions under a structural carrier, and
  the proof that the leaf has a move does not apply (`not_unrestatedFresh_of_eager`). -/
  eagerSubstitution : D.eagerSubstitution = true

/-- **The criteria's part of the scope reads no graph source**: it holds of the data with the
model's tables as graph sources, as `certify` runs, where it holds of the criteria's own data. -/
theorem CriteriaScope.withSources {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (h : CriteriaScope registry D heads R F) (S : List (GraphSource Sig)) :
    CriteriaScope registry (D.withGraphSources S) heads R F where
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

/-- **The criteria data include the four built-in criteria, and no union elements**: pairing on
some transparent heads, with its forbidden pattern; both merges; fresh names, with its forbidden
pattern; and deconstruction before construction.  A model can add criteria on top of them (normal
construction, say), but none of union elements (`unions`).  What the statements over any
criteria take of the criteria the search runs with (`AnyCriteriaScope.builtin`); the scope's own
criteria have it (`CriteriaScope.builtinIncluded`). -/
structure BuiltinIncluded (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) : Prop where
  /-- Pairing splits some transparent heads, and its forbidden pattern, a `coerce` of a
  transparent application, is among the data's. -/
  pairing : ∃ heads : List (TransparentHead registry), heads ≠ [] ∧
    (∀ h ∈ heads, (h.f, h.arity) ∈ D.transparent) ∧
    ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns
  /-- The merge of two loggings of one `KU`. -/
  kuUnique : D.kuUnique = true
  /-- The merge of two conclusions of one `KD`. -/
  kdUnique : D.kdUnique = true
  /-- Fresh names, with its forbidden pattern, a `KD` of a term without a fresh name. -/
  freshNames : D.freshNames = true ∧
    ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns
  /-- Deconstruction before construction. -/
  kdBeforeKu : D.kdBeforeKu = true
  /-- No union elements: the criteria's split reads no union. -/
  unions : D.unions = []

/-- **The scope's criteria include the built-in ones, and no union elements.** -/
theorem CriteriaScope.builtinIncluded {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (h : CriteriaScope registry D heads R F) : BuiltinIncluded registry D where
  pairing := ⟨heads, h.pairing, fun x hx => by
    rw [h.transparent]; exact List.mem_map_of_mem hx, h.illegalCoerce⟩
  kuUnique := h.kuUnique
  kdUnique := h.kdUnique
  freshNames := ⟨h.freshNames, h.kdFresh⟩
  kdBeforeKu := h.kdBeforeKu
  unions := h.unions

/-- A check of a forbidden pattern of criteria is one of the criteria extended. -/
theorem mem_patterns_extend_left {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry}
    {S : RedundancyStep registry R.NonRedundant}
    {c : Refutation.Checker.LeafView Sig → Ctx Sig → Bool}
    (h : c ∈ R.patterns.map fun p => p.check) :
    c ∈ (R.extend S).patterns.map fun p => p.check := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩

/-- A check of a forbidden pattern of a step is one of the criteria the step extends. -/
theorem mem_patterns_extend_right {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} {S : RedundancyStep registry R.NonRedundant}
    {c : Refutation.Checker.LeafView Sig → Ctx Sig → Bool}
    (h : c ∈ S.patterns.map fun p => p.check) :
    c ∈ (R.extend S).patterns.map fun p => p.check := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_, List.mem_append_right _ hp, rfl⟩

/-- **The data of the built-in criteria are in the scope**: those of the built-in criteria with normal
deduction, deconstruction before construction and fresh names
(`Builtin.criteria`), with their evidence
(`Builtin.evidence`), which a model of the frontend declares where its rules
pass their requirements, where pairing splits a head.  It asks nothing of a rule beyond those
requirements: the proof that the trace read off a leaf meets the ordering reads of the rules normal
deduction's requirements (`R.deduction`: the registry is split, and a rule that reads `KD` is
`coerce`, a destruction or a deconstruction rule of the theory's symbols), not
deconstruction before construction's check of one rule (`DeconstructionFirst.ruleOkB`), which
Diffie–Hellman's own rules fail (`d_exp_0` reads `KD` of a variable and concludes another `KD`). -/
theorem CriteriaScope.of_builtin {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} (hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) (hh : heads ≠ []) :
    CriteriaScope registry
      (@RedundancyCriteria.checkerData Sig _ registry _
        (Builtin.criteria registry heads R F)
        (Builtin.evidence registry heads hm R F))
      heads R F where
  transparent := rfl
  pairing := hh
  kuUnique := rfl
  kdUnique := rfl
  freshNames := rfl
  kdBeforeKu := rfl
  unions := rfl
  illegalCoerce := by
    rw [RedundancyCriteria.checkerData_patterns]
    dsimp only [Builtin.criteria, Builtin.splitCriteria]
    refine mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_left
      (mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_left
        (mem_patterns_extend_right ?_))))))
    simp [pairingStep, ForbiddenPattern.weaken, Metatheory.illegalCoerce, ForbiddenPattern.ofStepResolved]
  kdFresh := by
    rw [RedundancyCriteria.checkerData_patterns]
    dsimp only [Builtin.criteria, Builtin.splitCriteria]
    refine mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_right ?_))
    simp [DeductionOrder.freshStep, ForbiddenPattern.weaken, Metatheory.kdFresh,
      ForbiddenPattern.ofFactResolved]
  eagerSubstitution := rfl

/-- **No seed of the entry is an atom**: each is a formula of the category `formula`
(`Constraint.cat`), the statement of a proved lemma, which no field of the invariant reads
(`Invariant.readsNoFormula`).  So the cases of the entry, which leave the seeds out of the plan's
leaves (`SourceEntry.unseed`), keep the invariant the leaves keep (`SourceEntry.invariant_unseed`,
`TableScope.invariant`).  An entry without seeds passes the test. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.seedsNoAtomB
    (e : SourceEntry Sig) : Bool :=
  e.seeds.all fun φ => (Constraint.formula φ).cat == .formula

/-- **An entry of a source table of the scope**: no seed of it is an atom
(`SourceEntry.seedsNoAtomB`), and the context its plan starts from, its seeds in front of its goal
(`SourceEntry.start`), is as the scope asks a seed to be, with no constraint but formulas, sort
conditions and normal-form conditions (`Ctx.formulasSortsAndNormalB`; `SourceEntry.scopeB` asks
the conditions to be as the checker writes them, `Constraint.normalShapedB`), no destructor, its
universals decided, no public name with a prime and every application at its arity (`SeedScope`);
and the data of its plan's reductions
apply no destructor, have no name with a prime and have every application at its arity
(`LeafPlan.dataPasses`, each test on its own), so that the completeness statements are about its
leaves (`checkLeafPlan_reached`).  An entry without seeds starts from its goal.  Each case of the
entry also contains a node at the slot of the goal (`SourceEntry.recordsGoalStepB`), as each case
of a precomputed source of Tamarin does.  So a case of the table at an action goal adds the step
that the goal lacks (`SourceEntry.recordsGoalStep`, `accept_solveAction_table`).  The test is
decided once per entry.  An entry refined by a sources lemma (`source_table with [thm]`) starts
from the lemma seeded in front of its goal, as Tamarin refines its precomputed sources by the
model's sources lemmas: such an entry is in the scope where it passes the test, and its seeds are
certified where the table's entries are (`SourcesCertified`). -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.inScopeB (e : SourceEntry Sig) : Bool :=
  e.seedsNoAtomB && e.start.formulasSortsAndNormalB && e.start.constructorOnlyB &&
    e.start.guardedUniversalsB && e.plan.dataPasses .noDestructor && e.recordsGoalStepB &&
    e.start.unprimedNamesB && e.plan.dataPasses (.concrete GTerm.unprimed) && e.start.wellFormedB &&
    e.plan.dataPasses .wellFormed

/-- **For an entry without seeds, the test is the one on its goal** that the scope asked before it
admitted seeds: its start is its goal, and it has no seed to be an atom.  So the scope admits every
entry without seeds that it admitted then. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.inScopeB_of_seeds_nil
    {e : SourceEntry Sig} (h : e.seeds = []) :
    e.inScopeB = (e.goal.formulasSortsAndNormalB && e.goal.constructorOnlyB &&
      e.goal.guardedUniversalsB && e.plan.dataPasses .noDestructor && e.recordsGoalStepB &&
      e.goal.unprimedNamesB && e.plan.dataPasses (.concrete GTerm.unprimed) &&
      e.goal.wellFormedB && e.plan.dataPasses .wellFormed) := by
  unfold SourceEntry.inScopeB SourceEntry.seedsNoAtomB SourceEntry.start
  rw [h]
  rfl

/-- **The seeds of an entry hold on the valid traces `NR` keeps**, under every valuation: the last
part of the entry's certificate (`SourceEntry.CheckedOn.seedsHold`), which `source_table` proves
by the theorem of each seeded lemma (`ReusableLemma.seeded_holds`, `ReusableLemma.seeded_holdsOn`).
An entry without seeds has it at once. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.SeedsHoldOn
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop) (e : SourceEntry Sig) : Prop :=
  ∀ φ ∈ e.seeds, ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation), φ.evalT registry.theory dt tv iv

/-- The seeds of a certified entry hold on the traces its certificate is over. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.CheckedOn.seedsHoldOn
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig}
    {NR : GDetailedTrace Sig → Prop} {e : SourceEntry Sig} (h : e.CheckedOn registry D NR) :
    e.SeedsHoldOn registry NR :=
  h.seedsHold

/-- **The seeds of every entry of a table hold on the valid traces `NR` keeps**
(`SourceEntry.SeedsHoldOn`): what the statements ask of a table of the scope beside its plan
checks, over the traces the criteria keep (`SourcesCertified.ofTable`).  The table's certificate
gives it (`SeedsCertified.ofChecked`, from `source_table`'s `T.checked`), and a table without
seeds has it at once (`SeedsCertified.unseeded`). -/
def SeedsCertified (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.SeedsHoldOn registry NR

/-- **The seeds of a table of certified entries hold** on the traces their certificates are
over. -/
theorem SeedsCertified.ofChecked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {NR : GDetailedTrace Sig → Prop} {table : List (SourceEntry Sig)}
    (h : ∀ e ∈ table, e.CheckedOn registry D NR) : SeedsCertified registry NR table :=
  fun e he => (h e he).seedsHoldOn

/-- **A table without seeds needs no proof of them**, over any traces. -/
theorem SeedsCertified.unseeded {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR : GDetailedTrace Sig → Prop}
    {table : List (SourceEntry Sig)} (h : table.all (·.seeds.isEmpty) = true) :
    SeedsCertified registry NR table :=
  fun e he φ hφ => by
    rw [List.isEmpty_iff.mp (List.all_eq_true.mp h e he)] at hφ
    nomatch hφ

/-- **The goal of an entry keeps every constraint of its start but the seeds**, which are formulas
that are no atoms where no seed is one (`SourceEntry.seedsNoAtomB`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.keepsButFormulas_start
    {e : SourceEntry Sig} (h : e.seedsNoAtomB = true) : KeepsButFormulas e.start e.goal := by
  intro d hd hk
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    rw [keptInCase_eq_false_of_cat (beq_iff_eq.mp (List.all_eq_true.mp h φ hφ))] at hk
    cases hk
  · exact hd

/-- **What a case of an entry with seeds keeps of its leaf keeps every constraint of the leaf but
the formulas other than atoms and the negated atoms** (`SourceEntry.unseed`): the seeds it leaves
out too are formulas that are no atoms where no seed is one (`SourceEntry.seedsNoAtomB`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.keepsButFormulas_kept
    {e : SourceEntry Sig} (h : e.seedsNoAtomB = true) (leaf : Ctx Sig) :
    KeepsButFormulas leaf
      (leaf.filter fun c => c.keptInCase && !(e.seeds.map Constraint.formula).contains c) := by
  intro d hd hk
  have hno : (e.seeds.map Constraint.formula).contains d = false := by
    cases hc : (e.seeds.map Constraint.formula).contains d
    · rfl
    · exfalso
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      rw [keptInCase_eq_false_of_cat (beq_iff_eq.mp (List.all_eq_true.mp h φ hφ))] at hk
      cases hk
  exact List.mem_filter.mpr ⟨hd, by rw [hk, hno]; rfl⟩

/-- **A case of an entry keeps the invariant where its leaf does**, where no seed of the entry is
an atom (`SourceEntry.seedsNoAtomB`).  Without seeds the case is the leaf.  With seeds it keeps of
the leaf every constraint but the formulas other than atoms and the negated atoms, which no field
of the invariant reads (`Invariant.of_keepsButFormulas`); in front, it has the atoms of the
existentials and the conjunctions the leaf has not opened, which pass the shape tests as the
leaf's formulas do and are of categories no other field constrains (`leafAtoms_passes`,
`Invariant.append_atoms`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.invariant_unseed
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {e : SourceEntry Sig} (hs : e.seedsNoAtomB = true)
    {leaf : Ctx Sig} (h : Invariant registry leaf) : Invariant registry (e.unseed leaf) := by
  unfold SourceEntry.unseed
  split
  · exact h
  · exact Invariant.append_atoms (fun d hd => leafAtoms_passes _ _ leaf _ h.shape d hd)
      (h.of_keepsButFormulas (fun _ hc => (List.mem_filter.mp hc).1)
        (SourceEntry.keepsButFormulas_kept hs leaf))

/-- **The source table's part of the scope**, of a table computed with the criteria data `D`:
each entry is a checked plan, the kernel's verdict on its plan from its start, its seeds in front
of its goal (`checkLeafPlan`, the first part of the entry's certificate,
`SourceEntry.CheckedOn.checks`, which `source_table` emits), with `D`, data without graph sources
(as a table is computed: with its criteria's own data, `RedundancyCriteria.checkerData`), under
the checks themselves as the registry's evidence (`RegistryEvidence.ofChecks`), where every rule
concluding a `KU` logs it; no entry has a leaf closed in Lean's context (`SourceEntry.closed`), so
that its certificate is its plan check and the proofs of its seeds (`TableScope.checkedOn`); each
entry is in the scope (`SourceEntry.inScopeB`); every binder of each entry's start occurs in
its body (`Ctx.bindersOccurB`); and each entry's start says only of applications whose arguments
have normal-form instances under normal values that they are irreducible
(`Constraint.normalShapedB`), as the goal at an exponentiation does.  So an entry's leaves are
contexts the checker reaches from its start (`TableScope.reached`), and the invariant holds there
and at its cases, which leave the seeds out, with seeds every formula but the atoms that are not
negated, and are what a use renames into a using context (`TableScope.invariant`).  Each case
of an entry at an action goal adds a step at the slot of the goal
(`TableScope.recordsGoalStepB`).  A case leaves out the goal's constraints, which the using
context has: its formulas, and its sort conditions as they are (`Constraint.foundIn`), so a node's
side condition that is the goal's stays recorded (`termCondition_mem_caseAt`); the goal of a fresh
name's entry, `KU(?0)` with `isFresh ?0`, is in the scope, and so is that of an exponentiation,
`KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))`.  That the seeds hold is asked where the
table's entries are certified, over the traces the criteria keep (`SourcesCertified`), which this
part does not know.  The empty table is in it. -/
structure TableScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (table : List (SourceEntry Sig)) : Prop where
  /-- Each entry's leaves are the plan checker's on its plan from its start, with the criteria data
  `D`, without graph sources, and with the checks as the registry's evidence, where
  every rule concluding a `KU` logs it, as in the model (`ModelScope.kuLogged`), so that the
  checker logged the `KU` premises of the leaves' nodes (`Invariant.kuPremisesLogged`). -/
  checked : ∀ e ∈ table, registry.kuLoggedB = true ∧ D.graphSources = [] ∧
    checkLeafPlan registry D e.start e.plan = some e.leafCtxs
  /-- No entry has a leaf closed in Lean's context (`SourceEntry.closed`), which only a test of a
  theory with a table of variants or a group gives (`source_table`). -/
  closed : ∀ e ∈ table, e.closed = []
  /-- Each entry is in the scope (`SourceEntry.inScopeB`). -/
  entries : ∀ e ∈ table, e.inScopeB = true
  /-- Each entry's start has the existentials and universals the witness evaluator decides, as
  the scope asks of a seed (`Ctx.guardedExistentialsB`, `Ctx.decidedUniversalsB`). -/
  decided : ∀ e ∈ table, e.start.guardedExistentialsB registry.theory = true ∧
    e.start.decidedUniversalsB registry.theory = true
  /-- Each entry's start binds the binders of its universals at argument-wise positions of their
  guards, as the scope asks of a seed (`Ctx.guardsArgwiseB`): a case of the entry adds the goal's
  formulas to the context that uses it. -/
  guardsArgwise : ∀ e ∈ table, e.start.guardsArgwiseB registry.theory = true
  /-- Every binder of each entry's start occurs in its body (`Ctx.bindersOccurB`), as a seed's
  does. -/
  binders : ∀ e ∈ table, e.start.bindersOccurB = true
  /-- Each entry's start says only of an application whose arguments have normal-form instances
  under normal values that it is irreducible, over a carrier with a table of variants or a group
  (`Constraint.normalShapedB`), as the checker writes such a condition: `KU(exp(?0, ?1))` with
  `irreducible (exp(?0, ?1))`.  A start without normal-form conditions has it. -/
  normalConditions : ∀ e ∈ table, e.start.all (·.normalShapedB registry.theory) = true

/-- **Where the tables of variants have their laws, a realization of a context the checker
reaches realizes the seed**, last positions aside (`Reached.holds_seed_withoutLast`), over every
carrier, whatever the data's graph sources. -/
theorem TableLaws.seedRealizedOnReached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TableLaws registry) : SeedRealizedOnReached registry :=
  fun E _ _ _ h _ _ _ _ hall => @Reached.holds_seed_withoutLast Sig _ registry _ E _ _ _
    ht h _ _ _ _ hall

/-- **Where the tables of variants have their laws, every context the checker reaches from a seed
without records keeps the invariant of the records** (`Reached.holds_solvedInv`), over every carrier. -/
theorem TableLaws.solvedOnReached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TableLaws registry) : SolvedOnReached registry :=
  fun E _ _ _ hseed h => @Reached.holds_solvedInv Sig _ registry _ E _ _ _ ht hseed h

section TableScope

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {table : List (SourceEntry Sig)}

/-- No seed of an entry of a table of the scope is an atom. -/
theorem TableScope.seedsNoAtomB (ht : TableScope registry D table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.seedsNoAtomB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.1.1.1

theorem TableScope.start_formulasSortsAndNormalB (ht : TableScope registry D table)
    {e : SourceEntry Sig} (he : e ∈ table) : e.start.formulasSortsAndNormalB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.1.1.2

theorem TableScope.start_constructorOnlyB (ht : TableScope registry D table)
    {e : SourceEntry Sig} (he : e ∈ table) : e.start.constructorOnlyB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.1.2

theorem TableScope.start_guardedUniversalsB (ht : TableScope registry D table)
    {e : SourceEntry Sig} (he : e ∈ table) : e.start.guardedUniversalsB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.1.2

/-- Every case of an entry of a table of the scope contains a node at the slot of the goal. -/
theorem TableScope.recordsGoalStepB (ht : TableScope registry D table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.recordsGoalStepB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.1.2

theorem TableScope.start_unprimedNamesB (ht : TableScope registry D table)
    {e : SourceEntry Sig} (he : e ∈ table) : e.start.unprimedNamesB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.1.1.2

theorem TableScope.start_wellFormedB (ht : TableScope registry D table) {e : SourceEntry Sig}
    (he : e ∈ table) : e.start.wellFormedB = true := by
  have := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at this
  exact this.1.2

/-- The goal of an entry of a table of the scope has no constraint but formulas, sort conditions
and normal-form conditions: it is a part of the entry's start. -/
theorem TableScope.goal_formulasSortsAndNormalB (ht : TableScope registry D table)
    {e : SourceEntry Sig} (he : e ∈ table) : e.goal.formulasSortsAndNormalB = true := by
  have h := ht.start_formulasSortsAndNormalB he
  simp only [Ctx.formulasSortsAndNormalB, SourceEntry.start, List.all_append,
    Bool.and_eq_true] at h
  exact h.2

/-- **The leaves of an entry of a table of the scope are contexts the checker reaches from the
entry's start**, with the table's criteria data, without graph sources, and the checks as the
registry's evidence: the plan checker returns them for the entry's plan (`TableScope.checked`),
whose data pass the shape tests of the scope (`checkLeafPlan_reached`). -/
theorem TableScope.reached (ht : TableScope registry D table)
    {e : SourceEntry Sig} (he : e ∈ table) {leaf : Ctx Sig} (hl : leaf ∈ e.leafCtxs) :
    ∃ (E : RegistryEvidence registry) (D : CriteriaData Sig),
      E.kuLogged = true ∧ D.graphSources = [] ∧ @Reached Sig _ registry _ E D e.start leaf := by
  obtain ⟨hku, hS, hchk⟩ := ht.checked e he
  have hin := ht.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at hin
  exact ⟨_, D, hku, hS, checkLeafPlan_reached
    (LeafPlan.dataPasses_scope hin.1.1.1.1.1.2 hin.1.1.2 hin.2) hchk leaf hl⟩

/-- **The start of an entry of a table of the scope keeps the invariant**, by the scope's checks
(`Invariant.of_checks`). -/
theorem TableScope.startInvariant (ht : TableScope registry D table) {e : SourceEntry Sig}
    (he : e ∈ table) : Invariant registry e.start :=
  Invariant.of_checks
    (withoutGraphB_of_formulasSortsAndNormalB (ht.start_formulasSortsAndNormalB he))
    (ht.normalConditions e he) (ht.start_constructorOnlyB he)
    (ht.start_wellFormedB he) (ht.start_unprimedNamesB he) (ht.start_guardedUniversalsB he)
    (ht.decided e he).1 (ht.decided e he).2 (ht.guardsArgwise e he) (ht.binders e he)

/-- **The goal of an entry of a table of the scope keeps the invariant**: its start does, and the
goal is the start without the seeds, which are formulas that are no atoms
(`Invariant.of_keepsButFormulas`). -/
theorem TableScope.goalInvariant (ht : TableScope registry D table) {e : SourceEntry Sig}
    (he : e ∈ table) : Invariant registry e.goal :=
  (ht.startInvariant he).of_keepsButFormulas (fun _ hc => List.mem_append_right _ hc)
    (SourceEntry.keepsButFormulas_start (ht.seedsNoAtomB he))

/-- **Every case of a table of the scope keeps the invariant**: a case is a leaf without the
seeds (`SourceEntry.unseed`); the leaf is a context the checker reaches from its entry's start,
without graph sources (`TableScope.reached`), and the start keeps the invariant by the scope's
checks (`TableScope.startInvariant`), so the certificate's conclusion on reached contexts gives it
at the leaf (`InvariantOnReached`, `TableLaws.invariantOnReached`); and the case keeps it where the
leaf does (`SourceEntry.invariant_unseed`). -/
theorem TableScope.invariant (ht : TableScope registry D table)
    (hinv : InvariantOnReached registry)
    (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) :
    ∀ e ∈ table, ∀ leaf ∈ e.cases, Invariant registry leaf := fun e he leaf hl => by
  obtain ⟨raw, hraw, rfl⟩ := SourceEntry.exists_leafCtxs_of_mem_cases hl
  obtain ⟨E, D, hku, hS, hr⟩ := ht.reached he hraw
  exact SourceEntry.invariant_unseed (ht.seedsNoAtomB he)
    (hinv E hrules ha hsv hku (fun g hg => by rw [hS] at hg; nomatch hg) (ht.startInvariant he) hr)

/-- **The entries of a source table of the scope bring conditions at heads where the law holds,
or at their goal's heads**, as action sources or premise sources, over a carrier whose tables have
their laws and the law at the heads of their normal-form patterns: each entry's plan check from
its start, without graph sources (`TableScope.checked`), whose data pass the shape tests
(`SourceEntry.inScopeB`), from a start whose normal-form conditions are as the checker writes them
(`TableScope.normalConditions`), so `SourceEntry.headsKept_of_checks`. -/
theorem TableScope.headsKept (hts : TableScope registry D table) (ht : TableLaws registry)
    (hT : registry.theory.TableHeadsKept) {e : SourceEntry Sig} (he : e ∈ table)
    (premise : Option Nat) :
    (e.toGraphSource premise).HeadsKept registry.theory := by
  obtain ⟨-, hS, hchk⟩ := hts.checked e he
  have hin := hts.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at hin
  exact SourceEntry.headsKept_of_checks ht hT (fun g hg => by rw [hS] at hg; nomatch hg) hchk
    (LeafPlan.dataPasses_scope hin.1.1.1.1.1.2 hin.1.1.2 hin.2)
    (List.all_eq_true.mp (hts.normalConditions e he)) premise

/-- **An entry of a table of the scope brings no normal-form condition of its own**, as a graph
source (`GraphSource.BringsHead`), from its certificate: its cases' conditions are at heads a split
by variants writes or at its goal's (`SourceEntry.not_bringsHead_of_checks`). -/
theorem TableScope.not_bringsHead (hts : TableScope registry D table) (ht : TableLaws registry)
    {e : SourceEntry Sig} (he : e ∈ table) (premise : Option Nat) (k : Bool × Sig.FunSym) :
    ¬ (e.toGraphSource premise).BringsHead registry.theory k := by
  obtain ⟨-, hS, hchk⟩ := hts.checked e he
  have hin := hts.entries e he
  simp only [SourceEntry.inScopeB, Bool.and_eq_true] at hin
  exact SourceEntry.not_bringsHead_of_checks ht hS hchk
    (LeafPlan.dataPasses_scope hin.1.1.1.1.1.2 hin.1.1.2 hin.2)
    (List.all_eq_true.mp (hts.normalConditions e he)) premise k

/-- **The cases of an entry of a table of the scope keep the invariant**, as a graph source
(`GraphSource.KeepsInvariant`): its goal has no constraint but formulas and sort conditions, each
case has a node at the goal's slot (`SourceEntry.recordsGoalStep`), each case keeps the
invariant (`TableScope.invariant`), and so does with the goal behind it, which keeps it too
(`TableScope.goalInvariant`), and each case brings its normal-form conditions at heads where the
law holds, or at the goal's heads, by the entry's certificate (`TableScope.headsKept`). -/
theorem TableScope.keepsInvariant (ht : TableScope registry D table)
    (hinv : InvariantOnReached registry)
    (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) {e : SourceEntry Sig} (he : e ∈ table) :
    e.toGraphSource.KeepsInvariant registry where
  toRecordsGoalStep :=
    SourceEntry.recordsGoalStep (ht.goal_formulasSortsAndNormalB he) (ht.recordsGoalStepB he)
  keeps u ctx cs hcs leaf hl := by
    simp only [SourceEntry.toGraphSource] at hcs
    split at hcs
    · cases hcs
      exact (ht.invariant hinv hrules ha hsv e he leaf hl).append (ht.goalInvariant he)
    · cases hcs
  headsKept htl hT := ht.headsKept htl hT he none

/-- The empty table is in the scope. -/
theorem TableScope.nil : TableScope registry D [] :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
    fun _ h => (nomatch h)⟩

/-- **An entry is in the scope, as one test** over the carrier `T`: `SourceEntry.inScopeB`, the
start's existentials and universals decided as the witness evaluator reads them, every binder of
the start occurring in its body, and the start's normal-form conditions as the checker writes them
(`Constraint.normalShapedB`).  What `source_table` asks the kernel of every entry it emits:
the table keeps an entry that fails, marked, and a completeness statement about the model takes
the table of the entries that pass (`TableScope.of_scopeB`), with which the search solves the
others' goals by the rules. -/
@[expose] def _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.scopeB (T : GTheory Sig)
    (e : SourceEntry Sig) : Bool :=
  e.inScopeB && e.start.guardedExistentialsB T && e.start.decidedUniversalsB T &&
    e.start.guardsArgwiseB T && e.start.bindersOccurB && e.start.all (·.normalShapedB T)

/-- **The test only widens the scope**: on an entry whose start has no constraint but formulas
and sort conditions, the test is the one the scope asked before it admitted goals with normal-form
conditions, of a start of formulas and sort conditions only.  So every entry that passed it before
passes it. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.scopeB_of_formulasAndSortsB
    (T : GTheory Sig) {e : SourceEntry Sig} (h : e.start.formulasAndSortsB = true) :
    e.scopeB T = (e.seedsNoAtomB && e.start.formulasAndSortsB && e.start.constructorOnlyB &&
      e.start.guardedUniversalsB && e.plan.dataPasses .noDestructor && e.recordsGoalStepB &&
      e.start.unprimedNamesB && e.plan.dataPasses (.concrete GTerm.unprimed) &&
      e.start.wellFormedB && e.plan.dataPasses .wellFormed && e.start.guardedExistentialsB T &&
      e.start.decidedUniversalsB T && e.start.guardsArgwiseB T && e.start.bindersOccurB) := by
  have hn := formulasSortsAndNormalB_of_formulasAndSortsB h
  have hs := normalShapedB_of_formulasSortsAndLastB T (formulasSortsAndLastB_of_formulasAndSortsB h)
  simp only [SourceEntry.scopeB, SourceEntry.inScopeB, hn, h, hs, Bool.and_true]

/-- **A table of checked entries that pass the test is in the scope** (`SourceEntry.scopeB`):
each entry's leaves are the plan checker's from its start (`SourceEntry.start`, the first part of
its certificate, `SourceEntry.CheckedOn.checks`) with data `D` without graph sources, as
`source_table` computes and certifies them with the model's criteria and evidence, where the
model's evidence is the checks' own record (`RegistryEvidence.eq_ofChecks`, as every model's the
frontend builds is: `RegistryEvidence.ofSplit_eq_ofChecks`) and every rule concluding a `KU` logs
it (`RegistryFacts.kuLogged`); and no entry has a leaf closed in Lean's context. -/
theorem TableScope.of_scopeB {E : RegistryEvidence registry}
    (hE : E = RegistryEvidence.ofChecks registry) (hS : D.graphSources = [])
    (hc : ∀ e ∈ table, @checkLeafPlan Sig _ registry _ E D e.start e.plan = some e.leafCtxs)
    (hku : registry.kuLoggedB = true) (hs : table.all (·.scopeB registry.theory) = true)
    (hcl : table.all (·.closed.isEmpty) = true) :
    TableScope registry D table where
  checked e he := by
    subst hE
    exact ⟨hku, hS, hc e he⟩
  closed e he := List.isEmpty_iff.mp (List.all_eq_true.mp hcl e he)
  entries e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact this.1.1.1.1.1
  decided e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact ⟨this.1.1.1.1.2, this.1.1.1.2⟩
  guardsArgwise e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact this.1.1.2
  binders e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact this.1.2
  normalConditions e he := by
    have := List.all_eq_true.mp hs e he
    simp only [SourceEntry.scopeB, Bool.and_eq_true] at this
    exact this.2

/-- **An entry of a table of the scope is certified** (`SourceEntry.CheckedOn`), with the data the
table is checked with, over the traces `NR` keeps where its seeds hold on them
(`SourceEntry.SeedsHoldOn`): its plan check is the scope's, from its start, and it has no leaf
closed in Lean's context.  An entry without seeds is so over any traces. -/
theorem TableScope.checkedOn (ht : TableScope registry D table) (NR : GDetailedTrace Sig → Prop)
    {e : SourceEntry Sig} (he : e ∈ table) (hs : e.SeedsHoldOn registry NR) :
    e.CheckedOn registry D NR where
  checks := (ht.checked e he).2.2
  closed l hl := by
    rw [ht.closed e he] at hl
    nomatch hl
  seedsHold := hs

end TableScope

/-- **The graph sources of the scope**, of data `D` beside a source table `table`: every graph
source of `D` is an entry of the table, as a graph source (`SourceEntry.toGraphSource`), or a
source the scope admits (`GraphSource.InScope`): an action source whose cases keep the invariant
with its goal behind them (`GraphSource.KeepsInvariant`), or a premise source, Tamarin's source of
a protocol fact, whose cases keep it with its goal's body behind them
(`GraphSource.PremiseKeepsInvariant`); either brings the normal-form conditions of its cases at
heads where the carrier keeps a normal application under renaming (`GraphSource.HeadsKept`), an
obligation the scope asks of every source it admits.  The table's entries keep the invariant and
bring their conditions at such heads because their leaves are contexts the checker reaches
(`TableScope.keepsInvariant`), and so do the entries of a table of premise goals of the scope
(`PremiseTableScope.premiseKeepsInvariant`), so that every graph source of the scope is one it
admits (`ModelScope.inScope`).  What a source must be to be
sound, its certificate, is asked by the statement about a `.spthy` lemma, which knows the criteria
(`LemmaScope.sourcesCertified`).  Data whose graph sources are the table's entries are in it
(`GraphScope.ofTable`), and so are data whose graph sources are those and the entries of a table
of premise goals of the scope (`GraphScope.ofTables`), as the frontend registers a model's tables,
and data without graph sources. -/
structure GraphScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (table : List (SourceEntry Sig)) : Prop where
  /-- Every graph source is an entry of the table, or a source the scope admits. -/
  sources : ∀ g ∈ D.graphSources, (∃ e ∈ table, g = e.toGraphSource) ∨ g.InScope registry

/-- **Data whose graph sources are a table's entries are in the scope with the table**, as the
frontend registers a model's tables (`SourceEntry.graphSources`). -/
theorem GraphScope.ofTable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {table : List (SourceEntry Sig)} (h : D.graphSources = SourceEntry.graphSources table) :
    GraphScope registry D table where
  sources g hg := by
    rw [h] at hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact .inl ⟨e, he, rfl⟩

/-- **Data whose graph sources are a table's entries and the entries of a table of premise goals
of the scope are in the scope with the table**, as the frontend registers a model's tables
(`SourceEntry.graphSources`, `SourceEntry.graphSourcesWithPremises`),
on a registry with the hypotheses of `Reached.invariantOn`, where every context the checker
reaches keeps the invariant (`InvariantOnReached`, the carrier's certificate): each premise entry
keeps it (`PremiseTableScope.premiseKeepsInvariant`). -/
theorem GraphScope.ofTables {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D D' : CriteriaData Sig}
    {table premises : List (SourceEntry Sig)}
    (h : D.graphSources =
      SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premises)
    (hp : PremiseTableScope registry D' premises) (hinv : InvariantOnReached registry)
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) :
    GraphScope registry D table where
  sources g hg := by
    rw [h] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact .inl ⟨e, he, rfl⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact .inr (.inr (hp.premiseKeepsInvariant hinv hrules ha hsv he))

/-- **The graph sources are certified over the traces `NR` keeps, beside a source table**: every
graph source of `D` is an entry of the table whose seeds hold on those traces
(`SourceEntry.SeedsHoldOn`), which with its plan check certifies it where the table is of the
scope (`TableScope.checkedOn`), or is certified over those traces itself
(`GraphSource.ExtendsOn`), as `certify` reads a model's sources for its criteria
(`CertifiedGraphSourcesOn`).  Data whose graph sources are the table's entries are so, with the
proofs of the entries' seeds (`SourcesCertified.ofTable`, `SeedsCertified`): the table's
certificate has them (`source_table`'s `T.checked`, `SeedsCertified.ofChecked`), and a table
without seeds needs none (`SeedsCertified.unseeded`). -/
structure SourcesCertified (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (table : List (SourceEntry Sig)) (NR : GDetailedTrace Sig → Prop) : Prop where
  /-- Every graph source is an entry of the table whose seeds hold on the traces `NR` keeps, or
  certified over those traces itself. -/
  sources : ∀ g ∈ D.graphSources,
    (∃ e ∈ table, g = e.toGraphSource ∧ e.SeedsHoldOn registry NR) ∨ g.ExtendsOn registry NR

/-- Replacing the graph sources twice is replacing them once. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.CriteriaData.withGraphSources_twice
    (D : CriteriaData Sig) (G G' : List (GraphSource Sig)) :
    (D.withGraphSources G).withGraphSources G' = D.withGraphSources G' := rfl

/-- The criteria's own data have no graph source. -/
theorem _root_.Tamalean.Metatheory.RedundancyCriteria.checkerData_withGraphSources_nil
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] :
    R.checkerData.withGraphSources [] = R.checkerData := rfl

/-- **Data whose graph sources are a table's entries are certified beside the table**, where the
entries' seeds hold on the traces `NR` keeps. -/
theorem SourcesCertified.ofTable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {table : List (SourceEntry Sig)} {NR : GDetailedTrace Sig → Prop}
    (h : D.graphSources = SourceEntry.graphSources table)
    (hs : SeedsCertified registry NR table) : SourcesCertified registry D table NR where
  sources g hg := by
    rw [h] at hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact .inl ⟨e, he, rfl, hs e he⟩

/-- **Data whose graph sources are a table's entries and the entries of a table of premise goals
are certified beside the table**, as the frontend registers a model's tables
(`SourceEntry.graphSources`, `SourceEntry.graphSourcesWithPremises`), where the entries' seeds hold
on the traces `NR` keeps and the premise entries are certified over them
(`SourceEntry.graphSourcesWithPremisesExtendOn`). -/
theorem SourcesCertified.ofTables {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {table premises : List (SourceEntry Sig)} {NR : GDetailedTrace Sig → Prop}
    (h : D.graphSources =
      SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premises)
    (hs : SeedsCertified registry NR table)
    (hp : ∀ g ∈ SourceEntry.graphSourcesWithPremises premises, g.ExtendsOn registry NR) :
    SourcesCertified registry D table NR where
  sources g hg := by
    rw [h] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact .inl ⟨e, he, rfl, hs e he⟩
    · exact .inr (hp g hg)

/-- The fact is no `Fr` of an application: an `Fr` that takes a name or a variable, or another
fact. -/
@[expose] def _root_.Tamalean.Spec.GFactPattern.frTakesAtom : GFactPattern Sig → Bool
  | .Fr (.func _ _) => false
  | _ => true

/-- **Every `Fr` premise of a rule of the registry takes a name or a variable**, over a carrier
whose constructors have equations (`GFactPattern.frTakesAtom`).  Tamarin's wellformedness check
asks a fresh or a message variable (`freshFactArguments`, `Theory/Tools/Wellformedness.hs`); the
proofs need less, a term every carrier reads as it stands, and over a carrier whose constructors
have no equations nothing. -/
@[expose] def _root_.Tamalean.Engine.GRuleRegistry.frTakesAtomB (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    Bool :=
  registry.theory.constructorStructural ||
    registry.rules.all fun lr => lr.rule.premises.all GFactPattern.frTakesAtom

/-- **The model's part of the scope**: the registry `registry`, with the data `D` its search runs
with, whatever criteria they are the data of (those are `CriteriaScope`,
which `Scope` adds).  The fields about the registry's rules (`rules`, `sides`, `attacker`,
`inFromSend`, `frFromFresh`, `nameRules`, `kuLogged`, `kuConcluded`, `frOnlyFromFr`,
`actionsAlone`) hold of every registry the frontend builds, proved once for all of them from its
shape and its rules' validity (`RegistryFacts.ofSplit`, emitted as `<registry>_facts`); the others
are decided once per model.  Its attacker is Tamarin's intruder:
the rules the checker builds nodes of, those that derive a name, and the construction rules,
each logging and concluding the `KU` it derives (`attacker`, `inFromSend`, `frFromFresh`,
`nameRules`, `kuLogged`, `kuConcluded`, `frOnlyFromFr`).  It asks nothing of the rules that
conclude `KD`: the merges and the ordering moves read the conclusions of every node off its rule
instance, and where the registry's evidence does not say that only `irecv` and the deconstruction
rules conclude `KD` (`RegistryEvidence.kdFromOutputs`), `solvePremise` on a `KD` premise has a case
per rule that concludes it, as on any premise.  So a registry with a rule such as
`[KU x] --> [KD x]` is in it (`Test/Checker/Chains.lean`).

It asks nothing of the carrier: what the proofs read of it is the carrier's certificate
(`CarrierCertificate`), which the statements take beside the scope.  A structural carrier without
a table of variants or a group, argument-wise at every constructor, has it from the proofs
(`CarrierCertificate.of_structural`); every other carrier, Diffie–Hellman's with a model's
equations on top among them, has it modulo the fields marked as gaps (`CarrierGaps`). -/
structure ModelScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) : Prop where
  /-- No rule applies a destructor, in its facts and actions (`GRuleRegistry.constructorOnlyB`)
  and in its side conditions (`GRuleRegistry.sidesConstructorOnlyB`), which a node records as
  sort conditions. -/
  rules : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true
  /-- Every side condition of a rule is a sort condition on a variable
  (`GRuleRegistry.sidesOnVariablesB`), as Tamarin writes them, and as the validity of every
  protocol rule asks (`GProtocolRule.sidesOnVariables`). -/
  sides : registry.sidesOnVariablesB = true
  /-- The registry has the attacker's rules the checker builds nodes of, and the construction rule
  of every constructor (`GRuleRegistry.attackerRulesB`). -/
  attacker : registry.attackerRulesB = true
  /-- Only `isend` concludes `In`. -/
  inFromSend : registry.inOnlyFromSendB = true
  /-- Only `fr` concludes `Fr` or logs `Fresh`. -/
  frFromFresh : registry.frFromFreshB = true
  /-- **The attacker derives every name**: the registry has `pub`, `[] --[KU $x]-> [KU $x]`, and
  `gen_fresh`, `[Fr(~x)] --[KU ~x]-> [KU ~x]` (`GRuleRegistry.nameRulesB`), as Tamarin's intruder
  and every registry the frontend builds (`defaultAttackerRules`).  The check reads the `KU` of a
  public name, and of a variable no step takes, as settled whatever the rules (`kuStanding`), and
  the trace read off a leaf derives it by these rules (`kuStep`).  A registry without `pub` is
  outside: the check accepts a leaf where the attacker knows `'c'`, which no rule of it derives
  (`Test/Search/ReadOffGaps.lean`). -/
  nameRules : registry.nameRulesB = true
  /-- **Every rule that concludes `KU p` logs `KU p`** (`GRuleRegistry.kuLoggedB`), as each of
  Tamarin's intruder rules does.  The search's evidence then logs every `KU` premise of a node
  before the node (`exploitAt`, `Invariant.kuPremisesLogged`), as Tamarin always does.  A registry
  with an attacker rule `[] --[]-> [KU('z')]` is outside: the search logs no `KU` premise there,
  and leaves a leaf whose trace does not replay without a move
  (`Test/Search/ReadOffGaps.lean`). -/
  kuLogged : registry.kuLoggedB = true
  /-- **Every rule that logs `KU p` concludes `KU p`** (`GRuleRegistry.kuConcludedB`), as each of
  Tamarin's intruder rules does: the step at the slot where a node's `KU` premise is logged has
  the `KU` in the state after it. -/
  kuConcluded : registry.kuConcludedB = true
  /-- **Every rule that concludes an `Fr` is `fr` itself** (`GRuleRegistry.frOnlyFromFrB`), as in
  Tamarin, where a fresh name comes from its built-in rule only: the fresh names the solved check
  compares, those that steps of `fr` generate (`freshGoals`), are every name a step generates. -/
  frOnlyFromFr : registry.frOnlyFromFrB = true
  /-- **The model's graph sources are its source table's entries and sources whose cases keep
  the invariant** (`GraphScope`): the entries of a table of the scope, plans checked with the same
  data without the graph sources (the criteria's own data, as `source_table` computes the table),
  whose leaves keep the invariant and each of whose cases records a step at the goal's slot
  (`TableScope`), as the frontend registers a model's tables (`SourceEntry.graphSources`); and
  sources the scope admits (`GraphSource.InScope`): action sources whose cases keep the invariant
  (`GraphSource.KeepsInvariant`), such as the exposure analysis
  (`Exposure.graphSource_keepsInvariant`), and premise sources whose cases keep
  it with their goal's body behind them (`GraphSource.PremiseKeepsInvariant`), such as the entries
  of a table of premise goals of the scope (`PremiseTableScope`, `GraphScope.ofTables`), each
  with the certificate the statement about a `.spthy` lemma asks over the traces the criteria keep
  (`LemmaScope.sourcesCertified`).  A model
  without tables has the empty one, and a model whose own table has entries outside the scope
  (as WireGuard's) has the table of its entries in the scope, or the empty one. -/
  graphSources : ∃ table, TableScope registry (D.withGraphSources []) table ∧
    GraphScope registry D table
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
  /-- **Every `Fr` premise of a rule takes a name or a variable**, over a carrier whose
  constructors have equations (`GRuleRegistry.frTakesAtomB`), as Tamarin's wellformedness check
  asks ("Fr facts must only use a fresh- or a msg-variable", `freshFactArguments`,
  `Theory/Tools/Wellformedness.hs`): the fresh names the nodes of a context in normal form take are
  then in normal form (`freshTakenNormal_of_normal`), which the search and the check compare.  A
  rule with `Fr(exp(~x, one))` over Diffie–Hellman is outside: its node takes `~x` after
  normalization, written `exp(~x, one)`.  The frontend warns of such a rule. -/
  frTakesAtom : registry.frTakesAtomB = true
  /-- **Every rule but `fr` builds the terms of its conclusions from what its premises keep**
  (`GRuleRegistry.argwiseBoundB`): from public names, public variables, and subterms a premise has
  below symbols where the carrier is argument-wise.  Tamarin's check of a rule's variables
  (`unboundCheck`, `Theory/Tools/Wellformedness.hs`) on its abstraction of the premises
  (`multRestrictedReport`), where only a public variable is exempt, and a fresh name is never a
  constant (`freshNamesReport`).  Then every fresh name of a reachable fact but its own `Fr` was
  drawn before (`fresh_drawn`), and the `KU` of a fresh name after its `KD` is no `gen_fresh`
  (`Witness.nameCoercedPairB_of_collapse`).  A rule `[] --> [Out(~x)]` is outside: the attacker
  receives a name no step drew, and generates it afterwards.  `certify` warns of such a rule. -/
  bound : registry.argwiseBoundB = true

/-- The source table among whose entries are the model's graph sources
(`ModelScope.graphSources`). -/
noncomputable def ModelScope.table {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (M : ModelScope registry D) :
    List (SourceEntry Sig) :=
  Classical.choose M.graphSources

/-- The model's table is in the scope. -/
theorem ModelScope.tableScope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (M : ModelScope registry D) :
    TableScope registry (D.withGraphSources []) M.table :=
  (Classical.choose_spec M.graphSources).1

/-- The model's graph sources are its table's entries and sources whose cases keep the
invariant. -/
theorem ModelScope.graphScope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} (M : ModelScope registry D) :
    GraphScope registry D M.table :=
  (Classical.choose_spec M.graphSources).2

/-- **The carrier test of the completeness scope**: the carrier is structural, without a table of
variants or a group, as the carriers whose certificate the proofs give are
(`CarrierCertificate.of_structural`, `GTheory.structural_of_scopeCarrierB`).  A model whose
carrier fails it has completeness statements that take the carrier's certificate modulo its gaps
(`CarrierGaps`), as WireGuard's do. -/
@[expose] def _root_.Tamalean.Engine.GTheory.scopeCarrierB (T : GTheory Sig) : Bool :=
  T.constructorStructural && T.variants.isEmpty && T.groups.isEmpty

/-- **A carrier that passes the completeness scope's carrier test is structural, without a table
of variants or a group** (`GTheory.scopeCarrierB`). -/
theorem _root_.Tamalean.Engine.GTheory.structural_of_scopeCarrierB {T : GTheory Sig}
    (h : T.scopeCarrierB = true) :
    T.constructorStructural = true ∧ T.variants = [] ∧ T.groups = [] := by
  simp only [GTheory.scopeCarrierB, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **The seed's part of the scope**: the context the search starts from, the lemma's negation
with the lemmas seeded into it, in normal form, as the tactic builds it (`Seed.certifySeed`,
`enterSeed`, `Ctx.toNormal`), over the registry `registry`, whose theory the witness evaluator
reads.  Each field but the last is decided on the seed (`Ctx.seedScopeB`); the last holds of
every context the tactics start a search from, which they write in normal form
(`SeedScope.of_seedScopeB`). -/
structure SeedScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx₀ : Ctx Sig) : Prop where
  /-- It has no constraint but formulas, as `enterSeed` builds it, and last positions, as the step
  case of an induction has one (`Ctx.formulasAndLastB`): no node and no normal-form condition. -/
  formulas : ctx₀.formulasAndLastB = true
  /-- It applies no destructor (`Ctx.constructorOnlyB`): a lemma such as
  `All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)` is outside. -/
  noDestructor : ctx₀.constructorOnlyB = true
  /-- Its universals are guarded by actions other than the built-in `Fresh`
  (`Ctx.guardedUniversalsB`), which the `fr` steps in front of a trace read off a solved leaf log
  where the leaf does not observe them: a seed with `∀ #j. ¬ Fresh(x) @ #j` is outside.  A
  universal guarded by `KU` is in, as Tamarin takes any action as a guard (`formulaToGuarded`,
  `Theory/Constraint/System/Guarded.hs`): the trace read off a solved leaf logs a `KU` only where
  the leaf observes it (`SolvedForm.SolvedBuilt.observed_of_logged`).  So is the negation
  `∀ #j. ¬ KU(x) @ #j` of `All x #i. KU(<'1', x>) @ #i ==> Ex #j. KU(x) @ #j`. -/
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
  (`Invariant.decidedFormulas`). -/
  decidedUniversals : ctx₀.decidedUniversalsB registry.theory = true
  /-- Its universals bind their binders at argument-wise positions of their guards
  (`Ctx.guardsArgwiseB`): each binder sits, in the guard that binds it in the order the
  saturation reads the guards (the first action guard that mentions it, or the side of an
  equation guard the saturation matches), below no symbol at which the carrier is not
  argument-wise (`Search.argwiseGate`), so that matching that guard modulo the theory binds it at
  its value (`Guarded.argwiseB`).  The saturation matches the guards one at a time, and below a
  product a guard binds its binders at the factors the observation writes: the negation of
  `All k #i. Start(k) @ #i ==> Ex x y #a #b #c. B(x*y) @ #a &
  C(x) @ #b & D(y) @ #c`, whose seed has `∀x y #a #b #c. ¬B(x*y) @ #a ∨ ¬C(x) @ #b ∨ ¬D(y) @ #c`,
  is outside (`GuardMult` in `Tamalean/Test/Search/GuardScope.lean`).  A binder a guard before it
  binds may sit anywhere. -/
  guardsArgwise : ctx₀.guardsArgwiseB registry.theory = true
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
  checks of every lemma, so that every context the checker reaches is (`Invariant.shape`).  A
  lemma written in Lean that applies `pair` to one argument is outside. -/
  wellFormed : ctx₀.wellFormedB = true
  /-- It is in normal form (`Ctx.Normal`): every constraint is its own normal form
  (`Constraint.toNormal`).  No check decides it: the tactics write the context they start a search
  from in normal form (`Ctx.toNormal`), the seed of a lemma among them, which is in normal form
  (`Ctx.normal_toNormal`), so a lemma that writes a term another way than its normal form, such as
  `exp(exp('g', x), one)` for `'g'^x`, is in the scope where its seed in normal form passes the
  checks.  The checker writes what it adds in normal form, so every context it reaches is in
  normal form too (`Reached.normal`).  Over a carrier whose constructors have no equations, every
  context is (`Ctx.normal_of_structural`). -/
  normal : Ctx.Normal registry.theory ctx₀

/-- **The scope over any criteria**: a model (`ModelScope`) and a seed (`SeedScope`), and criteria
whose data `D` the search runs with that include the built-in ones (`BuiltinIncluded`), with any
others on top of them.  The invariant holds on it (`Reached.invariant`), and so does that a solved
leaf yields a trace that refutes the lemma over every trace, and over the traces any criteria
keep where the bridge applies (`SearchReachable.attack_of_solved_anyCriteria`,
`SearchReachable.not_holds_of_solved_anyCriteria`). -/
structure AnyCriteriaScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : Prop where
  model : ModelScope registry D
  seed : SeedScope registry ctx₀
  /-- **The criteria include the four built-in ones, with their forbidden patterns, and no union
  elements** (`BuiltinIncluded`): Tamarin's normal-form conditions are criteria of every model,
  and a model can only add criteria on top of them.  The trace read off a solved leaf then has
  each `KU` derived once, where the merges are done, and the classes without a node supplied by
  the criteria's split (`SolvedForm.SolvedLaid.steplessSupplied`).  This excludes a search without
  the built-in criteria: `certify_all_traces`, which proves lemmas over every trace and reports no
  attack, so that its search is outside the statements (a leaf of it can log one `KU` twice with
  no merge, `Unmerged` in `Tamalean/Test/Search/ReadOffGaps.lean`).  It excludes a union-element
  criterion too, the one of multiset union, whose split logs a union's elements and not the two
  arguments of its construction. -/
  builtin : BuiltinIncluded registry D

/-- **The scope of the completeness statements**: a model (`ModelScope`) and a seed
(`SeedScope`), the scope over any criteria (`AnyCriteriaScope`), and the built-in criteria, with their
forbidden patterns, as the criteria the search runs with (`CriteriaScope`). -/
structure Scope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (heads : List (TransparentHead registry))
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) : Prop
    extends AnyCriteriaScope registry D ctx₀ where
  criteria : CriteriaScope registry D heads R F
  builtin := criteria.builtinIncluded

/-- **Every rule of a model of the scope passes the shape tests of the scope**
(`rulesPass_scope`): its patterns apply no destructor, its names have no prime and its side
conditions are on variables, and it is at its arities by its validity. -/
theorem ModelScope.rulesPass {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (M : ModelScope registry D) : RulesPass ShapeTest.scope registry :=
  rulesPass_scope M.rules M.names M.sides

/-- **What the proofs of the carrier's certificate read of a structural carrier**, in place of
the carrier itself: the laws of its tables of variants, which the invariant of reached contexts
reads (`TableLaws`), the facts the search's leaves read (`SearchFacts`), and those the moves
and the criteria of the trace read off a leaf read of its terms (`TermFacts`).  A
structural carrier without a table of variants or a group, argument-wise at every constructor,
has them (`CarrierFacts.of_structural`), and the proofs of its certificate read it through them
and through that it has no table of variants or group (`CarrierCertificate.of_structural`).  Over
Diffie–Hellman, `TermFacts.constructorsNormal` and `TermFacts.argwise`
are false (the certificate's gaps, `CarrierGaps`, name the counterexamples). -/
structure CarrierFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  /-- What the invariant reads: the tables of variants say what an application is.  Read by
  `Reached.invariantOn`, `Reached.noLast` and `Reached.holds_seed_withoutLast`. -/
  tables : TableLaws registry
  /-- What the search reads: the carrier's shape law, so that its moves supply data that pass the
  shape tests.  Read by `SearchNamesUnprimed.of_scope`. -/
  search : SearchFacts registry
  /-- What the moves and the criteria of the trace read off a leaf read of terms: normalization
  commutes with every constructor, the argument-wise gate admits every constructor, and the
  carrier is generic.  Read by the moves of an open leaf and the trace check's proof, and, for the
  construction laws and the argument-wise gate at the heads the criteria split, by the realization
  of a solved leaf over any criteria (`BuiltFromSolved.realized`): the proofs of the certificate's
  fields on them (`CarrierCertificate.of_structural`). -/
  terms : TermFacts registry

/-- **A structural carrier without a table of variants or a group, argument-wise at every
constructor, has what the proofs of its certificate read.** -/
theorem CarrierFacts.of_structural {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hT : registry.theory.constructorStructural = true ∧ registry.theory.variants = [] ∧
      registry.theory.groups = [])
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true) :
    CarrierFacts registry where
  tables := .of_nil hT.2.1
  search := .of_structural hT.1 hT.2.2
  terms := .of_structural hT.1 hargwise

/-- **A carrier argument-wise at every constructor is argument-wise wherever its gate says so**:
at a constructor by hypothesis, and at a destructor the gate is the carrier's own. -/
theorem argwise_of_argwiseAt_of_constructors {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true) :
    ∀ f, registry.theory.argwiseAt f = true → registry.theory.argwise f = true := by
  intro f hf
  cases hd : Sig.isDestructor f with
  | false => exact hargwise f hd
  | true => simpa [GTheory.argwiseAt, hd] using hf

/-- **The criteria's part of the scope, from the checks the earlier scope asked**: a
model whose carrier is argument-wise at every constructor (`hargwise`), as the earlier scope
asked, and that passes the checks of fresh names and of deconstruction before construction that
the earlier scope asked
(`FreshNames.Construction`, `DeconstructionFirst.okB` and the carrier's roots law) has the
built-in criteria's requirements (`DeductionOrder.Requirements.ofChecks`,
`DeductionOrder.FreshRequirements.ofConstruction`), and the built-in criteria's data are in the scope.  One
condition comes with it that the earlier scope did not ask: the registry is the default
attacker followed by protocol rules (`ProtocolSplit`, which every registry of the frontend is).
So every model of the earlier scope that meets it is in the scope over it.  The theorem also
asks that the carrier record no commutative symbol (`hcomm`), which the requirements of
deconstruction before construction read off the checks; every model the frontend builds over a
structural carrier meets it, since a structural carrier records no constructor as commutative and
no carrier the frontend builds records a destructor as commutative. -/
theorem CriteriaScope.of_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hm : MergeFacts registry)
    (split : ∃ axioms ps thys, KnowledgeInvariant.ProtocolSplit registry axioms ps thys)
    (ho : DeconstructionFirst.okB registry = true) (hroots : registry.theory.KeepsArgwiseRoots)
    (c : FreshNames.Construction registry) (hh : heads ≠ [])
    (hcomm : registry.theory.commutative = []) :
    CriteriaScope registry
      (@RedundancyCriteria.checkerData Sig _ registry _
        (Builtin.criteria registry heads
          (.ofChecks heads split ho hroots (argwise_of_argwiseAt_of_constructors hargwise) hcomm)
          (.ofConstruction c))
        (Builtin.evidence registry heads hm
          (.ofChecks heads split ho hroots (argwise_of_argwiseAt_of_constructors hargwise) hcomm)
          (.ofConstruction c)))
      heads (.ofChecks heads split ho hroots (argwise_of_argwiseAt_of_constructors hargwise) hcomm)
      (.ofConstruction c) :=
  CriteriaScope.of_builtin hm _ _ hh

/-- **Every graph source of a model of the scope is one the scope admits**
(`GraphSource.InScope`), where every context the checker reaches keeps the invariant
(`InvariantOnReached`, the carrier's certificate): an entry of its source table, whose leaves are
contexts the checker reaches from their goals (`TableScope.keepsInvariant`), or a source the scope
admits (`GraphScope`): an action source whose cases keep the invariant, or a premise source whose
cases keep it with its goal's body behind them. -/
theorem ModelScope.inScope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (hinv : InvariantOnReached registry) (M : ModelScope registry D) :
    ∀ g ∈ D.graphSources, g.InScope registry := fun g hg =>
  match M.graphScope.sources g hg with
  | .inl ⟨_, he, h⟩ => .inl (h ▸ M.tableScope.keepsInvariant hinv M.rulesPass M.attacker M.sides he)
  | .inr h => h

/-- **Every action source of a model of the scope records a step at its goal's slot in each of
its cases** (`GraphSource.RecordsGoalStep`), as the progress lemmas read it: an entry of its source
table (`SourceEntry.recordsGoalStep`), or an action source the scope admits. -/
theorem ModelScope.recordsGoalStep {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (M : ModelScope registry D) : ∀ g ∈ D.graphSources, g.premise = none → g.RecordsGoalStep :=
  fun g hg hp => match M.graphScope.sources g hg with
  | .inl ⟨_, he, h⟩ => h ▸ SourceEntry.recordsGoalStep
      (M.tableScope.goal_formulasSortsAndNormalB he)
      (M.tableScope.recordsGoalStepB he)
  | .inr h => h.recordsGoalStep hp

/-- **Every case of a premise source of a model of the scope has a step at a slot of its own**
(`GraphSource.PremiseCasesFresh`), as the progress lemmas read it. -/
theorem ModelScope.premiseCasesFresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    (M : ModelScope registry D) : ∀ g ∈ D.graphSources, g.PremiseCasesFresh := fun g hg =>
  match M.graphScope.sources g hg with
  | .inl ⟨_, he, h⟩ => fun hp => absurd (h ▸ SourceEntry.recordsGoalStep
      (M.tableScope.goal_formulasSortsAndNormalB he) (M.tableScope.recordsGoalStepB he) :
        g.RecordsGoalStep).action hp
  | .inr h => h.premiseCasesFresh

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The invariant holds at every context the checker reaches**, on a model and a seed of the
scope, whatever the criteria (`AnyCriteriaScope`), with evidence that every rule concluding a
`KU` logs it, as the search's is on a model of the scope (`ModelScope.kuLogged`), where the
carrier's certificate says so of contexts reached from a seed that keeps it
(`InvariantOnReached`, `TableLaws.invariantOnReached`): the seed keeps it by the scope's checks
(`Invariant.of_checks`), and the model's graph sources are ones the scope admits
(`ModelScope.inScope`): the cases of its action sources keep it, those of its source table because
they are contexts the checker reaches from their goals (`TableScope.invariant`), and a case of a
premise source keeps it in front of the using context (`PremiseImported.invariant`). -/
theorem Reached.invariant {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (hinv : InvariantOnReached registry)
    (S : AnyCriteriaScope registry D ctx₀)
    (hku : E.kuLogged = true) (h : Reached registry D ctx₀ ctx) :
    Invariant registry ctx :=
  have M := S.model
  hinv E M.rulesPass M.attacker M.sides hku (M.inScope hinv)
    (Invariant.of_checks
      (withoutGraphB_of_formulasSortsAndLastB
        (formulasSortsAndLastB_of_formulasAndLastB S.seed.formulas))
      (normalShapedB_of_formulasSortsAndLastB _
        (formulasSortsAndLastB_of_formulasAndLastB S.seed.formulas))
      S.seed.noDestructor S.seed.wellFormed S.seed.names S.seed.guarded
      S.seed.guardedExistentials S.seed.decidedUniversals S.seed.guardsArgwise
      S.seed.bindersOccur) h

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The search's moves supply no name with a prime at the contexts the checker reaches**, on a
model and a seed of the scope, whatever the criteria (`SearchNamesUnprimed`): every such context
passes the shape tests of the scope (`Invariant.shape`, through the certificate's
`InvariantOnReached`), and the search's moves there pass the test of names over a carrier with
the shape law (`SearchFacts.dataPass`).  So the leaves the search reaches are contexts the
checker reaches (`SearchReachable.reached`). -/
theorem SearchNamesUnprimed.of_scope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (hinv : InvariantOnReached registry)
    (hsearch : SearchFacts registry)
    (S : AnyCriteriaScope registry D ctx₀) : SearchNamesUnprimed registry D ctx₀ :=
  fun _ _ _ _ hr hm =>
    hsearch.dataPass (hr.invariant hinv S S.model.kuLogged).shape hm

/-! ## The leaves the statements are about -/

/-- **A leaf the search reaches from `ctx₀` and leaves open, at which the invariant holds**: the
search does not close it at once (`searchCloses`), so it asks `acceptedMoves` for a move there,
or, when there is none, reports the leaf; and the invariant holds at it, as at every context the
checker reaches.  Every leaf `certify`'s search fails with is one, with its fuel left or not, on
a model and a seed of the scope. -/
structure OpenReachable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig) : Prop where
  reachable : SearchReachable registry D ctx₀ l
  isOpen : searchCloses registry D l.next l.ctx = false
  invariant : Invariant registry l.ctx
  /-- Every record of an opened existential at the leaf says its existential (`solvedInv`). -/
  solved : (solvedInv registry).Holds l.ctx

/-- **A seed of the scope records no opened existential**: it has no constraint but formulas and
last positions (`SeedScope.formulas`). -/
theorem SeedScope.noSolved {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx₀ : Ctx Sig}
    (S : SeedScope registry ctx₀) : ∀ c ∈ ctx₀, c.isSolved = false := fun c hc => by
  have := List.all_eq_true.mp S.formulas c hc
  cases c <;> simp_all [Constraint.isFormula, Constraint.isLast, Constraint.isSolved]

/-- **A leaf the search reaches and leaves open is one the statements are about**: the invariant
holds at it, from the scope, whatever the criteria, where the carrier's certificate says so of
reached contexts (`Reached.invariant`), since the search's leaves are contexts the checker reaches
(`SearchReachable.reached`). -/
theorem OpenReachable.of_search {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (hinv : InvariantOnReached registry)
    (hsol : SolvedOnReached registry)
    (hsearch : SearchFacts registry) (S : AnyCriteriaScope registry D ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l)
    (hopen : searchCloses registry D l.next l.ctx = false) :
    OpenReachable registry D ctx₀ l :=
  ⟨hl, hopen, (hl.reached (SearchNamesUnprimed.of_scope hinv hsearch S)).invariant hinv S
    S.model.kuLogged,
    hsol _ S.seed.noSolved (hl.reached (SearchNamesUnprimed.of_scope hinv hsearch S))⟩

/-! ## A solved leaf yields an attack -/

/-- **The trace built from a solved leaf**: `l` is a leaf the search reaches from `ctx₀` and
leaves open, it passes the solved check with the seeded lemmas `lemmas`, and the construction
builds the witness `w` from it, with the realization `rz` (`SolvedForm.buildRealized`). -/
def BuiltFromSolved (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig)
    (w : List (StepD Sig)) (rz : Realization Sig) : Prop :=
  OpenReachable registry D ctx₀ l ∧ leafFailure registry D lemmas l = .ok none ∧
    buildRealized registry l = .ok (w, rz)

/-! ## The carrier's certificate

What the statements take of the carrier.  Six laws the frontend proves for every model it
builds, WireGuard's included (`TableLaws`, `SearchFacts`, `Normalization.Generic`,
`GTheory.NamesKept`, `GTheory.TableHeadsKept`, `GTheory.TableHeadsTabled`), and the gaps
(`CarrierGaps`): each the conclusion that a step of the proofs draws from a fact of the carrier
that holds on a structural carrier and is false over Diffie–Hellman, stated for any carrier.  A
structural carrier without a table of variants or a group, argument-wise at every constructor,
has the certificate from the proofs (`CarrierCertificate.of_structural`), so no statement is weaker
than over such a carrier alone; every other carrier, WireGuard's among them, has it modulo the gaps
(`Tamalean/Examples/Native/WireGuard/Completeness.lean`).  Each gap is a field whose docstring starts
with `TODO (completeness gap):` and says which change discharges it and the counterexample, on
WireGuard's carrier, to the fact its proof reads today; the kernel checks each counterexample
there.  What the proofs read of the contexts the checker reaches is no gap: it follows from the
laws of the tables for every carrier (`CarrierCertificate.invariant`,
`CarrierCertificate.noLast`, `CarrierCertificate.seedRealized`). -/

/-- **The seeded lemmas hold on every valid trace of the model**: the precondition the statements
take for the lemmas `certify` seeds into the context it searches from, which the solved check
exempts (`SolvedForm.firstFailure`).  It holds where no lemma is reused (`LemmasHold.nil`), and for
the lemmas seeded from reused lemmas with their certificates (`LemmasHold.of_reused`). -/
def LemmasHold (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (lemmas : List (NNFFormula Sig)) : Prop :=
  ∀ ψ ∈ lemmas, ∀ dt, registry.ValidTrace dt → ∀ tv iv, ψ.evalT registry.theory dt tv iv

/-- No lemma is reused. -/
theorem LemmasHold.nil (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : LemmasHold registry [] :=
  fun _ h => nomatch h

/-- **The search has a move at the leaf**: `acceptedMoves` offers one, and the search takes its
first. -/
def HasMove (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Prop :=
  acceptedMoves registry D l.ctx l.memo l.next ≠ []

/-- **Every open leaf of a kind of failure has a move**: on a model, a seed and criteria of the
scope (`Scope`), at every leaf the search reaches from the seed and leaves open, at which the
invariant holds (`OpenReachable`), whose solved check fails with a failure `f` that `P` admits,
`acceptedMoves` offers a move.  The progress statement asks it of each kind of failure
(`SearchReachable.move_of_unsolved`). -/
@[expose] def MovesAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (P : SolvedForm.Failure Sig → Prop) : Prop :=
  ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
    Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
    ∀ {f : SolvedForm.Failure Sig}, P f → leafFailure registry D lemmas l = .ok (some f) →
      HasMove registry D l

/-- **The offset of the check's values for a normal-form condition on `p`** (`normalValues`):
above every fresh name of `p` and of the resolutions of its metavariables. -/
@[expose] def normalOffset (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (p : Sig.GTermPattern) :
    Nat :=
  (p.metas.map fun m => (resolvedIn registry ctx (.metaVar m)).freshCeil).foldl max p.freshCeil

/-- **A metavariable whose definition the search evaluates** (`evaluationMove?`): its definition is
an application, an equation of the context as it stands, and it resolves to an application of a
symbol with a table the search splits on that no normal-form condition marks
(`acceptedMoves_ne_nil_of_unevaluated`). -/
@[expose] def Evaluable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (m : TermMetaId) : Prop :=
  ∃ h as g bs, defsSubst (ctxDefs registry.theory ctx) m = .func h as ∧
    (∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar m) c = true) ∧
    resolvedIn registry ctx (.metaVar m) = .func g bs ∧
    (splitVariantsOf registry.theory g bs.length).isSome = true ∧
    GTermPattern.func g bs ∉ (irreducibleApps (readCtx ctx)).map (resolvedIn registry ctx)

/-- **What leaves a sorted metavariable `?x` defined by a group term `t` without the search's
solution**, at a leaf with no move (`acceptedMoves_ne_nil_of_groupSolution`).  The search solves
an equation of the leaf with a side headed by a group's symbol for an unsorted metavariable whose
coefficient in it is `1` or `-1` (`groupSolutions`), and the step accepts that solution, since the
carrier's group is commutative and associative modulo the normalizer (`SymbolGroup.Law`).  So
where `?x = t` is an equation of the leaf, the group's operation is binary and its inverse unary,
and an unsorted metavariable `?y` of `t` has coefficient `±1`, the leaf has a move.  Where the
definition is not an equation of the leaf but read off an equation between argument-wise
applications (`isFresh(?x)` with `<?x, ?c> = <?a·?b, ?d>`), the decomposition of that equation is
a move (`acceptedMoves_ne_nil_of_unequated`), after which the definition is one: the search
decomposes an equation between pairs that hides a definition by a group's symbol
(`hidesDefinition`), as Tamarin's unification splits an equation between pairs, and substitutes
the solution of the equation that adds, which the definitions skip (`skippedSolutionMove?`), as
Tamarin applies a unifier to the whole system.  The cases left:

* **`arity`**: a group of `t`'s head has an operation that is not binary or an inverse that is not
  unary, so the solution's applications are off their symbols' arities, data the search does not
  propose.  No carrier the frontend builds has one: WireGuard's group is checked by the kernel
  (`Examples/Native/WireGuard/Completeness.lean`).
* **`coefficients`**: in every group of `t`'s head, every unsorted metavariable `?y` of `t` stays in
  both normal forms the search reads its solutions off, of `?y·t·?x⁻¹` and of `?y·?x·t⁻¹`: its
  coefficient is not `1` or `-1`; and in every torsion-free group of `t`'s head, the search has no
  linear move on the equation (`linearMove`).  Where two unsorted metavariables are atoms of the
  normal form of `t·?x⁻¹`, a change of variables, a step of Euclid's algorithm on their
  coefficients, is a move (`acceptedMoves_ne_nil_of_linearMove`): from `isFresh(?2)` with
  `?0·?0·?1·?1·?1 = ?2`, `?0 = ?3·?1⁻¹` leaves `?3·?3·?1 = ?2`, which `solveFor` solves for `?1`.
  (Where one is, the root, the other move, needs its coefficient to divide `?x`'s, `±1`.)  What is
  left: no unsorted metavariable is such an atom (`?y` only inside another atom, as in
  `h(?y)·~1 = ?x`), one is defined or occurs inside another atom too, or one is, alone, and its
  coefficient does not divide another atom's (`isFresh(?2)` with `?0·?0·~1 = ?2`), where the splits
  of two atoms and the counting closers answer many leaves (`splitGroupAtoms`, `groupConflict`,
  `atomConflict`); and every group that is not torsion-free, as xor's is not, though there every
  coefficient is `0` or `1`. -/
inductive GroupUnsolved (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) : Prop where
  | arity (G : SymbolGroup Sig.toGTermSignature) : G ∈ registry.theory.groups →
      G.headed t = true → (Sig.funArity G.op ≠ 2 ∨ ∃ i, G.inv = some i ∧ Sig.funArity i ≠ 1) →
      GroupUnsolved registry ctx x t
  | coefficients : (∀ G ∈ registry.theory.groups, G.headed t = true → ∀ y ∈ t.metas,
      groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, t]) (.metaVar x))).metas ∧
      y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, .metaVar x]) t)).metas) →
      (∀ G ∈ registry.theory.groups, G.headed t = true → registry.theory.torsionFree G = true →
        ∀ l r, Constraint.eqTerm l r ∈ ctx → isEquationOf t (.metaVar x) (.eqTerm l r) = true →
        linearMove registry.theory (groupSorted registry ctx)
          (hasDef (ctxDefs registry.theory ctx)) G l r = none) →
      GroupUnsolved registry ctx x t

/-- **What the search's moves and closers leave of a sort condition `c` an open leaf fails**
(`sort_residual`).  The condition is one the leaf records, and its term, after the definitions,
is an application `f(as)` of a symbol at which the carrier is not argument-wise (`SortUndecided`);
elsewhere the closers by names and heads close the leaf (`leafCloses_of_sort`).  Outside these
cases the leaf is closed, or has a move: a constant is never a name, which the distinct-names
closer reads (`atomDistinctClash_of_nullary`), nor is an application of a symbol whose table has
a head in every case (`variantSortClash_of_headed`), nor an application a normal-form condition
marks (`irreducibleClash_of_sortedMarked`); a condition on an application of a symbol with a table
the search splits on is evaluated by its variants (`acceptedMoves_ne_nil_of_sortVariants`), and
so is the definition of a metavariable the leaf sorts (`acceptedMoves_ne_nil_of_sortedDef`),
which eager substitution leaves an application where the search has no move
(`appliesSymbol_of_sortedDef`), and where the definition is read off an equation between
argument-wise applications rather than an equation of the leaf as it stands (`isFresh(?x)` with
`<?x, ?c> = <exp(?b, ?e), ?d>`, or with `<?x, ?c> = <?a·?b, ?d>`), the decomposition of that
equation is a move (`acceptedMoves_ne_nil_of_unequated`), after which the definition is one; a
condition on an application of a group's symbol is named (`acceptedMoves_ne_nil_of_nameTerm`).

* **`groupDefined`**: the condition is on a metavariable whose definition is an application of a
  symbol of a group the carrier records, which the search does not solve (`GroupUnsolved`).
  The definition is an equation of the leaf: one read off an equation between argument-wise
  applications is decomposed first.  Where an unsorted metavariable has coefficient `1` or `-1` in
  it, the search's solution for it is a move (`acceptedMoves_ne_nil_of_groupSolution`), and in a
  torsion-free group so is a change of variables or a root (`acceptedMoves_ne_nil_of_linearMove`).
  What is left: the group's operation is not binary or its inverse not unary; or no unsorted
  metavariable of the definition has coefficient `1` or `-1` and the search has no linear move on
  the equation (`isFresh(?2)` with `?0·?0·~1 = ?2`, where `2` does not divide `1`), where the
  splits of two atoms (`splitGroupAtoms`) and the counting closers (`groupConflict`,
  `atomConflict`) answer many leaves (`Test/Checker/GroupMoves.lean`).
* **`otherHead`**: the term is an application, with arguments, of a constructor with no table the
  search splits on, of no group the carrier records, and with a table, if any, with a case whose
  result may have no head.  Over WireGuard's carrier there is no such symbol
  (`Examples/Native/WireGuard/Completeness.lean`, by the kernel): `exp` has a table the search splits
  on, `mult` and `inv` are the group's, `verify` has a head in every case of its table, and `one`,
  `DH-neutral` and `true` are constants. -/
inductive SortResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    GTermCondition Sig.toGTermSignature → Prop where
  | groupDefined (c : GTermCondition Sig.toGTermSignature) (x : TermMetaId) (h : Sig.FunSym)
      (bs : List Sig.GTermPattern) : condPattern c = .metaVar x →
      defsSubst (ctxDefs registry.theory ctx) x = .func h bs →
      registry.theory.groups.any (·.headed (.func h bs)) = true →
      GroupUnsolved registry ctx x (.func h bs) →
      SortResidual registry ctx c
  | otherHead (c : GTermCondition Sig.toGTermSignature) (f : Sig.FunSym)
      (as : List Sig.GTermPattern) :
      resolvedIn registry ctx (condPattern c) = .func f as → as ≠ [] →
      Sig.isDestructor f = false → as.length = Sig.funArity f →
      registry.theory.argwise f = false →
      splitVariantsOf registry.theory f as.length = none →
      registry.theory.groups.any (·.headed (.func f as)) = false →
      (∀ V, variantsOf registry.theory f as.length = some V →
        ∃ v ∈ V.cases, (variantArgHead registry.theory v v.result).isSome = false) →
      SortResidual registry ctx c

/-- **A case of `f`'s table that the check's values take and that matches the resolved arguments
as they stand**, for a normal-form condition `irreducible f(ps)` of the context `ctx`: a case `c`
whose values `σ` are normal forms and make it the case of `f` applied to the check's values of the
arguments (the covering law's case, `SymbolVariants.Cover`; the check's values read each variable's
resolution with fresh names above every name of the condition and normalize it, `normalOffset`),
and whose argument patterns match the resolved arguments as they stand (`matchTermPatList`), as
the closer of irreducible applications reads them (`rewritingVariant`).  Where every argument's
resolution, read with the check's names, is a normal form, the covering law's case is one
(`matchTermPatList_of_encode`).  Where one is not, the case may be one all the same: the case of a
tower of exponentiations, with the argument patterns `exp(?0, ?1)` and `?2`, matches
`exp('g', ?0)` and `?3·~4`, which the check's names read as `~4·?3`. -/
@[expose] def ResolvedCase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (f : Sig.FunSym)
    (ps : List Sig.GTermPattern) : Prop :=
  ∃ V, variantsOf registry.theory f ps.length = some V ∧ ∃ c ∈ V.cases, ∃ σ : Sig.TermValuation,
    (∀ m ∈ c.metas, registry.theory.normTerm (σ m) = σ m) ∧
    c.Matches registry.theory.normTerm f (ps.map (·.eval fun m => registry.theory.normTerm
      ((resolvedIn registry ctx (.metaVar m)).encodeMetas
        (normalOffset registry ctx (.func f ps))))) σ ∧
    (matchTermPatList c.args (ps.map (resolvedIn registry ctx)) []).isSome = true

/-- **What eager substitution leaves of a normal-form condition an open leaf fails**
(`reducible_residual`), at a leaf without a move.  The condition is `irreducible f(ps)`, at a
symbol `f` with a table of variants.  Outside these cases a case of `f`'s table that the check's
values take matches the resolved arguments (`ResolvedCase`); it rewrites the application, and the
closer reads it off the resolved arguments (`rewritingVariant`), so the leaf is closed.  The
search substitutes every definition it can (`substitutable`): a definition of a metavariable of
the condition by a term
with normal-form instances under normal values is substituted into it, a metavariable of a
definition that has one of its own is substituted into the equation the definition is read off,
and a definition by a renaming, or by an application read off an equation between argument-wise
applications, of a metavariable that is not sorted is substituted too (`noMove_not_pending`).
Where a metavariable of the condition has a definition by an application of a symbol with a table
the search splits on, as an equation of the leaf as it stands, its evaluation is a move
(`acceptedMoves_ne_nil_of_unevaluated`).

* **`sorted`**: a sorted metavariable `?x`, of the condition or of the definition of one of its
  metavariables, defined by an application, which the search does not substitute.  Its sort
  condition `c` fails too, and is a residual case of the sort conditions (`SortResidual`): the
  other cases have a move or a closer (`sort_residual_of_unmet`).  Example:
  `irreducible (exp(?2, ?6))` with `isFresh(?2)` and `?0·?0·~1 = ?2`, where `?2` is defined
  by a group term (`SortResidual.groupDefined`).  A definition read off an equation between pairs,
  `isFresh(?0)` with `<exp(?2, ?3), ?1> = <?0, ?1>`, is no longer one: the search decomposes that
  equation (`acceptedMoves_ne_nil_of_unequated`).
* **`unnormal`**: the definitions are substituted as far as the search substitutes them: every
  metavariable of the condition is undefined, or defined by a term whose instances need not be
  normal forms, whose own metavariables are undefined; the resolution of an argument, read with
  its variables as fresh names above every name of the condition, is no normal form; a case of
  `f`'s table has an argument pattern with an application at a head where the carrier is not
  known to keep a normal application under renaming (`headsKept`); and no case of `f`'s table
  that the check's values take matches the resolved arguments as they stand (`ResolvedCase`).
  The check reads the arguments' normal forms, the closer their resolutions as they stand.  A
  definition the checker writes in normal form need not be one under the check's names: a
  product's normal form orders its factors by their names.  Where every argument pattern of the
  table's cases is at heads that renaming keeps (nullary symbols, symbols at which the carrier is
  argument-wise, heads of the tables' normal-form patterns), the case the check's values take
  matches all the same (`ResolvedCase.of_headsKept`), and the closer closes the leaf: in
  `irreducible (exp(?1, ?2))` with `irreducible (exp('g', ?0))`, `?1 = exp('g', ?0)` and
  `?2 = ?3·~4`, the check reads `?3·~4` as `~4·?3`, and the case of a tower, with the argument
  patterns `exp(?0, ?1)` and `?2`, matches.  What is left is a table whose case has an argument
  pattern that reads the order of a product's factors, such as `inv(?0)·?1`, at an argument whose
  factors the check's names reorder.  Every argument pattern of WireGuard's tables is at heads
  that renaming keeps, so there the case does not occur
  (`SubstitutedResidual.sortResidual_of_headsKept`, `Examples/Native/WireGuard/Completeness.lean`). -/
inductive SubstitutedResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Prop where
  | sorted (f : Sig.FunSym) (ps : List Sig.GTermPattern) (x : TermMetaId)
      (c : GTermCondition Sig.toGTermSignature) :
      Constraint.irreducible (.func f ps) ∈ ctx →
      (x ∈ (GTermPattern.func f ps).metas ∨ ∃ m ∈ (GTermPattern.func f ps).metas,
        x ∈ (defsSubst (ctxDefs registry.theory ctx) m).metas) →
      Constraint.termCondition c ∈ ctx → condPattern c = .metaVar x →
      appliesSymbol (defsSubst (ctxDefs registry.theory ctx) x) = true →
      SortResidual registry ctx c → SubstitutedResidual registry ctx
  | unnormal (f : Sig.FunSym) (ps : List Sig.GTermPattern) (a : Sig.GTermPattern) :
      Constraint.irreducible (.func f ps) ∈ ctx → a ∈ ps →
      registry.theory.normTerm ((resolvedIn registry ctx a).encodeMetas
          (normalOffset registry ctx (.func f ps))) ≠
        (resolvedIn registry ctx a).encodeMetas (normalOffset registry ctx (.func f ps)) →
      (∀ m ∈ (GTermPattern.func f ps).metas, ¬ Evaluable registry ctx m) →
      (∀ m ∈ (GTermPattern.func f ps).metas, hasDef (ctxDefs registry.theory ctx) m = true →
        evalNormal registry.theory (defsSubst (ctxDefs registry.theory ctx) m) = false ∧
          ∀ y ∈ (defsSubst (ctxDefs registry.theory ctx) m).metas,
            hasDef (ctxDefs registry.theory ctx) y = false) →
      (∃ V, variantsOf registry.theory f ps.length = some V ∧
        ∃ c ∈ V.cases, ∃ q ∈ c.args, headsKept registry.theory q = false) →
      ¬ ResolvedCase registry ctx f ps → SubstitutedResidual registry ctx

/-- **What the moves and closers leave of a normal-form condition an open leaf fails**
(`reducible_residual`), at a leaf without a move, with the data's graph sources `sources`.  Every
normal-form condition of a leaf the search reaches is `irreducible` at the head of a normal-form
pattern of one of the carrier's tables, which a split by variants writes, or is at a head a graph
source brings of its own (`OpenReachable.normalOrigins`, `GraphSource.BringsHead`); the entries
of a source table and of a table of premise goals of the scope bring none
(`SourceEntry.not_bringsHead_of_checks`, `PremiseTableScope.not_bringsHead`), so only a source
written by hand does.

* **`ac`**: a condition up to the arrangement of AC factors, which only a graph source brings (the
  marking of a construction of `mult` writes one, in a plan that closes the leaf).  The closer
  reads it by heads only (`irreducibleHead`).  Example: a source whose case brings
  `irreducibleAC (?0·?1)`, at a leaf where `?1` is defined as `inv(?0)`.
* **`untabled`**: a condition at a symbol without a table of variants at its arity, which no move
  splits, that a graph source brings of its own.  A head of a table's normal-form pattern has a
  table (`GTheory.TableHeadsTabled`, a law of the certificate that every carrier the frontend
  builds has by construction), so only a source written by hand brings one.  Example: a source
  whose case brings `irreducible (inv(?0))`, at a leaf where `?0` is defined as `inv(?1)`.
* **`substituted`**: a condition at a symbol with a table, which eager substitution leaves to the
  definitions (`SubstitutedResidual`). -/
inductive ReducibleResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (sources : List (GraphSource Sig))
    (ctx : Ctx Sig) : Prop where
  | ac (f : Sig.FunSym) (ps : List Sig.GTermPattern) :
      Constraint.irreducibleAC (.func f ps) ∈ ctx →
      (∃ g ∈ sources, g.BringsHead registry.theory (true, f)) →
      ReducibleResidual registry sources ctx
  | untabled (f : Sig.FunSym) (ps : List Sig.GTermPattern) :
      Constraint.irreducible (.func f ps) ∈ ctx → variantsOf registry.theory f ps.length = none →
      ps.length = Sig.funArity f →
      (∃ g ∈ sources, g.BringsHead registry.theory (false, f)) →
      ReducibleResidual registry sources ctx
  | substituted : SubstitutedResidual registry ctx → ReducibleResidual registry sources ctx

/-- **The cases of a solved leaf at which the realization of its trace is an assumption**
(`CarrierGaps.realized`).  Over every carrier with the certificate's laws, on a model and a seed
of the scope over any criteria, the trace read off a solved leaf realizes the leaf where the
carrier has the construction laws and the criteria split only heads at which the carrier is
argument-wise (`BuiltFromSolved.realized`).  Each case is one of the two failing:

* **`laws`**: the carrier lacks the construction laws (`GTheory.ConstructionLaws`): it normalizes
  a term without destructors into one that applies a destructor, has an application at another
  arity than its symbol's, or has a fresh name the term lacks; a hand-written carrier whose normal
  form of `h(~0)` is `fst(~0)`, say.  The supply of the classes without a node and the
  saturation's matches read the laws.  Every carrier the frontend builds has them (the
  requirements of fresh names, `FreshNames.Construction.laws`), and so does every carrier of the
  scope with the built-in criteria (`CriteriaScope.constructionLaws`).
* **`split`**: the criteria's data split a head at which the carrier is not argument-wise
  (`SolvedForm.SplitArgwise`): data written by hand with `exp` among their transparent heads.  The
  check then reads the `KU` of `exp(?a, ?b)` that a class without a node observes as settled by
  the split's `KU(?a)` and `KU(?b)`, while the construction derives it by the construction rule of
  `exp` at the arguments of its value: where `?a` is `exp('g', ~x)` and `?b` is `one`, the value
  is `exp('g', ~x)`, and the rule takes `KU('g')` and `KU(~x)`, which no step need conclude.  The
  criteria's own data never split such a head: a transparent head is one at which normalization is
  argument-wise (`TransparentHead.okB`), and the scope with the built-in criteria has no union
  (`CriteriaScope.splitArgwise`).

The saturation's matches modulo the theory read no fact of the leaf's binders: the saturation
matches a universal with its binders renamed apart from every variable of the leaf
(`Search.Guarded.apart`), so no binder it matches is a variable of a positive atom of the leaf
(`SolvedForm.bindersApart_apart`).  Over the scope with the built-in criteria, neither case occurs
(`CriteriaScope.not_realizedResidual`). -/
inductive RealizedResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) : Prop where
  | laws : ¬ registry.theory.ConstructionLaws → RealizedResidual registry D
  | split {f : Sig.FunSym} {n : Nat} :
      (D.transparent.contains (f, n) || D.unions.contains f) = true →
      Sig.isDestructor f = false → registry.theory.argwise f = false →
      RealizedResidual registry D

/-- **A solved leaf is a residual case of its realization, or the realization's proof applies**:
the carrier has the construction laws and the criteria split only heads at which it is
argument-wise. -/
theorem RealizedResidual.or_apart (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) :
    RealizedResidual registry D ∨
      (registry.theory.ConstructionLaws ∧ SolvedForm.SplitArgwise registry D) := by
  by_cases hL : registry.theory.ConstructionLaws
  · by_cases hS : SolvedForm.SplitArgwise registry D
    · exact .inr ⟨hL, hS⟩
    · refine .inl (Classical.byContradiction fun hno => hS fun f n hf hd => ?_)
      cases ha : registry.theory.argwise f
      · exact absurd (.split hf hd ha) hno
      · rfl
  · exact .inl (.laws hL)

/-- **The scope's criteria split only heads at which the carrier is argument-wise**: their
transparent heads are those of pairing, at each of which normalization is argument-wise
(`TransparentHead.okB`), and they have no union. -/
theorem CriteriaScope.splitArgwise {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (h : CriteriaScope registry D heads R F) : SolvedForm.SplitArgwise registry D :=
  .of_transparent (fun p hp => by
    rw [h.transparent] at hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
    exact t.ok'.2.1) h.unions

/-- **The carrier of the scope with the built-in criteria has the construction laws**, which the
requirements of fresh names carry (`FreshNames.Construction.laws`). -/
theorem CriteriaScope.constructionLaws {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (_ : CriteriaScope registry D heads R F) : registry.theory.ConstructionLaws :=
  F.construction.laws

/-- **Over the scope with the built-in criteria, no leaf is a residual case of the
realization**: the carrier has the construction laws (`CriteriaScope.constructionLaws`), and the
criteria split only heads at which it is argument-wise (`CriteriaScope.splitArgwise`). -/
theorem CriteriaScope.not_realizedResidual {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (h : CriteriaScope registry D heads R F) : ¬ RealizedResidual registry D := by
  intro hr
  cases hr with
  | laws hL => exact absurd h.constructionLaws hL
  | split hf hd ha => exact absurd (h.splitArgwise _ _ hf hd) (by rw [ha]; decide)

/-- **A `coerce` of the leaf whose premise collapses to a transparent application**: a node of
`coerce` whose `KD` premise resolves, after the leaf's definitions, to an application of a head at
which the carrier does not normalize argument-wise, while its value under the construction's
valuation normalizes to an application of a transparent head (`D.transparent`).  The forbidden
pattern of pairing reads the premise (`illegalCoerceShape`), the trace its value: this is what the
proof of pairing without the construction's facts leaves
(`SolvedForm.SolvedLaid.noTransparentCoerce_or_collapsed`).  No leaf that the completeness
statements read has one (`not_coerceCollapsed`): a variable premise is read by the forbidden
pattern in normal form after the definitions, whose head is the value's, and an application
premise, at a leaf without a move, is its own resolution and in normal form, as the checker writes
every node, so its head is the value's too (`SolvedForm.SolvedLaid.not_collapsed`).  The premise
`exp(<?0, ?1>, ?2)` with `?2` defined by `?3·inv(?3)` would be one, but the checker writes the
definition in normal form, `?2 = one`, and the search substitutes it, after which the node reads
`<?0, ?1>`.  Over a carrier argument-wise at every constructor there is none
(`SolvedForm.SolvedLaid.noTransparentCoerce`). -/
@[expose] def CoerceCollapsed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (X : Ctx Sig) :
    Prop :=
  ∃ s n w f ps, Constraint.node s n ∈ X ∧ n.rule = AttackerRules.coerce Sig ∧
    n.premise? 0 = some (.KD w) ∧
    resolveN (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) w = .func f ps ∧
    registry.theory.argwise f = false ∧
    transparentB D.transparent
      (registry.theory.normTerm (w.eval (SolvedForm.valuation registry X))) = true

/-- **What the proofs leave of a leaf that fails only the trace check** (`trace_residual`).  Over
every carrier with the certificate's laws, at such a leaf with no move, the trace read off the leaf
(`laidTrace`, with its certificate `cert`) replays, generates each fresh name once, meets the
criteria that no two steps conclude one `KU` and that no two conclude one `KD`
(`SolvedForm.SolvedLaid.kuMerged`, `OpenReachable.kdMerged_of_trace`), meets pairing
(`SolvedForm.SolvedLaid.noTransparentCoerce_or_collapsed`, `not_coerceCollapsed`), meets fresh
names (`OpenReachable.kdFreshNamed_of_trace`), and fails the criterion left, deconstruction before
construction (`OpenReachable.nonRedundantB_eq_false`); with the construction's facts it meets it
(`OpenReachable.nonRedundantB_of_trace`), whatever the model's rules: the proof reads of them
what normal deduction's requirements say, which every model of the scope has.  So the carrier
lacks the construction's facts (`TermFacts`): normalization does not commute with every
constructor, or the carrier is not argument-wise at every constructor.  WireGuard's carrier:
`exp(exp(g, ~0), one)` normalizes to `exp(g, ~0)`, and it is not argument-wise at `exp`, `mult`,
`verify` and `true` (`Examples/Native/WireGuard/Completeness.lean`).  The case left, with that trace, is
the one criterion whose proof reads those facts, which the trace fails:

* **`deconstructionFirst`**: a `KU` of a fresh name after a `KD` of it, from a construction at a
  symbol where the carrier is not argument-wise (`Witness.nameCollapsePairB`), whose normal form
  collapses to the name: over Diffie–Hellman `exp(exp(~n, c), inv(c))` from `exp(~n, c)` and
  `inv(c)`.  The rest of deconstruction before construction holds over the carrier's own laws
  (`SolvedForm.SolvedLaid.deconstructionFirst_of_names`): no `KD` follows a `KU` of its term, as
  the ordering moves compare the two in normal form after the definitions; a `KU` after a `KD` of
  an application at an argument-wise head that is not transparent is a `coerce`, since at a leaf
  without a move the logged `KU` is its own resolution and in normal form, with its value's head;
  and a `KD` of a public name fails fresh names, which the trace meets.  At a fresh name, every
  other step that concludes the `KU` is a `coerce`, on the scope's registries, whose rules build
  their conclusions from what their premises keep (`ModelScope.bound`;
  `Witness.nameCoercedPairB_of_collapse`): `pub` concludes public names only, a construction at an
  argument-wise symbol an application of it, and `gen_fresh` consumes the name's `Fr`, which a step
  at or before the `KD` consumed already, as every fresh name of a reachable fact but its own `Fr`
  was drawn before (`fresh_drawn`).

Pairing is not a case: the forbidden pattern of pairing reads every `coerce` premise of such
a leaf with its value's head (`not_coerceCollapsed`).  Nor is the `KD` merge: the merges compare
the conclusions `KD` after the definitions in normal form, and two of one value have one open
normal form (`SolvedForm.SolvedLaid.normRes_eq_of_kd`).  Nor are fresh names: the forbidden
pattern of fresh names reads the premise that consumes a `KD` in open normal form after the
definitions, which has no fresh name where the value has none, and whose variables the leaf then
sorts public (`SolvedForm.normPat_freshFree_of_eval`).  The case left reads that no construction
node of a leaf the search leaves open has a conclusion that collapses, Tamarin's normal-form
condition on every node (`hasNonNormalTerms`, `Theory/Constraint/Solver/Contradictions.hs`); the
search marks construction nodes irreducible only in a plan that closes the leaf
(`SearchUnmarked`), so no open leaf carries that condition. -/
inductive TraceResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (l : OpenLeaf Sig) :
    Prop where
  | deconstructionFirst (cert : Certificate Sig) : certificate registry l = .ok cert →
      (replayD registry (laidTrace registry l.ctx cert)).isSome = true →
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true →
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true →
      D.kdBeforeKu = true →
      pairwiseOrderedB (nameCollapsePairB registry.theory.argwiseAt)
        (views registry (laidTrace registry l.ctx cert)) = false →
      ¬ TermFacts registry → TraceResidual registry D l

/-- **An equation an open leaf fails at one of a base's heads `B`**, which the base's own progress
cases would answer (the hooks of `groundEquation_of_noMove`): one of the two kinds of equation
that `equation_of_noMove` leaves, at a head in `B`, but the ones that the closers and the moves
answer at an application the leaf marks irreducible (`baseMarkedSide`; the occurs check that
looks inside such applications, `leafCloses_of_occursPairIn`), and the ones that the search's
moves in a group answer (`GroupLeft`, `groupLeft_of_step`, `groupLeft_of_occurs`).

* **`step`**: an equation of the leaf that fails, between sides the definitions leave alone, that
  the checker does not decompose, whose heads do not clash, with a side at a head in `B`: over
  Diffie–Hellman, `exp(?0, ~1) = exp('g', ~2)`, where `exp` is no argument-wise head, as
  `exp(exp('g', ~a), ~b)` normalizes to `exp('g', ~a·~b)`.  Neither side is an application the
  leaf marks irreducible that the closers or the decomposition read against the other
  (`MarkedSide`): no longer `exp(?0, ?1) = exp(?2, ?3)` with both applications irreducible,
  whose decomposition is a move, nor `exp(?0, ?1) = <?2, ?3>` or `exp(?0, ?1) = DH-neutral` with
  `exp(?0, ?1)` irreducible, which the closer of irreducible applications closes.  Where a side
  is headed by a symbol of a group the carrier records, the search's moves and closers in the
  group leave the equation (`GroupLeft`, on the path's record `l.memo`): the counting closers do
  not refute it, every pair of a sorted metavariable and an atom of its sort is apart in the leaf
  or split on the path, so is every pair of applications of one symbol with as many arguments,
  at an argument-wise symbol or both marked irreducible, unless the leaf fails a smaller
  equation, no unsorted metavariable has coefficient `1` or `-1`, and in a torsion-free group
  the search has no linear move, as in `<?0, ?1>·~1 = <?2, ?3>·~2`; no longer `?0·~1 = ~2`,
  which the search solves for `?0`, `?0·?0 = ~1·~1`, whose root `?0 = ~1` is a move,
  `?0·?0 = ~1`, which the count of `~1` refutes, `?0·?0·?2 = ~1` with `?2` sorted fresh, where
  the search splits `?2` and `~1` into equal or apart, nor `pk(?0)·?2·?2 = pk(?1)`, where it
  splits `pk(?0)` and `pk(?1)`.  No smaller equation of the leaf fails (`SmallerFails`): the
  proof answers the smallest one first.
* **`occurs`**: the equation of a metavariable with a term at a head in `B` that has the
  metavariable inside, not below argument-wise heads and applications the leaf marks irreducible
  only, so the occurs check does not close it; no longer `?0 = exp('g', ?0)` with
  `exp('g', ?0)` irreducible.  In the orientation the leaf has it, the search's moves in a group
  leave it (`GroupLeft`): no longer `?0 = ?0·?1`, which the search solves for `?1`, nor
  `?0 = ?0·?0`, which it solves for `?0`, nor `?0 = inv(?0)` with `?0` unsorted, whose root
  `?0 = one` is a move, nor two applications as above where the leaf fails no smaller
  equation. -/
inductive BaseEquation (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (B : Sig.FunSym → Bool) (l : OpenLeaf Sig) :
    Prop where
  | step (p q : Sig.GTermPattern) : Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      resolvedIn registry l.ctx p = p → resolvedIn registry l.ctx q = q →
      checkDecomposeTermEqReduction registry l.next l.ctx p q = none →
      HeadsClash registry l.ctx p q = false →
      (∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true) →
      ¬ MarkedSide registry l.ctx p q → ¬ MarkedSide registry l.ctx q p →
      GroupLeft registry l.ctx l.memo p q → ¬ SmallerFails registry l.ctx p q →
      BaseEquation registry B l
  | occurs (m : TermMetaId) (R : Sig.GTermPattern) :
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx) →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry l.ctx (.metaVar m) = .metaVar m → resolvedIn registry l.ctx R = R →
      R ≠ .metaVar m →
      occursPairIn registry.theory.argwise
        ((irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx)) (.metaVar m) R =
          false →
      (∃ f as, R = .func f as ∧ B f = true) →
      (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx →
        GroupLeft registry l.ctx l.memo (.metaVar m) R) →
      (Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx →
        GroupLeft registry l.ctx l.memo R (.metaVar m)) →
      BaseEquation registry B l

/-- **What the moves and closers leave of an equation an open leaf fails** (`equation_residual`),
at a leaf without a move.  Where the search substitutes definitions, every equation that fails is
between sides the definitions leave alone, outside the first case (`resolved_or_sortedUnmet`);
the decomposition of the smallest one that fails is then a move, or the closers close the leaf,
at argument-wise heads (`equation_of_noMove`).  Over a carrier with ground equations over a base
with heads `B` (`GroundHeads`), the moves and closers at the ground heads answer the equations at
a rule head or a right-hand side's head (`groundEquation_of_noMove`), and the base's heads are
left.  Each case is one of these failing:

* **`sorted`**: a side of an equation the leaf fails has a sorted metavariable `?x` defined by an
  application, which the search does not substitute, and whose sort condition `c` the leaf does
  not meet is a residual case of the sort conditions (`SortResidual`; the other cases have a move
  or a closer, `sort_residual_of_unmet`): `isFresh(?2)` with `?0·?0·~1 = ?2` and an equation
  that fails and mentions `?2`.
* **`base`**: in every description of the carrier as ground equations over a base with heads `B`
  (`GroundHeads`), an equation of the leaf fails at one of `B`'s heads (`BaseEquation`).  Over
  WireGuard's carrier, Diffie–Hellman's `exp`, `mult`, `inv`, `one` and `DH-neutral`
  (`Examples/Native/WireGuard/Completeness.lean`); over a carrier argument-wise at every constructor
  and without a table, none (the description without ground equations and without heads).  A
  carrier with no description, one whose normalization makes a pattern without destructors
  larger (`GroundHeads.size`; with no ground equation and every head the base's, nothing else is
  asked), has every equation here.  Not here: a side that is an application the leaf marks
  irreducible, at a symbol with a table, against a side that the closer of irreducible
  applications reads or another such application, which the closer or the decomposition of the
  two answers (`MarkedSide`, `baseMarkedSide`: `exp(?0, ?1) = exp(?2, ?3)` with both
  irreducible); nor a metavariable below argument-wise heads and marked applications only, which
  the occurs check closes; nor an equation with a side headed by a group's symbol that the
  counting closers refute, that has a sorted metavariable and an atom of its sort the leaf
  neither equates nor keeps apart and the path has not split, which the search splits into equal
  or apart, that the search solves for a metavariable of coefficient `±1`, or on which, in a
  torsion-free group, it has a linear move (`GroupLeft`, `groupLeft_of_step`,
  `groupLeft_of_occurs`: `?0·?0 = ~1`, `?0·?0·?2 = ~1` with `?2` sorted fresh, `?0·~1 = ~2`,
  `?0 = ?0·?0`, `?0·?0 = ~1·~1`, `?0 = inv(?0)`), or that has two applications of one symbol
  with as many arguments, at an argument-wise symbol or both marked irreducible, that the leaf
  neither keeps apart nor the path has split, which the search splits into equal or apart unless
  the leaf has every equation of the equal case, one of which then fails and is smaller
  (`appsSettled_of_noMove`: `pk(?0)·?2·?2 = pk(?1)`).  What stays at a group's heads: no
  unsorted metavariable of coefficient `±1`, no linear move, counts that do not refute the
  equation; two atoms that the path split already and the leaf neither equates nor keeps apart;
  and at an occurs check, two applications as above where the leaf fails a smaller equation; no
  longer an occurs check whose root is a move (`?0 = inv(?0)`, whose root is `?0 = one`).
* **`ground`**: a case the moves and closers at the ground heads leave (`GroundResidual`): a side
  the path split already, or a metavariable inside a term at none of the base's heads that the
  search does not split, below a head that is neither argument-wise nor an application the leaf
  marks irreducible (the occurs check closes the leaf where every head above the metavariable is
  one of these, `groundOccurs`), where the split of each such application below the root, where
  it stands, is no move: it has no table, an irreducible pattern of the leaf denotes it, the path
  split it, or a case of its table names nothing new (`variantCaseNews`).
* **`coveredModulo`**: a side `s` of an equation that fails at a rule head, which an irreducible
  pattern `f(is)` of the leaf denotes only modulo the theory (`CoveredModulo`), so the search does
  not split the side again: the definitions resolve the pattern to no open normal form (the side
  is one, `eqSidesNormal_of_normal`), and the normal-form conditions leave a residual case
  (`SubstitutedResidual`), at that pattern (`CoveredModulo.substitutedResidual`).  Elsewhere
  either the check reads the condition `irreducible f(is)` as reducible, and the analysis of a
  reducible condition answers it (`substitutedResidual_of_reducible`), or the definitions are
  substituted as far as the search substitutes them and the check reads the condition as a
  normal form; at the condition's head the carrier keeps a normal application under renaming
  (`OpenReachable.normalHeadsKept`), so renaming the check's names back to the atoms they encode
  makes the pattern after the definitions an open normal form, which it is not.  Example: below
  `irreducible (verify(?0, ?1, pk(?2)))`, the definitions `?2 = exp(?3, ?4)` and
  `?3 = exp(?5, inv(?4))` resolve the pattern to one whose open normal form has `pk(?5)`; where
  `?3` is unsorted, the search substitutes its definition into `?2`'s equation, which the checker
  writes in normal form, `?2 = ?5`, so the leaf has a move.  On WireGuard the case is one of the
  sort conditions (`Examples/Native/WireGuard/Completeness.lean`). -/
inductive EquationResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (l : OpenLeaf Sig) : Prop where
  | sorted (p q : Sig.GTermPattern) (x : TermMetaId) (c : GTermCondition Sig.toGTermSignature) :
      Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      (x ∈ p.metas ∨ x ∈ q.metas) → Constraint.termCondition c ∈ readCtx l.ctx →
      condPattern c = .metaVar x →
      appliesSymbol (defsSubst (ctxDefs registry.theory (readCtx l.ctx)) x) = true →
      SortResidual registry l.ctx c → EquationResidual registry l
  | base : (∀ G B, GroundHeads registry.theory G B → BaseEquation registry B l) →
      EquationResidual registry l
  | ground : GroundResidual registry l.ctx l.memo → EquationResidual registry l
  | coveredModulo (s : Sig.GTermPattern) (f : Sig.FunSym) (is : List Sig.GTermPattern) :
      CoveredModulo registry l.ctx s f is → SubstitutedResidual registry l.ctx →
      EquationResidual registry l

/-- **The gaps of the carrier's certificate**: the conclusions that the steps of the proofs draw
from facts of the carrier that are false over Diffie–Hellman, each stated for any carrier.  Over a
structural carrier without a table of variants or a group, argument-wise at every constructor,
each is proved (`CarrierCertificate.of_structural`).  Over every carrier, each is an assumption
only at its residual cases, which its docstring names; over WireGuard's carrier, Diffie–Hellman
with the model's destructors and ground equation in one layer, those are what the search and the
construction do there.  `certify` proves `sources` and three other lemmas of WireGuard without a
leaf it is stuck at, which supports them; a field that is false would be a completeness gap of the
search over Diffie–Hellman.  The counterexamples the docstrings name are checked by the kernel in
`Tamalean/Examples/Native/WireGuard/Completeness.lean`. -/
structure CarrierGaps (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  /-- TODO (completeness gap): **the trace read off a solved leaf realizes the leaf at a residual
  case**, its last position aside, its normal-form conditions included, on a model and a seed of
  the scope over any criteria, where the seeded lemmas hold on every valid trace.  That it is a
  valid trace, generates each fresh name once and meets the criteria's checks is proved for every
  carrier (`BuiltFromSolved.traced`).  That it realizes the leaf is proved for every carrier with
  the certificate's laws (`BuiltFromSolved.realized`, assembled in
  `CarrierCertificate.builtRealized`), outside two residual cases (`RealizedResidual`):
  * `laws`: the carrier lacks the construction laws (`GTheory.ConstructionLaws`), which every
    carrier the frontend builds has; a hand-written carrier whose normal form of `h(~0)` is
    `fst(~0)`;
  * `split`: the criteria's data split a head at which the carrier is not argument-wise, which
    the criteria's own data never do; data written by hand with `exp` among their transparent
    heads.
  Over the scope with the built-in criteria neither occurs (`CriteriaScope.not_realizedResidual`),
  and so on WireGuard's data.  The proof reads of the carrier its genericity and that it invents
  no name (laws of the certificate), the construction laws and the argument-wise gate at the heads
  the criteria split, and neither that normalization commutes with every constructor nor that the
  carrier is argument-wise at every constructor: the construction compares terms in normal form
  (`SolvedForm.SolvedPre` reads of the carrier only that it is generic), the supply of the classes
  without a node as the merges do (`SolvedForm.SolvedLaid.steplessSupplied`), and the saturation's
  matches modulo the theory (`SolvedForm.matchRead_of_guardsObservedN`, for universals that bind
  each binder at argument-wise positions of its guard, `SeedScope.guardsArgwise`); the saturation
  matches a universal with its binders renamed apart from every variable of the leaf
  (`Search.Guarded.apart`), so that the definitions and the observations it substitutes and
  matches leave the binders alone.  The normal-form conditions hold where the carrier keeps a
  normal application under renaming at their heads (`SolvedForm.SolvedPre.holdsB_irreducible`),
  and every condition of a leaf the search reaches is at such a head
  (`OpenReachable.normalHeadsKept`, from the certificate's `tables`, `search` and `heads`).
  Discharged by a proof of the realization over a carrier without the construction laws and over
  criteria that split a head at which the carrier is not argument-wise, or by a scope that excludes
  them. -/
  realized : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} {w : List (StepD Sig)} {rz : Realization Sig},
    AnyCriteriaScope registry D ctx₀ → LemmasHold registry lemmas →
    BuiltFromSolved registry D lemmas ctx₀ l w rz → RealizedResidual registry D →
    CtxRealized registry (traceOfD registry w) l.ctx.withoutLast
  /-- TODO (completeness gap): **an open leaf with an equation it does not satisfy that is a
  residual case has a move.**  Over every carrier with the certificate's laws, an open leaf with
  an equation it does not satisfy has a move or is a residual case (`equation_residual`): where
  the search substitutes definitions, an equation that fails is between sides the definitions
  leave alone, or a side has a sorted metavariable defined by an application, whose sort
  condition the leaf does not meet (`resolved_or_sortedUnmet`), which has a move, a closer, or is
  a residual case of the sort conditions (`sort_residual_of_unmet`); the decomposition of the
  smallest equation that fails is a move, or the closers close the leaf, wherever its heads are
  argument-wise
  (`equation_of_noMove`); and over a carrier with ground equations over a base (`GroundHeads`),
  at a rule head the split by its variants is a move, an irreducible application meets the closer
  by heads, two applications of one rule head are decomposed, and a right-hand side's constant
  clashes with every other head outside the base (`groundEquation_of_noMove`); a side an
  irreducible pattern denotes only modulo the theory is a residual case of the normal-form
  conditions at that pattern (`CoveredModulo.substitutedResidual`).  What is left is the move at
  each residual case (`EquationResidual`):
  * `sorted`: a side has a sorted metavariable defined by an application whose sort condition is
    a residual case of the sort conditions (`SortResidual`; `isFresh(?2)` with `?0·?0·~1 = ?2`);
  * `base`: in every description of the carrier as ground equations over a base, an equation
    fails at one of the base's heads (`BaseEquation`): on WireGuard's carrier, at `exp`, `mult`,
    `inv`, `one` or `DH-neutral` (`Examples/Native/WireGuard/Completeness.lean`), no longer at `verify`,
    `true` or an argument-wise head, nor where a side is an application the leaf marks
    irreducible, at a symbol with a table, against a name, an application of another
    argument-wise symbol, a closed term of another head or another marked application
    (`MarkedSide`: `exp(?0, ?1) = exp(?2, ?3)` with both irreducible, whose decomposition is a
    move), nor a metavariable below argument-wise heads and marked applications only, nor an
    equation with a side headed by a group's symbol that the search's moves or closers in the
    group answer (`GroupLeft`): the counting closers refute it (`?0·?0 = ~1`), the search splits
    a sorted metavariable and an atom of its sort into equal or apart (`?0·?0·?2 = ~1` with `?2`
    sorted fresh), solves it for a metavariable of coefficient `±1` (`?0·~1 = ~2`,
    `?0 = ?0·?0`), or, in a torsion-free group, has a change of variables or a root
    (`?0·?0 = ~1·~1`, `?0 = inv(?0)`), or splits two applications of one symbol into equal or
    apart where the leaf fails no smaller equation (`pk(?0)·?2·?2 = pk(?1)`); still where the
    path split two atoms already; a carrier whose normalization makes a pattern without
    destructors larger has no description, and every equation is here;
  * `ground`: a case the moves and closers at the ground heads leave (`GroundResidual`): a side
    the path split already, a metavariable inside a term at none of the base's heads that the
    search does not split and below a head that is neither argument-wise nor an application the
    leaf marks irreducible, where no such application below the root has a split where it stands
    that is a move (`?0 = <?1, inv(?0)>`, where `inv` has no table); no longer
    `?z = verify(?s, <?z, ?w>, pk(?k))` with `verify(…)` irreducible, which the occurs check
    closes, nor `?0 = <?1, exp(?0, ?3)>`, where the split of `exp(?0, ?3)` where it stands is a
    move (`groundOccurs`);
  * `coveredModulo`: a side an irreducible pattern denotes only modulo the theory
    (`CoveredModulo`), where the definitions resolve the irreducible pattern to no open normal
    form (two open normal forms equal modulo the theory are one pattern, and the side is one,
    `eqSidesNormal_of_normal`), and the normal-form conditions leave a residual case
    (`SubstitutedResidual`: a sorted metavariable whose sort condition is a residual case of the
    sort conditions, or an argument whose resolution the check's names reorder, at a table with an
    argument pattern that is not at heads that renaming keeps); elsewhere the analysis of a
    reducible condition answers it, or the check reads the condition as a normal form, which
    renaming keeps at its head, so the pattern after the definitions is an open normal form
    (`CoveredModulo.substitutedResidual`).
  Over a carrier argument-wise at every constructor the field is proved
  (`movesAt_equation_of_argwise`).  Discharged by progress at Diffie–Hellman's heads (the split
  of an exponentiation the leaf does not mark irreducible, the splits of two atoms of a group
  equation that are applications), the linear moves in a group that is not torsion-free or where
  a coefficient does not divide another, a path invariant for the splits at the ground heads with
  the occurs check below the heads the leaf does not mark irreducible, and the moves at the
  residual cases of the normal-form conditions. -/
  equation : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
    Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
    EquationResidual registry l → ∀ {a b : Sig.GTermPattern},
    leafFailure registry D lemmas l = .ok (some (.equations (.equation a b))) → HasMove registry D l
  /-- TODO (completeness gap): **an open leaf with a sort condition it does not meet that is a
  residual case has a move.**  Over every carrier with the certificate's laws, a sort condition an
  open leaf fails is a residual case or the leaf has a move (`sort_residual`): it is one the leaf
  records (`sort_of_firstFailure`, `sidesRecorded_of_eager`); the closers by names and
  argument-wise heads close it elsewhere (`leafCloses_of_sort`); at a head where the carrier is not
  argument-wise, a constant, an application of a symbol whose table has a head in every case, and
  an application a normal-form condition marks are closed (`openSortClash`, `variantSortClash`,
  `irreducibleClash`); an application of a symbol with a table the search splits on is evaluated,
  on the condition or on the definition of the metavariable it sorts (`sortVariants`,
  `defVariants`), once the equation between argument-wise applications the definition is read
  off, if any, is decomposed (`decomposeTermEq`); and an application of a group's symbol is named
  (`nameTerm`).  What is left is the move at each residual case (`SortResidual`): a sorted
  metavariable defined by a group term that the search does not solve (`GroupUnsolved`: the
  group's symbols are off the arities 2 and 1, or no unsorted metavariable has coefficient `1` or
  `-1` and the search has no linear move on the equation, as in `isFresh(?2)` with
  `?0·?0·~1 = ?2`), where an unsorted metavariable of coefficient `±1` in an equation of the leaf
  gives the search's solution, a move (`acceptedMoves_ne_nil_of_groupSolution`), in a torsion-free
  group a change of variables is one (`acceptedMoves_ne_nil_of_linearMove`;
  `?0·?0·?1·?1·?1 = ?2`), and a definition read off an equation between argument-wise
  applications is decomposed first (`acceptedMoves_ne_nil_of_unequated`); and a head with
  arguments with neither a table nor a group, of which WireGuard's carrier has none.  Over a
  carrier argument-wise at every constructor there is no residual case
  (`movesAt_sort_of_argwise`).  Discharged by progress at Diffie–Hellman's heads and the linear
  moves in a group that is not torsion-free or where a coefficient does not divide another. -/
  sort : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
    Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
    ∀ {c : GTermCondition Sig.toGTermSignature}, SortResidual registry l.ctx c →
    leafFailure registry D lemmas l = .ok (some (.equations (.sort c))) → HasMove registry D l
  /-- TODO (completeness gap): **an open leaf with a reducible instance of a normal-form condition
  that is a residual case has a move.**  Over every carrier with the certificate's laws, such a
  condition is a residual case or the leaf has a move (`reducible_residual`): elsewhere a case of
  the symbol's table that the check's values take (the carrier's covering law's) matches the
  resolved arguments (`ResolvedCase`), as one does wherever their resolutions, read with the
  check's names, are normal forms, and the closer of irreducible applications reads that case off
  the resolved arguments (`rewritingVariant`) and closes the leaf; a metavariable of the condition
  has a definition the search evaluates by the variants of its symbol
  (`acceptedMoves_ne_nil_of_unevaluated`); or a substitution is pending
  (`noMove_not_pending`).  Every normal-form condition of a leaf the search reaches is
  `irreducible` at the head of a normal-form pattern of a table, or at a head a graph source brings
  of its own (`OpenReachable.normalOrigins`).  What is left is the move at each residual case
  (`ReducibleResidual`):
  * `ac`: a condition up to the arrangement of AC factors that a graph source brings (a source
    whose case has `irreducibleAC (?0·?1)`, at a leaf where `?1` is defined as `inv(?0)`);
  * `untabled`: a condition at a symbol without a table at its arity, at the head of a table's
    normal-form pattern or brought by a graph source (a source whose case has
    `irreducible (inv(?0))`, at a leaf where `?0` is defined as `inv(?1)`);
  * `substituted`, `sorted`: a sorted metavariable of the condition, or of the definition of one of
    its metavariables, defined by an application, which the search does not substitute, whose sort
    condition is a residual case of the sort conditions (`SortResidual`; `irreducible (exp(?2, ?6))`
    with `isFresh(?2)` and `?0·?0·~1 = ?2`);
  * `substituted`, `unnormal`: with the definitions substituted as far as the search substitutes
    them, an argument whose resolution, read with the check's names, is no normal form, at a table
    with an argument pattern at a head where the carrier is not known to keep a normal application
    under renaming (`headsKept`), where no case of the table that the check's values take matches
    the resolved arguments as they stand (`ResolvedCase`): a case whose argument pattern reads the
    order of a product's factors, such as `inv(?0)·?1`, at an argument whose factors the check's
    names reorder.  Where every argument pattern is at heads that renaming keeps, the case the
    check's values take matches (`ResolvedCase.of_headsKept`), as the case of a tower does in
    `irreducible (exp(?1, ?2))` with `irreducible (exp('g', ?0))`, `?1 = exp('g', ?0)` and
    `?2 = ?3·~4`, which the check reads as `~4·?3`; so on WireGuard's carrier the case does not
    occur (`SubstitutedResidual.sortResidual_of_headsKept`,
    `Examples/Native/WireGuard/Completeness.lean`).
  The entries of a source table and of a table of premise goals of the scope bring no condition of
  their own, so where the data's graph sources are such entries, as the frontend registers a
  model's tables, the first two do not occur where every head of a table's normal-form pattern has
  a table (`ReducibleResidual.substituted_of_tables`), as on WireGuard's carrier
  (`Examples/Native/WireGuard/Completeness.lean`).  Over a carrier without a table of variants
  and without a group no leaf has a normal-form condition (`leafFailure_ne_reducible`).
  Discharged by a law of the carrier that the check's names change an argument's resolution only
  below the metavariables of the argument patterns of the case the check's values take, so that the
  case matches (`unnormal`; only needed at tables whose argument patterns are not at heads that
  renaming keeps, none of WireGuard's); by the search move that `CarrierGaps.sort` names
  (`sorted`); and by a law that every head of a table's normal-form pattern has a table, with a
  scope that asks a graph source written by hand to bring no condition of its own (`ac`,
  `untabled`). -/
  reducible : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
    Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
    ReducibleResidual registry D.graphSources l.ctx → ∀ {p : Sig.GTermPattern},
    leafFailure registry D lemmas l = .ok (some (.equations (.reducible p))) → HasMove registry D l
  /-- TODO (completeness gap): **no open leaf that is a residual case fails the solved check only
  in its last condition**, the trace check (a leaf that does has a move, vacuously).  Over every
  carrier with the certificate's laws, at a leaf with no move that fails only the trace check, the
  trace read off the leaf replays and generates each fresh name once, and the leaf has no
  statement that no step lies between two slots, so it fails only the criteria
  (`trace_residual`, `OpenReachable.nonRedundantB_eq_false`).  Where the carrier has the
  construction's facts (`TermFacts`), the trace meets the criteria
  (`OpenReachable.nonRedundantB_of_trace`), so no leaf fails, whatever the model's rules: the
  proof reads of them normal deduction's requirements, which the scope's criteria carry, and with
  the construction's facts these leave no deconstruction rule of a theory's symbol
  (`SolvedForm.kd_reader_of_termFacts`).  Pairing holds without the construction's facts: the
  forbidden pattern of pairing reads a variable premise in normal form after the definitions, and
  at a leaf without a move an application premise is its own resolution and in normal form, so it
  reads every premise with its value's head (`not_coerceCollapsed`).  The premise
  `exp(<?0, ?1>, ?2)` with `?2` defined by `?3·inv(?3)` is no exception: the checker writes the
  definition as `?2 = one`, and the search substitutes it.  The `KD` merge holds without them too:
  the merges compare the conclusions `KD` after the definitions in normal form, which two of one
  value share (`OpenReachable.kdMerged_of_trace`).  So do fresh names: the forbidden pattern of
  fresh names reads the consuming premise in open normal form after the definitions, which has no
  fresh name where the value has none (`OpenReachable.kdFreshNamed_of_trace`).  What is left is
  the move at the residual case (`TraceResidual`), over a carrier without the construction's facts
  (WireGuard's: `exp(exp(g, ~0), one)` normalizes to `exp(g, ~0)`, and the carrier is not
  argument-wise at `exp`), at the one criterion the trace fails:
  * `deconstructionFirst`: a `KU` of a fresh name after its `KD`, from a construction at a
    symbol where the carrier is not argument-wise, whose normal form collapses to the name
    (`exp(exp(~n, c), inv(c))` over Diffie–Hellman).  The rest of deconstruction before
    construction holds over the carrier's own laws
    (`SolvedForm.SolvedLaid.deconstructionFirst_of_names`), and at fresh names every other step
    that concludes the `KU` is a `coerce`, as the scope's rules build their conclusions from what
    their premises keep (`Witness.nameCoercedPairB_of_collapse`).
  Discharged by Tamarin's normal-form condition on construction nodes at the leaves the search
  leaves open. -/
  trace : ∀ {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction},
    Scope registry D ctx₀ heads R F → ∀ {l : OpenLeaf Sig}, OpenReachable registry D ctx₀ l →
    TraceResidual registry D l → ∀ {why : String},
    leafFailure registry D lemmas l = .ok (some (.trace why)) → HasMove registry D l

/-- **The carrier's certificate**: what the completeness statements take of the carrier.  The laws
the frontend proves for every model it builds (`{registry}_tableLaws`, `{registry}_searchFacts`,
`{registry}_generic`, `{registry}_namesKept`), WireGuard's included, and the gaps (`CarrierGaps`).  A structural carrier
has it from the proofs (`CarrierCertificate.of_structural`). -/
structure CarrierCertificate (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Prop extends CarrierGaps registry where
  /-- The tables of variants say what an application is, with patterns that pass the shape tests
  (`TableLaws`).  The proofs on the contexts the checker reaches read it
  (`CarrierCertificate.invariant`), and it holds over every carrier the frontend builds
  (`TableLaws.of_soundModulo`). -/
  tables : TableLaws registry
  /-- The carrier's shape law, so that the search's moves supply data that pass the shape tests
  (`SearchFacts`).  Read by `SearchNamesUnprimed.of_scope`, so that the leaves the search reaches
  are contexts the checker reaches. -/
  search : SearchFacts registry
  /-- The carrier is generic (`Normalization.Generic`).  The realization of a solved leaf reads it
  over every carrier (`CarrierCertificate.builtRealized`, as the leaf's
  `SolvedForm.SolvedPre.generic`), the proofs of the other gaps over a structural carrier
  (`TermFacts.generic`), and it holds over every rewrite theory whose equations mention no name
  (`ModuloTheory.generic`). -/
  generic : Normalization.Generic registry.theory.normTerm
  /-- **Normalizing a term without destructors invents no name** (`GTheory.NamesKept`).  The walk
  behind a `KD` of a message variable reads it (`movesAt_kdOfVariable`): it follows the variable
  through normal forms, and needs the variables of a normal form to be the term's.  So does the
  realization of a solved leaf (`CarrierCertificate.builtRealized`), whose supply of the classes
  without a node and whose saturation's matches compare normal forms.  It holds over every
  structural carrier (`GTheory.NamesKept.of_structural`) and every carrier the frontend builds,
  whose equations mention no name (`RTheory.withDestructors_namesKept`). -/
  names : registry.theory.NamesKept
  /-- **The carrier keeps a normal application under renaming at the head of every normal-form
  pattern of its tables** (`GTheory.TableHeadsKept`, `Normalization.RenamingKeeps`).  The checker
  writes a split's normal-form conditions at those patterns, so the conditions of a leaf the search
  reaches are at heads where the realization of the leaf reads the law
  (`OpenReachable.normalHeadsKept`).  It holds over every carrier without a table of variants
  (`GTheory.TableHeadsKept.of_nil`) and every carrier the frontend builds: Diffie–Hellman's table
  is at `exp` (`Theories.DHGroup.withDestructors_tableHeadsKept`), the ground equations' at their
  heads (`RTheory.withDestructors_tableHeadsKept`). -/
  heads : registry.theory.TableHeadsKept
  /-- **Every head of a normal-form pattern of the carrier's tables has a table at that number of
  arguments** (`GTheory.TableHeadsTabled`).  The checker writes a split's normal-form conditions at
  those patterns, so a condition of a leaf the search reaches that no graph source brings is at a
  symbol with a table (`reducible_residual`).  It holds over every carrier without a table of
  variants (`GTheory.TableHeadsTabled.of_nil`) and every carrier the frontend builds, whose tables
  are each headed by their own symbol: Diffie–Hellman's by `exp`
  (`Theories.DHGroup.withDestructors_tableHeadsTabled`), the ground equations' by their heads
  (`RTheory.withDestructors_tableHeadsTabled`). -/
  tabled : registry.theory.TableHeadsTabled

/-- **Every context the checker reaches keeps the invariant**, from a seed that keeps it, over the
certificate's carrier (`TableLaws.invariantOnReached`): no gap. -/
theorem CarrierCertificate.invariant {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (C : CarrierCertificate registry) : InvariantOnReached registry :=
  C.tables.invariantOnReached

/-- **No context the checker reaches from a seed without a last position has one**, over the
certificate's carrier (`TableLaws.noLastOnReached`): no gap. -/
theorem CarrierCertificate.noLast {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (C : CarrierCertificate registry) : NoLastOnReached registry :=
  C.tables.noLastOnReached

/-- **Every context the checker reaches from a seed without records keeps the invariant of the
records**, over the certificate's carrier (`TableLaws.solvedOnReached`): no gap. -/
theorem CarrierCertificate.solvedOnReached {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (C : CarrierCertificate registry) : SolvedOnReached registry :=
  C.tables.solvedOnReached

/-- **A realization of a context the checker reaches realizes the seed**, last positions aside,
over the certificate's carrier (`TableLaws.seedRealizedOnReached`): no gap. -/
theorem CarrierCertificate.seedRealized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (C : CarrierCertificate registry) : SeedRealizedOnReached registry :=
  C.tables.seedRealizedOnReached

/-- **A leaf the search leaves open has no cycle of orderings**: the closer `cyclicOrder`, which
the search's leaf test runs (`leafCloses`), does not close it. -/
theorem OpenReachable.cyclicOrder_eq_false {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l) :
    cyclicOrder (readCtx l.ctx) = false := by
  have h := ho.isOpen
  cases hc : cyclicOrder (readCtx l.ctx)
  · rfl
  · simp [searchCloses, leafCloses_eq, hc] at h

/-- **A leaf the search leaves open has no negated time equality inside one class**: the closer
`slotEqClash`, which the search's leaf test runs (`leafCloses`), does not close it. -/
theorem OpenReachable.slotEqClash_eq_false {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l) :
    slotEqClash (readCtx l.ctx) = false := by
  have h := ho.isOpen
  cases hc : slotEqClash (readCtx l.ctx)
  · rfl
  · simp [searchCloses, leafCloses_eq, hc] at h

/-- **The trace and the realization built from a leaf** are the layout's, with the leaf's
certificate, which has no instance of its own. -/
theorem BuiltFromSolved.laid {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    ∃ cert, certificate registry l = .ok cert ∧ w = laidTrace registry l.ctx cert ∧
      rz = laidRealization registry l.ctx cert := by
  obtain ⟨-, -, hbr⟩ := hB
  unfold buildRealized at hbr
  cases hc : certificate registry l with
  | error e => simp [hc, bind, Except.bind] at hbr
  | ok cert =>
      simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbr
      exact ⟨cert, rfl, hbr.1.symm, hbr.2.symm⟩

/-- **A solved leaf with its certificate**: the certificate its path gives
(`SolvedForm.certificate`), under which the leaf passes every condition of the check, and with
which the leaf and the trace read off its graph pass the conditions the realization reads
(`SolvedForm.SolvedBuilt`). -/
theorem BuiltFromSolved.checked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    ∃ cert, certificate registry l = .ok cert ∧
      firstFailure registry D lemmas l.ctx cert l.next = none ∧
      SolvedBuilt registry l.ctx cert ∧ w = laidTrace registry l.ctx cert ∧
      rz = laidRealization registry l.ctx cert := by
  obtain ⟨cert, hc, rfl, rfl⟩ := hB.laid
  obtain ⟨ho, hsolved, -⟩ := hB
  unfold leafFailure at hsolved
  rw [hc] at hsolved
  simp only [Except.map, Except.ok.injEq] at hsolved
  refine ⟨cert, hc, hsolved, ?_, rfl, rfl⟩
  obtain ⟨hrep, -, -, -⟩ := trace_of_traceFailure (traceFailure_of_firstFailure hsolved)
  simp only [firstFailure, firstOf_cons_eq_none] at hsolved
  obtain ⟨he, hcl, -, -, -, hact, -⟩ := hsolved
  -- the leaf says of no two slots that no step lies between them
  have hadj : ∀ e ∈ adjEdges (readCtx l.ctx), (laidRealization registry l.ctx cert).iv e.2 ≤
      (laidRealization registry l.ctx cert).iv e.1 + 1 := fun e he' => by
    rw [ho.invariant.noAdjacency] at he'
    cases he'
  exact
    { nodes := certificate_nodes hc
      rules := rules_of_replayFromD _ _ hrep
      generic := hgen
      shape := ho.invariant.shape
      noEquationFailure := he
      noClassFailure := hcl
      noActionFailure := hact
      acyclic := ho.cyclicOrder_eq_false
      noSlotEqClash := ho.slotEqClash_eq_false
      replays := hrep
      adjacent := hadj }

/-- **What the check's last condition decides of the trace built from a solved leaf**, on every
carrier: it replays, generates each fresh name once and meets the criteria `D` names
(`SolvedForm.trace_of_traceFailure`). -/
theorem BuiltFromSolved.traced {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    (replayD registry w).isSome = true ∧ freshUniqueB (labelsD registry w) = true ∧
      nonRedundantB registry D w = true := by
  obtain ⟨cert, hc, rfl, rfl⟩ := hB.laid
  obtain ⟨-, hsolved, -⟩ := hB
  unfold leafFailure at hsolved
  rw [hc] at hsolved
  simp only [Except.map, Except.ok.injEq] at hsolved
  obtain ⟨hrep, hfr, hnr, -⟩ := trace_of_traceFailure (traceFailure_of_firstFailure hsolved)
  exact ⟨hrep, hfr, hnr⟩

/-- **The trace built from a solved leaf, with what its realization reads**: the leaf passes the
conditions of the solved check that the realization reads (`SolvedForm.SolvedBuilt`), with the
trace read off its graph and its realization, and the check's last condition gives that the
trace generates each fresh name once and meets the criteria `D` names. -/
theorem BuiltFromSolved.solvedBuilt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    ∃ cert, SolvedBuilt registry l.ctx cert ∧ w = laidTrace registry l.ctx cert ∧
      rz = laidRealization registry l.ctx cert ∧
      freshUniqueB (labelsD registry w) = true ∧ nonRedundantB registry D w = true := by
  obtain ⟨cert, -, hsolved, h, rfl, rfl⟩ := hB.checked hgen
  obtain ⟨-, hfr, hnr, -⟩ := trace_of_traceFailure (traceFailure_of_firstFailure hsolved)
  exact ⟨cert, h, rfl, rfl, hfr, hnr⟩

/-- **Every slot of a solved leaf's constraints has a time point** in the realization of the
built trace: the position of its class (`SolvedForm.laidRealization_iv`). -/
theorem BuiltFromSolved.timed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    ∀ c ∈ l.ctx, ∀ t ∈ c.freeSlots, t ∈ rz.times.map Prod.fst := by
  obtain ⟨cert, -, -, rfl⟩ := hB.laid
  exact fun c hc t ht => mem_laidRealization_times (List.mem_flatMap.mpr ⟨c, hc, ht⟩)

/-- **The constraints of a context a step at their slot realizes**: its nodes, and the actions it
observes at a slot. -/
def placesAtSlots : Constraint Sig → Bool
  | .formula (.atom true (.action _ _)) => true
  | .node .. => true
  | _ => false

/-- **The trace built from a solved leaf realizes its constraints of steps and sorts**, under
the realization the construction records: a node, a premise or a conclusion at a slot, an
observed action, a fact in a state, and a sort condition (`SolvedForm.SolvedBuilt`,
`RealizationSound.lean`), whatever the providers. -/
theorem BuiltFromSolved.holdsB {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    {c : Constraint Sig} (hc : c ∈ l.ctx)
    (hk : placesAtSlots c = true ∨ ∃ cond, c = .termCondition cond)
    (π : Nat → Nat → Option (Nat × Nat)) :
    c.holdsB registry w rz.tv rz.iv π = true := by
  obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
  have htv : ∀ m ∈ c.termMetas, (laidRealization registry l.ctx cert).tv m =
      valuation registry l.ctx m := fun m hm =>
    laidRealization_tv (List.mem_flatMap.mpr ⟨c, hc, hm⟩)
  cases c with
  | formula ψ =>
      cases ψ with
      | atom pos a =>
          cases pos <;> cases a <;> first
            | exact h.holdsB_action hc
                (fun m hm => htv m (by simpa [Constraint.termMetas, NNFFormula.termMetas,
                  NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hm)) _
            | (rcases hk with hk | ⟨_, hk⟩ <;> cases hk)
      | _ => rcases hk with hk | ⟨_, hk⟩ <;> cases hk
  | termCondition cond => exact h.holdsB_termCondition hc htv _ _
  | node t n => exact h.holdsB_node hc htv _
  | edge | chain | irreducible | irreducibleAC | last | solved =>
      rcases hk with hk | ⟨_, hk⟩ <;> cases hk

/-- **An edge of a solved leaf joins two facts of one value on the built trace**: conclusion `k`
of the step at its source's time point is premise `l` of the step at its target's
(`SolvedForm.SolvedLaid.edge_facts`, from the invariant of reached contexts,
`Invariant.edgesUnified`). -/
theorem BuiltFromSolved.edge_facts {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) :
    (stepB registry w (rz.iv s) fun r ρ => stepB registry w (rz.iv t) fun r' ρ' =>
      match (conclusionsOf registry.theory r ρ)[k]?, (premisesOf registry.theory r' ρ')[i]? with
      | some f, some g => decide (f = g)
      | _, _ => false) = true := by
  have hu := hB.1.invariant.edgesUnified
  obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
  exact h.edge_facts hu he

/-- **The slots of an edge of a solved leaf have time points** (`BuiltFromSolved.timed`). -/
theorem BuiltFromSolved.edge_placed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) :
    s ∈ rz.times.map Prod.fst ∧ t ∈ rz.times.map Prod.fst :=
  ⟨hB.timed _ he s (by simp [Constraint.freeSlots, Constraint.timeMetas]),
    hB.timed _ he t (by simp [Constraint.freeSlots, Constraint.timeMetas])⟩

/-- An edge of a context with a node is followed in its expansion by the ordering it implies. -/
theorem ltIdx_mem_expand_of_edge {ctx : Ctx Sig} {s t : TimeMetaId} {k i : Nat}
    (he : Constraint.edge s k t i ∈ ctx) {u : TimeMetaId} {n : Checker.Node Sig}
    (hn : Constraint.node u n ∈ ctx) : Constraint.ltIdx s t ∈ ctx.expand := by
  unfold Ctx.expand
  have hany : ctx.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, hn, rfl⟩
  simp only [hany, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨_, he, by simp [Constraint.expandOne]⟩

/-- **An edge of a solved leaf goes forward on the built trace**: the time point of its source is
before its target's.  The leaf's expansion orders the two slots (`ltIdx_mem_expand_of_edge`), and
the layout follows the orderings of the expansion (`SolvedForm.SolvedBuilt.lt_of_tLt`). -/
theorem BuiltFromSolved.edge_lt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) : rz.iv s < rz.iv t := by
  obtain ⟨n, -, -, -, hn, -⟩ := hB.1.invariant.edgesUnified s k t i he
  obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
  exact h.lt_of_tLt (ltIdx_mem_expand_of_edge he hn)

/-- **The realization check finds a formula of the leaf true where it holds on the built
trace**: the evaluators decide every formula of a leaf the search reaches, on a model and a seed
of the scope (`Invariant.decidedFormulas`), the witness evaluator a formula whose quantifiers have its
guards (`TraceEval.evalG_of_evalT`), and the constraint evaluator a statement that no step lies
between two slots by its shape (`Witness.formulaB_of_evalT`); whatever the providers. -/
theorem BuiltFromSolved.formulas {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig}
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) {ψ : NNFFormula Sig}
    (hψ : Constraint.formula ψ ∈ l.ctx)
    (hhold : ψ.evalT registry.theory (traceOfD registry w) rz.tv rz.iv)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.formula ψ).holdsB registry w rz.tv rz.iv π = true := by
  have hd := hB.1.invariant.decidedFormulas _ hψ
  simp only [Constraint.decOK, Bool.true_and, Bool.or_eq_true] at hd
  show formulaB registry.theory (labelsD registry w) rz.tv rz.iv ψ = true
  rw [← labelsOf_traceOfD]
  exact formulaB_of_evalT hd hhold

/-- **An equation of a solved leaf holds on the built trace** under the realization: the solved
check finds its sides equal after the definitions, or as open terms (the condition on equations
and sorts), and the construction's valuation, which the realization records, gives them one
normal form (`SolvedForm.normTerm_eval_eq_of_equated`). -/
theorem BuiltFromSolved.holdsB_equation {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) {a b : Sig.GTermPattern}
    (hc : Constraint.formula (.atom true (.mEq a b)) ∈ l.ctx) (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.formula (.atom true (.mEq a b))).holdsB registry w rz.tv rz.iv π = true := by
  obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have hn := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hc rfl)
  have heq : equated registry (leafView registry l.ctx cert).defs
      ((leafView registry l.ctx cert).defs.length + 1) a b = true := by
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    simp [hne] at hn
  have hv : registry.theory.normTerm (a.eval (valuation registry l.ctx)) =
      registry.theory.normTerm (b.eval (valuation registry l.ctx)) :=
    normTerm_eval_eq_of_equated (X := l.ctx) heq
  have htv : ∀ m ∈ a.metas ++ b.metas,
      (laidRealization registry l.ctx cert).tv m = valuation registry l.ctx m :=
    fun m hm => laidRealization_tv (List.mem_flatMap.mpr ⟨_, hc, by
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
theorem OpenReachable.orderClash_eq_false {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l) :
    orderClash (readCtx l.ctx) = false := by
  have h := ho.isOpen
  cases hc : orderClash (readCtx l.ctx)
  · rfl
  · simp [searchCloses, leafCloses_eq, hc] at h

/-- **A leaf the search leaves open has no action and negated action of one value**, as the
closer `openContra`, which the search's leaf test runs (`leafCloses`), compares them: it does not
close the leaf. -/
theorem OpenReachable.openContra_eq_false {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l) :
    openContra registry (readCtx l.ctx) = false := by
  have h := ho.isOpen
  cases hc : openContra registry (readCtx l.ctx)
  · rfl
  · simp [searchCloses, leafCloses_eq, hc] at h

/-- **The formulas of a solved leaf hold on the built trace** under the realization, where the
seeded lemmas the leaf has do, and where the saturation reads a match of each of its guarded
universals at every value of the binders at which the guards hold (`SolvedForm.MatchRead`;
`SolvedForm.SolvedBuilt.evalT_formulas`, `SolvedForm.SolvedBuilt.evalT_universal`; its statements
that no step lies between two slots hold, `SolvedForm.SolvedBuilt.noneBetween`): the universals
of the leaf are guarded, or such statements (the invariant, `Invariant.guardedUniversals`), and the
leaf passes the check's conditions on formulas and on the layout
(`SolvedForm.formulas_of_leafFailure`), the search does not close it by `orderClash` or
`openContra` (`OpenReachable.orderClash_eq_false`, `OpenReachable.openContra_eq_false`), its
nodes' actions are observed at their slots (the invariant, `Invariant.actionsUnified`), no name of
the rules has a prime (`ModelScope.names`), nor one of the leaf (the invariant,
`Invariant.shape`), and every rule that logs a `KU` or a `K` logs nothing else
(`ModelScope.actionsAlone`). -/
theorem BuiltFromSolved.evalT_formulas {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hnames : registry.unprimedNamesB = true) (halone : registry.attackerActionsAloneB = true)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx l.ctx →
      ψ.evalT registry.theory (traceOfD registry w) rz.tv rz.iv)
    (hmatch : ∀ ψ g, Constraint.formula ψ ∈ readCtx l.ctx → lemmas.contains ψ = false →
      guardedOf ψ = some g → ∀ v w', GuardsHoldAt registry.theory (traceOfD registry w) g rz.tv
        rz.iv v w' → MatchRead registry (readCtx l.ctx) ψ g (apartBase l.next ψ) rz.tv rz.iv v w') :
    ∀ ψ, Constraint.formula ψ ∈ readCtx l.ctx →
      ψ.evalT registry.theory (traceOfD registry w) rz.tv rz.iv := by
  have hclash := hB.1.orderClash_eq_false
  have hopen := hB.1.openContra_eq_false
  have hu := hB.1.invariant.actionsUnified
  have hnx := hB.1.invariant.shape.unprimedNamesB
  have hguard := hB.1.invariant.guardedUniversals
  obtain ⟨hform, hlay⟩ := formulas_of_leafFailure hB.2.1
  obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
  exact h.evalT_formulas hform hlay hclash hopen hu hnames hnx halone hB.1.solved hlem
    h.noneBetween
    fun ψ hψ hl hun ha ih =>
      h.evalT_universal hform hguard hlem h.noneBetween hmatch hψ hl hun ha ih

/-- **The trace built from a solved leaf is a valid trace of the model**, on every carrier: it
replays and generates each fresh name once, which the check's last condition decides
(`SolvedForm.traceFailure`, `BuiltFromSolved.traced`).  So a lemma that holds on every valid trace
holds on it (`LemmasHold`). -/
theorem BuiltFromSolved.validTrace {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    registry.ValidTrace (traceOfD registry w) := by
  obtain ⟨hrep, hfresh, -⟩ := hB.traced
  exact ⟨traces_of_replayD hrep,
    freshUnique_of_freshUniqueB (by rw [labelsOf_traceOfD]; exact hfresh)⟩

/-- **The step from a trace that realizes a solved leaf to an attack**: the witness evaluator on
the lemma's negation, for the search from `ctx₀`, the seed of the negation of `φ`, with the
seeded lemmas `lemmas`.  The statements from a seed take it as a hypothesis, since they do not
relate the seed to the lemma; for the seed of a lemma it is proved (`EvaluatorGap.of_certifySeed`),
and the statement about the lemma does not take it (`certify_never_stuck`). -/
structure EvaluatorGap (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig)
    (φ : TraceFormula Sig) : Prop where
  /-- **A trace that realizes the seed, its last positions aside, satisfies the lemma's negation,
  as the witness evaluator finds** (`Witness.satisfiesB`), the last part of the witness check
  `certify` has the kernel run.  The built trace realizes the leaf but its last position (the gaps
  of the construction), and so the seed but its last position: every case of a reduction keeps its
  context, under the same valuations but at a dropped definition's metavariable and a renamed
  slot whose equation went (proved: `Reached.holds_seed_withoutLast`, so the built trace
  passes the check, `BuiltFromSolved.violates`).  Only the step case of an induction has a last
  position; the seed of a lemma has none.  The seed `ctx₀` of the statements
  from a seed is any context, so they take this as a hypothesis.  For the context `certify`
  searches from (`Seed.certifySeed`: the seed of the lemma, `Seed.seedOf φ`, with the reused
  lemmas seeded into it), it is proved where the lemma is closed and the witness evaluator decides
  its negation (`EvaluatorGap.of_certifySeed`): a trace that realizes the seed of a closed lemma
  violates it (`Seed.violates_of_seedOf`), and the evaluator finds a negation it decides true
  where it holds (`TraceEval.evalG_of_evalT`). -/
  seedNegation : ∀ dt, registry.ValidTrace dt → CtxRealized registry dt ctx₀.withoutLast →
    satisfiesB registry.theory (TraceEval.labelsOf dt) φ.neg = true

/-- **A provider assignment that names the providers of the leaf's edges**, at the time points
the realization `rz` gives their slots: `π` gives premise `i` of the step at an edge's target
conclusion `k` of the step at its source. -/
def EdgesProvided (ctx : Ctx Sig) (rz : Realization Sig) (π : Nat → Nat → Option (Nat × Nat)) :
    Prop :=
  ∀ s k t i, Constraint.edge s k t i ∈ ctx → π (rz.iv t) i = some (rz.iv s, k)

/-- **An edge of a solved leaf holds on the built trace** under the realization, with a provider
assignment that names the providers of the leaf's edges (`EdgesProvided`): it goes forward
(`BuiltFromSolved.edge_lt`), and its two facts are one (`BuiltFromSolved.edge_facts`). -/
theorem BuiltFromSolved.holdsB_edge {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : EdgesProvided l.ctx rz π)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.edge s k t i ∈ l.ctx) :
    (Constraint.edge s k t i).holdsB registry w rz.tv rz.iv π = true := by
  have hlt := hB.edge_lt hgen hc
  simp only [Constraint.holdsB, edgeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hlt, hπ s k t i hc⟩, hB.edge_facts hgen hc⟩

/-- **A chain of a solved leaf that has ended holds on the built trace**: the leaf has the edge
from its start to its end, which holds (`BuiltFromSolved.holdsB_edge`), and a chain holds where
the end's provider is its start (`pathB`). -/
theorem BuiltFromSolved.holdsB_chain_of_edge {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : EdgesProvided l.ctx rz π)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k t i ∈ l.ctx) :
    (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv π = true := by
  have h := hB.holdsB_edge hgen hπ he
  simp only [Constraint.holdsB] at h ⊢
  simp only [pathB, h, Bool.true_or]

/-! ## A chain that was unfolded -/

section Paths

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {w : List (StepD Sig)}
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
  cases F <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms] at h ⊢

/-- The evaluation of a `KD` pattern is a `KD` fact. -/
theorem evalT_KD (T : GTheory Sig) (p : Sig.GTermPattern) (tv : Sig.TermValuation) :
    ∃ m, (GFactPattern.KD p).evalT T tv = .KD m := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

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
theorem deconKdAt?_of_link {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {w : List (StepD Sig)} {i k d l : Nat}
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
theorem stepB_rule {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {w : List (StepD Sig)} {k : Nat}
    {R : GLawfulProtocolRule Sig} {b : GLawfulProtocolRule Sig → Sig.TermValuation → Bool}
    (h : stepB registry w k (fun r ρ => decide (r = R) && b r ρ) = true) :
    ∀ p, (instances registry w)[k]? = some p → p.1 = R := by
  intro p hp
  unfold stepB at h
  rw [hp] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- A test at position `k` that holds reads a step of the witness. -/
theorem lt_of_stepB {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {w : List (StepD Sig)} {k : Nat}
    {test : GLawfulProtocolRule Sig → Sig.TermValuation → Bool}
    (h : stepB registry w k test = true) : k < (instances registry w).length := by
  unfold stepB at h
  split at h
  · rename_i p hp
    exact (List.getElem?_eq_some_iff.mp hp).1
  · cases h

/-- **The step a chain of a solved leaf starts at is of a rule a chain starts at**, on the built
trace: the leaf records it as a node there (`ChainStarts`), and the node holds. -/
theorem BuiltFromSolved.chainStartRule {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) (hstarts : ChainStarts l.ctx)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.chain s k t i ∈ l.ctx) :
    ∀ p, (instances registry w)[rz.iv s]? = some p → ChainStartRule p.1 := by
  obtain ⟨n, hn, hr⟩ := hstarts s k t i hc
  have h := hB.holdsB hgen hn (.inl rfl) (fun _ _ => none)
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
    [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) (hstarts : ChainStarts l.ctx)
    {s : TimeMetaId} {k : Nat} {d : TimeMetaId} {kd : Nat} {t : TimeMetaId} {i : Nat}
    (he : Constraint.edge s k d kd ∈ l.ctx) (hcs : Constraint.chain s k t i ∈ l.ctx)
    (hcd : Constraint.chain d 0 t i ∈ l.ctx) :
    deconKdAt? registry w (rz.iv d) = some kd :=
  deconKdAt?_of_link (hB.chainStartRule hgen hstarts hcs) (hB.chainStartRule hgen hstarts hcd)
    (hB.edge_facts hgen he)

/-- A chain the expansion has unfolded is unfolded in the context: its edges and chains are the
context's. -/
theorem chainUnfolded_of_readCtx_eq_true {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} (h : chainUnfolded (readCtx ctx) s k t l = true) :
    chainUnfolded ctx s k t l = true := by
  unfold chainUnfolded at h ⊢
  simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with h | ⟨c, hc, hcm⟩
  · exact .inl (List.contains_iff_mem.mpr
      (AttackerMoves.edge_mem_readCtx.mp (List.contains_iff_mem.mp h)))
  · right
    cases c with
    | edge s' k' d l' =>
        refine ⟨_, AttackerMoves.edge_mem_readCtx.mp hc, ?_⟩
        simp only [Bool.and_eq_true] at hcm ⊢
        exact ⟨hcm.1, List.contains_iff_mem.mpr
          (AttackerMoves.chain_mem_readCtx.mp (List.contains_iff_mem.mp hcm.2))⟩
    | _ => simp at hcm

/-- **Every chain of a solved leaf has ended or was unfolded** (`chainUnfolded`): a solved leaf
has no open goal (`openGoals_eq_nil`).  The condition on attacker facts reads every other chain as
open (`chainSettled`), but, where the criteria order deconstruction before construction, one that
starts at a message variable (`chainWaits`), whose start the condition on deconstruction before
construction reads as a `KD` of a message variable (`orderGoals`).  So a solved leaf has no chain
that waits at a variable, as Tamarin's solved systems have none (`hasForbiddenChain`). -/
theorem chainUnfolded_of_solved {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (hsolved : leafFailure registry D lemmas l = .ok none)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.chain s k t i ∈ l.ctx) : chainUnfolded l.ctx s k t i = true := by
  obtain ⟨cert, hff⟩ : ∃ cert, firstFailure registry D lemmas l.ctx cert l.next = none := by
    unfold leafFailure at hsolved
    cases hcert : certificate registry l with
    | error e => rw [hcert] at hsolved; cases hsolved
    | ok cert =>
        rw [hcert] at hsolved
        simp only [Except.map, Except.ok.injEq] at hsolved
        exact ⟨cert, hsolved⟩
  have hg := openGoals_eq_nil hff
  simp only [SolvedForm.openGoals, List.append_eq_nil_iff] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hatt⟩, -⟩, -⟩, -⟩, hord⟩ := hg
  have hcr : Constraint.chain s k t i ∈ readCtx l.ctx := Ctx.mem_expand_of_mem hc rfl
  -- the condition on attacker facts finds the chain settled
  have hset : chainSettled D.kdBeforeKu
      (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)) (readCtx l.ctx) s k t i = true := by
    unfold attackerGoals at hatt
    simp only [List.append_eq_nil_iff] at hatt
    have := List.flatMap_eq_nil_iff.mp hatt.1 _ hc
    by_contra hns
    simp only [Bool.not_eq_true] at hns
    simp [hns] at this
  unfold chainSettled at hset
  rcases Bool.or_eq_true_iff.mp hset with hu | hw
  · exact chainUnfolded_of_readCtx_eq_true hu
  · -- a chain that waits at a variable: its start is a goal of the last condition
    exfalso
    obtain ⟨hk, hw⟩ := Bool.and_eq_true_iff.mp hw
    unfold orderGoals at hord
    simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.append_eq_nil_iff] at hord
    have := List.filterMap_eq_nil_iff.mp hord.2 _ hcr
    simp only [Option.map_eq_none_iff] at this
    rw [this] at hw
    cases hw

/-- **Every chain of a context without an open goal has ended or was unfolded**, as of a solved
leaf (`chainUnfolded_of_solved`), for a context that fails only the check's last condition too
(`conditions_of_firstFailure_trace`). -/
theorem chainUnfolded_of_openGoals {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    (hg : SolvedForm.openGoals registry D lemmas ctx cert next = [])
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.chain s k t i ∈ ctx) : chainUnfolded ctx s k t i = true := by
  simp only [SolvedForm.openGoals, List.append_eq_nil_iff] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hatt⟩, -⟩, -⟩, -⟩, hord⟩ := hg
  have hcr : Constraint.chain s k t i ∈ readCtx ctx := Ctx.mem_expand_of_mem hc rfl
  have hset : chainSettled D.kdBeforeKu
      (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) s k t i = true := by
    unfold attackerGoals at hatt
    simp only [List.append_eq_nil_iff] at hatt
    have := List.flatMap_eq_nil_iff.mp hatt.1 _ hc
    by_contra hns
    simp only [Bool.not_eq_true] at hns
    simp [hns] at this
  unfold chainSettled at hset
  rcases Bool.or_eq_true_iff.mp hset with hu | hw
  · exact chainUnfolded_of_readCtx_eq_true hu
  · exfalso
    obtain ⟨hk, hw⟩ := Bool.and_eq_true_iff.mp hw
    unfold orderGoals at hord
    simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.append_eq_nil_iff] at hord
    have := List.filterMap_eq_nil_iff.mp hord.2 _ hcr
    simp only [Option.map_eq_none_iff] at this
    rw [this] at hw
    cases hw

/-- **A chain of a solved leaf holds on the built trace**, where some assignment names the
providers of the leaf's edges: it has ended or was unfolded (`chainUnfolded_of_solved`); the edge
from its start goes forward into the `KD` premise of a deconstruction step
(`BuiltFromSolved.deconKdAt?_of_unfolding`), and the chain from that step's conclusion holds, by
induction along the unfoldings, each of which starts at a later step; a chain that has ended
holds with its edge (`BuiltFromSolved.holdsB_chain_of_edge`). -/
theorem BuiltFromSolved.holdsB_chain {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) (hstarts : ChainStarts l.ctx)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : EdgesProvided l.ctx rz π)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {i : Nat}
    (hc : Constraint.chain s k t i ∈ l.ctx) :
    (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv π = true := by
  suffices H : ∀ m s k, (instances registry w).length - rz.iv s = m →
      Constraint.chain s k t i ∈ l.ctx →
      (Constraint.chain s k t i).holdsB registry w rz.tv rz.iv π = true from H _ s k rfl hc
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s k hm hc
    cases hu : chainUnfolded l.ctx s k t i
    · rw [chainUnfolded_of_solved hB.2.1 hc] at hu
      cases hu
    · unfold chainUnfolded at hu
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at hu
      rcases hu with he | ⟨c, hcm, hcp⟩
      · exact hB.holdsB_chain_of_edge hgen hπ he
      · cases c with
        | edge s' k' d kd =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcp
            obtain ⟨⟨hs, hk⟩, hcd⟩ := hcp
            subst hs hk
            have hlt := hB.edge_lt hgen hcm
            have hedgeB := hB.holdsB_edge hgen hπ hcm
            have hkd := hB.deconKdAt?_of_unfolding hgen hstarts hcm hc hcd
            have hlen : rz.iv s' < (instances registry w).length := by
              have := hedgeB
              simp only [Constraint.holdsB, edgeB, Bool.and_eq_true] at this
              exact lt_of_stepB this.2
            have htail := ih _ (by omega) d 0 rfl hcd
            simp only [Constraint.holdsB] at htail hedgeB ⊢
            exact pathB_fuel _ _ _ (pathB_through hedgeB hkd _ _ _ htail)
        | _ => simp at hcp

/-- **The saturation reads a match of a guarded universal of a solved leaf at every value of its
binders at which its guards hold on the built trace** (`MatchRead`): the leaf observes each action
guard's action at a slot of its binder's time point (`SolvedForm.SolvedBuilt.guardsObservedAt`:
the guards are no built-in `Fresh`, the invariant's `GuardedUniversals`, and a step of the built
trace that logs another action is a node's, whose actions the leaf observes at its slot, the
invariant's `ActionsUnified`, or the step of a class without a node, which logs the one `KU` the
leaf observes there, every rule that logs a `KU` logging nothing else), so the matcher
finds the match there and the checker reads the instance there
(`SolvedForm.matchRead_of_guardsObserved_any`): over a structural carrier syntactically; over any
other modulo the theory, where the carrier is generic (`hgen`), invents no name (`hK`) and
normalizes a term without destructors into one at its arities (`hL`), the universal binds each
binder at argument-wise positions of the guard that binds it (the invariant's `guardsArgwise`, from
the scope's `SeedScope.guardsArgwise`); the saturation renames the universal's binders apart from
every variable of the leaf, which the leaf's supply bounds (`SearchReachable.bounds`), so no binder
it matches is a variable of the leaf.  It reads neither that normalization commutes with every
constructor nor that the carrier is argument-wise at every constructor, and the leaf's
construction (`solvedBuilt`) reads of the carrier only that it is generic. -/
theorem BuiltFromSolved.matchRead {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (halone : registry.attackerActionsAloneB = true)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz)
    (hfaith : OpenNamesFaithful registry l.ctx) {ψ : NNFFormula Sig} {g : Guarded Sig}
    (hψ : Constraint.formula ψ ∈ readCtx l.ctx) (hg : guardedOf ψ = some g)
    {v : TermMetaId → Sig.GTerm} {w' : TimeMetaId → Nat}
    (hG : GuardsHoldAt registry.theory (traceOfD registry w) g rz.tv rz.iv v w') :
    MatchRead registry (readCtx l.ctx) ψ g (apartBase l.next ψ) rz.tv rz.iv v w' := by
  have hinv := hB.1.invariant
  -- the supply of the leaf bounds its variables, so the saturation's renamed binders are none
  have hk : ∀ m ∈ l.ctx.flatMap Constraint.termMetas, m.val < apartBase l.next ψ :=
    fun m hm => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (metaCeil_gt hm)
      hB.1.reachable.bounds.1) (Nat.le_max_left _ _)
  obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
  obtain ⟨slot, hobs⟩ := h.guardsObservedAt hinv.actionsUnified halone
    (guards_of_guardedUniversals hinv.guardedUniversals hψ hg) (binders_of_guardedOf hg).2.2 hG
  exact matchRead_of_guardsObserved_any hgen hK hL hinv.shape hfaith
    (fun m hm => laidRealization_tv hm) hψ hg
    (argwiseB_of_guardsArgwiseIn hinv.guardsArgwise hψ hg) hk hG
    (fun a b ha hb he => by
      simp only [sameSlot, Bool.or_eq_true, beq_iff_eq]
      exact .inr ((laidRealization_iv_eq_iff ha hb).mp he)) hobs

/-- `edgeUniqueMoves` proposes `edgeUnique` moves only. -/
theorem eq_edgeUnique_of_mem_edgeUniqueMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ edgeUniqueMoves ctx) : ∃ e₁ e₂, r = .edgeUnique e₁ e₂ := by
  unfold edgeUniqueMoves at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · obtain ⟨⟨⟨s, k, t, l⟩, ⟨s', k', t', l'⟩⟩, -, he⟩ := List.mem_filterMap.mp h
    dsimp only at he
    split at he
    · split at he
      · cases he
      · cases he; exact ⟨_, _, rfl⟩
    · split at he
      · cases he; exact ⟨_, _, rfl⟩
      · cases he

/-- **What the check's condition on supplies gives**: every premise position has an edge, edge
uniqueness has nothing left, and no fresh name is generated twice. -/
theorem supplies_of_supplyFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {cert : Certificate Sig} (hsup : supplyFailure (leafView registry X cert) X = none) :
    unsuppliedOccurrences X = [] ∧ edgeUniqueMoves X = [] ∧
      freshGoals (leafView registry X cert) = [] := by
  unfold supplyFailure supplyGoals at hsup
  simp only [Option.map_eq_none_iff, List.head?_eq_none_iff, List.append_eq_nil_iff] at hsup
  obtain ⟨⟨hu, hs⟩, hf⟩ := hsup
  refine ⟨?_, ?_, hf⟩
  · unfold unsuppliedGoals at hu
    simpa using hu
  · unfold sharedEdgeGoals at hs
    rw [List.filterMap_eq_nil_iff] at hs
    cases hm : edgeUniqueMoves X with
    | nil => rfl
    | cons r rs =>
        exfalso
        have hr : r ∈ edgeUniqueMoves X := by rw [hm]; exact List.mem_cons_self ..
        obtain ⟨e₁, e₂, rfl⟩ := eq_edgeUnique_of_mem_edgeUniqueMoves hr
        simpa using hs _ hr

/-- **The merge moves are done where the check's condition on them holds.** -/
theorem mergeMoves_nil_of_mergeFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {X : Ctx Sig} {v : View Sig}
    (hmerge : mergeFailure registry D v X (Resolved.of registry (readCtx X)) = none) :
    mergeMoves registry D X (Resolved.of registry (readCtx X)) = [] := by
  rw [mergeFailure_eq] at hmerge
  have hm := Option.map_eq_none_iff.mp hmerge
  cases h' : (mergeMoves registry D X (Resolved.of registry (readCtx X))).head? with
  | none => exact List.head?_eq_none_iff.mp h'
  | some r => rw [h'] at hm; cases hm

/-- **The merges are done where the check's condition on them holds** and the criteria merge two
loggings of one `KU`: on every carrier, the merges compare the logged terms after the definitions
in normal form (`Resolved.loggedN`). -/
theorem mergePairs_nil_of_mergeFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {X : Ctx Sig} {cert : Certificate Sig} (hku : D.kuUnique = true)
    (hmerge : mergeFailure registry D (leafView registry X cert) X
      (Resolved.of registry (readCtx X)) = none) :
    mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [] := by
  have hmm := mergeMoves_nil_of_mergeFailure hmerge
  unfold mergeMoves at hmm
  simp only [hku, ↓reduceIte, List.append_eq_nil_iff, List.map_eq_nil_iff] at hmm
  exact hmm.1

/-- **The orderings of deconstruction before construction are done where the check's condition
on them holds**, for criteria that order deconstruction first. -/
theorem kdBeforeKuMoves_nil_of_orderFailure {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig}
    (hen : D.kdBeforeKu = true) (h : orderFailure registry D v ctx r = none) :
    kdBeforeKuMoves registry D ctx r = [] := by
  rw [orderFailure_eq] at h
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  exact List.head?_eq_none_iff.mp
    (Option.map_eq_none_iff.mp (orElse_eq_none_left (Option.map_eq_none_iff.mp h)))

/-- **The eager splits are done where the check's condition on them holds.** -/
theorem eagerSplitMoves_nil_of_pairingFailure {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {X : Ctx Sig}
    (hpair : pairingFailure registry D (readCtx X) (Resolved.of registry (readCtx X)) = none) :
    eagerSplitMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [] := by
  rw [pairingFailure_eq] at hpair
  split at hpair
  · rename_i hemp
    unfold eagerSplitMoves
    simp [hemp]
  · exact List.head?_eq_none_iff.mp (Option.map_eq_none_iff.mp hpair)

/-- **The leaf's edges name the providers of a provider assignment of the built trace**, at the
time points the realization gives their slots: the providers the construction reads off the leaf
(`SolvedForm.laidRealization`) are a provider assignment (`SolvedForm.SolvedLaid.providers`), and
they name every edge's source (`SolvedForm.SolvedLaid.edgesProvided`).  Their hypotheses are the
check's conditions and the invariant's fields, at a solved leaf: every premise with an edge, no two
edges that edge uniqueness makes one, every `KD` premise of a node with an edge, since a chain of
a solved leaf has ended or was unfolded (`SolvedForm.SolvedLaid.kdSupplied`), and the classes
without a node supplied by the criteria's split and the steps in front
(`SolvedForm.SolvedLaid.steplessSupplied`), where the merges are done and the criteria have no
union elements (`AnyCriteriaScope.builtin`).  The supply compares terms in normal form, as the
merges do: it reads of the carrier that it invents no name (`hK`), normalizes a term without
destructors into one at its arities (`hL`), and is argument-wise at the heads the criteria split
(`hsplitA`); the leaf's construction (`checked`) reads only that it is generic (`hgen`). -/
theorem BuiltFromSolved.edgeProviders {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsplitA : SolvedForm.SplitArgwise registry D) (S : AnyCriteriaScope registry D ctx₀)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    ∃ π₀, Providers (traceOfD registry w) π₀ ∧
      ∀ s k t i, Constraint.edge s k t i ∈ l.ctx → s ∈ rz.times.map Prod.fst →
        t ∈ rz.times.map Prod.fst → π₀ (rz.iv t) i = some (rz.iv s, k) := by
  have M := S.model
  have hinv := hB.1.invariant
  have hsolved := hB.2.1
  obtain ⟨cert, -, hff, h, rfl, rfl⟩ := hB.checked hgen
  simp only [firstFailure, firstOf_cons_eq_none] at hff
  obtain ⟨-, -, -, -, hsup, -, hexpl, -, ⟨hpair, hmerge, -⟩, -⟩ := hff
  obtain ⟨hunsup, hshared, -⟩ := supplies_of_supplyFailure hsup
  have hsplits := eagerSplitMoves_nil_of_pairingFailure hpair
  have hmerges := mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge
  -- the model's attacker
  have hkc := GRuleRegistry.kuConcluded_of_B M.kuConcluded
  have hkl := GRuleRegistry.kuLogged_of_B M.kuLogged
  have hfrfr := GRuleRegistry.frOnlyFromFr_of_B M.frOnlyFromFr
  have hfaith : OpenNamesFaithful registry l.ctx :=
    openNamesFaithful_of_unprimedNamesB M.names hinv.shape.unprimedNamesB
  have hu := hinv.edgesUnified
  -- every `KD` premise of a node has an edge, and the classes without a node are supplied
  have hKD := h.toSolvedLaid.kdSupplied hu (fun _ _ _ _ hc => chainUnfolded_of_solved hsolved hc)
    hexpl
  have hSL := h.toSolvedLaid.steplessSupplied hfaith hK hL hinv.actionsUnified hu hmerges hunsup
    hfrfr hkl hkc hinv.nodesOfRegistry hexpl S.builtin.unions hsplitA hsplits
  exact ⟨_, h.toSolvedLaid.providers hu hunsup hshared hinv.kuPremisesLogged hkc hKD hSL,
    fun s k t i he _ _ => h.toSolvedLaid.edgesProvided hu hshared he⟩

/-- **The trace built from a solved leaf realizes the leaf, but its last position,** under the
realization the construction records (`Witness.realizesB`), with the provider assignment the
construction reads off the leaf, which names the providers of the leaf's edges
(`BuiltFromSolved.edgeProviders`): its steps, the facts it records next to them, observed actions
and sort conditions are proved (`BuiltFromSolved.holdsB`), so are its edges, and its chains, every
one of which has ended or was unfolded (`BuiltFromSolved.holdsB_edge`,
`BuiltFromSolved.holdsB_chain`), and that its formulas are found true where they hold
(`BuiltFromSolved.formulas`); the seeded lemmas hold on the built trace, a valid trace
(`LemmasHold`, `BuiltFromSolved.validTrace`), and its normal-form conditions hold where the
carrier keeps a normal application under renaming at their heads (`NormalHeadsKept`;
`SolvedForm.SolvedPre.holdsB_irreducible`, `SolvedForm.SolvedPre.holdsB_irreducibleAC`), as it
does vacuously at a leaf without one.  On a model and a seed of the scope, over any criteria that
include the built-in ones, and a carrier that is generic (`hgen`), invents no name (`hK`),
normalizes a term without destructors into one at its arities (`hL`) and is argument-wise at the
heads the criteria split (`hsplitA`).  It reads neither that normalization commutes with every
constructor nor that the carrier is argument-wise at every constructor. -/
theorem BuiltFromSolved.realizesB {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsplitA : SolvedForm.SplitArgwise registry D)
    (hnf : NormalHeadsKept registry l.ctx)
    (S : AnyCriteriaScope registry D ctx₀)
    (hlem : LemmasHold registry lemmas)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    ∃ π, Providers (traceOfD registry w) π ∧
      realizesB registry w rz.tv rz.iv π (l.ctx.withoutLast.filter fun c => !c.isSolved) = true := by
  have hinv := hB.1.invariant
  have hfaith : OpenNamesFaithful registry l.ctx :=
    openNamesFaithful_of_unprimedNamesB S.model.names hinv.shape.unprimedNamesB
  obtain ⟨π, hπ, hfix⟩ := hB.edgeProviders hgen hK hL hsplitA S
  have hedges : EdgesProvided l.ctx rz π := fun s k t i hc =>
    hfix s k t i hc (hB.edge_placed hc).1 (hB.edge_placed hc).2
  refine ⟨π, hπ, List.all_eq_true.mpr fun c hcl => ?_⟩
  obtain ⟨hcl, hs⟩ := List.mem_filter.mp hcl
  obtain ⟨hc, hl⟩ := Ctx.mem_withoutLast.mp hcl
  cases c with
  | solved _ => simp [Constraint.isSolved] at hs
  | formula ψ =>
      exact hB.formulas hc (hB.evalT_formulas hgen S.model.names S.model.actionsAlone
        (fun ψ hψ _ => hlem ψ hψ _ hB.validTrace rz.tv rz.iv)
        (fun ψ g hψ _ hg v w' hG => hB.matchRead hgen hK hL
          S.model.actionsAlone hfaith hψ hg hG) ψ
        (Ctx.mem_expand_of_mem hc rfl)) π
  | edge s k t i => exact hB.holdsB_edge hgen hedges hc
  | chain s k t i => exact hB.holdsB_chain hgen hinv.chainStarts hedges hc
  | irreducible p =>
      obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
      obtain ⟨f, ps, rfl, hps⟩ := hinv.normalConditions.applied (.inl hc)
      exact h.holdsB_irreducible hfaith hc hps (hnf.1 f ps hc)
        (fun m hm => laidRealization_tv (List.mem_flatMap.mpr ⟨_, hc, hm⟩)) _ _ _
  | irreducibleAC p =>
      obtain ⟨cert, h, rfl, rfl, -⟩ := hB.solvedBuilt hgen
      obtain ⟨f, ps, rfl, hps⟩ := hinv.normalConditions.applied (.inr hc)
      exact h.holdsB_irreducibleAC hfaith hc hps (hnf.2 f ps hc)
        (fun m hm => laidRealization_tv (List.mem_flatMap.mpr ⟨_, hc, hm⟩)) _ _ _
  | last s => cases hl
  | termCondition cond => exact hB.holdsB hgen hc (.inr ⟨cond, rfl⟩) π
  | _ => exact hB.holdsB hgen hc (.inl rfl) π

/-- **The trace built from a solved leaf is a valid trace that realizes the leaf, but its last
position** (`BuiltFromSolved.realizesB`, `BuiltFromSolved.validTrace`), over a carrier that is
generic, invents no name, has the construction laws and is argument-wise at the heads the criteria
split.
Only the step case of an induction has a last position, and the trace need not end there. -/
theorem BuiltFromSolved.realized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsplitA : SolvedForm.SplitArgwise registry D)
    (hnf : NormalHeadsKept registry l.ctx)
    (S : AnyCriteriaScope registry D ctx₀)
    (hlem : LemmasHold registry lemmas)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    CtxRealized registry (traceOfD registry w) l.ctx.withoutLast := by
  obtain ⟨π, hπ, hreal⟩ := hB.realizesB hgen hK hL hsplitA hnf S hlem
  -- every constraint but the records of opened existentials, by the evaluator
  have hrest : ∀ c ∈ l.ctx.withoutLast, c.isSolved = false →
      c.holds registry (traceOfD registry w) rz.tv rz.iv π := fun c hc hs =>
    Constraint.holds_of_holdsB (List.all_eq_true.mp hreal c (List.mem_filter.mpr ⟨hc, by simp [hs]⟩))
  refine ⟨rz.tv, rz.iv, π, hπ, fun c hc => ?_⟩
  cases hs : c.isSolved
  · exact hrest c hc hs
  -- a record says its existential where the less nested formulas and the sort conditions hold
  cases c with
  | solved ψ =>
      obtain ⟨hc', -⟩ := Ctx.mem_withoutLast.mp hc
      exact (solvedBy_of_mem hB.1.solved hc').2 _ _ _
        (fun χ hχ _ => hrest _ (Ctx.mem_withoutLast.mpr ⟨hχ, rfl⟩) rfl)
        fun d hd => hrest _ (Ctx.mem_withoutLast.mpr ⟨hd, rfl⟩) rfl
  | _ => simp [Constraint.isSolved] at hs

/-! ## The heads of a reached leaf's conditions

Every graph source the scope admits brings its normal-form conditions at heads where the carrier
keeps a normal application under renaming, or at the heads of its goal's own conditions
(`GraphSource.HeadsKept`), over a carrier with the certificate's laws: an entry of a source table,
or of a table of premise goals, of the scope by its certificate (`TableScope.headsKept`,
`PremiseTableScope.headsKept`), and every other source by its own proof, which the scope asks of
it (`GraphSource.KeepsInvariant.headsKept`, `GraphSource.PremiseKeepsInvariant.headsKept`).  So a
leaf the search reaches has its conditions at such heads (`OpenReachable.normalHeadsKept`), from
the scope and the certificate alone. -/

/-- **The normal-form conditions of a leaf the search reaches and leaves open are at heads where
the carrier keeps a normal application under renaming** (`NormalHeadsKept`), on a model and a seed
of the scope, whatever the criteria, over a carrier whose tables have their laws, with the shape
law, and with the law at the heads of its tables' normal-form patterns (the certificate's
`tables`, `search` and `heads`): every graph source of the scope brings its conditions at such
heads or at its goal's (`GraphSource.InScope.headsKept`), an entry of the model's tables by its
certificate (`TableScope.headsKept`, `PremiseTableScope.headsKept`) and every other source by the
scope's obligation; the seed has none, a split by variants writes them at the heads of the
tables' normal-form patterns, and the search marks a construction node only in a plan that closes
the leaf (`SearchReachable.normalHeadsKept`).  So the trace read off a solved leaf meets its
normal-form conditions (`BuiltFromSolved.realizesB`) without a fact of the carrier but its
certificate, and without a hypothesis on the graph sources beyond the scope. -/
theorem OpenReachable.normalHeadsKept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} (ht : TableLaws registry) (hs : SearchFacts registry)
    (hT : registry.theory.TableHeadsKept) (S : AnyCriteriaScope registry D ctx₀)
    (hl : OpenReachable registry D ctx₀ l) : NormalHeadsKept registry l.ctx :=
  SearchReachable.normalHeadsKept ht hT
    (fun g hg => (S.model.inScope ht.invariantOnReached g hg).headsKept ht hT)
    (SearchNamesUnprimed.of_scope ht.invariantOnReached hs S)
    (fun p => ⟨fun h => by
        have := List.all_eq_true.mp S.seed.formulas _ h
        simp [Constraint.isFormula, Constraint.isLast] at this,
      fun h => by
        have := List.all_eq_true.mp S.seed.formulas _ h
        simp [Constraint.isFormula, Constraint.isLast] at this⟩)
    hl.reachable

/-- **Every normal-form condition of a leaf the search reaches and leaves open is at a head a split
by variants writes, or at one a graph source of the data brings of its own**
(`SearchReachable.normalOrigins`), from every seed of the scope, over a carrier with the
certificate's laws: every graph source the scope admits brings its conditions at heads where the
law holds or at its goal's (`GraphSource.InScope.headsKept`). -/
theorem OpenReachable.normalOrigins {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} (ht : TableLaws registry) (hs : SearchFacts registry)
    (hT : registry.theory.TableHeadsKept) (S : AnyCriteriaScope registry D ctx₀)
    (hl : OpenReachable registry D ctx₀ l) :
    (normalOriginInv registry.theory D.graphSources []).Holds l.ctx :=
  SearchReachable.normalOrigins ht
    (fun g hg => (S.model.inScope ht.invariantOnReached g hg).headsKept ht hT)
    (SearchNamesUnprimed.of_scope ht.invariantOnReached hs S)
    (fun p => ⟨fun h => by
        have := List.all_eq_true.mp S.seed.formulas _ h
        simp [Constraint.isFormula, Constraint.isLast] at this,
      fun h => by
        have := List.all_eq_true.mp S.seed.formulas _ h
        simp [Constraint.isFormula, Constraint.isLast] at this⟩)
    hl.reachable

/-- **The trace read off a solved leaf realizes the leaf, but its last position**, on a model and a
seed of the scope over any criteria, over the certificate's carrier: by the proof over the
certificate's laws (`BuiltFromSolved.realized`, with `OpenReachable.normalHeadsKept` for the
normal-form conditions), or, at a residual case (`RealizedResidual`), by the certificate's gap
`CarrierGaps.realized`. -/
theorem CarrierCertificate.builtRealized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (C : CarrierCertificate registry) (S : AnyCriteriaScope registry D ctx₀)
    (hlem : LemmasHold registry lemmas) (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    CtxRealized registry (traceOfD registry w) l.ctx.withoutLast := by
  rcases RealizedResidual.or_apart registry D with hr | ⟨hL, hS⟩
  · exact C.realized S hlem hB hr
  · exact hB.realized C.generic C.names hL hS
      (OpenReachable.normalHeadsKept C.tables C.search C.heads S hB.1) S hlem

/-- **The built trace satisfies the lemma's negation, as the witness evaluator finds**, where a
trace that realizes the seed, its last positions aside, does (`EvaluatorGap.seedNegation`): the
built trace realizes the leaf but its last position (`CarrierCertificate.builtRealized`: the
certificate's laws, and `CarrierGaps.realized` at a residual case), so it realizes the seed but its
last position
(`CarrierCertificate.seedRealized`, `Reached.holds_seed_withoutLast`), and it is a
valid trace (`BuiltFromSolved.validTrace`). -/
theorem BuiltFromSolved.violates {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig} {l : OpenLeaf Sig}
    {w : List (StepD Sig)} {rz : Realization Sig} (C : CarrierCertificate registry)
    (S : AnyCriteriaScope registry D ctx₀)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    (hB : BuiltFromSolved registry D lemmas ctx₀ l w rz) :
    satisfiesB registry.theory (labelsD registry w) φ.neg = true := by
  obtain ⟨tv, iv, π, hπ, hreal⟩ := C.builtRealized S hlem hB
  obtain ⟨tv', iv', hseed⟩ := C.seedRealized _
    (hB.1.reachable.reached (SearchNamesUnprimed.of_scope C.invariant C.search S))
    fun c hc hl => hreal c (Ctx.mem_withoutLast.mpr ⟨hc, hl⟩)
  rw [← labelsOf_traceOfD]
  exact eval.seedNegation _ hB.validTrace
    ⟨tv', iv', π, hπ, fun c hc => have h := Ctx.mem_withoutLast.mp hc; hseed c h.1 h.2⟩

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A solved leaf yields an attack, whatever the criteria on top of the built-in ones.**  At a leaf the search reaches
from `ctx₀`, the seed of the negation of the lemma `φ`, and leaves open, and that passes the
solved check, the construction builds a trace and its realization (`SolvedForm.build`,
`buildRealized`); the trace passes the witness check against `φ`'s negation, the Boolean the
kernel evaluates before `certify` reports an attack over criteria `Witness.nonRedundantB` does
not decide (`Wanted.accepts`); and it is a valid trace that realizes the leaf.  So the lemma is
false over every trace (`Witness.not_holds_of_check`), and, where the bridge applies, over the
traces any criteria keep (`SearchReachable.not_holds_of_solved_anyCriteria`).

The general form: the scope asks of the criteria the search runs with only that they include
the built-in ones and no union elements (`AnyCriteriaScope`, `BuiltinIncluded`), so it is the
statement for models whose further criteria `Witness.nonRedundantB` does not decide (normal
deduction and normal construction for Diffie–Hellman and xor, commutative deconstruction), once
their carriers are in the scope.  Where the criteria are the built-in ones (`Scope`), the strong
form, `SearchReachable.attack_of_solved`, also gives that they keep the trace.  Proved from the
scope over any criteria and the gap of the evaluator (`EvaluatorGap`), as the strong form. -/
theorem SearchReachable.attack_of_solved_anyCriteria {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    (C : CarrierCertificate registry) (S : AnyCriteriaScope registry D ctx₀)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l)
    (hopen : searchCloses registry D l.next l.ctx = false)
    (hsolved : leafFailure registry D lemmas l = .ok none) :
    ∃ w rz, build registry l = .ok w ∧ buildRealized registry l = .ok (w, rz) ∧
      check registry φ.neg w = true ∧
      ∃ dt, registry.ValidTrace dt ∧ CtxRealized registry dt l.ctx.withoutLast := by
  obtain ⟨hb, hbr⟩ := built_of_leaf (registry := registry) l
  have hB : BuiltFromSolved registry D lemmas ctx₀ l _ _ :=
    ⟨OpenReachable.of_search C.invariant C.solvedOnReached C.search S hl hopen, hsolved, hbr⟩
  obtain ⟨hreplay, hfresh, -⟩ := hB.traced
  refine ⟨_, _, hb, hbr, ?_, _, hB.validTrace, C.builtRealized S hlem hB⟩
  simp [check, hreplay, hfresh, hB.violates C S hlem eval]

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The built-in criteria's theory has no symbols**: their deduction takes no symbol for the theory's and
none whose deconstruction does not follow itself, as on a model without theory symbols
(`DeductionOrder.Requirements.ofEmpty`).  There `Witness.nonRedundantB` decides the built-in criteria
(`Builtin.nonRedundant_of_nonRedundantB`), so the attacks are in the strong
form; over Diffie-Hellman and xor, in the general form.  Every model of the earlier scope has
it, by `rfl` (`CriteriaScope.of_checks`); the statements ask it only because their
parameters now admit built-in criteria with theory symbols. -/
@[expose] def NoTheorySymbols {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} (R : DeductionOrder.Requirements registry heads) :
    Prop :=
  R.deduction.deduction.inT = (fun _ => false) ∧ R.deduction.deduction.single = []

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A solved leaf yields an attack**, which the built-in criteria keep where their theory has no symbols.
At a leaf the search reaches from `ctx₀`, the seed of the negation of the lemma `φ`, and leaves
open, and that passes the solved check, the construction builds a trace and its realization
(`SolvedForm.build`, `buildRealized`); the trace passes the witness check against `φ`'s negation
and the checks of the criteria's data (`Witness.nonRedundantB`), the conjunction the kernel
evaluates before `certify` reports an attack over criteria it decides (`Wanted.accepts`); it is a
valid trace that realizes the leaf; and where the theory has no symbols (`NoTheorySymbols`), the
built-in criteria keep it.

That is the strong form, which needs no bridge: the lemma is false over the traces the built-in criteria
keep whatever its formula (`SearchReachable.not_holds_of_solved`).  Over Diffie-Hellman and xor,
`Witness.nonRedundantB` does not decide normal construction, normal deduction or the commutative
criterion: there the trace refutes the lemma over every trace, and the bridge the rest (the
general form, `SearchReachable.not_holds_of_solved_anyCriteria`).

Proved from the scope (`Scope`), from which the invariant holds at the leaf
(`Reached.invariant`), and the gap of the evaluator (`EvaluatorGap`); that the construction runs on every leaf is proved
(`SolvedForm.built_of_leaf`), and the check's last condition decides that its trace replays,
generates each fresh name once and meets the built-in criteria (`SolvedForm.traceFailure`). -/
theorem SearchReachable.attack_of_solved {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Search.Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l)
    (hopen : searchCloses registry D l.next l.ctx = false)
    (hsolved : leafFailure registry D lemmas l = .ok none) :
    ∃ w rz, build registry l = .ok w ∧ buildRealized registry l = .ok (w, rz) ∧
      (check registry φ.neg w && nonRedundantB registry D w) = true ∧
      ∃ dt, registry.ValidTrace dt ∧
        (NoTheorySymbols R →
          (Builtin.criteria registry heads R F).NonRedundant dt) ∧
        CtxRealized registry dt l.ctx.withoutLast := by
  obtain ⟨hb, hbr⟩ := built_of_leaf (registry := registry) l
  have hB : BuiltFromSolved registry D lemmas ctx₀ l _ _ :=
    ⟨OpenReachable.of_search C.invariant C.solvedOnReached C.search S.toAnyCriteriaScope hl hopen,
      hsolved, hbr⟩
  have hc := S.criteria
  obtain ⟨hreplay, hfresh, hn⟩ := hB.traced
  refine ⟨_, _, hb, hbr, ?_, _, hB.validTrace,
    fun ⟨hT, hs⟩ => Builtin.nonRedundant_of_nonRedundantB hT hs
      hc.transparent hc.kuUnique hc.kdUnique hc.freshNames hc.kdBeforeKu hn,
    C.builtRealized S.toAnyCriteriaScope hlem hB⟩
  simp [check, hreplay, hfresh, hB.violates C S.toAnyCriteriaScope hlem eval, hn]

/-- **The lemma is false over the traces any criteria keep, where the bridge applies**, at a
solved leaf of its search (`SearchReachable.attack_of_solved_anyCriteria`): the built trace
refutes the lemma over every trace (`Witness.not_holds_of_check`), and, its formula bridgeable
(`TraceFormula.bridgeableB`), over the traces any criteria `R` keep
(`RedundancyCriteria.not_holds_iff`, `Witness.not_holdsNonRedundant_of_check_of_bridgeable`),
whether they keep the built trace or not.  The general form, for criteria
`Witness.nonRedundantB` does not decide; for the built-in criteria without theory symbols the strong form,
`SearchReachable.not_holds_of_solved`, needs no bridge. -/
theorem SearchReachable.not_holds_of_solved_anyCriteria {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    (C : CarrierCertificate registry) (S : AnyCriteriaScope registry D ctx₀)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l)
    (hopen : searchCloses registry D l.next l.ctx = false)
    (hsolved : leafFailure registry D lemmas l = .ok none) (hb : φ.bridgeableB = true) :
    ∀ R : RedundancyCriteria registry, ¬ φ.HoldsNonRedundant registry R := by
  obtain ⟨w, -, -, -, hc, -⟩ := hl.attack_of_solved_anyCriteria C S hlem eval hopen hsolved
  exact fun _ => Witness.not_holdsNonRedundant_of_check_of_bridgeable hc hb

/-- **The lemma is false over the traces the built-in criteria keep**, at a solved leaf of its search,
whatever its formula, where the theory has no symbols: the strong form
(`SearchReachable.attack_of_solved`): the built trace refutes the lemma, and the built-in criteria keep it
(`Witness.not_holdsNonRedundant_of_check`).  Over Diffie-Hellman and xor, the general form,
`SearchReachable.not_holds_of_solved_anyCriteria`, takes the bridge. -/
theorem SearchReachable.not_holds_of_solved {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Search.Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l)
    (hopen : searchCloses registry D l.next l.ctx = false)
    (hsolved : leafFailure registry D lemmas l = .ok none) (hT : NoTheorySymbols R) :
    ¬ φ.HoldsNonRedundant registry (Builtin.criteria registry heads R F) := by
  obtain ⟨w, -, -, -, hc, -⟩ := hl.attack_of_solved C S hlem eval hopen hsolved
  have hs := S.criteria
  simp only [Bool.and_eq_true] at hc
  exact Witness.not_holdsNonRedundant_of_check hc.1
    (Builtin.nonRedundant_of_nonRedundantB hT.1 hT.2 hs.transparent
      hs.kuUnique hs.kdUnique hs.freshNames hs.kdBeforeKu hc.2)

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Progress: every other open leaf has a move -/

/-- A leaf the search does not close at once is not closed by its leaf test. -/
theorem leafCloses_eq_false {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} (h : searchCloses registry D next ctx = false) :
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

/-- **The values the check gives the variables of a normal-form condition on `p`**: each variable
the value its definition resolves to, normalized, with a name of its own, a fresh name above every
fresh name of `p` and of the resolutions, for each variable the definitions leave open
(`equationFailure`). -/
@[expose] def normalValues (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (p : Sig.GTermPattern) :
    Sig.TermValuation :=
  let res := resolveN (ctxDefs registry.theory (readCtx ctx))
    ((ctxDefs registry.theory (readCtx ctx)).length + 1)
  let off := (p.metas.map fun m => (res (.metaVar m)).freshCeil).foldl max p.freshCeil
  fun m => registry.theory.normTerm ((res (.metaVar m)).encodeMetas off)

/-- **The check reports a reducible instance only at a normal-form condition** of the leaf: a
condition `irreducible p` whose instance at the check's values is no normal form
(`normalValues`), or one up to the arrangement of AC factors.  No condition but the equations' reads
one, and those of the equations, other than at a normal-form condition, are equations, negated
equations and sort conditions. -/
theorem reducible_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {p : Sig.GTermPattern}
    (hf : firstFailure registry D lemmas ctx cert next = some (.equations (.reducible p))) :
    (Constraint.irreducible p ∈ ctx ∧ registry.theory.normTerm (p.eval
        (normalValues registry ctx p)) ≠ p.eval (normalValues registry ctx p)) ∨
      Constraint.irreducibleAC p ∈ ctx := by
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
        · rename_i hq
          cases hcv
          rcases Ctx.mem_expand hc with hc | ⟨s, k, t, l, -, he⟩
          · exact .inl ⟨hc, fun h => hq (beq_iff_eq.mpr h)⟩
          · cases he
    | irreducibleAC q =>
        simp only at hcv
        split at hcv
        · cases hcv
        · cases hcv
          rcases Ctx.mem_expand hc with hc | ⟨s, k, t, l, -, he⟩
          · exact .inr hc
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
  · obtain ⟨_, h'⟩ := instanceFailure_eq_some htv; cases h'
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
  · obtain ⟨_, h'⟩ := traceFailure_eq_some htv
    cases h'

/-- **The check reports a reducible instance only at a normal-form condition** of the leaf
(`reducible_of_firstFailure`). -/
theorem firstFailure_ne_reducible {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {p : Sig.GTermPattern} (h : NoNormalFormCondition ctx) :
    firstFailure registry D lemmas ctx cert next ≠ some (.equations (.reducible p)) := fun hf =>
  (reducible_of_firstFailure hf).elim (fun hc => (h _).1 hc.1) (fun hc => (h _).2 hc)

/-- **No open leaf of the search has a reducible instance of a normal-form condition**, over a
carrier without a table of variants and without a group: the leaf has no normal-form condition
(`NormalConditions.noNormalForm`), and the check reports the failure only at one. -/
theorem leafFailure_ne_reducible {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig}
    (hvg : registry.theory.variants = [] ∧ registry.theory.groups = [])
    (ho : OpenReachable registry D ctx₀ l) (p : Sig.GTermPattern) :
    leafFailure registry D lemmas l ≠ .ok (some (.equations (.reducible p))) := by
  intro hf
  unfold leafFailure at hf
  cases hc : certificate registry l with
  | error e => rw [hc] at hf; cases hf
  | ok cert =>
      rw [hc] at hf
      simp only [Except.map, Except.ok.injEq] at hf
      exact firstFailure_ne_reducible (ho.invariant.normalConditions.noNormalForm hvg) hf

/-- **A normal-form condition an open leaf fails is reducible at its root only**, over every
carrier: the check reports it at a condition `irreducible p` of the leaf, or one up to the
arrangement of AC factors (`reducible_of_firstFailure`); the leaf's conditions are as the checker
writes them (`Invariant.normalConditions`), so `p` is an application `f(args)` whose arguments
have normal-form instances under normal values; the check's values are normal forms
(`normalValues`), so the instances of the arguments are normal forms (`evalNormal_sound`), and
only the application of `f` to them is not.  The closer of irreducible applications reads such
a condition through the carrier's covering law, outside a few residual cases
(`reducible_residual`), at which the certificate's gap `CarrierGaps.reducible` states that the
leaf has a move. -/
theorem OpenReachable.reducible_atRoot {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {p : Sig.GTermPattern}
    (hf : leafFailure registry D lemmas l = .ok (some (.equations (.reducible p)))) :
    Constraint.irreducibleAC p ∈ l.ctx ∨ ∃ f args, p = .func f args ∧
      Constraint.irreducible p ∈ l.ctx ∧
      (∀ a ∈ args, registry.theory.normTerm (a.eval (normalValues registry l.ctx p)) =
        a.eval (normalValues registry l.ctx p)) ∧
      registry.theory.normTerm
          (.func f (args.map (·.eval (normalValues registry l.ctx p)))) ≠
        .func f (args.map (·.eval (normalValues registry l.ctx p))) := by
  unfold leafFailure at hf
  cases hc : certificate registry l with
  | error e => rw [hc] at hf; cases hf
  | ok cert =>
      rw [hc] at hf
      simp only [Except.map, Except.ok.injEq] at hf
      rcases reducible_of_firstFailure hf with ⟨hp, hred⟩ | hac
      · refine .inr ?_
        obtain ⟨f, args, rfl, hargs⟩ := ho.invariant.normalConditions.applied (.inl hp)
        have hnv : ∀ m, registry.theory.normTerm (normalValues registry l.ctx (.func f args) m) =
            normalValues registry l.ctx (.func f args) m := fun m =>
          registry.theory.normTerm_idempotent _
        exact ⟨f, args, rfl, hp, fun a ha => evalNormal_sound _ hnv a (hargs a ha),
          by simpa only [GTermPattern.eval_func] using hred⟩
      · exact .inl hac

/-! ## The closer of irreducible applications at a normal-form failure -/

/-- The check's value of a metavariable: its resolution, read with fresh names from the offset
`normalOffset` on, normalized. -/
theorem normalValues_apply (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (p : Sig.GTermPattern)
    (m : TermMetaId) :
    normalValues registry ctx p m = registry.theory.normTerm
      ((resolvedIn registry ctx (.metaVar m)).encodeMetas (normalOffset registry ctx p)) := rfl

/-- **The check's instance of an argument is the normal form of its resolution's encoding**, for
an argument of metavariables, names and argument-wise applications (`evalNormal`). -/
theorem eval_normalValues_of_evalNormal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (hq : evalNormal registry.theory q = true) :
    q.eval (normalValues registry ctx p) = registry.theory.normTerm
      ((resolvedIn registry ctx q).encodeMetas (normalOffset registry ctx p)) := by
  have h := eval_normTerm_of_evalNormal registry.theory
    (fun m => (resolvedIn registry ctx (.metaVar m)).encodeMetas (normalOffset registry ctx p)) q hq
  rw [show normalValues registry ctx p = fun m => registry.theory.normTerm
      ((resolvedIn registry ctx (.metaVar m)).encodeMetas (normalOffset registry ctx p)) from
    funext (normalValues_apply registry ctx p), h]
  congr 1
  rw [resolvedIn, resolveN_eq_subst, encodeMetas_eq_eval, GTermPattern.eval_subst]
  congr 1
  funext m
  exact encodeMetas_eq_eval _ _

/-- **The resolution of an argument has its fresh names below the check's offset.** -/
theorem freshCeil_resolvedIn_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {f : Sig.FunSym} {ps : List Sig.GTermPattern} {a : Sig.GTermPattern} (ha : a ∈ ps) :
    (resolvedIn registry ctx a).freshCeil ≤ normalOffset registry ctx (.func f ps) := by
  have hm : ∀ m ∈ a.metas, m ∈ (GTermPattern.func f ps).metas := fun m hm => by
    simp only [GTermPattern.metas_func, List.mem_flatMap]
    exact ⟨a, ha, hm⟩
  rw [resolvedIn, resolveN_eq_subst]
  exact freshCeil_subst_le a
    (Nat.le_trans (GTermPattern.freshCeil_le_of_mem ha) (foldl_max_ge_init _ _))
    fun m h => foldl_max_ge_of_mem _ (List.mem_map_of_mem (hm m h))

/-- Two lists with equal images agree pairwise. -/
theorem map_eq_map_zip {α β γ : Type} {F : α → γ} {G : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.map F = ys.map G → ∀ pa ∈ xs.zip ys, F pa.1 = G pa.2
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, h, pa, hp => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1
      · exact map_eq_map_zip h.2 pa hp

/-! ## Which condition reports a failure -/

/-- **The condition a failure of the check comes from**, on the leaf as the check reads it: its
expansion, with the instances its nodes give, and the resolution of its `KU` and `KD`. -/
theorem firstFailure_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : SolvedForm.Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f) :
    equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some f ∨
      classFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) = some f ∨
      layoutFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some f ∨
      instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) = some f ∨
      supplyFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx = some f ∨
      actionFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some f ∨
      explainedFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
        ctx (cert.withNodes ctx) = some f ∨
      formulaFailure registry lemmas (readCtx ctx) next = some f ∨
      pairingFailure registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = some f ∨
      mergeFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx
        (Resolved.of registry (readCtx ctx)) = some f ∨
      orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx
        (Resolved.of registry (readCtx ctx)) = some f ∨
      ∃ why, f = .trace why := by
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
  · obtain ⟨_, rfl⟩ := traceFailure_eq_some htv
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))))))

/-- Pairing fails with a pending split. -/
theorem pairingFailure_group {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Resolved Sig} {f : SolvedForm.Failure Sig}
    (h : pairingFailure registry D ctx r = some f) : ∃ m, f = .normalForm (.unsplit m) := by
  rw [pairingFailure_eq] at h
  split at h
  · cases h
  · obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨m, rfl⟩

/-- The merges fail with a pending merge. -/
theorem mergeFailure_group {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : SolvedForm.Failure Sig}
    (h : mergeFailure registry D v ctx r = some f) : ∃ m, f = .normalForm (.unmerged m) := by
  rw [mergeFailure_eq] at h
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨m, rfl⟩

/-- Deconstruction before construction fails with a pending ordering, or a `KD` of a free
variable. -/
theorem orderFailure_group {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
    · rcases orElse_eq_some hg with hg | hg
      · obtain ⟨_, _, _, hge, -⟩ := SolvedForm.kdVarFailureIn_eq_some hg
        cases hge
      · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
        cases c <;> simp only at hcv <;> (try cases hcv)
        obtain ⟨_, -, hcv⟩ := Option.map_eq_some_iff.mp hcv; cases hcv
    · obtain ⟨_, -, hg⟩ := Option.map_eq_some_iff.mp hg; cases hg
    · rcases orElse_eq_some hg with hg | hg
      · obtain ⟨_, _, _, hge, -⟩ := SolvedForm.kdVarFailureIn_eq_some hg
        cases hge
      · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
        cases c <;> simp only at hcv <;> (try cases hcv)
        obtain ⟨_, -, hcv⟩ := Option.map_eq_some_iff.mp hcv; cases hcv

/-- Close a goal from a hypothesis that a condition of the check fails with a failure of another
group than the goal's: each condition fails with failures of its own group
(`SolvedForm.equationFailure_eq_some`, …, `pairingFailure_group`, …). -/
macro "failure_of_other_condition " h:ident : tactic => `(tactic| first
  | (obtain ⟨_, h'⟩ := SolvedForm.equationFailure_eq_some $h; cases h'; done)
  | (rcases SolvedForm.classFailure_eq_some $h with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;>
      cases h' <;> done)
  | (obtain ⟨_, _, h'⟩ := SolvedForm.layoutFailure_eq_some $h; cases h'; done)
  | (obtain ⟨_, h'⟩ := SolvedForm.instanceFailure_eq_some $h; cases h'; done)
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
theorem pairingFailure_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {m : Reduction Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.normalForm (.unsplit m))) :
    pairingFailure registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) =
      some (.normalForm (.unsplit m)) := by
  rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  all_goals first | exact h | failure_of_other_condition h

/-- **A pending merge is the merges' failure**, on the leaf's expansion. -/
theorem mergeFailure_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {m : Reduction Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.normalForm (.unmerged m))) :
    mergeFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx
      (Resolved.of registry (readCtx ctx)) = some (.normalForm (.unmerged m)) := by
  rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  all_goals first | exact h | failure_of_other_condition h

/-- **A pending eager split has a move**: the check proposes the first of the eager splits the
search proposes, on the leaf's expansion, and the search accepts every one of them. -/
theorem hasMove_of_unsplit {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {l : OpenLeaf Sig} (hb : l.next.Bounds l.ctx) {m : Reduction Sig} (hun : D.unions = [])
    (hD : D.kuUnique = true)
    (h : pairingFailure registry D (readCtx l.ctx) (Resolved.of registry (readCtx l.ctx)) =
      some (.normalForm (.unsplit m))) :
    HasMove registry D l := by
  rw [pairingFailure_eq] at h
  split at h
  · cases h
  obtain ⟨m', hm', hmm⟩ := Option.map_eq_some_iff.mp h
  cases hmm
  have hmem := List.mem_of_head? hm'
  unfold HasMove
  exact (accept_of_eagerSplitMoves hb hun hmem).elim fun _ ha =>
    acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inr hmem)) ha

/-- **A pending merge has a move**: the check proposes the first of the merges that the search
proposes, on the leaf's expansion, and the search accepts every one of them; or it finds two loggings of one `KU` at two classes of slots without a step, which the
search merges too (`exists_mergeMove_of_twoLoggings`). -/
theorem hasMove_of_unmerged {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {v : View Sig} {m : Reduction Sig} (hD : D.kuUnique = true)
    (hv : v.cls = slotClasses (readCtx l.ctx))
    (h : mergeFailure registry D v l.ctx (Resolved.of registry (readCtx l.ctx)) =
      some (.normalForm (.unmerged m))) :
    HasMove registry D l := by
  unfold HasMove
  rw [mergeFailure_eq] at h
  obtain ⟨m', hm', hmm⟩ := Option.map_eq_some_iff.mp h
  cases hmm
  rcases orElse_eq_some hm' with hm' | h
  · have hmem := List.mem_of_head? hm'
    exact (accept_of_mergeMoves hmem).elim fun _ ha =>
      acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inl hmem)) ha
  · obtain ⟨⟨⟨t, x, s⟩, ⟨t', p', s'⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hcf
    split at hcf
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨rfl, hcls⟩ := hc
      obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨m₀, hm₀, ha⟩ := exists_mergeMove_of_twoLoggings (next := l.next) hD
        (List.mem_filter.mp h₁).1 (List.mem_filter.mp h₂).1
        (by simpa [View.rep, hv] using hcls)
      exact ha.elim fun _ ha => acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inl hm₀)) ha
    · cases hcf

/-- **A pending ordering is the failure of deconstruction before construction**, on the leaf's
expansion. -/
theorem orderFailure_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {m : Reduction Sig}
    (h : firstFailure registry D lemmas ctx cert next = some (.normalForm (.unordered m))) :
    orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx
      (Resolved.of registry (readCtx ctx)) = some (.normalForm (.unordered m)) := by
  rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
  all_goals first | exact h | failure_of_other_condition h

/-- **A pending ordering has a move**: the check proposes the first of the orderings that the
search proposes, on the leaf's expansion, and the search accepts every one of them where the
definitions leave the logged `KU` alone (`accept_of_kdBeforeKuMoves`). -/
theorem hasMove_of_unordered {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig}
    (hlog : ∀ t j, Constraint.observed (.KU t) j ∈ readCtx l.ctx →
      (Resolved.of registry (readCtx l.ctx)).res t = t) {v : View Sig} {m : Reduction Sig}
    (hD : D.kuUnique = true)
    (h : orderFailure registry D v l.ctx (Resolved.of registry (readCtx l.ctx)) =
      some (.normalForm (.unordered m))) :
    HasMove registry D l := by
  unfold HasMove
  rw [orderFailure_eq] at h
  split at h
  · cases h
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨m', hm', hmm⟩ := Option.map_eq_some_iff.mp hg
    cases hmm
    have hmem := List.mem_of_head? hm'
    exact (accept_of_kdBeforeKuMoves hlog hmem).elim fun _ ha =>
      acceptedMoves_ne_nil_of_eager (mem_eagerMoves_of_order hD hmem) ha
  · rcases orElse_eq_some hg with hg | hg
    · obtain ⟨_, _, _, hge, -⟩ := SolvedForm.kdVarFailureIn_eq_some hg
      cases hge
    · obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
      cases c <;> simp only at hcv <;> (try cases hcv)
      obtain ⟨_, -, hcv⟩ := Option.map_eq_some_iff.mp hcv; cases hcv

/-- **A `KD` of a message variable is the last failure of deconstruction before construction**:
the criteria order deconstruction first, no ordering is pending, on the leaf's expansion, and the `KD`'s pattern resolves to a message variable. -/
theorem kdOfVariable_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next =
      some (.normalForm (.kdOfVariable t s))) :
    D.kdBeforeKu = true ∧
      kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx)) = [] ∧
      ∃ m, (Resolved.of registry (readCtx ctx)).res t = .metaVar m := by
  have h' : orderFailure registry D (View.of registry (readCtx ctx) (cert.withNodes ctx))
      ctx (Resolved.of registry (readCtx ctx)) =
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
    refine ⟨hen, List.head?_eq_none_iff.mp hnone, ?_⟩
    rw [Resolved.of_res]
    rcases orElse_eq_some hg with hg | hg
    · obtain ⟨t', s', m, hge, -, hres, -⟩ := SolvedForm.kdVarFailureIn_eq_some hg
      simp only [NormalFormFailure.kdOfVariable.injEq] at hge
      obtain ⟨rfl, rfl⟩ := hge
      exact ⟨m, hres⟩
    · -- the start of a chain that waits at a variable
      obtain ⟨c, -, hcv⟩ := List.exists_of_findSome?_eq_some hg
      cases c <;> simp only at hcv <;> (try cases hcv)
      obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hcv
      cases hut
      unfold chainWaits at hu
      obtain ⟨-, hun⟩ := Option.filter_eq_some_iff.mp hu
      unfold View.unconstrained at hun
      simp only [View.res, View.of] at hun
      split at hun
      · exact ⟨_, ‹_›⟩
      · cases hun

/-- **A `KD` of a message variable concluded after a `KU` of it closes the leaf** (Tamarin's
forbidden chain): where the check fails the leaf with a `KD` of a message variable, no ordering
move is pending, so a node's conclusion of the variable's `KD` comes before every logging of its
`KU` at another slot; a logged `KU` that the leaf orders before the conclusion, or with it
(`KUBeforeKD`), closes a cycle of orderings (`cyclicOrder_of_kuBeforeKD`). -/
theorem leafCloses_of_kuBeforeKD {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hf : leafFailure registry D lemmas l = .ok (some (.normalForm (.kdOfVariable t s))))
    (h : KUBeforeKD registry l.ctx t) : leafCloses registry l.ctx = true := by
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨hen, hmoves, m, hm⟩ := kdOfVariable_of_firstFailure hff
  have hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx l.ctx)).res t) = false := by
    rw [hm]; rfl
  have hc := cyclicOrder_of_kuBeforeKD hen hmoves hnt h
  rw [leafCloses_eq]
  simp [hc]

/-! ## A sort condition the leaf does not meet

The check fails a leaf whose sort condition's term, after the definitions, is not of the sort
(`EquationFailure.sort`).  A condition the leaf records is one the search's closers read after
the same definitions: a variable sorted both fresh and public, or a name of the other sort, is
closed by `sortConflict`, an application of a head the carrier normalizes argument-wise by
`sortedClash` (`leafCloses_of_sort`), unless neither judges its term (`SortUndecided`), which a
carrier argument-wise at every constructor and a leaf without destructors exclude
(`not_sortUndecided`).  Over every other carrier an undecided condition at a leaf without a move
is closed at a constant, at a symbol whose table has a head in every case and at an application a
normal-form condition marks, or is a residual case (`sort_residual`, `SortResidual`): the
evaluation by a symbol's variants and the naming of a group term are moves where they apply
(`SortProgress.lean`).  A side condition of a step's instance the check tests too is
recorded (`Invariant.sidesRecorded`), so the condition on equations, which comes first, has met it
already (`sort_of_firstFailure`). -/

/-- The normal form of the closed term `t` is a name of the other sort than the condition `c`
asks for. -/
def otherSortName (T : GTheory Sig) (c : GTermCondition Sig.toGTermSignature) (t : Sig.GTerm) :
    Bool :=
  match c, T.normTerm t with
  | .isFresh _, .const _ | .isConst _, .fresh _ => true
  | _, _ => false

/-- **A sort condition whose term the search's closers do not judge**: after the leaf's
definitions, an application of a head the carrier does not keep (`headKept`), a destructor's
say. -/
@[expose] def SortUndecided (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Prop :=
  match resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) with
  | .func f as => headKept registry.theory f as = false
  | .metaVar _ | .fresh _ | .const _ => False

/-- The definitions the check reads are its context's. -/
theorem View.of_defs (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (cert : Certificate Sig) :
    (View.of registry ctx cert).defs = ctxDefs registry.theory ctx := rfl

/-- The leaf test closes a leaf `sortConflict` closes. -/
theorem leafCloses_of_sortConflict {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (h : sortConflict registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  rw [leafCloses_eq]
  simp [h]

/-- The leaf test closes a leaf `sortedClash` closes. -/
theorem leafCloses_of_sortedClash {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (h : sortedClash registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  rw [leafCloses_eq]
  simp [h]

/-- `sortedClash` closes a context with a sort condition whose term, after its definitions, is
never an atom (`neverAtom`). -/
theorem sortedClash_of_neverAtom {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    (h : neverAtom registry.theory (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (condPattern c)) = true) :
    sortedClash registry ctx = true := by
  unfold sortedClash sortedClashWith
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, h⟩

/-- `sortConflict` closes a context that sorts one term both fresh and public, after its
definitions. -/
theorem sortConflict_of_both {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
theorem sortConflict_of_closed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
theorem leafCloses_of_sort {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig}
    {cert : Certificate Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ readCtx ctx)
    (hm : sortMet (View.of registry (readCtx ctx) cert) c = false)
    (hu : ¬SortUndecided registry ctx c) : leafCloses registry ctx = true := by
  obtain ⟨hfr, hco⟩ := registry.theory.atomsFixed
  -- the variables the leaf sorts public: those of its conditions `isConst`
  have hpub : ∀ (q : Sig.GTermPattern) (m : TermMetaId),
      Constraint.termCondition (.isConst q) ∈ readCtx ctx →
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = .metaVar m →
      (View.of registry (readCtx ctx) cert).pub.contains m.val = true := by
    intro q m hq hqm
    simp only [View.of, publicVars, List.contains_iff_mem, mem_sortLE,
      List.mem_eraseDups]
    exact List.mem_filterMap.mpr ⟨_, hq, by simp [hqm]⟩
  have hpub' : ∀ m : TermMetaId,
      (View.of registry (readCtx ctx) cert).pub.contains m.val = true →
      ∃ q, Constraint.termCondition (.isConst q) ∈ readCtx ctx ∧
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = .metaVar m := by
    intro m hm'
    simp only [View.of, publicVars, List.contains_iff_mem, mem_sortLE,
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
          headKept registry.theory f as = true → leafCloses registry ctx = true := fun f as hq ha =>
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
          headKept registry.theory f as = true → leafCloses registry ctx = true := fun f as hq ha =>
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
theorem not_sortUndecided {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature}
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hsh : Passes ShapeTest.scope ctx) (hc : Constraint.termCondition c ∈ readCtx ctx) :
    ¬SortUndecided registry ctx c := by
  have hco : (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c)).constructorOnly =
        true := by
    refine (hsh.expand.resolveN_constructorOnly registry.theory _ ?_ :)
    have := Constraint.constructorOnly_of_scope (hsh.expand _ hc)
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
      simp [headKept, hargwise f (by simpa using hco.1)] at hu

/-- **Every sort condition of the leaf that the closers by argument-wise heads do not judge is
closed by another closer**: over a carrier argument-wise at every constructor there is none
(`sortsClosed_of_argwise`); over a carrier with ground equations, the closers at the ground heads
close it (`leafCloses_of_groundSortUndecided`, in `GroundProgress.lean`), and the base's at its
own heads (`sortsClosed_of_ground`). -/
@[expose] def SortsClosed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Prop :=
  ∀ c, Constraint.termCondition c ∈ readCtx ctx → SortUndecided registry ctx c →
    leafCloses registry ctx = true

/-- Over a carrier argument-wise at every constructor, a leaf without destructors has no sort
condition the closers by argument-wise heads leave undecided (`not_sortUndecided`). -/
theorem sortsClosed_of_argwise {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (hsh : Passes ShapeTest.scope ctx) : SortsClosed registry ctx :=
  fun _ hc hu => absurd hu (not_sortUndecided hargwise hsh hc)

/-- **A sort condition the leaf records and does not meet is closed**, where every sort condition
the closers by argument-wise heads leave undecided is closed (`SortsClosed`). -/
theorem leafCloses_of_sort' {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : Certificate Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ readCtx ctx)
    (hm : sortMet (View.of registry (readCtx ctx) cert) c = false)
    (hsorts : SortsClosed registry ctx) : leafCloses registry ctx = true := by
  by_cases hu : SortUndecided registry ctx c
  · exact hsorts c hc hu
  · exact leafCloses_of_sort hc hm hu

/-- **A sort failure is a condition the leaf records and does not meet**, at a leaf whose
certificate has no instance of its own and whose nodes have their side conditions recorded on
patterns that are theirs after the definitions where the leaf passes the condition on equations
(`SidesRecorded`: over a carrier that commutes with its constructors at every leaf,
`SelfSided.sidesRecorded`; over every carrier at a leaf where the search has no move,
`sidesRecorded_of_eager`): a side condition of a step's instance is then, after the definitions, a
condition of the leaf, which the condition on equations, tested first, has met. -/
theorem sort_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {c : GTermCondition Sig.toGTermSignature} (hcert : cert.nodes = [])
    (hrec : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none → SidesRecorded registry.theory ctx)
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
      obtain ⟨e, he, h3⟩ := List.exists_of_findSome?_eq_some h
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
      obtain ⟨q, hq, hqres⟩ := (hrec hE) s' nn hnn (c₀.subst nn.σ)
        (List.mem_map.mpr ⟨c₀, by rw [← hR] at hc₀; exact hc₀, rfl⟩)
      have hsub : c₀.subst (⟨s', nn.rule, paramPatterns nn.rule nn.σ⟩ :
          SolvedForm.Node Sig).inst = c₀.subst nn.σ := by
        have hpar : ∀ m ∈ c₀.metas, m ∈ nn.rule.rule.params := fun m hm =>
          Node.mem_params (by
            simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
            exact .inr ⟨c₀, by rw [← hR] at hc₀; exact hc₀, hm⟩)
        cases c₀ <;> simp only [GTermCondition.subst] <;>
          exact congrArg _ (GTermPattern.subst_congr _ fun m hm =>
            inst_of_paramPatterns (hpar m (by simpa [GTermCondition.metas] using hm)))
      rw [← hn, hsub,
        ← sortMet_sortOn (v := View.of registry (readCtx ctx) (cert.withNodes ctx)) hqres] at hm
      unfold equationFailure at hE
      have := List.findSome?_eq_none_iff.mp (Option.map_eq_none_iff.mp hE) _
        (Ctx.mem_expand_of_mem hq rfl)
      simp only [hm] at this
      cases this

/-! ## A fresh name two steps take -/

/-- **The steps the check keeps, one for each class of slots** (`View.distinctSteps`), are of
classes each once. -/
theorem View.distinctSteps_classes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
        intro acc hl hacc hsh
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
          · exact hsh
          · rename_i hany
            rw [List.map_append, List.nodup_append]
            refine ⟨hsh, List.nodup_singleton _, fun a ha b hb => ?_⟩
            rw [List.map_singleton, List.mem_singleton] at hb
            subst hb
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
            intro he
            exact hany (List.any_eq_true.mpr ⟨y, hy, by simp [he]⟩)
  obtain ⟨hcl, hsh⟩ := key (View.of registry ctx cert).steps [] (fun x hx => by
      simp only [View.of, List.mem_map] at hx
      obtain ⟨_, -, rfl⟩ := hx
      rfl) nofun List.nodup_nil
  have nodup_classes : ∀ L : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
      SolvedForm.Node Sig), (∀ y ∈ L, y.1 = classRep (slotClasses ctx) y.2.1.val) →
      (L.map (·.1)).Nodup →
      ((L.map (·.2)).map fun e => classRep (slotClasses ctx) e.1.val).Nodup := by
    intro L hL hsh
    have : ((L.map (·.2)).map fun e => classRep (slotClasses ctx) e.1.val) = L.map (·.1) := by
      simp only [List.map_map]
      exact List.map_congr_left fun y hy => (hL y hy).symm
    rw [this]
    exact hsh
  unfold View.distinctSteps
  exact nodup_classes _ hcl hsh

/-- **Two steps of the check that take one fresh name, or generate it, are of two classes**: the
check keeps one step for each class (`View.distinctSteps_classes`), and compares the names of
two of them. -/
theorem freshTwice_classes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next =
      some (.goal (.premise (.freshTwice n s t)))) :
    classRep (slotClasses (readCtx ctx)) s.val ≠ classRep (slotClasses (readCtx ctx)) t.val := by
  have h : supplyFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx =
      some (.goal (.premise (.freshTwice n s t))) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  rw [supplyFailure_eq] at h
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨_, -, hf⟩ := Option.map_eq_some_iff.mp hg
    cases hf
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hg
    cases r <;> cases hr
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
          | (s, R, n) => if R ≠ TextbookAttacker.fr Sig then [] else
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

/-- **The fresh names the nodes of a leaf take are read as they stand after its definitions**:
the term of an `Fr` premise of a node, after the leaf's definitions, is its own normal form as the
check reads a node's term (`normNodeTerm`).  The check reads the names in normal form, and the
search compares them after the definitions only (`TakesAt`, `sameNonce`); where they agree, the
two compare the same names.  A leaf without a move has it where its nodes take names in normal
form (`freshTakenRead_of_unrestated`). -/
def FreshTakenRead (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Prop :=
  ∀ u nn p, Constraint.node u nn ∈ ctx → GFactPattern.Fr p ∈ nn.rule.rule.premises →
    normNodeTerm registry.theory (resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (p.subst nn.σ)) =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (p.subst nn.σ)

/-- **The fresh names the nodes of a leaf take are in normal form**, as the check reads a node's
term (`normNodeTerm`), before the leaf's definitions.  Every carrier structural at constructors
has it, which reads a term as it stands. -/
def FreshTakenNormal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Prop :=
  ∀ p u, (p, u) ∈ freshTakenList ctx → normNodeTerm registry.theory p = p

/-- **The nodes of a context in normal form take fresh names in normal form**, where every node is
of a rule of the registry and every `Fr` premise of a rule takes a name or a variable
(`GRuleRegistry.frTakesAtomB`): a name is read as it stands, and a variable takes a term of the
node's instance, which is in normal form (`normNodeTerm_inst_of_normal`), or itself, beyond the
instance.  Over a carrier whose constructors have no equations, every term is read as it
stands. -/
theorem freshTakenNormal_of_normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hfr : registry.frTakesAtomB = true) (hnodes : NodesOfRegistry registry ctx)
    (hn : Ctx.Normal registry.theory ctx) : FreshTakenNormal registry ctx := by
  intro p u hp
  by_cases hs : registry.theory.constructorStructural = true
  · simp only [normNodeTerm, hs, ↓reduceIte]
  have hrules : ∀ lr ∈ registry.rules, ∀ F ∈ lr.rule.premises, F.frTakesAtom = true := by
    simp only [GRuleRegistry.frTakesAtomB, hs, Bool.false_or, List.all_eq_true] at hfr
    exact hfr
  obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.mp hp
  cases c with
  | node s n =>
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hpc
      obtain ⟨rfl, -⟩ := Prod.mk.inj hqe
      obtain ⟨F, hF, hFq⟩ := List.mem_filterMap.mp hq
      have hat := hrules _ (hnodes s n hc) F hF
      cases F with
      | Fr t =>
          cases hFq
          cases t with
          | func f args => cases hat
          | fresh k => exact normNodeTerm_of_evalNormal _ rfl
          | const k => exact normNodeTerm_of_evalNormal _ rfl
          | metaVar m =>
              rw [GTermPattern.subst_metaVar]
              show normNodeTerm _ (n.inst.getD m.val (.metaVar m)) = n.inst.getD m.val (.metaVar m)
              by_cases hm : m.val < n.inst.length
              · rw [List.getD_eq_getElem _ _ hm]
                exact normNodeTerm_inst_of_normal (hn _ hc) (List.getElem_mem hm)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hm)]
                exact normNodeTerm_of_evalNormal _ rfl
      | _ => cases hFq
  | _ => cases hpc

/-- **Every leaf the search reaches and leaves open is in normal form**, on a model and a seed of
the scope, where the tables of variants have their laws (`TableLaws`) and the search's moves
supply data that pass the shape tests (`SearchFacts`), over every carrier: the leaf is a context
the checker reaches (`SearchReachable.reached`), from a seed in normal form (`SeedScope.normal`),
so it is in normal form (`Reached.normal`).  Over a carrier whose constructors have no equations,
every context is (`Ctx.normal_of_structural`). -/
theorem OpenReachable.normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} (ht : TableLaws registry) (hsearch : SearchFacts registry)
    (S : AnyCriteriaScope registry D ctx₀) (ho : OpenReachable registry D ctx₀ l) :
    Ctx.Normal registry.theory l.ctx :=
  Reached.normal ht S.seed.normal
    (ho.reachable.reached (SearchNamesUnprimed.of_scope ht.invariantOnReached hsearch S))

/-- **A leaf whose nodes take fresh names in normal form, none under a pattern the definitions
change, reads them as they stand after its definitions**: the definitions leave such a name alone,
or a node would take its resolution under another pattern (`UnrestatedFresh`). -/
theorem freshTakenRead_of_unrestated {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hun : ∀ n, ¬UnrestatedFresh registry ctx n) (hnormal : FreshTakenNormal registry ctx) :
    FreshTakenRead registry ctx := by
  intro u nn p hnn hP
  have hmem : (p.subst nn.σ, u) ∈ freshTakenList ctx :=
    List.mem_flatMap.mpr ⟨_, hnn, List.mem_map.mpr
      ⟨_, List.mem_filterMap.mpr ⟨_, hP, rfl⟩, rfl⟩⟩
  have hres : resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (p.subst nn.σ) = p.subst nn.σ :=
    Classical.byContradiction fun hne => hun _ ⟨_, u, hmem, rfl, fun h => hne h.symm⟩
  rw [hres]
  exact hnormal _ u hmem

/-- **The instances of a leaf's steps meet their rules' side conditions** where the check fails it
at a fresh name two classes take: the condition on instances is tested before the supplies
(`firstFailure`). -/
theorem instanceFailure_eq_none_of_freshTwice {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig}
    {cert : Certificate Sig} {next : Supply} {n : Sig.GTermPattern} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next =
      some (.goal (.premise (.freshTwice n s t)))) :
    instanceFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) = none := by
  unfold firstFailure at h
  dsimp only at h
  rcases firstOf_cons_eq_some_iff.mp h with h₀ | ⟨-, h⟩
  · obtain ⟨g, hg⟩ := equationFailure_eq_some h₀; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₁ | ⟨-, h⟩
  · rcases classFailure_eq_some h₁ with ⟨_, _, _, _, hg⟩ | ⟨_, _, _, hg⟩ <;> cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₂ | ⟨-, h⟩
  · obtain ⟨_, _, hg⟩ := layoutFailure_eq_some h₂; cases hg
  rcases firstOf_cons_eq_some_iff.mp h with h₃ | ⟨h₃, -⟩
  · obtain ⟨_, hg⟩ := instanceFailure_eq_some h₃; cases hg
  · exact h₃

/-- **Two steps of the check that take one fresh name are nodes that take it, and two that
generate it are nodes that generate it**, at a leaf whose certificate has no instance of its own,
where the leaf reads the names its nodes take as they stand (`FreshTakenRead`): the check reads
its steps off the leaf's nodes (`withNodes_node`), and the names their `Fr` premises take, or that
a step of `fr` concludes, after the leaf's definitions, which are its expansion's
(`ctxDefs_expand`).  A name a step of `fr` generates is an atom after the definitions, by its
rule's side condition, which the check tests before the supplies
(`instanceFailure_eq_none_of_freshTwice`), and every carrier reads an atom as it stands
(`normNodeTerm_metaVar`, `normNodeTerm_fresh`). -/
theorem freshTwice_takesOrGenerates {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {n : Sig.GTermPattern} {s t : TimeMetaId} (hread : FreshTakenRead registry ctx)
    (hcert : cert.nodes = [])
    (h : firstFailure registry D lemmas ctx cert next =
      some (.goal (.premise (.freshTwice n s t)))) :
    (TakesAt registry ctx n s ∧ TakesAt registry ctx n t) ∨
      (GeneratesAt registry ctx n s ∧ GeneratesAt registry ctx n t) := by
  have hinstF := instanceFailure_eq_none_of_freshTwice h
  have h : supplyFailure (View.of registry (readCtx ctx) (cert.withNodes ctx)) ctx =
      some (.goal (.premise (.freshTwice n s t))) := by
    rcases firstFailure_cases h with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  rw [supplyFailure_eq] at h
  obtain ⟨g, hg, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨_, -, hf⟩ := Option.map_eq_some_iff.mp hg
    cases hf
  rcases orElse_eq_some hg with hg | hg
  · obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hg
    cases r <;> cases hr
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
        simp only [View.normFact, View.resFact, resolveFact, GFact.subst,
          GFactPattern.normNode, GFact.Fr.injEq] at hPF
        -- the leaf reads the name as it stands after the definitions
        rw [← hPF, ← resolveN_eq_subst, hinst nn u' p
          fun m hm => Checker.Node.mem_params_of_premise hP m (by simpa using hm)]
        exact (hread _ nn p hnn hP).symm
    | In _ | Out _ | KD _ | KU _ | K _ | ProtoFact _ _ =>
        simp [View.normFact, View.resFact, resolveFact, GFact.subst,
          GFactPattern.normNode] at hPF
  -- every name the check reads as generated is a node's
  have hgen : ∀ z u, (z, u) ∈
      (View.of registry (readCtx ctx) (cert.withNodes ctx)).distinctSteps.flatMap (fun x =>
        match x with
        | (s, R, n) => if R ≠ TextbookAttacker.fr Sig then [] else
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
    have hfr : R = TextbookAttacker.fr Sig := Classical.not_not.mp hfr
    -- the step meets `fr`'s side condition, which the check tests before the supplies
    have hside : sortMet (View.of registry (readCtx ctx) (cert.withNodes ctx))
        ((GTermCondition.isFresh GTermPattern.x).subst nd.inst) = true := by
      unfold instanceFailure at hinstF
      have hs := List.findSome?_eq_none_iff.mp hinstF _ he
      dsimp only at hs
      have hs := List.findSome?_eq_none_iff.mp hs (.isFresh GTermPattern.x)
        (by rw [hfr]; simp [TextbookAttacker.fr])
      split at hs
      · assumption
      · cases hs
    obtain ⟨F, hF, hFz⟩ := List.mem_filterMap.mp hz
    cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hFz
    obtain ⟨rfl, rfl⟩ := hFz
    obtain ⟨nn, hnn, rfl, rfl⟩ := hnode _ _ _ he
    obtain ⟨C, hC, hCF⟩ := List.mem_map.mp hF
    have hC' := hC
    rw [hfr] at hC'
    simp only [TextbookAttacker.fr, List.mem_singleton] at hC'
    subst hC'
    refine ⟨nn, hnn, List.mem_map.mpr ⟨(GTermPattern.metaVar GTermPattern.x_id).subst nn.σ,
      ?_, ?_⟩⟩
    · unfold Checker.Node.freshGenerated
      rw [hfr]
      simp [TextbookAttacker.fr]
    · simp only [View.normFact, View.resFact, View.of, resolveFact, GFact.subst,
        GFactPattern.normNode, GFact.Fr.injEq] at hCF
      -- the name is an atom after the definitions, so it is read as it stands
      have hx := hinst nn u' (GTermPattern.metaVar GTermPattern.x_id) fun m hm =>
        Checker.Node.mem_params_of_conclusion hC m (by simpa using hm)
      rw [← hdefs, ← hCF, ← resolveN_eq_subst, hx]
      simp only [GTermCondition.subst, sortMet, View.res, View.of_defs, GTermPattern.x,
        hx] at hside
      split at hside
      · rename_i m hm
        rw [hm, normNodeTerm_metaVar]
      · rename_i k hk
        rw [hk, normNodeTerm_fresh]
      · cases hside
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    exact .inl ⟨htaken _ _ h₁, htaken _ _ h₂⟩
  · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    exact .inr ⟨hgen _ _ h₁, hgen _ _ h₂⟩

/-- **A fresh name that nodes of two classes take has a move**, where under a structural carrier
no node of the leaf takes it under another pattern (`UnrestatedFresh`).  Under a structural
carrier the checker compares the names the nodes take as they stand: the two nodes take the name
as it stands, and the search takes `freshUnique` on it (`collisionCases_freshUnique`).  Under any
other carrier it compares them after the leaf's definitions (`sameNonce`): the search takes
`freshUnique` on the name as the first node of the pending collision takes it, which names the
same nonce as the patterns the two nodes take (`collisionCases_freshUnique_of_same`). -/
theorem hasMove_of_freshTwice {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hfr : registry.frFromFreshB = true)
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val ≠
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hns : TakesAt registry l.ctx n s) (hnt : TakesAt registry l.ctx n t)
    (hun : ¬UnrestatedFresh registry l.ctx n) : HasMove registry D l := by
  unfold HasMove
  intro hm
  have hst : s ≠ t := fun h => hcls (by rw [h])
  -- the two slots are apart, so the name is pending
  have hapart : ∀ x y, Constraint.formula (.atom true (.tEq x y)) ∈ readCtx l.ctx →
      classRep (slotClasses (readCtx l.ctx)) x.val =
        classRep (slotClasses (readCtx l.ctx)) y.val := fun _ _ h => classRep_eq_of_tEq h
  -- a node that takes the name takes a pattern that resolves to it
  have htake : ∀ u, TakesAt registry l.ctx n u → ∃ p, (p, u) ∈ freshTakenList l.ctx ∧
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n := by
    rintro u ⟨nu, hnu, hn⟩
    obtain ⟨p, hp, hpn⟩ := List.mem_map.mp hn
    exact ⟨p, List.mem_flatMap.mpr ⟨_, hnu, List.mem_map.mpr ⟨p, hp, rfl⟩⟩, hpn⟩
  cases hcs : registry.theory.constructorStructural with
  | true =>
      -- the two nodes take the name as it stands, which is resolved
      have hcons : ∀ u, TakesAt registry l.ctx n u → (n, u) ∈ freshTakenList l.ctx ∧
          resolveN (ctxDefs registry.theory (readCtx l.ctx))
            ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) n = n := by
        intro u hu
        obtain ⟨p, hpu, hpn⟩ := htake u hu
        by_cases h : p = n
        · subst h
          exact ⟨hpu, hpn⟩
        · exact absurd ⟨p, u, hpu, hpn, h⟩ hun
      obtain ⟨hs', hres⟩ := hcons s hns
      obtain ⟨ht', -⟩ := hcons t hnt
      obtain ⟨members, hp⟩ := mem_pendingFresh (registry := registry) hs' ht' rfl hst
        (fun h => hcls (hapart _ _ h)) (fun h => hcls (hapart _ _ h).symm)
      rw [hres] at hp
      obtain ⟨cs, hc⟩ := collisionCases_freshUnique (registry := registry)
        (D := D) (next := l.next) hfr
        hs' ht' hst hcls
      exact SolvedForm.acceptedMoves_ne_nil_of_collision
        (mem_collisionMoves_of_pendingFresh (next := l.next) (sub := D.eagerSubstitution) hcs hp)
        hc hm
  | false =>
      -- the checker compares the names after the definitions: the first member of the pending
      -- collision names the nonce the two nodes take
      obtain ⟨ps, hps, hpsn⟩ := htake s hns
      obtain ⟨pt, hpt, hptn⟩ := htake t hnt
      obtain ⟨members, hp⟩ := mem_pendingFresh (registry := registry) hps hpt
        (hpsn.trans hptn.symm) hst (fun h => hcls (hapart _ _ h))
        (fun h => hcls (hapart _ _ h).symm)
      obtain ⟨hne, hmem⟩ := members_of_pendingFresh hp
      obtain ⟨⟨p₀, u₀⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hp₀ := (hmem _ List.mem_cons_self).2
      have hdefs : ctxDefs registry.theory (readCtx l.ctx) = ctxDefs registry.theory l.ctx :=
        ctxDefs_expand _ _
      have hsame : ∀ p, resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n →
          sameNonce registry l.ctx p₀ p = true := by
        intro p hpn
        simp only [sameNonce, hcs, Bool.not_false, Bool.true_and, Bool.or_eq_true,
          decide_eq_true_eq]
        right
        rw [← hdefs, hpn, hp₀, hpsn]
      obtain ⟨cs, hc⟩ := collisionCases_freshUnique_of_same (registry := registry)
        (D := D) (next := l.next) hfr
        hps hpt (hsame _ hpsn) (hsame _ hptn) hst hcls
      exact SolvedForm.acceptedMoves_ne_nil_of_collision
        (mem_collisionMoves_of_pendingFresh_modulo (next := l.next) (sub := D.eagerSubstitution)
          hcs hp) hc hm

/-- **A fresh name that nodes of two classes generate has a move**: the eager `freshUnique` on
the name, which equates the slots of the steps that generate it, as it equates those of the
steps that take it (`acceptedMoves_ne_nil_of_generated`).  It needs nothing of the carrier: the
checker compares the names the nodes generate after the leaf's definitions, as the check does. -/
theorem hasMove_of_freshGenerated {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig} {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val ≠
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hns : GeneratesAt registry l.ctx n s) (hnt : GeneratesAt registry l.ctx n t) :
    HasMove registry D l :=
  acceptedMoves_ne_nil_of_generated hns hnt hcls

/-! ## An equation the leaf does not satisfy -/

/-- **An equation the check finds unsatisfied is one of the leaf's expansion**, whose sides
differ after the definitions as the search reads them (`equated`). -/
theorem equation_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
          cases bo <;> cases fa <;> simp only at hdv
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
log it.  At a slot without a rule, the origin of an action other than a `KU` is a chase
(`acceptedMoves_ne_nil_of_actionWithoutStep`), and that of a `KU` the search's last tier proposes
where the criteria merge two loggings of one `KU` (`actionMoves`, `knowledgeOrigin`): the check
reports a `KU` there at a class with a step, or at a class without one where another observed
action differs from it, and each case of its origin adds a step at the slot, where the leaf has
none. -/

/-- A pattern is equated with itself. -/
theorem equated_self {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {defs : List (TermMetaId × Sig.GTermPattern)}
    {k : Nat} (a : Sig.GTermPattern) : equated registry defs k a a = true := by
  simp [equated]

/-- A node of a context is one `nodesAt` returns at its slot. -/
theorem mem_nodesAt_of_mem {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ ctx) : n ∈ nodesAt ctx s :=
  List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- **A node of the leaf is an instance the check reads in the class of its slot.** -/
theorem View.mem_stepsAt_of_node {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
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
theorem logsAction_of_node {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {v : View Sig} {t : TimeMetaId}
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
theorem equationFailure_eq_none {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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

/-- **`hasRuleAt` reads no rule at a slot where the context records no node.** -/
theorem hasRuleAt_eq_false {ctx : Ctx Sig} {s : TimeMetaId}
    (h : ∀ n, Constraint.node s n ∉ ctx) : hasRuleAt ctx s = false := by
  cases hr : hasRuleAt ctx s
  · rfl
  · obtain ⟨c, hc, hcs⟩ := List.any_eq_true.mp hr
    split at hcs
    · rename_i u n
      rw [of_decide_eq_true hcs] at hc
      exact absurd hc (h n)
    · cases hcs

/-- **The search accepts the origin of a `KU` or a `K` at a slot without a rule**, and its last
tier proposes it, where the criteria merge two loggings of one `KU` and the reader reports the
action foreign there (`actionMoves`, `knowledgeOrigin`): every case of the origin adds a step at
the slot (`accept_solveAction_table`). -/
theorem acceptedMoves_ne_nil_of_knowledgeOrigin {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {next : Supply} {A : GActionPattern Sig} {s : TimeMetaId}
    (hobs : Constraint.observed A s ∈ readCtx ctx)
    (hnr : ∀ n, Constraint.node s n ∉ ctx)
    (hD : ∀ g ∈ D.graphSources, g.premise = none → g.RecordsGoalStep)
    (hmem : Reduction.solveAction s A ∈ actionMoves registry D ctx) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  obtain ⟨m, hm⟩ := accept_solveAction_table (registry := registry)
    (D := D) (next := next) hobs (hasRuleAt_eq_false hnr)
    hD
  exact AttackerMoves.acceptedMoves_ne_nil_of_actionMoves hmem hm

/-- **The arguments of a node's action read in normal form against another action** are those of
the action itself, the node's side read in normal form. -/
theorem actionArgEquations_normNode {T : GTheory Sig} {B A : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : actionArgEquations (B.normNode T) A = some eqs) :
    ∃ eqs₀, actionArgEquations B A = some eqs₀ ∧
      eqs = eqs₀.map fun e => (normNodeTerm T e.1, e.2) := by
  cases B <;> cases A <;> simp [GActionPattern.normNode, actionArgEquations] at h ⊢
  all_goals try exact h.symm
  obtain ⟨⟨rfl, hl⟩, rfl⟩ := h
  refine ⟨⟨rfl, by simpa using hl⟩, ?_⟩
  rw [List.zip_map_left]
  rfl

/-- **An action observed at a step, none of whose instances logs it, has a move**, where the
criteria merge two loggings of one `KU` and every action source of the data records a step at its
goal's slot in each of its cases.  The move is its origin, which
the search's last tier proposes for every such goal of the reader at a slot with a rule, and for
a `KU` or a `K` at a slot without one (`actionMoves`), whatever the earlier tiers propose.  At a
slot with a node, the checker reads the origin off the node, and each of its cases adds an
equation that the leaf lacks.  At a slot without a rule, each case of the origin adds a step at
the slot, by the rules or by a graph source; the origin of an action other than a `KU` is
a chase, too.  The reader reports a `KU` at a class without a step where another observed
action differs from it: its slot has no rule either. -/
theorem hasMove_of_foreignAction {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {A : GActionPattern Sig} {s : TimeMetaId}
    (hD : ∀ g ∈ D.graphSources, g.premise = none → g.RecordsGoalStep) (hcert : cert.nodes = [])
    (hku : D.kuUnique = true)
    (hff : firstFailure registry D lemmas l.ctx cert l.next =
      some (.goal (.action (.foreignAction A s)))) : HasMove registry D l := by
  intro hm
  have he := equationFailure_eq_none hff fun _ => nofun
  have ha : actionFailure registry (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx))
      (readCtx l.ctx) = some (.goal (.action (.foreignAction A s))) := by
    rcases firstFailure_cases hff with h | h | h | h | h | h | h | h | h | h | h | ⟨_, h⟩
    all_goals first | exact h | failure_of_other_condition h
  -- the reader's goal, whose origin the search's last tier proposes at a slot with a rule, and
  -- for a `KU` at a slot without one
  have hmem : (hasRuleAt l.ctx s = true ∨ ∃ t, A = .KU t) →
      Reduction.solveAction s A ∈ actionMoves registry D l.ctx := fun hrule => by
    have hc : (hasRuleAt l.ctx s || knowledgeOrigin D A) = true := by
      rcases hrule with h | ⟨t, rfl⟩
      · simp [h]
      · simp [knowledgeOrigin, hku]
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
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_head? hg, by simp [hc]⟩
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
      by_cases hr : ∃ n, Constraint.node s n ∈ l.ctx
      · -- a node at the slot
        obtain ⟨n₀, hn₀⟩ := hr
        have hrule : hasRuleAt l.ctx s = true :=
          List.any_eq_true.mpr ⟨_, hn₀, by simp⟩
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
        have hgraph : graphActionCases? registry D.graphSources l.next l.ctx s A = none := by
          unfold graphActionCases?
          split
          · rfl
          · simp [List.isEmpty_iff, List.ne_nil_of_mem (mem_nodesAt_of_mem hn₀)]
        have hcases : prunedCasesR registry D l.next l.ctx (.solveAction s A) =
            some (((nodeActionBranches registry l.next l.ctx n₁ A).map
              (withConstructionNormal registry D.constructionNormal s)).filter
              fun br => !prunedCase registry br.2) := by
          have hob : l.ctx.expand.contains (Constraint.observed A s) = true :=
            List.contains_iff_mem.mpr hc
          simp only [prunedCasesR, checkReductionFromG, hgraph, Option.orElse_none,
            checkReductionFromR, checkReductionFrom, checkSolveActionReduction, hob, ite_true, hn₁,
            Option.map_some]
        refine (Option.isSome_iff_exists.mp (FormulaMoves.searchAccept_isSome hcases
          (FormulaMoves.progresses_filter (fun c' hcase' => ?_) _))).elim fun _ ha =>
            AttackerMoves.acceptedMoves_ne_nil_of_actionMoves (hmem (.inl hrule)) ha hm
        obtain ⟨c, hcase, rfl⟩ := List.mem_map.mp hcase'
        refine AttackerMoves.progresses_withConstructionNormal _ _ ?_
        obtain ⟨a, ha, hca⟩ := List.mem_filterMap.mp hcase
        split at hca
        · cases hca
        obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hca
        by_contra hnp
        -- the node's action as the checker reads it, in normal form, is one of its actions
        obtain ⟨B, hB, rfl⟩ := Node.mem_actionsN ha
        obtain ⟨eqs₀, heqs₀, rfl⟩ := actionArgEquations_normNode heqs
        obtain ⟨e₀, he₀, hne₀⟩ := hnot s n₁ hn₁m rfl B hB eqs₀ heqs₀
        obtain ⟨e, he, hne⟩ : ∃ e ∈ eqs₀.map (fun e => (normNodeTerm registry.theory e.1, e.2)),
            equated registry (ctxDefs registry.theory (readCtx l.ctx))
              ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) e.1 e.2 = false :=
          ⟨_, List.mem_map_of_mem he₀, by rw [equated_normNodeTerm]; exact hne₀⟩
        by_cases hee : e.1 = e.2
        · rw [hee, equated_self] at hne
          cases hne
        · -- the case adds the equation, as the checker writes it, which the leaf has, so it is
          -- equated
          obtain ⟨a', b', hab'⟩ : ∃ a' b', (Constraint.eqTerm e.1 e.2).toNormal registry.theory =
              Constraint.eqTerm a' b' := by
            rcases Constraint.toNormal_eqTerm registry.theory e.1 e.2 with h | h
            · exact ⟨_, _, h⟩
            · exact ⟨_, _, h⟩
          have hk : Constraint.eqTerm a' b' ∈ readCtx l.ctx := by
            by_contra hkr
            exact hnp (FormulaMoves.progresses_case (k := Constraint.eqTerm e.1 e.2)
              (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hee⟩, rfl⟩) rfl
              (by rw [hab']; exact hkr))
          rw [← equated_of_toNormal_eqTerm registry _ _ hab', heq _ _ hk] at hne
          cases hne
      · -- no rule at the slot: the origin of a `KU`, which the last tier proposes, and that of
        -- another action, a chase
        replace hr : ∀ n, Constraint.node s n ∉ l.ctx := fun n h => hr ⟨n, h⟩
        by_cases hk : ∃ t, A = .KU t
        · exact acceptedMoves_ne_nil_of_knowledgeOrigin hc hr hD (hmem (.inr hk)) hm
        · exact acceptedMoves_ne_nil_of_actionWithoutStep hc (fun t h => hk ⟨t, h⟩) hr hD hm
    · -- no step in the class: a `KU`, at a slot without a rule, since the class has no node
      rename_i hst
      obtain ⟨t, rfl, rfl, rfl⟩ : ∃ t, A' = .KU t ∧ A = .KU t ∧ s = s' := by
        split at hcf
        · split at hcf
          · cases hcf
          · cases hcf
            exact ⟨_, rfl, rfl, rfl⟩
        · cases hcf
      have hr : ∀ n, Constraint.node s n ∉ l.ctx := fun n hn => by
        have hmem := mem_withNodes_of_node (cert := cert) hn
        unfold View.stepAt at hst
        rw [Option.map_eq_none_iff, List.find?_eq_none] at hst
        refine hst (classRep (slotClasses (readCtx l.ctx)) s.val, n.rule, s,
          ⟨s, n.rule, paramPatterns n.rule n.σ⟩) ?_ (by simp [View.rep, View.of])
        simp only [View.of, View.instances, List.mem_map, List.mem_reverse]
        exact ⟨_, ⟨_, hmem, rfl⟩, rfl⟩
      exact acceptedMoves_ne_nil_of_knowledgeOrigin hc hr hD (hmem (.inr ⟨t, rfl⟩)) hm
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
theorem twoRules_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
theorem checkNodeEqReduction_of_twoRules {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    {s t : TimeMetaId}
    {n n' : Checker.Node Sig}
    (hcls : classRep (slotClasses (readCtx ctx)) s.val = classRep (slotClasses (readCtx ctx)) t.val)
    (hst : s ≠ t) (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx)
    (hne : n.rule ≠ n'.rule) : checkNodeEqReduction T next ctx s t = some [] := by
  have hp := mem_nodePairs_of_mem hst hn hn'
  rw [Search.slotClasses_readCtx] at hcls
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
theorem nodeEq_mem_collisionMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {b tam : Bool} {s t : TimeMetaId} {n n' : Checker.Node Sig}
    (hpair : (s, t) ∈ identifiedInstances ctx) (hst : s ≠ t)
    (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx)
    (hne : n.rule ≠ n'.rule) : Reduction.nodeEq s t ∈ collisionMoves registry ctx next b tam := by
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
  exact .inl (.inl (.inl (.inr hmem)))

/-- **Two nodes of one class of slots, with two rules, give a move**: `nodeEq` on them, in the
order of their slots' numbers, which the eager collision tier proposes and the checker accepts
with no case. -/
theorem hasMove_of_twoRuleNodes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {s t : TimeMetaId} {n n' : Checker.Node Sig} (hlt : s.val < t.val)
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val =
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hn : Constraint.node s n ∈ l.ctx) (hn' : Constraint.node t n' ∈ l.ctx)
    (hne : n.rule ≠ n'.rule) : HasMove registry D l := by
  have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  have hpair := mem_identifiedInstances_of_lt (X := l.ctx) hn hn' hlt hcls
  unfold HasMove
  exact acceptedMoves_ne_nil_of_collision (cases := [])
    (nodeEq_mem_collisionMoves hpair hst hn hn' hne)
    (by simp [collisionCases, prunedCasesR, checkReductionFromG, checkReductionFromR,
      checkReductionFrom, checkNodeEqReduction_of_twoRules hcls hst hn hn' hne])

/-- **Two rules at one class of slots have a move**, the leaf's steps all nodes.  At one slot
the closer closes the leaf (`SolvedForm.rule_eq_of_leafCloses`), so it is not open; at two, `nodeEq`
on the two nodes (`hasMove_of_twoRuleNodes`). -/
theorem hasMove_of_twoRules {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {R R' : GLawfulProtocolRule Sig} {s t : TimeMetaId} (hopen : leafCloses registry l.ctx = false)
    (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next =
      some (.graph (.twoRules R R' s t))) :
    HasMove registry D l := by
  obtain ⟨n, n', hn, hn', hne, hcls⟩ := twoRules_of_firstFailure hcert hff
  rcases Nat.lt_trichotomy s.val t.val with hlt | heq | hlt
  · exact hasMove_of_twoRuleNodes hlt hcls hn hn' hne
  · have hst : s = t := by cases s; cases t; simp_all
    subst hst
    exact absurd (rule_eq_of_leafCloses hopen hn hn') hne
  · exact hasMove_of_twoRuleNodes hlt hcls.symm hn' hn (Ne.symm hne)

/-! ## A negated ordering left undecided, and an action at a slot without a step -/

/-- **A negated ordering the check finds undecided**: the leaf's expansion has it, keeps its two
slots in two classes, and orders them neither way.  Only the layout's condition reports it. -/
theorem notBefore_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
  · obtain ⟨_, h'⟩ := instanceFailure_eq_some htv; cases h'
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
  · obtain ⟨_, h'⟩ := traceFailure_eq_some htv
    cases h'

/-- **An action the check finds at a slot without a step**: the leaf's expansion observes it,
it is no `KU`, and the class of its slot has no step.  Only the condition on observed actions
reports it. -/
theorem actionWithoutStep_of_firstFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
  · obtain ⟨_, h'⟩ := instanceFailure_eq_some htv; cases h'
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
  · obtain ⟨_, h'⟩ := traceFailure_eq_some htv
    cases h'

/-- **A slot whose class has no step in the check's view has no node**: the view reads the
instance of every node, in its slot's class. -/
theorem node_not_mem_of_stepAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : Certificate Sig} {s : TimeMetaId}
    (h : (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepAt s = none) :
    ∀ n, Constraint.node s n ∉ ctx := by
  intro n hn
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

/-- **The first nodes at a chain's slots carry `KD` at its positions** (`AttackerMoves.ChainAtKD`),
at a leaf whose chains run between positions of its nodes that carry `KD` (`ChainsAtKD`) and that
the leaf test leaves open.  The nodes at one slot are then of one rule
(`AttackerMoves.rule_unique_of_leafCloses`), and whether a node carries `KD` at a position
depends on its rule alone. -/
theorem chainAtKD_of_leafCloses {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {s : TimeMetaId}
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
        exact AttackerMoves.rule_unique_of_leafCloses hcl hn h₀
  obtain ⟨⟨n, hn, a, ha⟩, m, hm, u, hu⟩ := hk s k t l hc
  obtain ⟨n₀, hn₀, hr⟩ := hhead s n hn
  obtain ⟨m₀, hm₀, hr'⟩ := hhead t m hm
  refine ⟨a.subst n₀.σ, u.subst m₀.σ, ?_, ?_⟩
  · simp [hn₀, Node.conclusion?, hr, ha, GFact.subst]
  · simp [hm₀, Node.premise?, hr', hu, GFact.subst]

/-- **The leaf places every `KU` the check reports unexplained** (`AttackerMoves.KUPlaced`).  The
check reads the constraints of the leaf first: a `KU` or an `In` premise of a node, or a `KU` or a
`K` logged at a slot without a step, where the leaf then has no node (`node_not_mem_of_stepAt`).
It then reads the premises of the steps.  The certificate has no instance of its own
(`certificate_nodes`), so a step is a node of the leaf (`withNodes_node`), whose premises are its
step's. -/
theorem kuPlaced_of_leafFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : leafFailure registry D lemmas l =
      .ok (some (.goal (.attacker (.unexplained (.KU t) s))))) :
    AttackerMoves.KUPlaced l t s := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure h
  have hcert := certificate_nodes hc
  have he := AttackerMoves.explainedFailure_of_firstFailure hff
  -- a slot without a step has no node
  have hnr : ∀ u, ¬((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepAt u).isSome =
      true → hasRuleAt l.ctx u = false := fun u hu => by
    refine Bool.eq_false_iff.mpr fun h' => ?_
    obtain ⟨c, hcm, hcv⟩ := List.any_eq_true.mp h'
    cases c with
    | node u' n =>
        simp only [decide_eq_true_eq] at hcv
        subst hcv
        exact node_not_mem_of_stepAt (by simpa using hu) n hcm
    | _ => cases hcv
  rw [explainedFailure_eq] at he
  dsimp only at he
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
  cases hfe
  rcases AttackerMoves.orElse_eq_some' hf with h1 | h2
  · -- a constraint of the context
    obtain ⟨c, hcm, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | node s' n =>
        -- a premise of a node, in the state before its step
        obtain ⟨G, hG, hGv⟩ := List.exists_of_findSome?_eq_some hcv
        cases G <;> simp only at hGv <;> (repeat' split at hGv) <;>
          first
            | (cases hGv; done)
            | (cases hGv; exact .inl (AttackerMoves.hasPremise_of_mem hcm hG))
            | (cases hGv; exact .inr (.inl (AttackerMoves.hasPremise_of_mem hcm hG)))
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a with
            | action A s' =>
                cases A <;> simp only at hcv <;> (repeat' split at hcv) <;>
                  first
                    | (cases hcv; done)
                    | (cases hcv; exact .inr (.inr (.inl ⟨Ctx.mem_expand_of_mem hcm rfl,
                        hnr _ (by assumption)⟩)))
                    | (cases hcv; exact .inr (.inr (.inr ⟨Ctx.mem_expand_of_mem hcm rfl,
                        hnr _ (by assumption)⟩)))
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
    -- the premise under the node's substitution, a premise of the node
    have hPσ : P.subst nn.σ = F := (GFactPattern.subst_congr P fun m hm =>
      inst_of_paramPatterns (Node.mem_params_of_premise (n := nn) hP m hm)).symm.trans hPF
    have hmem : l.ctx.hasPremise F s' = true :=
      AttackerMoves.hasPremise_of_mem hnn (List.mem_map.mpr ⟨P, hP, hPσ⟩)
    cases F <;> simp only at h4 <;> (repeat' split at h4) <;>
      first
        | (cases h4; done)
        | (cases h4; exact .inl hmem)
        | (cases h4; exact .inr (.inl hmem))

/-- **Every `KD` the check reports unexplained is a premise of a node of the leaf at its slot.**
The check reads the premises of the leaf's nodes first, and then the premises of the steps.  The
certificate has no instance of its own (`certificate_nodes`), so a step is a node of the leaf
(`withNodes_node`), whose premises are its step's. -/
theorem kdPlaced_of_leafFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : leafFailure registry D lemmas l =
      .ok (some (.goal (.attacker (.unexplained (.KD t) s))))) :
    l.ctx.hasPremise (.KD t) s = true := by
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure h
  have hcert := certificate_nodes hc
  have he := AttackerMoves.explainedFailure_of_firstFailure hff
  rw [explainedFailure_eq] at he
  dsimp only at he
  obtain ⟨f, hf, hfe⟩ := Option.map_eq_some_iff.mp he
  cases hfe
  rcases AttackerMoves.orElse_eq_some' hf with h1 | h2
  · -- a constraint of the context
    obtain ⟨c, hcm, hcv⟩ := List.exists_of_findSome?_eq_some h1
    cases c with
    | node s' n =>
        -- a premise of a node, in the state before its step
        obtain ⟨G, hG, hGv⟩ := List.exists_of_findSome?_eq_some hcv
        cases G <;> simp only at hGv <;> (repeat' split at hGv) <;>
          first
            | (cases hGv; done)
            | (cases hGv; exact AttackerMoves.hasPremise_of_mem hcm hG)
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b <;> cases a with
            | action A s' =>
                -- a logged `KU` or `K` is reported as a `KU`
                cases A <;> simp only at hcv <;> (repeat' split at hcv) <;> cases hcv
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
    -- the premise under the node's substitution, a premise of the node
    have hPσ : P.subst nn.σ = F := (GFactPattern.subst_congr P fun m hm =>
      inst_of_paramPatterns (Node.mem_params_of_premise (n := nn) hP m hm)).symm.trans hPF
    have hmem : l.ctx.hasPremise F s' = true :=
      AttackerMoves.hasPremise_of_mem hnn (List.mem_map.mpr ⟨P, hP, hPσ⟩)
    cases F <;> simp only at h4 <;> (repeat' split at h4) <;>
      first
        | (cases h4; done)
        | (cases h4; exact hmem)

/-! ## Eager substitution leaves no fresh name taken under another pattern

Where the search substitutes a context's definitions as soon as it has them
(`CriteriaData.eagerSubstitution`), a leaf at which it has no move has no definition left to
substitute: the substitution is the search's first tier (`substitutionMove?`).  A fresh name that a
node takes under a pattern its definitions change mentions a defined metavariable `?x`, and so does
the node's instance: every node has an instance that covers its rule's parameters, at every context
the checker reaches (`Invariant.takersCover`).  Then either the substitution of `?x`'s definition
`t` is pending, a move, or `?x` is a sorted metavariable defined as an application, which the
closers close (`leafCloses_of_sort`). -/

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
  | formula φ | solved φ => exact formulaAnyMeta_mono hpq φ h
  | termCondition cond => cases cond <;> exact patAnyMeta_mono hpq _ h
  | irreducible a => exact patAnyMeta_mono hpq a h
  | irreducibleAC a => exact patAnyMeta_mono hpq a h
  | node _ n => exact patAnyMetaList_mono hpq _ h
  | edge _ _ _ _ | chain _ _ _ _ | last _ => exact h

variable {sorted : List TermMetaId}

/-- **A context's definitions define each metavariable once**: `addDef` adds a definition only of
a metavariable without one. -/
theorem ctxDefs_nodup (T : GTheory Sig) (ctx : Ctx Sig) :
    ((ctxDefs T ctx).map Prod.fst).Nodup := by
  have key : ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (defs.map Prod.fst).Nodup → ((ps.foldl (addDef (sortedMetas ctx)) defs).map Prod.fst).Nodup := by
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
  rw [ctxDefs_eq_foldl]
  exact key _ [] List.nodup_nil

/-- **A metavariable has one definition among a context's.** -/
theorem eq_of_mem_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t u : Sig.GTermPattern} (ht : (x, t) ∈ ctxDefs T ctx) (hu : (x, u) ∈ ctxDefs T ctx) :
    t = u := by
  have := List.inj_on_of_nodup_map (ctxDefs_nodup T ctx) ht hu rfl
  simpa using this

/-- A filter of a list as long as the context and other than it is not the context. -/
theorem filter_ne_of_length {p : Constraint Sig → Bool} {D ctx : Ctx Sig}
    (hlen : D.length = ctx.length) (hne : D ≠ ctx) : D.filter p ≠ ctx := fun h => by
  have hl : (D.filter p).length = D.length := by rw [h, hlen]
  exact hne ((List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp hl)).symm.trans h)

/-- **A dropped definition does not make a changed context the context again**: what remains is
a part of a list as long as the context, and other than it. -/
theorem dropDefinition_ne_of_length {x : TermMetaId} {t : Sig.GTermPattern} {D ctx : Ctx Sig}
    (hlen : D.length = ctx.length) (hne : D ≠ ctx) : dropDefinition x t D ≠ ctx := by
  rcases dropDefinition_cases x t D with he | ⟨he, -⟩
  · rw [he]; exact hne
  · rw [he]; exact filter_ne_of_length hlen hne

/-- **…and so with the definition stated in front**: where the drop keeps the definition in front,
the case is longer than the context; where it drops it, what remains is a part of the rest. -/
theorem dropDefinition_cons_ne {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {D ctx : Ctx Sig} (hlen : D.length = ctx.length) (hne : D ≠ ctx) :
    dropDefinition x t ((Constraint.eqTerm (.metaVar x) t).toNormal T :: D) ≠ ctx := by
  rcases dropDefinition_cases x t ((Constraint.eqTerm (.metaVar x) t).toNormal T :: D) with
    he | ⟨he, hrest⟩
  · rw [he]
    intro h
    have := congrArg List.length h
    simp only [List.length_cons] at this
    omega
  · rw [he]
    cases hq : isSubstEquation x t ((Constraint.eqTerm (.metaVar x) t).toNormal T)
    · exfalso
      have := hrest _ List.mem_cons_self hq
      rcases Constraint.toNormal_eqTerm T (.metaVar x) t with h' | h' <;> rw [h'] at this <;>
        simp [normNodeTerm_metaVar, Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] at this
    · rw [List.filter_cons_of_neg (by simp [hq])]
      exact filter_ne_of_length hlen hne

/-- **The substitution of a pending definition is a move**: where the search substitutes
definitions, `(x, t)` is a definition it substitutes (`substitutable`), and a constraint of the
context other than that definition's equation mentions `?x` and changes when `?x` is replaced, as
the checker writes it (`Constraint.substituteNormal`), the substitution move offers something
(`substitutionMove?`). -/
theorem substitutionMove?_isSome {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} (he : D.eagerSubstitution = true) {x : TermMetaId}
    {t : Sig.GTermPattern} (hs : (x, t) ∈ substitutable registry ctx)
    (hd : (x, t) ∈ ctxDefs registry.theory ctx) (hxt : x ∉ t.metas)
    {c : Constraint Sig} (hc : c ∈ ctx) (hdef : definesIn x t c = false)
    (hxc : constraintAnyMeta (· == x) c = true)
    (hch : c.substituteNormal registry.theory x t ≠ c) :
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
  have hcs : ∃ c', checkSubstituteReduction registry next ctx x t
      (substitutePos registry.theory ctx x t) = some [c'] ∧ c'.2 ≠ ctx := by
    have hxt' : t.metas.contains x = false := by simpa using hxt
    have hdef : (GTermPattern.metaVar x, t) ∈ ctxEqPairs registry.theory ctx ∨
        (t, GTermPattern.metaVar x) ∈ ctxEqPairs registry.theory ctx :=
      mem_ctxEqPairs_of_mem_ctxDefs hd
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp
      (checkSubstituteReduction_isSome (next := next) (pos := substitutePos registry.theory ctx x t)
        hxt' (.inr (.inr hdef)))
    rcases checkSubstituteReduction_cases hcs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, hcs, dropDefinition_ne_of_length (List.length_map _) (map_ne_self_of_mem hc hch)⟩
    · refine ⟨_, hcs, ?_⟩
      simp only [Supply.case, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      exact dropDefinition_cons_ne (List.length_map _) (map_ne_self_of_mem hc hch)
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
      unfold substitutionFor?
      dsimp only
      split
      · rename_i hcond
        exfalso
        simp only [Bool.not_eq_true', List.any_eq_false] at hcond
        exact hcond c hc (by simp [hdef, hxc])
      · rw [substituteCase?_eq_some.mpr ⟨hc', hc'ne⟩]
        rfl

/-- **Where the substitution move offers something, the search has a move**: it takes it
first and alone, and its data apply no destructor. -/
theorem acceptedMoves_ne_nil_of_substitutionMove? {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : (substitutionMove? registry D ctx next).isSome = true) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  have hs : simplificationMove? registry D ctx memo next = some m := by
    unfold simplificationMove?
    rw [hm]
  unfold acceptedMoves rankedMoves
  rw [hs]
  simp [FormulaMoves.dck_of_substitutionMove? hm]

/-- A fresh name a node of the context takes is the term of one of its `Fr` premises. -/
theorem mem_freshTakenList {ctx : Ctx Sig} {p : Sig.GTermPattern} {u : TimeMetaId}
    (h : (p, u) ∈ freshTakenList ctx) :
    ∃ n, Constraint.node u n ∈ ctx ∧ GFactPattern.Fr p ∈ n.premises := by
  obtain ⟨c, hc, hcu⟩ := List.mem_flatMap.mp h
  cases c with
  | node u' n =>
      obtain ⟨p', hp', he⟩ := List.mem_map.mp hcu
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨n, hc, Node.fr_mem_premises_of_freshTaken hp'⟩
  | _ => cases hcu

/-- **The leaf has a constraint that mentions a defined metavariable of a fresh name a node takes,
and that a substitution changes, as the checker writes it**: the node, whose instance covers the
parameters of its rule, as the instance of every node does (`TakersCover`); the substitution
removes `?x` from every parameter's pattern, and what the checker writes names no other
metavariable (`Constraint.substituteNormal_ne`). -/
theorem exists_constraint_of_freshTaken {ctx : Ctx Sig} {p : Sig.GTermPattern} {u : TimeMetaId}
    (h : (p, u) ∈ freshTakenList ctx) (hcov : TakersCover ctx)
    {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern} (hxt : x ∉ t.metas)
    (hxp : x ∈ p.metas) :
    ∃ c ∈ ctx, (∀ φ, c ≠ .formula φ) ∧ constraintAnyMeta (· == x) c = true ∧
      c.substituteNormal T x t ≠ c := by
  obtain ⟨n, hn, hF⟩ := mem_freshTakenList h
  obtain ⟨P, hP, hPe⟩ := List.mem_map.mp hF
  cases P with
  | Fr q =>
      simp only [GFact.subst, GFact.Fr.injEq] at hPe
      subst hPe
      obtain ⟨m, hm, hxm⟩ := exists_of_mem_metas_subst n.σ q hxp
      -- the parameter is one of the rule's, which the instance of every node covers
      have hmp : m ∈ n.rule.rule.params :=
        Node.mem_params_of_premise (n := n) hP m (by simpa [GFact.metas] using hm)
      have hlt : m.val < n.inst.length := hcov u n hn m hmp
      have hσ : n.σ m = n.inst[m.val] := by
        simp [Node.σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hσ] at hxm
      refine ⟨_, hn, (fun _ h => nomatch h), ?_, ?_⟩
      · simp only [constraintAnyMeta]
        exact patAnyMetaList_of_mem _ _ (List.getElem_mem hlt) hxm
      · refine Constraint.substituteNormal_ne ?_ ?_
        · simp only [Constraint.termMetas, Checker.Node.metas, List.mem_flatMap]
          exact ⟨m, hmp, by rw [hσ]; exact hxm⟩
        · simp only [Constraint.substitute, Constraint.termMetas, Checker.Node.metas,
            List.mem_flatMap, not_exists, not_and]
          intro y hy hxy
          have hly : y.val < n.inst.length := hcov u n hn y hy
          simp only [Checker.Node.σ, Checker.Node.subst, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hly, Option.map_some,
            Option.getD_some] at hxy
          exact not_mem_metas_subst_substAt hxt _ hxy
  | _ => simp [GFact.subst] at hPe

/-- **A sorted metavariable that the definitions define as an application has a sort condition
the leaf does not meet**, under every certificate: the condition is on the metavariable, which
resolves to an application, and no application meets a sort condition (`sortMet`).  The search's
substitution leaves such a definition alone (`substitutable`). -/
theorem unmetSort_of_sortedApplication {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : defsSubst (ctxDefs registry.theory (readCtx ctx)) x = t)
    (hsort : (appliesSymbol t && (atomMetas ctx).contains x) = true) :
    ∃ c, Constraint.termCondition c ∈ readCtx ctx ∧ condPattern c = .metaVar x ∧
      ∀ cert, sortMet (View.of registry (readCtx ctx) cert) c = false := by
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
      have hcond : cond = .isFresh (.metaVar x) ∨ cond = .isConst (.metaVar x) := by
        cases cond with
        | isFresh q => cases q <;> simp at hc'e; subst hc'e; exact .inl rfl
        | isConst q => cases q <;> simp at hc'e; subst hc'e; exact .inr rfl
      exact ⟨cond, Ctx.mem_expand_of_mem hc' rfl, by rcases hcond with rfl | rfl <;> rfl,
        fun cert => hnotmet cert cond hcond⟩
  | _ => simp at hc'e

/-- **A definition the leaf has, of a metavariable a constraint other than its defining equation
mentions and that a substitution changes, is a move or a sort condition the leaf does not meet**,
where the search substitutes definitions: the substitution, where the search takes the definition
(`substitutable`, `substitutionMove?_isSome`); else the metavariable is sorted and the definition
an application, and a sort condition on the metavariable is not met
(`unmetSort_of_sortedApplication`). -/
theorem move_or_unmetSort_of_def {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    {x : TermMetaId} (hdef : hasDef (ctxDefs registry.theory (readCtx ctx)) x = true)
    {t : Sig.GTermPattern} (ht : defsSubst (ctxDefs registry.theory (readCtx ctx)) x = t)
    {c : Constraint Sig} (hc : c ∈ ctx) (hdefines : definesIn x t c = false)
    (hxc : constraintAnyMeta (· == x) c = true)
    (hch : c.substituteNormal registry.theory x t ≠ c) :
    acceptedMoves registry D ctx memo next ≠ [] ∨
      appliesSymbol t = true ∧ ∃ c, Constraint.termCondition c ∈ readCtx ctx ∧
        condPattern c = .metaVar x ∧
        ∀ cert, sortMet (View.of registry (readCtx ctx) cert) c = false := by
  have hdefs : ctxDefs registry.theory (readCtx ctx) = ctxDefs registry.theory ctx :=
    ctxDefs_expand _ _
  have hmem := mem_defs_of_hasDef hdef
  have hxt := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
  rw [ht] at hmem hxt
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
    exact .inl (acceptedMoves_ne_nil_of_substitutionMove?
      (substitutionMove?_isSome he hsub hmem hxt hc hdefines hxc hch))
  · exact .inr ⟨((Bool.and_eq_true _ _).mp hsort).1, unmetSort_of_sortedApplication ht hsort⟩

/-- **A metavariable with a sort condition of its own and a definition is defined by an
application**, at a leaf where the search substitutes definitions and has no move: a definition
by a metavariable or a name the search substitutes (`substitutable`), and the sort condition on
`?x` mentions `?x` and changes when it is substituted (`substitutionMove?_isSome`). -/
theorem appliesSymbol_of_sortedDef {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    (hm : acceptedMoves registry D ctx memo next = [])
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {x : TermMetaId} (hp : condPattern c = .metaVar x)
    (hdef : hasDef (ctxDefs registry.theory (readCtx ctx)) x = true) :
    ∃ h bs, defsSubst (ctxDefs registry.theory (readCtx ctx)) x = .func h bs := by
  have hdefs : ctxDefs registry.theory (readCtx ctx) = ctxDefs registry.theory ctx :=
    ctxDefs_expand _ _
  have hmem := mem_defs_of_hasDef hdef
  have hxt := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
  rw [hdefs] at hmem hxt ⊢
  generalize ht : defsSubst (ctxDefs registry.theory ctx) x = t at hmem hxt ⊢
  cases happ : appliesSymbol t
  · -- the substitution is pending
    exfalso
    have hsub : (x, t) ∈ substitutable registry ctx := by
      unfold substitutable
      split
      · rename_i hnil; rw [hnil] at hmem; cases hmem
      · exact List.mem_filter.mpr ⟨hmem, by simp [happ]⟩
    have hxc : constraintAnyMeta (· == x) (Constraint.termCondition c) = true := by
      cases c <;> simp only [condPattern] at hp <;> subst hp <;>
        simp [constraintAnyMeta, patAnyMeta]
    have hch : (Constraint.termCondition c).substituteNormal registry.theory x t ≠
        Constraint.termCondition c := by
      refine Constraint.substituteNormal_ne ?_ ?_
      · cases c <;> simp only [condPattern] at hp <;> subst hp <;>
          simp [Constraint.termMetas, GTermCondition.metas, GTerm.metas]
      · cases c <;> simp only [condPattern] at hp <;> subst hp <;>
          simpa [Constraint.substitute, Constraint.termMetas, GTermCondition.metas,
            GTermCondition.subst, substAt] using hxt
    exact acceptedMoves_ne_nil_of_substitutionMove?
      (substitutionMove?_isSome he hsub hmem hxt hc rfl hxc hch) hm
  · cases t with
    | func h bs => exact ⟨h, bs, rfl⟩
    | metaVar _ | fresh _ | const _ => cases happ

/-! ## Eager substitution at a normal-form condition

At a leaf without a move, where the search substitutes definitions as soon as it has them, no
substitution is pending (`noMove_not_pending`): a definition of a metavariable of a normal-form
condition by a term with normal-form instances under normal values is substituted into the
condition, and a defined metavariable of a definition into the equation the definition is read
off, unless the metavariable is sorted and its definition an application, which the search keeps
as it stands (`substitutable`).  What is left of a normal-form condition the leaf fails is then a
residual case (`reducible_residual`, `SubstitutedResidual`). -/

/-- **A sorted metavariable has a sort condition of the context on it** (`atomMetas`). -/
theorem exists_sortCond_of_atomMetas {ctx : Ctx Sig} {x : TermMetaId} (h : x ∈ atomMetas ctx) :
    ∃ c, Constraint.termCondition c ∈ ctx ∧ condPattern c = .metaVar x := by
  obtain ⟨c', hc', hc'e⟩ := List.mem_filterMap.mp h
  cases c' with
  | termCondition cond =>
      cases cond with
      | isFresh q => cases q <;> simp at hc'e; subst hc'e; exact ⟨_, hc', rfl⟩
      | isConst q => cases q <;> simp at hc'e; subst hc'e; exact ⟨_, hc', rfl⟩
  | _ => simp at hc'e

/-- **No sort condition on a metavariable defined by an application is met**, under every
certificate: the metavariable resolves to an application, and no application meets a sort
condition (`sortMet`). -/
theorem sortMet_eq_false_of_appliesSymbol {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {x : TermMetaId} {c : GTermCondition Sig.toGTermSignature} (hp : condPattern c = .metaVar x)
    (happ : appliesSymbol (defsSubst (ctxDefs registry.theory (readCtx ctx)) x) = true)
    (cert : Certificate Sig) : sortMet (View.of registry (readCtx ctx) cert) c = false := by
  have hv : (View.of registry (readCtx ctx) cert).res (.metaVar x) =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1)
        (defsSubst (ctxDefs registry.theory (readCtx ctx)) x) :=
    resolveN_metaVar_step (ctxDefs_acyclic _ _) x
  generalize defsSubst (ctxDefs registry.theory (readCtx ctx)) x = t at happ hv
  unfold appliesSymbol at happ
  split at happ
  · rw [resolveN_func_map] at hv
    cases c <;> simp only [condPattern] at hp <;> subst hp <;> simp [sortMet, hv]
  · cases happ

/-- **A definition the search substitutes**: one of the context's, but that of a sorted
metavariable by an application (`substitutable`). -/
theorem mem_substitutable_of_hasDef {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {x : TermMetaId} (hdef : hasDef (ctxDefs registry.theory ctx) x = true)
    (hns : ¬ (x ∈ atomMetas ctx ∧
      appliesSymbol (defsSubst (ctxDefs registry.theory ctx) x) = true)) :
    (x, defsSubst (ctxDefs registry.theory ctx) x) ∈ substitutable registry ctx := by
  have hmem := mem_defs_of_hasDef hdef
  unfold substitutable
  split
  · rename_i hnil
    rw [hnil] at hmem
    cases hmem
  · refine List.mem_filter.mpr ⟨hmem, ?_⟩
    cases ha : appliesSymbol (defsSubst (ctxDefs registry.theory ctx) x)
    · simp [ha]
    · have hx : x ∉ atomMetas ctx := fun h => hns ⟨h, ha⟩
      simp [ha, hx]

/-- **No substitution is pending at a leaf without a move**, where the search substitutes
definitions: a constraint other than the defining equation of a definition the search substitutes,
that mentions its metavariable and changes when it is substituted, makes the substitution a move
(`substitutionMove?_isSome`). -/
theorem noMove_not_pending {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    (hm : acceptedMoves registry D ctx memo next = []) {x : TermMetaId}
    (hdef : hasDef (ctxDefs registry.theory ctx) x = true)
    (hns : ¬ (x ∈ atomMetas ctx ∧
      appliesSymbol (defsSubst (ctxDefs registry.theory ctx) x) = true))
    {c : Constraint Sig} (hc : c ∈ ctx)
    (hdefines : definesIn x (defsSubst (ctxDefs registry.theory ctx) x) c = false)
    (hxc : constraintAnyMeta (· == x) c = true)
    (hch : c.substituteNormal registry.theory x (defsSubst (ctxDefs registry.theory ctx) x) ≠ c) :
    False :=
  acceptedMoves_ne_nil_of_substitutionMove? (memo := memo)
    (substitutionMove?_isSome he (mem_substitutable_of_hasDef hdef hns) (mem_defs_of_hasDef hdef)
      (not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef) hc hdefines hxc hch) hm

/-- **A normal-form condition on a pattern that mentions `?x` changes when `?x` is replaced by a
term with normal-form instances under normal values**, as the checker writes it
(`Constraint.substitute`). -/
theorem irreducible_substituteNormal_ne {T : GTheory Sig} {p : Sig.GTermPattern} {x : TermMetaId}
    {t : Sig.GTermPattern} (hx : x ∈ p.metas) (hxt : x ∉ t.metas) (hn : evalNormal T t = true) :
    (Constraint.irreducible p).substituteNormal T x t ≠ .irreducible p :=
  Constraint.substituteNormal_ne (by simpa [Constraint.termMetas] using hx)
    (by simpa [Constraint.substitute, hn, Constraint.termMetas] using
      not_mem_metas_subst_substAt hxt p)

/-- **A definition is read off a positive equation of the context**, split along argument-wise
heads (`ctxEqPairs`). -/
theorem exists_eqAtom_of_mem_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : (x, t) ∈ ctxDefs T ctx) :
    ∃ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx ∧
      ((.metaVar x, t) ∈ alignArgwise T.argwise alignDepth a b ∨
        (t, .metaVar x) ∈ alignArgwise T.argwise alignDepth a b) := by
  have key : ∀ e ∈ ctxEqPairs T ctx, ∃ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx ∧
      e ∈ alignArgwise T.argwise alignDepth a b := by
    intro e he
    obtain ⟨c, hc, hce⟩ := List.mem_flatMap.mp he
    split at hce
    · exact ⟨_, _, hc, hce⟩
    · cases hce
  rcases mem_ctxEqPairs_of_mem_ctxDefs h with h | h
  · obtain ⟨a, b, hc, he⟩ := key _ h
    exact ⟨a, b, hc, .inl he⟩
  · obtain ⟨a, b, hc, he⟩ := key _ h
    exact ⟨a, b, hc, .inr he⟩

/-- **The metavariables of the parts an equation is split into are the equation's.** -/
theorem metas_of_mem_alignArgwise {argwise : Sig.FunSym → Bool} {n : Nat}
    {a b : Sig.GTermPattern} {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e ∈ alignArgwise argwise n a b) {y : TermMetaId}
    (hy : y ∈ e.1.metas ∨ y ∈ e.2.metas) : y ∈ a.metas ∨ y ∈ b.metas := by
  have h := alignArgwise_of (fun q => ∀ z ∈ q.metas, z ∈ a.metas ∨ z ∈ b.metas)
    (fun f as hq x hx z hz => hq z (by
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨x, hx, hz⟩))
    argwise n a b (fun z hz => .inl hz) (fun z hz => .inr hz) e he
  rcases hy with hy | hy
  · exact h.1 y hy
  · exact h.2 y hy

/-- **A positive equation that mentions `?y` and is not its definition is a pending
substitution**: it mentions `?y`, and changes when `?y` is replaced by a term without it, as the
checker writes it. -/
theorem eqAtom_pending {T : GTheory Sig} {a b : Sig.GTermPattern} {y : TermMetaId}
    {u : Sig.GTermPattern} (hy : y ∈ a.metas ∨ y ∈ b.metas) (hyu : y ∉ u.metas)
    (hdef : definesAt y u (.atom true (.mEq a b)) = false) :
    constraintAnyMeta (· == y) (Constraint.formula (.atom true (.mEq a b))) = true ∧
      (Constraint.formula (.atom true (.mEq a b))).substituteNormal T y u ≠
        Constraint.formula (.atom true (.mEq a b)) := by
  refine ⟨?_, Constraint.substituteNormal_ne ?_ ?_⟩
  · simp only [constraintAnyMeta, formulaAnyMeta, Bool.or_eq_true]
    exact hy.imp (patAnyMeta_of_mem _) (patAnyMeta_of_mem _)
  · simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
      TraceFormula.termMetas] using hy
  · simp [Constraint.substitute, substFormula, hdef, NNFFormula.captureFree, NNFFormula.subst,
      FormulaAtom.subst, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.termMetas, not_mem_metas_subst_substAt hyu]

/-- **The equation a definition is read off is a pending substitution of every defined
metavariable of the definition**: it mentions the metavariable, it is no definition of it (the
definitions have no cycle), and it changes when the metavariable's definition is substituted. -/
theorem pending_of_defMeta {T : GTheory Sig} {ctx : Ctx Sig} {m y : TermMetaId}
    (hm : hasDef (ctxDefs T ctx) m = true) (hy : y ∈ (defsSubst (ctxDefs T ctx) m).metas)
    (hyd : hasDef (ctxDefs T ctx) y = true) :
    ∃ c ∈ ctx, definesIn y (defsSubst (ctxDefs T ctx) y) c = false ∧
      constraintAnyMeta (· == y) c = true ∧
      c.substituteNormal T y (defsSubst (ctxDefs T ctx) y) ≠ c := by
  have hac := ctxDefs_acyclic T ctx
  obtain ⟨a, b, hc, hab⟩ := exists_eqAtom_of_mem_ctxDefs (mem_defs_of_hasDef hm)
  have hyu := not_mem_metas_defsSubst hac hyd
  have hyab : y ∈ a.metas ∨ y ∈ b.metas := by
    rcases hab with he | he
    · exact metas_of_mem_alignArgwise he (.inr hy)
    · exact metas_of_mem_alignArgwise he (.inl hy)
  -- the equation is no definition of `?y`: the only part of an equation with a metavariable for a
  -- side is the equation, which would be `?m`'s definition too
  have hdef : definesAt y (defsSubst (ctxDefs T ctx) y) (.atom true (.mEq a b)) = false := by
    cases hd : definesAt y (defsSubst (ctxDefs T ctx) y) (.atom true (.mEq a b))
    · rfl
    exfalso
    simp only [definesAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    have cyc : defsSubst (ctxDefs T ctx) m = .metaVar y →
        defsSubst (ctxDefs T ctx) y = .metaVar m → False := fun h1 h2 =>
      hac m (.tail (.single ⟨hm, by rw [h1]; simp⟩) ⟨hyd, by rw [h2]; simp⟩)
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hpart : ∀ e ∈ alignArgwise T.argwise alignDepth (.metaVar y)
          (defsSubst (ctxDefs T ctx) y), e = (.metaVar y, defsSubst (ctxDefs T ctx) y) := by
        intro e he
        simpa [alignArgwise, alignDepth] using he
      rcases hab with he | he <;> have h := hpart _ he <;>
        simp only [Prod.mk.injEq, GTerm.metaVar.injEq] at h
      · obtain ⟨rfl, -⟩ := h
        exact hyu hy
      · exact cyc h.1 h.2.symm
    · have hpart : ∀ e ∈ alignArgwise T.argwise alignDepth (defsSubst (ctxDefs T ctx) y)
          (.metaVar y), e = (defsSubst (ctxDefs T ctx) y, .metaVar y) := by
        intro e he
        have he' : e ∈ alignArgwise T.argwise (alignDepth - 1 + 1) (defsSubst (ctxDefs T ctx) y)
            (.metaVar y) := he
        simp only [alignArgwise, List.mem_cons] at he'
        rcases he' with he' | he'
        · exact he'
        · split at he'
          · rename_i h
            cases h
          · simp at he'
      rcases hab with he | he <;> have h := hpart _ he <;>
        simp only [Prod.mk.injEq, GTerm.metaVar.injEq] at h
      · exact cyc h.2 h.1.symm
      · obtain ⟨-, rfl⟩ := h
        exact hyu hy
  exact ⟨_, hc, hdef, eqAtom_pending hyab hyu hdef⟩

/-- **The equation a definition is read off, where the context does not have the definition as
an equation of its own, is a pending substitution of the defined metavariable**: it mentions the
metavariable, it is no definition of it as it stands, and it changes when the definition is
substituted. -/
theorem pending_of_unequated {T : GTheory Sig} {ctx : Ctx Sig} {m : TermMetaId}
    (hm : hasDef (ctxDefs T ctx) m = true)
    (hne : ¬ ∃ d ∈ ctx, isEquationOf (defsSubst (ctxDefs T ctx) m) (.metaVar m) d = true) :
    ∃ c ∈ ctx, definesIn m (defsSubst (ctxDefs T ctx) m) c = false ∧
      constraintAnyMeta (· == m) c = true ∧
      c.substituteNormal T m (defsSubst (ctxDefs T ctx) m) ≠ c := by
  obtain ⟨a, b, hc, hab⟩ := exists_eqAtom_of_mem_ctxDefs (mem_defs_of_hasDef hm)
  have hmt := not_mem_metas_defsSubst (ctxDefs_acyclic T ctx) hm
  have hmab : m ∈ a.metas ∨ m ∈ b.metas := by
    rcases hab with he | he
    · exact metas_of_mem_alignArgwise he (.inl (by simp))
    · exact metas_of_mem_alignArgwise he (.inr (by simp))
  have hdef : definesAt m (defsSubst (ctxDefs T ctx) m) (.atom true (.mEq a b)) = false := by
    cases hd : definesAt m (defsSubst (ctxDefs T ctx) m) (.atom true (.mEq a b))
    · rfl
    exfalso
    refine hne ⟨_, hc, ?_⟩
    simp only [definesAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [isEquationOf, Constraint.eqTerm]
  exact ⟨_, hc, hdef, eqAtom_pending hmab hmt hdef⟩

/-- **Every sort condition of a leaf that passes the condition on equations is met**, after the
definitions: the condition tests them (`equationFailure`). -/
theorem sortMet_of_equationFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : Certificate Sig}
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ readCtx ctx) :
    sortMet (View.of registry (readCtx ctx) cert) c = true := by
  unfold equationFailure at h
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
  have := h _ hc
  simp only at this
  split at this
  · assumption
  · cases this

/-- **Eager substitution leaves every logged `KU` as the definitions resolve it**, at a leaf where
the search has no move and that meets every sort condition it records under a certificate: a
logged pattern the definitions change mentions a defined metavariable
(`exists_hasDef_of_resolveN_ne`), whose definition does not mention it, and the observation is no
defining equation, so its substitution is a move or the metavariable has a sort condition the leaf
does not meet (`move_or_unmetSort_of_def`). -/
theorem logged_resolved_of_eager {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    {cert : Certificate Sig}
    (hsorts : ∀ c, Constraint.termCondition c ∈ readCtx ctx →
      sortMet (View.of registry (readCtx ctx) cert) c = true)
    (hm : acceptedMoves registry D ctx memo next = [])
    {t : Sig.GTermPattern} {j : TimeMetaId} (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx) :
    (Resolved.of registry (readCtx ctx)).res t = t := by
  rw [Resolved.of_res]
  by_contra hne
  obtain ⟨x, hxt, hdef⟩ := exists_hasDef_of_resolveN_ne hne
  have hx := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
  have hxc : constraintAnyMeta (· == x) (Constraint.observed (.KU t) j) = true := by
    simp only [Constraint.observed, constraintAnyMeta, formulaAnyMeta]
    exact patAnyMeta_of_mem _ hxt
  -- the substitution removes `?x` from the observation, as the checker writes it too
  have hch : (Constraint.observed (.KU t) j).substituteNormal registry.theory x
      (defsSubst (ctxDefs registry.theory (readCtx ctx)) x) ≠ Constraint.observed (.KU t) j := by
    refine Constraint.substituteNormal_ne ?_ ?_
    · simpa [Constraint.observed, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.termMetas] using hxt
    · simpa [Constraint.observed, Constraint.substitute, substFormula, definesAt,
        NNFFormula.captureFree, NNFFormula.subst, FormulaAtom.subst, GAction.subst,
        Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using not_mem_metas_subst_substAt hx t
  rcases move_or_unmetSort_of_def (registry := registry)
      (memo := memo) (next := next) (D := D) he hdef rfl
      (observed_of_mem_expand hoj) rfl hxc hch with h | ⟨-, c, hc, -, hnm⟩
  · exact h hm
  · have := hsorts c hc
    rw [hnm cert] at this
    cases this

/-- **Eager substitution leaves no node that takes a fresh name under a pattern other than the
name** (`UnrestatedFresh`), at a leaf where the search has no move and that meets every sort
condition it records under a certificate, where every node has an instance that covers its rule's
parameters (`TakersCover`, at every context the checker reaches: `Invariant.takersCover`).  The
node takes the name under a pattern its definitions change, so the pattern mentions a defined
metavariable `?x` (`exists_hasDef_of_resolveN_ne`), whose definition does not mention it, and the
node mentions `?x` and changes when it is substituted (`exists_constraint_of_freshTaken`): the
substitution is a move, or `?x` has a sort condition the leaf does not meet
(`move_or_unmetSort_of_def`). -/
theorem not_unrestatedFresh_of_eager {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {l : OpenLeaf Sig}
    {n : Sig.GTermPattern} (he : D.eagerSubstitution = true) {cert : Certificate Sig}
    (hsorts : ∀ c, Constraint.termCondition c ∈ readCtx l.ctx →
      sortMet (View.of registry (readCtx l.ctx) cert) c = true)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = [])
    (hcov : TakersCover l.ctx) : ¬UnrestatedFresh registry l.ctx n := by
  rintro ⟨p, u, hfp, hres, hpn⟩
  obtain ⟨x, hxp, hdef⟩ := exists_hasDef_of_resolveN_ne
    (defs := ctxDefs registry.theory (readCtx l.ctx)) (p := p)
    (k := (ctxDefs registry.theory (readCtx l.ctx)).length + 1)
    (fun h => hpn (h.symm.trans hres))
  obtain ⟨c, hc, hcf, hxc, hch⟩ := exists_constraint_of_freshTaken (T := registry.theory) hfp hcov
    (not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef) hxp
  have hdefines : definesIn x (defsSubst (ctxDefs registry.theory (readCtx l.ctx)) x) c =
      false := by
    cases c with
    | formula φ => exact absurd rfl (hcf φ)
    | _ => rfl
  rcases move_or_unmetSort_of_def (registry := registry)
      (memo := l.memo) (next := l.next) (D := D) he hdef rfl hc
      hdefines hxc hch with h | ⟨-, c, hc, -, hnm⟩
  · exact h hm
  · have := hsorts c hc
    rw [hnm cert] at this
    cases this

/-- **Eager substitution leaves the pattern of every parameter of a node as the definitions resolve
it**, at a leaf where the search has no move and that meets every sort condition it records under
a certificate, where the node's instance covers the parameter: a pattern the definitions change
mentions a defined metavariable `?x` (`exists_hasDef_of_resolveN_ne`), whose definition does not
mention it, and the node mentions `?x` and changes when it is substituted, so the substitution is
a move, or `?x` has a sort condition the leaf does not meet (`move_or_unmetSort_of_def`). -/
theorem param_resolved_of_eager {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    {cert : Certificate Sig}
    (hsorts : ∀ c, Constraint.termCondition c ∈ readCtx ctx →
      sortMet (View.of registry (readCtx ctx) cert) c = true)
    (hm : acceptedMoves registry D ctx memo next = []) {s : TimeMetaId} {n : Checker.Node Sig}
    (hn : Constraint.node s n ∈ ctx) (hcov : NodeCovers n) {m : TermMetaId}
    (hmp : m ∈ n.rule.rule.params) :
    (View.of registry (readCtx ctx) cert).res (n.σ m) = n.σ m := by
  simp only [View.res, View.of_defs]
  by_contra hne
  obtain ⟨x, hxp, hdef⟩ := exists_hasDef_of_resolveN_ne hne
  have hxt := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
  have hlt : m.val < n.inst.length := hcov m hmp
  have hσ : n.σ m = n.inst[m.val] := by
    simp [Node.σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  -- the node mentions `?x`, and its substitution removes it
  have hxc : constraintAnyMeta (· == x) (Constraint.node s n) = true := by
    simp only [constraintAnyMeta]
    exact patAnyMetaList_of_mem _ _ (List.getElem_mem hlt) (hσ ▸ hxp)
  have hch : (Constraint.node s n).substituteNormal registry.theory x
      (defsSubst (ctxDefs registry.theory (readCtx ctx)) x) ≠ Constraint.node s n := by
    refine Constraint.substituteNormal_ne ?_ ?_
    · simp only [Constraint.termMetas, Checker.Node.metas, List.mem_flatMap]
      exact ⟨m, hmp, hxp⟩
    · simp only [Constraint.substitute, Constraint.termMetas, Checker.Node.metas,
        List.mem_flatMap, not_exists, not_and]
      intro y hy hxy
      have hly : y.val < n.inst.length := hcov y hy
      simp only [Checker.Node.σ, Checker.Node.subst, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hly, Option.map_some,
        Option.getD_some] at hxy
      exact not_mem_metas_subst_substAt hxt _ hxy
  rcases move_or_unmetSort_of_def (registry := registry)
      (memo := memo) (next := next) (D := D) he hdef rfl hn rfl hxc
      hch with h | ⟨-, c, hc, -, hnm⟩
  · exact h hm
  · have := hsorts c hc
    rw [hnm cert] at this
    cases this

/-- **A sort condition the check meets is on a name or a metavariable**, after the definitions: no
application meets one (`sortMet`). -/
theorem res_not_func_of_sortMet {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {cert : Certificate Sig} {c : GTermCondition Sig.toGTermSignature}
    (h : sortMet (View.of registry ctx cert) c = true) :
    ∀ f ps, (View.of registry ctx cert).res (condPattern c) ≠ .func f ps := by
  intro f ps hf
  cases c <;> simp only [sortMet, condPattern] at h hf <;> rw [hf] at h <;> cases h

/-- **At a leaf where the search has no move and that passes the condition on equations, every
node's side conditions are recorded on patterns that are theirs after the definitions**
(`SidesRecorded`), over every carrier whose normal forms invent no name and that normalizes a term
without destructors into one at its arities (`GTheory.NamesKept`, `GTheory.ConstructionLaws`), at
a leaf in normal form (`Ctx.Normal`, which every context the checker reaches is,
`OpenReachable.normal`), where the search substitutes definitions.  A side condition is on a
parameter, and is recorded on a pattern `q` to which every solution of the leaf's equations gives
the normal form of the parameter's pattern (`SelfSided`).  The condition on `q` is met, so after
the definitions `q` is a name or a metavariable (`res_not_func_of_sortMet`), its own open normal
form.  The resolution solves the leaf's equations (`unifies_resolve`), so the parameter's pattern
after the definitions has that open normal form too (`openEq_of_evalT_eq`,
`normPat_eq_of_openEq`).  The definitions leave the parameter's pattern alone
(`param_resolved_of_eager`), and the node, in normal form, has it as its own open normal form
(`normNodeTerm_inst_of_normal`, `normNodeTerm_eq_normPat`): the two patterns are one.  So a side
condition is read as a recorded one without the carrier commuting with its constructors, which
`SelfSided.sidesRecorded` reads at any leaf. -/
theorem sidesRecorded_of_eager {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hs : SelfSided registry.theory ctx) (hcov : TakersCover ctx)
    (hnormal : Ctx.Normal registry.theory ctx) (hsh : Passes ShapeTest.scope ctx)
    {cert : Certificate Sig}
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (hm : acceptedMoves registry D ctx memo next = []) :
    SidesRecorded registry.theory ctx := by
  have hres : ∀ (θ : Sig.TermValuation) (p : Sig.GTermPattern),
      p.evalT registry.theory
          (fun m => ((View.of registry (readCtx ctx) cert).res (.metaVar m)).eval θ) =
        ((View.of registry (readCtx ctx) cert).res p).evalT registry.theory θ :=
      fun θ p => by
    simp only [View.res, GTermPattern.evalT]
    rw [resolveN_eq_subst _ _ p, GTermPattern.eval_subst]
  have hsorts := fun c (hc : Constraint.termCondition c ∈ readCtx ctx) =>
    sortMet_of_equationFailure h hc
  intro s n hn c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  have hrec := hs s n hn c₀ hc₀
  have hσ := Node.σ_passes (hsh _ hn)
  have hmp : ∀ m ∈ c₀.metas, m ∈ n.rule.rule.params := Node.mem_params_of_side hc₀
  -- the parameter's pattern, after the definitions, is the recorded pattern's: both are their own
  -- open normal forms, and they have one value under every solution of the leaf's equations
  have key : ∀ (m : TermMetaId) (q : Sig.GTermPattern), m ∈ n.rule.rule.params →
      (∀ f ps, (View.of registry (readCtx ctx) cert).res q ≠ .func f ps) →
      (∀ θ, Unifies registry.theory θ ctx →
        (n.σ m).evalT registry.theory θ = q.evalT registry.theory θ) →
      (View.of registry (readCtx ctx) cert).res q =
        (View.of registry (readCtx ctx) cert).res (n.σ m) := by
    intro m q hmp' hq hu
    have hpar := param_resolved_of_eager (memo := memo) (next := next) he hsorts hm hn
      (hcov s n hn) hmp'
    have hlt : m.val < n.inst.length := hcov s n hn m hmp'
    have hmem : n.σ m ∈ n.inst := by
      simp only [Node.σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
        Option.getD_some]
      exact List.getElem_mem hlt
    have hp : (n.σ m).passes ShapeTest.scope = true := hσ m
    have hnorm : normPat registry.theory (n.σ m) = n.σ m := by
      rw [← normNodeTerm_eq_normPat hK hL (GTermPattern.constructorOnly_of_scope hp)
        (GTermPattern.wellFormed_of_scope hp)]
      exact normNodeTerm_inst_of_normal (hnormal _ hn) hmem
    have hopen : openEq registry.theory ((View.of registry (readCtx ctx) cert).res (n.σ m))
        ((View.of registry (readCtx ctx) cert).res q) = true :=
      SolvedForm.openEq_of_evalT_eq fun θ => by
        rw [← hres, ← hres]
        exact hu _ (SolvedForm.unifies_resolve h θ)
    have := normPat_eq_of_openEq hopen
    rw [hpar, hnorm, normPat_of_atom hq] at this
    rw [hpar, this]
  rcases c₀ with (p | p) <;> cases p <;> simp only [SideRecorded] at hrec
  all_goals
    rename_i m
    obtain ⟨-, q, hq, hu⟩ := hrec
    refine ⟨q, hq, ?_⟩
    have hmm : m ∈ n.rule.rule.params := hmp m (by simp [GTermCondition.metas])
    first
      | exact key m q hmm (res_not_func_of_sortMet (c := .isFresh q)
          (hsorts _ (Ctx.mem_expand_of_mem hq rfl))) hu
      | exact key m q hmm (res_not_func_of_sortMet (c := .isConst q)
          (hsorts _ (Ctx.mem_expand_of_mem hq rfl))) hu

/-- **Where the search substitutes definitions, an equation that fails at a leaf without a move is
between sides the definitions leave alone, or a side has a sorted metavariable defined by an
application, whose sort condition the leaf does not meet**.  A side they change mentions a
defined metavariable `?x` (`exists_hasDef_of_resolveN_ne`), whose definition `t` does not mention
it.  The equation is not `?x`'s defining one: its two sides would resolve alike.  So where the
search substitutes the definition (`substitutable`), the substitution changes the equation and is
a move (`substitutionMove?_isSome`); else `?x` is sorted and `t` is an application, and a sort
condition on `?x` is one no application meets (`move_or_unmetSort_of_def`). -/
theorem resolved_or_sortedUnmet {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    (hm : acceptedMoves registry D ctx memo next = [])
    {p q : Sig.GTermPattern} (hpq : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false) :
    (resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q) ∨
      ∃ x c, (x ∈ p.metas ∨ x ∈ q.metas) ∧ Constraint.termCondition c ∈ readCtx ctx ∧
        condPattern c = .metaVar x ∧
        appliesSymbol (defsSubst (ctxDefs registry.theory (readCtx ctx)) x) = true ∧
        ∀ cert, sortMet (View.of registry (readCtx ctx) cert) c = false := by
  have hc := eqTerm_mem_of_mem_readCtx hpq
  by_cases hboth : resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q
  · exact .inl hboth
  refine .inr ?_
  obtain ⟨r, hr, hrr⟩ : ∃ r, (r = p ∨ r = q) ∧ resolvedIn registry ctx r ≠ r := by
    by_cases hp : resolvedIn registry ctx p = p
    · exact ⟨q, .inr rfl, fun hq => hboth ⟨hp, hq⟩⟩
    · exact ⟨p, .inl rfl, hp⟩
  obtain ⟨x, hxr, hdef⟩ := exists_hasDef_of_resolveN_ne hrr
  have hxt := not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hdef
  generalize ht : defsSubst (ctxDefs registry.theory (readCtx ctx)) x = t at hxt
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
  -- the substitution removes `?x` from the equation, as the checker writes it too
  have hch : (Constraint.eqTerm p q).substituteNormal registry.theory x t ≠
      Constraint.eqTerm p q := by
    have hda : definesAt x t (.atom true (.mEq p q)) = false := hdefines
    refine Constraint.substituteNormal_ne ?_ ?_
    · simp only [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas,
        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append]
      rcases hr with rfl | rfl
      · exact .inl hxr
      · exact .inr hxr
    · simp only [Constraint.eqTerm, Constraint.substitute, substFormula, hda,
        Bool.false_eq_true, ↓reduceIte, NNFFormula.captureFree, NNFFormula.subst,
        FormulaAtom.subst, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append, not_or]
      exact ⟨not_mem_metas_subst_substAt hxt _, not_mem_metas_subst_substAt hxt _⟩
  -- the substitution is a move, or a sorted metavariable defined as an application
  rcases move_or_unmetSort_of_def (memo := memo) (next := next) he hdef ht hc hdefines hxc hch
    with h | ⟨happ, c, hc', hcx, hnm⟩
  · exact absurd hm h
  · refine ⟨x, c, ?_, hc', hcx, by rw [ht]; exact happ, hnm⟩
    rcases hr with rfl | rfl
    · exact .inl hxr
    · exact .inr hxr

/-- **Where the search substitutes definitions, an equation that fails at a leaf without a move is
between sides the definitions leave alone**, at a leaf the leaf test leaves open and where the
closers judge every sort condition (`SortsClosed`): elsewhere a sorted metavariable defined by an
application has a sort condition the leaf does not meet (`resolved_or_sortedUnmet`), which the
closers close (`leafCloses_of_sort'`). -/
theorem resolved_of_eager {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (he : D.eagerSubstitution = true)
    (hsorts : SortsClosed registry ctx) (hopen : leafCloses registry ctx = false)
    (hm : acceptedMoves registry D ctx memo next = [])
    {p q : Sig.GTermPattern} (hpq : Constraint.eqTerm p q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p q = false) :
    resolvedIn registry ctx p = p ∧ resolvedIn registry ctx q = q := by
  rcases resolved_or_sortedUnmet he hm hpq hne with h | ⟨_, _, _, hc', _, _, hnm⟩
  · exact h
  · exact absurd (leafCloses_of_sort' hc' (hnm {}) hsorts) (by rw [hopen]; simp)

/-- **A leaf that fails only the check's last condition is laid**, on a model and a seed of the scope
over any criteria: it passes the conditions the realization lemmas read
(`SolvedForm.conditions_of_firstFailure_trace`), the closers leave it open, and the laid steps are
of rules of the registry (`SolvedForm.SolvedPre.rules_of`).  Over a generic carrier that invents no
name, has the construction laws and is argument-wise at the heads the criteria split, at a leaf
whose nodes' side conditions are recorded (`SidesRecorded`). -/
theorem OpenReachable.solvedLaid_of_trace {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hsplit : SolvedForm.SplitArgwise registry D)
    (S : AnyCriteriaScope registry D ctx₀) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {cert : Certificate Sig}
    (hc : certificate registry l = .ok cert) {why : String}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.trace why))
    (hsides : SidesRecorded registry.theory l.ctx) :
    SolvedLaid registry l.ctx cert := by
  have M := S.model
  have hinv := ho.invariant
  obtain ⟨he, hcl, hi, -, hact, hexpl, -, hmerge, -, -⟩ := conditions_of_firstFailure_trace hff
  have hmerges := mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge
  have hpre : SolvedPre registry l.ctx cert :=
    { nodes := certificate_nodes hc
      generic := hgen
      shape := hinv.shape
      noEquationFailure := he
      noClassFailure := hcl
      noActionFailure := hact
      acyclic := ho.cyclicOrder_eq_false
      noSlotEqClash := ho.slotEqClash_eq_false }
  exact
    { toSolvedPre := hpre
      rules := hpre.rules_of hK hL (AttackerRulesIn.of_attackerRulesB M.attacker) M.nameRules
        (openNamesFaithful_of_unprimedNamesB M.names hinv.shape.unprimedNamesB)
        hinv.actionsUnified hmerges (GRuleRegistry.kuLogged_of_B M.kuLogged)
        hinv.nodesOfRegistry hsides
        (GRuleRegistry.frFromFresh_of_B M.frFromFresh)
        (GRuleRegistry.frOnlyFromFr_of_B M.frOnlyFromFr) hi hsplit hexpl }

/-- **At a leaf that fails only the check's last condition, the trace read off its graph fails only
in the criteria**: it replays, generates each fresh name once, and keeps the leaf's statements that
no step lies between two slots, on a model and a seed of the scope over any criteria.

The leaf passes every other condition (`SolvedForm.conditions_of_firstFailure_trace`), so it has no
open goal and its chains have ended or were unfolded (`chainUnfolded_of_openGoals`).  Its laid steps
are of rules of the registry (`SolvedForm.SolvedPre.rules_of`), so the realization lemmas apply
(`SolvedForm.SolvedLaid`): the providers read off the leaf are a provider assignment
(`SolvedForm.SolvedLaid.replays_of`, with `kdSupplied` and `steplessSupplied`), so the trace
replays; it generates each fresh name once (`SolvedForm.SolvedLaid.freshUnique`); and the leaf
has no statement that no step lies between two slots (`Invariant.noAdjacency`).  What fails is the
criteria's check (`Witness.nonRedundantB`).  Over a generic carrier that invents no name, has the
construction laws and is argument-wise at the heads the criteria split, at a leaf whose nodes'
side conditions are recorded (`SidesRecorded`): it reads neither that normalization commutes with
every constructor nor that the carrier is argument-wise at every constructor. -/
theorem OpenReachable.nonRedundantB_eq_false {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hsplit : SolvedForm.SplitArgwise registry D)
    (S : AnyCriteriaScope registry D ctx₀) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {cert : Certificate Sig}
    (hc : certificate registry l = .ok cert) {why : String}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.trace why))
    (hsides : SidesRecorded registry.theory l.ctx) :
    (replayD registry (laidTrace registry l.ctx cert)).isSome = true ∧
      freshUniqueB (labelsD registry (laidTrace registry l.ctx cert)) = true ∧
      pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry l.ctx cert)) =
        true ∧
      nonRedundantB registry D (laidTrace registry l.ctx cert) = false := by
  have M := S.model
  have hinv := ho.invariant
  obtain ⟨-, -, hi, hsup, -, hexpl, hpair, hmerge, -, hg⟩ :=
    conditions_of_firstFailure_trace hff
  obtain ⟨hunsup, hshared, hfg⟩ := supplies_of_supplyFailure hsup
  have hsplits := eagerSplitMoves_nil_of_pairingFailure hpair
  have hmergesN := mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge
  -- the model's attacker
  have hkc := GRuleRegistry.kuConcluded_of_B M.kuConcluded
  have hkl := GRuleRegistry.kuLogged_of_B M.kuLogged
  have hfrfr := GRuleRegistry.frOnlyFromFr_of_B M.frOnlyFromFr
  have hfF := GRuleRegistry.frFromFresh_of_B M.frFromFresh
  have hfaith : OpenNamesFaithful registry l.ctx :=
    openNamesFaithful_of_unprimedNamesB M.names hinv.shape.unprimedNamesB
  have hu := hinv.edgesUnified
  -- the realization lemmas apply: the laid steps are of rules of the registry
  have h := ho.solvedLaid_of_trace hgen hK hL hsplit S hc hff hsides
  -- the trace replays, and generates each fresh name once
  have hKD := h.kdSupplied hu (fun _ _ _ _ hcc => chainUnfolded_of_openGoals hg hcc) hexpl
  have hSL := h.steplessSupplied hfaith hK hL
    hinv.actionsUnified hu hmergesN hunsup hfrfr hkl hkc hinv.nodesOfRegistry hexpl
    S.builtin.unions hsplit hsplits
  have hrep := h.replays_of hi hu hunsup hshared hinv.kuPremisesLogged hkc hKD hSL
  have hfr := h.freshUnique hK hL hfF hfrfr hfaith hinv.actionsUnified hmergesN hfg hsides
  -- so the check's last condition fails in the criteria
  have htr := traceFailure_of_firstFailure_trace hff
  refine ⟨hrep, hfr, h.kuMerged hK hL hfaith hinv.actionsUnified hmergesN hkl M.actionsAlone, ?_⟩
  cases hnr : nonRedundantB registry D (laidTrace registry l.ctx cert)
  · rfl
  · exfalso
    unfold traceFailure at htr
    obtain ⟨tr, htr'⟩ := Option.isSome_iff_exists.mp hrep
    simp only [htr', Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hfr, Bool.not_true,
      hnr, hinv.noAdjacency, List.find?_nil, Option.map_none, reduceCtorEq] at htr

/-- **At a leaf that fails only the check's last condition, the trace read off its graph meets
fresh names**: no step concludes a `KD` of a term without a fresh name, on a model and a seed of
the scope over any criteria with normal deduction's requirements, over a generic carrier that
invents no name, has the construction laws and is argument-wise at the heads the criteria split,
at a leaf whose nodes' side conditions are recorded.  A step that concludes a `KD` is read by a
node whose premise the leaf records (`SolvedForm.SolvedLaid.kd_consumed`), and where the value has
no fresh name, the premise's open normal form after the definitions has none, and the leaf sorts
its variables public (`SolvedForm.normPat_freshFree_of_eval`): the forbidden pattern of fresh
names, which the scope's criteria carry and which leaves the leaf open, would close it.  It reads
neither that normalization commutes with every constructor nor that the carrier is argument-wise
at every constructor: over WireGuard's carrier, the premise `KD(?2)` with `?2` resolving to
`exp(exp('g', ?4), inv(?4))` is read as `'g'` (`Examples/Native/WireGuard/Completeness.lean`). -/
theorem OpenReachable.kdFreshNamed_of_trace {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hsplit : SolvedForm.SplitArgwise registry D)
    (S : AnyCriteriaScope registry D ctx₀) (hND : NormalDeduction.Requirements registry)
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l) {cert : Certificate Sig}
    (hc : certificate registry l = .ok cert) {why : String}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.trace why))
    (hsides : SidesRecorded registry.theory l.ctx) :
    (views registry (laidTrace registry l.ctx cert)).all kdHasFreshNameB = true := by
  have hinv := ho.invariant
  obtain ⟨-, -, -, -, -, -, -, hmerge, -, hg⟩ := conditions_of_firstFailure_trace hff
  have hpat : patternCloses D l.ctx = false := by
    have := ho.isOpen
    unfold searchCloses at this
    simp only [Bool.or_eq_false_iff] at this
    exact this.1.2
  exact (ho.solvedLaid_of_trace hgen hK hL hsplit S hc hff hsides).kdFreshNamed hK hL
    (openNamesFaithful_of_unprimedNamesB S.model.names hinv.shape.unprimedNamesB)
    hinv.actionsUnified (mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge)
    hinv.edgesUnified hinv.followed (fun _ _ _ _ hcc => chainUnfolded_of_openGoals hg hcc)
    hND S.builtin.freshNames.2 hpat

/-- **At a leaf that fails only the check's last condition, the trace read off its graph meets the
`KD` merge**: no two of its steps conclude one `KD`, on a model and a seed of the scope over any
criteria, over a generic carrier that invents no name, has the construction laws and is
argument-wise at the heads the criteria split, at a leaf whose nodes' side conditions are recorded.
A step that concludes a `KD` is a node's (`SolvedForm.SolvedLaid.kd_concluded`), and the merges,
which the check's conditions say are done, compare the nodes' conclusions `KD` after the
definitions in normal form (`concludedKD`), which two of one value share
(`SolvedForm.SolvedLaid.normRes_eq_of_kd`).  It reads neither that normalization commutes with
every constructor nor that the carrier is argument-wise at every constructor: over WireGuard's
carrier, the conclusions `KD(?2)` and `KD(?0)` of two `irecv` nodes, with `?2` resolving to
`exp(exp(?0, inv(?4)), ?4)`, are both `?0` for the merges (`Examples/Native/WireGuard/Completeness.lean`). -/
theorem OpenReachable.kdMerged_of_trace {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hsplit : SolvedForm.SplitArgwise registry D)
    (S : AnyCriteriaScope registry D ctx₀) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {cert : Certificate Sig}
    (hc : certificate registry l = .ok cert) {why : String}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.trace why))
    (hsides : SidesRecorded registry.theory l.ctx) :
    pairwiseOrderedB (mergedPairB isKDFact) (views registry (laidTrace registry l.ctx cert)) =
      true := by
  have hinv := ho.invariant
  obtain ⟨-, -, -, -, -, -, -, hmerge, -, -⟩ := conditions_of_firstFailure_trace hff
  exact (ho.solvedLaid_of_trace hgen hK hL hsplit S hc hff hsides).kdMerged hK hL
    (openNamesFaithful_of_unprimedNamesB S.model.names hinv.shape.unprimedNamesB)
    hinv.actionsUnified (mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge)
    (kdMergePairs_nil S.builtin.kdUnique (mergeMoves_nil_of_mergeFailure hmerge))

/-- **At a leaf that fails only the check's last condition, the trace read off its graph meets the
built-in criteria**, on a model and a seed of the scope: pairing, fresh names, both merges and
deconstruction before construction hold (`SolvedForm.SolvedLaid.nonRedundantB_of`).  The leaf's
merges and orderings are done (the check's conditions on them), its chains have ended or were
unfolded, its steps without actions that read or conclude a `KD` are followed
(`Invariant.followed`), and the forbidden patterns of pairing and of fresh names leave it open,
with the construction's facts (`TermFacts`): the proof of the certificate's gap `CarrierGaps.trace`
on a structural carrier.  Of the model's rules it reads what normal deduction's requirements say
(`R.deduction`, `SolvedForm.kd_alone_of_requirements`, `SolvedForm.kd_reader_of_termFacts`), which
every model of the scope has. -/
theorem OpenReachable.nonRedundantB_of_trace {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (hfacts : TermFacts registry)
    (S : Scope registry D ctx₀ heads R F) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {cert : Certificate Sig}
    (hc : certificate registry l = .ok cert) {why : String}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.trace why)) :
    nonRedundantB registry D (laidTrace registry l.ctx cert) = true := by
  have M := S.model
  have hinv := ho.invariant
  obtain ⟨he, -, -, -, -, -, -, hmerge, hord, hg⟩ := conditions_of_firstFailure_trace hff
  have hpat : patternCloses D l.ctx = false := by
    have := ho.isOpen
    unfold searchCloses at this
    simp only [Bool.or_eq_false_iff] at this
    exact this.1.2
  exact (ho.solvedLaid_of_trace hfacts.generic hfacts.namesKept hfacts.constructionLaws
    hfacts.splitArgwise S.toAnyCriteriaScope hc hff
    (hinv.sidesRecorded.sidesRecorded he hfacts.constructorsNormal hinv.shape)).nonRedundantB_of
    hfacts
    (openNamesFaithful_of_unprimedNamesB M.names hinv.shape.unprimedNamesB)
    hinv.actionsUnified ((mergePairs_loggedN_iff hfacts.constructorsNormal hinv.shape).mp
      (mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge))
    hinv.edgesUnified hinv.followed (fun _ _ _ _ hcc => chainUnfolded_of_openGoals hg hcc)
    R.deduction
    (GRuleRegistry.kuLogged_of_B M.kuLogged) M.actionsAlone
    S.criteria.transparent S.criteria.illegalCoerce S.criteria.kdFresh hpat S.criteria.kdUnique
    (mergeMoves_nil_of_mergeFailure hmerge)
    S.criteria.kdBeforeKu (kdBeforeKuMoves_nil_of_orderFailure S.criteria.kdBeforeKu hord)

/-! ### The certificate's gaps of progress, on a structural carrier

Each kind of failure whose move reads a fact of the carrier that is false over Diffie–Hellman has
a move on a carrier with what the proofs read (`CarrierFacts`), and so the carrier's certificate's
field for it holds there (`CarrierCertificate.of_structural`). -/

/-- **An equation the leaf does not satisfy has a move, or is closed**, on a carrier argument-wise
at every constructor: the decomposition of the smallest that fails (`not_equation_of_noMove`),
every equation that fails being between sides the definitions leave alone where the search
substitutes them, as the scope asks (`resolved_of_eager`), and two applications of one head having
one arity in a well-formed leaf (`Invariant.shape`). -/
theorem movesAt_equation_of_argwise {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true) :
    MovesAt registry fun f => ∃ a b, f = .equations (.equation a b) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨a, b, rfl⟩ := hP
  have hopen := ho.isOpen
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨hab, hne⟩ := equation_of_firstFailure hff
  -- the search substitutes definitions: an equation that fails is between sides they leave
  -- alone, and the leaf is well formed
  exact fun hm => not_equation_of_noMove hm (leafCloses_eq_false hopen) hargwise
    ho.invariant.shape
    (fun _ _ hp hne' => resolved_of_eager S.criteria.eagerSubstitution
      (sortsClosed_of_argwise hargwise ho.invariant.shape)
      (leafCloses_eq_false hopen) hm hp hne')
    _ a b hab hne le_rfl

/-- **A sort condition the leaf does not meet has a move, or is closed**, over a carrier
argument-wise at every constructor, whose tables have their laws (`TableLaws`), whose search
supplies data that pass the shape tests (`SearchFacts`) and whose normal forms invent no name
(`GTheory.NamesKept`): where the search had no move, the condition is one the leaf records
(`sort_of_firstFailure`), since the leaf, in normal form (`OpenReachable.normal`), reads its nodes'
side conditions as recorded ones (`sidesRecorded_of_eager`); and the search's closers judge its
term after the same definitions (`not_sortUndecided`). -/
theorem movesAt_sort_of_argwise {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    (ht : TableLaws registry) (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept) :
    MovesAt registry fun f => ∃ c, f = .equations (.sort c) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨c, rfl⟩ := hP
  have hopen := ho.isOpen
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  intro hm
  obtain ⟨hc', hmet⟩ := sort_of_firstFailure (certificate_nodes hc)
    (fun hE => sidesRecorded_of_eager S.criteria.eagerSubstitution hK F.construction.laws
      ho.invariant.sidesRecorded ho.invariant.takersCover
      (ho.normal ht hsearch S.toAnyCriteriaScope) ho.invariant.shape hE hm) hff
  have h := leafCloses_of_sort hc' hmet (not_sortUndecided hargwise ho.invariant.shape hc')
  rw [leafCloses_eq_false hopen] at h
  cases h

/-- **A sorted metavariable defined by a group term at a leaf with no move is one the search does
not solve** (`GroupUnsolved`), over a carrier with the shape law, the construction laws and normal
forms that invent no name, at a leaf that passes the scope's tests and is in normal form.  The
definition is an equation of the leaf: one read off an equation between argument-wise
applications only, by an application of a group's symbol, has the decomposition of that equation
as a move (`acceptedMoves_ne_nil_of_unequated`).  Where that equation, `?x = t`, has a group that
is binary with a unary inverse, and an unsorted metavariable `?y` of `t` has coefficient `1` or
`-1`, the equation is not a definition of an unsorted metavariable (`?x` is sorted), nor one of
equal open terms (`t` is its own normal form, `openEq_eq_false_of_normal`), so the search solves it
for `?y` (`acceptedMoves_ne_nil_of_groupSolution`); where the group is torsion-free and the search
has a linear move on the equation, a change of variables or a root, that is a move
(`acceptedMoves_ne_nil_of_linearMove`), since neither side of the equation is an unsorted
metavariable. -/
theorem groupUnsolved_of_noMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    (hK : registry.theory.NamesKept) (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
    (hn : Ctx.Normal registry.theory ctx) (hm : acceptedMoves registry D ctx memo next = [])
    {x : TermMetaId} (hx : x ∈ atomMetas ctx) (h : Sig.FunSym) (bs : List Sig.GTermPattern)
    (hd : defsSubst (ctxDefs registry.theory ctx) x = .func h bs)
    (hg : registry.theory.groups.any (·.headed (.func h bs)) = true) :
    GroupUnsolved registry ctx x (.func h bs) := by
  by_cases heq : ∃ d ∈ ctx, isEquationOf (.func h bs) (.metaVar x) d = true
  swap
  · -- the definition is read off an equation between argument-wise applications, which the
    -- search decomposes
    exact (acceptedMoves_ne_nil_of_unequated hn hd (.inr hg) heq hm).elim
  by_cases har : ∃ G ∈ registry.theory.groups, G.headed (.func h bs) = true ∧
      (Sig.funArity G.op ≠ 2 ∨ ∃ i, G.inv = some i ∧ Sig.funArity i ≠ 1)
  · obtain ⟨G, hG, hhd, har⟩ := har
    exact .arity G hG hhd har
  simp only [not_exists, not_and, not_or, ne_eq, not_not] at har
  have hxs : groupSorted registry ctx x = true := groupSorted_of_mem_atomMetas hx
  obtain ⟨d, hd, hde⟩ := heq
  have hpl := hsh _ hd
  simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at hde
  -- the equation is no definition of an unsorted metavariable, nor one of equal open terms
  have hopen : ∀ a b, d = Constraint.eqTerm a b → openEq registry.theory a b = false := by
    intro a b hab
    subst hab
    rw [Constraint.passes_eqTerm, Bool.and_eq_true] at hpl
    rcases hde with he | he <;> simp only [Constraint.eqTerm, Constraint.formula.injEq,
      NNFFormula.atom.injEq, FormulaAtom.mEq.injEq, true_and] at he <;> obtain ⟨rfl, rfl⟩ := he
    · exact openEq_eq_false_of_normal hK hL (hn _ hd)
        ⟨GTermPattern.constructorOnly_of_scope hpl.1, GTermPattern.wellFormed_of_scope hpl.1⟩
        ⟨GTermPattern.constructorOnly_of_scope hpl.2, GTermPattern.wellFormed_of_scope hpl.2⟩
        (.inr ⟨⟨h, bs, rfl⟩, ⟨x, rfl⟩⟩)
    · exact openEq_eq_false_of_normal hK hL (hn _ hd)
        ⟨GTermPattern.constructorOnly_of_scope hpl.1, GTermPattern.wellFormed_of_scope hpl.1⟩
        ⟨GTermPattern.constructorOnly_of_scope hpl.2, GTermPattern.wellFormed_of_scope hpl.2⟩
        (.inl ⟨⟨x, rfl⟩, ⟨h, bs, rfl⟩⟩)
  by_cases hco : ∀ G ∈ registry.theory.groups, G.headed (.func h bs) = true →
      ∀ y ∈ (GTermPattern.func h bs).metas, groupSorted registry ctx y = false →
      y ∈ (normPat registry.theory
        (G.divP (.func G.op [.metaVar y, .func h bs]) (.metaVar x))).metas ∧
      y ∈ (normPat registry.theory
        (G.divP (.func G.op [.metaVar y, .metaVar x]) (.func h bs))).metas
  · by_cases hlin : ∀ G ∈ registry.theory.groups, G.headed (.func h bs) = true →
        registry.theory.torsionFree G = true →
        ∀ l r, Constraint.eqTerm l r ∈ ctx →
          isEquationOf (.func h bs) (.metaVar x) (.eqTerm l r) = true →
          linearMove registry.theory (groupSorted registry ctx)
            (hasDef (ctxDefs registry.theory ctx)) G l r = none
    · exact .coefficients hco hlin
    -- the search's linear move on the equation is a move
    exfalso
    simp only [not_forall] at hlin
    obtain ⟨G, hG, hhd, htf, l, r, hlr, hiseq, hlm⟩ := hlin
    obtain ⟨m, hm'⟩ := Option.ne_none_iff_exists'.mp hlm
    have har' := har G hG hhd
    have hsides : (l = .func h bs ∧ r = .metaVar x) ∨ (l = .metaVar x ∧ r = .func h bs) := by
      simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq, Constraint.eqTerm,
        Constraint.formula.injEq, NNFFormula.atom.injEq, FormulaAtom.mEq.injEq, true_and] at hiseq
      exact hiseq
    have hpl' := hsh _ hlr
    rw [Constraint.passes_eqTerm, Bool.and_eq_true] at hpl'
    refine acceptedMoves_ne_nil_of_linearMove hsearch hL hK hb hsh hG htf har'.1 har'.2 hlr
      ?_ ?_ ?_ ?_ hm' hm
    · rcases hsides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [isDefinition, hxs]
    · exact openEq_eq_false_of_normal hK hL (hn _ hlr)
        ⟨GTermPattern.constructorOnly_of_scope hpl'.1, GTermPattern.wellFormed_of_scope hpl'.1⟩
        ⟨GTermPattern.constructorOnly_of_scope hpl'.2, GTermPattern.wellFormed_of_scope hpl'.2⟩
        (by rcases hsides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inr ⟨⟨h, bs, rfl⟩, ⟨x, rfl⟩⟩
            · exact .inl ⟨⟨x, rfl⟩, ⟨h, bs, rfl⟩⟩)
    · rcases hsides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hhd]
    · intro y hy
      have hxy : x ≠ y := fun h' => by rw [h', hy] at hxs; cases hxs
      rcases hsides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h' => absurd h' (by intro h'; cases h'),
          fun h' => absurd h' fun h' => hxy (by cases h'; rfl)⟩
      · exact ⟨fun h' => absurd h' fun h' => hxy (by cases h'; rfl),
          fun h' => absurd h' (by intro h'; cases h')⟩
  simp only [not_forall, not_and_or] at hco
  obtain ⟨G, hG, hhd, y, hy, hys, hsol⟩ := hco
  have har := har G hG hhd
  exfalso
  have hxy : GTermPattern.metaVar x ≠ (.metaVar y : Sig.GTermPattern) := fun h' => by
    cases h'
    rw [hxs] at hys
    cases hys
  have hfx : GTermPattern.func h bs ≠ (.metaVar y : Sig.GTermPattern) := fun h' => by cases h'
  rcases hde with rfl | rfl
  · refine acceptedMoves_ne_nil_of_groupSolution hsearch hL hsh hG har.1 har.2 hd
      (by simp [isDefinition, hxs]) (hopen _ _ rfl)
      (by simp [hhd]) (List.mem_append_left _ hy) hys (fun h' => absurd h' hfx)
      (fun h' => absurd h' hxy) hsol.symm hm
  · refine acceptedMoves_ne_nil_of_groupSolution hsearch hL hsh hG har.1 har.2 hd
      (by simp [isDefinition, hxs]) (hopen _ _ rfl)
      (by simp [hhd]) (List.mem_append_right _ hy) hys (fun h' => absurd h' hxy)
      (fun h' => absurd h' hfx) hsol hm

/-- **A sort condition an open leaf records and does not meet is a residual case, or the leaf has
a move** (`SortResidual`), whichever condition the check reports first, over every carrier whose
normal forms invent no name (`GTheory.NamesKept`), where the search substitutes definitions: the
part of `sort_residual` after the condition is found among the leaf's.  `reducible_residual`
reads it at a sorted metavariable a normal-form condition mentions. -/
theorem sort_residual_of_unmet {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (hK : registry.theory.NamesKept) (he : D.eagerSubstitution = true)
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false)
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l)
    (hn : Ctx.Normal registry.theory l.ctx)
    {c : GTermCondition Sig.toGTermSignature} {cert : Certificate Sig}
    (hc' : Constraint.termCondition c ∈ readCtx l.ctx)
    (hmet : sortMet (View.of registry (readCtx l.ctx) cert) c = false) :
    HasMove registry D l ∨ SortResidual registry l.ctx c := by
  by_cases hmv : HasMove registry D l
  · exact .inl hmv
  refine .inr ?_
  have hm : acceptedMoves registry D l.ctx l.memo l.next = [] := by
    simpa [HasMove] using hmv
  have hopen := leafCloses_eq_false ho.isOpen
  have closed : leafCloses registry l.ctx = true → False := fun h => by
    rw [hopen] at h
    cases h
  -- the closers by names and argument-wise heads judge every other condition
  by_cases hu : SortUndecided registry l.ctx c
  swap
  · exact (closed (leafCloses_of_sort hc' hmet hu)).elim
  have hdefs : ctxDefs registry.theory (readCtx l.ctx) = ctxDefs registry.theory l.ctx :=
    ctxDefs_expand _ _
  have hc0 : Constraint.termCondition c ∈ l.ctx := by
    rcases Ctx.mem_expand hc' with h | ⟨_, _, _, _, _, h⟩
    · exact h
    · simp [Constraint.ltIdx] at h
  have hsh := ho.invariant.shape
  have hco : (resolveN (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (condPattern c)).constructorOnly =
        true := by
    refine (hsh.expand.resolveN_constructorOnly registry.theory _ ?_ :)
    have := Constraint.constructorOnly_of_scope (hsh.expand _ hc')
    cases c <;> exact this
  have hwf : (resolveN (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (condPattern c)).wellFormed =
        true := by
    refine (hsh.expand.resolveN_wellFormed registry.theory _ ?_ :)
    have := Constraint.wellFormed_of_scope (hsh.expand _ hc')
    cases c <;> exact this
  -- the head of a group's symbol does not read the arguments
  have hhead : ∀ (G : SymbolGroup Sig.toGTermSignature) (g : Sig.FunSym)
      (xs ys : List Sig.GTermPattern), G.headed (.func g xs) = G.headed (.func g ys) :=
    fun _ _ _ _ => rfl
  unfold SortUndecided at hu
  generalize hq : resolveN (ctxDefs registry.theory (readCtx l.ctx))
    ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (condPattern c) = q at hu hco hwf
  cases q with
  | metaVar _ | fresh _ | const _ => exact hu.elim
  | func f as =>
  simp only at hu
  simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
  simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at hwf
  have hcon : Sig.isDestructor f = false := by simpa using hco.1
  -- a constant is never a name
  by_cases has : as = []
  · subst has
    have hcl := atomDistinctClash_of_nullary hK hc' hq hcon
    exact (closed (by unfold leafCloses; simp [hcl])).elim
  -- nor is an application of a symbol whose table has a head in every case
  by_cases hvh : ∃ V, variantsOf registry.theory f as.length = some V ∧
      ∀ v ∈ V.cases, (variantArgHead registry.theory v v.result).isSome = true
  · obtain ⟨V, hV, hall⟩ := hvh
    have hcl := variantSortClash_of_headed hc' hq hV hall
    exact (closed (by unfold leafCloses; simp [hcl])).elim
  have hvh' : ∀ V, variantsOf registry.theory f as.length = some V →
      ∃ v ∈ V.cases, (variantArgHead registry.theory v v.result).isSome = false := by
    intro V hV
    refine Classical.byContradiction fun hne => hvh ⟨V, hV, fun v hv => ?_⟩
    cases hs : (variantArgHead registry.theory v v.result).isSome
    · exact absurd ⟨v, hv, hs⟩ hne
    · rfl
  -- nor an application a normal-form condition marks
  have hunm : GTermPattern.func f as ∉ (irreducibles l.ctx).map
      (resolveN (ctxDefs registry.theory l.ctx) ((ctxDefs registry.theory l.ctx).length + 1)) := by
    intro hmem
    obtain ⟨q, hq', hqe⟩ := List.mem_map.mp hmem
    obtain ⟨d, hd, hdq⟩ := List.mem_filterMap.mp hq'
    cases d with
    | irreducible q'' =>
        cases hdq
        obtain ⟨g, qs, rfl, -⟩ := ho.invariant.normalConditions.applied (.inl hd)
        have hcl := irreducibleClash_of_sortedMarked (registry := registry) hc'
          (Ctx.mem_expand_of_mem hd rfl) (by rw [hdefs, hqe, ← hdefs, hq])
        exact closed (by unfold leafCloses; simp [hcl])
    | _ => cases hdq
  have hb := ho.reachable.bounds
  cases hp : condPattern c with
  | fresh k =>
      rw [hp, resolveN_fresh] at hq
      cases hq
  | const k =>
      rw [hp, resolveN_const] at hq
      cases hq
  | func h ps =>
      have hhf : h = f := by
        have hq' := hq
        rw [hp, resolveN_func_map] at hq'
        cases hq'
        rfl
      subst hhf
      by_cases hs : (splitVariantsOf registry.theory h as.length).isSome = true
      · exact (acceptedMoves_ne_nil_of_sortVariants hc0 hp (by rw [← hdefs]; exact hq) hs
          hunm hk hm).elim
      by_cases hg : registry.theory.groups.any (·.headed (condPattern c)) = true
      · exact (acceptedMoves_ne_nil_of_nameTerm hb hc0 hg hm).elim
      refine .otherHead c h as hq has hcon hwf.1 (argwise_of_headKept hu) (by simpa using hs) ?_
        hvh'
      rw [hp] at hg
      simpa [hhead _ h as ps] using hg
  | metaVar x =>
      -- `?x` is sorted, so the search asks for its normal form
      have hx : x ∈ atomMetas (readCtx l.ctx) := by
        refine List.mem_filterMap.mpr ⟨_, hc', ?_⟩
        cases c with
        | isFresh p => simp only [condPattern] at hp; subst hp; rfl
        | isConst p => simp only [condPattern] at hp; subst hp; rfl
      -- `?x` is defined, by an application
      have hqx : resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar x) = .func f as := by
        rw [← hp]
        exact hq
      have hdef : hasDef (ctxDefs registry.theory (readCtx l.ctx)) x = true := by
        have hne : resolveN (ctxDefs registry.theory (readCtx l.ctx))
            ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar x) ≠ .metaVar x := by
          rw [hqx]
          exact fun h => by cases h
        obtain ⟨y, hy, hyd⟩ := exists_hasDef_of_resolveN_ne hne
        simp only [GTerm.metas, List.mem_singleton] at hy
        exact hy ▸ hyd
      obtain ⟨h, bs, hd⟩ := appliesSymbol_of_sortedDef he hm hc0 hp hdef
      have hr : resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.func h bs) = .func f as := by
        rw [← hd, ← resolveN_metaVar_eq (ctxDefs_acyclic _ _)]
        exact hqx
      have hlen : bs.length = as.length := by
        rw [resolveN_func_map] at hr
        cases hr
        simp
      have hhf : h = f := by
        rw [resolveN_func_map] at hr
        cases hr
        rfl
      subst hhf
      have hd' : defsSubst (ctxDefs registry.theory l.ctx) x = .func h bs := by
        rw [← hdefs]
        exact hd
      by_cases hs : (splitVariantsOf registry.theory h as.length).isSome = true
      · by_cases heq : ∃ d ∈ l.ctx, isEquationOf (.func h bs) (.metaVar x) d = true
        · exact (acceptedMoves_ne_nil_of_sortedDef hx hd' (by rw [← hdefs]; exact hqx) hs
            hunm heq hk hm).elim
        · exact (acceptedMoves_ne_nil_of_unequated hn hd' (.inl (by rw [hlen]; exact hs)) heq
            hm).elim
      by_cases hg : registry.theory.groups.any (·.headed (.func h bs)) = true
      · -- the search solves the definition where an unsorted metavariable has coefficient `±1`
        have hxa : x ∈ atomMetas l.ctx := by
          refine List.mem_filterMap.mpr ⟨_, hc0, ?_⟩
          cases c with
          | isFresh p => simp only [condPattern] at hp; subst hp; rfl
          | isConst p => simp only [condPattern] at hp; subst hp; rfl
        exact .groupDefined c x h bs hp hd' hg
          (groupUnsolved_of_noMove hsearch hL hK hb hsh hn hm hxa h bs hd' hg)
      refine .otherHead c h as hq has hcon hwf.1 (argwise_of_headKept hu) (by simpa using hs) ?_
        hvh'
      simpa [hhead _ h as bs] using hg

/-- **A sort condition an open leaf fails is a residual case, or the leaf has a move**
(`SortResidual`), over every carrier whose tables have their laws (`TableLaws`), whose search
supplies data that pass the shape tests (`SearchFacts`) and whose normal forms invent no name
(`GTheory.NamesKept`), on a model and a seed of the scope.  Where the search has no move, the
condition is one the leaf records (`sort_of_firstFailure`, `sidesRecorded_of_eager`), and the
closers by names and argument-wise heads judge it unless its term, after the definitions, is an
application `f(as)` of a symbol at which the carrier is not argument-wise (`leafCloses_of_sort`).
Such an application is closed where it is a constant (`atomDistinctClash_of_nullary`), where
every case of `f`'s table has a head (`variantSortClash_of_headed`), and where a normal-form
condition of the leaf marks it, every such condition being on an application
(`Invariant.normalConditions`, `irreducibleClash_of_sortedMarked`).  Otherwise, on the condition's
pattern:

* an application of `f`: where `f` has a table the search splits on, its evaluation is a move
  (`acceptedMoves_ne_nil_of_sortVariants`); where `f` is a group's symbol, its naming
  (`acceptedMoves_ne_nil_of_nameTerm`); else it is a residual case (`otherHead`);
* a metavariable `?x`: it is defined, by an application where the search substitutes definitions
  (`appliesSymbol_of_sortedDef`), since `?x` is sorted.  Where `f` has a table the search splits
  on or is a group's symbol and the definition is read off an equation between argument-wise
  applications rather than an equation of the leaf as it stands, the decomposition of that
  equation is a move (`acceptedMoves_ne_nil_of_unequated`).  Where `f` has a table the search
  splits on and the definition is an equation of the leaf, its evaluation is a move
  (`acceptedMoves_ne_nil_of_sortedDef`); else it is a residual case (`groupDefined`, where the
  group solution is a move outside `GroupUnsolved`, or `otherHead`);
* a name is no application. -/
theorem sort_residual {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (ht : TableLaws registry) (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept)
    (S : Scope registry D ctx₀ heads R F) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {c : GTermCondition Sig.toGTermSignature}
    (hf : leafFailure registry D lemmas l = .ok (some (.equations (.sort c)))) :
    HasMove registry D l ∨ SortResidual registry l.ctx c := by
  by_cases hmv : HasMove registry D l
  · exact .inl hmv
  have hm : acceptedMoves registry D l.ctx l.memo l.next = [] := by
    simpa [HasMove] using hmv
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨hc', hmet⟩ := sort_of_firstFailure (certificate_nodes hc)
    (fun hE => sidesRecorded_of_eager S.criteria.eagerSubstitution hK F.construction.laws
      ho.invariant.sidesRecorded ho.invariant.takersCover
      (ho.normal ht hsearch S.toAnyCriteriaScope) ho.invariant.shape hE hm) hff
  exact sort_residual_of_unmet hK S.criteria.eagerSubstitution ht.argsNormal.noKeep hsearch
    F.construction.laws ho (ho.normal ht hsearch S.toAnyCriteriaScope) hc' hmet

/-- **The sides of the equations of a leaf in normal form are open normal forms**
(`EqSidesNormal`): an equation in normal form has both sides in normal form as the check reads a
node's term (`normNodeTerm_of_toNormal_eqTerm`), which, for a pattern without destructors at its
arity, is its open normal form (`normNodeTerm_eq_normPat`). -/
theorem eqSidesNormal_of_normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hN : Ctx.Normal registry.theory ctx) (hsh : Passes ShapeTest.scope ctx) :
    EqSidesNormal registry ctx := by
  intro p q h
  have hpq := passes_of_eqTerm hsh (.inl h)
  obtain ⟨hp, hq⟩ := normNodeTerm_of_toNormal_eqTerm (hN _ (eqTerm_mem_of_mem_readCtx h))
  rw [normNodeTerm_eq_normPat hK hL (GTermPattern.constructorOnly_of_scope hpq.1)
      (GTermPattern.wellFormed_of_scope hpq.1)] at hp
  rw [normNodeTerm_eq_normPat hK hL (GTermPattern.constructorOnly_of_scope hpq.2)
      (GTermPattern.wellFormed_of_scope hpq.2)] at hq
  exact ⟨hp, hq⟩

/-- **Where every argument pattern of the cases of `f`'s table is at heads that renaming keeps, the
covering law's case matches the resolved arguments** (`ResolvedCase`), at a normal-form condition
`irreducible f(ps)` of a context in normal form whose definitions eager substitution has
substituted as far as it does.  Each resolved argument encodes an open normal form
(`normTerm_encode_resolvedIn`), and its check's value is the normal form of its encoding with the
check's names, which renaming may reorder (a product orders its factors by their names); the case's
argument pattern, at heads where the carrier keeps a normal application under renaming
(`headsKept`), is the argument read with the check's names at values that do not depend on the
argument (`map_eval_atomsToOffset_of_headsKept`), so the case matches the resolved arguments
(`matchTermPatList_of_encode`). -/
theorem ResolvedCase.of_headsKept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (ht : TableLaws registry) (hS : registry.theory.ShapeLaw) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hT : registry.theory.TableHeadsKept)
    (hN : Ctx.Normal registry.theory ctx) (hsh : Passes ShapeTest.scope ctx)
    {f : Sig.FunSym} {ps : List Sig.GTermPattern} (hp : Constraint.irreducible (.func f ps) ∈ ctx)
    (hen : ∀ a ∈ ps, evalNormal registry.theory a = true)
    (hsubst : ∀ m ∈ (GTermPattern.func f ps).metas,
      hasDef (ctxDefs registry.theory ctx) m = true →
      evalNormal registry.theory (defsSubst (ctxDefs registry.theory ctx) m) = false ∧
        ∀ y ∈ (defsSubst (ctxDefs registry.theory ctx) m).metas,
          hasDef (ctxDefs registry.theory ctx) y = false)
    {V : SymbolVariants Sig.toGTermSignature} (hV : variantsOf registry.theory f ps.length = some V)
    (hkept : ∀ c ∈ V.cases, ∀ q ∈ c.args, headsKept registry.theory q = true) :
    ResolvedCase registry ctx f ps := by
  obtain ⟨hVmem, hVp⟩ : V ∈ registry.theory.variants ∧
      (decide (V.sym = f) && V.arity == ps.length) = true := by
    unfold variantsOf at hV
    have h := List.find?_some hV
    exact ⟨List.mem_of_find?_eq_some hV, h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVp
  obtain ⟨hsym, har⟩ := hVp
  -- the check's values of the arguments are the normal forms of their resolutions, read with the
  -- check's names
  have hvs : ps.map (·.eval (normalValues registry ctx (.func f ps))) =
      (ps.map (resolvedIn registry ctx)).map fun a => registry.theory.normTerm
        (a.encodeMetas (normalOffset registry ctx (.func f ps))) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => eval_normalValues_of_evalNormal (hen a ha)
  obtain ⟨c, hc, σ, hσ, hM⟩ := (registry.theory.variants_sound V hVmem).1
    (ps.map (·.eval (normalValues registry ctx (.func f ps)))) (by simp [har])
    (fun v hv => by
      rw [hvs] at hv
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hv
      exact registry.theory.normTerm_idempotent _)
  rw [hsym] at hM
  have hcase := ht.argsNormal V hVmem c hc
  simp only [caseArgsB, List.all_eq_true, Bool.and_eq_true] at hcase
  obtain ⟨-, hcase⟩ := hcase
  -- the case's argument patterns are normal forms at its values
  have hexact : ∀ q ∈ c.args, registry.theory.normTerm (q.eval σ) = q.eval σ := by
    intro q hq
    by_cases hn : q ∈ c.normal
    · exact hM.2.2.1 q hn
    · have hq' := (hcase q hq).2
      simp only [List.elem_eq_mem, decide_eq_true_eq, hn, ite_false] at hq'
      have he : q.eval σ = q.eval fun m => registry.theory.normTerm (σ m) :=
        GTermPattern.eval_congr q fun m hm => (hσ m (by
          simp only [Variant.metas, Variant.patterns, List.flatMap_append, List.mem_append,
            List.mem_flatMap]
          exact .inl (.inl (.inl ⟨q, hq, hm⟩)))).symm
      rw [he]
      exact argNormalB_sound registry.theory
        (fun x => registry.theory.normTerm_idempotent (σ x)) hq'
  have hargs : c.args.map (·.eval σ) =
      (ps.map (resolvedIn registry ctx)).map fun a => registry.theory.normTerm
        (a.encodeMetas (normalOffset registry ctx (.func f ps))) := by
    rw [← hvs, ← hM.1]
    exact List.map_congr_left fun q hq => (hexact q hq).symm
  -- read with the check's names, the case's argument patterns are the resolved arguments
  have hpsP : ∀ a ∈ ps, a.passes ShapeTest.scope = true := by
    have := hsh _ hp
    simp only [Constraint.passes, GTermPattern.passes_func, Bool.and_eq_true,
      List.all_eq_true] at this
    exact this.2
  have henc := map_eval_atomsToOffset_of_headsKept hT hS (normalOffset registry ctx (.func f ps))
    σ c.args (ps.map (resolvedIn registry ctx)) (fun q hq => ⟨hkept c hc q hq, (hcase q hq).1⟩)
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have hpass := Passes.resolveN registry.theory hsh.expand
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (hpsP b hb)
      rw [GTermPattern.passes_scope, Bool.and_eq_true, Bool.and_eq_true] at hpass
      refine ⟨freshCeil_resolvedIn_le hb, hpass.1, hpass.2.2, ?_⟩
      refine normTerm_encode_resolvedIn hK hL hN hsh (hen b hb) fun m hm => hsubst m ?_
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨b, hb, hm⟩)
    hargs
  obtain ⟨σ', hmatch, -⟩ := matchTermPatList_of_encode c.args (ps.map (resolvedIn registry ctx))
    [] (fun q hq => (hcase q hq).1)
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact freshCeil_resolvedIn_le hb)
    (bindsEncoded_nil _ _) henc
  exact ⟨V, hV, c, hc, σ, hσ, hM, by simp [hmatch]⟩

/-- **Where every argument pattern of the cases of the carrier's tables is at heads that renaming
keeps, what eager substitution leaves is a residual case of the sort conditions**: the residual
case `unnormal` asks for a case with an argument pattern that is not (`ResolvedCase.of_headsKept`),
so only `sorted` is left, which is a sort condition's residual case.  WireGuard's carrier is such
(`Examples/Native/WireGuard/Completeness.lean`). -/
theorem SubstitutedResidual.sortResidual_of_headsKept {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, ∀ q ∈ c.args,
      headsKept registry.theory q = true)
    (h : SubstitutedResidual registry ctx) :
    ∃ c, Constraint.termCondition c ∈ ctx ∧ SortResidual registry ctx c := by
  cases h with
  | sorted f ps x c _ _ hc _ _ hs => exact ⟨c, hc, hs⟩
  | unnormal f ps a _ _ _ _ _ hnk _ =>
      obtain ⟨V, hV, c, hc, q, hq, hf⟩ := hnk
      have hVmem : V ∈ registry.theory.variants := by
        unfold variantsOf at hV
        exact List.mem_of_find?_eq_some hV
      rw [hk V hVmem c hc q hq] at hf
      cases hf

/-- **At a normal-form condition of a leaf without a move, a sorted metavariable defined by an
application is a residual case of the sort conditions, or no substitution is pending**, where the
search substitutes definitions as soon as it has them, over a carrier whose normal forms invent no
name (`GTheory.NamesKept`), with the construction laws.

* A sorted metavariable `?x` of the condition `irreducible f(ps)`, or of the definition of one of
  its metavariables, defined by an application, has a sort condition the leaf does not meet
  (`sortMet_eq_false_of_appliesSymbol`), a residual case of the sort conditions
  (`sort_residual_of_unmet`), as the leaf has no move (`SubstitutedResidual.sorted`).
* Otherwise no such metavariable is sorted and defined by an application, and no substitution is
  pending (`noMove_not_pending`): a metavariable of the condition is undefined or defined by a
  term whose instances need not be normal forms, else the substitution changes the condition
  (`irreducible_substituteNormal_ne`); and a metavariable of its definition is undefined, else
  the substitution changes the equation the definition is read off (`pending_of_defMeta`).

The analysis of a reducible condition reads both parts (`substitutedResidual_of_reducible`), and
so does that of a side an irreducible pattern denotes only modulo the theory
(`CoveredModulo.substitutedResidual`). -/
theorem sortedResidual_or_substituted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (hK : registry.theory.NamesKept) (he : D.eagerSubstitution = true)
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false)
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l)
    (hn : Ctx.Normal registry.theory l.ctx)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = []) (cert : Certificate Sig)
    {f : Sig.FunSym} {ps : List Sig.GTermPattern}
    (hp : Constraint.irreducible (.func f ps) ∈ l.ctx) :
    SubstitutedResidual registry l.ctx ∨
      ((∀ x, (x ∈ (GTermPattern.func f ps).metas ∨ ∃ m ∈ (GTermPattern.func f ps).metas,
          x ∈ (defsSubst (ctxDefs registry.theory l.ctx) m).metas) →
        ¬ (x ∈ atomMetas l.ctx ∧
          appliesSymbol (defsSubst (ctxDefs registry.theory l.ctx) x) = true)) ∧
      ∀ m ∈ (GTermPattern.func f ps).metas, hasDef (ctxDefs registry.theory l.ctx) m = true →
        evalNormal registry.theory (defsSubst (ctxDefs registry.theory l.ctx) m) = false ∧
          ∀ y ∈ (defsSubst (ctxDefs registry.theory l.ctx) m).metas,
            hasDef (ctxDefs registry.theory l.ctx) y = false) := by
  have hdefs : ctxDefs registry.theory (readCtx l.ctx) = ctxDefs registry.theory l.ctx :=
    ctxDefs_expand _ _
  -- a sorted metavariable defined by an application: its sort condition is a residual case
  by_cases hst : ∃ x, (x ∈ (GTermPattern.func f ps).metas ∨ ∃ m ∈ (GTermPattern.func f ps).metas,
      x ∈ (defsSubst (ctxDefs registry.theory l.ctx) m).metas) ∧ x ∈ atomMetas l.ctx ∧
      appliesSymbol (defsSubst (ctxDefs registry.theory l.ctx) x) = true
  · obtain ⟨x, hx, hxs, happ⟩ := hst
    obtain ⟨c, hc, hcx⟩ := exists_sortCond_of_atomMetas hxs
    have hmet := sortMet_eq_false_of_appliesSymbol (registry := registry) (ctx := l.ctx) hcx
      (by rw [hdefs]; exact happ) cert
    rcases sort_residual_of_unmet hK he hk hsearch hL ho hn (Ctx.mem_expand_of_mem hc rfl) hmet with
      h | h
    · exact (h hm).elim
    · exact .inl (.sorted f ps x c hp hx hc hcx happ h)
  have hns : ∀ x, (x ∈ (GTermPattern.func f ps).metas ∨ ∃ m ∈ (GTermPattern.func f ps).metas,
      x ∈ (defsSubst (ctxDefs registry.theory l.ctx) m).metas) →
      ¬ (x ∈ atomMetas l.ctx ∧
        appliesSymbol (defsSubst (ctxDefs registry.theory l.ctx) x) = true) :=
    fun x hx h => hst ⟨x, hx, h⟩
  -- no substitution is pending at the condition's metavariables and their definitions'
  refine .inr ⟨hns, fun m hmp hmd => ⟨?_, fun y hy => ?_⟩⟩
  · cases hnf : evalNormal registry.theory (defsSubst (ctxDefs registry.theory l.ctx) m)
    · rfl
    · exact (noMove_not_pending he hm hmd (hns m (.inl hmp)) hp rfl
        (patAnyMeta_of_mem _ hmp) (irreducible_substituteNormal_ne hmp
          (not_mem_metas_defsSubst (ctxDefs_acyclic _ _) hmd) hnf)).elim
  · cases hyd : hasDef (ctxDefs registry.theory l.ctx) y
    · rfl
    · obtain ⟨c, hc, hcd, hca, hch⟩ := pending_of_defMeta hmd hy hyd
      exact (noMove_not_pending he hm hyd (hns y (.inr ⟨m, hmp, hy⟩)) hc hcd hca hch).elim

/-- **A normal-form condition `irreducible f(ps)` at a symbol `f` with a table `V`, which the check
reads as reducible, is a residual case eager substitution leaves** (`SubstitutedResidual`), at an
open leaf without a move, over every carrier with the certificate's laws, where search
substitutes definitions as soon as it has them:

* a sorted metavariable of the condition, or of the definition of one of its metavariables,
  defined by an application, is a residual case of the sort conditions, or no substitution is
  pending (`sortedResidual_or_substituted`);
* a metavariable of the condition whose definition the search evaluates is a move
  (`acceptedMoves_ne_nil_of_unevaluated`);
* a metavariable argument resolves to an application no normal-form condition marks only where its
  definition is a renaming, which the substitution changes in the condition, or an application,
  which the search evaluates as an equation of the leaf as it stands, and substitutes where it is
  read off an equation between argument-wise applications (`pending_of_unequated`).

A case of `V` that the check's values take and that matches the resolved arguments as they stand
(`ResolvedCase`) closes the leaf.  Its argument patterns are normal forms at its values
(`caseArgsB`, `TableLaws.argsNormal`), so they are the check's values of the arguments, and `f`
applied to these is no normal form, so the case does not keep the application.  An argument pattern
under the case's normal-form condition is an application at a symbol where the carrier is not
argument-wise, and so is the resolved argument it matches, which is then a metavariable that
resolves to such an application, which a condition of the leaf marks.  So the closer finds a case
that rewrites the application (`rewritingVariant`), and closes the leaf, which is open.

Where every argument pattern of `V`'s cases is at heads that renaming keeps (`headsKept`), the
covering law's case is such a case (`ResolvedCase.of_headsKept`).  So where no such case exists and
some argument pattern is not at such heads, an argument whose resolution, read with the check's
names, is no normal form is a residual case (`unnormal`).  Otherwise the arguments' resolutions
encode normal forms, which are the check's values of the arguments
(`eval_normalValues_of_evalNormal`): the carrier's covering law (`SymbolVariants.Cover`, from
`GTheory.variants_sound`) gives a case of `V` and values that make it the one of `f` applied to
them, and the case's argument patterns at its values are the arguments themselves, so it matches
the resolved arguments (`matchTermPatList_of_encode`): it is such a case.

`reducible_residual` reads it at the condition the check reports; a side an irreducible pattern
denotes only modulo the theory reads it at that pattern's condition, which the leaf fails too
(`CoveredModulo.substitutedResidual`). -/
theorem substitutedResidual_of_reducible {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry) (hsearch : SearchFacts registry)
    (hK : registry.theory.NamesKept) (hT : registry.theory.TableHeadsKept)
    (he : D.eagerSubstitution = true) (hL : registry.theory.ConstructionLaws)
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l)
    (hn : Ctx.Normal registry.theory l.ctx)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = [])
    (hopen : leafCloses registry l.ctx = false) (cert : Certificate Sig)
    {f : Sig.FunSym} {ps : List Sig.GTermPattern}
    (hp : Constraint.irreducible (.func f ps) ∈ l.ctx)
    {V : SymbolVariants Sig.toGTermSignature} (hV : variantsOf registry.theory f ps.length = some V)
    (hred : registry.theory.normTerm
        (.func f (ps.map (·.eval (normalValues registry l.ctx (.func f ps))))) ≠
      .func f (ps.map (·.eval (normalValues registry l.ctx (.func f ps))))) :
    SubstitutedResidual registry l.ctx := by
  have hdefs : ctxDefs registry.theory (readCtx l.ctx) = ctxDefs registry.theory l.ctx :=
    ctxDefs_expand _ _
  obtain ⟨f', ps', hfe, hen⟩ := ho.invariant.normalConditions.applied (.inl hp)
  cases hfe
  -- the check's instances of the arguments are normal forms
  have hargsN : ∀ a ∈ ps, registry.theory.normTerm
      (a.eval (normalValues registry l.ctx (.func f ps))) =
        a.eval (normalValues registry l.ctx (.func f ps)) := by
    have hnv : ∀ m, registry.theory.normTerm (normalValues registry l.ctx (.func f ps) m) =
        normalValues registry l.ctx (.func f ps) m := fun m =>
      registry.theory.normTerm_idempotent _
    exact fun a ha => evalNormal_sound _ hnv a (hen a ha)
  -- a sorted metavariable defined by an application: its sort condition is a residual case;
  -- otherwise no substitution is pending
  rcases sortedResidual_or_substituted hK he ht.argsNormal.noKeep hsearch hL ho hn hm cert hp with
    h | ⟨hns, hsubst⟩
  · exact h
  -- a metavariable of the condition whose definition the search evaluates: a move
  by_cases hev : ∃ m ∈ (GTermPattern.func f ps).metas, Evaluable registry l.ctx m
  · exfalso
    obtain ⟨m, hmp, h, as, g, bs, hd, heq, hres, hsplit, hun⟩ := hev
    refine acceptedMoves_ne_nil_of_unevaluated hp hmp hd (by rw [← hdefs]; exact hres)
      hsplit (fun hmem => hun ?_) heq ht.argsNormal.noKeep hm
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
    obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq
    cases c with
    | irreducible q' =>
        cases hcq
        obtain ⟨f'', qs, rfl, -⟩ := ho.invariant.normalConditions.applied (.inl hc)
        refine List.mem_map.mpr ⟨_, List.mem_filterMap.mpr
          ⟨_, Ctx.mem_expand_of_mem hc rfl, rfl⟩, ?_⟩
        rw [resolvedIn, hdefs]
        exact hqe
    | _ => cases hcq
  have hev' : ∀ m ∈ (GTermPattern.func f ps).metas, ¬ Evaluable registry l.ctx m :=
    fun m hm he => hev ⟨m, hm, he⟩
  -- a metavariable argument resolves to an application no normal-form condition marks only where
  -- a substitution is pending or its definition is evaluated
  have hum : ¬ ∃ m g bs, GTermPattern.metaVar m ∈ ps ∧
      resolvedIn registry l.ctx (.metaVar m) = .func g bs ∧ registry.theory.argwise g = false ∧
      (splitVariantsOf registry.theory g bs.length).isSome = true ∧
      GTermPattern.func g bs ∉
        (irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx) := by
    rintro ⟨m, g, bs, h₁, h₂, h₃, h₄, h₅⟩
    have hmp : m ∈ (GTermPattern.func f ps).metas := by
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨_, h₁, by simp⟩
    have hres : resolveN (ctxDefs registry.theory l.ctx)
        ((ctxDefs registry.theory l.ctx).length + 1) (.metaVar m) = .func g bs := by
      rw [← hdefs]
      exact h₂
    have hmd : hasDef (ctxDefs registry.theory l.ctx) m = true := by
      have hne : resolveN (ctxDefs registry.theory l.ctx)
          ((ctxDefs registry.theory l.ctx).length + 1) (.metaVar m) ≠ .metaVar m := by
        rw [hres]
        exact fun h => by cases h
      obtain ⟨y, hy, hyd⟩ := exists_hasDef_of_resolveN_ne hne
      simp only [GTerm.metas, List.mem_singleton] at hy
      exact hy ▸ hyd
    have hstep := resolveN_metaVar_step (ctxDefs_acyclic registry.theory l.ctx) m
    rw [hres] at hstep
    have hsm := hsubst m hmp hmd
    generalize hd : defsSubst (ctxDefs registry.theory l.ctx) m = t at hstep hsm
    cases t with
    | metaVar m' => simp [evalNormal] at hsm
    | fresh k => rw [resolveN_fresh] at hstep; cases hstep
    | const k => rw [resolveN_const] at hstep; cases hstep
    | func h as =>
        by_cases heq : ∃ d ∈ l.ctx, isEquationOf (.func h as) (.metaVar m) d = true
        · exact hev' m hmp ⟨h, as, g, bs, hd, heq, h₂, h₄, h₅⟩
        · obtain ⟨c, hc, hcd, hca, hch⟩ := pending_of_unequated hmd (by rw [hd]; exact heq)
          exact noMove_not_pending he hm hmd (hns m (.inl hmp)) hc hcd hca hch
  simp only [not_exists, not_and, not_not] at hum
  -- the table
  obtain ⟨hVmem, hVp⟩ : V ∈ registry.theory.variants ∧
      (decide (V.sym = f) && V.arity == ps.length) = true := by
    unfold variantsOf at hV
    have h := List.find?_some hV
    exact ⟨List.mem_of_find?_eq_some hV, h⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVp
  obtain ⟨hsym, har⟩ := hVp
  -- a case of the table that the check's values take and that matches the resolved arguments
  -- closes the leaf
  have hclosed : ¬ ResolvedCase registry l.ctx f ps := by
    rintro ⟨V', hV', c, hc, σ, hσ, ⟨hm₁, -, hm₃, -⟩, hmatch⟩
    rw [hV] at hV'
    cases hV'
    have hcase := ht.argsNormal V hVmem c hc
    simp only [caseArgsB, List.all_eq_true, Bool.and_eq_true] at hcase
    obtain ⟨hmk, hcase⟩ := hcase
    -- the case's argument patterns are normal forms at its values
    have hexact : ∀ q ∈ c.args, registry.theory.normTerm (q.eval σ) = q.eval σ := by
      intro q hq
      by_cases hn : q ∈ c.normal
      · exact hm₃ q hn
      · have hq' := (hcase q hq).2
        simp only [List.elem_eq_mem, decide_eq_true_eq, hn, ite_false] at hq'
        have he : q.eval σ = q.eval fun m => registry.theory.normTerm (σ m) :=
          GTermPattern.eval_congr q fun m hm => (hσ m (by
            simp only [Variant.metas, Variant.patterns, List.flatMap_append, List.mem_append,
              List.mem_flatMap]
            exact .inl (.inl (.inl ⟨q, hq, hm⟩)))).symm
        rw [he]
        exact argNormalB_sound registry.theory
          (fun x => registry.theory.normTerm_idempotent (σ x)) hq'
    -- so they are, at its values, the check's values of the arguments
    have heq : c.args.map (·.eval σ) =
        ps.map (·.eval (normalValues registry l.ctx (.func f ps))) := by
      rw [show c.args.map (·.eval σ) = c.args.map (fun q => registry.theory.normTerm (q.eval σ))
        from List.map_congr_left fun q hq => (hexact q hq).symm]
      exact hm₁
    -- the case rewrites the application
    have hkeep : c.keepsApplication f = false := by
      cases hk : c.keepsApplication f with
      | false => rfl
      | true =>
          exfalso
          simp only [Variant.keepsApplication, Bool.and_eq_true, decide_eq_true_eq,
            List.elem_eq_mem] at hk
          obtain ⟨hr, hrn⟩ := hk
          have := hm₃ _ hrn
          rw [hr, GTermPattern.eval_func, heq] at this
          exact hred this
    -- the match makes the resolved arguments instances of the case's argument patterns
    obtain ⟨σ', hσ'⟩ := Option.isSome_iff_exists.mp hmatch
    have hsub : c.args.map (·.subst σ'.toSubst) = (ps.map (resolvedIn registry l.ctx)).map id := by
      rw [List.map_id]
      exact GTermPattern.matchTermPatList_subst hσ' σ' (Bindings.Sub.refl _)
    -- a normal-form pattern of the case reads an argument the leaf marks
    have hmarked : ∀ pa ∈ c.args.zip (ps.map (resolvedIn registry l.ctx)), pa.1 ∈ c.normal →
        pa.2 ∈ (irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx) := by
      intro pa hpa hn
      have hpe : pa.1.subst σ'.toSubst = pa.2 := map_eq_map_zip hsub pa hpa
      have hq := (hcase pa.1 (List.of_mem_zip hpa).1).2
      simp only [List.elem_eq_mem, decide_eq_true_eq, hn, ite_true] at hq
      obtain ⟨a, ha, hra⟩ := List.mem_map.mp (List.of_mem_zip hpa).2
      obtain ⟨g, qs, hg, hgw, hgs⟩ : ∃ g qs, pa.1 = .func g qs ∧
          registry.theory.argwise g = false ∧
          (splitVariantsOf registry.theory g qs.length).isSome = true := by
        cases h1 : pa.1 with
        | func g qs =>
            rw [h1] at hq
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
            exact ⟨g, qs, rfl, hq⟩
        | _ => rw [h1] at hq; cases hq
      rw [hg, GTermPattern.subst_func, ← hra] at hpe
      have hen' := hen a ha
      cases a with
      | metaVar m =>
          cases hb : resolvedIn registry l.ctx (.metaVar m) with
          | func g' bs =>
              rw [hb, GTerm.func.injEq] at hpe
              obtain ⟨rfl, hpe'⟩ := hpe
              have hlen : qs.length = bs.length := by
                simpa using congrArg List.length hpe'
              rw [← hra, hb]
              exact hum m g bs ha hb hgw (hlen ▸ hgs)
          | _ => rw [hb] at hpe; cases hpe
      | fresh n =>
          rw [resolvedIn, resolveN_fresh] at hpe
          cases hpe
      | const k =>
          rw [resolvedIn, resolveN_const] at hpe
          cases hpe
      | func h as =>
          rw [resolvedIn, resolveN_func_map, GTerm.func.injEq] at hpe
          obtain ⟨rfl, -⟩ := hpe
          rw [evalNormal_func, Bool.and_eq_true] at hen'
          rw [hen'.1] at hgw
          cases hgw
    have hrw : rewritingVariant registry.theory
        (closeUnderDefs (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (atomMetas (readCtx l.ctx)))
        ((irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx)) f
          (ps.map (resolvedIn registry l.ctx)) = true :=
      rewritingVariant_of_marked (by rw [List.length_map, hV]) hc (by simpa using hkeep)
        (by simpa using hmk) (by simp [hσ']) fun pa hpa hn => hmarked pa hpa hn
    have := leafCloses_of_rewritingVariant hp hrw
    rw [hopen] at this
    cases this
  -- where every argument pattern of the table's cases is at heads that renaming keeps, the
  -- covering law's case matches the resolved arguments, so it closes the leaf
  by_cases hkept : ∀ c ∈ V.cases, ∀ q ∈ c.args, headsKept registry.theory q = true
  · exact (hclosed (ResolvedCase.of_headsKept ht hsearch.shapes hK hL hT hn ho.invariant.shape hp
      hen hsubst hV hkept)).elim
  have hnk : ∃ V, variantsOf registry.theory f ps.length = some V ∧
      ∃ c ∈ V.cases, ∃ q ∈ c.args, headsKept registry.theory q = false := by
    simp only [not_forall, Bool.not_eq_true] at hkept
    obtain ⟨c, hc, q, hq, hf⟩ := hkept
    exact ⟨V, hV, c, hc, q, hq, hf⟩
  -- an argument whose resolution, read with the check's names, is no normal form: the residual
  -- case
  by_cases hun : ∃ a ∈ ps, registry.theory.normTerm ((resolvedIn registry l.ctx a).encodeMetas
      (normalOffset registry l.ctx (.func f ps))) ≠
        (resolvedIn registry l.ctx a).encodeMetas (normalOffset registry l.ctx (.func f ps))
  · obtain ⟨a, ha, hne⟩ := hun
    exact .unnormal f ps a hp ha hne hev' hsubst hnk hclosed
  -- otherwise the arguments' resolutions encode the check's values, and the covering law's case
  -- matches them
  exfalso
  refine hclosed ?_
  simp only [not_exists, not_and, not_not] at hun
  have hvs : ps.map (·.eval (normalValues registry l.ctx (.func f ps))) =
      (ps.map (resolvedIn registry l.ctx)).map
        (·.encodeMetas (normalOffset registry l.ctx (.func f ps))) := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    rw [Function.comp_apply, eval_normalValues_of_evalNormal (hen a ha)]
    exact hun a ha
  obtain ⟨c, hc, σ, hσ, hM⟩ := (registry.theory.variants_sound V hVmem).1
    (ps.map (·.eval (normalValues registry l.ctx (.func f ps)))) (by simp [har])
    (fun v hv => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact hargsN a ha)
  rw [hsym] at hM
  have hcase := ht.argsNormal V hVmem c hc
  simp only [caseArgsB, List.all_eq_true, Bool.and_eq_true] at hcase
  obtain ⟨-, hcase⟩ := hcase
  -- the case's argument patterns are normal forms at its values
  have hexact : ∀ q ∈ c.args, registry.theory.normTerm (q.eval σ) = q.eval σ := by
    intro q hq
    by_cases hn : q ∈ c.normal
    · exact hM.2.2.1 q hn
    · have hq' := (hcase q hq).2
      simp only [List.elem_eq_mem, decide_eq_true_eq, hn, ite_false] at hq'
      have he : q.eval σ = q.eval fun m => registry.theory.normTerm (σ m) :=
        GTermPattern.eval_congr q fun m hm => (hσ m (by
          simp only [Variant.metas, Variant.patterns, List.flatMap_append, List.mem_append,
            List.mem_flatMap]
          exact .inl (.inl (.inl ⟨q, hq, hm⟩)))).symm
      rw [he]
      exact argNormalB_sound registry.theory
        (fun x => registry.theory.normTerm_idempotent (σ x)) hq'
  -- so they are the arguments themselves, and the case matches the resolved arguments
  have hargs : c.args.map (·.eval σ) =
      (ps.map (resolvedIn registry l.ctx)).map
        (·.encodeMetas (normalOffset registry l.ctx (.func f ps))) := by
    rw [← hvs, ← hM.1]
    exact List.map_congr_left fun q hq => (hexact q hq).symm
  obtain ⟨σ', hmatch, -⟩ := matchTermPatList_of_encode c.args (ps.map (resolvedIn registry l.ctx))
    [] (fun q hq => (hcase q hq).1)
    (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact freshCeil_resolvedIn_le hb)
    (bindsEncoded_nil _ σ) hargs
  exact ⟨V, hV, c, hc, σ, hσ, hM, by simp [hmatch]⟩

/-- **A normal-form condition an open leaf fails is a residual case, or the leaf has a move**
(`ReducibleResidual`), over every carrier with the certificate's laws, on a model and a seed of the
scope.  The check reports the failure at a condition of the leaf (`OpenReachable.reducible_atRoot`),
whose kind and head come from a split by variants or from a graph source that brings them
(`OpenReachable.normalOrigins`): a condition up to the arrangement of AC factors from a source
(`ac`); a condition at a symbol without a table from a table's normal-form pattern or a source
(`untabled`).  At a symbol `f` with a table, where the search has no move, it is a residual case
eager substitution leaves (`substitutedResidual_of_reducible`). -/
theorem reducible_residual {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (ht : TableLaws registry) (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept)
    (hT : registry.theory.TableHeadsKept) (htab : registry.theory.TableHeadsTabled)
    (S : Scope registry D ctx₀ heads R F)
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l) {p : Sig.GTermPattern}
    (hf : leafFailure registry D lemmas l = .ok (some (.equations (.reducible p)))) :
    HasMove registry D l ∨ ReducibleResidual registry D.graphSources l.ctx := by
  by_cases hmv : HasMove registry D l
  · exact .inl hmv
  refine .inr ?_
  have hm : acceptedMoves registry D l.ctx l.memo l.next = [] := by
    simpa [HasMove] using hmv
  have he := S.criteria.eagerSubstitution
  have hopen := leafCloses_eq_false ho.isOpen
  have horig := ho.normalOrigins ht hsearch hT S.toAnyCriteriaScope
  obtain ⟨cert, -, -⟩ := firstFailure_of_leafFailure hf
  rcases ho.reducible_atRoot hf with hac | ⟨f, ps, rfl, hp, -, hred⟩
  · -- a condition up to the arrangement of AC factors: only a graph source brings one
    obtain ⟨f, ps, rfl, -⟩ := ho.invariant.normalConditions.applied (.inr hac)
    rcases (horig _ hac : NormalOrigin registry.theory D.graphSources [] (true, f)) with
      ⟨h1, -⟩ | hsrc | hnil
    · cases h1
    · exact .ac f ps hac hsrc
    · cases hnil
  cases hV : variantsOf registry.theory f ps.length with
  | none =>
      -- a symbol without a table: no table's normal-form pattern has it, which every such head
      -- has (the certificate's law), so a graph source brings it
      have hlen := GTermPattern.length_of_scope (ho.invariant.shape _ hp)
      refine .untabled f ps hp hV hlen ?_
      rcases (horig _ hp : NormalOrigin registry.theory D.graphSources [] (false, f)) with
        ⟨-, h1⟩ | hsrc | hnil
      · obtain ⟨V', hV', c, hc, qs, hq⟩ := h1
        have hsome := htab V' hV' c hc f qs hq
        have hqs : qs.length = Sig.funArity f :=
          GTermPattern.length_of_scope (ht.tablesPass V' hV' c hc _
            (by simp [Variant.patterns, hq]))
        rw [hqs, ← hlen, hV] at hsome
        cases hsome
      · exact hsrc
      · cases hnil
  | some V =>
      exact .substituted (substitutedResidual_of_reducible ht hsearch hK hT he
        F.construction.laws ho (ho.normal ht hsearch S.toAnyCriteriaScope) hm hopen cert hp hV
        hred)

/-- **A side an irreducible pattern of an open leaf without a move denotes only modulo the theory
leaves a residual case of the normal-form conditions** (`SubstitutedResidual`), at that pattern's
condition `irreducible f(is)`, over every carrier with the certificate's laws, where the search
substitutes definitions as soon as it has them and the carrier keeps a normal application under
renaming at the head of each normal-form condition of the leaf (`NormalHeadsKept`, which every
leaf the search reaches has, `OpenReachable.normalHeadsKept`).  The head `f` has a table
(`CoveredModulo.tabled`).

* Where the check reads the condition as reducible, the leaf fails it too, after the equation in
  the order of the context, and the analysis of a reducible condition answers it
  (`substitutedResidual_of_reducible`).
* Where the check reads it as a normal form, a sorted metavariable defined by an application is a
  residual case of the sort conditions, or no substitution is pending
  (`sortedResidual_or_substituted`).  With none pending, each argument's resolution encodes an
  open normal form (`normTerm_encode_resolvedIn`), and the check's value of the argument is the
  normal form of that resolution read with the check's names (`eval_normalValues_of_evalNormal`).
  Renaming the check's names back to the atoms they encode (`offsetToAtoms`) normalizes each
  value to its resolution's encoding (the open-comparison law), and keeps the application of `f`
  a normal form, since the carrier keeps a normal application under renaming at `f`.  So the
  pattern after the definitions is an open normal form, which a side it denotes only modulo the
  theory excludes (`CoveredModulo.unnormal`). -/
theorem CoveredModulo.substitutedResidual {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry) (hsearch : SearchFacts registry)
    (hK : registry.theory.NamesKept) (hT : registry.theory.TableHeadsKept)
    (he : D.eagerSubstitution = true) (hL : registry.theory.ConstructionLaws)
    {l : OpenLeaf Sig} (ho : OpenReachable registry D ctx₀ l)
    (hn : Ctx.Normal registry.theory l.ctx) (hkept : NormalHeadsKept registry l.ctx)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = [])
    (hopen : leafCloses registry l.ctx = false) (cert : Certificate Sig)
    {s : Sig.GTermPattern} {f : Sig.FunSym} {is : List Sig.GTermPattern}
    (hc : CoveredModulo registry l.ctx s f is) : SubstitutedResidual registry l.ctx := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp hc.tabled
  -- the check reads the condition as reducible: the analysis of a reducible condition
  by_cases hred : registry.theory.normTerm
      (.func f (is.map (·.eval (normalValues registry l.ctx (.func f is))))) =
    .func f (is.map (·.eval (normalValues registry l.ctx (.func f is))))
  swap
  · exact substitutedResidual_of_reducible ht hsearch hK hT he hL ho hn hm hopen cert
      hc.irreducible hV hred
  -- a sorted metavariable defined by an application: a residual case of the sort conditions
  rcases sortedResidual_or_substituted hK he ht.argsNormal.noKeep hsearch hL ho hn hm cert
      hc.irreducible with
    h | ⟨-, hsubst⟩
  · exact h
  -- otherwise the pattern after the definitions is an open normal form
  exfalso
  refine hc.unnormal ?_
  obtain ⟨f', ps', hfe, hen⟩ := ho.invariant.normalConditions.applied (.inl hc.irreducible)
  cases hfe
  have hsh := ho.invariant.shape
  have hpsP : ∀ a ∈ is, a.passes ShapeTest.scope = true := by
    have := hsh _ hc.irreducible
    simp only [Constraint.passes, GTermPattern.passes_func, Bool.and_eq_true,
      List.all_eq_true] at this
    exact this.2
  -- the arguments' resolutions, read with the check's names, have no destructor
  have hus : ∀ u ∈ is.map (fun a => (resolvedIn registry l.ctx a).encodeMetas
      (normalOffset registry l.ctx (.func f is))), u.constructorOnly = true := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
    have hpass := Passes.resolveN registry.theory hsh.expand
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (hpsP b hb)
    rw [GTermPattern.passes_scope, Bool.and_eq_true, Bool.and_eq_true] at hpass
    exact GTermPattern.constructorOnly_encodeMetas _ _ hpass.1
  -- renamed back to the atoms the check's names encode, they normalize to the resolutions'
  -- encodings, which are open normal forms
  have hback : (is.map (fun a => (resolvedIn registry l.ctx a).encodeMetas
      (normalOffset registry l.ctx (.func f is)))).map (fun u => registry.theory.normTerm
        (u.substFresh (offsetToAtoms (normalOffset registry l.ctx (.func f is))))) =
      is.map fun a => (resolvedIn registry l.ctx a).encode := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have hen' : ((resolvedIn registry l.ctx a).encodeMetas
        (normalOffset registry l.ctx (.func f is))).substFresh
          (offsetToAtoms (normalOffset registry l.ctx (.func f is))) =
        (resolvedIn registry l.ctx a).encode :=
      GTermPattern.encodeMetas_substFresh_encode _ _
        (GTermPattern.freshBelow_of_freshCeil_le _ (freshCeil_resolvedIn_le ha))
    show registry.theory.normTerm (((resolvedIn registry l.ctx a).encodeMetas
      (normalOffset registry l.ctx (.func f is))).substFresh
        (offsetToAtoms (normalOffset registry l.ctx (.func f is)))) = _
    rw [hen']
    refine normTerm_encode_resolvedIn hK hL hn hsh (hen a ha) fun m hm => hsubst m ?_
    simp only [GTermPattern.metas_func, List.mem_flatMap]
    exact ⟨a, ha, hm⟩
  -- the check reads the condition as `f` applied to the normal forms of those readings
  have hcheck : is.map (·.eval (normalValues registry l.ctx (.func f is))) =
      (is.map fun a => (resolvedIn registry l.ctx a).encodeMetas
        (normalOffset registry l.ctx (.func f is))).map registry.theory.normTerm := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => eval_normalValues_of_evalNormal (hen a ha)
  rw [hcheck] at hred
  -- the carrier keeps that normal application under renaming
  have hren := hkept.1 f is hc.irreducible
    (offsetToAtoms (normalOffset registry l.ctx (.func f is)))
    (offsetToAtoms_injective _) (fun _ => .inl ⟨_, rfl⟩) _ hus
    (fun k c hk => by simp [offsetToAtoms] at hk) hred
  rw [hback] at hren
  -- so the pattern after the definitions is an open normal form
  have henc : (GTermPattern.func f (is.map (resolvedIn registry l.ctx))).encode =
      .func f (is.map fun a => (resolvedIn registry l.ctx a).encode) := by
    rw [GTermPattern.encode_func, List.map_map]
    rfl
  rw [show resolvedIn registry l.ctx (.func f is) = .func f (is.map (resolvedIn registry l.ctx))
    from resolveN_func_map _ f is, normPat, henc, hren, id_eq, ← henc,
    GTermPattern.decode_encode]

/-- **An equation an open leaf fails is a residual case, or the leaf has a move**
(`EquationResidual`), over every carrier whose tables have their laws (`TableLaws`), whose search
supplies data that pass the shape tests (`SearchFacts`) and whose normal forms invent no name
(`GTheory.NamesKept`), on a model and a seed of the scope.  Where the search has no move:

* every equation that fails is between sides the definitions leave alone, or a side has a sorted
  metavariable defined by an application whose sort condition the leaf does not meet
  (`resolved_or_sortedUnmet`, the search substituting definitions as the scope asks); that
  condition has a move or a closer, or is a residual case of the sort conditions
  (`sort_residual_of_unmet`), the case `sorted`;
* else, where the equations fail at one of a base's heads in every description of the carrier by
  ground equations over a base (`GroundHeads`), the case `base`;
* else, in a description where they do not, the moves and closers at argument-wise heads
  (`equation_of_noMove`) and at the ground heads (`groundEquation_of_noMove`) answer the smallest
  equation that fails, or it is a case they leave (`GroundResidual`), the case `ground`; the
  hooks at the base's heads read only equations at one of its heads, which the description
  excludes;
* a side an irreducible pattern of the leaf denotes only modulo the theory (`CoveredModulo`), the
  case `coveredModulo`, is a residual case of the normal-form conditions at that pattern
  (`CoveredModulo.substitutedResidual`), whose head is one where the carrier keeps a normal
  application under renaming, as at every normal-form condition of a leaf the search reaches
  (`OpenReachable.normalHeadsKept`, from the certificate's `heads`).

The leaf is well formed (`Invariant.shape`), and the search's supply bounds it
(`SearchReachable.bounds`). -/
theorem equation_residual {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (ht : TableLaws registry) (hsearch : SearchFacts registry) (hK : registry.theory.NamesKept)
    (hT : registry.theory.TableHeadsKept) (S : Scope registry D ctx₀ heads R F) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {a b : Sig.GTermPattern}
    (hf : leafFailure registry D lemmas l = .ok (some (.equations (.equation a b)))) :
    HasMove registry D l ∨ EquationResidual registry l := by
  by_cases hmv : HasMove registry D l
  · exact .inl hmv
  refine .inr ?_
  have hm : acceptedMoves registry D l.ctx l.memo l.next = [] := by
    simpa [HasMove] using hmv
  have he := S.criteria.eagerSubstitution
  have hopen := leafCloses_eq_false ho.isOpen
  have hn := ho.normal ht hsearch S.toAnyCriteriaScope
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨hab, hne⟩ := equation_of_firstFailure hff
  -- every equation that fails is between sides the definitions leave alone, or `sorted`
  by_cases hres : ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
      resolvedIn registry l.ctx p = p ∧ resolvedIn registry l.ctx q = q
  swap
  · simp only [not_forall] at hres
    obtain ⟨p, q, hpq, hne', hnr⟩ := hres
    rcases resolved_or_sortedUnmet he hm hpq hne' with h | ⟨x, c, hx, hc, hcx, happ, hmet⟩
    · exact absurd h hnr
    · rcases sort_residual_of_unmet hK he ht.argsNormal.noKeep hsearch F.construction.laws ho hn hc
          (hmet cert) with
        h | h
      · exact absurd h hmv
      · exact .sorted p q x c hpq hne' hx hc hcx happ h
  -- at one of a base's heads in every description: `base`
  by_cases hbase : ∀ G B, GroundHeads registry.theory G B → BaseEquation registry B l
  · exact .base hbase
  simp only [not_forall] at hbase
  obtain ⟨G, B, hG, hnb⟩ := hbase
  -- a side an irreducible pattern denotes only modulo the theory: `coveredModulo`
  have hcovered : ∀ s f is, CoveredModulo registry l.ctx s f is → EquationResidual registry l :=
    fun s f is hc => .coveredModulo s f is hc (hc.substitutedResidual ht hsearch hK hT he
      F.construction.laws ho hn (ho.normalHeadsKept ht hsearch hT S.toAnyCriteriaScope) hm hopen
      cert)
  have hnorm := eqSidesNormal_of_normal hK F.construction.laws hn ho.invariant.shape
  -- else the moves and closers at the argument-wise and the ground heads: `ground`
  exact groundEquation_of_noMove hG hm hopen ho.invariant.shape hnorm ho.reachable.bounds hres
    (fun n ih p q hp hne' hpr hqr hcs hc hB hn => by
      -- an application the leaf marks irreducible, read against the other side
      have ih' : ∀ {l' r' : Sig.GTermPattern}, sizeOf l' + sizeOf r' ≤ n → ∀ p' q',
          Constraint.eqTerm p' q' ∈ readCtx l.ctx →
          equated registry (ctxDefs registry.theory (readCtx l.ctx))
            ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p' q' = false →
          sizeOf (resolvedIn registry l.ctx p') + sizeOf (resolvedIn registry l.ctx q') <
            sizeOf l' + sizeOf r' → EquationResidual registry l :=
        fun hsz p' q' h₁ h₂ h₃ => ih _ (by omega) p' q' h₁ h₂ le_rfl
      by_cases hmp : MarkedSide registry l.ctx p q
      · exact baseMarkedSide hG hcovered hm hopen ho.invariant.shape hnorm (.inl hp) hne' hpr hqr
          (ih' hn) hmp
      by_cases hmq : MarkedSide registry l.ctx q p
      · exact baseMarkedSide hG hcovered hm hopen ho.invariant.shape hnorm (.inr hp)
          (by rw [equated_comm]; exact hne') hqr hpr (ih' (by omega)) hmq
      -- a side headed by a group's symbol: the search's moves in the group
      have hgl := groupLeft_of_step hsearch hK F.construction.laws hG.size ho.reachable.bounds
        ho.invariant.shape hnorm hm hopen hp hne' hpr hqr hcs
      -- a smaller equation that fails, which the induction answers
      by_cases hsm : SmallerFails registry l.ctx p q
      · obtain ⟨p', q', h₁, h₂, h₃⟩ := hsm
        exact ih' hn p' q' h₁ h₂ h₃
      exact (hnb (BaseEquation.step p q hp hne' hpr hqr hcs hc hB hmp hmq hgl hsm)).elim)
    (fun m R hin heq hmr hRr hne' _ hB => by
      -- the occurs check that looks inside the applications the leaf marks irreducible
      cases hc : occursPairIn registry.theory.argwise
          ((irreducibleApps (readCtx l.ctx)).map (resolvedIn registry l.ctx)) (.metaVar m) R
      · -- a term headed by a group's symbol: the search's moves in the group
        obtain ⟨f, as, rfl, hBf⟩ := hB
        obtain ⟨hg₁, hg₂⟩ := groupLeft_of_occurs hsearch hK F.construction.laws hG.size
          ho.reachable.bounds ho.invariant.shape hnorm hm hopen hin heq hmr hRr
        exact (hnb (BaseEquation.occurs m _ hin heq hmr hRr hne' hc ⟨f, as, rfl, hBf⟩ hg₁
          hg₂)).elim
      · exact absurd (leafCloses_of_occursPairIn hin hmr hRr hc) (by rw [hopen]; simp))
    EquationResidual.ground hcovered ht.argsNormal.noKeep _ a b hab hne le_rfl

/-- **Where the data's graph sources are the entries of a table of the scope and of a table of
premise goals of the scope, a residual case of a normal-form condition is one eager substitution
leaves** (`SubstitutedResidual`): no entry brings a normal-form condition of its own
(`TableScope.not_bringsHead`, `PremiseTableScope.not_bringsHead`), so neither `ac` nor `untabled`
occurs.  The frontend registers a model's tables so (`SourceEntry.graphSources`,
`SourceEntry.graphSourcesWithPremises`). -/
theorem ReducibleResidual.substituted_of_tables {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D D₁ D₂ : CriteriaData Sig} {table premises : List (SourceEntry Sig)}
    (ht : TableLaws registry) (hts : TableScope registry D₁ table)
    (hp : PremiseTableScope registry D₂ premises)
    (hsrc : D.graphSources =
      SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premises)
    {ctx : Ctx Sig} (h : ReducibleResidual registry D.graphSources ctx) :
    SubstitutedResidual registry ctx := by
  have hnone : ∀ g ∈ D.graphSources, ∀ k, ¬ g.BringsHead registry.theory k := by
    intro g hg k
    rw [hsrc] at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact hts.not_bringsHead ht he _ k
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
      exact hp.not_bringsHead ht he _ k
  cases h with
  | ac f ps _ hb =>
      obtain ⟨g, hg, hb⟩ := hb
      exact absurd hb (hnone g hg _)
  | untabled f ps _ _ _ horig =>
      obtain ⟨g, hg, hb⟩ := horig
      exact absurd hb (hnone g hg _)
  | substituted h => exact h

/-- **No open leaf has a reducible instance of a normal-form condition**, over a carrier without
a table of variants and without a group (`leafFailure_ne_reducible`). -/
theorem movesAt_reducible_of_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hvg : registry.theory.variants = [] ∧ registry.theory.groups = []) :
    MovesAt registry fun f => ∃ p, f = .equations (.reducible p) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨p, rfl⟩ := hP
  exact absurd hf (leafFailure_ne_reducible hvg ho p)

/-- **A fresh name nodes of two classes take, or generate, has a move**, on every carrier whose
tables of variants have their laws (`TableLaws`) and whose search supplies data that pass the
shape tests (`SearchFacts`): the nodes of the leaf take fresh names in normal form
(`FreshTakenNormal`), since the leaf is in normal form (`OpenReachable.normal`) and every `Fr`
takes a name or a variable (`ModelScope.frTakesAtom`, `freshTakenNormal_of_normal`).  Where the search
had no move, eager substitution would leave no node taking a name under a pattern the definitions
change, since the leaf meets every sort condition, tested first (`not_unrestatedFresh_of_eager`,
with the invariant's `Invariant.takersCover`), so the leaf reads the names its nodes take as they
stand (`freshTakenRead_of_unrestated`), and the check's two nodes take the name, or generate it
(`freshTwice_takesOrGenerates`): then `freshUnique` is a move (`hasMove_of_freshTwice`,
`hasMove_of_freshGenerated`). -/
theorem movesAt_freshTwice {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TableLaws registry)
    (hsearch : SearchFacts registry) :
    MovesAt registry fun f => ∃ n s t, f = .goal (.premise (.freshTwice n s t)) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨n, s, t, rfl⟩ := hP
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  intro hm
  -- with eager substitution, no node takes a name under a pattern the definitions change
  have hun : ∀ n, ¬UnrestatedFresh registry l.ctx n := fun _ =>
    not_unrestatedFresh_of_eager S.criteria.eagerSubstitution
      (fun _ hc => sortMet_of_equationFailure (equationFailure_eq_none hff fun _ h => nomatch h)
        hc) hm ho.invariant.takersCover
  have hnormal : FreshTakenNormal registry l.ctx :=
    freshTakenNormal_of_normal S.model.frTakesAtom ho.invariant.nodesOfRegistry
      (ho.normal ht hsearch S.toAnyCriteriaScope)
  rcases freshTwice_takesOrGenerates (freshTakenRead_of_unrestated hun hnormal)
      (certificate_nodes hc) hff with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hasMove_of_freshTwice S.model.frFromFresh (freshTwice_classes hff) h₁ h₂ (hun n) hm
  · exact hasMove_of_freshGenerated (freshTwice_classes hff) h₁ h₂ hm

/-- **A formula the leaf has not opened has its opening**, on every carrier whose tables of
variants have their laws (`TableLaws`) and whose search supplies data that pass the shape tests
(`SearchFacts`): the leaf is in normal form (`OpenReachable.normal`), so the opening of a
conjunction, a disjunction or an existential of a time point over an atom at it progresses
(`FormulaMoves.acceptedMoves_ne_nil_of_unopened`); and the opening of another existential records
it as opened (`Constraint.solved`), which the leaf does not, and so progresses
(`acceptedMoves_ne_nil_of_unopened_msg`). -/
theorem movesAt_unopened {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (ht : TableLaws registry)
    (hsearch : SearchFacts registry) :
    MovesAt registry fun f => ∃ φ, f = .goal (.formula (.unopened φ)) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨φ, rfl⟩ := hP
  have hl := ho.reachable
  have hinv := ht.invariantOnReached
  have hnf := ho.normal ht hsearch S.toAnyCriteriaScope
  by_cases hφ : φ = .ff
  · subst hφ
    exact FormulaMoves.acceptedMoves_ne_nil_of_falsum hf
  · cases hp : opensWithProgress φ
    · exact acceptedMoves_ne_nil_of_unopened_msg
        (fun _ h => (h.invariant hinv S.toAnyCriteriaScope S.model.kuLogged).bindersOccur)
        (SearchNamesUnprimed.of_scope hinv hsearch S.toAnyCriteriaScope)
        hl hf hφ hp
    · exact FormulaMoves.acceptedMoves_ne_nil_of_unopened hl.bounds hnf hf hp

/-- **A pending ordering has a move**, on every carrier: the one the search proposes under the
pattern the checker reads as it means it (`hasMove_of_unordered`).  Where the search had no move,
eager substitution would have left every logged `KU` as the definitions resolve it
(`logged_resolved_of_eager`), since the leaf meets every sort condition (the condition on
equations and sorts, tested first), and then the search accepts the ordering. -/
theorem movesAt_unordered {registry : GRuleRegistry Sig} [RegistryCarrier registry] :
    MovesAt registry fun f => ∃ r, f = .normalForm (.unordered r) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨r, rfl⟩ := hP
  obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
  intro hm
  have hsorts := fun c hc => sortMet_of_equationFailure
    (equationFailure_eq_none hff fun _ h => nomatch h) (c := c) hc
  exact hasMove_of_unordered (fun _ _ hoj => logged_resolved_of_eager
      S.criteria.eagerSubstitution hsorts hm hoj) S.criteria.kuUnique
    (orderFailure_of_firstFailure hff) hm

/-- **A `KD` of a message variable has a move, or is closed**, on every carrier whose normal forms
invent no name (`GTheory.NamesKept`): where a move that records where the variable comes from is
pending, that move (`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`); where these moves are done,
the walk back from a step that carries the variable modulo the theory to its `KU` closes a cycle of
orderings (`VariableWalk.cyclicOrder_of_kdOfVariable`).  The walk reads of the model what its part
of the scope gives: the carrier's construction laws and rules that keep the metavariables of their
conclusions in subterms their premises keep (`FreshNames.Construction`, `argwiseGroundedB`), that
log every `KU` they conclude and conclude every `KU` they log, and transparent heads at which
normalization is argument-wise (`TransparentHead.okB`).  It reads nothing of the rules that read
`KD`, so Diffie–Hellman's deconstructions, which read the `KD` of a variable, are in. -/
theorem movesAt_kdOfVariable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hnames : registry.theory.NamesKept) :
    MovesAt registry fun f => ∃ t s, f = .normalForm (.kdOfVariable t s) := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨t, s, rfl⟩ := hP
  have hl := ho.reachable
  have hopen := ho.isOpen
  by_cases hp : provenanceMoves registry D l.ctx = []
  · -- the moves that record where the variable comes from are done: the walk back from its
    -- `KD` to its `KU` closes a cycle of orderings
    obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
    have htr : ∀ p ∈ D.transparent, registry.theory.argwise p.1 = true := by
      intro p hp'
      rw [S.criteria.transparent] at hp'
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hp'
      exact h.ok'.2.1
    have hcyc := VariableWalk.cyclicOrder_of_kdOfVariable hnames F.construction.laws
      ⟨F.construction.union, F.construction.gate, F.construction.argwiseGrounded⟩
      (GRuleRegistry.kuLogged_of_B S.model.kuLogged)
      (GRuleRegistry.kuConcluded_of_B S.model.kuConcluded) htr S.criteria.kuUnique
      S.criteria.unions ho.invariant (certificate_nodes hc) hff hp
    have h : leafCloses registry l.ctx = true := by rw [leafCloses_eq]; simp [hcyc]
    rw [leafCloses_eq_false hopen] at h
    cases h
  · -- a move that records where a variable comes from, where one is pending
    exact acceptedMoves_ne_nil_of_provenanceMoves_ne_nil S.model.premiseCasesFresh hl.bounds
      (leafCloses_eq_false hopen) hp

/-- **No open leaf fails only the trace check**, with the construction's facts: there the trace
read off the leaf fails only in the criteria (`OpenReachable.nonRedundantB_eq_false`), and it meets
them (`OpenReachable.nonRedundantB_of_trace`). -/
theorem movesAt_trace_of_termFacts {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (T : TermFacts registry) :
    MovesAt registry fun f => ∃ why, f = .trace why := by
  intro D lemmas ctx₀ heads R F S l ho f hP hf
  obtain ⟨why, rfl⟩ := hP
  exfalso
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  obtain ⟨he, -, -, -, -, -, -, -, -, -⟩ := conditions_of_firstFailure_trace hff
  have hnr := (ho.nonRedundantB_eq_false T.generic T.namesKept T.constructionLaws T.splitArgwise
    S.toAnyCriteriaScope hc hff
    (ho.invariant.sidesRecorded.sidesRecorded he T.constructorsNormal ho.invariant.shape)).2.2.2
  rw [ho.nonRedundantB_of_trace T S hc hff] at hnr
  cases hnr

/-- **No leaf that fails only the trace check and has no move has a collapsed premise**
(`CoerceCollapsed`), over every carrier whose tables have their laws, whose search supplies data
that pass the shape tests, that is generic and whose normal forms invent no name, on a model and
a seed of the scope.  The leaf is in normal form (`OpenReachable.normal`), as the checker writes
every node; it meets its sort conditions, the condition on equations testing them
(`sortMet_of_equationFailure`); so, where the search substitutes definitions and has no move,
the definitions leave the pattern of every parameter of its nodes alone
(`param_resolved_of_eager`), a `coerce` premise that is an application among them.  The forbidden
pattern of pairing then reads each `coerce` premise with its value's head
(`SolvedForm.SolvedLaid.not_collapsed`), and it does not close the leaf.  This is the leaf-local
proof that a premise is in normal form: the search reads no premise in normal form that the
checker does not already write so. -/
theorem not_coerceCollapsed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (ht : TableLaws registry) (hsearch : SearchFacts registry)
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (S : Scope registry D ctx₀ heads R F) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = []) {cert : Certificate Sig}
    (hc : certificate registry l = .ok cert) {why : String}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.trace why)) :
    ¬ CoerceCollapsed registry D l.ctx := by
  have hinv := ho.invariant
  obtain ⟨he, -, -, -, -, -, -, -, -, -⟩ := conditions_of_firstFailure_trace hff
  have hsides : SidesRecorded registry.theory l.ctx :=
    sidesRecorded_of_eager S.criteria.eagerSubstitution hK F.construction.laws
      hinv.sidesRecorded hinv.takersCover (ho.normal ht hsearch S.toAnyCriteriaScope) hinv.shape
      he hm
  have hpat : patternCloses D l.ctx = false := by
    have := ho.isOpen
    unfold searchCloses at this
    simp only [Bool.or_eq_false_iff] at this
    exact this.1.2
  refine (ho.solvedLaid_of_trace hgen hK F.construction.laws S.criteria.splitArgwise
    S.toAnyCriteriaScope hc hff hsides).not_collapsed hgen hK F.construction.laws
    (openNamesFaithful_of_unprimedNamesB S.model.names hinv.shape.unprimedNamesB)
    (ho.normal ht hsearch S.toAnyCriteriaScope) ?_ S.criteria.transparent
    S.criteria.illegalCoerce hpat
  -- an application premise of a `coerce` is the pattern of the rule's parameter
  intro s n f qs hn hR hl
  have hσ : n.σ GTermPattern.x_id = .func f qs := by
    have : n.premise? 0 = some (.KD (n.σ GTermPattern.x_id)) := by
      simp [Checker.Node.premise?, hR, AttackerRules.coerce, GFact.subst]
    rw [hl] at this
    simpa using this.symm
  have hres := param_resolved_of_eager (memo := l.memo) (next := l.next)
    S.criteria.eagerSubstitution (fun c hc => sortMet_of_equationFailure he hc) hm hn
    (hinv.takersCover s n hn) (m := GTermPattern.x_id) (by simp [hR, AttackerRules.coerce])
  rw [hσ] at hres
  simpa [View.res, View.of_defs] using hres

/-- **A leaf that fails only the trace check is a residual case, or has a move**
(`TraceResidual`), over every carrier whose tables have their laws (`TableLaws`), whose search
supplies data that pass the shape tests (`SearchFacts`), that is generic and whose normal forms
invent no name, on a model and a seed of the scope.  Where the search has no move, the leaf's
nodes' side conditions are recorded (`sidesRecorded_of_eager`), so the trace read off the leaf
replays and generates each fresh name once, and fails only the criteria
(`OpenReachable.nonRedundantB_eq_false`, with the scope's construction laws and its criteria
argument-wise at the heads they split, `CriteriaScope.splitArgwise`).  With the construction's
facts it meets the criteria (`OpenReachable.nonRedundantB_of_trace`); so the carrier lacks them.
The case is the criterion the trace fails: deconstruction before construction at a fresh name,
since over the carrier's own laws the criterion holds wherever it holds at fresh names
(`SolvedForm.SolvedLaid.deconstructionFirst_of_names`), at a leaf in normal form
(`OpenReachable.normal`) whose logged `KU` are their own resolutions (`logged_resolved_of_eager`);
and at a fresh name, by a construction that may collapse to the name, since on the scope's
registries every other step that concludes its `KU` after its `KD` is a `coerce`
(`Witness.nameCoercedPairB_of_collapse`, from `ModelScope.bound`).
Pairing does not fail: over the carrier's own laws it fails only at a collapsed premise
(`SolvedForm.SolvedLaid.noTransparentCoerce_or_collapsed`), which no such leaf has
(`not_coerceCollapsed`).  Nor do the `KD` merge and fresh names, over the carrier's own laws
(`OpenReachable.kdMerged_of_trace`, `OpenReachable.kdFreshNamed_of_trace`). -/
theorem trace_residual {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (ht : TableLaws registry) (hsearch : SearchFacts registry)
    (hgen : Normalization.Generic registry.theory.normTerm) (hK : registry.theory.NamesKept)
    (S : Scope registry D ctx₀ heads R F) {l : OpenLeaf Sig}
    (ho : OpenReachable registry D ctx₀ l) {why : String}
    (hf : leafFailure registry D lemmas l = .ok (some (.trace why))) :
    HasMove registry D l ∨ TraceResidual registry D l := by
  by_cases hmv : HasMove registry D l
  · exact .inl hmv
  refine .inr ?_
  have hm : acceptedMoves registry D l.ctx l.memo l.next = [] := by
    simpa [HasMove] using hmv
  obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
  have hinv := ho.invariant
  obtain ⟨he, -, -, -, -, hexpl, -, hmerge, hord, hg⟩ := conditions_of_firstFailure_trace hff
  have hsides : SidesRecorded registry.theory l.ctx :=
    sidesRecorded_of_eager S.criteria.eagerSubstitution hK F.construction.laws
      hinv.sidesRecorded hinv.takersCover (ho.normal ht hsearch S.toAnyCriteriaScope) hinv.shape
      he hm
  -- the replay and the fresh names pass: the trace check fails in the criteria
  obtain ⟨hrep, hfr, hku, hnr⟩ := ho.nonRedundantB_eq_false hgen hK F.construction.laws
    S.criteria.splitArgwise S.toAnyCriteriaScope hc hff hsides
  by_cases hT : TermFacts registry
  · rw [ho.nonRedundantB_of_trace hT S hc hff] at hnr
    cases hnr
  -- the criterion the trace fails
  by_cases hpair : (views registry (laidTrace registry l.ctx cert)).all
      (noTransparentCoerceB D.transparent) = true
  swap
  · -- pairing fails only at a collapsed premise, which no leaf without a move has
    have hpat : patternCloses D l.ctx = false := by
      have := ho.isOpen
      unfold searchCloses at this
      simp only [Bool.or_eq_false_iff] at this
      exact this.1.2
    exact absurd ((ho.solvedLaid_of_trace hgen hK F.construction.laws S.criteria.splitArgwise
      S.toAnyCriteriaScope hc hff hsides).noTransparentCoerce_or_collapsed hK F.construction.laws
      (openNamesFaithful_of_unprimedNamesB S.model.names hinv.shape.unprimedNamesB)
      hinv.actionsUnified (mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge)
      S.criteria.transparent S.criteria.illegalCoerce hpat |>.resolve_left hpair)
      (not_coerceCollapsed ht hsearch hgen hK S ho hm hc hff)
  -- the `KD` merge and fresh names hold over the carrier's own laws
  have hkd := ho.kdMerged_of_trace hgen hK F.construction.laws S.criteria.splitArgwise
    S.toAnyCriteriaScope hc hff hsides
  have hfn := ho.kdFreshNamed_of_trace hgen hK F.construction.laws S.criteria.splitArgwise
    S.toAnyCriteriaScope R.deduction hc hff hsides
  -- deconstruction before construction fails, and so it does at a fresh name
  simp only [nonRedundantB, hpair, hku, hkd, hfn, S.criteria.kdBeforeKu, Bool.true_and,
    Bool.or_true, Bool.and_true, Bool.not_true, Bool.false_or] at hnr
  refine .deconstructionFirst cert hc hrep hfr hku S.criteria.kdBeforeKu ?_ hT
  cases hcol : pairwiseOrderedB (nameCollapsePairB registry.theory.argwiseAt)
      (views registry (laidTrace registry l.ctx cert))
  · rfl
  -- at a fresh name, every step that concludes its `KU` after its `KD` is a `coerce`, or a
  -- construction that may collapse to the name
  obtain ⟨_, _, _, hsplit⟩ := R.deduction.split
  have hnames := nameCoercedPairB_of_collapse hsplit
    (NamesFromPremises.of_namesKept (union := none) (fun _ h => by simp at h) S.model.bound hK
      F.construction.laws F.construction.grounded.constructorOnly F.construction.reachable)
    (GRuleRegistry.frFromFresh_of_B S.model.frFromFresh) hrep hfr hcol
  rw [(ho.solvedLaid_of_trace hgen hK F.construction.laws S.criteria.splitArgwise
      S.toAnyCriteriaScope hc hff hsides).deconstructionFirst_of_names hgen hK F.construction.laws
    (openNamesFaithful_of_unprimedNamesB S.model.names hinv.shape.unprimedNamesB)
    hinv.actionsUnified (mergePairs_nil_of_mergeFailure S.builtin.kuUnique hmerge)
    (kdMergePairs_nil S.builtin.kdUnique (mergeMoves_nil_of_mergeFailure hmerge))
    hinv.edgesUnified (fun _ _ _ _ hcc => chainUnfolded_of_openGoals hg hcc) hexpl
    (GRuleRegistry.kuLogged_of_B S.model.kuLogged) S.model.actionsAlone
    (ho.normal ht hsearch S.toAnyCriteriaScope)
    (fun _ _ hobs => logged_resolved_of_eager S.criteria.eagerSubstitution
      (fun _ hc' => sortMet_of_equationFailure he hc') hm hobs)
    S.criteria.kdBeforeKu (kdBeforeKuMoves_nil_of_orderFailure S.criteria.kdBeforeKu hord) hfn
    hnames] at hnr
  cases hnr

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {sorted : List TermMetaId}

/-- **Progress.**  At a leaf the search reaches from `ctx₀` and leaves open, that fails the
solved check, `acceptedMoves` offers a move, which the search takes: the search is never stuck
there.  So a leaf the search fails with is out of fuel, or solved, and then gives an attack
(`SearchReachable.attack_of_solved`, `synthPlanE_never_stuck`).

The proof is the case analysis of the leaf's failure (`SolvedForm.Failure`), group by group, at a
leaf at which the invariant holds (`OpenReachable`, from the scope): no open leaf has a reducible instance of a
normal-form condition (`leafFailure_ne_reducible`); an undecided negated ordering has a move
(`acceptedMoves_ne_nil_of_notBefore`), and so have an action at a slot without a step, by the
rules or by a graph source (`acceptedMoves_ne_nil_of_actionWithoutStep`), a pending eager
split (`hasMove_of_unsplit`), a pending merge (`hasMove_of_unmerged`), and a pending
ordering (`hasMove_of_unordered`); a `KD` of a message variable where a move that records where
the variable comes from is pending has that move (`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`),
and one where these moves are done is closed: the walk back from a step that carries the variable
to its `KU` closes a cycle of orderings (`VariableWalk.cyclicOrder_of_kdOfVariable`);
a sort condition the leaf does not meet is
closed (`leafCloses_of_sort`), or the leaf has a move, or the condition is a residual case, at
which the certificate's gap `CarrierGaps.sort` states the move (`sort_residual`); and a fresh name
nodes of two classes take
has a move, where every node takes it as it stands (`hasMove_of_freshTwice`), as it does where
the search substitutes definitions, as the scope asks (`not_unrestatedFresh_of_eager`, with the
invariant's `Invariant.takersCover`); and an equation the leaf does not satisfy has one, or is
closed (`not_equation_of_noMove`), every equation that fails being
between sides the definitions leave alone where the search substitutes them, as the scope asks
(`resolved_of_eager`), and two applications of one head having one arity in a well-formed leaf
(`Invariant.shape`); and an
action observed at a step that no instance logs has its origin, which the search's last tier
proposes at a slot with a node, and for a `KU` or a `K` at a slot without a rule, the criteria
merging two loggings of one `KU`, as the scope's do (`hasMove_of_foreignAction`); and two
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
`equated` (`SolvedForm.leafFailure_ne_disequation`), and a negated action that its class's step
logs or its class observes (`SolvedForm.openContra_of_negatedLogged`), are closed: the check
reads no other negated action as a failure, a class with neither a node nor an observed action
getting a dummy `fr` of a name of its own (`SolvedForm.dummyStep`).  Two edges that
edge uniqueness makes one have the eager `edgeUnique` (`acceptedMoves_ne_nil_of_sharedEdge`, in
`EdgeMoves.lean`).  Others in
`AttackerMoves.lean`: an open chain has a move
(`AttackerMoves.acceptedMoves_ne_nil_of_openChainAt`), because the first nodes at its slots carry
`KD` at its positions (`chainAtKD_of_leafCloses`, from the invariant's `ChainsAtKD`), and the
search does not read it as waiting (`chainWaitsAt?_eq_none`: a chain that starts at a message
variable is no open chain, but a `KD` of a message variable, where the criteria order
deconstruction before construction, as the scope's do); that gap is removed.  A premise position
no edge ends at has a move, which the search's last tier proposes for every such goal of the
reader, whatever the path's bookkeeping says: its solution
(`AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt`).  A `KD` or a `KU`
nothing explains has a move, which the search's last tier proposes for every such goal of the
reader (`acceptedMoves_ne_nil_of_unexplainedKD`, `…_of_unexplained`, in `ProgressMoves.lean`): nothing
else is reported unexplained (`AttackerMoves.unexplained_KU_or_KD`), the leaf places every `KD`
reported in a state (`kdPlaced_of_leafFailure`) and every `KU` reported in a state or logged at a
slot without a rule (`kuPlaced_of_leafFailure`); those two gaps are removed.  No bound of
the search withholds a move: past each bound, the search
takes the move in its last tier (`AttackerMoves.acceptedMoves_ne_nil_of_backstop`, and for an
instance past `reuseChainBound`,
`AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance`).
No leaf fails only the trace check: there the trace read off the leaf fails only in the criteria
(`OpenReachable.nonRedundantB_eq_false`), and it meets them (`OpenReachable.nonRedundantB_of_trace`).
The scope (`S`) is read for the invariant and by the proofs of the cases. -/
theorem SearchReachable.move_of_unsolved {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Search.Scope registry D ctx₀ heads R F)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l)
    (hopen : searchCloses registry D l.next l.ctx = false) {f : SolvedForm.Failure Sig}
    (hf : leafFailure registry D lemmas l = .ok (some f)) : HasMove registry D l := by
  have ho := OpenReachable.of_search C.invariant C.solvedOnReached C.search
    S.toAnyCriteriaScope hl hopen
  -- a leaf the leaf test closes is not open
  have closed : leafCloses registry l.ctx = true → HasMove registry D l := fun h => by
    rw [leafCloses_eq_false hopen] at h
    cases h
  cases f with
  | equations f =>
      cases f with
      | equation a b =>
          exact (equation_residual C.tables C.search C.names C.heads S ho hf).elim id
            fun h => C.equation S ho h hf
      | disequation a b =>
          exact absurd hf (leafFailure_ne_disequation (leafCloses_eq_false hopen) a b)
      | sort c =>
          exact (sort_residual C.tables C.search C.names S ho hf).elim id fun h => C.sort S ho h hf
      | reducible p =>
          exact (reducible_residual C.tables C.search C.names C.heads C.tabled S ho hf).elim id
            fun h => C.reducible S ho h hf
  | graph f =>
      cases f with
      | twoRules R R' s t =>
          obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_twoRules (leafCloses_eq_false hopen) (certificate_nodes hc) hff
      | twoInstances R s t =>
          exact acceptedMoves_ne_nil_of_twoInstances (leafCloses_eq_false hopen) hf
      | notBefore i j =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          obtain ⟨hφ, hcls, hji, hij⟩ := notBefore_of_firstFailure hff
          exact acceptedMoves_ne_nil_of_notBefore hφ hcls hji hij
  | goal f =>
      cases f with
      | premise f =>
          cases f with
          | unsupplied F s k =>
              -- a premise position without an edge: its solution adds one
              exact AttackerMoves.acceptedMoves_ne_nil_of_unsuppliedAt hl.bounds
                (leafCloses_eq_false hopen) hf S.model.premiseCasesFresh
          | sharedEdge e₁ e₂ =>
              -- two edges that edge uniqueness makes one: `edgeUnique`
              exact acceptedMoves_ne_nil_of_sharedEdge hf
          | freshTwice n s t =>
              exact movesAt_freshTwice C.tables C.search S ho ⟨n, s, t, rfl⟩ hf
      | action f =>
          cases f with
          | foreignAction A s =>
              -- the criteria merge two loggings of one `KU`: the search's last tier proposes
              -- the action's origin
              obtain ⟨cert, hc, hff⟩ := firstFailure_of_leafFailure hf
              exact hasMove_of_foreignAction S.model.recordsGoalStep
                (certificate_nodes hc) S.criteria.kuUnique hff
          | actionWithoutStep A s =>
              obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
              obtain ⟨hobs, hku, hstep⟩ := actionWithoutStep_of_firstFailure hff
              exact acceptedMoves_ne_nil_of_actionWithoutStep hobs hku
                (node_not_mem_of_stepAt hstep) S.model.recordsGoalStep
          | negatedLogged A s =>
              -- the class's step logs it, or the class observes it: `openContra` closes it
              exact closed (leafCloses_of_openContra (openContra_of_negatedLogged
                ho.invariant.actionsUnified hf))
      | attacker f =>
          cases f with
          | unexplained F s =>
              cases F with
              | KD t =>
                  exact acceptedMoves_ne_nil_of_unexplainedKD hl.bounds (leafCloses_eq_false hopen)
                    hf (kdPlaced_of_leafFailure hf)
                    S.model.premiseCasesFresh
              | KU t =>
                  exact acceptedMoves_ne_nil_of_unexplained hl.bounds (leafCloses_eq_false hopen)
                    S.model.recordsGoalStep S.model.premiseCasesFresh hf
                    (kuPlaced_of_leafFailure hf)
              | _ =>
                  rcases AttackerMoves.unexplained_KU_or_KD hf with ⟨_, h⟩ | ⟨_, h⟩ <;>
                    cases h
          | openChainAt s k t i =>
              obtain ⟨cert, he⟩ := AttackerMoves.explainedFailure_of_leafFailure hf
              have hc := (AttackerMoves.chain_of_explainedFailure he).1
              exact AttackerMoves.acceptedMoves_ne_nil_of_openChainAt hf
                (chainWaitsAt?_eq_none S.criteria.kdBeforeKu hf)
                (chainAtKD_of_leafCloses (leafCloses_eq_false hopen) ho.invariant.chainsAtKD hc)
                S.model.premiseCasesFresh hl.bounds
      | formula f =>
          cases f with
          | unopened φ => exact movesAt_unopened C.tables C.search S ho ⟨φ, rfl⟩ hf
          | uninstantiated r =>
              cases hs : saturationStep? registry l.ctx l.memo l.next with
              | some r' => exact FormulaMoves.acceptedMoves_ne_nil_of_saturation hs
              | none =>
                  -- past `reuseChainBound`, the search's last tier
                  cases hs' : saturationStep? registry l.ctx l.memo l.next (chainBound := false) with
                  | some r' => exact AttackerMoves.acceptedMoves_ne_nil_of_backstopInstance hs'
                  | none =>
                      -- the check's instance is one the search's last tier finds
                      have h := FormulaMoves.saturationMove?_isSome_of_uninstantiated hf
                      rw [FormulaMoves.saturationMove?_eq_none_of_saturationStep? hs'] at h
                      cases h
          | unrecordedGuard φ =>
              exact absurd hf (leafFailure_ne_unrecordedGuard ho.invariant.guardedUniversals φ)
  | normalForm f =>
      cases f with
      | unsplit r =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_unsplit hl.bounds S.criteria.unions S.criteria.kuUnique
            (pairingFailure_of_firstFailure hff)
      | unmerged r =>
          obtain ⟨cert, -, hff⟩ := firstFailure_of_leafFailure hf
          exact hasMove_of_unmerged S.criteria.kuUnique rfl
            (mergeFailure_of_firstFailure hff)
      | unordered r => exact movesAt_unordered S ho ⟨r, rfl⟩ hf
      | kdOfVariable t s => exact movesAt_kdOfVariable C.names S ho ⟨t, s, rfl⟩ hf
  | trace why =>
      exact (trace_residual C.tables C.search C.generic C.names S ho hf).elim id
        fun h => C.trace S ho h hf

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {sorted : List TermMetaId}

/-! ## Where the search ends -/

/-- **An attack from the leaf**: the construction builds a trace and its realization from it
(`SolvedForm.build`, `buildRealized`), the trace passes the witness check against `φ`'s negation
and the checks of the criteria's data, the conjunction the kernel evaluates before `certify`
reports an attack, and it is a valid trace that realizes the leaf, which the built-in criteria keep where
its theory has no symbols (`NoTheorySymbols`). -/
def AttackAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (φ : TraceFormula Sig) (heads : List (TransparentHead registry))
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) (l : OpenLeaf Sig) :
    Prop :=
  ∃ w rz, build registry l = .ok w ∧ buildRealized registry l = .ok (w, rz) ∧
    (check registry φ.neg w && nonRedundantB registry D w) = true ∧
    ∃ dt, registry.ValidTrace dt ∧
      (NoTheorySymbols R →
        (Builtin.criteria registry heads R F).NonRedundant dt) ∧
      CtxRealized registry dt l.ctx

/-- **An attack from the leaf, its last position aside**: as `AttackAt`, but the trace realizes
the leaf without its last position (`Ctx.withoutLast`), which only the step case of an induction
has, and which the trace read off the leaf need not end at.  On a leaf without one it is
`AttackAt` (`AttackAtButLast.attackAt`). -/
def AttackAtButLast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (φ : TraceFormula Sig) (heads : List (TransparentHead registry))
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) (l : OpenLeaf Sig) :
    Prop :=
  ∃ w rz, build registry l = .ok w ∧ buildRealized registry l = .ok (w, rz) ∧
    (check registry φ.neg w && nonRedundantB registry D w) = true ∧
    ∃ dt, registry.ValidTrace dt ∧
      (NoTheorySymbols R →
        (Builtin.criteria registry heads R F).NonRedundant dt) ∧
      CtxRealized registry dt l.ctx.withoutLast

/-- **A context without a last position is itself without its last positions.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Ctx.withoutLast_eq_self {ctx : Ctx Sig}
    (h : ∀ s, Constraint.last s ∉ ctx) : ctx.withoutLast = ctx :=
  List.filter_eq_self.mpr fun c hc => by
    cases c with
    | last s => exact absurd hc (h s)
    | _ => rfl

/-- **On a leaf without a last position, an attack its last position aside is an attack.** -/
theorem AttackAtButLast.attackAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {φ : TraceFormula Sig} {heads : List (TransparentHead registry)}
    {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction} {l : OpenLeaf Sig}
    (h : AttackAtButLast registry D φ heads R F l)
    (hl : ∀ s, Constraint.last s ∉ l.ctx) : AttackAt registry D φ heads R F l := by
  obtain ⟨w, rz, hb, hbr, hc, dt, hv, hn, hr⟩ := h
  exact ⟨w, rz, hb, hbr, hc, dt, hv, hn, Ctx.withoutLast_eq_self hl ▸ hr⟩

/-- **A leaf the search stops at for want of a move gives an attack.**  On a model and a seed of
the scope, with any fuel, every leaf the search from the seed `ctx₀` of the negation of the lemma
`φ` (`synthPlanE`) fails with, and that it did not stop at for want of fuel (`fuelOut` is false),
gives an attack, its last position aside (`AttackAtButLast`; an attack, `AttackAt`, on a leaf
without one, `AttackAtButLast.attackAt`).

Proved from the leaves the search fails with, which are leaves of its model at which it has no
move, where `fuelOut` is false, or a move that costs fuel, where it is true
(`synthPlanE_leaves`), and the two statements on its model: a leaf without a move is solved
(`SearchReachable.move_of_unsolved`), and a solved leaf yields an attack
(`SearchReachable.attack_of_solved`).  No bound of the search withholds a move: past each bound,
the search defers the move to a later tier. -/
theorem synthPlanE_stuck_attack {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    {fuel : Nat} {ls : List (OpenLeaf Sig)} (h : synthPlanE registry D fuel ctx₀ = .error ls)
    {l : OpenLeaf Sig} (hl : l ∈ ls) (hf : l.fuelOut = false) :
    AttackAtButLast registry D φ heads R F l := by
  obtain ⟨hreach, ⟨hstuck, -⟩ | ⟨-, hout⟩⟩ := (synthPlanE_leaves h).2 l hl
  · obtain ⟨hopen, hnone⟩ := searchStep_eq_stuck hstuck
    cases hfl : leafFailure registry D lemmas l.reset with
    | error e => simp [leafFailure, certificate, Except.map] at hfl
    | ok f =>
        cases f with
        | some f =>
            exact absurd hnone
              (hreach.move_of_unsolved C S hopen hfl)
        | none =>
            exact hreach.attack_of_solved C S hlem eval hopen hfl
  · rw [hf] at hout
    cases hout

/-- **A leaf the search from a seed without a last position stops at for want of a move gives an
attack** (`AttackAt`), where the cases of the data's graph sources have no last position either:
the leaf has none (`CarrierCertificate.noLast`, `Reached.noLast`), so the attack its last
position aside
(`synthPlanE_stuck_attack`) is one (`AttackAtButLast.attackAt`).  The seed `certify` searches
from for a lemma has none (`Seed.isLast_of_mem_seedOf`); only the step case of an induction has
one. -/
theorem synthPlanE_stuck_attackAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    (h₀ : NoLast ctx₀) (hsrc : ∀ g ∈ D.graphSources, g.CasesNoLast)
    {fuel : Nat} {ls : List (OpenLeaf Sig)} (h : synthPlanE registry D fuel ctx₀ = .error ls)
    {l : OpenLeaf Sig} (hl : l ∈ ls) (hf : l.fuelOut = false) :
    AttackAt registry D φ heads R F l := by
  obtain ⟨hreach, -⟩ := (synthPlanE_leaves h).2 l hl
  have hr := hreach.reached (SearchNamesUnprimed.of_scope C.invariant C.search S.toAnyCriteriaScope)
  exact (synthPlanE_stuck_attack C S hlem eval h hl hf).attackAt (C.noLast _ hsrc h₀ hr)

/-- **The search `certify` runs is never stuck.**  On a model and a seed of the scope, with any
fuel, the search from the seed `ctx₀` of the negation of the lemma `φ` (`synthPlanE`) finds a
plan, which the kernel checks; or it fails, at a leaf at least, and at every leaf it fails with
it has a move that costs fuel (`OutOfFuel`: it stopped there for want of fuel), or the leaf
gives an attack, its last position aside (`AttackAtButLast`; `AttackAt` on a leaf without one).
Never at a leaf with no move that gives none.

Proved from the leaves the search fails with, which are leaves of its model at which it has no
move or a move that costs fuel (`synthPlanE_leaves`), and a leaf without a move gives an attack
(`synthPlanE_stuck_attack`). -/
theorem synthPlanE_never_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    (fuel : Nat) :
    (∃ p, synthPlanE registry D fuel ctx₀ = .ok p) ∨
      ∃ ls, synthPlanE registry D fuel ctx₀ = .error ls ∧ ls ≠ [] ∧
        ∀ l ∈ ls, OutOfFuel registry D l ∨ AttackAtButLast registry D φ heads R F l := by
  cases h : synthPlanE registry D fuel ctx₀ with
  | ok p => exact .inl ⟨p, rfl⟩
  | error ls =>
      obtain ⟨hne, hleaves⟩ := synthPlanE_leaves h
      refine .inr ⟨ls, rfl, hne, fun l hl => ?_⟩
      cases hf : l.fuelOut with
      | false => exact .inr (synthPlanE_stuck_attack C S hlem eval h hl hf)
      | true =>
          obtain ⟨-, ⟨-, hout⟩ | ⟨hfuel, -⟩⟩ := hleaves l hl
          · rw [hf] at hout
            cases hout
          · exact .inl hfuel

/-! ## What `certify` takes from the search -/

/-- **The leaves the plan hands to Lean's context name the registry's rules**, on a model and a
seed of the scope: they are contexts the checker reaches (`synthPlanE_leaves_reached`), whose
nodes are of the registry's rules (`Invariant.nodesOfRegistry`). -/
theorem synthPlanE_leaves_ruleIn {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig} {heads : List (TransparentHead registry)}
    {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F) {p : Plan Sig} {lp : LeafPlan Sig}
    {acc : LeafAcc Sig} (h : synthPlanE registry D fuel ctx₀ = .ok p)
    (hlp : leafPlanOf registry D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc)) :
    ∀ x ∈ acc.leanLeaves, ∀ c ∈ x.1, c.RuleIn registry := by
  intro x hx c hc
  have hi := (synthPlanE_leaves_reached
    (SearchNamesUnprimed.of_scope C.invariant C.search S.toAnyCriteriaScope)
    h hlp x hx).invariant C.invariant S.toAnyCriteriaScope S.model.kuLogged
  cases c with
  | node s n => exact hi.nodesOfRegistry s n hc
  | _ => trivial

/-- **The plan `certify`'s search finds reaches the tactic**, on a model and a seed of the scope:
`leafPlanOf` converts it (`synthPlanE_leafPlanOf`), and it and its leaves in Lean's context encode
(`leafPlanData_ok_of_tables`): the registry's tables have every symbol (`ModelScope.tables`), and
the leaves name the registry's rules (`synthPlanE_leaves_ruleIn`). -/
theorem synthPlanE_leafPlanData {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {fuel : Nat} {ctx₀ : Ctx Sig} {heads : List (TransparentHead registry)}
    {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F) {p : Plan Sig}
    (h : synthPlanE registry D fuel ctx₀ = .ok p) :
    ∃ d, leafPlanData registry D ctx₀ p = .ok d := by
  obtain ⟨lp, acc, hlp⟩ :=
    synthPlanE_leafPlanOf (SearchNamesUnprimed.of_scope C.invariant C.search S.toAnyCriteriaScope)
      h
  exact leafPlanData_ok_of_tables S.model.tables hlp (synthPlanE_leaves_ruleIn C S h hlp)

/-- **The first leaf `certify`'s search stops at for want of a move gives the attack `certify`
reports.**  On a model and a seed of the scope, with any fuel, where the search from the seed
`ctx₀` of the negation of the lemma `φ` fails, the trace of the first leaf it stopped at for want
of a move, not of fuel, is accepted: the Boolean the kernel evaluates before it reports an
attack (`Wanted.accepts`: the witness check against `φ`'s negation, and the built-in criteria
where `builtinCriteria`) is true on it, and `certifyData` returns it, encoded.  The search
`certify` runs stops at the first leaf with no move whose trace is accepted, and so at this one:
it does not explore the branches after it.

Proved from the attack such a leaf gives (`synthPlanE_stuck_attack`) and from what `certifyData`
takes of that leaf (`certifyData_trace`). -/
theorem certifyData_first_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    {fuel : Nat}
    (seeded : List (ReusableLemma registry)) (raise : String) (builtinCriteria : Bool)
    (noun : String) (probablyFalse : List String) {ls : List (OpenLeaf Sig)} {l : OpenLeaf Sig}
    (h : synthPlanE registry D fuel ctx₀ = .error ls) (hl : ls.find? (!·.fuelOut) = some l) :
    ∃ w d, leafTrace registry D ⟨φ.neg, builtinCriteria, noun⟩ l = .ok w ∧
      encodeWitness w = some d ∧
      certifyData registry D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
        probablyFalse = .trace d (String.intercalate "\n" (renderTrace registry w)) := by
  obtain ⟨w, rz, hb, -, hck, -⟩ := synthPlanE_stuck_attack C S hlem eval h
    (List.mem_of_find?_eq_some hl) (by simpa using List.find?_some hl)
  have ha : Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true := by
    simp only [Bool.and_eq_true] at hck
    cases builtinCriteria <;> simp [Wanted.accepts, hck.1, hck.2]
  obtain ⟨d, hd, ht⟩ := certifyData_trace (lemmas := seeded) (raise := raise)
    (probablyFalse := probablyFalse) h hl hb ha
  exact ⟨w, d, leafTrace_eq_ok.mpr ⟨hb, ha⟩, hd, ht⟩

/-- **`certify` is never stuck.**  On a model and a seed of the scope, with any fuel, what the search
answers `certify` when asked for an attack on the lemma `φ` (`certifyData`, with a trace of `φ`'s
negation wanted, that the built-in criteria keep where `builtinCriteria`) is

* a plan, `leafPlanData`'s of the plan the search found, with an explicit leaf for every case and
  every leaf hinted to the reflected closer of the test that judged it closed, which the tactic
  hands the kernel's plan checker; the data encode the plan `leafPlanOf` converts and no leaf in
  Lean's context, and the plan checker accepts that plan with no obligation
  (`checkLeafPlan_leafPlanOf`, `leafPlanOf_leanLeaves_nil`), so that the checker's soundness
  theorem refutes the seed over the traces the criteria keep, with nothing proved in Lean's
  context (`certifyData_plan_refutes`, for the data of criteria with certified sources);
* or a trace, encoded, the trace of the first leaf the search stopped at for want of a move
  (`certifyData_first_stuck`), on which the Boolean the kernel evaluates before the tactic reports
  it is true (`Wanted.accepts`: the witness check against `φ`'s negation, and the built-in criteria
  where `builtinCriteria`), so that the lemma is false: over every trace
  (`Witness.not_holds_of_check`), over the traces the built-in criteria keep where
  `builtinCriteria` (`Witness.not_holdsNonRedundant_of_check`, the strong form), and over the
  traces any criteria keep where its formula is bridgeable
  (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`, the general form, which the tactic
  takes over criteria `Witness.nonRedundantB` does not decide);
* or a failure, and then only where the search failed at leaves, one at least, at every one of
  which it stopped for want of fuel (`OutOfFuel`).

Proved from the search's statement (`synthPlanE_never_stuck`), and from what
`certifyData` is proved to take of the search: its plan, converted and encoded
(`synthPlanE_leafPlanData`) into a plan the checker accepts (`leafPlanData_accepted`) with no
leaf in Lean's context, since every test of the search is a reflected closer
(`leafPlanOf_leanLeaves_nil`), and the trace of the first leaf it stopped at for want of a move
(`certifyData_first_stuck`).

**Nothing is assumed of `omega` or `grind`**: the plan leaves them nothing to close.  Outside the
statement are the tactic's rebuilding of the data as the terms the kernel checks, and the
resources the search and the kernel take (`LIMITATIONS.md` §6.1): a wrong term is one the kernel
refuses, never a theorem. -/
theorem certifyData_never_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    (fuel : Nat)
    (seeded : List (ReusableLemma registry)) (raise : String) (builtinCriteria : Bool)
    (noun : String) (probablyFalse : List String) :
    (∃ p d lp acc, synthPlanE registry D fuel ctx₀ = .ok p ∧
        leafPlanData registry D ctx₀ p = .ok d ∧
        certifyData registry D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .plan d ∧
        leafPlanOf registry D false {} (Supply.ofCtx ctx₀) ctx₀ p = some (lp, acc) ∧
        encodeLeafPlan registry lp = some d.plan ∧ d.leaves = [] ∧
        checkLeafPlan registry D ctx₀ lp = some []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .trace d text) ∨
      (∃ ls msg, synthPlanE registry D fuel ctx₀ = .error ls ∧ ls ≠ [] ∧
        (∀ l ∈ ls, OutOfFuel registry D l) ∧
        certifyData registry D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .failure msg) := by
  cases hc : certifyData registry D seeded fuel ctx₀ raise
      (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse with
  | plan d =>
      obtain ⟨p, hp, hd⟩ := certifyData_plan hc
      obtain ⟨lp, acc, hlp, henc, hleaves, hchk⟩ := leafPlanData_accepted hd
      rw [leafPlanOf_leanLeaves_nil hlp] at hleaves hchk
      exact .inl ⟨p, d, lp, acc, hp, hd, rfl, hlp, henc,
        (Option.some.inj hleaves).symm, hchk⟩
  | trace d text =>
      obtain ⟨w, hw, ha⟩ := certifyData_trace_accepts hc
      exact .inr (.inl ⟨w, d, text, hw, ha, rfl⟩)
  | failure msg =>
      refine .inr (.inr ?_)
      cases hs : synthPlanE registry D fuel ctx₀ with
      | ok p =>
          -- a plan the search finds is converted and encoded: the answer is a plan
          obtain ⟨d, hd⟩ := synthPlanE_leafPlanData C S hs
          rw [certifyData_of_plan hs hd] at hc
          cases hc
      | error ls =>
          obtain ⟨hne, hleaves⟩ := synthPlanE_leaves hs
          refine ⟨ls, msg, rfl, hne, fun l hl => ?_, rfl⟩
          cases hf : l.fuelOut with
          | true =>
              obtain ⟨-, ⟨-, hout⟩ | ⟨hfuel, -⟩⟩ := hleaves l hl
              · rw [hf] at hout
                cases hout
              · exact hfuel
          | false =>
              -- a leaf the search stopped at for want of a move: the first such gives the trace
              cases hfind : ls.find? (!·.fuelOut) with
              | none =>
                  have := List.find?_eq_none.mp hfind l hl
                  simp [hf] at this
              | some l' =>
                  obtain ⟨_, _, -, -, ht⟩ := certifyData_first_stuck C S hlem eval seeded raise
                    builtinCriteria noun probablyFalse hs hfind
                  rw [hc] at ht
                  cases ht

/-! ### The scope with the search's heuristic and induction hypotheses

The scope's conditions on the data read neither the search's heuristic nor its induction
hypotheses (`CriteriaData.heuristic`, `CriteriaData.hypotheses`): the plan checker reads neither
(`checkLeafPlan_withSearch`), and no other condition reads them.  So data of the scope stay in it
under `certify … ranked_by h`, a model's `DefaultHeuristic` and the induction hypotheses of a step
case of `certify by_induction`. -/

section WithSearch

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {h : Heuristic Sig}
  {H : List (NNFFormula Sig)}

/-- Data with their own induction hypotheses are the data. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.CriteriaData.withHypotheses_self
    (D : CriteriaData Sig) : D.withHypotheses D.hypotheses = D := by
  cases D; rfl

/-- A source table of the scope stays in it with the search's heuristic and induction hypotheses. -/
theorem TableScope.withSearch {table : List (SourceEntry Sig)} (ht : TableScope registry D table) :
    TableScope registry ((D.withHeuristic h).withHypotheses H) table where
  checked e he := by
    obtain ⟨hk, hg, hc⟩ := ht.checked e he
    exact ⟨hk, hg, by rw [checkLeafPlan_withSearch]; exact hc⟩
  closed := ht.closed
  entries := ht.entries
  decided := ht.decided
  guardsArgwise := ht.guardsArgwise
  binders := ht.binders
  normalConditions := ht.normalConditions

/-- The model's part of the scope reads neither the search's heuristic nor its induction
hypotheses. -/
theorem ModelScope.withSearch (M : ModelScope registry D) :
    ModelScope registry ((D.withHeuristic h).withHypotheses H) where
  rules := M.rules
  sides := M.sides
  attacker := M.attacker
  inFromSend := M.inFromSend
  frFromFresh := M.frFromFresh
  nameRules := M.nameRules
  kuLogged := M.kuLogged
  kuConcluded := M.kuConcluded
  frOnlyFromFr := M.frOnlyFromFr
  graphSources :=
    ⟨M.table, (M.tableScope.withSearch (h := h) (H := H) :), ⟨M.graphScope.sources⟩⟩
  tables := M.tables
  names := M.names
  actionsAlone := M.actionsAlone
  frTakesAtom := M.frTakesAtom
  bound := M.bound

/-- The criteria's part of the scope reads neither the search's heuristic nor its induction
hypotheses. -/
theorem CriteriaScope.withSearch {heads : List (TransparentHead registry)}
    {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (c : CriteriaScope registry D heads R F) :
    CriteriaScope registry ((D.withHeuristic h).withHypotheses H) heads R F where
  transparent := c.transparent
  pairing := c.pairing
  kuUnique := c.kuUnique
  kdUnique := c.kdUnique
  freshNames := c.freshNames
  kdBeforeKu := c.kdBeforeKu
  unions := c.unions
  illegalCoerce := c.illegalCoerce
  kdFresh := c.kdFresh
  eagerSubstitution := c.eagerSubstitution

/-- **The scope reads neither the search's heuristic nor its induction hypotheses.** -/
theorem Scope.withSearch {ctx₀ : Ctx Sig} {heads : List (TransparentHead registry)}
    {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : Scope registry D ctx₀ heads R F) :
    Scope registry ((D.withHeuristic h).withHypotheses H) ctx₀ heads R F :=
  { model := S.model.withSearch, seed := S.seed, criteria := S.criteria.withSearch }

end WithSearch

/-- **A plan `certify` gets refutes the seed**, on a model and a seed of the scope, where the data
the search runs with are those of criteria `R` with graph sources `G`, as `certify` runs
(`RedundancyCriteria.checkerData`, `CriteriaData.withGraphSources`; a model's source table among
the graph sources, `SourceEntry.graphSources`), certified as the plan checker's soundness theorem
asks (`GraphSource.ExtendsOn`): no valid trace that `R` keeps realizes the seed.  The
plan checker accepts the converted plan with no obligation (`certifyData_never_stuck`), so its
soundness theorem (`checkLeafPlan_sound_graph`) gives this with nothing to prove in Lean's
context. -/
theorem certifyData_plan_refutes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : Scope registry D ctx₀ heads R F)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    (hD : D = ((R.checkerData.withGraphSources G).withHeuristic heuristic).withHypotheses
      hypotheses)
    {seeded : List (ReusableLemma registry)} {fuel : Nat} {raise : String}
    {want : Option (Wanted Sig)} {probablyFalse : List String} {d : LeafPlanData}
    (h : certifyData registry D seeded fuel ctx₀ raise want probablyFalse = .plan d)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) :
    ¬ CtxRealized registry dt ctx₀ := by
  obtain ⟨p, hp, hd⟩ := certifyData_plan h
  obtain ⟨lp, acc, hlp, -, -, hchk⟩ := leafPlanData_accepted hd
  rw [leafPlanOf_leanLeaves_nil hlp] at hchk
  subst hD
  rw [checkLeafPlan_withSearch] at hchk
  exact checkLeafPlan_sound_graph registry R G hsources hv hn lp ctx₀ [] hchk
    (fun _ h => nomatch h)

/-- **A plan `certify` gets where it asks for no attack refutes the seed**, as
`certifyData_plan_refutes` says of the plans `certifyData` returns: there the search stops at the
first leaf with no move (`allTracesData`), and a plan it returns is the plan search's
(`allTracesData_plan`). -/
theorem allTracesData_plan_refutes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : Scope registry D ctx₀ heads R F)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    (hD : D = ((R.checkerData.withGraphSources G).withHeuristic heuristic).withHypotheses
      hypotheses)
    {seeded : List (ReusableLemma registry)} {fuel : Nat} {raise : String}
    {probablyFalse : List String} {d : LeafPlanData}
    (h : allTracesData registry D seeded fuel ctx₀ raise probablyFalse = .plan d)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) :
    ¬ CtxRealized registry dt ctx₀ := by
  obtain ⟨p, hp, hd⟩ := allTracesData_plan h
  obtain ⟨lp, acc, hlp, -, -, hchk⟩ := leafPlanData_accepted hd
  rw [leafPlanOf_leanLeaves_nil hlp] at hchk
  subst hD
  rw [checkLeafPlan_withSearch] at hchk
  exact checkLeafPlan_sound_graph registry R G hsources hv hn lp ctx₀ [] hchk
    (fun _ h => nomatch h)

/-! ## The statement about the lemma

`certify` searches from the seed of the lemma `φ` it is given, with the reused lemmas seeded into
it (`Seed.certifySeed`), in normal form (`Ctx.toNormal`), and that seed means the lemma's negation
(`Seed.seedOf_spec`, `CtxRealized.toNormal_iff`).  So the statements from a seed hold of the
lemma, the gap between the seed and the lemma closed (`EvaluatorGap.of_certifySeed`), and the
seed's part of the scope a check on the lemma (`LemmaScope`). -/

/-- **A seed whose normal form passes the checks gives a seed of the scope**: its normal form
(`Ctx.toNormal`), which the tactics search from and which is in normal form
(`Ctx.normal_toNormal`). -/
theorem SeedScope.of_seedScopeB {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (h : (ctx.toNormal registry.theory).seedScopeB registry.theory = true) :
    SeedScope registry (ctx.toNormal registry.theory) := by
  simp only [Ctx.seedScopeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Ctx.normal_toNormal _ _⟩

/-- **The seeded lemmas of the context `certify` searches from**, for the lemma `φ` with the reused
lemmas `lemmas`, in normal form: its formulas that are one of `lemmas`, seeded, which the solved
check exempts (`ReusableLemma.seededFormulas`). -/
def certifyLemmas {registry : GRuleRegistry Sig} [RegistryCarrier registry] (φ : TraceFormula Sig)
    (lemmas : List (ReusableLemma registry)) : List (NNFFormula Sig) :=
  ReusableLemma.seededFormulas lemmas ((Seed.certifySeed φ lemmas).toNormal registry.theory)

/-- **The seeded lemmas hold on every valid trace** where the reused lemmas hold
(`ReusableLemma.Holds`, the certificate `certify` takes for each lemma it seeds): each is a reused
lemma with its variables moved up, which a closed lemma does not notice
(`NNFFormula.evalT_shift_closed`). -/
theorem LemmasHold.of_reused {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {lemmas : List (ReusableLemma registry)}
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
theorem mem_seedLemmas {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {c : Constraint Sig} :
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

/-- **The seed of a lemma has no last position**: it is the antecedent's observations and other
conjuncts and the negated consequent (`Seed.seedOfParts`), or the lemma's negation as one formula.
Only the step case of an induction has one. -/
theorem _root_.Tamalean.Metatheory.Refutation.Seed.isLast_of_mem_seedOf {φ : TraceFormula Sig}
    {c : Constraint Sig} (h : c ∈ Seed.seedOf φ) : c.isLast = false := by
  unfold Seed.seedOf at h
  split at h
  · unfold Seed.seedOfParts at h
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at h
    rcases h with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl <;> rfl
  · rw [List.mem_singleton.mp h]; rfl

/-- **The gap between the seed and the lemma is closed for the seed of the lemma**: a trace that
realizes the context `certify` searches from, the seed of the lemma with the reused lemmas
seeded into it in normal form, realizes the seed of the lemma (`Constraint.holds_toNormal`), so it
violates the lemma, where the lemma is closed (`Seed.violates_of_seedOf`); and the witness
evaluator finds the lemma's negation true there, where it decides it
(`TraceEval.evalG_of_evalT`). -/
theorem EvaluatorGap.of_certifySeed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {lemmasF : List (NNFFormula Sig)} {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)} (hc : (φ.toNNF true).closed = true)
    (hd : TraceEval.decidesB registry.theory (φ.toNNF false) = true) :
    EvaluatorGap registry D lemmasF ((Seed.certifySeed φ lemmas).toNormal registry.theory) φ := by
  refine ⟨fun dt hv hr => ?_⟩
  obtain ⟨tv, iv, π, hπ, hall⟩ := hr
  have hn := Seed.violates_of_seedOf hc hv.1 ⟨tv, iv, π, hπ, fun c hc =>
    (Constraint.holds_toNormal registry dt tv iv c).mp
      (hall _ (Ctx.mem_withoutLast.mpr ⟨List.mem_map_of_mem (mem_seedLemmas hc),
        (Constraint.isLast_toNormal _ c).trans (Seed.isLast_of_mem_seedOf hc)⟩))⟩
  have hneg : (φ.neg.toNNF true).evalT registry.theory dt (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV := (Seed.toNNF_false_evalT registry.theory dt φ _ _).mpr hn
  have hd' : TraceEval.decidesB registry.theory (φ.neg.toNNF true) = true := hd
  unfold satisfiesB
  rw [TraceEval.evalG_of_evalT hd' hneg]

/-- **The scope of the statement about a lemma**: a model (`ModelScope`) whose search runs with
the built-in criteria (`CriteriaScope`), with its carrier's certificate (`CarrierCertificate`), and
a lemma `φ` with reused lemmas `lemmas`, each condition on them a Boolean the kernel evaluates:
* `φ` is closed, as a Tamarin lemma is;
* the context `certify` searches from, the seed of `φ` with the lemmas seeded into it
  (`Seed.certifySeed`) in normal form (`Ctx.toNormal`), passes the checks of the seed's part of
  the scope (`Ctx.seedScopeB`, `SeedScope`), among them that none of its public names has a prime
  (`Ctx.unprimedNamesB`); a lemma that writes a term another way than its normal form is in where
  the seed in normal form passes them;
* the witness evaluator decides `φ`'s negation (`TraceEval.decidesB`): every quantifier of it has
  the guards the evaluator reads, as the antecedent's actions guard the outer ones;
* `φ` is guarded as Tamarin asks of a lemma (`TraceFormula.guardedB`, Tamarin's
  `formulaToGuarded`): each block of universals is an implication whose antecedent's actions and
  equations guard its variables, each block of existentials has a body whose actions and equations
  guard them, and so on in every subformula.  Tamarin refuses an unguarded lemma when it loads it.
  `All #i #j. A()@#i & not (B()@#j) ==> F` is outside (`#j`), and so is
  `All #i. A()@#i | B()@#i ==> C()@#i`, whose antecedent is no conjunction of guards.  The
  statement does not read this condition: the seed of such a lemma covers its slots
  (`SlotsCovered.of_certifySeed`), which a negated action at a slot nothing guards needed, until
  the construction gave a class with neither a node nor an action a dummy `fr` of its own, on
  which the negated action holds.

Tamarin's guardedness implies none of the other conditions: a lemma's closedness is another of
Tamarin's checks; the witness evaluator reads a variable of an action at an argument-wise position
only, as in `All x #i. A(h(x))@#i ==> B(x)@#i`, which is guarded; and the seed's part of the scope
excludes a guard of the built-in `Fresh`, which Tamarin does not have.  That every binder of the
seed's formulas occurs in its body (`Ctx.bindersOccurB`) follows from guardedness, through the
seed's construction, which is not proved: the condition stays. -/
structure LemmaScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (φ : TraceFormula Sig) (lemmas : List (ReusableLemma registry))
    (heads : List (TransparentHead registry))
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) : Prop where
  model : ModelScope registry D
  /-- The carrier's certificate (`CarrierCertificate`): on a structural carrier from the proofs
  (`CarrierCertificate.of_structural`), on every other carrier modulo its gaps. -/
  carrier : CarrierCertificate registry
  criteria : CriteriaScope registry D heads R F
  closed : (φ.toNNF true).closed = true
  seed : ((Seed.certifySeed φ lemmas).toNormal registry.theory).seedScopeB registry.theory = true
  negationDecided : TraceEval.decidesB registry.theory (φ.toNNF false) = true
  guarded : φ.guardedB = true
  /-- **The graph sources are certified over the traces the criteria keep**, beside a source
  table of the scope (`SourcesCertified`, over the built-in criteria's non-redundant traces):
  the table's entries are certified by their plan checks and, where they have seeds, by the proofs
  that their seeds hold on those traces (`TableScope.checkedOn`, `SeedsCertified`), and every other
  graph source carries its own certificate, as `certify` reads a model's sources for its criteria
  (`CertifiedGraphSourcesOn`).  It is asked here, and not of the model (`GraphScope`), because the
  certificate is over the criteria's traces, which the model's part does not know.  The field
  names its own table: the model's is chosen inside an existential (`ModelScope.graphSources`),
  so a field that exempted the entries of the model's table could be met only with certificates
  for them.  Where the graph sources are a table's entries, the model's table and its proof meet
  it (`SourcesCertified.ofTable`), with the table's certificate for a refined table's seeds
  (`SeedsCertified.ofChecked`).  Only the statement about a `.spthy` lemma reads it
  (`certify_proves_lemma`). -/
  sourcesCertified : ∃ table, TableScope registry (D.withGraphSources []) table ∧
    SourcesCertified registry D table
      (Builtin.criteria registry heads R F).NonRedundant

/-- A lemma of the scope gives a seed of the scope. -/
theorem LemmaScope.scope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : LemmaScope registry D φ lemmas heads R F) :
    Scope registry D ((Seed.certifySeed φ lemmas).toNormal registry.theory) heads R F :=
  { model := S.model, seed := SeedScope.of_seedScopeB S.seed, criteria := S.criteria }

/-- **A lemma of the scope stays in it with the search's heuristic and induction hypotheses**,
which no condition of the scope reads (`ModelScope.withSearch`, `CriteriaScope.withSearch`). -/
theorem LemmaScope.withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    {h : Heuristic Sig} {H : List (NNFFormula Sig)}
    (S : LemmaScope registry D φ lemmas heads R F) :
    LemmaScope registry ((D.withHeuristic h).withHypotheses H) φ lemmas heads R F where
  model := S.model.withSearch
  carrier := S.carrier
  criteria := S.criteria.withSearch
  closed := S.closed
  seed := S.seed
  negationDecided := S.negationDecided
  guarded := S.guarded
  sourcesCertified :=
    let ⟨T, hT, hc⟩ := S.sourcesCertified
    ⟨T, (hT.withSearch (h := h) (H := H) :), ⟨hc.sources⟩⟩

/-- **`certify` is never stuck on a lemma of the scope.**  For a model and a lemma `φ` of the scope
(`LemmaScope`), with reused lemmas that hold on every valid trace (`ReusableLemma.Holds`, the
certificates `certify` takes; trivially where none is reused), and with any fuel, what the search
from the seed of `φ` with the lemmas seeded into it (`Seed.certifySeed`), in normal form
(`Ctx.toNormal`), which `certify` searches from, answers `certify` (`certifyData`) is

* a plan, which the tactic hands the kernel's plan checker, which hands no leaf to Lean's context,
  and which the checker accepts with no obligation; so `checkLeafPlan_sound` and the meaning of
  the seed (`Seed.seedOf_spec`) give `φ`, with nothing proved in Lean's context
  (`certify_proves`);
* or a trace on which the Boolean the kernel evaluates before the tactic reports an attack is true
  (`Wanted.accepts`: the witness check against `φ`'s negation, and the built-in criteria where
  `builtinCriteria`), so that `φ` is false;
* or a failure, and then only where the search ran out of fuel at every leaf it failed with. More
  fuel may give a plan or an attack, or the search may not end: termination is not claimed.

The gap between the seed and the lemma is closed (`EvaluatorGap.of_certifySeed`), and the seeded
lemmas hold on every valid trace (`LemmasHold.of_reused`), and no other hypothesis is left
(`certifyData_never_stuck`, from which this one follows). -/
theorem certify_never_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : LemmaScope registry D φ lemmas heads R F) (hL : ∀ L ∈ lemmas, L.Holds)
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    (∃ p d lp acc,
        synthPlanE registry D fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) =
          .ok p ∧
        leafPlanData registry D ((Seed.certifySeed φ lemmas).toNormal registry.theory) p =
          .ok d ∧
        certifyData registry D lemmas fuel
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧
        leafPlanOf registry D false {}
          (Supply.ofCtx ((Seed.certifySeed φ lemmas).toNormal registry.theory))
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) p = some (lp, acc) ∧
        encodeLeafPlan registry lp = some d.plan ∧ d.leaves = [] ∧
        checkLeafPlan registry D ((Seed.certifySeed φ lemmas).toNormal registry.theory) lp =
          some []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry D lemmas fuel
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .trace d text) ∨
      (∃ ls msg,
        synthPlanE registry D fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) =
          .error ls ∧
        ls ≠ [] ∧ (∀ l ∈ ls, OutOfFuel registry D l) ∧
        certifyData registry D lemmas fuel
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) :=
  certifyData_never_stuck (lemmas := certifyLemmas φ lemmas) S.carrier S.scope
    (LemmasHold.of_reused hL _)
    (EvaluatorGap.of_certifySeed S.closed S.negationDecided) fuel lemmas
    raise builtinCriteria noun probablyFalse

/-- **A trace that realizes the seed of a lemma realizes the context `certify` searches from**,
where the reused lemmas hold on every valid trace: the lemmas seeded in front of the seed are
reused lemmas with their variables moved up (`Seed.seedLemmas_eq`), which a closed lemma does not
notice (`NNFFormula.evalT_shift_closed`), and a realized context realizes its normal form
(`CtxRealized.toNormal`). -/
theorem realized_certifySeed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)} (hL : ∀ L ∈ lemmas, L.Holds)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (h : CtxRealized registry dt (Seed.seedOf φ)) :
    CtxRealized registry dt ((Seed.certifySeed φ lemmas).toNormal registry.theory) := by
  refine CtxRealized.toNormal ?_
  obtain ⟨tv, iv, π, hπ, hall⟩ := h
  obtain ⟨X, hX, hXm⟩ := Seed.seedLemmas_eq lemmas (Seed.seedOf φ)
  refine ⟨tv, iv, π, hπ, fun c hc => ?_⟩
  rw [show Seed.certifySeed φ lemmas = X ++ Seed.seedOf φ from hX] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨L, hLm, a, b, rfl⟩ := hXm c hc
    exact (NNFFormula.evalT_shift_closed registry.theory dt L.closed a b tv iv).mpr
      (hL L hLm hv.1 hv.2 tv iv)
  · exact hall c hc

/-- **`certify` proves a lemma of the scope, reports an attack on it, or runs out of fuel.**  For
a model and a lemma `φ` of the scope (`LemmaScope`), whose search runs with the data of criteria
`R` with graph sources `G`, as `certify` runs, certified as the plan checker's soundness theorem
asks (`GraphSource.ExtendsOn`: the certificates `certify` takes of a model's tables, which reach
it as graph sources), with any order of the moves (`certify … ranked_by h`, a model's
`DefaultHeuristic`) and any induction hypotheses marked (a step case of `certify by_induction`),
which the plan checker does not read (`checkLeafPlan_withSearch`), with reused lemmas that hold
on every valid trace, and with any fuel, what the search from the seed of `φ` in normal form
answers `certify` is

* a plan, which hands no leaf to Lean's context (`LeafPlanData.leaves`), and then `φ` holds over
  the traces `R` keeps: the plan checker accepts the converted plan with no obligation
  (`certify_never_stuck`), so its soundness theorem refutes the context `certify` searches from,
  the seed of `φ` with the lemmas seeded into it in normal form (`certifyData_plan_refutes`), which
  a trace that violates `φ` realizes (`Seed.seedOf_spec`, `realized_certifySeed`);
* or a trace on which the Boolean the kernel evaluates before the tactic reports an attack is true
  (`Wanted.accepts`), so that `φ` is false;
* or a failure, and then only where the search ran out of fuel at every leaf it failed with.

Nothing is assumed of `omega` or `grind`, which the plan leaves nothing to close.  Outside the
statement are the tactic's rebuilding of the data as the terms the kernel checks, and the
resources the search and the kernel take (`LIMITATIONS.md` §6.1).  The certificates are read with
the registry's evidence as the checks themselves, as the statements above read it, which a
model's record is (`RegistryEvidence.ofSplit_eq_ofChecks`, which the frontend emits for every
model as `<registry>Evidence_eq`). -/
theorem certify_proves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : LemmaScope registry D φ lemmas heads R F) (hL : ∀ L ∈ lemmas, L.Holds)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    (hD : D = ((R.checkerData.withGraphSources G).withHeuristic heuristic).withHypotheses
      hypotheses)
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    (∃ d, certifyData registry D lemmas fuel
        ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
        (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧ d.leaves = [] ∧
        φ.HoldsNonRedundant registry R) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry D lemmas fuel
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .trace d text) ∨
      (∃ ls msg,
        synthPlanE registry D fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) =
          .error ls ∧
        ls ≠ [] ∧ (∀ l ∈ ls, OutOfFuel registry D l) ∧
        certifyData registry D lemmas fuel
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) := by
  rcases certify_never_stuck S hL fuel raise builtinCriteria noun probablyFalse with
    ⟨-, d, -, -, -, -, hc, -, -, hleaves, -⟩ | ht | hf
  · refine .inl ⟨d, hc, hleaves, fun dt hv hn => Classical.byContradiction fun hne => ?_⟩
    exact certifyData_plan_refutes S.scope R hsources hD hc hv hn
      (realized_certifySeed hL hv ((Seed.seedOf_spec S.closed hv.1).mp hne))
  · exact .inr (.inl ht)
  · exact .inr (.inr hf)

/-! ## The statement about a `.spthy` lemma -/

/-- **The data `certify` runs with on a model that declares the built-in criteria**: their own data
(`Builtin.criteria` with their evidence `Builtin.evidence`,
`RedundancyCriteria.checkerData`), with the graph sources the frontend registers for the model
(`DefaultGraphSourcesUnderCriteria`): the entries of its source table `table`
(`SourceEntry.graphSources`), followed by those of its table of premise goals `premiseTable`, each
a source of its goal's kind (`SourceEntry.graphSourcesWithPremises`).  The frontend makes a table
of premise goals for every model it makes a source table for, whatever its carrier
(`<registry>_premiseTable`).  `source_table … with [thm₁, …]` registers the refined table in
place of the model's own, followed by the table of premise goals: that is `table` the refined
table.  Every model of the frontend that passes the built-in criteria's checks
declares them; a model over multiset union declares union elements instead, until deconstruction
before construction is proved under a union, and is outside the scope by its carrier. -/
abbrev builtinData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry))
    (hm : MergeFacts registry) (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction)
    (table premiseTable : List (SourceEntry Sig)) : CriteriaData Sig :=
  (@RedundancyCriteria.checkerData Sig _ registry _
    (Builtin.criteria registry heads R F)
    (Builtin.evidence registry heads hm R F)).withGraphSources
    (SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premiseTable)

/-- **`certify` proves a `.spthy` lemma of the scope, reports an attack on it, or runs out of
fuel.**  For a model and a lemma `φ` of the scope (`LemmaScope`), where the search runs with the
data `certify` builds for the model (`builtinData`: the built-in criteria's own data with the graph
sources the frontend registers), in any order of the moves (`heuristic`: `certify … ranked_by h`, a
model's `DefaultHeuristic`, which the plan checker and the scope do not read,
`checkLeafPlan_withSearch`, `LemmaScope.withSearch`), for a lemma whose bridges to the registry's attacker the kernel decides
(`TraceFormula.stuckInvariantB`), with reused lemmas that hold, and with any fuel, what the
search from the seed of `φ` in normal form answers `certify` is

* a plan, which hands no leaf to Lean's context, and then `φ` holds against the textbook
  attacker, as a `.spthy` lemma states it (`ModuloTheory.Holds` over `GRuleRegistry.textbook`);
* or a trace on which the Boolean the kernel evaluates before the tactic reports an attack is true
  (`Wanted.accepts`), so that `φ` is false;
* or a failure, and then only where the search ran out of fuel at every leaf it failed with.

The plan checker's soundness premises are the scope's (`certify_proves`): each graph source is an
entry of a table of the scope, certified by its plan check with the criteria's own data and the
proofs of its seeds (`TableScope.checkedOn`, `SourceEntry.graphExtendsOn`), or a source that the
scope asks to be certified over the traces the built-in criteria keep
(`LemmaScope.sourcesCertified`).  The built-in criteria's evidence is sound by the model's facts
about its rules (`Builtin.evidence_sound`: `MergeFacts`).  The lemma's formula over the traces the
criteria keep is the lemma against the textbook attacker (`TextbookAttacker.holds_iff_nonRedundant`,
with the model's `TextbookRequirements`).  The registry's evidence is the checks' own record, which
a model's is (`RegistryEvidence.ofSplit_eq_ofChecks`, emitted as `<registry>Evidence_eq`). -/
theorem certify_proves_lemma {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    [TextbookRequirements registry]
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (hm : MergeFacts registry) {table premiseTable : List (SourceEntry Sig)}
    {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    (S : LemmaScope registry (builtinData registry heads hm R F table premiseTable) φ lemmas
      heads R F)
    (hφ : φ.stuckInvariantB = true) (hL : ∀ L ∈ lemmas, L.Holds) {heuristic : Heuristic Sig}
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    (∃ d, certifyData registry
        ((builtinData registry heads hm R F table premiseTable).withHeuristic heuristic) lemmas
        fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
        (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧ d.leaves = [] ∧
        ModuloTheory.Holds registry.textbook φ) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry
          ((builtinData registry heads hm R F table premiseTable).withHeuristic heuristic)
          ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry
          ((builtinData registry heads hm R F table premiseTable).withHeuristic heuristic) lemmas
          fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .trace d text) ∨
      (∃ ls msg, synthPlanE registry
          ((builtinData registry heads hm R F table premiseTable).withHeuristic heuristic) fuel
          ((Seed.certifySeed φ lemmas).toNormal registry.theory) = .error ls ∧
        ls ≠ [] ∧
        (∀ l ∈ ls, OutOfFuel registry
          ((builtinData registry heads hm R F table premiseTable).withHeuristic heuristic) l) ∧
        certifyData registry
          ((builtinData registry heads hm R F table premiseTable).withHeuristic heuristic) lemmas
          fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
          (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) := by
  let := Builtin.evidence registry heads hm R F
  have := Builtin.evidence_sound registry heads hm R F
  obtain ⟨T, hT, hG⟩ := S.sourcesCertified
  -- each graph source is certified: an entry of the scope's table by its plan check, with the
  -- criteria's own data, and every other source by its own certificate
  -- the table is checked with the criteria's own data
  have hdata : (builtinData registry heads hm R F table premiseTable).withGraphSources [] =
      (Builtin.criteria registry heads R F).checkerData := by
    rw [builtinData, CriteriaData.withGraphSources_twice,
      RedundancyCriteria.checkerData_withGraphSources_nil]
  have hsrc : ∀ g ∈ SourceEntry.graphSources table ++
      SourceEntry.graphSourcesWithPremises premiseTable,
      g.ExtendsOn registry (Builtin.criteria registry heads R F).NonRedundant :=
    fun g hg => match hG.sources g hg with
      | .inl ⟨_, he, h, hs⟩ => h ▸ SourceEntry.graphExtendsOn registry
          (Builtin.criteria registry heads R F)
          (hdata ▸ hT.checkedOn (Builtin.criteria registry heads R F).NonRedundant he hs)
      | .inr h => h
  -- the scope with the heuristic: the data with their own (no) induction hypotheses
  have S' := S.withSearch (h := heuristic)
    (H := ((builtinData registry heads hm R F table premiseTable).withHeuristic
      heuristic).hypotheses)
  rw [CriteriaData.withHypotheses_self] at S'
  rcases certify_proves S' hL (Builtin.criteria registry heads R F)
      (G := SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premiseTable)
      hsrc (CriteriaData.withHypotheses_self _).symm
      fuel raise builtinCriteria noun probablyFalse with ⟨d, hc, hl, hh⟩ | ht | hfu
  · exact .inl ⟨d, hc, hl,
      (TextbookAttacker.holds_iff_nonRedundant (Builtin.criteria registry heads R F) hφ).mpr hh⟩
  · exact .inr (.inl ht)
  · exact .inr (.inr hfu)

/-! ## The certificate of a structural carrier -/

/-- **A structural carrier without a table of variants or a group, argument-wise at every
constructor, has the carrier's certificate**, every gap proved (`CarrierGaps`): the realization of
the trace read off a solved leaf (`BuiltFromSolved.realized`); and the moves of each kind of
failure (`movesAt_equation_of_argwise`, …, `movesAt_trace_of_termFacts`).  So every statement over
the certificate holds over such a carrier without a hypothesis more, as it did before the
certificate: none is weaker.  It asks nothing of the model's rules: what the proof of the trace
check reads of them, normal deduction's requirements, the scope's criteria carry. -/
theorem CarrierCertificate.of_structural {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hT : registry.theory.constructorStructural = true ∧ registry.theory.variants = [] ∧
      registry.theory.groups = [])
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true) :
    CarrierCertificate registry :=
  have CF := CarrierFacts.of_structural hT hargwise
  { realized := fun S hlem hB _ => hB.realized CF.terms.generic CF.terms.namesKept
      CF.terms.constructionLaws CF.terms.splitArgwise
      (.of_noNormalForm (hB.1.invariant.normalConditions.noNormalForm hT.2)) S hlem
    equation := by
      intro _ _ _ _ _ _ S _ ho _ _ _ hf
      exact movesAt_equation_of_argwise hargwise S ho ⟨_, _, rfl⟩ hf
    sort := by
      intro _ _ _ _ _ _ S _ ho c _ hf
      exact movesAt_sort_of_argwise hargwise CF.tables CF.search (.of_structural hT.1) S ho
        ⟨c, rfl⟩ hf
    reducible := by
      intro _ _ _ _ _ _ _ _ ho _ p hf
      exact absurd hf (leafFailure_ne_reducible hT.2 ho p)
    trace := by
      intro _ _ _ _ _ _ S _ ho _ _ hf
      exact movesAt_trace_of_termFacts CF.terms S ho ⟨_, rfl⟩ hf
    tables := CF.tables
    search := CF.search
    generic := CF.terms.generic
    names := .of_structural hT.1
    heads := .of_nil hT.2.1
    tabled := .of_nil hT.2.1 }

end Tamalean.Metatheory.Refutation.Search

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GFact
export Tamalean.Spec.GFactPattern (frTakesAtom)
end Tamalean.Spec.GFact
