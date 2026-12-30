module

public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Engine.Tactics.RegistryRecord
public import Tamalean.Engine.Tactics.WitnessTactic
public import Tamalean.Engine.Search.Driver
public import Tamalean.Engine.Search.TamarinRanking
public import Tamalean.Engine.Search.SearchGoals
public import Tamalean.Engine.Search.Elimination
public import Tamalean.Engine.Search.SolvedForm
public import Tamalean.Engine.Proof.Checker.LemmaReuse
public import Tamalean.Engine.Search.InductionStep
public import Tamalean.Engine.Search.ScopeWarning
public import Tamalean.Engine.Tactics.SearchCompiled
public import Tamalean.Engine.Search.CertifyStages
public import Tamalean.Engine.Search.SettleWith
public import Tamalean.Engine.Tactics.Timing
public import Tamalean.Engine.Tactics.KernelFormUsing
public import Tamalean.Engine.Proof.Checker.LeafPlanKernelFormUsing
public import Tamalean.Engine.Tactics.KernelRegistry
public import Lean.Meta.Native
public import Lean.Compiler.Options
public meta import Tamalean.Engine.Tactics.LeafAutomation
public meta import Tamalean.Engine.Tactics.RegistryRecord
public meta import Tamalean.Engine.Tactics.WitnessTactic
public meta import Tamalean.Engine.Search.Driver
public meta import Tamalean.Engine.Search.SearchGoals
public meta import Tamalean.Engine.Search.Elimination
public meta import Tamalean.Engine.Search.SolvedForm
public meta import Tamalean.Engine.Proof.Checker.LemmaReuse
public meta import Tamalean.Engine.Search.InductionStep
public meta import Tamalean.Engine.Search.ScopeWarning
public meta import Tamalean.Engine.Tactics.SearchCompiled
public meta import Tamalean.Engine.Search.CertifyStages
public meta import Tamalean.Engine.Search.SettleWith
public meta import Tamalean.Engine.Tactics.Timing
public meta import Tamalean.Engine.Tactics.KernelFormUsing
public meta import Tamalean.Engine.Tactics.KernelRegistry

/-!
# Interactive refutation tactics — the plan as a tactic language

Where `check`/`check_open_partial` check a whole `Plan` value at once, these
tactics expose the checker's **per-step transition** as individual Lean tactics,
so a refutation is built one reduction at a time with the constraint store visible
in the info view.  Every plan and every step is checked with an explicit case for every case of
every reduction (`checkLeafPlan`): the kernel runs the reflected closer a
leaf names, on the constraints it names, and a leaf no reflected closer closes (one of a plan by
hand) is closed in Lean's context.

## Basic tactics (one step of the search ↦ one tactic)

A step tactic is one step of the search, Tamarin's `solve g <* simplifySystem`: its move, then the
search's simplification of every case (`Search.tacticStep`, `stepCore`), checked as one plan whose
open leaves are the new goals (`leafPlanProof`), by whom `tamalean.check` says.

* `refute_enter [using S]` — reflect a `model.Holds φ` goal into its seed
  constraint context, simplify it as the search simplifies its root, and hand it back as
  `⊢ CtxRealized registry dt ctx → False` (`handPlanCore`, with the plan of one leaf).
  The goal is entered over non-redundant traces, with `hnonredundant` in scope, which every
  tactic below needs.
* `rstep r [using S]` — the reduction `r`, then the search's simplification.
* `rstep_raw r [using S]` — apply one `Reduction` alone, every case explicit: a case the search's
  syntactic closer closes is closed at once by that reflected closer, and every other is a
  subgoal; checked as the plan of the reduction with a leaf in Lean's context for every case.
* `rclose [using S]` — close the current leaf if a closer of the search closes it, as a plan of
  one leaf (`closeWithLeafPlan`); on a leaf stated without the trace's hypotheses, by a closer
  sound on every trace (`NamedCloser.closes_anyTrace`).
* `realize` / `grind_leaf` (`LeafAutomation.lean`) — turn the current leaf into ordinary Lean
  hypotheses, for a proof by hand; `grind_leaf` then closes it with `omega` and `grind`, for a
  leaf no closer closes.

## Combinators (the greedy strategy, run from the live goal)

The interactive analogue of the plan search's greedy driver (`Search.synthPlanE`).  They
read the reflected `ctx` back out of the goal and ask the search, compiled, what that driver
does there; only its answer, a literal reduction or a literal plan, goes into the proof.  A plan
the search gives comes with an explicit leaf for every case, each hinted (`LeafPlan`,
`Search.leafHint`): the kernel checks it with `checkLeafPlan`, and the leaves hinted to Lean's
context are closed there (`closeWithLeafPlan`).

* `chase [using S]` — one step of the search: close the leaf if the contradiction test closes
  it, else its move and its simplification; a stuck node reports its dead end
  (`Search.nodeFailure`).
* `close_suffix [using S]` (or `saturate`) — run the saturation suffix
  (`tryCloseSuffixMin`) and close if it reaches a contradiction.
* `refute [using S]` — run the greedy driver to completion; leaves genuinely stuck leaves
  as open reflected goals for `realize`/`rstep` to finish.
* `certify_leaf [fuel] [using S] [with lemmas]` — seed the lemmas into the current leaf,
  synthesize the rest of it with compiled, untrusted search, emit the resulting plan as a
  literal term with an explicit leaf for every case, have the kernel check it with
  `checkLeafPlan`, which evaluates the reflected closers the plan's leaves name.

## Over every trace

* `certify_all_traces [fuel] [using S] [with lemmas]` — `certify` for a lemma over every
  trace, proved there: the search runs without redundancy criteria, and the kernel checks its
  plan with `checkLeafPlan` and the data of no criteria.  It only proves.
* `refute_enter [all_traces]` — by hand over every trace: `refute_enter` enters a lemma over
  every trace that the bridge to the model's criteria does not take (the model has none, or the
  formula mentions `KU`, say) as a lemma over the traces no criteria keep, which are every trace
  (`RedundancyCriteria.holds_iff_none`), and says so; `all_traces` enters it so even where the
  bridge applies.  The step tactics, `certify_leaf` and `refute` then work with the data of no
  criteria, and read the graph sources certified over every trace only (`isNoCriteria`), as
  `certify_all_traces` does; `with` and `reuse` seed the lemmas that hold on every trace.

## Trace induction, and conjunctions

* `certify by_induction`, `certify_all_traces by_induction`, `refute_enter by_induction` — prove
  an all-traces lemma by Tamarin's induction: the goal is entered by the lemma's step cases
  (`Induction.stepCases`, one per conjunct, each with the hypotheses of all of them and the
  constraint `last`), through the theorem that refuting them proves the lemma
  (`Induction.holdsNonRedundant_of_stepCases`, `enterStepCases`).  `certify` and `certify_all_traces` mark the hypotheses in the search's data
  (`CriteriaData.hypotheses`), and rank the step case by the model's heuristic, as Tamarin ranks it
  by its own (`Heuristic.forInduction`), unless `ranked_by` says otherwise.
* Without `by_induction`, the three tactics enter an all-traces lemma that is a conjunction at the
  top conjunct by conjunct (`conjunctGoals?`).
* `certify` and `certify_all_traces` run the searches of these parts, step cases or conjuncts,
  in parallel, and close the parts in order (`onEachPartSearched`, `tamalean.threads`): each
  search is the one the part has alone, so the plans, the messages and the first error are the
  same whatever the number of threads.

All soundness rests on verified lemmas: `checkTree_sound` for a plan, a step or one reduction
(`rstep_raw`), over every trace or not, and for a piece of a large plan
the kernel checks in a declaration of its own (`tamalean.kernelPieceNodes`).  The search (`RefutationSearch`) stays untrusted — it only
*chooses* moves and hints, running compiled in the elaborator, and none of its code appears in a
proof: every applied step is re-checked by the kernel, and every leaf closed in Lean's context is
a theorem the kernel checks.
-/

public meta section

open Tamalean.Spec

/-- **Who checks the search's answer**: `"kernel"` (the default), `"native"` or `"none"`.  It
applies where a goal is closed by what the search found: `certify` (with `by_induction`, with
`with [...]`, and the trace of an exists-trace lemma), `certify_all_traces`, `certify_leaf`, and the
plans of `close_suffix`, `saturate`, `refute`, `chase` when it closes the leaf, and `rclose`.
It applies to each step of the step tactics too (`rstep`, `rstep_raw`, `chase`, `origin`,
`collide`, `refute`, and the simplification `refute_enter` takes): outside `"kernel"` compiled
code computes the step's cases, and the step and the closers of its cases are checked by compiled
code (`"native"`) or `sorry` (`"none"`); and to the check of each
entry's plan in the tables `source_table` emits.  The search is the same in every mode; the mode
says what the proof rests on: the kernel, the compiler too (`"native"`, for what the kernel takes
too long to check), or nothing (`"none"`, to measure the search alone; `tamalean.timePhases` logs
the time of each part).

* `"kernel"` (the default): the kernel checks the plan, in pieces where it is large
  (`tamalean.kernelPieceNodes`), and checks a trace by evaluation.  How it checks the plan is
  `tamalean.settle`'s: under `"slice"` (the default) the plan is settled by its read trace, and
  the kernel runs each reduction on the constraints a frame names (`checkTreeFrom`,
  `FramedCheck.lean`), which compiled code computes and the kernel never trusts: a wrong frame
  only makes the check fail.  Each piece is an auxiliary theorem.  Under `"trial"` (the search's
  own settling, `CriteriaData.settle`) or `"off"` the plan comes without frames, and the kernel
  runs each reduction on the whole context (`checkLeafPlan`).  So too a plan of one leaf, a plan
  with a leaf in Lean's context, a plan with no frame, and a file that does not import the framed
  checker and its soundness, which the trace class `tamalean.kernelPieces` reports.  A source
  table's entries are always checked by `checkLeafPlan` (they need its `marksConstruction`
  guard).  Trusted: Lean's kernel, with the axioms `propext`, `Classical.choice` and
  `Quot.sound`.
* `"native"`: under `tamalean.settle "slice"` (the default) the plan is settled by its read
  trace, and compiled code checks its pieces with their frames (`checkTreeFrom`); under
  `"trial"` or `"off"`, or where the settling gives no pieces, the search hands up its plan as it
  found it, not settled, and compiled code checks the whole plan at once.  Either way it checks
  as `native_decide` does (`Lean.Meta.nativeEqTrue`): the proof is the same soundness theorem
  applied to the checker's result, which an axiom records.  A trace is checked so too.  Trusted
  besides: Lean's compiler, and the axiom `native_decide` adds for each use
  (`…._native.native_decide.ax_…`, the counterpart of `Lean.ofReduceBool` in earlier Lean).
  It logs no warning: setting the option says that the user trusts the compiler, and
  `#print axioms` shows the axiom.  Lean accepts the axiom only where `trustEvalAsAxioms` is set.
* `"none"`: the search runs, its plan neither settled nor encoded, and where it finds a plan or a
  trace the goal is closed with `sorry`, so Lean warns that the declaration uses `sorry`.  It
  proves nothing.

`"native"` is used under `Tamalean/Examples/Native/` only, the folder of every proof that rests
on the compiler: its examples on MinimalPSK, and every proof of the WireGuard example
(`Examples/Native/WireGuard/`), since the kernel's check of `forward_secrecy`'s plan takes
longer than compiled code's.  Only that folder's declarations may depend on the axioms it adds
(`scripts/guards/AxiomGate.lean`); `"none"` is used only in its test
(`Test/Tactics/CheckModes.lean`).  CI rejects either option elsewhere.
`check <plan>`, `check_open_partial`, `refute_enter`'s entry (its simplification after it is a
step), `witness` and `rclose` on a leaf without the trace's hypotheses are checked by the kernel in
every mode, and so are the cases `source_table` writes out for a table with seeds (`T_cases_eq`); a
leaf closed in Lean's context is a theorem the kernel checks. -/
register_option tamalean.check : String := {
  defValue := "kernel"
  descr := "who checks the search's answer: \"kernel\" (default: the kernel; how it checks the \
    plan is tamalean.settle's), \"native\" (compiled code, as native_decide; trusts the compiler \
    too; the plan is not settled) or \"none\" (no check: the goal is closed with sorry)"
}

/-- **The time of each part of `certify`'s work**, off by default: with `set_option
tamalean.timePhases true`, `certify`, `certify_all_traces` and `certify_leaf` log, for each
goal they close from a search, the milliseconds of the search, of settling its plan, of giving
the plan its explicit leaves and hints and encoding it (both on the search's thread), of
rebuilding the plan as terms, and of the check (the kernel's checks of the pieces, or compiled
code's), and the plan's nodes.  The kernel checks the goal's own declaration after the tactic,
which the line does not count.  For measurements only: the proof is the same. -/
register_option tamalean.timePhases : Bool := {
  defValue := false
  descr := "certify logs the time of the search, of settling, of encoding, of rebuilding the \
    plan as terms and of the check (measurements only)"
}

/-- Whether the search substitutes a context's definitions as soon as it has them
(`Reduction.substitute`, `CriteriaData.eagerSubstitution`), as it does for every model.
`false` keeps the search that restates observations along an equation, for measurements. -/
register_option tamalean.certifySubstitution : Bool := {
  defValue := true
  descr := "certify substitutes a context's definitions as soon as it has them (false: it \
    restates observations along an equation, as before; for measurements)"
}

register_option tamalean.heuristic : String := {
  defValue := ""
  descr := "the built-in heuristic the search runs with instead of the registry's \
    (`oldestFirst`, `fewestCases`, `reverse`, `tamarinSmart`, `tamarinS` for Tamarin's `S`, \
    `searchOrder` for the search's own order; empty: the registry's); for measurements"
}

/-- **Plan statistics**, off by default: with `set_option tamalean.certifyStats true`, `certify`,
`certify_all_traces` and `certify_leaf` log the size of the plan they check (its nodes, its eager
splits, `Reduction.kuImplicit`, and its merges, `Reduction.kuUnique` and `Reduction.kdUnique`)
and whether it is checked over every trace or over non-redundant traces, and its census: its
nodes by reduction kind, and the `substitute` steps right after the use of a source case or a
table entry (`Search.LeafAcc.tally`).  For a trace `certify`
builds (an attack, or the witness of an exists-trace lemma), they log its length and the time
the kernel takes to check it, and for a goal the trace proves, the trace.
For measurements only: the proof is the same. -/
register_option tamalean.certifyStats : Bool := {
  defValue := false
  descr := "`certify` and `certify_leaf` log the size of the plan they check, and whether it is \
    checked over every trace or over non-redundant traces; for a trace `certify` builds, its \
    length and the kernel's time (measurements only)"
}

/-- **The plan in Tamarin's proof syntax**, off by default: with `set_option
tamalean.certifyTrace true`, `certify`, `certify_all_traces` and `certify_leaf` log the plan they
check, one line per step, as `solve( g )` for a goal Tamarin's ranking sees and the move's kind in
brackets for one Tamarin's simplifier makes, and one line per case of a step with several, with
the rules of the steps the case adds (`Search.tamarinTrace`).  For comparisons with the proofs
Tamarin saves: the proof is the same. -/
register_option tamalean.certifyTrace : Bool := {
  defValue := false
  descr := "`certify` and `certify_leaf` log the plan they check in Tamarin's proof syntax \
    (comparisons with Tamarin's proofs only)"
}

/-- **The largest piece of a plan the kernel checks in one declaration**, in plan nodes.  The
kernel keeps what it evaluates until the end of the declaration it checks, so its memory grows
with the plan.  A plan of more nodes than this is cut into pieces of at most this many nodes where
it can be (`pieceCuts`): each piece is checked in an auxiliary theorem of its own, and the plan
above it closes the context the piece starts from by that theorem (`checkTree_sound`),
so what the kernel keeps for each declaration's check grows with that declaration's piece only.
The kernel checks each piece within `maxHeartbeats` counted from the start of that check, and
that check is not charged to the goal's heartbeats, with `Elab.async` or without it
(`Leaf.mkAuxTheoremOwnBudget`).  A plan of at most this many nodes is checked whole, in the
declaration of the goal, as it is with `0`, and so is a plan whose pieces' contexts the search
cannot compute (trace class `tamalean.kernelPieces`). -/
register_option tamalean.kernelPieceNodes : Nat := {
  defValue := 200
  descr := "the kernel checks a plan the tactics close a goal with in pieces of at most this many \
    nodes, one auxiliary theorem each, when it has more (0: every plan whole)"
}

/-- Where `tamalean.kernelPieceNodes` asks for pieces but the plan is checked whole, because the
search cannot compute the contexts its pieces start from. -/
initialize Lean.registerTraceClass `tamalean.kernelPieces

/-- What a step tactic took after its move: the search's simplification of each case
(`Search.Steps.lines`).  `tamarin_panel` turns it on. -/
initialize Lean.registerTraceClass `tamalean.step

/-- **How many searches `certify` and `certify_all_traces` run at once** for the parts of a goal
that each have a search of their own: the step cases of `by_induction`, and the conjuncts of a
lemma that is a conjunction at the top (`onEachPartSearched`).  `0`, the default: every part's
search at once, as tasks of Lean's thread pool, which has as many workers as `lean -j` says
(every hardware thread unless told otherwise; a library sets it with `moreLeanArgs = ["-j",
"N"]` in the lakefile).  `1`: one part at a time, prepared, searched and closed before the next is
prepared, with the memory of one search.  `k`: at most `k` searches at once.  Whatever the number,
each part's search is the one it has alone, and the parts are closed in order, so the plans, the
messages and the first error reported are the same; a part's search does not wait for the
kernel's checks of the parts before it. -/
register_option tamalean.threads : Nat := {
  defValue := 0
  descr := "how many searches certify and certify_all_traces run at once for the step cases of \
    an induction or the conjuncts of a lemma (0: all, on Lean's thread pool; 1: one at a time)"
}

/-- **How many threads one search explores its cases on** (`CriteriaData.searchThreads`).  `1`,
the default: one, the cases of each step in turn.  More: the later cases of a step are explored
as a task of Lean's thread pool while the first is explored, down to `tamalean.searchTaskDepth`,
and the results are taken in the cases' order; the pool's size bounds how many run at once
(`lean -j`, by default every hardware thread; `lean` does not read `LEAN_NUM_THREADS`).  The plan,
the leaves of a failure and the first attack found are the same whatever the number.  A search for
a trace, on an exists-trace lemma or for an attack, runs in turn: it stops at the first trace, and
tasks would explore the cases after it for nothing.  Where a lemma's search stops at an attack, its
tasks run on to their end. -/
register_option tamalean.searchThreads : Nat := {
  defValue := 1
  descr := "the search explores the cases of its steps as tasks of Lean's thread pool where this \
    is more than 1 (1: in turn); the plan and the attack found are the same"
}

/-- **How deep the search starts tasks** under `tamalean.searchThreads`: at the cases of steps at
most this many steps that cost fuel below the root (`CriteriaData.searchTaskDepth`). -/
register_option tamalean.searchTaskDepth : Nat := {
  defValue := 12
  descr := "under tamalean.searchThreads, the search starts tasks only at most this many steps \
    that cost fuel below the root"
}

namespace Tamalean.Engine.Refutation.Interactive

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Lean Lean.Meta Lean.Elab.Tactic

/-! ## Shared plumbing -/

/-- Recover the `DetailedTraces` and `FreshUnique` hypotheses from the local
context.  Every interactive refutation goal keeps them as fvars (introduced by
`refute_enter`), exactly as the whole-plan `check` front-end does. -/
def recoverTraceHyps : TacticM (FVarId × FVarId) := do
  let mut htr? : Option FVarId := none
  let mut hfu? : Option FVarId := none
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    match (← whnfR ldecl.type).getAppFnArgs with
    | (`Tamalean.Engine.GRuleRegistry.DetailedTraces, _) => htr? := some ldecl.fvarId
    | (`Tamalean.Metatheory.GDetailedTrace.FreshUnique, _)   => hfu? := some ldecl.fvarId
    | _ => pure ()
  let some htr := htr? |
    throwError "no `DetailedTraces` hypothesis in scope — is this a refutation goal produced by `refute_enter`?"
  let some hfu := hfu? | throwError "no `FreshUnique` hypothesis in scope"
  return (htr, hfu)

/-- **How the kernel's proof of a plan is built** under `tamalean.check "kernel"`: `"slice"` (the
default) settles the plan as found by its read trace (`Search.sliceSettled`, which needs
`Tamalean.Engine.Tactics.FramedCheck` imported), which computes its frames with it, and the kernel
checks it with them (`checkTreeFrom`); `"trial"`, the search's own settling by trial walks
(`settleChain`), and the kernel checks the plan on the whole context (`checkLeafPlan`); `"off"`, no
settling, the plan as found checked as under `"trial"`, which is for measurements (what settling
saves the kernel).  Under `"native"`, `"slice"` settles the plan so too, and compiled code checks
it with its frames; `"trial"` and `"off"` hand up the plan as found.  Under `"none"` the plan is
settled under no value. -/
register_option tamalean.settle : String := {
  defValue := "slice"
  descr := "how the kernel's proof of a plan is built under tamalean.check \"kernel\": \"slice\" \
    (default: settled by the plan's read trace, Search.sliceSettled, and checked with the frames \
    it gives), \"trial\" (the search's own settling, which finds the steps nothing needs by \
    trial walks, checked on the whole context) or \"off\" (not settled, \
    checked as under \"trial\"; measurements only); under tamalean.check \"native\", \
    \"slice\" settles so too, and the others hand up the plan as found"
}

/-- The search's copy of the criteria data `D`: the search substitutes a context's definitions as
soon as it has them, for every model (`CriteriaData.eagerSubstitution`), unless
`tamalean.certifySubstitution` is off; and it explores its cases on the threads
`tamalean.searchThreads` gives (`CriteriaData.searchThreads`).  The checker reads neither. -/
def withSearchOptions (D : Expr) : MetaM Expr := do
  let opts ← getOptions
  let D ← (if tamalean.certifySubstitution.get opts then pure D
    else mkAppM ``CriteriaData.withoutEagerSubstitution #[D] : MetaM Expr)
  let n := tamalean.searchThreads.get opts
  if n ≤ 1 then return D
  mkAppM ``CriteriaData.withSearchThreads
    #[D, toExpr n, toExpr (tamalean.searchTaskDepth.get opts)]

/-- The settling by the plan's read trace (`tamalean.settle "slice"`), defined in
`Tamalean/Engine/Search/SliceSettle.lean`, which the file imports with the framed check (this
module does not import it; `Metatheory/EngineNames.lean` checks the name). -/
def sliceSettledName : Name := `Tamalean.Engine.Refutation.Search.sliceSettled

/-- **Who checks the search's answer** (`tamalean.check`). -/
inductive CheckMode where
  /-- `"kernel"`: the plan is settled, and the kernel checks it, with a frame where
  `tamalean.settle "slice"` gives one (`checkTreeFrom`). -/
  | kernel
  /-- `"native"`: the plan is not settled, and compiled code checks it whole. -/
  | native
  /-- `"none"`: nothing is checked, and the goal is closed with `sorry`. -/
  | unchecked
  deriving BEq, Inhabited

/-- **The kernel checks the search's answer**, a settled plan. -/
def CheckMode.byKernel : CheckMode → Bool
  | .kernel => true
  | .native | .unchecked => false

/-- The mode `tamalean.check` names; an error for any other value. -/
def checkMode : CoreM CheckMode := do
  match tamalean.check.get (← getOptions) with
  | "kernel" => return .kernel
  | "native" => return .native
  | "none" => return .unchecked
  | other => throwError "tamalean.check: no mode \"{other}\"; the modes are \"kernel\" (the \
      default), \"native\" and \"none\""

/-- The search's copy of the criteria data `D` where a tactic closes a goal by what the search
finds (`withSearchOptions`): where the kernel does not check its plan (`tamalean.check`), the
search hands it up as it found it, not settled (`CriteriaData.withoutSettling`).  The checker
does not read the flag. -/
def withSearchData (D : Expr) : MetaM Expr := do
  let D ← withSearchOptions D
  let settles ← match tamalean.settle.get (← getOptions) with
    | "trial" => pure (← checkMode).byKernel
    -- the read trace settles the plan as found (`sliceSettledName`)
    | "slice" => pure false
    | "off" => pure false
    | other => throwError "tamalean.settle: no value \"{other}\"; the values are \"slice\" (the \
        default), \"trial\" and \"off\""
  if settles then pure D else mkAppM ``CriteriaData.withoutSettling #[D]

/-- **The proof by `sorry` of the goal `g`** (`tamalean.check "none"`): a `sorry` Lean reports, so
that the declaration warns that it uses `sorry`. -/
def admitUnchecked (g : MVarId) : MetaM Unit := do
  g.assign (← mkLabeledSorry (← g.getType) (synthetic := false) (unique := true))

/-- The data of the criteria the search runs with at an interactive goal (`CriteriaData`): that
of the criteria of `hnonredundant`, over whose traces the goal was entered (`withSearchData`).
The search splits the pairs they make it split eagerly, and merges and orders as they let it. -/
def searchCriteria : MetaM Expr := do
  let (R, _) ← recoverNonRedundantHyp
  withSearchData (← criteriaData R)

/-- The constructors that make a lemma from its proof under restrictions
(`RestrictedReuse.lean`), with their number of arguments; the proof is the ninth. -/
private def restrictedConstructors : List Name :=
  [`Tamalean.Engine.ReusableLemma.ofHoldsUnder, `Tamalean.Engine.ReusableLemma.ofTextbookUnder]

/-- **The proof of a lemma proved under restrictions**: for `e`, or its definition unfolded at most
`fuel` times, `ReusableLemma.ofHoldsUnder h` or `ofTextbookUnder h`, the proof `h` of
`ModuloTheory.HoldsUnder registry Rs ψ`; `none` for any other lemma. -/
partial def restrictedLemma? (e : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if restrictedConstructors.any e.getAppFn.isConstOf && e.getAppNumArgs == 10 then
    return some e.getAppArgs[8]!
  if fuel == 0 then return none
  match ← unfoldDefinition? e with
  | some e' => restrictedLemma? e'.headBeta (fuel - 1)
  | none => return none

/-- **The lemmas of the list `lemmas`, split**: those proved without restrictions, as a list (the
list itself where none is proved under restrictions), and the proofs of those proved under
restrictions (`restrictedLemma?`), which no refutation seeds: `certify` adds them to the goal's
restrictions (`enterReusedUnder`).  A list that does not evaluate to a literal is taken as it
is. -/
def splitRestricted (lemmas : Expr) : MetaM (Expr × Array Expr) := do
  let some ls ← (try some <$> peelList lemmas catch _ => pure none) | return (lemmas, #[])
  let mut plain : Array Expr := #[]
  let mut hs : Array Expr := #[]
  for L in ls do
    match ← restrictedLemma? L with
    | some h => hs := hs.push h
    | none => plain := plain.push L
  if hs.isEmpty then return (lemmas, #[])
  let elemTy := (← whnfR (← inferType lemmas)).appArg!
  return (← mkListLit elemTy plain.toList, hs)

/-- Unfold the head of `e` until it is one of `heads` (or nothing unfolds). -/
private partial def exposeHead (heads : List Name) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if heads.any (e.isAppOf ·) then return e
  match ← unfoldDefinition? e with
  | some e' => exposeHead heads e'.headBeta
  | none => return e

/-- **The theorem that proves the statement `p`**, exactly as stated: one of this file, else
one of the modules it imports (which a module sees without its proof, `wasOriginallyTheorem`);
`none` where no theorem proves it. -/
def theoremProving? (p : Expr) : MetaM (Option Name) := do
  let p ← instantiateMVars p
  let env ← getEnv
  let pick (acc : Option Name) (n : Name) : ConstantInfo → Option Name
    | .thmInfo i => if acc.isNone && i.type == p then some n else acc
    | .axiomInfo i =>
        if acc.isNone && i.type == p && wasOriginallyTheorem env n then some n else acc
    | _ => acc
  match env.constants.foldStage2 pick none with
  | some n => return some n
  | none => return env.constants.fold pick none

/-- **The reusable lemmas of a list of statements**, such as the list `NAME.Lemmas.l.reused` the
`.spthy` reader emits: `none` where `stx` is no list of statements (`List Prop`), else, for each
statement, the theorem that proves it (`theoremProving?`), as the term of a reusable lemma: an
all-traces lemma against the textbook attacker by `ReusableLemma.ofTextbook`, which the tactics
seed, and one under restrictions by `ReusableLemma.ofTextbookUnder`, which `certify` adds to the
goal's restrictions; the list of those terms.  A statement no theorem proves is an error that
names it, and so is one of another form. -/
def statementsClause? (stx : Syntax) (clause : String) : TacticM (Option Syntax) := do
  let listProp := mkApp (mkConst ``List [.zero]) (mkSort .zero)
  let some ps ← (try some <$> withoutRecover (elabTermEnsuringType stx listProp)
      catch _ => pure none) | return none
  let holds := `Tamalean.Engine.ModuloTheory.Holds
  let holdsUnder := `Tamalean.Engine.ModuloTheory.HoldsUnder
  let elems ← (← peelList ps).mapM fun p => do
    let p ← instantiateMVars p
    let some n ← theoremProving? p
      | throwError "{clause}: no theorem proves the statement{indentExpr p}\nwhich the clause \
          lists: prove it above this proof."
    -- a lemma of a model, through its bridge: the statement over the textbook registry
    let pf ← Tamalean.Engine.Tactics.ModelBridge.bridgeProof clause (mkConst n)
    let pfStx : Term ← if pf.isConstOf n then pure (mkCIdent n)
      else Lean.Elab.Term.exprToSyntax pf
    let s ← exposeHead [holds, holdsUnder] (← inferType pf)
    let textbook ← if s.getAppNumArgs < 2 then pure false
      else pure (← textbookRegistryBase? (s.getArg! 2)).isSome
    -- the proof library's names, which this module does not import, as global identifiers
    if textbook && s.isAppOfArity holdsUnder 6 then
      `($(mkCIdent `Tamalean.Engine.ReusableLemma.ofTextbookUnder) $pfStx)
    else if textbook && s.isAppOfArity holds 5 then
      `($(mkCIdent `Tamalean.Engine.ReusableLemma.ofTextbook)
          (show $(mkCIdent holds) ($(mkCIdent `Tamalean.Engine.GRuleRegistry.textbook) _) _
            from $pfStx))
    else throwError "{clause}: the statement{indentExpr p}\nproved by `{n}`, is neither an \
      all-traces lemma against the textbook attacker (`ModuloTheory.Holds registry.textbook φ`) \
      nor one under restrictions (`ModuloTheory.HoldsUnder registry.textbook Rs φ`), the two \
      forms a list of statements takes: list a reusable lemma of `{n}` instead (`ReusableLemma`)."
  return some (← `([$elems,*]))

/-- Elaborate the lemmas of the clause `clause` (`with lemmas`, say) at the reusable-lemma list
type for `registry` (none without the clause), with the lemmas proved under restrictions among
them (`elabLemmas` leaves those out).  The clause is a list of reusable lemmas, or a list of statements, each taken with the theorem
that proves it (`statementsClause?`), such as `NAME.Lemmas.l.reused`, or the two joined by `++`
(`NAME.Lemmas.l.reused ++ [L]`). -/
partial def elabLemmasAll (registry : Expr) (lemmasStx? : Option Syntax) (clause := "with") :
    TacticM Expr := do
  let some stx := lemmasStx? | mkListLit (← mkAppMI ``ReusableLemma #[registry]) []
  if let `($a ++ $b) := (⟨stx⟩ : Term) then
    return ← mkAppM ``List.append
      #[← elabLemmasAll registry (some a) clause, ← elabLemmasAll registry (some b) clause]
  let stx := (← statementsClause? stx clause).getD stx
  let over (r : Expr) := do mkAppM ``List #[← mkAppMI ``ReusableLemma #[r]]
  try withoutRecover <| elabTermEnsuringType stx (← over registry)
  catch ex =>
    -- lemmas over another registry: which one
    let (sig, D) ← registrySigInst registry
    let other ← mkFreshExprMVar (mkApp2 (mkConst ``GRuleRegistry) sig D)
    -- its carrier too is unknown: instance search does not find one for an unknown registry
    let otherC ← mkFreshExprMVar (← mkAppM ``RegistryCarrier #[other])
    let otherTy ← mkAppM ``List
      #[← mkAppOptM ``ReusableLemma #[some sig, some D, some other, some otherC]]
    let elaborated ← try
        discard <| withoutRecover <| elabTermEnsuringType stx otherTy
        pure true
      catch _ => pure false
    unless elaborated do throw ex
    let other ← instantiateMVars other
    if other.hasExprMVar || other == registry then throw ex
    throwError "reuse: the lemmas of `{clause}` are stated over{indentExpr other}\nand are \
      seeded into a refutation over{indentExpr registry}\nA lemma is seeded only into a \
      refutation over the registry it is stated over: state and prove the lemmas over \
      `{registry}`."

/-- Elaborate the lemmas of the clause `clause` (`with lemmas`, say) at the reusable-lemma list
type for `registry` (none without the clause): the lemmas the tactics seed, which leave out those proved under restrictions
(`splitRestricted`; `certify` has added them to the goal's restrictions).  An error is thrown, not
logged with a `sorry` for the lemmas: `certify` elaborates the clauses of an exists-trace goal in
a state it then restores, which would erase the message and leave only the `sorry`.  Lemmas stated
over another registry are refused with both named. -/
def elabLemmas (registry : Expr) (lemmasStx? : Option Syntax) (clause := "with") :
    TacticM Expr := do
  return (← splitRestricted (← elabLemmasAll registry lemmasStx? clause)).1

/-- **A lemma proved under restrictions is refused at a refutation already entered**
(`reuse`, `certify_leaf`): it holds only on the traces its restrictions admit, and `certify`
reuses it on the statement, by adding it to the statement's restrictions. -/
def refuseRestricted (tactic : String) (registry : Expr) (lemmasStx? : Option Syntax)
    (clause := "with") : TacticM Unit := do
  let some _ := lemmasStx? | return
  let (_, hs) ← splitRestricted (← elabLemmasAll registry lemmasStx? clause)
  if let some h := hs[0]? then
    throwError "{tactic}: the lemma{indentExpr h}\nis proved under restrictions, and holds only \
      on the traces they admit: `certify … with` reuses it on a statement under restrictions \
      that contain its own, by adding it to them, and a refutation already entered cannot take it."

private unsafe def evalBoolImpl (e : Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolImpl]
private def evalBool (_e : Expr) : MetaM Bool := return false

private unsafe def evalLeafPlanImpl (e : Expr) : MetaM (Except String Search.LeafPlanData) := do
  evalExpr (Except String Search.LeafPlanData)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Search.LeafPlanData])
    (← SearchCompiled.boxSymbols e)

@[implemented_by evalLeafPlanImpl]
private def evalLeafPlan (_e : Expr) : MetaM (Except String Search.LeafPlanData) :=
  return .error "not evaluated"

/-! ## The context a search starts from, in normal form

`certify`'s searches, the goals `refute_enter` leaves and the plans `check` checks start from the
goal's context in normal form (`Ctx.toNormal`), the seed of a lemma or of a step case among them,
as the checker writes every constraint it adds, and as Tamarin keeps every term of a constraint
system in normal form.  A lemma may write a term another way than its normal form
(`exp(exp('g', x), one)` for `'g'^x`, or a product's factors in another order than the
carrier's): its seed is then written in normal form before the search.  A trace realizes a context
exactly where it realizes its normal form (`CtxRealized.toNormal_iff`), so nothing is assumed. -/

/-- **The context `ctx` in normal form, where that changes it** (`Ctx.toNormal` under the theory
of `registry`), with the map from a proof of `CtxRealized registry dt ctx` to one of the same over
the normal form (`CtxRealized.toNormal`); `none` where every constraint of `ctx` is its own normal
form (`ctxNormalB`, compiled), or `ctx` cannot be evaluated.  The normal form is the term
`Ctx.toNormal T ctx`, which the search and the kernel evaluate. -/
def normalSeed? (registry ctx : Expr) : MetaM (Option (Expr × (Expr → MetaM Expr))) := do
  let thm := `Tamalean.Metatheory.Refutation.Checker.CtxRealized.toNormal
  unless (← getEnv).contains thm do return none
  let T ← mkAppMI ``GRuleRegistry.theory #[registry]
  -- compiled; a context that cannot be evaluated is left as it is
  if ← (try evalBool (← mkAppM ``ctxNormalB #[T, ctx]) catch _ => pure true) then return none
  return some (← mkAppM ``Ctx.toNormal #[T, ctx], fun h => mkAppM thm #[h])

/-- **The leaf in normal form**: the goal `CtxRealized registry dt ctx → False` replaced by the
same over its context in normal form (`normalSeed?`), where that changes the context.  So the
search, or the step tactic, starts from a context whose spellings are the ones its reductions
write. -/
def normalizeLeafGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let (_, registry, dt, ctx) ← parseInteractiveGoal g
  let some (ctxN, toNormal) ← normalSeed? registry ctx | return g
  let realized ← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, ctxN]
  let leaf ←
    mkFreshExprSyntheticOpaqueMVar (← mkArrow realized (mkConst ``False)) (← g.getTag)
  let dom ← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, ctx]
  g.assign (← withLocalDeclD `h dom fun h => do mkLambdaFVars #[h] (mkApp leaf (← toNormal h)))
  return leaf.mvarId!

/-- The constructors that make a lemma from its proof, each with its certificate, which takes the
same arguments. -/
private def lemmaConstructors : List (Name × Name) :=
  [(`Tamalean.Engine.ReusableLemma.ofHolds, `Tamalean.Engine.ReusableLemma.ofHolds_holds),
    (`Tamalean.Engine.ReusableLemma.ofModuloHolds, `Tamalean.Engine.ReusableLemma.ofModuloHolds_holds),
    (`Tamalean.Engine.ReusableLemma.ofTextbook, `Tamalean.Engine.ReusableLemma.ofTextbook_holds)]

/-- A proof that the lemma `e` holds, from an instance of `CertifiedLemma` or from the constructor
it is made by (`lemmaConstructors`), unfolding its definition at most `fuel` times. -/
private partial def lemmaCertificate? (e : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  let inst? ← synthInstance? (← mkAppM `Tamalean.Metatheory.CertifiedLemma #[e])
  if inst?.isSome then
    return some (← mkAppOptM `Tamalean.Metatheory.CertifiedLemma.holds
      #[none, none, none, none, some e, inst?])
  let f := e.getAppFn
  let cert? := lemmaConstructors.find? (some ·.1 == f.constName?)
  if let some (_, cert) := cert? then
    return some (mkAppN (.const cert f.constLevels!) e.getAppArgs)
  if fuel == 0 then return none
  (← unfoldDefinition? e).elim (pure none) fun e' => lemmaCertificate? e'.headBeta (fuel - 1)

/-- A proof that the lemma `e` holds on the traces `NR` keeps, from an instance of
`CertifiedLemmaOn` or from the constructor `ReusableLemma.ofHoldsNonRedundant`, unfolding its
definition at most `fuel` times. -/
private partial def lemmaCertificateOn? (NR e : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  let inst? ← synthInstance? (← mkAppM `Tamalean.Metatheory.CertifiedLemmaOn #[NR, e])
  if inst?.isSome then
    return some (← mkAppOptM `Tamalean.Metatheory.CertifiedLemmaOn.holdsOn
      #[none, none, none, none, some NR, some e, inst?])
  let f := e.getAppFn
  if f.isConstOf `Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant then
    return some (mkAppN (.const `Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant_holdsOn
      f.constLevels!) e.getAppArgs)
  if fuel == 0 then return none
  (← unfoldDefinition? e).elim (pure none) fun e' => lemmaCertificateOn? NR e'.headBeta (fuel - 1)

/-- **The certificate of a lemma** `L`, a proof of `L.Holds`: an instance of `CertifiedLemma`
for `L`, or, for `L` or its definition unfolded to a constructor that makes a lemma from its proof
(`lemmaConstructors`), that constructor's certificate.  A lemma that holds on the traces the
criteria keep only (`ReusableLemma.HoldsOn`) has none, and the error says where it is seeded. -/
def lemmaCertificate (L : Expr) : MetaM Expr := do
  let some pf ← lemmaCertificate? L 8 | do
    -- a lemma over the traces some criteria keep: any set of traces of its signature
    let lArgs := (← whnfR (← inferType L)).getAppArgs
    let NR ← mkFreshExprMVar
      (← mkArrow (mkApp2 (mkConst `Tamalean.Metatheory.GDetailedTrace) lArgs[0]! lArgs[1]!)
        (mkSort .zero))
    if (← lemmaCertificateOn? NR L 8).isSome then
      throwError "reuse: the lemma{indentExpr L}\nholds only on the traces some redundancy \
        criteria keep (`ReusableLemma.HoldsOn`), and `with` seeds lemmas that hold on every \
        trace.  Seed it with `with_nonredundant` in `certify` or `certify_leaf`, or with \
        `reuse_nonredundant`, which refute over the traces the criteria keep, or refine a table \
        by its theorem (`source_table with [thm]`); `certify_all_traces`, which refutes over \
        every trace, cannot use it, nor can a goal `refute_enter` entered over every trace."
    throwError "reuse: no certificate for the lemma{indentExpr L}\n\
      Make it with `ReusableLemma.ofTextbook` from its proof against the textbook attacker \
      (`ofModuloHolds` or `ofHolds` from one against the registry's), or register \
      `instance : CertifiedLemma <lemma> := ⟨<proof that it holds>⟩`."
  -- the certificate of the unfolded lemma, stated for `L`
  mkExpectedTypeHint pf (← mkAppM `Tamalean.Engine.ReusableLemma.Holds #[L])

/-- **The certificate of a lemma** `L` **over the traces the criteria `R` keep**, a proof of
`L.HoldsOn R.NonRedundant`: an instance of `CertifiedLemmaOn`, the certificate of
`ReusableLemma.ofHoldsNonRedundant`, or the certificate of a lemma that holds on every trace
(`ReusableLemma.Holds.holdsOn`).  A lemma proved over the traces other criteria keep is
refused. -/
def lemmaCertificateOn (R L : Expr) : MetaM Expr := do
  let NR ← mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundant #[R]
  let want ← mkAppM `Tamalean.Engine.ReusableLemma.HoldsOn #[NR, L]
  -- over no criteria, that is, over every trace, a lemma that holds on every trace only
  if ← isNoCriteria R then
    if let some pf ← lemmaCertificate? L 8 then
      return ← mkExpectedTypeHint (← mkAppM `Tamalean.Engine.ReusableLemma.Holds.holdsOn #[pf, NR])
        want
    throwError "reuse: the lemma{indentExpr L}\nis seeded as one that holds on the traces the \
      criteria keep, and this goal is refuted over every trace (`refute_enter` entered it so): \
      it takes a lemma that holds on every trace, seeded with `with` or `reuse` (`ofHolds`, \
      `ofModuloHolds`, `ofTextbook`)."
  let pf ← match ← lemmaCertificateOn? NR L 8 with
    | some pf => pure pf
    | none => match ← lemmaCertificate? L 8 with
      | some pf => mkAppM `Tamalean.Engine.ReusableLemma.Holds.holdsOn #[pf, NR]
      | none => throwError "reuse: no certificate for the lemma{indentExpr L}\n\
          Make it with `ReusableLemma.ofHoldsNonRedundant` from its proof over the traces the \
          criteria keep, or as a lemma that holds on every trace (`with`)."
  unless ← isDefEq (← inferType pf) want do
    throwError "reuse: the lemma{indentExpr L}\nholds on the traces other criteria keep than \
      those this goal is refuted over{indentExpr R}"
  mkExpectedTypeHint pf want

/-- The lemmas seeded into a leaf, of the `with` clause and of the `with_nonredundant` clause,
which a report's solved check exempts. -/
def elabSeededLemmas (registry : Expr) (lemmasStx? nrLemmasStx? : Option Syntax) :
    TacticM Expr := do
  let lemmas ← elabLemmas registry lemmasStx?
  match nrLemmasStx? with
  | some stx =>
      mkAppM ``List.append #[lemmas, ← elabLemmas registry (some stx) "with_nonredundant"]
  | none => pure lemmas

/-- Seed every lemma of `lemmasExpr` into the current refutation goal: each is added as a
formula constraint, its variables moved above the context's (`ReusableLemma.seed`, with the
lemma's certificate).  A lemma the context already holds (`ReusableLemma.seededIn`) is
skipped.  With `nonRedundant`, the lemmas hold on the traces the goal's criteria keep
(`ReusableLemma.seedOn`, with `hnonredundant` and `lemmaCertificateOn`): a goal over every trace
has no such hypothesis, and is refused. -/
def seedLemmasCore (lemmasExpr : Expr) (nonRedundant : Bool := false) : TacticM Unit := do
  let lemmas ← peelList lemmasExpr
  for L in lemmas do
    let g ← getMainGoal
    g.withContext do
      let (_sig, registry, dt, ctx) ← parseInteractiveGoal g
      -- compiled; a lemma that cannot be evaluated is seeded
      if (← try evalBool (← mkAppM ``ReusableLemma.seededIn #[L, ctx]) catch _ => pure false)
      then return
      let (htr, hfu) ← recoverTraceHyps
      let natOf (e : Expr) : MetaM Nat := do
        match ← Lean.Meta.getNatValue? (← kernelWhnf e) with
        | some n => return n
        | none => throwError "reuse: could not evaluate a context ceiling{indentExpr e}"
      let offM ← natOf (← mkAppM ``ctxTermCeil #[ctx])
      let offT ← natOf (← mkAppM ``ctxSlotCeil #[ctx])
      let seeded ← mkAppM ``ReusableLemma.seeded #[L, mkNatLit offM, mkNatLit offT]
      let newCtx ← mkAppM ``List.cons #[← mkAppM ``Constraint.formula #[seeded], ctx]
      let m ← mkFreshExprSyntheticOpaqueMVar
        (← mkArrow (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, newCtx])
          (mkConst ``False))
      if nonRedundant then
        let some (R, hn) ← nonRedundantHyp? ((← getLCtx).getFVarIds)
          | throwError "reuse: the lemmas of `with_nonredundant` hold on the traces the \
              criteria keep, and this goal is refuted over every trace (`certify_all_traces`)"
        g.assign (← mkAppM `Tamalean.Engine.ReusableLemma.seedOn
          #[L, ← lemmaCertificateOn R L, mkNatLit offM, mkNatLit offT, .fvar htr, .fvar hfu,
            .fvar hn, m])
      else
        g.assign (← mkAppM `Tamalean.Engine.ReusableLemma.seed
          #[L, ← lemmaCertificate L, mkNatLit offM, mkNatLit offT, .fvar htr, .fvar hfu, m])
      replaceMainGoal [m.mvarId!]

/-- `reuse lemmas` — seed proved lemmas (a list of `ReusableLemma`s) into the current
refutation goal, for `instantiate` steps and the search to use. -/
elab "reuse " lemmasStx:term : tactic => do
  let g ← getMainGoal
  let lemmasExpr ← g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    refuseRestricted "reuse" registry (some lemmasStx) "reuse"
    elabLemmas registry (some lemmasStx) "reuse"
  seedLemmasCore lemmasExpr

/-- `reuse_nonredundant lemmas` — `reuse` for lemmas that hold on the traces the goal's criteria
keep (`ReusableLemma.HoldsOn`), such as a lemma about `KU` proved over them. -/
elab "reuse_nonredundant " lemmasStx:term : tactic => do
  let g ← getMainGoal
  let lemmasExpr ← g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    refuseRestricted "reuse_nonredundant" registry (some lemmasStx) "reuse_nonredundant"
    elabLemmas registry (some lemmasStx) "reuse_nonredundant"
  seedLemmasCore lemmasExpr (nonRedundant := true)

/-- Seed the lemmas of a `with` clause (none without one) into the current refutation goal,
skipping those it already holds: the entry of `certify`, and of `certify_leaf` on a leaf. -/
def seedWithClause (lemmasStx? : Option Syntax) (nrLemmasStx? : Option Syntax := none) :
    TacticM Unit := do
  let g ← getMainGoal
  let lemmasExpr ← g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    elabLemmas registry lemmasStx?
  seedLemmasCore lemmasExpr
  -- the lemmas that hold on the traces the criteria keep, of a `with_nonredundant` clause
  if let some stx := nrLemmasStx? then
    let g ← getMainGoal
    let nrExpr ← g.withContext do
      let (_, registry, _, _) ← parseInteractiveGoal g
      elabLemmas registry (some stx) "with_nonredundant"
    seedLemmasCore nrExpr (nonRedundant := true)

/-- Fold `List.forall_mem_cons` from the right to package the proofs `pfs[i] : P elems[i]` into
the membership form `∀ x ∈ elems, P x`, for a predicate `P` over `ty` and the literal list of
`elems`. -/
def mkMemForallOf (ty P : Expr) (elems pfs : Array Expr) : MetaM Expr := do
  let mut acc ← mkAppOptM ``List.forall_mem_nil #[some ty, some P]
  let mut tailList ← mkListLit ty []
  for i in [0:elems.size] do
    let idx := elems.size - 1 - i
    let hd := elems[idx]!
    let pair ← mkAppM ``And.intro #[pfs[idx]!, acc]
    let iff ← mkAppOptM ``List.forall_mem_cons #[some ty, some P, some hd, some tailList]
    acc ← mkAppM ``Iff.mpr #[iff, pair]
    tailList ← mkAppM ``List.cons #[hd, tailList]
  return acc

/-- Fold `List.forall_mem_cons` from the right to package per-successor proofs
`pfs[i] : CtxRealized registry dt litCtxs[i] → False` into the membership form
`∀ ctx' ∈ litCtxs, CtxRealized registry dt ctx' → False` that
`checkTree_sound`'s `hleaves` argument expects. -/
def mkMemForall (registry dt sig : Expr) (litCtxs pfs : Array Expr) : MetaM Expr := do
  let ctxTy ← mkAppM ``Ctx #[sig]
  let P ← withLocalDeclD `l ctxTy fun l => do
    mkLambdaFVars #[l]
      (← mkArrow (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, l])
        (mkConst ``False))
  mkMemForallOf ctxTy P litCtxs pfs

/-- **The proof of `chk = true` under `tamalean.check "native"`**, for `chk` a closed Boolean,
the check of what the search found (`what`: the check of a plan, `checkLeafPlan … = some leaves`
decided, or of a trace): compiled code evaluates `chk`, as `native_decide` does
(`Lean.Meta.nativeEqTrue`), and the axiom it adds records the result. -/
def nativeTrue (what : String) (chk : Expr) : MetaM Expr := do
  match ← nativeEqTrue `native_decide chk with
  | .success prf => return prf
  | .notTrue =>
      throwError "tamalean.check \"native\": compiled code rejects {what}; this is a search bug: \
        the kernel would reject it too"

/-- **A closed term cut into compiled auxiliary definitions**, for compiled code
(`tamalean.check "native"`).  The kernel and the compiler walk a term recursively and stop at
their recursion limits, so neither takes a plan nested deeper than that.  Every closed
application nested `depth` applications deep becomes an auxiliary definition of the same value,
compiled at once; a subterm the term shares is cut once.  The result unfolds to the term, so the
check it enters is the same check.  A proof is left whole: compiled code erases it, and a value
inside it (a rule's proof of validity as the kernel unfolded it) may call what has no compiled
code, the functional `f._f` of a structural recursion.  Each definition is charged its own
heartbeats, as a declaration of its own is, not the goal's declaration's
(`Leaf.mkAuxTheoremOwnBudget` does so for the leaves' theorems).
With the term, the number of definitions. -/
partial def cutDeep (e : Expr) (depth : Nat := 32) : MetaM (Expr × Nat) := do
  let ((e', _), (_, n)) ← (go e).run ({}, 0)
  return (e', n)
where
  /-- The term with its deep subterms cut out, and how deep its applications are nested; the
  state is the subterms seen and the number of definitions. -/
  go (e : Expr) : StateRefT (Std.HashMap Expr (Expr × Nat) × Nat) MetaM (Expr × Nat) := do
    if let some r := (← get).1[e]? then return r
    let r ← match e with
      | .app .. => do
          let f := e.getAppFn
          -- the proof arguments, read where every constant is visible: a table's definitions
          -- are cut while they are exported
          let proofs ← if f.isConst then withoutExporting do
              pure ((← getFunInfoNArgs f e.getAppNumArgs).paramInfo.map (·.isProp))
            else pure #[]
          let mut args := #[]
          let mut d := 0
          for a in e.getAppArgs, i in [0:e.getAppNumArgs] do
            if proofs[i]?.getD false then
              args := args.push a
              continue
            let (a', da) ← go a
            args := args.push a'
            d := max d da
          let e' := mkAppN f args
          if d + 1 ≥ depth && !e'.hasLooseBVars && !e'.hasFVar && !e'.hasMVar &&
              !e'.hasLevelParam then
            modify fun (c, n) => (c, n + 1)
            pure (← auxDef e', 1)
          else
            pure (e', d + 1)
      | .mdata m b => do
          let (b', d) ← go b
          pure (.mdata m b', d)
      | _ => pure (e, 1)
    modify fun (c, n) => (c.insert e r, n)
    return r
  /-- `e` as an auxiliary definition, compiled now, as `nativeEqTrue` compiles its own. -/
  auxDef (e : Expr) : MetaM Expr := do
    let name ← mkAuxDeclName `_native_piece
    let heartbeats ← IO.getNumHeartbeats
    try
      let type ← inferType e
      withOptions (Elab.async.set · false) do
      withOptions (Compiler.compiler.postponeCompile.set · false) do
        addAndCompile <| .defnDecl
          { name, levelParams := [], type, value := e, hints := .abbrev, safety := .safe }
    finally IO.setNumHeartbeats heartbeats
    return mkConst name

/-- `cutDeep` of every term of `es`, with one cache, so that a subterm they share is cut once;
with the terms, the number of definitions. -/
def cutDeepAll (es : Array Expr) (depth : Nat := 32) : MetaM (Array Expr × Nat) := do
  let (rs, (_, n)) ← (es.mapM fun e => (·.1) <$> cutDeep.go depth e).run ({}, 0)
  return (rs, n)

/-- **`pf` with its checks by evaluation made by compiled code** (`tamalean.check "native"`):
each argument `Eq.refl true` of an application in `pf`, a proof of `b = true` that the kernel
would evaluate, proved by compiled code instead (`nativeTrue`), its type `b = true` read off the
function it is applied to.  The proofs by a trace (`Witness.Tactic.closeWithWitness` and its
forms) take their checks so. -/
partial def nativeChecks (what : String) (pf : Expr) : MetaM Expr := do
  let fn := pf.getAppFn
  let args := pf.getAppArgs
  if args.isEmpty then return pf
  let mut out := #[]
  for a in args do
    if a.isAppOfArity ``Eq.refl 2 && a.appFn!.appArg!.isConstOf ``Bool &&
        a.appArg!.isConstOf ``Bool.true then
      let .forallE _ dom _ _ ← whnf (← inferType (mkAppN fn out))
        | throwError "tamalean.check \"native\": no premise for a check of {what}"
      let some (_, b, _) := dom.eq?
        | throwError "tamalean.check \"native\": a check of {what} is no \
            equation{indentExpr dom}"
      out := out.push (← nativeTrue what b)
    else
      out := out.push (← nativeChecks what a)
  return mkAppN fn out

/-! ## Rebuilding the search's answers as terms

A transported `LeafPlanD` (or `RedD`, `FactD`, a context) is decoded **here**, in the elaborator,
into a literal `LeafPlan Sig`.  Decoding inside the checked expression instead would hand the
kernel a suspended computation rather than a value, and every structural inspection
`checkLeafPlan` makes would re-reduce it.

Protocol symbols are the one part a meta-program cannot spell: the search names a symbol by its
position in one of the registry's tables (`symbolTableE`), and the term is the table's entry.  The
kernel evaluates each table once per tactic call, entry by entry and only as far as a lookup
needs (`symAt`), and not at all for a registry with a record (`RegistryRecord`), whose tables were
evaluated when the model was defined. -/

private def natE (n : Nat) : Expr := mkNatLit n

/-- A literal list of the terms `es`, of elements of type `ty`. -/
def listE (ty : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkAppN (mkConst ``List.cons [Level.zero]) #[ty, e, acc])
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- The symbol tables of a registry, for rebuilding what the search returns. -/
structure SymCtx where
  tacticName : String
  sig : Expr
  actionSig : Expr
  tsig : Expr
  funs : Expr
  facts : Expr
  actions : Expr
  /-- The registry's rules. -/
  rules : Expr
  /-- For each table tag (`symbolTableE`), the entries the kernel has evaluated so far, in order,
  and the rest of the table, still to evaluate (`none`: the entries are the whole table). -/
  peeled : IO.Ref (Std.HashMap Nat (Array Expr × Option Expr))

/-- The entry at position `i` of the table `tbl`, whose tag is `tag`: the term of the symbol the
search names by `i`.  The kernel evaluates the table one entry after the other, as far as `i`, and
the entries stay in `sc` for the later lookups of the call. -/
private def symAt (sc : SymCtx) (tag : Nat) (tbl : Expr) (i : Nat) : MetaM Expr := do
  let (known, rest?) := (← sc.peeled.get)[tag]?.getD (#[], some tbl)
  if h : i < known.size then return known[i]
  let mut known := known
  let mut rest? := rest?
  while known.size ≤ i do
    let some rest := rest? | break
    match_expr ← kernelWhnf rest with
    | List.cons _ hd tl => known := known.push hd; rest? := some tl
    | List.nil _ => rest? := none
    | _ => throwError "{sc.tacticName}: the kernel's evaluation of a symbol table of the \
        registry gets stuck at{indentExpr rest}"
  sc.peeled.modify (·.insert tag (known, rest?))
  match known[i]? with
  | some e => return e
  | none => throwError "{sc.tacticName}: symbol {i} is not in the registry's table"

private def timeE (n : Nat) : Expr := mkApp (mkConst ``TimeMetaId.mk) (natE n)
private def termIdE (n : Nat) : Expr := mkApp (mkConst ``TermMetaId.mk) (natE n)
/-- The type of the variables of a ground term, and of a pattern. -/
private def groundE : Expr := mkConst ``Empty
private def metaE : Expr := mkConst ``TermMetaId

private partial def termE (sc : SymCtx) : Checker.TermD → MetaM Expr
  | .fresh n => return mkAppN (mkConst ``GTerm.fresh) #[sc.tsig, groundE, natE n]
  | .const s => return mkAppN (mkConst ``GTerm.const) #[sc.tsig, groundE, mkStrLit s]
  | .func f args => do
      let fE ← symAt sc 0 sc.funs f
      let asE ← args.mapM (termE sc)
      return mkAppN (mkConst ``GTerm.func)
        #[sc.tsig, groundE, fE, listE (mkApp2 (mkConst ``GTerm) sc.tsig groundE) asE]

/-- A term pattern the search returns, rebuilt as a literal term. -/
partial def patE (sc : SymCtx) : Checker.PatD → MetaM Expr
  | .metaVar n => return mkAppN (mkConst ``GTerm.metaVar) #[sc.tsig, metaE, termIdE n]
  | .fresh n => return mkAppN (mkConst ``GTerm.fresh) #[sc.tsig, metaE, natE n]
  | .const s => return mkAppN (mkConst ``GTerm.const) #[sc.tsig, metaE, mkStrLit s]
  | .func f args => do
      let fE ← symAt sc 0 sc.funs f
      let asE ← args.mapM (patE sc)
      return mkAppN (mkConst ``GTerm.func)
        #[sc.tsig, metaE, fE, listE (mkApp (mkConst ``GTermPattern) sc.tsig) asE]

private def patsE (sc : SymCtx) (ps : List Checker.PatD) : MetaM Expr := do
  return listE (mkApp (mkConst ``GTermPattern) sc.tsig) (← ps.mapM (patE sc))

private def factE (sc : SymCtx) : Checker.FactD → MetaM Expr
  | .In t => do return mkAppN (mkConst ``GFact.In) #[sc.sig, metaE, ← patE sc t]
  | .Out t => do return mkAppN (mkConst ``GFact.Out) #[sc.sig, metaE, ← patE sc t]
  | .Fr t => do return mkAppN (mkConst ``GFact.Fr) #[sc.sig, metaE, ← patE sc t]
  | .KD t => do return mkAppN (mkConst ``GFact.KD) #[sc.sig, metaE, ← patE sc t]
  | .KU t => do return mkAppN (mkConst ``GFact.KU) #[sc.sig, metaE, ← patE sc t]
  | .K t => do return mkAppN (mkConst ``GFact.K) #[sc.sig, metaE, ← patE sc t]
  | .proto s args => do
      return mkAppN (mkConst ``GFact.ProtoFact)
        #[sc.sig, metaE, ← symAt sc 1 sc.facts s, ← patsE sc args]

private def actE (sc : SymCtx) : Checker.ActD → MetaM Expr
  | .fresh t => do return mkAppN (mkConst ``GAction.Fresh) #[sc.actionSig, metaE, ← patE sc t]
  | .k t => do return mkAppN (mkConst ``GAction.K) #[sc.actionSig, metaE, ← patE sc t]
  | .ku t => do return mkAppN (mkConst ``GAction.KU) #[sc.actionSig, metaE, ← patE sc t]
  | .proto a args => do
      return mkAppN (mkConst ``GAction.ProtoAction)
        #[sc.actionSig, metaE, ← symAt sc 2 sc.actions a, ← patsE sc args]

private def atomE (sc : SymCtx) : Checker.AtomD → MetaM Expr
  | .action A i => do
      return mkAppN (mkConst ``FormulaAtom.action) #[sc.sig, ← actE sc A, timeE i]
  | .tLt a b => return mkAppN (mkConst ``FormulaAtom.tLt) #[sc.sig, timeE a, timeE b]
  | .tEq a b => return mkAppN (mkConst ``FormulaAtom.tEq) #[sc.sig, timeE a, timeE b]
  | .mEq a b => do
      return mkAppN (mkConst ``FormulaAtom.mEq) #[sc.sig, ← patE sc a, ← patE sc b]

private def sortE : Nat → Expr
  | 0 => mkConst ``VarSort.msg
  | 1 => mkConst ``VarSort.fresh
  | _ => mkConst ``VarSort.pub

private partial def fmlE (sc : SymCtx) : Checker.FmlD → MetaM Expr
  | .tt => return mkApp (mkConst ``NNFFormula.tt) sc.sig
  | .ff => return mkApp (mkConst ``NNFFormula.ff) sc.sig
  | .atom pos a => do
      return mkAppN (mkConst ``NNFFormula.atom)
        #[sc.sig, mkConst (if pos then ``Bool.true else ``Bool.false), ← atomE sc a]
  | .and f g => do
      return mkAppN (mkConst ``NNFFormula.and) #[sc.sig, ← fmlE sc f, ← fmlE sc g]
  | .or f g => do
      return mkAppN (mkConst ``NNFFormula.or) #[sc.sig, ← fmlE sc f, ← fmlE sc g]
  | .allM s x f => do
      return mkAppN (mkConst ``NNFFormula.allM) #[sc.sig, sortE s, termIdE x, ← fmlE sc f]
  | .exM s x f => do
      return mkAppN (mkConst ``NNFFormula.exM) #[sc.sig, sortE s, termIdE x, ← fmlE sc f]
  | .allT i f => do
      return mkAppN (mkConst ``NNFFormula.allT) #[sc.sig, timeE i, ← fmlE sc f]
  | .exT i f => do
      return mkAppN (mkConst ``NNFFormula.exT) #[sc.sig, timeE i, ← fmlE sc f]

private def redE (sc : SymCtx) : Checker.RedD → MetaM Expr
  | .freshUnique n => do
      return mkAppN (mkConst ``Reduction.freshUnique) #[sc.sig, ← patE sc n]
  | .openExistsAction f => do
      return mkAppN (mkConst ``Reduction.openExistsAction) #[sc.sig, ← fmlE sc f]
  | .decomposeFormula f => do
      return mkAppN (mkConst ``Reduction.decomposeFormula) #[sc.sig, ← fmlE sc f]
  | .rewriteObserved A s d => do
      return mkAppN (mkConst ``Reduction.rewriteObserved)
        #[sc.sig, ← actE sc A, ← patE sc s, ← patE sc d]
  | .decomposeTermEq a b => do
      return mkAppN (mkConst ``Reduction.decomposeTermEq) #[sc.sig, ← patE sc a, ← patE sc b]
  | .openExistsFormula f => do
      return mkAppN (mkConst ``Reduction.openExistsFormula) #[sc.sig, ← fmlE sc f]
  | .chainUnique A n chain off => do
      let cs ← chain.mapM (factE sc)
      return mkAppN (mkConst ``Reduction.chainUnique)
        #[sc.sig, ← actE sc A, ← patE sc n,
          listE (mkApp (mkConst ``GFactPattern) sc.sig) cs, natE off]
  | .splitEq a b => do
      return mkAppN (mkConst ``Reduction.splitEq) #[sc.sig, termIdE a, termIdE b]
  | .consumerCollide n chain off => do
      let cs ← chain.mapM (factE sc)
      return mkAppN (mkConst ``Reduction.consumerCollide)
        #[sc.sig, ← patE sc n, listE (mkApp (mkConst ``GFactPattern) sc.sig) cs, natE off]
  | .splitAtoms l r => do
      return mkAppN (mkConst ``Reduction.splitAtoms) #[sc.sig, ← patE sc l, ← patE sc r]
  | .instantiate φ σ ρ => do
      let patTy := mkApp (mkConst ``GTermSignature.GTermPattern) sc.tsig
      let bindTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TermMetaId) patTy
      let slotTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TimeMetaId) (mkConst ``TimeMetaId)
      let σE ← σ.mapM fun (m, p) => do
        return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TermMetaId) patTy (termIdE m)
          (← patE sc p)
      let ρE := ρ.map fun (i, s) =>
        mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TimeMetaId) (mkConst ``TimeMetaId)
          (timeE i) (timeE s)
      return mkAppN (mkConst ``Reduction.instantiate)
        #[sc.sig, ← fmlE sc φ, listE bindTy σE, listE slotTy ρE]
  | .openExistsMsg φ => do
      return mkAppN (mkConst ``Reduction.openExistsMsg) #[sc.sig, ← fmlE sc φ]
  | .kuImplicit t j => do
      return mkAppN (mkConst ``Reduction.kuImplicit) #[sc.sig, ← patE sc t, timeE j]
  | .kuUnique t i j => do
      return mkAppN (mkConst ``Reduction.kuUnique) #[sc.sig, ← patE sc t, timeE i, timeE j]
  | .kdUnique t i j => do
      return mkAppN (mkConst ``Reduction.kdUnique) #[sc.sig, ← patE sc t, timeE i, timeE j]
  | .kdBeforeKu t i j => do
      return mkAppN (mkConst ``Reduction.kdBeforeKu) #[sc.sig, ← patE sc t, timeE i, timeE j]
  | .splitNotBefore i j =>
      return mkAppN (mkConst ``Reduction.splitNotBefore) #[sc.sig, timeE i, timeE j]
  | .injectiveEdge s k t l j =>
      return mkAppN (mkConst ``Reduction.injectiveEdge)
        #[sc.sig, timeE s, natE k, timeE t, natE l, timeE j]
  | .injectiveMono i l j l' p =>
      return mkAppN (mkConst ``Reduction.injectiveMono)
        #[sc.sig, timeE i, natE l, timeE j, natE l', natE p]
  | .chainStep s k t l =>
      return mkAppN (mkConst ``Reduction.chainStep) #[sc.sig, timeE s, natE k, timeE t, natE l]
  | .constructionNormal s =>
      return mkAppN (mkConst ``Reduction.constructionNormal) #[sc.sig, timeE s]
  | .substituteSlot s t =>
      return mkAppN (mkConst ``Reduction.substituteSlot) #[sc.sig, timeE s, timeE t]
  | .nodeEq s t => return mkAppN (mkConst ``Reduction.nodeEq) #[sc.sig, timeE s, timeE t]
  | .solvePremise t l =>
      return mkAppN (mkConst ``Reduction.solvePremise) #[sc.sig, timeE t, natE l]
  | .solveAction s A => do
      return mkAppN (mkConst ``Reduction.solveAction) #[sc.sig, timeE s, ← actE sc A]
  | .edgeUnique e₁ e₂ =>
      let edgeE := fun (e : Nat × Nat × Nat × Nat) =>
        mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TimeMetaId)
          (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat)
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TimeMetaId) (mkConst ``Nat)))
          (timeE e.1)
          (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat)
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TimeMetaId) (mkConst ``Nat))
            (natE e.2.1)
            (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TimeMetaId) (mkConst ``Nat)
              (timeE e.2.2.1) (natE e.2.2.2)))
      return mkAppN (mkConst ``Reduction.edgeUnique) #[sc.sig, edgeE e₁, edgeE e₂]
  | .variants l r => do
      return mkAppN (mkConst ``Reduction.variants) #[sc.sig, ← patE sc l, ← patE sc r]
  | .irreducibleEq l r p q => do
      return mkAppN (mkConst ``Reduction.irreducibleEq)
        #[sc.sig, ← patE sc l, ← patE sc r, ← patE sc p, ← patE sc q]
  | .substitute x t pos => do
      return mkAppN (mkConst ``Reduction.substitute) #[sc.sig, termIdE x, ← patE sc t, mkNatLit pos]
  | .solveFor l r x t => do
      return mkAppN (mkConst ``Reduction.solveFor)
        #[sc.sig, ← patE sc l, ← patE sc r, termIdE x, ← patE sc t]
  | .splitGroupAtoms l r u v => do
      return mkAppN (mkConst ``Reduction.splitGroupAtoms)
        #[sc.sig, ← patE sc l, ← patE sc r, ← patE sc u, ← patE sc v]
  | .nameTerm fresh t => do
      let cond := if fresh then ``GTermCondition.isFresh else ``GTermCondition.isConst
      return mkAppN (mkConst ``Reduction.nameTerm)
        #[sc.sig, mkAppN (mkConst cond) #[sc.tsig, ← patE sc t]]
  | .changeVar x f t => do
      return mkAppN (mkConst ``Reduction.changeVar)
        #[sc.sig, termIdE x, ← symAt sc 0 sc.funs f, ← patE sc t]
  | .root l r a b g => do
      return mkAppN (mkConst ``Reduction.root)
        #[sc.sig, ← patE sc l, ← patE sc r, ← patE sc a, ← patE sc b, natE g]
  | .defVariants x t => do
      return mkAppN (mkConst ``Reduction.defVariants) #[sc.sig, termIdE x, ← patE sc t]
  | .sortVariants fresh t => do
      let cond := if fresh then ``GTermCondition.isFresh else ``GTermCondition.isConst
      return mkAppN (mkConst ``Reduction.sortVariants)
        #[sc.sig, mkAppN (mkConst cond) #[sc.tsig, ← patE sc t]]

private def namedCloserE : NamedCloser → Expr
  | .syntactic => mkConst ``NamedCloser.syntactic
  | .clashEquation => mkConst ``NamedCloser.clashEquation
  | .openContra => mkConst ``NamedCloser.openContra
  | .sortedClash => mkConst ``NamedCloser.sortedClash
  | .atomDistinct => mkConst ``NamedCloser.atomDistinct
  | .timeGuard => mkConst ``NamedCloser.timeGuard
  | .order => mkConst ``NamedCloser.order
  | .cyclic => mkConst ``NamedCloser.cyclic
  | .slotEq => mkConst ``NamedCloser.slotEq
  | .adjacent => mkConst ``NamedCloser.adjacent
  | .occurs => mkConst ``NamedCloser.occurs
  | .sortConflict => mkConst ``NamedCloser.sortConflict
  | .freshTwice => mkConst ``NamedCloser.freshTwice
  | .pattern k => mkApp (mkConst ``NamedCloser.pattern) (natE k)
  | .irreducibleHead => mkConst ``NamedCloser.irreducibleHead
  | .variantSort => mkConst ``NamedCloser.variantSort
  | .irreducible => mkConst ``NamedCloser.irreducible
  | .groupConflict => mkConst ``NamedCloser.groupConflict
  | .atomConflict => mkConst ``NamedCloser.atomConflict
  | .last => mkConst ``NamedCloser.last

/-- The positions a leaf hinted to a reflected closer names, as a literal list. -/
private def positionsE (keep : List Nat) : Expr :=
  listE (mkConst ``Nat) (keep.map natE)

private def leafHintE : LeafHint → Expr
  | .lean => mkConst ``LeafHint.lean
  | .closer c keep => mkApp2 (mkConst ``LeafHint.closer) (namedCloserE c) (positionsE keep)

/-- A plan with explicit leaves the search returns, rebuilt as a literal term. -/
partial def leafPlanE (sc : SymCtx) : Checker.LeafPlanD → MetaM Expr
  | .leaf h => return mkApp2 (mkConst ``LeafPlan.leaf) sc.sig (leafHintE h)
  | .reduce r cases => do
      let cs ← cases.mapM (leafPlanE sc)
      return mkAppN (mkConst ``LeafPlan.reduce)
        #[sc.sig, ← redE sc r, listE (mkApp (mkConst ``LeafPlan) sc.sig) cs]

/-- The symbol tables of `registry`, for rebuilding what the search returns; `tacticName` names
the tactic in errors.  The tables of a registry with a record (`registryRecord?`) start out
evaluated. -/
def mkSymCtx (tacticName : String) (sig registry : Expr) : MetaM SymCtx := do
  let actionSig := mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig
  let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature) actionSig
  let mut peeled : Std.HashMap Nat (Array Expr × Option Expr) := {}
  if let some r ← registryRecord? registry then
    for tables in r.tables, tag in [0:r.tables.size] do
      if let some entries := tables then peeled := peeled.insert tag (entries, none)
  let carrier ← carrierE registry
  let inst ← destructorsE registry
  return {
    tacticName, sig, actionSig, tsig
    funs := symbolTableE sig inst registry carrier 0
    facts := symbolTableE sig inst registry carrier 1
    actions := symbolTableE sig inst registry carrier 2
    rules := symbolTableE sig inst (← rulesRegistryE registry) carrier 3
    peeled := ← IO.mkRef peeled }

/-- A constraint the search returns, rebuilt as a literal term; the rule of a node is resolved in
the registry's rule table (`SymCtx.rules`). -/
def constraintE (sc : SymCtx) : Checker.ConstraintD → MetaM Expr
  | .formula φ => do return mkAppN (mkConst ``Constraint.formula) #[sc.sig, ← fmlE sc φ]
  | .isFresh t => do
      return mkAppN (mkConst ``Constraint.termCondition)
        #[sc.sig, mkAppN (mkConst ``GTermCondition.isFresh) #[sc.tsig, ← patE sc t]]
  | .isConst t => do
      return mkAppN (mkConst ``Constraint.termCondition)
        #[sc.sig, mkAppN (mkConst ``GTermCondition.isConst) #[sc.tsig, ← patE sc t]]
  | .node s rule inst => do
      let n := mkAppN (mkConst ``Tamalean.Engine.Refutation.Checker.Node.mk)
        #[sc.sig, ← symAt sc 3 sc.rules rule, ← patsE sc inst]
      return mkAppN (mkConst ``Constraint.node) #[sc.sig, timeE s, n]
  | .edge s k t l =>
      return mkAppN (mkConst ``Constraint.edge) #[sc.sig, timeE s, natE k, timeE t, natE l]
  | .chain s k t l =>
      return mkAppN (mkConst ``Constraint.chain) #[sc.sig, timeE s, natE k, timeE t, natE l]
  | .irreducible p => do
      return mkAppN (mkConst ``Constraint.irreducible) #[sc.sig, ← patE sc p]
  | .irreducibleAC p => do
      return mkAppN (mkConst ``Constraint.irreducibleAC) #[sc.sig, ← patE sc p]
  | .last s => return mkAppN (mkConst ``Constraint.last) #[sc.sig, timeE s]
  | .solved φ => do return mkAppN (mkConst ``Constraint.solved) #[sc.sig, ← fmlE sc φ]

/-- A context the search returns, rebuilt as a literal term for the kernel to evaluate on;
`tacticName` names the tactic in errors. -/
def ctxLiteral (tacticName : String) (sig registry : Expr) (ctx : List Checker.ConstraintD) :
    MetaM Expr := do
  let sc ← mkSymCtx tacticName sig registry
  return listE (mkApp (mkConst ``Constraint) sig) (← ctx.mapM (constraintE sc))

/-! ## Closing a leaf with a plan whose leaves are explicit -/

/-- A leaf of a plan in Lean's context, as a goal (`leafPlanProof`): `CtxRealized registry dt part
→ False` for the part of the leaf its proof reads, with the test of the search that judged the
leaf closed (`none`: a leaf of a plan given by hand that no test closes) and its position. -/
structure LeafGoal where
  goal : MVarId
  reason : Option NamedCloser
  index : Nat

/-- **The kernel evaluates the Boolean `e` to `true`**, with the time it takes, in milliseconds:
its reducer alone, with no fallback (`kernelWhnf` has one). -/
def kernelAccepts (e : Expr) : MetaM (Bool × Nat) := do
  let t₀ ← IO.monoMsNow
  -- not charged to the elaborator's heartbeats, as `kernelWhnf` is not
  let heartbeats ← IO.getNumHeartbeats
  let ok ← try
      match Kernel.whnf (← getEnv) (← getLCtx) e with
      | .ok v => pure (v.isConstOf ``Bool.true)
      | .error _ => pure false
    finally IO.setNumHeartbeats heartbeats
  let t₁ ← IO.monoMsNow
  return (ok, t₁ - t₀)

/-- What the kernel checks a plan with (`leafPlanProof`): the registry's normalizer `C`
(`carrierE`), its evidence `E`, the criteria `R` the leaf was entered over (no criteria over every
trace) with their evidence `ev`, and the data the checker reads from them, `D`. -/
structure CheckerArgs where
  C : Expr
  E : Expr
  R : Expr
  ev : Expr
  D : Expr

/-- The `CheckerArgs` of a leaf entered over the traces the criteria `criteria?` keep
(`leafPlanProof`); `none`: over every trace. -/
def checkerArgs (sig registry : Expr) (criteria? : Option Expr) : MetaM CheckerArgs := do
  -- the registry's evidence, which the checker reads (`RegistryEvidence`)
  let E ← synthInstance (← mkAppMI ``RegistryEvidence #[registry])
  let C ← carrierE registry
  let noCriteria ← mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.none
    #[none, none, some registry, none]
  let R := criteria?.getD noCriteria
  let ev ← synthInstance (← mkAppM `Tamalean.Metatheory.Refutation.Checker.ReductionEvidence #[R])
  let D := mkAppN (mkConst `Tamalean.Metatheory.RedundancyCriteria.checkerData)
    #[sig, ← destructorsE registry, registry, C, R, ev]
  return { C, E, R, ev, D }

/-- **A registry's graph sources, as a plan with them is checked** (`graphSources?`): the sources,
the traces the certificate is over, and the certificate, a proof of
`∀ g ∈ sources, g.ExtendsOn registry NR`. -/
structure GraphData where
  sources : Expr
  NR : Expr
  cert : Expr
  /-- For sources certified over a smaller set of traces than the criteria's (a table refined
  under restrictions, `NR = R.NonRedundantUnder Rs`), the proof that the leaf's trace is in it,
  in the leaf's context; the plan is then checked through `checkTree_sound`. -/
  hnr? : Option Expr := none

/-- **The handwritten graph sources of a `using` clause**, elaborated at the type of the registry's
graph sources, `List (GraphSource sig)`; `none` without the clause.  Resolution is **per
invocation**: a `using` on `refute_enter` is not remembered by later steps, which repeat it. -/
def elabUsing (sig : Expr) (usingStx? : Option Syntax) : TacticM (Option Expr) :=
  usingStx?.mapM fun stx => do
    let ty ← mkAppM ``List #[mkApp (mkConst ``GraphSource) sig]
    instantiateMVars (← Lean.Elab.Tactic.elabTerm stx (some ty))

/-- The traces a plan over the criteria `criteria?` is about, as a predicate on traces: those
`R.NonRedundant` keeps, or every trace (`none`). -/
private def tracesOf (registry : Expr) (criteria? : Option Expr) : MetaM Expr := do
  match criteria? with
  | some R => mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundant #[R]
  | none => do
      let (sig, D) ← registrySigInst registry
      let dtTy := mkApp2 (mkConst `Tamalean.Metatheory.GDetailedTrace) sig D
      withLocalDeclD `dt dtTy fun dt => mkLambdaFVars #[dt] (mkConst ``True)

/-- **The certificate of the graph sources `S` over the traces `NR` keeps**, a proof of
`∀ g ∈ S, g.ExtendsOn registry NR`: from their instance of `CertifiedGraphSources`
(`CertifiedGraphSources.extendsOnOn`), or, under criteria (`underCriteria`), of
`CertifiedGraphSourcesOn` for `NR`, each found as `findCertificate` finds a certificate; `none`
without one. -/
private def graphCertificate? (registry NR S : Expr) (underCriteria : Bool) :
    MetaM (Option Expr) := do
  let ns := `Tamalean.Metatheory.Refutation.Checker
  if let some cert ← findCertificate (ns ++ `CertifiedGraphSources) S (pre := #[registry]) then
    return some (← mkAppOptM (ns ++ `CertifiedGraphSources.extendsOnOn)
      #[none, none, some registry, none, none, some S, some NR, some cert])
  if underCriteria then
    if let some cert ← findCertificate (ns ++ `CertifiedGraphSourcesOn) S
        (pre := #[registry, NR]) then
      return some (← mkAppOptM (ns ++ `CertifiedGraphSourcesOn.extendsOnOn)
        #[none, none, some registry, none, none, some S, some NR, some cert])
  return none

/-- **The certificate of the handwritten graph sources `S` of a `using` clause** over the traces
`NR` keeps (`graphCertificate?`), part by part of an appended list
(`GraphSource.extendsOn_append`).  A part without one is an error.  Over every trace
(`underCriteria = false`), a part certified only under the model's redundancy criteria
(`CertifiedGraphSourcesOn` for their non-redundant traces) is refused by name: a case it leaves
out may be the one a redundant trace takes. -/
partial def usingCertificate (tactic : String) (registry NR S : Expr) (underCriteria : Bool) :
    MetaM Expr := do
  if let some h ← graphCertificate? registry NR S underCriteria then return h
  if S.isAppOfArity ``HAppend.hAppend 6 then
    let args := S.getAppArgs
    return ← mkAppM `Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_append
      #[← usingCertificate tactic registry NR args[4]! underCriteria,
        ← usingCertificate tactic registry NR args[5]! underCriteria]
  unless underCriteria do
    if let some R ← modelCriteria? registry then
      let NRm ← mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundant #[R]
      let only ← (appendParts S).filterM fun part => do
        if (← graphCertificate? registry NRm part false).isSome then return false
        return (← graphCertificate? registry NRm part true).isSome
      unless only.isEmpty do
        throwError "{tactic}: these graph sources are certified only under the model's \
          redundancy criteria, that is, over its non-redundant traces \
          (`CertifiedGraphSourcesOn`):{MessageData.joinSep (only.toList.map (indentExpr ·)) ""}\n\
          `{tactic}` refutes this goal over every trace, where it takes sources certified over \
          every trace (`CertifiedGraphSources`): a case these sources leave out may be the one a \
          redundant trace takes.  Leave them out, or prove the lemma over non-redundant traces."
  throwError "{tactic}: no certificate for the graph sources{indentExpr S}\n\
    Handwritten graph sources need one: register `instance : CertifiedGraphSources registry \
    <sources> := ⟨<their certificates>⟩` for sources certified over every trace, or \
    `instance : CertifiedGraphSourcesOn registry <criteria>.NonRedundant <sources> := ⟨…⟩` for \
    sources certified over the traces the model's criteria keep."

/-- **The registry's sources under restrictions, for the current leaf** (`certify` only): where the
leaf has the hypothesis `hrestrictions : registry.RestrictionsHold Rs dt`, which `certify` gives a
goal under restrictions it enters with them on the trace (`enterBySeedOfRestricted?`,
`enterStepCases`), and the registry has a table refined under restrictions
(`DefaultGraphSourcesUnderRestrictions`) whose restrictions are among `Rs` (the kernel decides
`TraceFormula.restrictionsIn`): its sources, the traces they are certified over,
`R.NonRedundantUnder Rs'` for the table's restrictions `Rs'`, their certificate there
(`CertifiedGraphSourcesOn`), and the proof that the leaf's trace is among those traces
(`RedundancyCriteria.NonRedundantUnder.of`, from `hnonredundant` and `hrestrictions`).  `none`
otherwise: the leaf reads the registry's sources under its criteria, as every leaf did. -/
def restrictedGraphData? (registry R : Expr) : MetaM (Option GraphData) := do
  let cls := `Tamalean.Metatheory.Refutation.Checker.DefaultGraphSourcesUnderRestrictions
  unless (← getEnv).contains cls do return none
  -- the hypothesis `hrestrictions`
  let mut hyp? : Option (FVarId × Expr) := none
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOfArity `Tamalean.Engine.GRuleRegistry.RestrictionsHold 6 then
      hyp? := some (ldecl.fvarId, ty)
  let some (hr, hrTy) := hyp? | return none
  -- `@RestrictionsHold sig inst registry carrier Rs dt`, `inst` the destructors of `sig`
  let Rs := hrTy.getArg! 4
  let some inst ← synthInstance? (← mkAppOptM cls #[none, none, some registry, none])
    | return none
  let RsT ← withReducibleAndInstances <| whnf
    (← mkAppOptM (cls ++ `restrictions) #[none, none, some registry, none, some inst])
  let S ← mkAppOptM (cls ++ `sources) #[none, none, some registry, none, some inst]
  -- the table's restrictions are among the goal's
  let inE ← mkAppM `Tamalean.Spec.TraceFormula.restrictionsIn #[RsT, Rs]
  unless (← kernelWhnf inE).isConstOf ``Bool.true do return none
  let hin ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq inE (mkConst ``Bool.true))
  let NR ← mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder #[R, RsT]
  let some cert ← graphCertificate? registry NR S true | return none
  let (_, hn) ← recoverNonRedundantHyp
  let hnr ← mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder.of
    #[.fvar hn, hin, .fvar hr]
  return some { sources := S, NR, cert, hnr? := some hnr }

/-- **The graph sources a plan is checked with**: the handwritten ones of a `using` clause
(`using?`), with their certificate (`usingCertificate`), in front of the registry's.  Those are,
over the traces the criteria `R` of `criteria?` keep, the registry's
`DefaultGraphSourcesUnderCriteria`, else its `DefaultGraphSources`; over every trace (`none`), the
latter only.  With them, the sources' certificate over the traces the criteria keep (every trace
for `none`), a proof of `∀ g ∈ S, g.ExtendsOn registry NR` (`graphCertificate?`).  Over no
criteria (`isNoCriteria`) the sources are read as over every trace.  The sources for
the criteria are taken only where they are certified over `R`'s traces: a file that declares
criteria of its own for the model reads its sources over every trace.  A list without a
certificate is an error.  `none` where there are no graph sources, or the registry's list is
empty (a file that leaves a model's table out registers `⟨[]⟩`), without a `using` clause: the
plan is checked as without graph sources. -/
def graphSources? (tactic : String) (registry : Expr) (criteria? : Option Expr)
    (using? : Option Expr := none) (underRestrictions : Bool := false) :
    MetaM (Option GraphData) := do
  let NR ← tracesOf registry criteria?
  -- over no criteria (a lemma over every trace that `refute_enter` entered so), the sources
  -- certified over every trace only, as over every trace
  let criteria? ← match criteria? with
    | some R => if ← isNoCriteria R then pure none else pure (some R)
    | none => pure none
  -- the registry's: for the criteria, where they are certified over the traces these criteria
  -- keep (a file that declares other criteria than the model's keeps the sources over every
  -- trace), else over every trace
  let model? ← do
    let mut found : Option GraphData := none
    -- `certify` on a leaf with the restrictions on its trace: the table refined under them,
    -- without handwritten sources, which are certified over the criteria's traces
    if underRestrictions && using?.isNone then
      if let some R := criteria? then
        found ← restrictedGraphData? registry R
    if found.isNone && criteria?.isSome then
      if let some inst ← synthInstance? (← mkAppMI ``DefaultGraphSourcesUnderCriteria #[registry])
      then
        let S ← mkAppOptM ``DefaultGraphSourcesUnderCriteria.sources
          #[none, none, some registry, none, some inst]
        if let some h ← graphCertificate? registry NR S true then
          found := some { sources := S, NR := NR, cert := h }
    if found.isNone then
      if let some inst ← synthInstance? (← mkAppMI ``DefaultGraphSources #[registry]) then
        let S ← mkAppOptM ``DefaultGraphSources.sources
          #[none, none, some registry, none, some inst]
        let some h ← graphCertificate? registry NR S criteria?.isSome
          | throwError "{tactic}: no certificate for the graph sources{indentExpr S}\n\
              A plan that reads graph sources needs one: register \
              `instance : CertifiedGraphSources registry <sources> := ⟨<their certificates>⟩` \
              for sources certified over every trace, or `instance : CertifiedGraphSourcesOn \
              registry <criteria>.NonRedundant <sources> := ⟨…⟩` for sources certified under \
              the model's criteria."
        found := some { sources := S, NR := NR, cert := h }
    pure found
  -- a registry's empty list is no graph source
  let model? ← match model? with
    | some G =>
        if (← withReducibleAndInstances (whnf G.sources)).isAppOfArity ``List.nil 1 then
          pure none
        else pure (some G)
    | none => pure none
  -- the handwritten ones in front
  let some U := using? | return model?
  let hU ← usingCertificate tactic registry NR U criteria?.isSome
  match model? with
  | none => return some { sources := U, NR := NR, cert := hU }
  | some G =>
      let sources ← mkAppM ``HAppend.hAppend #[U, G.sources]
      let cert ← mkAppM `Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_append
        #[hU, G.cert]
      return some { sources, NR, cert }

/-- **The data a plan with graph sources is checked with**: `D` with the graph sources of `G`, as
`checkTree_sound` takes it. -/
def withGraphData (D : Expr) (G : GraphData) : MetaM Expr :=
  mkAppM ``CriteriaData.withGraphSources #[D, G.sources]

/-- **The data a leaf entered over the traces the criteria `R` keep is searched and checked
with**, as `certify`'s is: the data of the criteria (`withSearchOptions`), and the registry's
graph sources, its source table's entries among them, with the handwritten ones of a `using`
clause in front (`graphSources?`), over the traces they keep, which the search reads in `D` as the
kernel will. -/
structure LeafData where
  D : Expr
  graph? : Option GraphData

/-- **The registry's heuristic** (`DefaultHeuristic`, Tamarin's smart ranking unless the model
gives its own); or the built-in one `tamalean.heuristic` names, `none` for the search's own order,
which leaves the search's data as it is. -/
def defaultHeuristic? (registry : Expr) : MetaM (Option Expr) := do
  -- a built-in heuristic the option names, for measurements
  let sig := (← whnfR (← inferType registry)).getAppArgs[0]!
  match tamalean.heuristic.get (← getOptions) with
  | "oldestFirst" => return some (← mkAppOptM ``Heuristic.oldestFirst #[sig])
  | "fewestCases" => return some (← mkAppOptM ``Heuristic.fewestCases #[sig])
  | "reverse" => return some (← mkAppOptM ``Heuristic.reverse #[sig])
  | "tamarinSmart" => return some (← mkAppOptM ``Heuristic.tamarinSmart
      #[sig, none, registry, none,
        ← mkAppOptM ``Option.none #[← mkAppM ``TamarinRanking.GoalOracle #[sig]],
        mkConst ``Bool.true])
  | "tamarinS" => return some (← mkAppOptM ``Heuristic.tamarinS #[sig, none, registry, none])
  | "searchOrder" => return none
  | "" => pure ()
  | other => throwError "tamalean.heuristic: no built-in heuristic {other}"
  let some inst ← synthInstance? (← mkAppMI ``DefaultHeuristic #[registry]) | return none
  return some (← mkAppOptM ``DefaultHeuristic.heuristic #[none, none, registry, none, inst])

/-- **The heuristic `certify` runs with**: the one of its `ranked_by` clause, elaborated at the
signature `sig`, or else the registry's (`defaultHeuristic?`), for the lemma being proved, the
last component of the declaration's name.  For a step case (`induction`, `certify by_induction`)
the registry's too, as Tamarin ranks a step case as any system (`Heuristic.forInduction`); where it
is the search's own order, Tamarin's treatment of the hypothesis within it (`Heuristic.induction`).
`none` for the search's own order. -/
def certifyHeuristic? (sig registry : Expr) (rankedStx? : Option Syntax)
    (induction : Bool := false) : TacticM (Option Expr) := do
  let h? ← match rankedStx? with
    | some stx =>
        pure (some (← instantiateMVars
          (← elabTermEnsuringType stx (← mkAppM ``Heuristic #[sig]))))
    | none =>
        let d? ← defaultHeuristic? registry
        if induction then
          match d? with
          | some d => pure (some (← mkAppM ``Heuristic.forInduction #[d]))
          | none => pure (some (← mkAppOptM ``Heuristic.induction #[sig]))
        else pure d?
  let some h := h? | return none
  let decl? : Option Name ← Lean.Elab.Term.getDeclName?
  let name : String := ((decl?.bind fun n => n.components.getLast?).map (·.toString)).getD ""
  return some (← mkAppM ``Heuristic.forLemma #[h, mkStrLit name])

/-- The `LeafData` of a leaf entered over the traces the criteria `R` keep (`criteria? = some R`),
or over every trace (`none`), of `registry`, for `tactic`, with the handwritten graph sources
`using?` of a `using` clause (`elabUsing`).  With `underRestrictions` (`certify`), the registry's
table refined under restrictions where the leaf has them on its trace (`restrictedGraphData?`). -/
def leafData (tactic : String) (registry : Expr) (criteria? : Option Expr)
    (using? : Option Expr := none) (heuristic? : Option Expr := none)
    (underRestrictions : Bool := false) : MetaM LeafData := do
  let R ← match criteria? with
    | some R => pure R
    | none => mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.none #[none, none, some registry, none]
  let D ← withSearchData (← criteriaData R)
  let graph? ← graphSources? tactic registry criteria? using? underRestrictions
  let D ← match graph? with
    | some G => withGraphData D G
    | none => pure D
  -- the order the search takes its moves in: the one given, else the registry's
  let heuristic? ← match heuristic? with
    | some h => pure (some h)
    | none => defaultHeuristic? registry
  -- with the cases of the model's sources where the heuristic reads them
  let D ← match heuristic? with
    | some h => do
        let h ← mkAppM ``Tamalean.Engine.Refutation.Search.Heuristic.withSources #[registry, D, h]
        mkAppM ``CriteriaData.withHeuristic #[D, h]
    | none => pure D
  return { D, graph? }

/-- The `LeafData` of the current interactive leaf, entered over the traces the criteria of its
`hnonredundant` keep, with the handwritten graph sources `using?`: what the step tactics search
and check with.  The search runs with the registry's heuristic, or `heuristic?`. -/
def stepData (tactic : String) (registry : Expr) (using? : Option Expr := none)
    (heuristic? : Option Expr := none) : MetaM LeafData := do
  leafData tactic registry (some (← recoverNonRedundantHyp).1) using? heuristic?

/-- **A proof by `checkTree_sound`** of `CtxRealized registry dt ctx → False`, from the trace, the
proof that it is valid, the checker's arguments, the criteria with their hypothesis (`none`: over
every trace, the data of no criteria), the graph sources with the traces their certificate is over
and the certificate (`none`: no graph source), the proof that the trace is one of those traces
where they are not the criteria's, the frame, the plan, the supply, the context, the leaves, the
check (`next.Bounds ctx ∧ checkTreeFrom … = some leaves`, or a form of it the kernel unfolds to,
as `checkLeafPlan`'s with the frame `Frame.ofPlan plan`) and the proof that no leaf is realized. -/
def treeSoundProof (sig registry dt hv : Expr) (A : CheckerArgs)
    (criteria? : Option (Expr × FVarId)) (graph? : Option (Expr × Expr × Expr))
    (hnr? : Option Expr) (frame plan next ctx leaves hchk hleaves : Expr) : MetaM Expr := do
  let dI ← destructorsE registry
  let evs ← synthInstance (← mkAppOptM `Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound
    #[none, none, none, none, some A.R, some A.ev])
  let hn := match criteria? with
    | some (_, hn) => Expr.fvar hn
    | none => mkConst ``trivial
  let (S, NR, hS, hnr) ← match graph? with
    | some (S, NR, hS) => pure (S, NR, hS, hnr?.getD hn)
    | none =>
        let S := mkApp (mkConst ``List.nil [Level.zero]) (mkApp (mkConst ``GraphSource) sig)
        let NR := Expr.lam `_ (← inferType dt) (mkConst ``True) .default
        pure (S, NR, mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.extendsOn_nil)
          #[sig, dI, registry, A.C, A.E, NR], mkConst ``trivial)
  return mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.checkTree_sound)
    #[sig, dI, registry, A.C, A.E, A.R, A.ev, evs, S, NR, hS, dt, hv, hn, hnr,
      frame, plan, next, ctx, leaves, hchk, hleaves]

/-- `Frame.ofPlan plan`, the frame that reads the whole context, and the root's supply
`Supply.ofCtx ctx` with the proof that it bounds `ctx`, conjoined with `hchk`: what
`treeSoundProof` takes of a plan `checkLeafPlan` checks from the root. -/
def rootTreeArgs (plan ctx hchk : Expr) : MetaM (Expr × Expr × Expr) := do
  let frame ← mkAppM ``Frame.ofPlan #[plan]
  let next ← mkAppM ``Supply.ofCtx #[ctx]
  let hb ← mkAppM `Tamalean.Engine.Refutation.Checker.Supply.ofCtx_bounds #[ctx]
  return (frame, next, ← mkAppM ``And.intro #[hb, hchk])

/-- What became of one case of a step (`applyReductionCore`). -/
inductive CaseOutcome where
  /-- The case is a goal: the search does not judge it closed. -/
  | goal (g : MVarId)
  /-- The search judged the case closed by the syntactic closer, and it is closed by that
  reflected closer, on the constraints the search names. -/
  | closed
  /-- The search judged the case closed by the syntactic closer, and the kernel does not accept
  that closer on the constraints the search names: it is a goal. -/
  | gap (g : MVarId)

/-- `ctx` with each node's rule written with constructors (`KernelRegistry.deepNorm`) where the
kernel left it around a functional compiled code cannot run (`KernelForm.auxiliary`). -/
def compiledRules (sig ctx : Expr) : MetaM Expr := do
  let env ← getEnv
  let cons ← (← peelList ctx).mapM fun c => do
    let some (_, slot, n) := c.app3? ``Constraint.node | return c
    let some (sig', lr, inst) := n.app3? ``Node.mk | return c
    unless (lr.find? fun e => e.isConst && KernelForm.auxiliary env e.constName!).isSome do
      return c
    let lr ← try KernelRegistry.deepNorm lr catch _ => pure lr
    return mkAppN c.getAppFn #[sig, slot, mkAppN n.getAppFn #[sig', lr, inst]]
  mkListLit (← mkAppM ``Constraint #[sig]) cons.toList

/-- The cases of a step, encoded, for compiled code (`tamalean.check` not `"kernel"`). -/
def stepCasesD {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] (cases : Option (List (Ctx Sig))) :
    Option (List (List ConstraintD)) :=
  cases.bind (·.mapM (encodeCtx registry))

private unsafe def evalStepCasesImpl (e : Expr) : MetaM (Option (List (List ConstraintD))) := do
  evalExpr (Option (List (List ConstraintD)))
    (← mkAppM ``Option #[← mkAppM ``List #[← mkAppM ``List #[mkConst ``ConstraintD]]]) e

@[implemented_by evalStepCasesImpl]
private def evalStepCases (_e : Expr) : MetaM (Option (List (List ConstraintD))) := return none

/-- `chk = true` by the kernel (`"kernel"`), compiled code (`"native"`) or `sorry` (`"none"`);
`none` where the kernel or compiled code rejects it. -/
private def stepCheck (mode : CheckMode) (chk : Expr) : MetaM (Option Expr) := do
  let tru := mkConst ``Bool.true
  match mode with
  | .kernel =>
      if (← kernelAccepts chk).1 then
        return some (← mkExpectedTypeHint (← mkEqRefl tru) (← mkEq chk tru))
      return none
  | .native =>
      match ← nativeEqTrue `native_decide chk with
      | .success prf => return some prf
      | .notTrue => return none
  | .unchecked =>
      return some (← mkLabeledSorry (← mkEq chk tru) (synthetic := false) (unique := true))

/-- Apply one reduction `rExpr` to leaf `g : CtxRealized registry dt ctx → False`, with every
case of it as a goal `CtxRealized registry dt caseᵢ → False`, in its order.  A case the search
judges closed by the syntactic closer (`Search.prunedCase`, the cases a plan of the search has no
sub-plan for) is closed at once by the reflected closer the oracle hints it to, the syntactic one,
on the constraints the search names (`Search.leafHint`, `NamedCloser.closes`); the others are
left.  Assumes it runs inside `g.withContext`.  Fails if the reduction does not apply.  This is
the verified core of `rstep_raw` and of `refute`'s steps.

The step is checked over non-redundant traces as a plan, the reduction with every case a leaf in
Lean's context, with `checkLeafPlan`, through `checkTree_sound`, where the registry has graph
sources (`L`) with them first, as `certify`'s plans are.  The step and the closers are checked by
the kernel, compiled code or `sorry`, as `tamalean.check` says. -/
def applyReductionCore (g : MVarId) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (rExpr : Expr) (L : LeafData) : TacticM (Array CaseOutcome) := do
  let (R, hn) ← recoverNonRedundantHyp
  let A ← checkerArgs sig registry (some R)
  let dI ← destructorsE registry
  -- the graph sources, where the registry has some
  let graph? : Option (Expr × GraphData) ← L.graph?.mapM fun G => do
    pure (← withGraphData A.D G, G)
  let scrut ← match graph? with
    | none => mkAppM ``checkReductionR #[registry, A.D, ctx, rExpr]
    | some (D, _) =>
        pure (mkAppN (mkConst ``checkReductionG) #[sig, dI, registry, A.C, A.E, D, ctx, rExpr])
  let mode ← checkMode
  let notApplies := m!"this reduction does not apply to the current context{indentExpr rExpr}"
  -- the cases: by the kernel, or, outside `"kernel"`, by compiled code
  let litCtxs ← if mode == .kernel then
      let scrutV ← kernelWhnf scrut
      let ctxsExpr ← match_expr scrutV with
        | Option.some _ l => pure l
        | Option.none _ => throwError notApplies
        | _ => throwError "reduction evaluation got stuck at{indentExpr scrutV}"
      ((← peelList ctxsExpr).mapM fun c => do compiledRules sig (← literalCtx sig c) :
        MetaM (Array Expr))
    else
      let some cs ← evalStepCases (mkAppN (mkConst ``stepCasesD) #[sig, dI, registry, A.C, scrut])
        | throwError notApplies
      let sc ← mkSymCtx "step" sig registry
      let cTy ← mkAppM ``Constraint #[sig]
      cs.toArray.mapM fun c => do
        mkListLit cTy (← c.mapM fun x => (constraintE sc x : MetaM Expr))
  let litList ← mkListLit (← mkAppM ``Ctx #[sig]) litCtxs.toList
  -- the step as a plan: the reduction, every case a leaf in Lean's context
  let leanLeaf := mkApp2 (mkConst ``LeafPlan.leaf) sig (mkConst ``LeafHint.lean)
  let planE := mkApp3 (mkConst ``LeafPlan.reduce) sig rExpr
    (← mkListLit (mkApp (mkConst ``LeafPlan) sig) (litCtxs.toList.map fun _ => leanLeaf))
  let D := match graph? with
    | none => A.D
    | some (D, _) => D
  let eqn ← mkEq (mkAppN (mkConst ``checkLeafPlan) #[sig, dI, registry, A.C, A.E, D, ctx, planE])
    (← mkAppM ``Option.some #[litList])
  let hred ← match mode with
    | .kernel => unlimited <| mkDecideProof eqn
    | .native => do mkAppM ``of_decide_eq_true #[← nativeTrue "a step's cases" (← mkDecide eqn)]
    | .unchecked => mkLabeledSorry eqn (synthetic := false) (unique := true)
  let hv ← mkValidTrace registry dt htr hfu
  let contra ← mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)]
  let mut outcomes : Array CaseOutcome := #[]
  let mut pfs : Array Expr := #[]
  for lit in litCtxs do
    let m ← mkFreshExprMVar
      (← mkArrow (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, lit])
        (mkConst ``False))
    pfs := pfs.push m
    -- compiled: the search's judgement, and the oracle's hint, the closer and the positions of
    -- the constraints it needs; `stepCheck` checks that closer on them
    unless ← evalBool (← mkAppM ``Search.prunedCase #[registry, lit]) do
      outcomes := outcomes.push (.goal m.mvarId!)
      continue
    match ← evalLeafPlan
        (← mkAppM ``Search.leafPlanData #[registry, L.D, lit, contra, toExpr false]) with
    | .ok { plan := .leaf (.closer c keep), .. } =>
        let cE := namedCloserE c
        let chk := mkAppN (mkConst ``NamedCloser.check) #[sig, dI, registry, A.C, A.E, A.D,
          mkAppN (mkConst ``Ctx.atPositions) #[sig, lit, positionsE keep], cE]
        if let some hchk ← stepCheck mode chk then
          m.mvarId!.assign (mkAppN (mkConst `Tamalean.Engine.Refutation.NamedCloser.closes)
            #[sig, dI, registry, A.C, A.E, R, A.ev, dt, hv, .fvar hn, cE, positionsE keep, lit,
              hchk])
          outcomes := outcomes.push .closed
        else outcomes := outcomes.push (.gap m.mvarId!)
    | _ => outcomes := outcomes.push (.gap m.mvarId!)
  let hcases ← mkMemForall registry dt sig litCtxs pfs
  let (frame, next, hroot) ← rootTreeArgs planE ctx hred
  g.assign (← treeSoundProof sig registry dt hv A (some (R, hn))
    (graph?.map fun (_, G) => (G.sources, G.NR, G.cert)) (graph?.bind (·.2.hnr?)) frame planE next
    ctx litList hroot hcases)
  return outcomes

/-- The goals a step leaves: its open cases, and the cases the search judged closed that the kernel
does not accept by their closer. -/
def CaseOutcome.goals (os : Array CaseOutcome) : List MVarId :=
  os.toList.filterMap fun
    | .goal g | .gap g => some g
    | .closed => none

/-- A leaf of a plan in Lean's context with its obligation (`leafObligations`): the leaf as a
literal term, the proof of `CtxRealized registry dt leaf → False` from the goal of its part, and
that goal; the constraints of the part, and, when the leaf's proof reads fewer of them first, the
mask of those over the part. -/
private structure LeafObligation where
  leaf : Expr
  proof : Expr
  goal : LeafGoal
  part : Array Expr
  narrow? : Option (List Bool)

/-- The obligations of the leaves of `data` in Lean's context, in the plan's order: each leaf
rebuilt as a literal term, and its goal, which is the part of it its proof reads at most
(`Search.LeafPlanData.keepWide`, else `keep`), lifted to the leaf by `Leaf.ctxRealized_sublist`;
with the mask, over that part, of the constraints its proof reads first
(`Search.LeafPlanData.keep`), where those are fewer. -/
private def leafObligations (sc : SymCtx) (sig registry dt : Expr) (data : Search.LeafPlanData) :
    MetaM (Array LeafObligation) := do
  let cTy := mkApp (mkConst ``Constraint) sig
  let obligation := fun (l : Expr) => do
    mkArrow (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, l])
      (mkConst ``False)
  let mut obs : Array LeafObligation := #[]
  for cs in data.leaves, keep in data.keep, reason in data.reasons, k in [0:data.leaves.length] do
    let cs ← cs.mapM (constraintE sc)
    let leaf := listE cTy cs
    -- the part of the leaf its proof reads at most, and the narrower one it reads first: a mask
    -- over the part, when it keeps fewer constraints and none the part does not
    let wide := (data.keepWide[k]?).getD keep
    let wide := if wide.length == cs.length then wide else keep
    let narrow? := if keep.length == cs.length && (keep.zip wide).all (fun (n, w) => !n || w)
        && keep.count true < wide.count true then
        some (Search.keptWhere wide keep)
      else none
    let partCs := Search.keptWhere wide cs
    let (part, hpart?) ← if wide.all id then pure (leaf, none) else do
      let (sub, pf) ← sublistE cTy cs wide
      pure (sub, some pf)
    let m ← mkFreshExprSyntheticOpaqueMVar (← obligation part)
    let proof ← match hpart? with
      | none => pure m
      | some hpart =>
          -- the leaf from its part: `fun h => m (ctxRealized_sublist hpart h)`
          withLocalDeclD `h
              (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, leaf])
            fun h => do
              mkLambdaFVars #[h] (mkApp m (mkAppN
                (mkConst `Tamalean.Metatheory.Refutation.Leaf.ctxRealized_sublist)
                #[sig, ← destructorsE registry, registry, ← carrierE registry, dt, part, leaf,
                  hpart, h]))
    let lg : LeafGoal := { goal := m.mvarId!, reason, index := k }
    obs := obs.push { leaf, proof, goal := lg, part := partCs.toArray, narrow? }
  return obs

/-- A goal for the constraints of `g`'s part `part` that `mask` keeps, and the action that proves
`g` from it (`Leaf.ctxRealized_sublist`), to run once it is closed. -/
private def subGoal (sig registry dt : Expr) (part : Array Expr) (mask : List Bool) (g : MVarId) :
    MetaM (MVarId × MetaM Unit) := g.withContext do
  let cTy := mkApp (mkConst ``Constraint) sig
  let C ← carrierE registry
  let D ← destructorsE registry
  let (sub, hsub) ← sublistE cTy part.toList mask
  let (_, _, _, partE) ← parseInteractiveGoal g
  let realized := fun (l : Expr) =>
    mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.CtxRealized) #[sig, D, registry, C, dt, l]
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (realized sub) (mkConst ``False))
  let pf ← withLocalDeclD `h (realized partE) fun h => do
    mkLambdaFVars #[h] (mkApp m (mkAppN (mkConst `Tamalean.Metatheory.Refutation.Leaf.ctxRealized_sublist)
      #[sig, D, registry, C, dt, sub, partE, hsub, h]))
  return (m.mvarId!, g.assign pf)

/-- **Close the obligation of one leaf in Lean's context** (`Leaf.closeLeaf`): first from the
constraints its proof reads first, where those are fewer than its part's; then, if that fails,
from its whole part.  Returns the outcome, and whether the leaf needed its whole part. -/
private def closeObligation (cache : Leaf.Cache) (sig registry dt : Expr) (ob : LeafObligation) :
    TacticM (Leaf.Outcome × Bool) := do
  if let some mask := ob.narrow? then
    let (m, finish) ← subGoal sig registry dt ob.part mask ob.goal.goal
    if let .closed ← Leaf.closeLeaf cache m then
      finish
      return (.closed, false)
  let outcome ← Leaf.closeLeaf cache ob.goal.goal
  return (outcome, ob.narrow?.isSome)

/-! ## The kernel's check of a large plan, in pieces

The kernel keeps what it evaluates until the end of the declaration it checks, so its memory grows
with the plan a declaration checks.  A plan of more nodes than `tamalean.kernelPieceNodes` is checked
in pieces.  Whole cases of its reductions are cut out of it (`pieceCuts`), and each takes the
place of a leaf in Lean's context in the plan above it (`cutPlan`), where the checker returns the
context it reaches the case in.  Each piece is an auxiliary theorem of its own (`pieceTheorem`):
the supply the checker carries to the case bounds that context, and `checkLeafPlanFrom` accepts
the piece from them, with the contexts of the pieces cut out of it in turn as its leaves; the
supply and the context are written out, as the search computes them (`Search.reachAt`).  The leaf
above is closed by that theorem (`checkTree_sound`).  So every piece is checked by the
kernel, in a declaration of its own, and what the kernel keeps for each declaration's check grows
with that declaration's piece only.  Where the search cannot compute the contexts of the pieces
(`Search.reachAt` fails at a position, or a context does not encode), the plan is checked whole,
as with the option at `0`, with a message in the trace class `tamalean.kernelPieces`. -/

/-- **Where the kernel's check of a plan is cut** (`tamalean.kernelPieceNodes`): the positions of
the sub-plans cut out, each a case of a reduction, given by the indices of the cases taken from the
root, with the nodes of the plan at `path` once its cut-out cases are leaves, and whether it has a
leaf in Lean's context.  Bottom up: a reduction whose cases leave more than `bound` nodes cuts
its largest cases first, until the rest fits.  A case with a leaf in Lean's context, which a plan
the search found has none of, is not cut out: its obligation stays in the declaration of the
goal.  So no piece has more than `bound` nodes, but where a reduction has more cases than that,
or those leaves stop it. -/
private partial def pieceCuts (bound : Nat) (path : Array Nat) :
    Checker.LeafPlanD → Nat × Bool × Array (Array Nat)
  | .leaf h => (1, h == .lean, #[])
  | .reduce _ cases => Id.run do
      let subs := cases.toArray.mapIdx fun i c => pieceCuts bound (path.push i) c
      let mut cuts := subs.foldl (fun acc s => acc ++ s.2.2) #[]
      let mut size := 1 + subs.foldl (fun n s => n + s.1) 0
      -- the largest cases first, each a piece of its own, until the rest fits
      let order := ((List.range subs.size).filter fun i => !subs[i]!.2.1 && subs[i]!.1 > 1)
        |>.mergeSort fun i j => subs[i]!.1 ≥ subs[j]!.1
      for i in order do
        if size ≤ bound then break
        size := size - subs[i]!.1 + 1
        cuts := cuts.push (path.push i)
      return (size, subs.any (·.2.1), cuts)

/-- The sub-plan of `plan` at `path`. -/
private def subPlanAt? (plan : Checker.LeafPlanD) (path : List Nat) : Option Checker.LeafPlanD :=
  path.foldlM (fun p i => match p with
    | .reduce _ cases => cases[i]?
    | .leaf _ => none) plan

/-- **The piece of a plan at `path`**: the plan `p` there, with every case cut out below it
(`cuts`) a leaf in Lean's context; and its leaves in Lean's context, in the plan's order, each
the position of the piece cut out there, or `none` for a leaf of the plan itself. -/
private partial def cutPlan (cuts : Std.HashSet (Array Nat)) (path : Array Nat) :
    Checker.LeafPlanD → Checker.LeafPlanD × Array (Option (Array Nat))
  | .leaf h => (.leaf h, if h == .lean then #[none] else #[])
  | .reduce r cases => Id.run do
      let mut subs := #[]
      let mut leaves := #[]
      for c in cases, i in [0:cases.length] do
        let q := path.push i
        if cuts.contains q then
          subs := subs.push (.leaf .lean)
          leaves := leaves.push (some q)
        else
          let (c', ls) := cutPlan cuts q c
          subs := subs.push c'
          leaves := leaves ++ ls
      return (.reduce r subs.toList, leaves)

/-- **`f args = rhs` by the kernel's evaluation**, `f` one of `checkLeafPlanFrom`,
`checkLeafPlan` and `checkTreeFrom` (the roots of the kernel form,
`LeafPlanKernelFormUsing.lean`): of the kernel form of `f`, turned into the equation of `f` by the
form's equation, or, with `tamalean.kernelPrecompute false`, of `f` itself (`Eq.refl rhs`). -/
def evalEqProofOn (f : Name) (args : Array Expr) (rhs : Expr) : MetaM Expr := do
  let lhs := mkAppN (mkConst f) args
  unless tamalean.kernelPrecompute.get (← getOptions) do
    return ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
  let (form, eq) := (Tamalean.Engine.KernelForm.kfuName f, Tamalean.Engine.KernelForm.kfuEqName f)
  let h ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq (mkAppN (mkConst form) args) rhs)
  mkEqTrans (← mkEqSymm (mkAppN (mkConst eq) args)) h

/-- The theorem that turns `f`'s verdict on a registry equal to the model's into its verdict on
the model's registry (`RegistryAlong.lean`). -/
def alongThm? (f : Name) : Option Name :=
  if f == ``checkLeafPlanFrom then some ``checkLeafPlanFrom_along
  else if f == ``checkLeafPlan then some ``checkLeafPlan_along
  else if f == ``checkTreeFrom then some ``checkTreeFrom_along
  else none

/-- **`f args = rhs` by the kernel's evaluation** (`evalEqProofOn`), the arguments `sig inst
registry C E …` (`inst` the destructors of `sig`).  Where the registry is a constant that
`kernel_registry` wrote as a literal, the kernel evaluates `f` on the literal, with the normalizer
and the evidence carried along the literal's equation, and the verdict becomes `f`'s on the
registry by `checkLeafPlanFrom_along` (or its companion), without the kernel evaluating the
registry; not with `tamalean.kernelPrecompute false`. -/
def evalEqProof (f : Name) (args : Array Expr) (rhs : Expr) : MetaM Expr := do
  if tamalean.kernelPrecompute.get (← getOptions) && args.size ≥ 5 then
    if let (some along, .const r []) := (alongThm? f, args[2]!) then
      if (← getEnv).contains (Tamalean.Engine.KernelRegistry.litEqName r) then
        let (sig, dI, reg, C, E) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
        let lit := mkConst (Tamalean.Engine.KernelRegistry.litName r)
        let h := mkConst (Tamalean.Engine.KernelRegistry.litEqName r)
        let C' := mkApp5 (mkConst ``RegistryCarrier.along) sig dI lit reg C
        let E' := mkAppN (mkConst ``RegistryEvidence.along) #[sig, dI, lit, reg, h, C, E]
        let h₁ ← evalEqProofOn f ((args.set! 2 lit).set! 3 C' |>.set! 4 E') rhs
        let mut hal := mkAppN (mkConst along) #[sig, dI, lit, reg, h, C, E]
        for a in args.extract 5 args.size do
          hal ← mkCongrFun hal a
        return ← mkEqTrans (← mkEqSymm hal) h₁
  evalEqProofOn f args rhs

/-- **A piece's auxiliary theorem**: the supply `next` bounds the context `ctx`, and
`checkLeafPlanFrom` accepts `plan` from them, with the leaves `leaves`, both by evaluation, which
the kernel performs when the theorem is added, in a declaration of its own. -/
private def pieceTheorem (sig registry : Expr) (A : CheckerArgs) (next ctx plan leaves : Expr) :
    MetaM Expr := do
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let bounds := mkApp3 (mkConst ``Supply.Bounds) sig next ctx
  let lhs := mkAppN (mkConst ``checkLeafPlanFrom)
    #[sig, ← destructorsE registry, registry, A.C, A.E, A.D, next, ctx, plan]
  let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``List [Level.zero]) ctxTy)
    leaves
  let checks ← mkEq lhs rhs
  let inst ← synthInstance (mkApp (mkConst ``Decidable) bounds)
  let hbounds := mkApp3 (mkConst ``of_decide_eq_true) bounds inst (← mkEqRefl (mkConst ``true))
  let hchecks ← evalEqProof ``checkLeafPlanFrom
    #[sig, ← destructorsE registry, registry, A.C, A.E, A.D, next, ctx, plan] rhs
  let value := mkApp4 (mkConst ``And.intro) bounds checks hbounds hchecks
  Leaf.mkAuxTheoremOwnBudget (mkAnd bounds checks) value (kind? := `_kernel_piece)

/-- **The time of closing a goal with a plan**, in milliseconds (`tamalean.timePhases`):
rebuilding the plan and its leaves as terms, and the checks made in the tactic (the kernel's of
the plan's pieces and of the leaves closed in Lean's context, or compiled code's of the plan). -/
structure CloseTimes where
  termsMs : Nat := 0
  checkMs : Nat := 0
  deriving Inhabited

/-- The sizes of a plan's pieces as `certifyStats` reports them, with frames or without: the root's,
then the others', largest first. -/
def piecesLine (root : Nat) (others : List Nat) : String :=
  toString (root :: others.mergeSort (· ≥ ·))

/-- **The proof of a goal by a plan checked with a frame** (`tamalean.settle "slice"`), as
`leafPlanProofOf` gives it for a plan with no leaf in Lean's context: from the symbol tables, the
signature, the registry, the trace, the context, the proof that the trace is valid, the criteria
with their hypothesis (`none`: over every trace), the
checker's arguments, the plan, the pieces its settling computed with it, where it did
(`SearchRun.framed?`), and the graph sources with the traces their certificate is over and the
certificate (and, where those are not the criteria's, the proof that the trace is one of them),
the proof of `CtxRealized registry dt ctx → False`
and the milliseconds of the kernel's checks; `none` where it finds no frame. -/
@[expose] def FramedProof : Type :=
  SymCtx → (sig registry dt ctx hv : Expr) → Option (Expr × FVarId) → CheckerArgs → Search.LeafPlanData → Option Search.SliceHanded → Option (Expr × Expr × Expr) →
    Option Expr → (native : Bool) → TacticM (Option (Expr × Nat))

/-- The implementation of the framed check, where one is registered
(`Tamalean.Engine.Tactics.FramedCheck` registers its own). -/
initialize framedProofRef : IO.Ref (Option FramedProof) ← IO.mkRef none

/-- The proof of `CtxRealized registry dt ctx → False` by the plan of `data` whose leaves in
Lean's context are `obs`, through `checkTree_sound` (`treeSoundProof`), over the traces of
`criteria? = some (R, hn)` or over every trace (`none`), with the graph sources of `graph?`: the
plan rebuilt as a literal term, and the premise `checkLeafPlan … = some leaves` by `rfl`, or, with
`native` (`tamalean.check "native"`), by compiled code (`nativeTrue`), the plan whole, cut into
auxiliary definitions of bounded depth (`cutDeep`), or, with `unchecked` (`"none"`), by `sorry`.
A plan of more nodes than `tamalean.kernelPieceNodes` is checked by the kernel in pieces, each an
auxiliary theorem, which closes the leaf it leaves in the plan above it by the same theorem
(`pieceCuts`, `pieceTheorem`).  With the proof, the milliseconds the checks made here took: the
kernel's of the pieces, or compiled code's (`tamalean.timePhases`). -/
private def leafPlanProofOf (sc : SymCtx) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (criteria? : Option (Expr × FVarId)) (A : CheckerArgs)
    (data : Search.LeafPlanData) (obs : Array LeafObligation) (native : Bool)
    (graph? : Option (Expr × Expr × Expr) := none) (hnr? : Option Expr := none)
    (framed : Bool := false) (handed? : Option Search.SliceHanded := none)
    (unchecked : Bool := false) :
    TacticM (Expr × Nat) := do
  let mut checkMs := 0
  let dI ← destructorsE registry
  let bound := tamalean.kernelPieceNodes.get (← getOptions)
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let hv ← mkValidTrace registry dt htr hfu
  -- with a frame, where one is asked for and found; a plan with a leaf in Lean's context, and
  -- one with no frame, are checked on the whole context
  -- (a plan of one leaf, as `rclose`'s, reads its context once: it gains nothing from a frame);
  -- where the file does not import the framed checker and its soundness, so too
  -- Never route a source-table entry's plan here: `checkTreeFrom` omits the
  -- `marksConstruction` guard that `checkLeafPlan` keeps, which an entry's certificate needs
  -- (`checkLeafPlan_reachedUnmarked`); entries are checked by `checkLeafPlan` (`SourceTables`).
  if framed then
    let mut fellBack := some "a leaf left to Lean's context"
    if obs.isEmpty then
      fellBack := some "a plan of one leaf"
      if data.nodes > 1 then
        fellBack := some "no framed checker imported, or no frame"
        if let some f ← framedProofRef.get then
          if let some r ← f sc sig registry dt ctx hv criteria? A data handed? graph? hnr?
              native then
            return r
    if let some why := fellBack then
      trace[tamalean.kernelPieces] "{sc.tacticName}: the plan of {data.nodes} nodes is checked \
        without a frame ({why})"
  -- the cases cut out of the plan, each checked as a piece of its own
  let cuts₀ := if native || unchecked || bound == 0 || data.nodes ≤ bound then #[]
    else (pieceCuts bound #[] data.plan).2.2
  -- the supply and the context each piece starts from, as the search computes them; where it
  -- cannot, the plan is checked whole, as with the option at `0`
  let (cuts, reached) ← if cuts₀.isEmpty then pure (#[], #[]) else
    match data.reach (cuts₀.toList.map (·.toList)) with
    | some r => pure (cuts₀, r.toArray)
    | none =>
        trace[tamalean.kernelPieces] "{sc.tacticName}: the contexts of the plan's pieces could \
          not be computed; the kernel checks the plan of {data.nodes} nodes whole"
        pure (#[], #[])
  let mut starts : Std.HashMap (Array Nat) (Expr × Expr) := {}
  for q in cuts, (next, cs) in reached do
    let csE ← cs.mapM fun c => constraintE sc c
    starts := starts.insert q
      (mkApp2 (mkConst ``Supply.mk) (mkNatLit next.term) (mkNatLit next.slot),
        listE (mkApp (mkConst ``Constraint) sig) csE)
  let cutSet := Std.HashSet.ofArray cuts
  -- each piece, deepest first (a piece cut out of another has the longer position): its theorem,
  -- and the proof that no valuation realizes its start, which closes its leaf in the plan above
  let mut closed : Std.HashMap (Array Nat) Expr := {}
  for q in cuts.qsort (·.size > ·.size) do
    let some sub := subPlanAt? data.plan q.toList
      | throwError "{sc.tacticName}: no sub-plan at the position of a piece"
    let (plan, ls) := cutPlan cutSet q sub
    -- a case with a leaf in Lean's context is never cut out (`pieceCuts`)
    let qs := ls.filterMap id
    unless qs.size == ls.size do
      throwError "{sc.tacticName}: a piece of the plan has a leaf in Lean's context"
    let leaves := qs.map (starts[·]!.2)
    let (next, start) := starts[q]!
    let planE ← leafPlanE sc plan
    let leavesE := listE ctxTy leaves.toList
    let t₀ ← IO.monoMsNow
    let thm ← pieceTheorem sig registry A next start planE leavesE
    checkMs := checkMs + ((← IO.monoMsNow) - t₀)
    let hleaves ← mkMemForall registry dt sig leaves (qs.map (closed[·]!))
    let frame ← mkAppM ``Frame.ofPlan #[planE]
    closed := closed.insert q (← treeSoundProof sig registry dt hv A criteria? graph? hnr? frame
      planE next start leavesE thm hleaves)
  -- the plan above the pieces, checked in the declaration of the goal: its leaves in Lean's
  -- context are the starts of the pieces cut out of it and the plan's own obligations, in order
  let (plan, ls) := cutPlan cutSet #[] data.plan
  let mut obsLeft := obs.toList
  let mut leaves := #[]
  let mut proofs := #[]
  for l in ls do
    match l with
    | some q =>
        leaves := leaves.push starts[q]!.2
        proofs := proofs.push closed[q]!
    | none =>
        let ob :: rest := obsLeft
          | throwError "{sc.tacticName}: the plan has more leaves in Lean's context than \
              obligations"
        leaves := leaves.push ob.leaf
        proofs := proofs.push ob.proof
        obsLeft := rest
  if !cuts.isEmpty && tamalean.certifyStats.get (← getOptions) then
    let size := fun (q : Array Nat) =>
      (pieceCuts bound q ((subPlanAt? data.plan q.toList).getD (.leaf .lean))).1
    logInfo s!"{sc.tacticName}: the kernel checks the plan of {data.nodes} nodes in \
      {cuts.size + 1} pieces of {piecesLine (size #[]) (cuts.map size).toList} nodes"
  let mut planExpr ← leafPlanE sc plan
  if native then
    -- compiled code takes the plan in pieces of bounded depth
    let t₀ ← IO.monoMsNow
    let (e, n) ← cutDeep planExpr
    planExpr := e
    trace[tamalean.kernelPieces] "{sc.tacticName}: compiled code takes the plan of {data.nodes} \
      nodes in {n + 1} definitions, in {(← IO.monoMsNow) - t₀} ms"
    checkMs := checkMs + ((← IO.monoMsNow) - t₀)
  let leavesE := listE ctxTy leaves.toList
  -- the premise: the kernel evaluates the checker and compares its obligations with `leaves`
  let lhs := mkAppN (mkConst ``checkLeafPlan) #[sig, dI, registry, A.C, A.E, A.D, ctx, planExpr]
  let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``List [Level.zero]) ctxTy)
    leavesE
  -- under "native" compiled code decides the equation, and no kernel form is built
  let mut hchk ← if native then pure (mkConst ``True.intro)
    else if unchecked then mkLabeledSorry (← mkEq lhs rhs) (synthetic := false) (unique := true)
    else evalEqProof ``checkLeafPlan #[sig, dI, registry, A.C, A.E, A.D, ctx, planExpr] rhs
  if native then
    -- compiled code decides the same equation
    let t₀ ← IO.monoMsNow
    let h ← nativeTrue "the plan (`checkLeafPlan`)" (← mkDecide (← mkEq lhs rhs))
    checkMs := checkMs + ((← IO.monoMsNow) - t₀)
    hchk ← mkAppM ``of_decide_eq_true #[h]
  let hclosed ← mkMemForall registry dt sig leaves proofs
  let (frame, next, hroot) ← rootTreeArgs planExpr ctx hchk
  return (← treeSoundProof sig registry dt hv A criteria? graph? hnr? frame planExpr next ctx
    leavesE hroot hclosed, checkMs)

/-- **The proof of a leaf by a plan whose leaves are explicit** (`LeafPlan`), as the search gives it
(`Search.LeafPlanData`): a proof of `CtxRealized registry dt ctx → False` through
`checkTree_sound`, and the goals of the plan's leaves in Lean's context (`LeafGoal`), which
the caller closes or hands on.  The plan is rebuilt as a literal term, and so are the leaves; the
premise `checkLeafPlan … = some leaves` is `rfl`, so the kernel evaluates the checker on the plan
(the reductions, and the reflected closer at each leaf that names one) and compares the
obligations it returns with the leaves.  A leaf's goal is the part of it its proof reads, lifted
to the leaf by `Leaf.ctxRealized_sublist`.  The tactics close a goal so with a plan given by
hand, and with the entry's plan of one leaf, which the kernel checks whatever `tamalean.check`
says (`mode` at `.kernel`); a step tactic's step, as `mode` says; a plan the search found is
checked by `closeWithLeafPlan`.

`criteria? = some (R, hn)`: the leaf is one entered over non-redundant traces, and the sources
need a certificate over every trace or over the traces `R` keeps.  `none`: one entered over every
trace (`certify_all_traces`), checked with the data of no criteria, through
`checkTree_sound`, and the sources need a certificate over every trace. -/
def leafPlanProof (tactic : String) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (criteria? : Option (Expr × FVarId)) (data : Search.LeafPlanData)
    (graph? : Option GraphData := none) (mode : CheckMode := .kernel) :
    TacticM (Expr × Array LeafGoal) := do
  let A ← checkerArgs sig registry (criteria?.map (·.1))
  let (A, graphArgs?) ← match graph? with
    | some G => pure ({ A with D := ← withGraphData A.D G }, some (G.sources, G.NR, G.cert))
    | none => pure (A, none)
  let sc ← mkSymCtx tactic sig registry
  let obs ← leafObligations sc sig registry dt data
  let (proof, _) ← leafPlanProofOf sc sig registry dt ctx htr hfu criteria? A data obs
    (native := mode == .native) graphArgs? (graph?.bind (·.hnr?))
    (unchecked := mode == .unchecked)
  return (proof, obs.map (·.goal))

/-- The error of a leaf the search judged closed by `reason` and sent to Lean's context, which
`omega` and `grind` do not close: the search's judgement and Lean's automation disagree. -/
def gapError (tactic : String) (k n : Nat) (reason : Option NamedCloser)
    (realized : MVarId) : MessageData :=
  let why := match reason with
    | some c => m!"the search judged it closed (by {c.name})"
    | none => m!"it is a leaf of the plan"
  m!"{tactic}: leaf {k + 1} of the {n} the plan closes in Lean's context: {why}, and `omega` \
    and `grind` (with the translation lemmas `tamalean_leaf`) do not close it, so the goal is \
    not proved.  The leaf's constraints, realized:\n{MessageData.ofGoal realized}"

/-- **Close the interactive leaf `g` with a plan whose leaves are explicit** (`leafPlanProof`): the
plan is checked by the kernel, which evaluates the reflected closer of every leaf hinted to one, on
the constraints the hint names.  Every leaf in Lean's context is closed there (`closeObligation`,
`Leaf.closeLeaf`: its constraints as hypotheses, then `omega`, then `grind` with the translation
lemmas and the lemma set of the registry's theory), one auxiliary theorem each: a leaf of a plan
by hand that no test of the search closes; a plan the search found has none.  Such a leaf is
proved first from the constraints given as read first (`Search.LeafPlanData.keep`), and from its
wider part only when those are not enough; one that `omega` and `grind` do not close is an error,
with its constraints realized (`gapError`).  Returns the plan as checked, with the milliseconds
of rebuilding it as terms and of the checks (`tamalean.timePhases`).  `certify`,
`certify_leaf`, `rclose` and the combinators close a leaf so.

**Who checks it** (`tamalean.check`): the kernel, in pieces where the plan is large; compiled
code, the plan whole (`"native"`); or nobody, the leaf closed by `sorry` (`"none"`).

The leaf is one entered over non-redundant traces, with `hnonredundant` in scope (over every
trace, the traces no criteria keep).  With `graph? = some G` it
is checked with the graph sources of `G` (`CriteriaData.withGraphSources`), the registry's source
table's entries among them, which the search had too, through `checkTree_sound` and
their certificate (`graphSources?`). -/
def closeWithLeafPlan (tactic : String) (g : MVarId) (sig registry dt ctx : Expr)
    (htr hfu : FVarId) (data : Search.LeafPlanData)
    (graph? : Option GraphData := none) (handed? : Option Search.SliceHanded := none) :
    TacticM (Search.LeafPlanData × CloseTimes) := do
  let mode ← checkMode
  if mode == .unchecked then
    admitUnchecked g
    return (data, {})
  let t₀ ← IO.monoMsNow
  let criteria? := some (← recoverNonRedundantHyp)
  let A ← checkerArgs sig registry (criteria?.map (·.1))
  let (A, graphArgs?) ← match graph? with
    | some G => pure ({ A with D := ← withGraphData A.D G }, some (G.sources, G.NR, G.cert))
    | none => pure (A, none)
  let sc ← mkSymCtx tactic sig registry
  let obs ← leafObligations sc sig registry dt data
  let cache ← leafCacheFor registry (criteria?.map (·.1))
  let mut provedWide := 0
  let tl₀ ← IO.monoMsNow
  for ob in obs do
    let lg := ob.goal
    match ← profileitM Exception "tamalean leaves" (← getOptions)
      (closeObligation cache sig registry dt ob)
    with
    | (.closed, wide) => if wide then provedWide := provedWide + 1
    | (.failed realized _, _) => throwError gapError tactic lg.index obs.size lg.reason realized
  let leavesMs := (← IO.monoMsNow) - tl₀
  let (proof, checkMs) ← leafPlanProofOf sc sig registry dt ctx htr hfu criteria? A data obs
    (native := mode == .native) graphArgs? (graph?.bind (·.hnr?))
    (framed := mode == .kernel || (mode == .native && handed?.isSome)) (handed? := handed?)
  g.assign proof
  let totalMs := (← IO.monoMsNow) - t₀
  return ({ data with provedWide },
    { termsMs := totalMs - leavesMs - checkMs, checkMs := leavesMs + checkMs })

/-! ## Asking the search, compiled

The search's answers come back through `evalExpr`, which runs the engine's compiled code:
nothing the search computes is evaluated by the kernel, and none of it enters the proof. -/

private unsafe def evalTacticStepImpl (e : Expr) : MetaM (Except String Search.TacticStep) := do
  evalExpr (Except String Search.TacticStep)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Search.TacticStep])
    (← SearchCompiled.boxSymbols e)

@[implemented_by evalTacticStepImpl]
private def evalTacticStep (_e : Expr) : MetaM (Except String Search.TacticStep) :=
  return .error "not evaluated"

private unsafe def evalClosingImpl (e : Expr) :
    MetaM (Except String (Option Search.LeafPlanData)) := do
  evalExpr (Except String (Option Search.LeafPlanData))
    (← mkAppM ``Except #[mkConst ``String, ← mkAppM ``Option #[mkConst ``Search.LeafPlanData]])
    (← SearchCompiled.boxSymbols e)

@[implemented_by evalClosingImpl]
private def evalClosing (_e : Expr) : MetaM (Except String (Option Search.LeafPlanData)) :=
  return .error "not evaluated"

private unsafe def evalOutlineImpl (e : Expr) : MetaM (Option Search.OutlineD) := do
  evalExpr (Option Search.OutlineD) (← mkAppM ``Option #[mkConst ``Search.OutlineD])
    (← SearchCompiled.boxSymbols e)

@[implemented_by evalOutlineImpl]
private def evalOutline (_e : Expr) : MetaM (Option Search.OutlineD) :=
  return none

private unsafe def evalReportImpl (e : Expr) : MetaM String := do
  evalExpr String (mkConst ``String) (← SearchCompiled.boxSymbols e)

@[implemented_by evalReportImpl]
private def evalReport (_e : Expr) : MetaM String :=
  return ""

/-! ## Basic per-step tactics -/

/-- **One step of the search at the current leaf** (`Search.tacticStep`): the move `rExpr?`, else
the search's decision there (bare `chase`), followed by the search's simplification of every
case; with `simplifyOnly`, the simplification only.  The step is checked as one plan, by whom
`tamalean.check` says (`leafPlanProof`), whose open leaves are the new goals; a leaf that closes at
once is closed (`closeWithLeafPlan`).  `trace.tamalean.step` lists what the step took after its move. -/
def stepCore (tactic : String) (rExpr? : Option Expr) (usingStx? : Option Syntax)
    (simplifyOnly : Bool := false) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let L ← stepData tactic registry (← elabUsing sig usingStx?)
    let redTy ← mkAppM ``Reduction #[sig]
    let r? ← match rExpr? with
      | some r => mkAppOptM ``Option.some #[redTy, r]
      | none => mkAppOptM ``Option.none #[redTy]
    match ← evalTacticStep
        (← mkAppM ``Search.tacticStep #[registry, L.D, ctx, r?, toExpr simplifyOnly]) with
    | .error msg => throwError "{tactic}: {msg}"
    | .ok (.closes d) =>
        discard <| closeWithLeafPlan tactic g sig registry dt ctx htr hfu d (graph? := L.graph?)
        trace[tamalean.step] "{← getRef}: the leaf closes"
        replaceMainGoal []
    | .ok (.step d lines) =>
        let (proof, goals) ← leafPlanProof tactic sig registry dt ctx htr hfu
          (some (← recoverNonRedundantHyp)) d L.graph? (← checkMode)
        g.assign proof
        -- the move, then what the step took after it
        if let move :: rest := lines then
          let after := if rest.isEmpty then "" else ", then:" ++ String.join (rest.map ("\n" ++ ·))
          trace[tamalean.step] "{← getRef}: {move}{after}"
        replaceMainGoal (goals.map (·.goal)).toList
    | .ok (.stuck report) => throwError "{tactic}: {report}"
    | .ok .unchanged => pure ()

/-- The reduction `rStx` names, elaborated in the current goal, for `tactic`. -/
private def elabReduction (tactic : String) (rStx : Syntax) : TacticM Expr := do
  let g ← getMainGoal
  g.withContext do
    let (sig, _, _, _) ← parseInteractiveGoal g
    let rExpr ← instantiateMVars
      (← Lean.Elab.Tactic.elabTerm rStx (some (← mkAppM ``Reduction #[sig])))
    if rExpr.hasExprMVar then
      throwError "{tactic}: the reduction must be fully determined (no holes){indentExpr rExpr}"
    return rExpr

/-- `rstep r`: the reduction `r`, then the search's simplification (`stepCore`). -/
def rstepCore (rStx : Syntax) (usingStx? : Option Syntax) : TacticM Unit := do
  stepCore "rstep" (some (← elabReduction "rstep" rStx)) usingStx?

/-- `rstep_raw r`: the reduction `r` alone, one subgoal per case (`applyReductionCore`). -/
def rstepRawCore (rStx : Syntax) (usingStx? : Option Syntax) : TacticM Unit := do
  let rExpr ← elabReduction "rstep_raw" rStx
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let using? ← elabUsing sig usingStx?
    replaceMainGoal (CaseOutcome.goals (← applyReductionCore g sig registry dt ctx htr hfu
      rExpr (← stepData "rstep_raw" registry using?)))

/-- **Close a leaf stated without the trace's hypotheses** `g : CtxRealized registry dt ctx →
False` by a reflected closer that is sound on every trace (`NamedCloser.anyTrace`): the first, in
the oracle's order, that closes the leaf, on the constraints it needs (`Search.anyTraceHint`,
compiled, with the data of no criteria, as the plan of one leaf `Search.anyTraceClosingData`
gives), through `NamedCloser.closes_anyTrace`.  The kernel evaluates the closer on those
constraints. -/
private def rcloseAnyTrace (g : MVarId) (sig registry dt ctx : Expr) : TacticM Unit := do
  let A ← checkerArgs sig registry none
  let .ok (some { plan := .leaf (.closer c keep), .. }) ← evalClosing
      (← mkAppM ``Search.anyTraceClosingData #[registry, A.D, ctx])
    | throwError "rclose: no closer of the checker closes the current context{indentExpr ctx}\n\
        (without the trace's hypotheses in scope, `rclose` tries the closers that are sound on \
        every trace)"
  let cE := namedCloserE c
  let keepE := listE (mkConst ``Nat) (keep.map natE)
  let dI ← destructorsE registry
  let lhs := mkAppN (mkConst ``NamedCloser.check) #[sig, dI, registry, A.C, A.E, A.D,
    mkAppN (mkConst ``Ctx.atPositions) #[sig, ctx, keepE], cE]
  let hchk ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← mkEq lhs (mkConst ``true))
  let hc ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true))
    (← mkEq (mkApp (mkConst ``NamedCloser.anyTrace) cE) (mkConst ``true))
  g.assign (mkAppN (mkConst `Tamalean.Engine.Refutation.NamedCloser.closes_anyTrace)
    #[sig, dI, registry, A.C, A.E, A.D, dt, cE, hc, keepE, ctx, hchk])

/-- Close the current interactive leaf if the search judges it closed: as a plan of one leaf,
hinted by the search (`Search.leafPlanData` of `close contra`): by the reflected closer of the
test that closes it.  On a leaf stated without the trace's hypotheses (no `DetailedTraces`,
`FreshUnique` and `NonRedundant` hypothesis in scope), by a closer that is sound on every trace
(`rcloseAnyTrace`). -/
def rcloseCore (usingStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let hyps? ← try
        let (htr, hfu) ← recoverTraceHyps
        discard recoverNonRedundantHyp
        pure (some (htr, hfu))
      catch _ => pure none
    match hyps? with
    | none => rcloseAnyTrace g sig registry dt ctx
    | some (htr, hfu) =>
      let L ← stepData "rclose" registry (← elabUsing sig usingStx?)
      let plan ← mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)]
      match ← evalLeafPlan
          (← mkAppM ``Search.leafPlanData #[registry, L.D, ctx, plan, toExpr false]) with
      | .ok d =>
          discard <| closeWithLeafPlan "rclose" g sig registry dt ctx htr hfu d
            (graph? := L.graph?)
      | .error _ =>
          throwError "rclose: no closer of the search closes the current context{indentExpr ctx}\n\
            (`grind_leaf` tries Lean's automation on it)"
    replaceMainGoal []

/-- **A plan by hand, with its leaves as goals**: enter the goal by its seed over non-redundant
traces, as `certify` does (`enterSeed`), write the seed in normal form (`normalSeed?`), give the
plan (`planStx?`; none: the plan of one leaf, `.close .contra`) an explicit leaf for every case
(`Search.leafPlanData` with open leaves: a leaf no test of the search closes is a leaf in Lean's
context too), close the goal by it (`leafPlanProof`), and return the goals of its leaves in
Lean's context, which the caller closes or hands on.  The plan names the lemma's variables as the
seed does (`seedOf`'s order).  The leaf goals have `hnonredundant` in scope. -/
def handPlanCore (tactic : String) (usingStx? : Option Syntax) (planStx? : Option Syntax)
    (entry : AllTracesEntry := .refuse) : TacticM (Array LeafGoal) := do
  let plan? ← planStx?.mapM (Lean.Elab.Tactic.elabTerm · none)
  enterSeed tactic entry
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, seed) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let (R, hn) ← recoverNonRedundantHyp
    let planExpr ← match plan? with
      | some plan => instantiateMVars plan
      | none => mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)]
    -- the plan starts from the seed in normal form, as `certify`'s search does
    let (seedN, toSeed) ← match ← normalSeed? registry seed with
      | some (seedN, toNormal) => pure (seedN, toNormal)
      | none => pure (seed, pure)
    -- the registry's graph sources, as `certify` reads them, with the handwritten ones of a
    -- `using` clause in front
    let L ← leafData tactic registry (some R) (← elabUsing sig usingStx?)
    let data ← match ← evalLeafPlan (← mkAppM ``Search.leafPlanData
        #[registry, L.D, seedN, planExpr, toExpr true]) with
      | .ok d => pure d
      | .error e => throwError "{tactic}: {e}"
    let (proof, goals) ← leafPlanProof tactic sig registry dt seedN htr hfu
      (some (R, hn)) data L.graph?
    let realized ← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, dt, seed]
    g.assign (← withLocalDeclD `h realized fun h => do
      mkLambdaFVars #[h] (mkApp proof (← toSeed h)))
    return goals

/-- Enter interactive refutation mode: the goal entered by its seed (`enterSeed`), over
non-redundant traces, with the hypothesis `hnonredundant`.  A seed the search judges closed is
closed at once, by the reflected closer of the test that closes it; otherwise it is the goal.  A
lemma over every trace that the bridge does not take there is refused, as `tactic`'s goal, or, as
`entry` says (`AllTracesEntry`; `refute_enter` passes `.fallback`, `refute_enter all_traces`
`.force`), entered over every trace, as one over the traces no criteria keep.  With `simplify`, the
seed is then simplified as the search simplifies its root. -/
def refuteEnterCore (usingStx? : Option Syntax) (tactic : String := "refute_enter")
    (entry : AllTracesEntry := .refuse) (simplify := true) : TacticM Unit := do
  let goals ← handPlanCore tactic usingStx? none entry
  unless simplify do
    setGoals (goals.map (·.goal)).toList
    return
  let mut left : List MVarId := []
  for lg in goals do
    setGoals [lg.goal]
    stepCore tactic none usingStx? (simplifyOnly := true)
    left := left ++ (← getGoals)
  setGoals left

/-- How a plan given by hand is checked: `check` (every leaf must be one the search judges closed)
or `check_open_partial` (a leaf no closer closes, nor Lean's automation, is handed back,
realized). -/
inductive HandPlanMode where
  | check | checkOpenPartial
  deriving BEq

/-- `check` and `check_open_partial` on the plan `planStx` (`handPlanCore`): a leaf a test of the
search closes is closed by its reflected closer, which the kernel evaluates, and every leaf of the
plan in Lean's context is closed there (`Leaf.closeLeaf`).  `check` requires that the search judge
each leaf closed; `check_open_partial` hands a leaf `omega` and `grind` do not close back
realized. -/
def handPlanCheckCore (mode : HandPlanMode) (tactic : String) (usingStx? : Option Syntax)
    (planStx : Syntax) : TacticM Unit := do
  let goals ← handPlanCore tactic usingStx? (some planStx)
  if mode == .check then
    if let some lg := goals.find? (·.reason.isNone) then
      throwError "{tactic}: leaf {lg.index + 1} of the {goals.size} of the plan is one no closer \
        of the search closes (`check_open_partial` hands it back to you, realized)"
  let cache ← Leaf.Cache.new
  let mut left : Array MVarId := #[]
  for lg in goals do
    match ← Leaf.closeLeaf cache lg.goal
      (group := lg.reason == some .groupConflict || lg.reason.isNone) with
    | .closed => pure ()
    | .failed realized _ =>
        if mode == .checkOpenPartial then left := left.push realized
        else throwError gapError tactic lg.index goals.size lg.reason realized
  setGoals left.toList

/-! ## Greedy combinators

Each asks the search, compiled, what to do at the current leaf (`Search.tacticStep`,
`Search.closingPlanData`, `Search.outlineData`) and puts only its answer into the proof: a
literal reduction, or a literal plan with an explicit leaf for every case, checked through `checkTree_sound`, whose leaves
hinted to Lean's context are closed there (`closeWithLeafPlan`). -/

/-- One step of the search from the live goal (`stepCore`): close the leaf if the contradiction
test closes it, else take the search's move and simplify its cases. -/
def chaseCore (usingStx? : Option Syntax) : TacticM Unit :=
  stepCore "chase" none usingStx?

/-- Run the saturation suffix and close the leaf if it reaches a contradiction. -/
def closeSuffixCore (usingStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let L ← stepData "close_suffix" registry (← elabUsing sig usingStx?)
    match ← evalClosing
        (← mkAppM ``Search.closingPlanData #[registry, L.D, ctx]) with
    | .error msg => throwError "close_suffix: {msg}"
    | .ok (some d) =>
        discard <| closeWithLeafPlan "close_suffix" g sig registry dt ctx htr hfu d
          (graph? := L.graph?)
        replaceMainGoal []
    | .ok none =>
        let report ← evalReport
          (← mkAppM ``Search.nodeReport #[registry, L.D, ctx])
        throwError "close_suffix: the saturation suffix did not reach a contradiction here; \
          {report}"

/-- Replay `refute`'s outline under `g`, returning the leaves it leaves open, each with the
headline of its dead end: a closed subtree is discharged by its plan, a step is applied through
`applyReductionCore`.  Where the plan of a closed subtree is not proved, the subtree stays open,
and so does a case of a step that the search judges closed and the kernel does not accept by its
closer. -/
private partial def replayOutline (sc : SymCtx) (L : LeafData) (g : MVarId) :
    Search.OutlineD → TacticM (List (MVarId × String))
  | .stuck why => return [(g, why)]
  | .closed d => g.withContext do
      let (sig, registry, dt, ctx) ← parseInteractiveGoal g
      let (htr, hfu) ← recoverTraceHyps
      let s ← saveState
      try
        discard <| closeWithLeafPlan "refute" g sig registry dt ctx htr hfu d
          (graph? := L.graph?)
        return []
      catch _ =>
        s.restore
        return [(g, "the search closes this subtree by a plan, and a leaf a test of the theory \
          judges closed is not proved: `omega` and `grind` do not close it")]
  | .step r cases => g.withContext do
      let (sig, registry, dt, ctx) ← parseInteractiveGoal g
      let (htr, hfu) ← recoverTraceHyps
      let outcomes ← applyReductionCore g sig registry dt ctx htr hfu (← redE sc r) L
      -- the outline has a case for every case the search does not judge closed at once
      let subs := outcomes.toList.filterMap fun | .goal g => some g | _ => none
      unless subs.length == cases.length do
        throwError "refute: the search and the checker disagree on the cases of a step"
      let mut leftover : List (MVarId × String) := outcomes.toList.filterMap fun
        | .gap g => some (g, "the search judges this case closed by the syntactic closer, and \
            the kernel does not accept that closer on the constraints the search names")
        | _ => none
      for (sub, c) in subs.zip cases do
        leftover := leftover ++ (← replayOutline sc L sub c)
      return leftover

/-- Run the greedy driver to completion from the live goal (`Search.outline`, with fuel
`maxFuel`), leaving stuck leaves as open goals, and say why each is stuck. -/
def refuteCore (usingStx? : Option Syntax) (maxFuel : Nat := 26) : TacticM Unit := do
  let g ← getMainGoal
  let leftover ← g.withContext do
    let (sig, registry, _, ctx) ← parseInteractiveGoal g
    let sc ← mkSymCtx "refute" sig registry
    let L ← stepData "refute" registry (← elabUsing sig usingStx?)
    let some o ← evalOutline (← mkAppM ``Search.outlineData
        #[registry, L.D, mkNatLit maxFuel, ctx])
      | throwError "refute: the search's outline could not be encoded"
    replayOutline sc L g o
  replaceMainGoal (leftover.map (·.1))
  unless leftover.isEmpty do
    let whys := leftover.zipIdx.map fun ((_, why), i) => s!"\n  {i + 1}. {why}"
    logInfo m!"refute: {leftover.length} leaf goal(s) remain open — finish with `realize`/`rstep`, \
      or add sources so the chase can close them:{String.join whys}"

/-! ## Named-fact surface

The reflected goal's context is a literal, so tactics can speak the protocol's own
vocabulary: `chase Psk` finds the `Psk`-fact in the context and solves it where a step takes it
(`solvePremise`); `origin Running` does the same for an observed action (`solveAction`); `collide 7` is
`freshUnique` on `?7`.  A fact or action is named by **the registry's own name for
it** — `Sig.factName`/`Sig.actionName` (`St_R_1`, `Psk`, `Secret`), the builtin's
name for `In`/`Out`/`Fr`/`KU`/`KD`/`K`, and `FreshBuiltin` for the built-in `Fresh` action
(`Fresh` is a protocol action's name) — which is exactly the spelling
every rendering prints (the goal, `visualize`, `steps?`, the graph panel).  There
is no second spelling: the Lean constructor identifier (`Fact.St_R_1`) names the
symbol when you *write* rules, not when you drive a proof.  Where a name is not enough, a goal is
named by its time point, as Tamarin names it: `origin Cast #2`, and `chase In #3 1` for the premise
at position 1 of the step at `#3` (Tamarin's `▶1`); ambiguity is an error listing the candidates. -/

private unsafe def evalStringCompiledImpl (e : Expr) : MetaM (Option String) := do
  try return some (← evalExpr String (mkConst ``String) e)
  catch _ => return none

@[implemented_by evalStringCompiledImpl]
private def evalStringCompiled (_e : Expr) : MetaM (Option String) := return none

/-- The `String` a closed expression denotes.  Kernel reduction settles the usual
case (a `factName` defined by cases returns a literal outright); a *computed*
name — `"St_" ++ role s` — does not reduce to a literal, so fall back to the
compiled evaluator, which is exactly what produces the rendered name in
`visualize`/`steps?`/the panel.  Both sides therefore always agree. -/
private def evalString? (e : Expr) : MetaM (Option String) := do
  match ← kernelWhnf e with
  | .lit (.strVal s) => return some s
  | _ => evalStringCompiled e

/-- The constructor-identifier suffix of a symbol (`Fact.St_R_1` ↦ `St_R_1`), used
only as a last resort for a signature whose `factName` does not reduce. -/
private def ctorSuffix? (sym : Expr) : MetaM (Option Name) := do
  match (← whnf sym).getAppFn with
  | .const (.str _ suffix) _ => return some (Name.mkSimple suffix)
  | _ => return none

/-- The name of a fact pattern's head: the registry's display name. -/
private def factHeadName (F : Expr) : MetaM (Option Name) := do
  match_expr (← whnfR F) with
  | GFact.In _ _ _ => return some `In
  | GFact.Out _ _ _ => return some `Out
  | GFact.Fr _ _ _ => return some `Fr
  | GFact.KU _ _ _ => return some `KU
  | GFact.KD _ _ _ => return some `KD
  | GFact.K _ _ _ => return some `K
  | GFact.ProtoFact sig _ sym _ => do
      match ← evalString? (← mkAppM ``GProtocolSignature.factName #[sig, sym]) with
      | some s => return some (Name.mkSimple s)
      | none => ctorSuffix? sym
  | _ => return none

/-- The name of an action pattern's head: the registry's display name. -/
private def actionHeadName (A : Expr) : MetaM (Option Name) := do
  match_expr (← whnfR A) with
  | GAction.Fresh _ _ _ => return some `FreshBuiltin
  | GAction.K _ _ _ => return some `K
  | GAction.KU _ _ _ => return some `KU
  | GAction.ProtoAction sig _ sym _ => do
      match ← evalString? (← mkAppM ``GActionSignature.actionName #[sig, sym]) with
      | some s => return some (Name.mkSimple s)
      | none => ctorSuffix? sym
  | _ => return none

/-- The constraints of the literal context as the step tactics name them: those of its
expansion (`Ctx.expand`), which drops the nodes, as the checker reads them; the readers below
reduce their parts through the kernel. -/
private def readConstraints (ctx : Expr) : MetaM (Array Expr) := do
  let cs ← peelList ctx
  if ← cs.anyM (fun c => return (← kernelWhnf c).isAppOf ``Constraint.node) then
    peelList (← mkAppM ``Ctx.expand #[ctx])
  else return cs

/-- A fact or an action of the context a named step takes: its head's name, the pattern, its time
point as a term and as a number, and, for a premise, its position in its step. -/
private structure Occurrence where
  name : Name
  pat : Expr
  slot : Expr
  time : Nat
  pos : Nat := 0

/-- The number of a time point `TimeMetaId.mk n`, normalized. -/
private def timeOf (slot : Expr) : MetaM Nat := do
  match_expr slot with
  | TimeMetaId.mk n =>
      match (← instantiateMVars n).nat? <|> n.rawNatLit? with
      | some k => return k
      | none => throwError "not a numeral time point{indentExpr slot}"
  | _ => throwError "not a time point{indentExpr slot}"

/-- Every premise of a node of the literal context, in the state at the node's slot, with its
head name, in the context's order and the rules'. -/
private def ctxFacts (ctx : Expr) : MetaM (Array Occurrence) := do
  let mut out := #[]
  for c in ← peelList ctx do
    match_expr (← kernelWhnf c) with
    | Constraint.node sig slot n =>
        let slot ← kernelNormalize slot
        let time ← timeOf slot
        let Fs ← peelList (mkApp2 (mkConst ``Node.premises) sig n)
        for F in Fs, pos in [0:Fs.size] do
          let F ← kernelNormalize F
          if let some name ← factHeadName F then out := out.push { name, pat := F, slot, time, pos }
    | _ => pure ()
  return out

/-- Every observed action of the literal context's expansion, with its head name. -/
private def ctxObserved (ctx : Expr) : MetaM (Array Occurrence) := do
  let mut out := #[]
  for c in ← readConstraints ctx do
    match_expr (← whnf c) with
    | Constraint.formula _ phi =>
        match_expr (← whnf phi) with
        | NNFFormula.atom _ pol atom =>
            if (← whnf pol).isConstOf ``Bool.true then
              match_expr (← whnf atom) with
              | FormulaAtom.action _ A slot =>
                  let A ← kernelNormalize A
                  if let some name ← actionHeadName A then
                    let slot ← kernelNormalize slot
                    out := out.push { name, pat := A, slot, time := ← timeOf slot }
              | _ => pure ()
        | _ => pure ()
    | _ => pure ()
  return out

/-- Select the entry named exactly `target`, at the time point `at?` names, and there by its
premise position (`byPos`) or its place among those at that point, counted from 0.  A miss lists the
names the context *does* offer (there is exactly one spelling per symbol — the registry's),
ambiguity lists the candidates, each named as the tactic reads it.  An entry the context records
twice (an action its step's solution added again) is one candidate. -/
private def pickMatch (what : String) (target : Name) (at? : Option (Nat × Option Nat))
    (byPos : Bool) (entries : Array Occurrence) : TacticM Occurrence := do
  let named := (entries.filter (·.name == target)).foldl (init := #[]) fun acc o =>
    if acc.any (fun p => p.pat == o.pat && p.time == o.time && p.pos == o.pos) then acc
    else acc.push o
  if named.isEmpty then
    let avail := (entries.map (·.name)).toList.eraseDups
    if avail.isEmpty then
      throwError "{what} {target}: the context offers nothing to {what}"
    throwError m!"{what} {target}: nothing named `{target}` in the context — \
available: {MessageData.joinSep (avail.map (m!"`{·}`")) ", "}"
  let atTime := fun (t : Nat) => named.filter (·.time == t)
  -- how the tactic names an occurrence: its time point, and its position where it shares it
  let nameOf := fun (o : Occurrence) =>
    let here := atTime o.time
    let k := if byPos then o.pos else (here.findIdx? (·.pat == o.pat)).getD 0
    if here.size ≤ 1 then s!"{what} {target} #{o.time}" else s!"{what} {target} #{o.time} {k}"
  let ambiguous : Array Occurrence → TacticM Occurrence := fun ms => do
    let listing ← ms.toList.mapM fun o => return m!"\n  `{nameOf o}` — {o.pat} @ #{o.time}"
    throwError m!"{what} {target}: {ms.size} candidates — name one by its time point:\
      {MessageData.joinSep listing ""}"
  match at? with
  | none =>
      if h : named.size = 1 then return named[0] else ambiguous named
  | some (t, k?) =>
      let here := atTime t
      if here.isEmpty then
        throwError "{what} {target} #{t}: nothing named `{target}` at #{t}"
      match k? with
      | none => if h : here.size = 1 then return here[0] else ambiguous here
      | some k =>
          let pick? := if byPos then here.find? (·.pos == k) else here[k]?
          match pick? with
          | some o => return o
          | none => ambiguous here

/-- **The chase of the occurrence `F` at `slot` of a literal context by position**
(`Search.chaseByPosition?`, decided by the kernel's evaluation). -/
private def chaseByPositionE (registry ctx F slot : Expr) : MetaM (Option Expr) := do
  let r ← kernelNormalize (← mkAppM ``Search.chaseByPosition? #[registry, ctx, F, slot])
  match_expr r with
  | Option.some _ r => return some r
  | _ => return none

/-- Targeted `chase`: on the context fact named `f`, at the time point `at?` names, the move that
solves it by position, as the search does (`chaseByPositionE`): a `KU` premise by the origin of its
logging, any other premise of a node by its solution at an open position; then the search's
simplification (`stepCore`).  Any other fact is an error, which says so and points to `steps?`. -/
def chaseNamedCore (fStx : Ident) (at? : Option (Nat × Option Nat)) (usingStx? : Option Syntax) :
    TacticM Unit := do
  let g ← getMainGoal
  let rExpr ← g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    let o ← pickMatch "chase" fStx.getId at? true (← ctxFacts ctx)
    let some rExpr ← chaseByPositionE registry ctx o.pat o.slot
      | throwError "chase {fStx.getId}: nothing solves {o.pat} at #{o.time} by position: \
          `chase F` solves a `KU` premise of a step by the origin of its logging before the \
          step, and any other premise of a step at an open position, by the step or the chain \
          that supplies it; this occurrence is neither (its step may already have its \
          supplier).  `steps?` lists the steps that apply here."
    pure rExpr
  stepCore "chase" (some rExpr) usingStx?

/-- Targeted `origin`: `solveAction` on the observed action named `a`, at the time point `at?`
names, then the search's simplification (`stepCore`). -/
def originNamedCore (aStx : Ident) (at? : Option (Nat × Option Nat)) (usingStx? : Option Syntax) :
    TacticM Unit := do
  let g ← getMainGoal
  let rExpr ← g.withContext do
    let (sig, _, _, ctx) ← parseInteractiveGoal g
    let o ← pickMatch "origin" aStx.getId at? false (← ctxObserved ctx)
    pure (mkAppN (mkConst ``Reduction.solveAction) #[sig, o.slot, o.pat])
  stepCore "origin" (some rExpr) usingStx?

/-- `collide n`: `freshUnique` on the metavariable `?n`, then the search's simplification. -/
def collideCore (n : Nat) (usingStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let rExpr ← g.withContext do
    let (sig, _, _, _) ← parseInteractiveGoal g
    let idE ← mkAppM ``TermMetaId.mk #[mkNatLit n]
    let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
    let tsig ← mkAppM ``GActionSignature.toGTermSignature #[actionSig]
    let tE ← mkAppOptM ``GTerm.metaVar #[some tsig, some (mkConst ``TermMetaId), some idE]
    mkAppM ``Reduction.freshUnique #[tE]
  stepCore "collide" (some rExpr) usingStx?

/-! ## `certify` — synthesize in the elaborator, verify in the kernel

Running the search *in the kernel* would evaluate every candidate reduction it
considers (many times the checker work of the plan it finally emits) as allocated
terms — minutes, then memory.  Handing it to `native_decide` instead would put the
search inside the trusted evaluation, and the compiler's axiom into the proof.

`certify` does neither, and nor does `certify_leaf`, which is `certify` on the current
leaf.  The search runs compiled **during elaboration**, where
computation leaves no trace in the proof term, and hands over only its result: the plan, with an
explicit leaf for every case and a hint at each (`Search.leafPlanData`), and the leaves it hints
to Lean's context, encoded as signature-independent data and rebuilt as literal terms
(`leafPlanE`, `constraintE`).  The kernel checks the plan with the verified `checkLeafPlan`, and
evaluates the reflected closer of each leaf the search's test closes on the constraints the plan
names; a leaf only a test of a theory with a table of variants or a group closes is closed in
Lean's context, a theorem the kernel checks too (`closeWithLeafPlan`).  Fast search,
kernel-checked result, and the axioms of an ordinary proof.  `certify_all_traces` does the same over every trace
(`checkTree_sound`). -/

/-- **What a search run gives the rest of the tactic** (`runStages`), with the time of each
stage in milliseconds (`tamalean.timePhases`): the answer, `none` where the search found a
plan and the run stopped there, neither settled nor encoded (`tamalean.check "none"`); and the
number of nodes of the plan as settled. -/
structure SearchRun where
  answer? : Option Search.CertifyD
  searchMs : Nat
  settleMs : Nat := 0
  encodeMs : Nat := 0
  nodes : Nat := 0
  /-- The pieces of the plan with their frames, where its settling computed them
  (`Search.SettledPlan.framed`), for the framed check of this goal. -/
  framed? : Option Search.SliceHanded := none
  /-- Where the settling proposed a framed answer and the guard sent the answer back to the
  search's own settling, why (`Search.SettledPlan.fallback`). -/
  fallback? : Option String := none
  deriving Inhabited

/-- The milliseconds of the searches run since `withTiming` last started a command, failed
searches included (`runStages`), which the line of `tamalean.timing` reports with
`tamalean.timePhases`: a failed search logs no phases. -/
initialize searchMsRef : IO.Ref Nat ← IO.mkRef 0

/-- `f ()`, computed when the action runs and before the actions after it: the timers of
`runStages` read the clock between the stages, and a stage the compiler moved past that would be
counted in the next. -/
@[noinline] private def forceStage {α : Type} (f : Unit → α) : BaseIO α := pure (f ())

/-- **The stages of a search, run and timed** (`Search.CertifyStaged`): the search; then, where it
found a plan and `throughPlan` asks for it, settling the plan, and the plan with explicit leaves,
encoded; the answer is then the one-call search's (`Search.certifyStaged_finish`,
`Search.allTracesStaged_finish`). -/
private def runStages (search : Unit → Search.CertifyStaged) (throughPlan : Bool) :
    BaseIO SearchRun := do
  let t₀ ← IO.monoMsNow
  let staged ← forceStage search
  let t₁ ← IO.monoMsNow
  searchMsRef.modify (· + (t₁ - t₀))
  match staged with
  | .answered d => return { answer? := some d, searchMs := t₁ - t₀ }
  | .found settle =>
      if !throughPlan then return { answer? := none, searchMs := t₁ - t₀ }
      let settled ← forceStage settle
      let t₂ ← IO.monoMsNow
      let d ← forceStage settled.encode
      let framed? ← forceStage settled.framed
      let fallback? ← forceStage settled.fallback
      let t₃ ← IO.monoMsNow
      return { answer? := some d, searchMs := t₁ - t₀, settleMs := t₂ - t₁, encodeMs := t₃ - t₂
               nodes := settled.nodes, framed?, fallback? }

/-- **The settlings the searches were given, evaluated** (`evalSettlerImpl`), by their term, with
the declarations of the current file the term reaches as they were when it was compiled
(`SearchCompiled.localDeps`): a settling such as `fun D => Search.sliceSettled registry D`,
compiled for `evalExpr`, is specialized by the code generator to the model's instances
(`RegistryEvidence`); it is compiled once per process and model,
and each goal's search is given the value.  An entry is used only while those declarations are
unchanged (`SearchCompiled.localDepsCurrent`): in the language server a file's process outlives
its edits, and a model edited in the file of its goals is compiled again.  Goals elaborated at
once (`Elab.async`) share it; an entry is written whole, and two goals may both compile it. -/
initialize settlerCache : IO.Ref (Std.HashMap Expr (SearchCompiled.LocalDeps × NonScalar)) ←
  IO.mkRef {}

/-- **The settling `s`, a closed term, evaluated** over the copy of the signature the search runs
over (`SearchCompiled.boxSymbols`): the declaration the model's `record_registry` compiled for it
(`registeredSettler?`), evaluated with no compilation; else compiled once per process while the
declarations it reaches are unchanged (`settlerCache`). -/
private unsafe def evalSettlerImpl (s : Expr) : MetaM NonScalar := do
  if let some n ← registeredSettler? s then
    -- its code, from the model's module (or this file), which the interpreter runs as it runs the
    -- model's code the search is given; where it cannot, the term is compiled as below
    match (← getEnv).evalConst NonScalar (← getOptions) n (checkMeta := false) with
    | .ok v =>
        trace[tamalean.settler] "the settling compiled where the model is registered: \
          {.ofConstName n}"
        return v
    | .error e =>
        trace[tamalean.settler] "the settling compiled where the model is registered, \
          {.ofConstName n}, cannot be run here: {e}"
  let env ← getEnv
  if let some (deps, v) := (← settlerCache.get)[s]? then
    if SearchCompiled.localDepsCurrent env deps then
      trace[tamalean.settler] "the settling compiled earlier in this process"
      return v
    trace[tamalean.settler] "the settling compiled earlier in this process is out of date: \
      a declaration it reaches has changed"
  trace[tamalean.settler] "the settling compiled now"
  let sb ← SearchCompiled.boxSymbols s
  let v ← evalExpr NonScalar (← inferType sb) sb
  settlerCache.modify (·.insert s (SearchCompiled.localDeps env s, v))
  return v

initialize Lean.registerTraceClass `tamalean.settler

private unsafe def evalCertifyTaskImpl (f : Expr) (fuel : Nat) (throughPlan : Bool)
    (prio : Task.Priority := .default) (settler? : Option Expr := none) :
    MetaM (Task SearchRun) := do
  -- the search as a function of its fuel, which the compiled code runs when it is applied, on a
  -- thread of its own: Lean counts heartbeats per thread; with a settling, the search is a
  -- function of the settling first, which is given the settling evaluated once per file
  let natTo := ← mkArrow (mkConst ``Nat) (mkConst ``Search.CertifyStaged)
  let f ← SearchCompiled.boxSymbols f
  let f : Nat → Search.CertifyStaged ← if let some s := settler? then do
      let sv ← evalSettlerImpl s
      let h ← evalExpr (NonScalar → Nat → Search.CertifyStaged) (← mkArrow (← inferType s) natTo) f
      pure (h sv)
    else evalExpr (Nat → Search.CertifyStaged) natTo f
  BaseIO.asTask (prio := prio) (runStages (fun _ => f fuel) throughPlan)

/-- **The search, with no heartbeat limit, started**: the search `f`, evaluated compiled at the
fuel `fuel`, its stages run as a task with the priority `prio` (by default one of Lean's thread
pool), which is returned at once (`runStages`; `throughPlan`: a plan it finds is settled and
encoded too).  The task runs on a thread of its own, whose heartbeats Lean does not count toward
the limit of the tactic and of the kernel's checks of its answer, which keep their limits.  The
fuel bounds the search.  `certify` and `certify_all_traces` run their searches so, for a plan and
for a trace: over every trace, where no criterion closes a case, a failing search can run long,
and a search of a large model, such as WireGuard's step cases, longer. -/
@[implemented_by evalCertifyTaskImpl]
private def evalCertifyTask (_f : Expr) (_fuel : Nat) (_throughPlan : Bool)
    (_prio : Task.Priority := .default) (_settler? : Option Expr := none) :
    MetaM (Task SearchRun) :=
  return .pure { answer? := some (.failure "not evaluated"), searchMs := 0 }

/-- **The search, with no heartbeat limit** (`evalCertifyTask`), on a dedicated thread, waited
for. -/
private def evalCertifyUnlimited (f : Expr) (fuel : Nat) (throughPlan : Bool := true)
    (settler? : Option Expr := none) : MetaM SearchRun := do
  IO.wait (← evalCertifyTask f fuel throughPlan .dedicated settler?)

/-- **A search, prepared** (`certifyCurrentLeafPrepare`): the leaf `goal` it starts from, the
search as a closed term, a function of the fuel to its stages (`Search.CertifyStaged`), the fuel,
whether a plan it finds is settled and encoded (not under `tamalean.check "none"`), and the rest
of the proof of the leaf once the search has answered, which runs with `goal` as the main goal. -/
structure PreparedSearch where
  goal : MVarId
  search : Expr
  /-- The settling the search is given, a closed term, evaluated once per file
  (`settlerCache`); `search` is then a function of it first, and then of the fuel. -/
  settler? : Option Expr := none
  fuel : Nat
  throughPlan : Bool := true
  finish : SearchRun → TacticM Unit

/-- The prepared search started as a task of Lean's thread pool (`evalCertifyTask`). -/
private def PreparedSearch.start (p : PreparedSearch) : TacticM (Task SearchRun) := do
  profileitM Exception "tamalean search" (← getOptions) do
    p.goal.withContext (evalCertifyTask p.search p.fuel p.throughPlan .default p.settler?)

/-- The prepared search run at once, on a dedicated thread (`evalCertifyUnlimited`), and then the
rest of the proof of its leaf, the main goal. -/
def PreparedSearch.run (p : PreparedSearch) : TacticM Unit := do
  let answer ← profileitM Exception "tamalean search" (← getOptions) do
    p.goal.withContext (evalCertifyUnlimited p.search p.fuel p.throughPlan p.settler?)
  p.finish answer

/-- A witness the search returns, rebuilt as a literal term. -/
private def witnessE (sc : SymCtx) (w : Search.WitnessD) : MetaM Expr := do
  let termTy := mkApp2 (mkConst ``GTerm) sc.tsig groundE
  let steps ← w.mapM fun (rule, vals) => do
    return mkAppN (mkConst ``Witness.StepD.mk) #[sc.sig, natE rule, listE termTy (← vals.mapM (termE sc))]
  return listE (mkApp (mkConst ``Witness.StepD) sc.sig) steps

/-- What a trace built from a leaf must be (`Search.Wanted`), as a term: the formula it must
satisfy, whether it must pass the built-in redundancy criteria, and what it is called; `none`
when the search is asked for no trace. -/
private def wantedE (sig : Expr) (want? : Option (Expr × Bool × String)) : MetaM Expr := do
  match want? with
  | none => mkAppOptM ``Option.none #[some (mkApp (mkConst ``Search.Wanted) sig)]
  | some (ψ, builtinCriteria, noun) =>
      mkAppM ``Option.some
        #[mkAppN (mkConst ``Search.Wanted.mk) #[sig, ψ, toExpr builtinCriteria, mkStrLit noun]]

/-- **What the statement an attack refutes is over**: what the kernel checks of the trace before
the attack is reported (`Search.Wanted.accepts`), and what the report concludes. -/
inductive AttackOver where
  /-- Every trace (a lemma over every trace, entered through the bridge): the witness check, and
  the lemma is false. -/
  | everyTrace
  /-- The traces the built-in criteria keep, which `Witness.nonRedundantB` decides: the witness
  check and that check, and the lemma is false over them (`Witness.not_holdsNonRedundant_of_check`,
  the strong form). -/
  | builtinCriteria
  /-- The traces other criteria keep, which `Witness.nonRedundantB` does not decide (`why`), the
  lemma's formula bridgeable: the witness check alone, and the lemma is false over them by the
  bridge (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`, the general form). -/
  | bridge (why : String)

/-- The Boolean the kernel evaluates on a trace before the attack is reported includes
`Witness.nonRedundantB`. -/
private def AttackOver.builtinCriteria? : AttackOver → Bool
  | .builtinCriteria => true
  | _ => false

/-- A trace the search returns, rebuilt as a literal term for the kernel to check; `tacticName`
names the tactic in errors. -/
def witnessLiteral (tacticName : String) (sig registry : Expr) (w : Search.WitnessD) :
    MetaM Expr := do
  witnessE (← mkSymCtx tacticName sig registry) w

/-- A realization the construction returns, rebuilt as a literal term (`Witness.Realization`). -/
def realizationLiteral (tacticName : String) (sig registry : Expr) (r : Search.RealizationD) :
    MetaM Expr := do
  let sc ← mkSymCtx tacticName sig registry
  let termTy := mkApp2 (mkConst ``GTerm) sc.tsig groundE
  let termId := mkConst ``TermMetaId
  let timeId := mkConst ``TimeMetaId
  let nat := mkConst ``Nat
  let prod := fun (α β : Expr) => mkAppN (mkConst ``Prod [Level.zero, Level.zero]) #[α, β]
  let pair := fun (α β a b : Expr) =>
    mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[α, β, a, b]
  let terms ← r.terms.mapM fun (m, t) => do return pair termId termTy (termIdE m) (← termE sc t)
  let times := r.times.map fun (s, k) => pair timeId nat (timeE s) (natE k)
  let natPair := prod nat nat
  let providers := r.providers.map fun ((j, l), (i, k)) =>
    pair natPair natPair (pair nat nat (natE j) (natE l)) (pair nat nat (natE i) (natE k))
  return mkAppN (mkConst ``Witness.Realization.mk)
    #[sig, listE (prod termId termTy) terms, listE (prod timeId nat) times,
      listE (prod natPair natPair) providers]

/-- The witness check of the trace `w` against `ψ`, as a term (`Witness.check`). -/
private def witnessCheckE (sig registry carrier ψ w : Expr) : MetaM Expr :=
  return mkAppN (mkConst ``Witness.check) #[sig, ← destructorsE registry, registry, carrier, ψ, w]

/-! ## The trace reported: its redundancy elimination

A trace `certify` builds from a leaf, once the Boolean the kernel evaluates on a reported trace
is true on it (`Search.Wanted.accepts`), is run through the redundancy elimination of the
criteria the statement is over, or of the model's for a statement over every trace
(`Search.eliminateWitness`, `Tamalean/Engine/Search/Elimination.lean`).  Where the elimination
changes nothing, the trace is reported as it is.  Where it changes the trace and that Boolean is
true on the result, the result is reported, and the kernel checks it in the trace's place.  Where
the Boolean is false on the result, the trace is reported as it is, with a note: that the trace
is redundant under the criteria and that eliminating its redundancy removes the violation (for a
formula that mentions `KU`), or why the result is rejected.  Over the built-in criteria, which the
kernel's check decides, and over any criteria that check decides where the trace passes it, the
trace is kept by them already, and is reported as it is, without the elimination.  The elimination is the proof library's, passed by name, and runs
interpreted. -/

/-- The redundancy elimination of an encoded witness (`Search.eliminateWitness`), compiled. -/
abbrev EliminateFn := Search.WitnessD → Search.EliminationD

private unsafe def evalEliminateImpl (e : Expr) : MetaM EliminateFn :=
  evalExpr EliminateFn (mkConst ``EliminateFn) e

@[implemented_by evalEliminateImpl]
private def evalEliminate (_e : Expr) : MetaM EliminateFn := return fun _ => .unchanged

/-- **The redundancy elimination of a trace `certify` built** (`w`), under the criteria `R`,
with what the kernel evaluates on a reported trace: the witness check against `ψ`, and
`Witness.nonRedundantB` with the data `D` where `builtin` (`Search.Wanted.accepts`); `noun` names
the trace.  Where `Witness.nonRedundantB` decides `R` (`builtinKeeps?`) and the trace passes it,
the criteria keep it, and it is reported as it is: the elimination would only reorder its steps.
Whatever goes wrong in building or running it leaves `w` as it is. -/
private def eliminatedTrace (sig registry R D ψ : Expr) (builtin : Bool) (noun : String)
    (w : Search.WitnessD) : MetaM Search.EliminationD := do
  let decided ← try pure ((← Witness.Tactic.builtinKeeps? sig registry R) matches Except.ok _)
    catch _ => pure false
  try
    -- the trace's type and the elimination are the proof library's, named by their literals
    let dI ← destructorsE registry
    let gstep := mkApp2 (mkConst `Tamalean.Metatheory.GStep) sig dI
    let toTrace ← mkAppOptM `Tamalean.Metatheory.Witness.traceOfD
      #[some sig, some dI, some registry, none]
    let elim ← mkAppM `Tamalean.Metatheory.RedundancyCriteria.eliminate #[R]
    let rule ← mkAppOptM `Tamalean.Metatheory.GStep.lawfulRule #[some sig, some dI]
    let val ← mkAppOptM `Tamalean.Metatheory.GStep.valuation #[some sig, some dI]
    let want := mkAppN (mkConst ``Search.Wanted.mk) #[sig, ψ, toExpr builtin, mkStrLit noun]
    let f ← mkAppOptM ``Search.eliminateWitness
      #[some sig, some dI, some gstep, some registry, none, some D, some want, some (toExpr decided),
        some toTrace, some elim, some rule, some val]
    return (← evalEliminate (← instantiateMVars f)) w
  catch _ => return .unchanged

/-- What a report says of a trace that is reported as built, its redundancy elimination under
`criteria` rejected (`Search.EliminationD.rejected`): that the trace is redundant under them, and
that eliminating its redundancy removes the violation (an attack) or the witness (the formula of
an exists-trace lemma); or, where the formula is not what fails, why the result is no `noun`. -/
private def rejectedNote (noun criteria : String) (formulaFails : Bool) (why : String) : String :=
  if formulaFails then
    let removed := if noun == "attack" then "removes the violation"
      else "removes the witness: the formula does not hold on the result"
    s!"the trace is redundant under {criteria}, and eliminating its redundancy {removed}"
  else s!"its redundancy elimination under {criteria} is no {noun}: {why}"

/-- The nodes of an encoded plan with explicit leaves, its eager splits (`Reduction.kuImplicit`) and
its merges (`Reduction.kuUnique`, `Reduction.kdUnique`). -/
private partial def leafPlanDStats : Checker.LeafPlanD → Nat × Nat × Nat
  | .leaf _ => (1, 0, 0)
  | .reduce r cases =>
      let (n, k, m) := cases.foldl
        (fun (a, b, c) p => let (x, y, z) := leafPlanDStats p; (a + x, b + y, c + z)) (0, 0, 0)
      (n + 1, k + (match r with | .kuImplicit _ _ => 1 | _ => 0),
        m + match r with | .kuUnique _ _ _ | .kdUnique _ _ _ => 1 | _ => 0)

/-- How often each closer of `cs` occurs, as text: `atomDistinctClash ×11, openContra ×4`. -/
private def closerCounts (cs : List NamedCloser) : String :=
  let names := cs.map NamedCloser.name
  ", ".intercalate (names.eraseDups.map fun n => s!"{n} ×{(names.filter (· == n)).length}")

/-- The statistics line of a plan as checked (`tamalean.certifyStats`): its nodes, its leaves (in
Lean's context, and by a reflected closer, counted by closer), its eager splits and merges, and the
traces it is checked over. -/
private def leafPlanStats (tacticName over : String) (d : Search.LeafPlanData) : String :=
  let (nodes, splits, merges) := leafPlanDStats d.plan
  let (k, j) := (d.leaves.length, d.closers.length)
  let n := k + j
  let all := if n == 1 then "" else "all "
  let leaves :=
    if n == 0 then "no leaf"
    else if k == n then s!"{Search.plural n "leaf" "leaves"}, {all}closed in Lean's context"
    else if j == n then
      s!"{Search.plural n "leaf" "leaves"}, {all}by a reflected closer: {closerCounts d.closers}"
    else
      s!"{Search.plural n "leaf" "leaves"} ({k} closed in Lean's context, {j} by a reflected \
        closer: {closerCounts d.closers})"
  let wide := if d.provedWide == 0 then ""
    else s!" ({Search.plural d.provedWide "leaf" "leaves"} proved only from the constraints its \
      closing test does not need)"
  s!"{tacticName}: plan of {nodes} nodes, {leaves}{wide}, {splits} eager splits, {merges} merges, \
    checked over {over}"

/-- The census line of a plan (`tamalean.certifyStats`): its reductions by kind, most frequent
first, the `substitute` steps that follow the use of a source case or a table entry at once
(`Search.LeafAcc.tally`), and the plan nodes below a fresh name's graph source, with those below a
`freshUnique` that starts one of its cases (`Search.freshCensus`). -/
private def leafPlanCensus (tacticName : String) (d : Search.LeafPlanData) : String :=
  let kinds := (d.kinds.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)).map
    fun (k, n) => s!"{k} {n}"
  s!"{tacticName}: census: {", ".intercalate kinds}; {d.afterSource} substitute steps right \
    after a source case or table entry; {d.freshNodes.get.1} nodes below a fresh name's source, \
    {d.freshNodes.get.2} of them below a freshUnique at its case"

/-- Close the current interactive leaf with the plan with explicit leaves `data`, through
`closeWithLeafPlan`; the plan as checked, with the time of closing. -/
private def closeCurrentLeafWithLeaves (tactic : String) (data : Search.LeafPlanData)
    (graph? : Option GraphData := none) (handed? : Option Search.SliceHanded := none) :
    TacticM (Search.LeafPlanData × CloseTimes) := do
  let g ← getMainGoal
  let d ← g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    closeWithLeafPlan tactic g sig registry dt ctx htr hfu data graph? handed?
  replaceMainGoal []
  return d

/-! ### Whether the lemma is inside the completeness statements -/

/-- **What `certify` checks of the lemma before it searches** (`Search.certifyScopeIssues`): how
its warning names the lemma (`lemmaNameOf`), the lemma's formula, where the statement gives one,
whether the search is a step case of an induction, the issues that a warning named already,
which the warning of a later step case leaves out, and the warnings logged
(`withScopeWarnings`). -/
structure ScopeCheck where
  name : String
  formula : Option Expr
  stepCase : Bool := false
  warned : IO.Ref (List String)
  logged : IO.Ref (Array String)

/-- **How the warning names the lemma of the goal `t`**: by the constant its statement is
written with (`Lemmas.l` of a `.spthy` file, or a definition of the user's), else by the
declaration the proof is of, else as `this lemma`. -/
def lemmaNameOf (t : Expr) : TacticM String := do
  let t ← instantiateMVars t
  let t := if t.isAppOfArity ``Not 1 then t.appArg! else t
  let last := fun (n : Name) => match (privateToUserName n).eraseMacroScopes with
    | .str _ s => some s
    | _ => none
  if let some c := t.getAppFn.constName? then
    if ![`Tamalean.Engine, `Tamalean.Metatheory, `Tamalean.Spec].any (·.isPrefixOf c) then
      if let some s := last c then return s!"the lemma `{s}`"
  if let some d ← Lean.Elab.Term.getDeclName? then
    if let some s := last d then
      if !s.startsWith "_" then return s!"the lemma `{s}`"
  return "this lemma"

/-- **The issues of the lemma and of its seed** (`Search.certifyScopeIssues`), for the search
from the seed `ctx` in normal form over `registry`, with the reused lemmas `lemmasExpr` seeded and
`hypotheses` induction hypotheses, and those of the model's rules (`Search.modelIssues`), read
through the union of the criteria's data `D` where they have one: evaluated compiled, as the
search is. -/
def scopeIssues (sc : ScopeCheck) (sig registry D lemmasExpr ctx : Expr) (hypotheses : Nat) :
    MetaM (List Search.ScopeIssue) := do
  let T ← mkAppMI ``GRuleRegistry.theory #[registry]
  let seeded ← mkAppM ``ReusableLemma.seededFormulas #[lemmasExpr, ctx]
  let hyps ← if hypotheses == 0 then mkListLit (← mkAppM ``NNFFormula #[sig]) []
    else mkAppM ``Induction.hypothesisFormulas #[mkNatLit hypotheses, ctx]
  let φ? ← match sc.formula with
    | some φ => mkAppM ``Option.some #[φ]
    | none => mkAppOptM ``Option.none #[some (← mkAppM ``TraceFormula #[sig])]
  let issues ← mkAppM ``Search.certifyScopeIssues #[T, φ?, toExpr sc.stepCase, seeded, hyps, ctx]
  let union ← mkAppM ``List.head? #[← mkAppM ``CriteriaData.unions #[D]]
  let issues ← mkAppM ``List.append #[issues, ← mkAppM ``Search.modelIssues #[registry, union]]
  return Search.ScopeIssue.decode (← evalStrings (← mkAppM ``Search.ScopeIssue.encode #[issues]))

/-- **The warning of the issues `issues`, and the note a report adds** where the search ends
without a verdict at a leaf with no move (`Search.scopeMessages`): the warning names only the
issues no warning named before (`ScopeCheck.warned`), and is `none` where there is none. -/
def scopeWarningAndNote (sc : ScopeCheck) (issues : List Search.ScopeIssue) :
    TacticM (Option String × Option String) := do
  if issues.isEmpty then return (none, none)
  let before ← sc.warned.get
  let new := issues.filter fun i => !before.contains i.what
  sc.warned.set (before ++ new.map (·.what))
  return ((Search.scopeMessages sc.name new)[0]?, (Search.scopeMessages sc.name issues)[1]?)

/-- Log the warning `w` of `sc` (`scopeWarningAndNote`), and record it (`withScopeWarnings`). -/
def logScopeWarning (sc : ScopeCheck) (w : String) : TacticM Unit := do
  logWarning w
  sc.logged.modify (·.push w)

/-- **Run `k`, keeping the warnings `certify` logged before its searches where `k` fails**: the
part of a goal whose error is reported drops the messages the part logged (`onEachPart`,
`onEachPartSearched`, by `TacticM`'s backtracking `try`), and a warning of `logged` the log no
longer has is logged again, before the error. -/
def withScopeWarnings (logged : IO.Ref (Array String)) (k : TacticM Unit) : TacticM Unit :=
  Lean.Elab.Tactic.tryCatch k fun e => do
    let kept ← (← Core.getMessageLog).unreported.toList.mapM fun m => m.data.toString
    for w in ← logged.get do
      unless kept.contains w do logWarning w
    throw e

/-- **The line of `tamalean.timePhases`** for a goal closed from the search run `run`, the
times of closing it `times`: the milliseconds of each part of the work. -/
private def logPhases (tacticName : String) (run : SearchRun) (times : CloseTimes) :
    TacticM Unit := do
  unless tamalean.timePhases.get (← getOptions) do return
  let mode := tamalean.check.get (← getOptions)
  let plan := match run.answer? with
    | none => "a plan, neither settled nor encoded"
    | some (.trace w _) => s!"a trace of {w.length} steps"
    | some _ => s!"a plan of {run.nodes} nodes"
  logInfo s!"{tacticName}: phases (tamalean.check \"{mode}\"): search {run.searchMs} ms, \
    settling {run.settleMs} ms, encoding {run.encodeMs} ms, terms {times.termsMs} ms, check \
    {times.checkMs} ms; {plan}"

/-! ### The verdicts of `certify`

`certify` reports a verdict on a lemma in an error: an attack (`answerPlan`), or a proof that no
trace satisfies the formula of an exists-trace goal, or that none violates the lemma of a negated
one, whose goal is that such a trace exists (`certifyWitnessCore`).  The fixed text of each
verdict's message is a constant here, which the message is built from, after the tactic's name,
and which `failureOutcome` compares an error with to read its outcome. -/

namespace Verdicts

/-- An attack on a lemma over every trace.  The message goes on with who checked the trace, a
note on its redundancy elimination, and the trace. -/
def lemmaFalse : String := "the lemma is false: the search found an attack, and"

/-- An attack on a lemma over non-redundant traces, under the built-in criteria or through the
bridge.  The message goes on as `lemmaFalse`'s. -/
def lemmaFalseOverNonRedundant : String :=
  "the lemma is false over non-redundant traces: the search found an attack, and"

/-- No trace violates the lemma, which the goal negates. -/
def lemmaHolds : String :=
  "the lemma holds: the search found a proof of it, so no trace violates it"

/-- No trace satisfies the formula. -/
def noTraceSatisfies : String :=
  "no trace satisfies the formula: the search found a proof of its negation"

/-- No non-redundant trace violates the lemma, which the goal over non-redundant traces negates. -/
def lemmaHoldsOverNonRedundant : String :=
  "the lemma holds over non-redundant traces: the search found a proof of it, so no non-redundant \
    trace violates it"

/-- No non-redundant trace satisfies the formula, the goal's over non-redundant traces. -/
def noNonRedundantTraceSatisfies : String :=
  "no non-redundant trace satisfies the formula: the search found a proof of its negation over \
    non-redundant traces"

/-- No trace of the textbook attacker violates the lemma, which the goal negates. -/
def lemmaHoldsAgainstTextbook : String :=
  "the lemma holds against the textbook attacker: the search found a proof of it against the \
    registry's attacker, which the bridge from the textbook attacker carries over, so no trace \
    violates it"

/-- No trace of the textbook attacker satisfies the formula. -/
def noTextbookTraceSatisfies : String :=
  "no trace of the textbook attacker satisfies the formula: the search found a proof of its \
    negation against the registry's attacker, which the bridge from the textbook attacker \
    carries over"

/-- The fixed parts of a reported attack message as the subsequent parts vary, e.g., stating
how the attack got checked and the actual attack trace. -/
def attacks : List String := [lemmaFalse, lemmaFalseOverNonRedundant]

/-- The messages that no trace satisfies the goal, which have no part that varies. -/
def noTraces : List String :=
  [lemmaHolds, noTraceSatisfies, lemmaHoldsOverNonRedundant, noNonRedundantTraceSatisfies,
    lemmaHoldsAgainstTextbook, noTextbookTraceSatisfies]

end Verdicts

/-- **The plan a search answered** (`certifyCurrentLeafPrepare`), on the leaf that is the main
goal, with `sig`, `registry` and `D` the leaf's signature, registry and the criteria's data: a
failure is reported as `tacticName`'s, with `failureHint`, and a trace as an attack, once the
kernel accepts it, or as an error where it does not.  Under `tamalean.check "native"` or `"none"`
the kernel does not check the trace: the search's compiled check accepted it, and the report
says so. -/
private def answerPlan (tacticName failureHint : String) (attack? : Option (Expr × AttackOver))
    (sig registry D : Expr) (answer : Search.CertifyD) : TacticM Search.LeafPlanData := do
  match answer with
  | .plan d => pure d
  | .trace w₀ text₀ =>
      let some (ψ, over) := attack?
        | throwError "{tacticName}: the search returned a trace that was not asked for"
      -- the trace reported: its redundancy elimination under the criteria the leaf was
      -- entered over (the statement's, or the model's for a lemma over every trace), where
      -- that changes it and the same Boolean is true on the result
      let criteria := match over with
        | .everyTrace => "the model's criteria"
        | _ => "the statement's criteria"
      let (w, text, note) ← match ← eliminatedTrace sig registry (← recoverNonRedundantHyp).1
          D ψ over.builtinCriteria? "attack" w₀ with
        | .eliminated w' text' =>
            pure (w', text', s!"\nThe redundancy elimination of {criteria} changes the trace \
              built from a leaf of the search ({w₀.length} steps) into the one below.")
        | .rejected fails why =>
            -- over the built-in criteria the kernel checks that they keep the trace
            pure (w₀, text₀, if over.builtinCriteria? then "" else
              s!"\n{(rejectedNote "attack" criteria fails why).capitalize}; the trace below \
                is the one built from a leaf of the search.")
        | .unchanged => pure (w₀, text₀, "")
      let wE ← witnessE (← mkSymCtx tacticName sig registry) w
      -- the kernel evaluates the check: only a trace it accepts is reported as an attack
      let carrier ← carrierE registry
      let dI ← destructorsE registry
      let chk ← witnessCheckE sig registry carrier ψ wE
      let chk := if over.builtinCriteria? then
          mkApp2 (mkConst ``and) chk
            (mkAppN (mkConst ``Witness.nonRedundantB) #[sig, dI, registry, carrier, D, wE])
        else chk
      let byKernel := (← checkMode).byKernel
      let (ok, ms) ← if byKernel then kernelAccepts chk else pure (true, 0)
      unless ok do
        throwError "{tacticName}: the search failed, and the kernel does not confirm the \
          trace built from one of its open leaves, which the compiled check accepts as an \
          attack; so no attack is reported, and the leaf stays a candidate:\n{text}"
      if byKernel && tamalean.certifyStats.get (← getOptions) then
        logInfo s!"{tacticName}: attack of {w.length} steps, checked by the kernel in {ms} ms"
      -- who checked the trace (`tamalean.check`)
      let mode := tamalean.check.get (← getOptions)
      let checked := if byKernel then "the kernel checked" else
        s!"the search's compiled check found (`tamalean.check` is \"{mode}\": the kernel did \
          not check it)"
      let trace := s!"attack trace ({w.length} steps; ~n is a fresh name, $c a public \
        name):\n{text}"
      match over with
      | .everyTrace =>
          throwError "{tacticName}: {Verdicts.lemmaFalse} {checked} that it is a trace of the \
            model that violates the lemma{note}\n{trace}"
      | .builtinCriteria =>
          -- the strong form: the trace is one the criteria keep, which the check decides
          throwError "{tacticName}: {Verdicts.lemmaFalseOverNonRedundant} {checked} that it is a \
            trace of the model that violates the lemma's formula and passes the model's \
            redundancy criteria, the built-in ones, which `Witness.nonRedundantB` \
            decides{note}\n{trace}"
      | .bridge why =>
          -- the general form: the bridge takes the trace to the traces the criteria keep
          throwError "{tacticName}: {Verdicts.lemmaFalseOverNonRedundant} {checked} that it is a \
            trace of the model that violates the lemma's formula.  The kernel's check of a trace \
            does not decide these criteria ({why}), and need not: the formula is bridgeable, so \
            the trace's redundancy elimination is a trace they keep that violates it too \
            (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`){note}\n{trace}"
  | .failure msg => throwError "{tacticName}: {msg}\n{failureHint}"

/-- Shared back half of `certify`, `certify_leaf` and `certify_all_traces`, **prepared**: the
search from the current interactive leaf, and the rest, which reifies its result as a literal
plan and lets the kernel check it (`PreparedSearch`; `PreparedSearch.run` runs the search and the
rest, `onEachPartSearched` the searches of several parts at once).  A failed search is reported
as `tacticName`'s, suggesting `tacticName` at twice the fuel, and then `failureHint`.

The leaf is one entered over non-redundant traces.  The search runs with the data of the criteria
of its `hnonredundant` (`searchCriteria`): it splits pairs eagerly, merges and orders as they let
it, and closes a leaf by a forbidden pattern of theirs.  Its plan comes with an explicit leaf for
every case, each hinted by the search's oracle (`Search.leafHint`), is
checked with `checkLeafPlan`, which evaluates the reflected closer of each leaf hinted to one, and
its leaves hinted to Lean's context are closed there (`closeWithLeafPlan`).  The statistics
(`tamalean.certifyStats`) are of the plan as checked.

A leaf entered over the traces no criteria keep (`certify_all_traces`, `refute_enter all_traces`)
is one over every trace: the search runs with the data of no criteria and the registry's graph
sources over every trace (`DefaultGraphSources`), and the plan is checked with `checkLeafPlan` and
the data of no criteria, through `checkTree_sound`.

**Its sources.**  The search reads the handwritten sources of a `using` clause first, then the
registry's graph sources, its source table's entries among them (`leafData`), then the rules.
No trace is built there, and when the leaf a report is about is solved, or one the search is
stuck at, the report adds the note that says so and points to `certify` (`Search.noTraceNote`).

**A lemma, and no trace.**  `onLemma` says that the leaf is the seed of a lemma, or a step case of
one (`certify`, `certify_all_traces`), not a leaf of a hand proof (`certify_leaf`).  On a lemma,
where no trace is asked for (`certify_all_traces`, and `certify` without `attack?`), the search
stops at the first leaf it reaches for want of a move, not of fuel, where no plan closes the
lemma any more (`Search.allTracesData`), and the report is about that leaf.

**An attack.**  `attack?` is the negation of the lemma's formula, and what the statement is over
(`AttackOver`), when the leaf is the seed of a lemma (`certify`, not `certify_leaf`).
With `attack?`, the search stops at the first leaf it reaches for want of a move, not of fuel, on
whose trace the Boolean below, compiled, is true (`Search.Wanted.accepts`), and returns that trace
(`Search.certifyData`), as Tamarin stops at its first solved constraint system; it passes over a
leaf whose trace is rejected.  That trace is run through the redundancy elimination of the criteria
the leaf was entered over (`eliminatedTrace`): where the elimination changes it and the same
Boolean is true on the result, the result is the trace reported, and the report says so.  The
kernel then evaluates the same Boolean on the trace reported, rebuilt as a
literal term (`Witness.check`, and `Witness.nonRedundantB` for a statement over the traces the
built-in criteria keep, which it decides), and only a trace the kernel accepts is reported as an
attack: over other criteria the bridge takes it to the traces they keep.  The goal cannot be
proved either way: the report is an error.  `noAttackNote` is what a report adds when the leaf it
reports is solved, or one the search is stuck at, and no trace was asked for.

**Prepared, then run.**  What comes before the search (the leaf in normal form, the criteria's
data, the seeded lemmas) is done here, and the search is returned as a closed term with the rest
as a function of its answer, so that the searches of several parts of a goal can run at once. -/
private def certifyCurrentLeafPrepare (tacticName failureHint : String)
    (usingStx? : Option Syntax) (fuel : Nat) (lemmasStx? : Option Syntax)
    (attack? : Option (Expr × AttackOver) := none)
    (noAttackNote : List String := []) (rankedStx? : Option Syntax := none)
    (hypotheses : Nat := 0) (nrLemmasStx? : Option Syntax := none) (onLemma : Bool := false)
    (scope? : Option ScopeCheck := none) :
    TacticM PreparedSearch := do
  let opts ← getOptions
  -- the search starts from the leaf in normal form
  let g ← profileitM Exception "tamalean normalize" opts <| normalizeLeafGoal (← getMainGoal)
  replaceMainGoal [g]
  g.withContext do
    let (sig, registry, _, ctx) ← parseInteractiveGoal g
    let R := (← recoverNonRedundantHyp).1
    let noCriteria ← isNoCriteria R
    let criteria? := some R
    -- the lemmas seeded into the leaf, which a report's solved check exempts
    let lemmasExpr ← elabSeededLemmas registry lemmasStx? nrLemmasStx?
    -- the registry's graph sources, with the handwritten ones of a `using` clause in front, which
    -- the search reads as the kernel will
    let ⟨D, graph?⟩ ← profileitM Exception "tamalean leafData" opts do
      leafData tacticName registry criteria? (← elabUsing sig usingStx?)
        (← certifyHeuristic? sig registry rankedStx? (induction := hypotheses != 0))
        (underRestrictions := criteria?.isSome)
    -- the induction hypotheses of a step case, the formulas before its constraint `last`, one
    -- per conjunct of the lemma (`Induction.hypothesesIn`), which the search marks
    let D ← if hypotheses == 0 then pure D else
      mkAppM ``CriteriaData.withHypotheses
        #[D, ← mkAppM ``Induction.hypothesisFormulas #[mkNatLit hypotheses, ctx]]
    -- the search runs compiled, here in the elaborator: no axiom, no kernel work; it runs once,
    -- and a failure is reported from that search
    let raise := toExpr s!"`{tacticName} {fuel * 2}`"
    let want ← wantedE sig (attack?.map fun (ψ, over) => (ψ, over.builtinCriteria?, "attack"))
    -- before the search: where the lemma or its seed fails a condition of the completeness
    -- statements, a warning, and a note for a report at a leaf with no move
    let scopeNote ← match scope? with
      | some sc => do
          let (warning?, note?) ← scopeWarningAndNote sc
            (← profileitM Exception "tamalean scope" opts <|
              scopeIssues sc sig registry D lemmasExpr ctx hypotheses)
          if let some w := warning? then logScopeWarning sc w
          pure note?.toList
      | none => pure []
    let probablyFalse := noAttackNote ++ scopeNote
    -- the plan comes with an explicit leaf for every case, hinted; the search runs with no
    -- heartbeat limit, since its fuel bounds it (`evalCertifyTask`); over every trace, on a
    -- lemma, where it builds no trace, it stops at the first leaf with no move
    -- (`Search.allTracesData`)
    -- in stages (`Search.CertifyStaged`), which run through give `Search.allTracesData`'s and
    -- `Search.certifyData`'s answers (`Search.allTracesStaged_finish`,
    -- `Search.certifyStaged_finish`)
    -- `tamalean.settle "slice"` under `"kernel"` or `"native"`: the found plan settled by its
    -- read trace
    -- (`Search.certifyStagedWith`), whose plans only the framed checker need accept; under no
    -- other mode (the search's own settling in its place)
    -- a framed answer goes only to the framed check: where the file lacks its soundness, which
    -- the framed check needs (`framedProof`), the search's own settling in its place
    let framedSound := (← getEnv).contains `Tamalean.Metatheory.Refutation.Checker.checkTree_sound
    let slice ← if tamalean.settle.get (← getOptions) == "slice" &&
        ((← checkMode) == .kernel || (← checkMode) == .native) then do
        unless (← getEnv).contains sliceSettledName do
          throwError "{tacticName}: tamalean.settle \"slice\" needs \
            `import Tamalean.Engine.Tactics.FramedCheck`"
        pure framedSound
      else pure false
    let settled? ← if slice then some <$> mkAppM sliceSettledName #[registry, D] else pure none
    -- the settling as a function of the criteria data, which is evaluated once per file
    -- (`settlerCache`): compiled with the goal's search, the code generator would specialize it
    -- to the model's instances for every goal
    let settler? ← if !slice then pure none else some <$> do
      withLocalDeclD `D (← inferType D) fun x => do
        mkLambdaFVars #[x] (← mkAppM sliceSettledName #[registry, x])
    let searchWith := fun (settled? : Option Expr) (fuelE : Expr) =>
      match settled? with
      | none =>
          if onLemma && attack?.isNone then mkAppM ``Search.allTracesStaged
            #[registry, D, lemmasExpr, fuelE, ctx, raise, toExpr probablyFalse]
          else mkAppM ``Search.certifyStaged
            #[registry, D, lemmasExpr, fuelE, ctx, raise, want, toExpr probablyFalse]
      | some settled =>
          if onLemma && attack?.isNone then mkAppM ``Search.allTracesStagedWith
            #[settled, registry, D, lemmasExpr, fuelE, ctx, raise, toExpr probablyFalse]
          else mkAppM ``Search.certifyStagedWith
            #[settled, registry, D, lemmasExpr, fuelE, ctx, raise, want, toExpr probablyFalse]
    let search := searchWith settled?
    let f ← withLocalDeclD `fuel (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← search x)
    -- what is evaluated: with a settling, the search as a function of it, then of the fuel
    let fEval ← match settler? with
      | none => pure f
      | some s => withLocalDeclD `settle (← inferType s) fun sv =>
          withLocalDeclD `fuel (mkConst ``Nat) fun x => do
            mkLambdaFVars #[sv, x] (← searchWith (some (mkApp sv D)) x)
    -- with `tamalean.searchCompiled`, an error where the search would run interpreted code
    profileitM Exception "tamalean searchCompiled" opts <|
      Tamalean.Engine.SearchCompiled.checkSearchCompiled tacticName f
    -- under `tamalean.check "none"` a plan the search finds is neither settled nor encoded
    let throughPlan := (← checkMode) != .unchecked
    -- the rest, once the search has answered, on the leaf `g`, the main goal
    let finish : SearchRun → TacticM Unit := fun run =>
        profileitM Exception "tamalean finish" opts do
          let some answer := run.answer? | do
            -- the search found a plan, which nothing checks: the leaf is closed by `sorry`
            admitUnchecked g
            replaceMainGoal []
            logPhases tacticName run {}
          let plan ← g.withContext
            (answerPlan tacticName failureHint attack? sig registry D answer)
          if let some why := run.fallback? then
            trace[tamalean.kernelPieces] "{tacticName}: the framed answer the settling proposed \
              is not taken ({why}); the plan is the search's own settling's"
          -- the statistics of the plan as checked
          -- the pieces the settling computed with the plan (`tamalean.settle "slice"`), for the
          -- framed check of this goal
          let (d, times) ← closeCurrentLeafWithLeaves tacticName plan graph? run.framed?
          logPhases tacticName run times
          if tamalean.certifyStats.get (← getOptions) then
            let over := if noCriteria then "every trace"
              else if (graph?.bind (·.hnr?)).isSome then
                "non-redundant traces, with the sources under the restrictions of the trace"
              else "non-redundant traces"
            logInfo (leafPlanStats tacticName over d)
            logInfo (leafPlanCensus tacticName d)
          if tamalean.certifyTrace.get (← getOptions) then
            let lines := "\n".intercalate d.trace.get
            logInfo m!"{tacticName}: the plan in Tamarin's proof syntax:\n{lines}"
    return { goal := g, search := fEval, settler?, fuel, throughPlan, finish }

/-- `certifyCurrentLeafPrepare`, and the search and the rest run at once. -/
private def certifyCurrentLeafCore (tacticName failureHint : String)
    (usingStx? : Option Syntax) (fuel : Nat) (lemmasStx? : Option Syntax)
    (attack? : Option (Expr × AttackOver) := none)
    (noAttackNote : List String := []) (rankedStx? : Option Syntax := none)
    (hypotheses : Nat := 0) (nrLemmasStx? : Option Syntax := none) (onLemma : Bool := false) :
    TacticM Unit := do
  (← certifyCurrentLeafPrepare tacticName failureHint usingStx? fuel lemmasStx? attack?
    noAttackNote rankedStx? hypotheses nrLemmasStx? onLemma).run

/-- `certify_leaf [fuel] [using S] [with lemmas]` — seed the lemmas into the current
interactive leaf (not those the leaf already holds), run compiled, untrusted plan search from it, then verify the emitted plan in the
kernel.  The finisher of mixed-mode proofs: guide the interesting steps by name, and let the
search close the remaining branch. -/
def certifyLeafCore (usingStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) (nrLemmasStx? : Option Syntax := none) :
    TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    refuseRestricted "certify_leaf" registry lemmasStx?
  seedWithClause lemmasStx? nrLemmasStx?
  certifyCurrentLeafCore "certify_leaf"
    "(continue by hand from this leaf with \
`steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)"
    usingStx? fuel lemmasStx? (nrLemmasStx? := nrLemmasStx?)

/-- **A goal a trace proves against the textbook attacker, from the same goal against the
registry's attacker**: for a goal over `registry.textbook`, the main goal is closed by the one-way
bridge (`TextbookAttacker.sat_of_moduloSat`, `TextbookAttacker.not_holds_of_not_moduloHolds`, and
over normalized traces `satNormalized_of_sat`, `not_holdsNormalized_of_not_holds`), applied to a new
main goal, the same statement over `registry`.  The bridge asks the model's requirements
(`TextbookRequirements`) and a bridgeable formula (no `KU`, time points guarded, closed); without
them the goal is refused here, before any search.  Returns the goal that new one is, and
`registry`; any other goal is left as it is, with `none`. -/
def liftTextbookWitness (goal : Witness.Tactic.WitnessGoal) :
    TacticM (Witness.Tactic.WitnessGoal × Option Expr) := do
  let g ← getMainGoal
  g.withContext do
    let what := if goal.attack then "an attack" else "a witness"
    match ← Witness.Tactic.textbookLift? goal with
    | none => return (goal, none)
    | some (.error (.requirements why)) =>
        throwError "certify: this goal is stated against the textbook attacker \
          (`registry.textbook`), and {what} of the registry's attacker is one of the textbook \
          attacker only for a model with the requirements of the bridge: {why}"
    | some (.error (.formula why)) =>
        throwError "certify: this goal is stated against the textbook attacker \
          (`registry.textbook`), and {what} of the registry's attacker is one of the textbook \
          attacker only for a formula without `KU`, with its time points guarded, and closed: \
          {why}.  A trace of the textbook attacker can be supplied with `witness w`."
    | some (.ok (lifted, stmt, lift)) =>
        let m ← Witness.Tactic.assignTextbookLift "certify" g stmt lift
        replaceMainGoal [m]
        return (lifted, some lifted.registry)

/-- **`certify` on a goal a trace proves** (`Witness.Tactic.witnessGoal?`,
`Witness.Tactic.nonRedundantGoal?`): an exists-trace lemma, or the negation of an all-traces
lemma, over every trace or over non-redundant traces.  The trace is built from the search for a
proof of
the opposite all-traces lemma (the lemma itself, for its negation; the negation of the formula,
for an exists-trace lemma) **over non-redundant traces**: the traces the goal's criteria keep,
or, for a goal over every trace, the model's, which keep every trace when it declares none.  That
lemma is stated over them on a goal of its own, which is entered as it is, with no bridge, and
then discarded: only the trace is used, and a non-redundant trace is a trace.  So the goal's
formula may mention `KU`.  The search is the one `certify` runs on that lemma
(`Search.certifyData`): it stops at the first leaf it reaches for want of a move, not of fuel,
whose trace passes the witness check, compiled (`Search.Wanted.accepts`), as Tamarin stops at its
first solved constraint system; where it stops at none, its answer is the plan or the report of
its failure.  The goal is closed as `witness` closes it (`closeWithWitness`), so the
kernel evaluates the check, and the search leaves nothing in the proof.

The trace is first run through the redundancy elimination of those criteria (`eliminatedTrace`):
where that changes it and the same check passes on the result, the result proves the goal.  Where
the check fails on the result, the trace as built proves the goal, and a note says why: for a
formula that mentions `KU`, the elimination can remove the violation of an attack, or the
witness, which the note then says, with the trace.

A goal over non-redundant traces needs more than a trace: the criteria must keep it, or the
bridge must take it to them (`Witness.Tactic.keptBy`).  Over the built-in criteria without normal
construction, which `Witness.nonRedundantB` decides, the search asks its leaves for a trace they
keep, and the goal is closed with the proof that they keep it
(`Witness.Tactic.builtinKeeps?`, `closeWithNonRedundantWitness`), in which the kernel also
evaluates the criteria on the witness.  Over other criteria, where the formula is bridgeable, any
trace of the model will do, and the goal is closed through the bridge
(`closeWithBridgedWitness`); where it is not, the goal is refused before the search.

When the search succeeds, no non-redundant trace proves the goal: a goal over non-redundant
traces is false.  For a goal over every trace, where the bridge applies to the formula, no trace
proves it, and it is false; where it does not (the formula mentions `KU`, say), a redundant trace
still may, and the report says that, and that a trace can be supplied with `witness w`.  When the
search gives no trace, the report says why: the search ran out of fuel, or the trace of the first
leaf it stopped at for want of a move fails, and why.

**Against the textbook attacker** (`registry.textbook`) the goal is proved from the same goal
against the registry's attacker, by the bridge one way, which asks a bridgeable formula
(`liftTextbookWitness`).  Where the search proves that no trace of the registry's attacker will
do, that says nothing about the textbook attacker unless the bridge both ways applies to the
formula (`textbookBridge?`), and the report says which.

The search runs over the goal's registry, a model with ground equations included, as Tamarin
searches one theory with all of its equations: its sources are the model's own (its table with its
criteria, `source_table`). -/
def certifyWitnessCore (goal : Witness.Tactic.WitnessGoal) (usingStx? : Option Syntax)
    (fuel : Nat) (lemmasStx? : Option Syntax) (rankedStx? : Option Syntax := none)
    (nrLemmasStx? : Option Syntax := none) (name : String := "this lemma")
    (logged? : Option (IO.Ref (Array String)) := none) : TacticM Unit := do
  -- a goal against the textbook attacker is proved from the same goal against the registry's,
  -- through the one-way bridge
  let (goal, textbook) ← liftTextbookWitness goal
  let g ← getMainGoal
  let noun := if goal.attack then "attack" else "witness"
  let sig := (← whnfR (← inferType goal.registry)).getAppArgs[0]!
  -- the all-traces lemma whose failed search gives the trace
  let lemmaφ := if goal.attack then goal.formula.appArg!
    else mkApp2 (mkConst ``TraceFormula.neg) sig goal.formula
  -- stated over the traces the goal's criteria keep, else the model's: every trace, when it
  -- declares none
  let R ← match goal.criteria?, ← modelCriteria? goal.registry with
    | some R, _ | none, some R => pure R
    | none, none =>
        mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.none #[none, none, some goal.registry, none]
  -- a goal over non-redundant traces also takes the proof that its criteria keep the trace,
  -- where `Witness.nonRedundantB` decides them, or else the bridge, where the formula is
  -- bridgeable: without either the goal is refused here
  let keptBy? : Option Witness.Tactic.KeptBy ← match goal.criteria? with
    | some R => pure (some (← Witness.Tactic.keptBy sig goal.registry R
        (if goal.attack then goal.formula.appArg! else goal.formula)))
    | none => pure none
  -- the trace must pass `Witness.nonRedundantB` only where that check decides the criteria
  let builtinCriteria := match keptBy? with
    | some (.criteria _) => true
    | _ => false
  let lemmaTy ←
    mkAppM `Tamalean.Spec.TraceFormula.HoldsNonRedundant #[goal.registry, R, lemmaφ]
  let criteria := if goal.criteria?.isSome then "the statement's criteria"
    else "the model's criteria"
  -- the warning where the all-traces lemma searched for or its seed fails a condition of the
  -- completeness statements, found before the search and logged once the state is restored
  let warned ← IO.mkRef ([] : List String)
  let logged ← match logged? with
    | some r => pure r
    | none => IO.mkRef #[]
  let lemmaFormula := if lemmaφ.hasFVar || lemmaφ.hasExprMVar then none else some lemmaφ
  let sc : ScopeCheck := { name, formula := lemmaFormula, warned, logged }
  let warning ← IO.mkRef (none : Option String)
  -- who checks the trace (`tamalean.check`), and the search's run, for its phases
  let mode ← checkMode
  let searchRun ← IO.mkRef ({ answer? := none, searchMs := 0 } : SearchRun)
  let saved ← saveState
  -- `none`: the search proved the lemma; otherwise the trace, its length and text, and the note a
  -- trace reported as built, its redundancy elimination rejected, gets.  Without error recovery:
  -- the restore erases what is logged here, so an error logged with a `sorry` in place of a
  -- clause's term would leave the goal to that `sorry` with no message; a thrown one outlives it
  let outcome : Option (Except String (Expr × Nat × String × Option String)) ← try withoutRecover do
      setGoals [(← mkFreshExprMVar lemmaTy).mvarId!]
      enterSeed "certify"
      if (← getGoals).isEmpty then pure none
      else
        seedWithClause lemmasStx? nrLemmasStx?
        let leaf ← getMainGoal
        leaf.withContext do
          let (sig, registry, _, ctx) ← parseInteractiveGoal leaf
          let lemmasExpr ← elabSeededLemmas registry lemmasStx? nrLemmasStx?
          -- the registry's graph sources, as `certify` reads them, with the handwritten ones of
          -- a `using` clause in front; its cases in turn (`tamalean.searchThreads`)
          let D := (← withOptions (tamalean.searchThreads.set · 1) do
            stepData "certify" registry (← elabUsing sig usingStx?)
              (← certifyHeuristic? sig registry rankedStx?)).D
          let raise := toExpr s!"`certify {fuel * 2}`"
          let want := mkAppN (mkConst ``Search.Wanted.mk)
            #[sig, goal.formula, toExpr builtinCriteria, mkStrLit noun]
          -- the search stops at the first leaf with no move whose trace is accepted, as for
          -- `certify` on a lemma (`Search.certifyData`); only whether it finds a plan matters:
          -- none is checked
          -- from the seed in normal form, as the checker writes every constraint
          let seed ← mkAppM ``Ctx.toNormal #[← mkAppMI ``GRuleRegistry.theory #[registry], ctx]
          let wanted ← mkAppM ``Option.some #[want]
          -- before the search: the lemma's and the seed's conditions of the completeness
          -- statements, and the note for a report at a leaf with no move
          let (warning?, note?) ← scopeWarningAndNote sc
            (← scopeIssues sc sig registry D lemmasExpr seed 0)
          warning.set warning?
          -- with no heartbeat limit, as `certify`'s search on a lemma (`evalCertifyUnlimited`), in
          -- stages (`Search.certifyStaged_finish`); a plan it finds is settled and encoded only
          -- under `tamalean.check "kernel"`, as before the modes, though nothing reads it
          let f ← withLocalDeclD `fuel (mkConst ``Nat) fun x => do
            mkLambdaFVars #[x] (← mkAppM ``Search.certifyStaged
              #[registry, D, lemmasExpr, x, seed, raise, wanted, toExpr note?.toList])
          let run ← profileitM Exception "tamalean search" (← getOptions) <|
              evalCertifyUnlimited f fuel (throughPlan := mode.byKernel)
          searchRun.set run
          match run.answer? with
          | none | some (.plan _) => pure none
          | some (.trace w₀ text₀) =>
              -- the trace reported: its redundancy elimination under `R`, where that changes it
              -- and the same Boolean is true on the result
              let (w, text, note?) ← match ← eliminatedTrace sig registry R D goal.formula
                  builtinCriteria noun w₀ with
                | .eliminated w' text' => pure (w', text', none)
                | .rejected fails why =>
                    -- over the built-in criteria the kernel checks that they keep the trace
                    pure (w₀, text₀,
                      if builtinCriteria then none else some (rejectedNote noun criteria fails why))
                | .unchanged => pure (w₀, text₀, none)
              pure (some (.ok (← witnessE (← mkSymCtx "certify" sig registry) w, w.length, text,
                note?)))
          | some (.failure msg) => pure (some (.error msg))
    finally saved.restore
  if let some w ← warning.get then logScopeWarning sc w
  -- against the textbook attacker: whether the bridge from it takes the formula
  let textbookObstacle? : Option (Option TextbookObstacle) ← textbook.mapM fun base => do
    match ← textbookBridge? base lemmaφ with
    | .ok _ => pure none
    | .error o => pure (some o)
  match outcome with
  | none =>
      if goal.criteria?.isSome then
        if goal.attack then throwError "certify: {Verdicts.lemmaHoldsOverNonRedundant}"
        else throwError "certify: {Verdicts.noNonRedundantTraceSatisfies}"
      -- a proof over non-redundant traces is one over every trace where the bridge applies
      let obstacle? ← match ← bridge? goal.registry lemmaφ with
        | .error (.formula why) => pure (some why)
        | _ => pure none
      -- against the textbook attacker, where the bridge from it applies too
      if let some textbookObs? := textbookObstacle? then
        match textbookObs? with
        | none =>
            if goal.attack then throwError "certify: {Verdicts.lemmaHoldsAgainstTextbook}"
            else throwError "certify: {Verdicts.noTextbookTraceSatisfies}"
        | some o =>
            let (noTrace, proved) := if obstacle?.isSome
              then ("no non-redundant trace", " over non-redundant traces") else ("no trace", "")
            let (what, does) := if goal.attack then ("a proof of it", "violate the lemma")
              else ("a proof of its negation", "satisfy the formula")
            throwError "certify: {noTrace} of the registry's attacker can {does}: the search \
              found {what}{proved}.  That says nothing about the textbook attacker, which \
              applies destructors too: the bridge from it does not apply ({o.why}), so a trace \
              in which the attacker applies a destructor may still {does}.  A trace can be \
              supplied with `witness w`."
      match obstacle?, goal.attack with
      | none, true => throwError "certify: {Verdicts.lemmaHolds}"
      | none, false => throwError "certify: {Verdicts.noTraceSatisfies}"
      | some why, true =>
          throwError "certify: no non-redundant trace violates the lemma: the search found a \
            proof of it over non-redundant traces.  That says nothing about every trace: the \
            bridge to non-redundant traces does not apply ({why}), so a redundant trace may \
            still violate the lemma.  A trace can be supplied with `witness w`."
      | some why, false =>
          throwError "certify: no non-redundant trace satisfies the formula: the search found a \
            proof of its negation over non-redundant traces.  That says nothing about every \
            trace: the bridge to non-redundant traces does not apply ({why}), so a redundant \
            trace may still satisfy the formula.  A trace can be supplied with `witness w`."
  | some (.error msg) =>
      let searchedFor := if goal.attack then "the lemma" else "the formula's negation"
      let fullNote := match textbookObstacle? with
        | some (some o) =>
            let what := if goal.attack then "an attack" else "a witness"
            s!"The search ran against the registry's attacker, and the bridge from the textbook \
              attacker does not apply ({o.why}): a trace in which the attacker applies a \
              destructor may still be {what}.\n"
        | _ => ""
      throwError "certify: no {noun} trace: the search for a proof of {searchedFor} failed and \
        gave no trace.  Its report:\n{msg}\n{fullNote}\
        (supply the trace by hand with `witness w`.)"
  | some (.ok (w, steps, text, note?)) =>
      if mode.byKernel && tamalean.certifyStats.get (← getOptions) then
        let carrier ← carrierE goal.registry
        let chk ← witnessCheckE sig goal.registry carrier goal.formula w
        let chk ← if builtinCriteria then
            pure (mkApp2 (mkConst ``and) chk (mkAppN (mkConst ``Witness.nonRedundantB)
              #[sig, ← destructorsE goal.registry, goal.registry, carrier, ← criteriaData R, w]))
          else pure chk
        let (_, ms) ← kernelAccepts chk
        logInfo s!"certify: {noun} of {steps} steps, checked by the kernel in {ms} ms\n{text}"
      let t₀ ← IO.monoMsNow
      if mode == .unchecked then
        -- `tamalean.check "none"`: nothing checks the trace
        admitUnchecked g
      else
        -- the proof by the trace, its checks `Eq.refl true`, which the kernel evaluates
        let g' := (← mkFreshExprMVar (← g.getType)).mvarId!
        match keptBy? with
        | some (.criteria keeps) =>
            Witness.Tactic.closeWithNonRedundantWitness g' goal sig R w (keeps w)
        | some (.bridge hb) => Witness.Tactic.closeWithBridgedWitness g' goal sig R w hb
        | none => Witness.Tactic.closeWithWitness g' goal sig w
        let pf ← instantiateMVars (.mvar g')
        -- or compiled code evaluates them (`tamalean.check "native"`)
        g.assign (← if mode == .native then nativeChecks "the trace (`Witness.check`)" pf
          else pure pf)
      replaceMainGoal []
      let run ← searchRun.get
      logPhases "certify" run { checkMs := (← IO.monoMsNow) - t₀ }
      -- a trace reported as built, its redundancy elimination rejected: why, with the trace
      if let some note := note? then
        logInfo s!"certify: {note}; the goal is proved by the trace as built ({steps} steps; ~n \
          is a fresh name, $c a public name):\n{text}"

/-! ## Trace induction, and a lemma conjunct by conjunct

`certify by_induction`, `certify_all_traces by_induction` and `refute_enter by_induction` prove an
all-traces lemma by Tamarin's induction (`ginduct`): a trace that violates the lemma has a
shortest prefix that violates it, and on that prefix the lemma holds before its last position.
The tactic reads the lemma and its restrictions from the statement as it is written
(`readStepCases`), and enters the checker's statement of the goal by its step cases
(`Induction.stepCases`, one per conjunct): each is the seed of its conjunct, the restrictions,
the hypothesis of every conjunct, and the constraint `last L`.  The theorem that refuting them
proves the lemma (`Induction.holdsNonRedundant_of_stepCases`)
closes the statement, with `Induction.casesReady` decided by the kernel, and the step cases are
the goals (`enterStepCases`).

Without the keyword, a lemma that is a conjunction at the top is replaced by its conjuncts
(`Seed.conjuncts`, through `Induction.implies_conjuncts`), each entered on its own
(`conjunctGoals?`).  That acts on the statement as it is written, before its restrictions and its
attacker are entered: every statement of an all-traces lemma reads its formula on each trace of a
set, whatever the registry, the criteria and the restrictions (`allTracesStatements`), so it
transfers from formulas that imply its formula on every trace (`Induction.Implies`).  An
exists-trace lemma and the negation of a lemma, which a trace proves, are entered as they are;
the induction refuses them. -/

/-- The statements of an all-traces lemma, each with its number of arguments, the formula last,
and the theorem that proves it from the statements of formulas that imply its formula
(`Induction.…_of_implies`).  The abbreviations over the model's criteria
(`ModuloTheory.HoldsNonRedundant`, `ModuloTheory.HoldsNonRedundantUnder`) are read as the
statements they abbreviate. -/
private def allTracesStatements : List (Name × Nat × Name) :=
  [(`Tamalean.Engine.ModuloTheory.Holds, 5,
      `Tamalean.Metatheory.Refutation.Induction.moduloHolds_of_implies),
    (`Tamalean.Engine.ModuloTheory.HoldsUnder, 6,
      `Tamalean.Metatheory.Refutation.Induction.moduloHoldsUnder_of_implies),
    (`Tamalean.Spec.TraceFormula.Holds, 5, `Tamalean.Metatheory.Refutation.Induction.holds_of_implies),
    (`Tamalean.Spec.TraceFormula.HoldsUnder, 6,
      `Tamalean.Metatheory.Refutation.Induction.holdsUnder_of_implies),
    (`Tamalean.Spec.TraceFormula.HoldsNonRedundant, 6,
      `Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_implies),
    (`Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder, 7,
      `Tamalean.Metatheory.Refutation.Induction.holdsNonRedundantUnder_of_implies)]

/-- An all-traces statement `S φ`, as read: `S`'s function and its arguments but the formula, the
formula `φ`, and the theorem that transfers it (`allTracesStatements`). -/
structure AllTracesStatement where
  /-- The statement's function, and its arguments but the formula. -/
  fn : Expr
  args : Array Expr
  /-- The lemma's formula. -/
  formula : Expr
  /-- The theorem that proves the statement from the statements of formulas that imply it. -/
  transfer : Name

/-- **The all-traces statement the goal `t` is**, its head (a lemma's name, an abbreviation)
unfolded until it is one of `allTracesStatements`; `none` for any other goal. -/
partial def allTracesStatement? (t : Expr) : MetaM (Option AllTracesStatement) := do
  let t ← instantiateMVars t
  if let some (_, n, transfer) := allTracesStatements.find? (t.isAppOf ·.1) then
    unless t.getAppNumArgs == n do return none
    let args := t.getAppArgs
    return some { fn := t.getAppFn, args := args.pop, formula := args.back!, transfer }
  match ← unfoldDefinition? t with
  | some t' => allTracesStatement? t'.headBeta
  | none => return none

/-- **Replace the goal `S φ` by the goals `S ψ`, one per formula `ψ` of `ψs`**, for the all-traces
statement `s` of `φ`, by the proof `h : Induction.Implies ψs φ`, where `ψs` is the literal list of
the formulas: the new goals, in order.  The kernel checks `h` against the literal list. -/
def replaceByImplying (g : MVarId) (s : AllTracesStatement) (ψs : Array Expr) (h : Expr) :
    MetaM (List MVarId) := do
  let fTy ← inferType s.formula
  let goals ← ψs.mapM fun ψ => do
    mkFreshExprSyntheticOpaqueMVar (mkAppN s.fn (s.args.push ψ)) (← g.getTag)
  let P ← withLocalDeclD `ψ fTy fun x => mkLambdaFVars #[x] (mkAppN s.fn (s.args.push x))
  let hs ← mkMemForallOf fTy P ψs goals
  -- the theorem's other arguments, from the types of `h` and `hs`: a statement modulo the
  -- equations names no normalizer, and the theorem takes the registry's, with its faithfulness
  g.assign (← mkAppM s.transfer #[h, hs])
  return goals.toList.map (·.mvarId!)

/-- The signature `Sig` of a formula of type `TraceFormula Sig`. -/
private def formulaSig (φ : Expr) : MetaM Expr := do
  return (← whnfR (← inferType φ)).appArg!

/-- **A conjunction at the top, conjunct by conjunct**: for an all-traces lemma whose formula is a
conjunction (`TraceFormula.and`, as the kernel evaluates its head), the goals of its conjuncts
(`Seed.conjuncts`), in order; `none` for any other goal, which is entered as it is. -/
def conjunctGoals? (g : MVarId) : MetaM (Option (List MVarId)) := do
  let thm := `Tamalean.Metatheory.Refutation.Induction.implies_conjuncts
  unless (← getEnv).contains thm do return none
  let some s ← allTracesStatement? (← g.getType) | return none
  let φ := s.formula
  if φ.hasFVar || φ.hasExprMVar then return none
  unless (← kernelWhnf φ).isAppOfArity ``TraceFormula.and 3 do return none
  let sig ← formulaSig φ
  let ψs ← peelList (mkApp2 (mkConst ``Seed.conjuncts) sig φ)
  -- the statement's arguments start with the signature and its destructors (`Destructors`)
  some <$> replaceByImplying g s ψs (mkApp3 (mkConst thm) sig s.args[1]! φ)

/-- The goal is one a trace proves: an exists-trace lemma or the negation of a lemma, under
restrictions or not. -/
private def provedByTrace (t : Expr) : MetaM Bool := do
  let t ← try (do
      let g ← mkFreshExprMVar t
      (← enterRestrictions g.mvarId!).getType)
    catch _ => pure t
  return (← Witness.Tactic.witnessGoal? t).isSome || (← Witness.Tactic.nonRedundantGoal? t).isSome

/-- The statements under restrictions among `allTracesStatements`: their restrictions are the
argument before the formula. -/
private def underRestrictions : List Name :=
  [`Tamalean.Engine.ModuloTheory.HoldsUnder, `Tamalean.Spec.TraceFormula.HoldsUnder,
    `Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder]

/-- **What the induction reads of a lemma** (`readStepCases`): the signature, the restrictions
(the empty list for a statement without them), the formula, and the number of its conjuncts, which
is the number of hypotheses of each step case. -/
structure StepCasesInput where
  sig : Expr
  restrictions : Expr
  formula : Expr
  conjuncts : Nat

/-- **Why the induction does not take the lemma `φ` under the restrictions `Rs`**
(`Induction.casesReady` is false): a formula is not closed, a conjunct is not seen to hold on the
empty trace (the base case), or a hypothesis has an existential time point that no action at it
guards. -/
private def notCasesReady (sig Rs φ : Expr) : MetaM String := do
  let isTrue := fun (e : Expr) => do return (← kernelWhnf e).isConstOf ``Bool.true
  let closed := fun (ψ : Expr) => do
    isTrue (← mkAppM ``NNFFormula.closed #[← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.true, ψ]])
  unless ← closed φ do return "the lemma's formula is not closed"
  let rs ← peelList Rs
  for r in rs, k in [0:rs.size] do
    unless ← closed r do return s!"its restriction {k + 1} (of {rs.size}) is not closed"
  let ψs ← peelList (mkApp2 (mkConst ``Seed.conjuncts) sig φ)
  let which := fun (k : Nat) =>
    if ψs.size == 1 then "the lemma" else s!"its conjunct {k + 1} (of {ψs.size})"
  for ψ in ψs, k in [0:ψs.size] do
    let base ← mkAppM ``TraceFormula.toNNF
      #[mkConst ``Bool.true, ← mkAppM ``Induction.underOthers #[Rs, ψ]]
    unless ← isTrue (mkApp2 (mkConst ``Induction.holdsOnEmpty) sig base) do
      return s!"{which k} is not seen to hold on the empty trace, where the induction starts: \
        the base case reads an action there as false and a negated one as true, and an ordering \
        or an equation only where it holds at every valuation"
  -- the hypothesis of `χ` in the step case of `ψ`, before its relativization, under the
  -- restrictions `Rs'` that are not safe among `Rs`
  let guarded := fun (Rs' ψ χ : Expr) => do
    let L := mkApp3 (mkConst ``Induction.lastSlot) sig Rs ψ
    let offM ← mkAppM ``ctxTermCeil #[mkApp3 (mkConst ``Induction.caseSeed) sig Rs ψ]
    let offT := mkNatAdd (← mkAppM ``TimeMetaId.val #[L]) (mkNatLit 1)
    let body ← mkAppM ``Induction.hypothesisBody #[offM, offT, Rs', χ]
    isTrue (← mkAppM ``NNFFormula.exGuardedIn #[← mkListLit (mkConst ``TimeMetaId) [], body])
  for ψ in ψs do
    for χ in ψs, l in [0:ψs.size] do
      unless ← guarded Rs ψ χ do
        if ← guarded (← mkListLit (← inferType φ) []) ψ χ then
          return s!"a restriction that may fail on a prefix of a trace it holds on is part of \
            the hypothesis of {which l}, and has a universal time point that no action at it \
            guards: on the trace before the last position, a witness of its negation need not \
            be a position of that trace"
        return s!"the hypothesis of {which l} has an existential time point that no action at \
          it guards: on the trace before the last position, a witness need not be a position of \
          that trace"
  return "it is of another shape"

/-- **Read the lemma of the goal `g` for the induction**: its all-traces statement as it is
written (`allTracesStatement?`), the statement's restrictions and formula, and the kernel's
decision of `Induction.casesReady` on them.  A goal that is no all-traces lemma, or whose lemma the
induction does not take, is refused with the reason. -/
def readStepCases (tactic : String) (g : MVarId) : MetaM StepCasesInput := do
  let t ← instantiateMVars (← g.getType)
  let head := m!"{tactic} by_induction: "
  let some s ← allTracesStatement? t | do
    if ← provedByTrace t then
      throwError m!"{head}the induction proves an all-traces lemma, and this goal is an \
        exists-trace lemma or the negation of a lemma, which a trace proves: use `{tactic}` \
        without `by_induction`"
    throwError m!"{head}this goal is not an all-traces lemma the tactics read \
      (`ModuloTheory.Holds registry φ`, `ModuloTheory.HoldsNonRedundant registry φ`, under \
      restrictions or not, or the checker's statements)"
  unless (← getEnv).contains
      `Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCases do
    throwError m!"{head}the induction's theorems are not in scope (`Tamalean.Metatheory` has them)"
  let φ := s.formula
  let Rs ← if underRestrictions.any (s.fn.isConstOf ·) then instantiateMVars s.args.back!
    else mkListLit (← inferType φ) []
  if φ.hasFVar || φ.hasExprMVar || Rs.hasFVar || Rs.hasExprMVar then
    throwError m!"{head}the lemma's formula or its restrictions have free variables{indentExpr φ}"
  let sig ← formulaSig φ
  unless (← kernelWhnf (mkApp3 (mkConst ``Induction.casesReady) sig Rs φ)).isConstOf
      ``Bool.true do
    throwError m!"{head}{← notCasesReady sig Rs φ}"
  let n := (← peelList (mkApp2 (mkConst ``Seed.conjuncts) sig φ)).size
  return { sig, restrictions := Rs, formula := φ, conjuncts := n }

/-- **Enter the goal by the step cases of its lemma** (`readStepCases`), for `tactic`: the
checker's statement of the goal (`checkerGoal`), `(φ.restricted Rs).HoldsNonRedundant registry R`
(over every trace, with no criteria, as `entry` says), is closed by
`Induction.holdsNonRedundant_of_stepCases`, and the goals are
the step cases, in order: `CtxRealized registry dt ctx → False`, for the literal `ctx` the kernel
evaluates the step case to, with the trace's hypotheses in scope, and `hnonredundant` over
non-redundant traces.  There a step case is a prefix of a trace the criteria keep, so they must
keep it too: the criteria need an instance of `RedundancyCriteria.PrefixClosed`, for them or for
what they unfold to (`findCertificate`), and criteria without one are refused. -/
def enterStepCases (tactic : String) (inp : StepCasesInput)
    (entry : AllTracesEntry := .refuse) : TacticM (List MVarId) := do
  let head := m!"{tactic} by_induction: "
  let gc ← checkerGoal tactic (← getMainGoal) entry
  let t ← instantiateMVars (← gc.getType)
  let (registry, C, R) ←
    if t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsNonRedundant 6 then
      pure (t.getArg! 2, t.getArg! 3, t.getArg! 4)
    else throwError m!"{head}the checker's statement is not one the induction reads{indentExpr t}"
  let { sig, restrictions := Rs, formula := φ, .. } := inp
  let ready := mkApp3 (mkConst ``Induction.casesReady) sig Rs φ
  let hready ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq ready (mkConst ``Bool.true))
  -- where the registry has a table refined under restrictions, each step case has the hypothesis
  -- that the safe restrictions hold on its trace (`holdsNonRedundant_of_stepCasesUnder`)
  -- (none over the traces no criteria keep)
  let under := !(← isNoCriteria R) && (← hasRestrictedTable registry) && (← getEnv).contains
    `Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCasesUnder
  let some inst ← findCertificate `Tamalean.Metatheory.RedundancyCriteria.PrefixClosed R
    | throwError m!"{head}a step case is the shortest prefix of a trace that violates the \
        lemma, and these criteria are not known to keep the prefixes of the traces they \
        keep (no instance of `RedundancyCriteria.PrefixClosed` for them){indentExpr R}"
  let thm ← mkConstWithFreshMVarLevels (if under then
      `Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCasesUnder
    else `Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCases)
  let pre := mkAppN thm #[sig, ← destructorsE registry, registry, C, R, inst, Rs, φ, hready]
  let .forallE _ hTy _ _ ← whnf (← inferType pre)
    | throwError m!"{head}unexpected shape of the induction's theorem{indentExpr pre}"
  -- the step cases' goals, `P ctx` for each step case `ctx`
  let P ← forallBoundedTelescope hTy (some 2) fun xs body => mkLambdaFVars #[xs[0]!] body
  let cases ← peelList (mkApp3 (mkConst ``Induction.stepCases) sig Rs φ)
  let lits ← cases.mapM fun c => (literalCtx sig c : MetaM Expr)
  let tag ← gc.getTag
  let goals ← lits.mapM fun c => mkFreshExprSyntheticOpaqueMVar (P.beta #[c]) tag
  let pf := mkApp pre (← mkMemForallOf (← mkAppM ``Ctx #[sig]) P lits goals)
  unless ← isDefEq (← inferType pf) t do
    throwError m!"{head}the induction's theorem does not prove the checker's statement\
      {indentExpr t}"
  gc.assign pf
  -- exactly the trace binders: `dt`, `htr`, `hfu`, and, over non-redundant traces,
  -- `hnonredundant`
  goals.toList.mapM fun g => do
    let (binders, g) ← g.mvarId!.introN 3
    let (_, g) ← g.intro `hnonredundant
    if !under then return g
    -- `hrestrictions`, stated as the restrictions holding on the trace
    let (h, g) ← g.intro `hrestrictions
    g.withContext do
      let dt := binders[0]!
      let safe ← mkAppM ``List.filter
        #[mkApp (mkConst ``Tamalean.Engine.Refutation.Induction.safeRestriction) sig, Rs]
      let ty ← mkAppOptM `Tamalean.Engine.GRuleRegistry.RestrictionsHold
        #[none, none, some registry, none, some safe, some (.fvar dt)]
      g.replaceLocalDeclDefEq h ty

/-- Run `k` on each goal of `gs` in turn, the goals it leaves collected, in order; an error of `k`
is reported as that of the part `part i n` (the `i`-th of `n`). -/
def onEachPart (gs : List MVarId) (part : Nat → Nat → String) (k : TacticM Unit) :
    TacticM Unit := do
  let mut left : List MVarId := []
  let n := gs.length
  for g in gs, i in [0:n] do
    setGoals [g]
    try k
    catch e => match e with
      | .error ref msg => throw (.error ref m!"{part (i + 1) n}:\n{msg}")
      | e => throw e
    left := left ++ (← getGoals)
  setGoals left

/-- Run `k` with the messages it logs set aside: its result, or its exception, and the messages
it logged, in order; the message log is left as it was.  An exception restores the state from
before `k` (`TacticM`'s `try`), and with it drops the messages `k` logged, as `onEachPart` drops
those of a part whose error it reports. -/
private def withMessagesAside (k : TacticM α) :
    TacticM (Except Exception α × PersistentArray Message) := do
  let before ← Core.getMessageLog
  Core.setMessageLog { before with unreported := {} }
  let r ← try Except.ok <$> k catch e => pure (.error e)
  let after ← Core.getMessageLog
  Core.setMessageLog { after with unreported := before.unreported }
  return (r, after.unreported)

/-- Log the messages `msgs` set aside (`withMessagesAside`), after those logged so far. -/
private def logSetAside (msgs : PersistentArray Message) : TacticM Unit :=
  modifyThe Core.State fun s =>
    { s with messages := { s.messages with unreported := s.messages.unreported ++ msgs } }

/-- What the preparation of a part gave (`onEachPartSearched`): its search, prepared, and the task
that runs it once it is started; or no search, the part proved or left as these goals; or the
error it raised. -/
private inductive PartPrepared where
  | search (p : PreparedSearch) (task? : Option (Task SearchRun))
  | done (left : List MVarId)
  | failed (e : Exception)

private instance : Inhabited PartPrepared := ⟨.done []⟩

/-- **The parts `gs` of a goal, their searches run at once, closed in order.**  `prepare` prepares
the part that is the main goal: it does what comes before the part's search and returns that
search (`PreparedSearch`, `certifyCurrentLeafPrepare`), or proves the part, or leaves goals, with
no search (`none`).  With `tamalean.threads` `1`, each part is prepared, searched and closed
before the next is prepared (`onEachPart`, `PreparedSearch.run`).  Otherwise the parts are
prepared in order and each search started as soon as fewer than `tamalean.threads` run (`0`: no
bound but the size of Lean's thread pool), as a task of Lean's thread pool (`evalCertifyTask`),
and the parts are closed in order, each once its search has answered.

**What does not change.**  Each part's search is a pure function of what its preparation gives,
which depends on that part alone, so it is the search the part has when it is prepared alone, and
each part is closed from its search's answer, in order: the proof, the plans and the messages are
those of `onEachPart`.  The messages a part's preparation logs are set aside and logged where
`onEachPart` logs them, before those of its closing (`withMessagesAside`).  The first error, in
the parts' order, is reported as `onEachPart` reports it, as that of the part `part i n`: an error
of a later part's preparation waits until the parts before it are closed, and no part after it is
prepared.  The searches of later parts that have started run to the end of their fuel, as
Tamarin's parallel proof search lets the threads it started run (`cutOnSolvedDFS`,
`lib/theory/src/Theory/Proof.hs:896-898`).

**What changes**: when the work is done.  The preparations of later parts come before the closing
of earlier ones, and so do the kernel's evaluations they make, while the searches run; and the
memory of the searches that run at once, which `tamalean.threads` bounds. -/
def onEachPartSearched (gs : List MVarId) (part : Nat → Nat → String)
    (prepare : TacticM (Option PreparedSearch)) : TacticM Unit := do
  let threads := tamalean.threads.get (← getOptions)
  let n := gs.length
  if threads == 1 || n ≤ 1 then
    onEachPart gs part do if let some p ← prepare then p.run
    return
  let limit := if threads == 0 then n else threads
  let gs := gs.toArray
  let wrap := fun (i : Nat) (e : Exception) => match e with
    | .error ref msg => Exception.error ref m!"{part (i + 1) n}:\n{msg}"
    | e => e
  -- the parts prepared, in order, each with the messages its preparation logged
  let mut parts : Array (PartPrepared × PersistentArray Message) := #[]
  -- the parts before `next` have their searches started, or have none
  let mut next := 0
  -- the searches started whose answers are not known to be there
  let mut running : List (Task SearchRun) := []
  -- whether a part's preparation failed: no later part is prepared
  let mut failed := false
  let mut left : List MVarId := []
  for i in [0:n] do
    -- until part `i` can be closed: start the searches the bound allows, prepare the next part,
    -- or wait for a search to answer
    repeat
      while next < parts.size && running.length < limit do
        if let (.search p none, msgs) := parts[next]! then
          let t ← p.start
          parts := parts.set! next (.search p (some t), msgs)
          running := t :: running
        next := next + 1
      if h : i < parts.size then
        match parts[i].1 with
        | .search _ (some t) => if (← IO.hasFinished t) then break
        | .search _ none => pure ()
        | _ => break
      if parts.size < n && !failed then
        setGoals [gs[parts.size]!]
        let (r, msgs) ← withMessagesAside do
          let p? ← prepare
          return (p?, ← getGoals)
        let prepared := match r with
          | .ok (some p, _) => PartPrepared.search p none
          | .ok (none, left') => .done left'
          | .error e => .failed e
        if let .failed e := prepared then
          -- an interrupt is not an error of the part
          if e.isInterrupt then throw e
          failed := true
        parts := parts.push (prepared, msgs)
        continue
      match running with
      | [] => break
      | t :: ts =>
          let _ ← IO.waitAny (t :: ts)
          running ← running.filterM fun t => return !(← IO.hasFinished t)
    -- close part `i`, as `onEachPart` does
    let (prepared, msgs) := parts[i]!
    match prepared with
    | .failed e => throw (wrap i e)
    | .done left' =>
        logSetAside msgs
        left := left ++ left'
    | .search p t? =>
        let answer ← profileitM Exception "tamalean search" (← getOptions) do
          IO.wait (← match t? with | some t => pure t | none => p.start)
        setGoals [p.goal]
        try
          logSetAside msgs
          p.finish answer
        catch e => throw (wrap i e)
        left := left ++ (← getGoals)
  setGoals left

/-- `onEachPartSearched` on the step cases `gs`, an error reported as that of its step case. -/
def onEachStepCaseSearched (tactic : String) (gs : List MVarId)
    (prepare : TacticM (Option PreparedSearch)) : TacticM Unit :=
  onEachPartSearched gs (fun i n => if n == 1 then s!"{tactic} by_induction: the step case"
    else s!"{tactic} by_induction: step case {i} of {n}") prepare

/-- **`refute_enter by_induction`**: enter the goal by the step cases of its lemma
(`enterStepCases`), over non-redundant traces, a goal each, in normal form
(`normalizeLeafGoal`), as `certify by_induction` searches from them; each step case simplified, or
closed, as `refute_enter` simplifies a seed (`stepCore`). -/
def refuteEnterInductionCore (usingStx? : Option Syntax) (entry : AllTracesEntry := .refuse) :
    TacticM Unit := do
  let inp ← readStepCases "refute_enter" (← getMainGoal)
  let gs ← enterStepCases "refute_enter" inp (entry := entry)
  let mut left : List MVarId := []
  for g in gs do
    setGoals [← normalizeLeafGoal g]
    stepCore "refute_enter" none usingStx? (simplifyOnly := true)
    left := left ++ (← getGoals)
  setGoals left

/-- **Enter the goal by `k`, part by part**: each conjunct of a lemma that is a conjunction at the
top (`conjunctGoals?`), or the goal itself. -/
def byParts (tactic : String) (k : TacticM Unit) : TacticM Unit := do
  match ← conjunctGoals? (← getMainGoal) with
  | some gs => onEachPart gs (fun i n => s!"{tactic}: conjunct {i} of {n}") k
  | none => k

/-- `byParts` for a `prepare` that prepares a part's search (`onEachPartSearched`): the searches of
the conjuncts run at once, and the conjuncts are closed in order. -/
def byPartsSearched (tactic : String) (prepare : TacticM (Option PreparedSearch)) :
    TacticM Unit := do
  match ← conjunctGoals? (← getMainGoal) with
  | some gs => onEachPartSearched gs (fun i n => s!"{tactic}: conjunct {i} of {n}") prepare
  | none => if let some p ← prepare then p.run

/-! ## Lemmas proved under restrictions

A lemma proved under the restrictions `Rs` is reused on a statement under restrictions `Rs'` that
contain `Rs` by adding its formula `ψ` to them (`ModuloTheory.HoldsUnder.reuse` and its
counterparts, `RestrictedReuse.lean`): the statement under `Rs' ++ [ψ]` is the same statement.
`certify` and `certify_all_traces` do it on the statement as it is written, before they enter it,
for the lemmas of the `with` clause made by `ReusableLemma.ofHoldsUnder` or `ofTextbookUnder`, and
for the statements under restrictions of a list of statements, such as `NAME.Lemmas.l.reused`.
The kernel decides the containment (`TraceFormula.restrictionsIn`); where it fails, the error
names the helper's restriction that is not among the goal's. -/

/-- The statements under restrictions a lemma proved under restrictions is reused on, each with
its number of arguments (its restrictions are the one before the formula), the theorem that
proves it from the statement under one more restriction, and whether that theorem takes the
lemma's proof and the containment: an exists-trace lemma needs neither, since a trace that more
restrictions admit is admitted by fewer. -/
private def reuseUnderStatements : List (Name × Nat × Name × Bool) :=
  [(`Tamalean.Engine.ModuloTheory.HoldsUnder, 6, `Tamalean.Engine.ModuloTheory.HoldsUnder.reuse, true),
   (`Tamalean.Spec.TraceFormula.HoldsUnder, 6,
     `Tamalean.Spec.TraceFormula.HoldsUnder.reuse, true),
   (`Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder, 7,
     `Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder.reuse, true),
   (`Tamalean.Engine.ModuloTheory.SatUnder, 6, `Tamalean.Engine.ModuloTheory.satUnder_of_append, false)]

/-- The statements without restrictions that are the statement under none, with the statement under
restrictions and the theorem from it. -/
private def reuseNoRestrictions : List (Name × Name × Name) :=
  [(`Tamalean.Engine.ModuloTheory.Holds, `Tamalean.Engine.ModuloTheory.HoldsUnder,
      `Tamalean.Engine.ModuloTheory.holds_of_holdsUnder_nil),
   (`Tamalean.Engine.ModuloTheory.Sat, `Tamalean.Engine.ModuloTheory.SatUnder,
      `Tamalean.Engine.ModuloTheory.sat_of_satUnder_nil)]

/-- **Reuse the lemma proved by `h` under restrictions on the goal `g`**: the goal, a statement
under restrictions (or without them, which is the statement under none) or the negation of an
all-traces one, is replaced by the same statement with the lemma's formula added to its
restrictions, as a literal list; the new goal is returned.  The goal's restrictions must contain
the lemma's, which the kernel decides; the error names the first that is missing. -/
partial def enterReusedUnder (tactic : String) (g : MVarId) (h : Expr) : MetaM MVarId :=
  g.withContext do
  let hTy ← exposeHead [`Tamalean.Engine.ModuloTheory.HoldsUnder] (← inferType h)
  -- `@HoldsUnder sig inst registry _ Rs ψ`, `inst` the destructors of `sig`
  unless hTy.isAppOfArity `Tamalean.Engine.ModuloTheory.HoldsUnder 6 do
    throwError "{tactic}: the proof of a lemma under restrictions is not one of \
      `ModuloTheory.HoldsUnder registry Rs ψ`{indentExpr hTy}"
  let regH := hTy.getArg! 2
  let Rs := hTy.getArg! 4
  let ψ := hTy.getArg! 5
  let t ← instantiateMVars (← g.getType)
  let neg := t.isAppOfArity ``Not 1
  let heads := reuseUnderStatements.map (·.1) ++ reuseNoRestrictions.map (·.1)
  let s ← exposeHead heads (if neg then t.appArg! else t)
  let tag ← g.getTag
  let wrap := fun (e : Expr) => if neg then mkNot e else e
  -- a statement without restrictions: the statement under none
  if let some (_, under, thm) := reuseNoRestrictions.find? (s.isAppOf ·.1) then
    let args := s.getAppArgs
    unless args.size == 5 do throwError "{tactic}: unexpected statement{indentExpr s}"
    let nil ← mkListLit (← inferType ψ) []
    let stmt := mkAppN (← mkConstWithFreshMVarLevels under)
      #[args[0]!, args[1]!, args[2]!, args[3]!, nil, args[4]!]
    let g' ← mkFreshExprSyntheticOpaqueMVar (wrap stmt) tag
    let thm := if neg then `Tamalean.Engine.ModuloTheory.not_holds_of_not_holdsUnder_nil else thm
    if neg && !s.isAppOf `Tamalean.Engine.ModuloTheory.Holds then
      throwError "{tactic}: a lemma proved under restrictions is reused on an all-traces or \
        exists-trace statement, or the negation of an all-traces one, and this goal is\
        {indentExpr t}"
    g.assign (← mkAppM thm #[g'])
    return ← enterReusedUnder tactic g'.mvarId! h
  let some (_, n, thm, takesProof) := reuseUnderStatements.find? (s.isAppOf ·.1)
    | throwError "{tactic}: a lemma proved under restrictions is reused on a statement under \
        restrictions (`ModuloTheory.HoldsUnder registry Rs φ`, `ModuloTheory.SatUnder`, \
        `TraceFormula.HoldsUnder`, `TraceFormula.HoldsNonRedundantUnder`, or the statements \
        without restrictions `ModuloTheory.Holds` and `ModuloTheory.Sat`), and this goal is\
        {indentExpr t}"
  let args := s.getAppArgs
  unless args.size == n do throwError "{tactic}: unexpected statement{indentExpr s}"
  if neg && !s.isAppOf `Tamalean.Engine.ModuloTheory.HoldsUnder then
    throwError "{tactic}: a lemma proved under restrictions is reused on the negation of an \
      all-traces lemma `ModuloTheory.HoldsUnder registry Rs φ` only, and this goal is\
      {indentExpr t}"
  let registry := args[2]!
  unless ← isDefEq regH registry do
    throwError "{tactic}: the lemma{indentExpr h}\nis proved over{indentExpr regH}\nand this goal \
      is stated over{indentExpr registry}\nA lemma proved under restrictions is reused on a \
      statement over the same registry: against the textbook attacker, as a `.spthy` lemma is, \
      make it with `ReusableLemma.ofTextbookUnder`."
  let Rs' := args[n - 2]!
  -- the containment, element by element, for the error
  let rs ← peelList Rs
  for r in rs, k in [0:rs.size] do
    let c ← mkAppM ``List.contains #[Rs', r]
    unless (← kernelWhnf c).isConstOf ``Bool.true do
      throwError "{tactic}: the lemma{indentExpr h}\nis proved under the restriction\
        {indentExpr r}\n({k + 1} of its {rs.size}), which is not among this goal's \
        restrictions{indentExpr Rs'}\nIt holds only on the traces its restrictions admit, and \
        this goal ranges over traces that restriction need not admit, so it is not reused here."
  let fTy ← inferType ψ
  let sig := (← whnfR fTy).appArg!
  let inE := mkApp3 (mkConst `Tamalean.Spec.TraceFormula.restrictionsIn) sig Rs Rs'
  let hin ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq inE (mkConst ``Bool.true))
  -- the new statement, its restrictions a literal list, ascribed the theorem's `Rs' ++ [ψ]`
  let elems ← peelList Rs'
  let lit ← mkListLit fTy (elems.toList ++ [ψ])
  let app ← mkAppM ``HAppend.hAppend #[Rs', ← mkListLit fTy [ψ]]
  let stmtLit := mkAppN s.getAppFn (args.set! (n - 2) lit)
  let stmtApp := mkAppN s.getAppFn (args.set! (n - 2) app)
  let g' ← mkFreshExprSyntheticOpaqueMVar (wrap stmtLit) tag
  let hint ← mkExpectedTypeHint g' (wrap stmtApp)
  let thm := if neg then `Tamalean.Engine.ModuloTheory.not_holdsUnder_of_append else thm
  let pf ← if takesProof && !neg then mkAppM thm #[h, hin, hint] else mkAppM thm #[hint]
  unless ← isDefEq (← inferType pf) t do
    throwError "{tactic}: the statement with the reused lemma does not prove the goal{indentExpr t}"
  g.assign pf
  return g'.mvarId!

/-- **Reuse the lemmas proved under restrictions on the statement**, before `tactic` enters it:
those of the `with` clause (a statement of a list of statements proved under restrictions among
them), each added to the goal's restrictions in turn (`enterReusedUnder`).  A goal with none, or
without a `with` clause, is left as it is. -/
def enterReusedLemmas (tactic : String) (lemmasStx? : Option Syntax) : TacticM Unit := do
  if lemmasStx?.isNone then return
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  -- the registry the lemmas of the clause are stated over: the base of a statement against the
  -- textbook attacker
  let s ← exposeHead (reuseUnderStatements.map (·.1) ++ reuseNoRestrictions.map (·.1))
    (if t.isAppOfArity ``Not 1 then t.appArg! else t)
  let hs ← if !(reuseUnderStatements.any (s.isAppOf ·.1) ||
      reuseNoRestrictions.any (s.isAppOf ·.1)) then pure #[]
    else do
      let reg := s.getArg! 2
      let base := (← textbookRegistryBase? reg).getD reg
      let all? ← try some <$> g.withContext (elabLemmasAll base lemmasStx?) catch _ => pure none
      match all? with
      | some all => pure (← splitRestricted all).2
      | none => pure #[]
  let mut g := g
  for h in hs do
    g ← enterReusedUnder tactic g h
  replaceMainGoal [g]

/-- `certify [fuel] [using S] [with lemmas]` — seed the lemmas of the `with` clause (none
without one), synthesize compiled, verify in the kernel.

The goal is entered over non-redundant traces (`enterSeed`, `refute_enter`'s entry, with the
seed left as the goal unchecked: the search's plan closes it): a statement over them as
it is, and a lemma over every trace through the bridge.  Where the bridge does not apply, the
goal is refused there, before any search, with the reason and the two ways forward
(`bridgeRejection`).  The search runs over the traces the criteria keep (it splits pairs eagerly,
merges, orders, and closes a leaf by a forbidden pattern of the criteria), and its plan is
checked there with `checkLeafPlan`, with an explicit leaf for every case, each closed by the
reflected closer of the test that closes it, on the constraints the search names, and in Lean's
context where only a test of a theory does (`closeWithLeafPlan`).

When the search fails, a trace is built from its open leaves, and one the kernel accepts as an
attack is reported (`certifyCurrentLeafCore`): the trace built, or its redundancy elimination
under the statement's criteria where that changes it and is accepted too (`eliminatedTrace`).
An exists-trace goal, and the negation of a lemma, are proved by such a trace
(`certifyWitnessCore`).  What the kernel checks of the trace
is what the statement is over (`AttackOver`): a lemma over every trace, entered through the
bridge, takes the witness check alone; a statement over the traces the built-in criteria keep
takes that check and the criteria, which `Witness.nonRedundantB` decides
(`Witness.Tactic.builtinKeeps?`), and the lemma is false over them whatever its formula; a
statement over other criteria (normal construction for Diffie–Hellman and xor, union elements
for multiset, a model's own) takes the witness check alone, and the lemma is false over them by
the bridge, where its formula is bridgeable.  Where it is not, no trace is built, and the report
says why.  Where no trace is built (there, and for a formula with a free variable), the search
stops at the first leaf it reaches for want of a move, where no plan closes the lemma any more,
and the report is about that leaf (`Search.allTracesData`), as `certify_all_traces`'s is.

With `byInduction`, the lemma is read for the induction first (`readStepCases`), and the goal is
entered by its step cases (`enterStepCases`), each refuted by its own search, which marks the
hypotheses (`CriteriaData.hypotheses`); the attack such a search reports is a trace that
violates the lemma, which the kernel checks as above.  The step cases' searches run at once, and
the step cases are closed in order (`onEachStepCaseSearched`).

**Prepared.**  The search of the goal's seed is returned, not run (`PreparedSearch`), so that
the searches of the conjuncts of a lemma run at once too (`byPartsSearched`); `certifyCore` runs
it.  A goal with no such search gives `none`: a goal a trace proves, a seed the entry closes, and
step cases, which this closes. -/
private def certifyPartBody (usingStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) (rankedStx? : Option Syntax := none)
    (byInduction : Bool := false) (nrLemmasStx? : Option Syntax := none)
    (logged? : Option (IO.Ref (Array String)) := none) (name? : Option String := none) :
    TacticM (Option PreparedSearch) := do
  -- the warnings logged before the searches, kept where a part fails (`withScopeWarnings`)
  let logged ← match logged? with
    | some r => pure r
    | none => IO.mkRef #[]
  -- how a warning names the lemma, read from the statement as it is written (before the model's
  -- bridge, which `name?` gives where it rewrote the goal)
  let name ← match name? with
    | some n => pure n
    | none => lemmaNameOf (← (← getMainGoal).getType)
  -- by induction: the lemma and its restrictions, read from the statement as it is written
  let cases? ← if byInduction then some <$> readStepCases "certify" (← getMainGoal)
    else pure none
  -- the restrictions of a lemma under restrictions, which the entry puts on the trace where the
  -- registry has a table refined under restrictions (`enterSeed`)
  let restricted? ← restrictionsOfLemma? (← getMainGoal)
  replaceMainGoal [← enterRestrictions (← getMainGoal)]
  let t ← (← getMainGoal).getType
  -- a goal proved by a trace: the trace is built from the search for the opposite lemma
  if let some goal ← Witness.Tactic.witnessGoal? t then
    certifyWitnessCore goal usingStx? fuel lemmasStx? rankedStx? nrLemmasStx? name (some logged)
    return none
  if let some goal ← Witness.Tactic.nonRedundantGoal? t then
    certifyWitnessCore goal usingStx? fuel lemmasStx? rankedStx? nrLemmasStx? name (some logged)
    return none
  -- the lemma's formula, under its restrictions, whose conditions of the completeness statements
  -- are checked before the search (`ScopeCheck`)
  let formula? : Option Expr ← match ← readStatement t with
    | .holds _ φ | .holdsNormalized _ φ | .holdsNonRedundant _ _ φ => do
        let φ ← instantiateMVars φ
        pure (if φ.hasFVar || φ.hasExprMVar then none else some φ)
    | _ => pure none
  let warned ← IO.mkRef ([] : List String)
  -- what an attack on the lemma must satisfy: its negation, and the criteria where the statement
  -- is over the traces the built-in criteria keep, which `Witness.nonRedundantB` decides
  let negE : Expr → Expr → MetaM (Option (Expr × Expr)) := fun registry φ => do
    let sig := (← whnfR (← inferType registry)).getAppArgs[0]!
    let φ ← instantiateMVars φ
    let ψ := mkApp2 (mkConst ``TraceFormula.neg) sig φ
    return if ψ.hasFVar || ψ.hasExprMVar then none else some (sig, ψ)
  -- where no trace is asked for over other criteria, why, for a report at a solved leaf
  let mut noAttackNote : List String := []
  let attack? : Option (Expr × AttackOver) ← match ← readStatement t with
    | .holds (some registry) φ | .holdsNormalized registry φ =>
        pure ((← negE registry φ).map fun (_, ψ) => (ψ, .everyTrace))
    | .holdsNonRedundant registry R φ =>
        match ← negE registry φ with
        | none => pure none
        | some (sig, ψ) =>
            -- over the built-in criteria the trace must pass `Witness.nonRedundantB`, which
            -- decides them; over others (normal construction, union elements, a model's own) it
            -- need not, and the bridge takes it to them, where the formula is bridgeable
            match ← Witness.Tactic.builtinKeeps? sig registry R with
            | .ok _ => pure (some (ψ, .builtinCriteria))
            | .error why =>
                match ← bridgeableProof? (← instantiateMVars φ) with
                | .ok _ => pure (some (ψ, .bridge why))
                | .error whyBridge =>
                    noAttackNote := [s!"no attack is built: the kernel's check of a trace does \
                      not decide these criteria ({why}), and the bridge, which would take a \
                      trace of the model to the traces they keep, does not apply \
                      ({whyBridge})"]
                    pure none
    | _ => pure none
  let search := fun (hypotheses : Nat) (sc : ScopeCheck) =>
    certifyCurrentLeafPrepare "certify"
      "(continue by hand from `refute_enter` with \
`steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)"
      usingStx? fuel lemmasStx? (attack? := attack?) (noAttackNote := noAttackNote)
      (rankedStx? := rankedStx?) (hypotheses := hypotheses) (nrLemmasStx? := nrLemmasStx?)
      (onLemma := true) (scope? := some sc)
  if let some inp := cases? then
    -- a lemma the bridge does not take to non-redundant traces is refused here
    let gs ← enterStepCases "certify" inp
    let count ← IO.mkRef 0
    onEachStepCaseSearched "certify" gs do
      seedWithClause lemmasStx? nrLemmasStx?
      let i ← count.modifyGet fun i => (i + 1, i + 1)
      let part := if gs.length == 1 then s!"the step case of {name}"
        else s!"step case {i} of {gs.length} of {name}"
      some <$> search inp.conjuncts
        { name := part, formula := formula?, stepCase := true, warned, logged }
    return none
  -- a lemma the bridge does not take to non-redundant traces is refused here
  enterSeed "certify" (restricted? := restricted?)
  if (← getGoals).isEmpty then return none
  seedWithClause lemmasStx? nrLemmasStx?
  some <$> search 0 { name, formula := formula?, warned, logged }

@[inherit_doc certifyPartBody]
def certifyPart (usingStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) (rankedStx? : Option Syntax := none)
    (byInduction : Bool := false) (nrLemmasStx? : Option Syntax := none)
    (logged? : Option (IO.Ref (Array String)) := none) (name? : Option String := none) :
    TacticM (Option PreparedSearch) := do
  profileitM Exception "tamalean enter" (← getOptions) <|
    certifyPartBody usingStx? fuel lemmasStx? rankedStx? byInduction nrLemmasStx? logged? name?

/-- `certify`: `certifyPart`, and the search it prepares run. -/
def certifyCore (usingStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) (rankedStx? : Option Syntax := none)
    (byInduction : Bool := false) (nrLemmasStx? : Option Syntax := none)
    (name? : Option String := none) : TacticM Unit := do
  let logged ← IO.mkRef #[]
  withScopeWarnings logged do
    if let some p ← certifyPart usingStx? fuel lemmasStx? rankedStx? byInduction nrLemmasStx?
        (some logged) name? then
      p.run

/-- `certify_all_traces [fuel] [using S] [with lemmas]` — prove an all-traces lemma **over
every trace**: `ModuloTheory.Holds registry φ`, or `TraceFormula.Holds registry φ` over
normalized traces.  The search runs without redundancy criteria, and the kernel checks its plan,
with an explicit leaf for every case, with the data of no criteria, through
`checkTree_sound`, each leaf closed as `certify` closes it: the proof
uses neither the bridge to non-redundant traces nor the criteria.  So it is there for a lemma the bridge does not apply to (one that
mentions `KU`, say), and a lemma it proves holds on every valid trace.

**It only proves.**  It builds and checks no trace: a failed search reports its dead end, and
when that leaf is solved, so that the lemma is probably false, or one the search is stuck at, the
report points to `certify`, which builds a trace from a search over non-redundant traces and has
the kernel check it (`Search.noTraceNote`).  An exists-trace goal, the negation of a lemma, and a
statement over non-redundant traces are `certify`'s.

**Its sources are certified over every trace.**  It reads the registry's graph sources over every
trace (`DefaultGraphSources`) and not those under its criteria; handwritten graph sources of a
`using` clause that are certified only under the model's criteria are refused, by name, before
the search (`usingCertificate`).

**Prepared**, as `certifyPart` is: the search of the goal's seed is returned, not run; with
`byInduction` the step cases are closed here, their searches at once (`onEachStepCaseSearched`),
and the result is `none`. -/
def certifyAllTracesPart (usingStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) (byInduction : Bool := false) :
    TacticM (Option PreparedSearch) := do
  -- by induction: the lemma and its restrictions, read from the statement as it is written
  let cases? ← if byInduction then some <$> readStepCases "certify_all_traces" (← getMainGoal)
    else pure none
  replaceMainGoal [← enterRestrictions (← getMainGoal)]
  let t ← (← getMainGoal).getType
  let refuse : String → TacticM Unit := fun what => throwError "certify_all_traces: this \
    tactic proves an all-traces lemma over every trace (`ModuloTheory.Holds registry φ`, \
    `TraceFormula.Holds registry φ`) and nothing else, and this goal is {what}"
  if let some goal ← Witness.Tactic.witnessGoal? t then
    refuse (if goal.attack then "the negation of a lemma, which a trace proves: use `certify`"
      else "an exists-trace lemma, which a trace proves: use `certify`")
  if (← Witness.Tactic.nonRedundantGoal? t).isSome then
    refuse "stated over non-redundant traces: use `certify`"
  match ← readStatement t with
  | .holds (some _) _ | .holdsNormalized .. => pure ()
  | .holdsNonRedundant .. => refuse "stated over non-redundant traces: use `certify`"
  | _ => refuse "neither"
  let search := fun (hypotheses : Nat) =>
    certifyCurrentLeafPrepare "certify_all_traces"
      "(to continue by hand over every trace, enter the lemma with `refute_enter all_traces`, \
then `steps?`, `chase`, `certify_leaf` or `refute`.)"
      usingStx? fuel lemmasStx? (noAttackNote := [Search.noTraceNote]) (hypotheses := hypotheses)
      (onLemma := true)
  if let some inp := cases? then
    onEachStepCaseSearched "certify_all_traces"
        (← enterStepCases "certify_all_traces" inp (entry := .noCriteria)) do
      seedWithClause lemmasStx?
      some <$> search inp.conjuncts
    return none
  enterSeed "certify_all_traces" (entry := .noCriteria)
  seedWithClause lemmasStx?
  some <$> search 0

/-- `certify_all_traces`: `certifyAllTracesPart`, and the search it prepares run. -/
def certifyAllTracesCore (usingStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) (byInduction : Bool := false) : TacticM Unit := do
  if let some p ← certifyAllTracesPart usingStx? fuel lemmasStx? byInduction then p.run

/-! ## Tactic surface

One syntax per tactic.  The optional clauses come in this order: `by_induction` (`readStepCases`), a
fuel bound (default 26),
`using S` (handwritten graph sources, a `List (GraphSource sig)`, read in front of the registry's
graph sources, its source tables' entries among them, which every tactic reads; `elabUsing`) and
`with lemmas` (for the tactics that seed lemmas, none without the clause; a lemma
proved under restrictions among them, `ReusableLemma.ofHoldsUnder`/`ofTextbookUnder`, is
added to the restrictions of `certify`'s and `certify_all_traces`'s statement instead,
`enterReusedLemmas`, and refused by the tactics on a refutation already entered), then
`with_nonredundant lemmas` (lemmas that hold on the traces the criteria keep only, seeded into a
refutation over them, `ReusableLemma.seedOn`).  `with_nonredundant` and `ranked_by` are
keywords, as `with` is, so the term of the clause before them ends there.  A fact,
action or metavariable a step names, and its time point, are `colGt`-guarded (like core's
`intro`): a following line's tactic is never mistaken for an argument. -/

def rawOf (s? : Option (TSyntax `term)) : Option Syntax := s?.map (·.raw)

def fuelOf (fuel? : Option (TSyntax `num)) : Nat := (fuel?.map (·.getNat)).getD 26

/-- The time point `#t` of a named step, with the number after it. -/
def atOf (t? : Option (TSyntax `num)) (k? : Option (Option (TSyntax `num))) :
    Option (Nat × Option Nat) :=
  t?.map fun t => (t.getNat, k?.bind (·.map (·.getNat)))

/-- `refute_enter [all_traces] [by_induction] [using S]` — reflect a `model.Holds φ` goal, or a
statement over non-redundant traces, into its seed constraint context, in normal form
(`Ctx.toNormal`), simplified as the search simplifies its root, leaving the goal
`CtxRealized registry dt ctx → False` for the step tactics, over non-redundant traces
(`hnonredundant` is in scope).  A lemma over every trace that the bridge
does not take there (the model has no criteria, or the formula mentions `KU`, say) is entered over
every trace, as a lemma over the traces no criteria keep (`RedundancyCriteria.holds_iff_none`),
and an info line says so; with `all_traces`, every lemma over every trace is entered so.  The
step tactics then read the graph sources certified over every trace only.  An all-traces lemma
that is a conjunction at the top is entered conjunct by conjunct, a goal each; with
`by_induction`, its step cases are the goals, as `certify` enters them, a step case the search
judges closed closed at once. -/
syntax (name := refuteEnterStx)
  "refute_enter" (&" all_traces")? (&" by_induction")? (" using " term)? : tactic

/-- `check plan [using S]` — prove a `model.Holds φ` goal, or a statement over non-redundant
traces, by the plan `plan` (a `Plan`, whose reductions may omit the cases the search's syntactic
closer closes at once): the plan gets an explicit leaf for every case, the kernel checks it with
`checkLeafPlan`, and every leaf, which the search must judge closed, is closed by the reflected
closer of the test that closes it (in Lean's context where only a test of a theory does).  A
lemma over every trace is taken to non-redundant traces through the bridge, and refused where the
bridge does not apply.  With the registry's graph sources, as `certify` reads them, and, with
`using`, the handwritten graph sources `S` in front of them, which need a certificate: over every
trace (`CertifiedGraphSources`), or over the traces the criteria keep (`CertifiedGraphSourcesOn`).
-/
syntax (name := checkStx) "check " term (" using " term)? : tactic

/-- `check_open_partial plan [using S]` — `check`, but a leaf no closer of the search closes is
tried with `omega` and `grind` in Lean's context, and one they do not close is left to the user's
own tactics, realized: the goal `False`, with the leaf's constraints as hypotheses (as `realize`
states them) and `hnonredundant` in scope.  Sources as for `check`. -/
syntax (name := checkOpenPartialStx) "check_open_partial " term (" using " term)? : tactic

/-- `rstep r [using S]` — one step of the search with the move `r`: the reduction `r`, then the
search's simplification of every case; the cases it leaves open are the goals. -/
syntax (name := rstepStx) "rstep " term (" using " term)? : tactic

/-- `rstep_raw r [using S]` — apply the reduction `r` alone: a case the search's syntactic closer
closes is closed at once by that reflected closer, and every other case is a goal. -/
syntax (name := rstepRawStx) "rstep_raw " term (" using " term)? : tactic

/-- `rclose [using S]` — close the leaf if a closer of the search closes it: by the reflected
closer of the test that closes it, or in Lean's context where only a test of a theory does.  On a
leaf stated without the trace's hypotheses (`⊢ CtxRealized registry dt ctx → False` for any `dt`),
by a closer sound on every trace (`NamedCloser.closes_anyTrace`). -/
syntax (name := rcloseStx) "rclose" (" using " term)? : tactic

/-- `chase [using S]` — the search's next step at this leaf: close it if it closes at once,
else take the first accepted move.  `chase F [#t [i]] [using S]` — find where the fact named `F`
came from (the premise of the step at `#t`, at position `i` where it has several, Tamarin's
`▶i`), by position, as the search does: a `KU` premise by the origin of its logging
(`solveAction`), any other premise of a step by its solution (`solvePremise`).  A fact that is
neither is an error.  Each is one step of the search: the move, then the search's simplification
of every case. -/
syntax (name := chaseStx)
  "chase" (ppSpace colGt ident (ppSpace colGt "#" num (ppSpace colGt num)?)?)?
    (" using " term)? : tactic

/-- `origin A [#t [k]] [using S]` — find the step that emitted the observed action named `A`
(the one at `#t`, there the one at place `k`, counted from 0 as `chase`'s positions are, where it
has several) (`solveAction`), then the search's simplification. -/
syntax (name := originStx)
  "origin " colGt ident (ppSpace colGt "#" num (ppSpace colGt num)?)? (" using " term)? : tactic

/-- `collide n [using S]` — the steps that consume `Fr(?n)` are one step, and so are the steps
of `fr` that generate `?n` (`freshUnique`); then the search's simplification. -/
syntax (name := collideStx) "collide " colGt num (" using " term)? : tactic

/-- `close_suffix [using S]` — close the leaf by the saturation suffix. -/
syntax (name := closeSuffixStx) "close_suffix" (" using " term)? : tactic

/-- `saturate [using S]` — `close_suffix`. -/
syntax (name := saturateStx) (priority := high) "saturate" (" using " term)? : tactic

/-- `refute [fuel] [using S]` — run the search's greedy driver from this leaf, with the fuel
`fuel` (26 by default), leaving the leaves it cannot close as goals. -/
syntax (name := refuteStx) "refute" (ppSpace num)? (" using " term)? : tactic

/-- `certify [by_induction] [fuel] [using S] [with lemmas] [with_nonredundant lemmas] [ranked_by h]`
— prove a lemma: the search synthesizes a plan, compiled, over the traces the model's redundancy
criteria keep, and the kernel checks it there, with an explicit leaf for every case, each closed
by the reflected closer of the search's test that closes it, on the constraints the search names;
a leaf only a test of a theory with a table of variants or a group closes is closed in Lean's
context, by `omega` and `grind` with the theory's lemma set.  A lemma
stated over every trace is taken there through the bridge, and one stated against the textbook
attacker (`model.Holds φ`) through the bridge to the registry's attacker first.  Where
the bridge does not apply (the formula mentions `KU`, has a time point that no action or
equality with a guarded time point guards, or is not closed), `certify` refuses the goal at once: state the lemma over non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry φ`), or prove it over every trace with
`certify_all_traces`.  With `set_option tamalean.check "native"` compiled code checks the plan
or the trace instead, and the proof relies on the Lean compiler; with `"none"` nothing checks
them, and the goal is closed with `sorry`; see `tamalean.check`.  When the search fails,
`certify` builds a trace from its open leaves and reports one the kernel accepts as an attack
(the compiled check, under `"native"` and `"none"`).  An exists-trace goal, or the negation of
a lemma, is proved by such a trace, which the kernel checks as it checks the trace of
`witness w`; such a goal may mention `KU`.  Over non-redundant traces
(`ModuloTheory.SatNonRedundant registry φ`, `¬ ModuloTheory.HoldsNonRedundant registry φ`) the kernel also evaluates the built-in criteria on
the trace, where they are the model's; over other criteria (an equational builtin's, a model's
own) the trace is taken to the traces they keep through the bridge, where the formula is
bridgeable, and such a goal is refused where it is not.  The search reads the registry's graph
sources, and the handwritten graph sources of a `using` clause in front of them,
which need a certificate over every trace (`CertifiedGraphSources`) or over the traces the
criteria keep (`CertifiedGraphSourcesOn`).  It takes its moves in the order of the heuristic `h`
of a `ranked_by` clause (`Refutation.Heuristic`), or else of the registry's `DefaultHeuristic`,
Tamarin's smart ranking unless the model gives one (`Heuristic.tamarinSmart`, Tamarin's default);
the step tactics read the registry's too.  The
order changes which plan the search finds and whether its fuel suffices, not what the
completeness statements say.

An all-traces lemma that is a conjunction at the top is proved conjunct by conjunct, each by its
own search; an exists-trace lemma is not split, its conjuncts being about one trace.  The
conjuncts' searches run at once, as many as `tamalean.threads` allows (by default as many as
Lean's thread pool runs), and the conjuncts are closed in order, so the plans, the messages and
the first error are those of one search after the other (`onEachPartSearched`).

`with lemmas` seeds lemmas that hold on every trace (`ReusableLemma.Holds`); `with_nonredundant
lemmas` seeds lemmas that hold on the traces the criteria keep only (`ReusableLemma.HoldsOn`, a
lemma about `KU` proved over them by `certify`, made by `ReusableLemma.ofHoldsNonRedundant`).  That
is sound because `certify` refutes over those traces whatever the statement, a lemma over every
trace through the bridge; `with` refuses such a lemma, and `certify_all_traces` takes none.

`certify by_induction [fuel] [using S] [with lemmas] [ranked_by h]` proves an all-traces lemma
`∀x̄ #ī. A ⇒ C` by Tamarin's induction: a trace that violates it has a shortest prefix that
violates it, whose last position `L` the constraint `last L` names, and on which the lemma holds
before `L`.  `certify` refutes that **step case** (`Induction.stepCases`): the seed of the lemma,
its restrictions, the **hypothesis**, the lemma relativized to the positions before `L` (Tamarin's
`last(#t)` written `¬(#t < L)`, `¬last(#t)` written `#t < L`), and `last L`; the theorem
`Induction.holdsNonRedundant_of_stepCases` gives the lemma from the refutation.  A conjunction of
such lemmas at the top is proved by mutual induction: one step case per conjunct, each with the
hypotheses of all of them, each refuted by its own search, which ranks the step case by the
model's heuristic as Tamarin ranks it by its own, with nothing of its own for the hypotheses
(`Heuristic.forInduction`) unless a `ranked_by` clause says otherwise; the step
cases' searches run at once, as the conjuncts' do.  A statement
over every trace, over non-redundant traces, under restrictions or against the textbook attacker is
entered as `certify` enters it, then by its step cases; a restriction that may fail on a prefix of
a trace it holds on is part of the hypotheses, as Tamarin conjoins it to the counterexample.  A
goal the induction does not take (an exists-trace lemma, the negation of a lemma, a conjunct
not seen to hold on the empty trace, a hypothesis with an existential time point no action at it
guards, criteria not known to keep prefixes) is refused with the reason (`LIMITATIONS.md` §9).

A proof reuses exactly the lemmas of its `with` clause, and none without one.  The clause is a list of reusable lemmas, or a list of statements, each taken
with the theorem that proves it: `with NAME.Lemmas.l.reused`, the list of the `[reuse]` lemmas a
`.spthy` file has before its lemma `l`, reuses what Tamarin reuses in the proof of `l`.  A
statement no theorem proves yet is an error that names it.  The two kinds of list join by `++`
(`with NAME.Lemmas.l.reused ++ [L]`).  A lemma proved under restrictions
(`ReusableLemma.ofTextbookUnder h`, `ofHoldsUnder h`, or a statement under restrictions) is added
to the goal's restrictions, which must contain its own (the kernel decides it, and the error names
a restriction that is missing). -/
syntax (name := certifyStx)
  "certify" (&" by_induction")? (ppSpace num)? (" using " term)? (" with " term)?
    (" with_nonredundant " term)? (" ranked_by " term)? : tactic

/-- `certify_leaf [fuel] [using S] [with lemmas] [with_nonredundant lemmas]` — `certify` on the
current leaf. -/
syntax (name := certifyLeafStx)
  "certify_leaf" (ppSpace num)? (" using " term)? (" with " term)?
    (" with_nonredundant " term)? : tactic

/-- `certify_all_traces [by_induction] [fuel] [using S] [with lemmas]` — prove an all-traces
lemma over every trace (`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`): the
search runs without redundancy criteria, and the kernel checks its plan with `checkLeafPlan` and
the data of no criteria, each leaf closed as `certify` closes it.  For a lemma the bridge to
non-redundant traces does not apply to, such as one that mentions `KU`.  It only proves: it
builds no trace, and a failure whose leaf is solved, or one the search is stuck at, points to
`certify`, which does.  The search reads the registry's graph sources over every trace, and the
handwritten graph sources of a `using` clause in front of them, which need a certificate over
every trace (`CertifiedGraphSources`): sources certified only under the model's criteria are
refused.  A lemma that is a conjunction at the top is proved conjunct by conjunct; with
`by_induction`, by its step cases, as `certify` does, their searches at once.  The `with` clause is
`certify`'s: the proof reuses exactly the lemmas it lists, `NAME.Lemmas.l.reused` among them. -/
syntax (name := certifyAllTracesStx)
  "certify_all_traces" (&" by_induction")? (ppSpace num)? (" using " term)? (" with " term)? :
    tactic

/-- The lemma of a `.spthy` file that the goal `ty` states, `l` for `NAME.Lemmas.l` or
`¬ NAME.Lemmas.l`, which the line of `tamalean.timing` names. -/
def timingLemma? (ty : Expr) : Option String :=
  let ty := ty.consumeMData
  let ty := if ty.isAppOfArity ``Not 1 then ty.appArg!.consumeMData else ty
  match ty.getAppFn.constName? with
  | some (.str (.str _ "Lemmas") l) => some l
  | _ => none

/-- Whether `s` contains `pat`. -/
private def hasPiece (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- **The outcome of a failed `certify`**, read off the text `msg` of its error: `attack found`,
`no trace` or `no verdict`.  The error of a part (a conjunct, a step case) starts with lines that
name the part, each ending in `:` (`onEachPart`), and goes on with the part's own error.  That
error is `NAME: TEXT`, with `NAME` the tactic's name.  The outcome is `attack found` where `TEXT`
starts with the fixed part of an attack's message (`Verdicts.attacks`), `no trace` where `TEXT` is
the message that no trace satisfies the goal (`Verdicts.noTraces`), and `no verdict` otherwise.
So "no non-redundant trace satisfies the formula: … That says nothing about every trace …",
which starts as a verdict's message and goes on, is no verdict.  `tamalean.timing` gives the
outcome in its line; `Tamalean/Test/Spthy/Timing.lean` tests it. -/
def failureOutcome (msg : String) : String :=
  let own := "\n".intercalate ((msg.splitOn "\n").dropWhile (·.endsWith ":"))
  match own.splitOn ": " with
  | _ :: rest@(_ :: _) =>
      let text := ": ".intercalate rest
      if Verdicts.attacks.any (text.startsWith ·) then "attack found"
      else if Verdicts.noTraces.contains text then "no trace"
      else "no verdict"
  | _ => "no verdict"

/-- The first line of an error, for the line of `tamalean.timing`: with a conjunct's error, the
line that names the conjunct and the error's first line. -/
def timingMessage (msg : String) : String :=
  match msg.splitOn "\n" with
  | l₁ :: l₂ :: _ =>
      if hasPiece l₁ ": conjunct " && l₁.endsWith ":" then Tamalean.Engine.Timing.firstLine (l₁ ++ " " ++ l₂)
      else Tamalean.Engine.Timing.firstLine msg
  | _ => Tamalean.Engine.Timing.firstLine msg

/-- **`certify`, timed** (`tamalean.timing`, `Tamalean/Engine/Tactics/Timing.lean`).  Where the
options ask for a line, run `k` with `Elab.async` off on a goal of its own, close the goal by an
auxiliary theorem with `k`'s proof, which the kernel checks at once, and report the outcome and
the milliseconds from the start of `k` to the end of that check.  The statement and the proof are
`k`'s: the option changes when the kernel checks the proof, not what is proved.  A proof with
`sorry` (under `tamalean.check "none"`), with goals left or with local hypotheses is assigned as it
is.  Without the options, `k` alone. -/
def withTiming (command : String) (k : TacticM Unit) : TacticM Unit := do
  let w ← match Tamalean.Engine.Timing.wanted (← getOptions) with
    | .ok w => pure w
    | .error e => throwError e
  unless w.any do
    k
    return
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let ty ← instantiateMVars (← g.getType)
  let name := match ← Lean.Elab.Term.getDeclName? with
    | some n => n.toString
    | none => "_"
  let lemma? := timingLemma? ty
  Tamalean.Engine.Timing.reportStart w command name lemma?
  let n₀ := (← getThe Core.State).messages.unreported.size
  searchMsRef.set 0
  let t₀ ← IO.monoMsNow
  let line (outcome : String) (message? : Option String) : TacticM Unit := do
    let ms := (← IO.monoMsNow) - t₀
    let searchMs? ← if tamalean.timePhases.get (← getOptions) then some <$> searchMsRef.get
      else pure none
    Tamalean.Engine.Timing.report w { command, name, lemma?, outcome, ms, message?, searchMs? }
      (logInfo ·)
  -- the first error `k` logged without throwing it, if any
  let firstError : TacticM (Option MessageData) := do
    let new := (← getThe Core.State).messages.unreported.toList.drop n₀
    return (new.find? (·.severity == .error)).map (·.data)
  let failed (m : MessageData) : TacticM Unit := do
    let text ← m.toString
    line (failureOutcome text) (some (timingMessage text))
  try
    withOptions (Elab.async.set · false) do
      let g' ← g.withContext <| mkFreshExprSyntheticOpaqueMVar ty (← g.getTag)
      setGoals [g'.mvarId!]
      k
      let left ← getGoals
      let pf ← instantiateMVars g'
      if left.isEmpty && !pf.hasMVar && !pf.hasFVar && !ty.hasFVar && !pf.hasSorry then
        g.assign (← profileitM Exception "tamalean final" (← getOptions) <|
          g.withContext <| Leaf.mkAuxTheoremOwnBudget ty pf)
      else
        g.assign pf
      setGoals (left ++ rest)
    match ← firstError with
    | some m => failed m
    | none => line "proved" none
  catch e =>
    failed ((← firstError).getD e.toMessageData)
    throw e

open Tamalean.Engine.Tactics.ModelBridge (bridgeGoal modelStatement?) in
elab_rules : tactic
  | `(tactic| refute_enter $[all_traces%$all]? $[by_induction%$ind]? $[using $srcs]?) => do
      bridgeGoal "refute_enter"
      let entry : AllTracesEntry := if all.isSome then .force else .fallback
      if ind.isSome then refuteEnterInductionCore (rawOf srcs) entry
      else byParts "refute_enter" (refuteEnterCore (rawOf srcs) (entry := entry))
  | `(tactic| check $plan $[using $srcs]?) => do
      bridgeGoal "check"
      handPlanCheckCore .check "check" (rawOf srcs) plan.raw
  | `(tactic| check_open_partial $plan $[using $srcs]?) => do
      bridgeGoal "check_open_partial"
      handPlanCheckCore .checkOpenPartial "check_open_partial" (rawOf srcs) plan.raw
  | `(tactic| rstep $r $[using $srcs]?) => do
      bridgeGoal "rstep"
      rstepCore r (rawOf srcs)
  | `(tactic| rstep_raw $r $[using $srcs]?) => do
      bridgeGoal "rstep_raw"
      rstepRawCore r (rawOf srcs)
  | `(tactic| rclose $[using $srcs]?) => do
      bridgeGoal "rclose"
      rcloseCore (rawOf srcs)
  | `(tactic| chase $[using $srcs]?) => do
      bridgeGoal "chase"
      chaseCore (rawOf srcs)
  | `(tactic| chase $f:ident $[# $t:num $[$i:num]?]? $[using $srcs]?) => do
      bridgeGoal "chase"
      chaseNamedCore f (atOf t i) (rawOf srcs)
  | `(tactic| origin $a:ident $[# $t:num $[$k:num]?]? $[using $srcs]?) => do
      bridgeGoal "origin"
      originNamedCore a (atOf t k) (rawOf srcs)
  | `(tactic| collide $n:num $[using $srcs]?) => do
      bridgeGoal "collide"
      collideCore n.getNat (rawOf srcs)
  | `(tactic| close_suffix $[using $srcs]?) => do
      bridgeGoal "close_suffix"
      closeSuffixCore (rawOf srcs)
  | `(tactic| saturate $[using $srcs]?) => do
      bridgeGoal "saturate"
      closeSuffixCore (rawOf srcs)
  | `(tactic| refute $[$fuel]? $[using $srcs]?) => do
      bridgeGoal "refute"
      refuteCore (rawOf srcs) (fuelOf fuel)
  | `(tactic| certify $[by_induction%$ind]? $[$fuel]? $[using $srcs]? $[with $ls]?
      $[with_nonredundant $nr]? $[ranked_by $h]?) => withTiming "certify" do
      -- a warning names a lemma of a model as it is written, before its bridge
      let t ← (← getMainGoal).getType
      let name? ← if (← modelStatement? t).isSome then some <$> lemmaNameOf t else pure none
      bridgeGoal "certify"
      enterReusedLemmas "certify" (rawOf ls)
      if ind.isSome then
        certifyCore (rawOf srcs) (fuelOf fuel) (rawOf ls) (rawOf h) (byInduction := true)
          (nrLemmasStx? := rawOf nr) (name? := name?)
      else do
        let logged ← IO.mkRef #[]
        withScopeWarnings logged <| byPartsSearched "certify" <|
          certifyPart (rawOf srcs) (fuelOf fuel) (rawOf ls) (rawOf h) (nrLemmasStx? := rawOf nr)
            (logged? := some logged) (name? := name?)
  | `(tactic| certify_leaf $[$fuel]? $[using $srcs]? $[with $ls]? $[with_nonredundant $nr]?) => do
      bridgeGoal "certify_leaf"
      certifyLeafCore (rawOf srcs) (fuelOf fuel) (rawOf ls) (rawOf nr)
  | `(tactic| certify_all_traces $[by_induction%$ind]? $[$fuel]? $[using $srcs]? $[with $ls]?) =>
      withTiming "certify_all_traces" do
        bridgeGoal "certify_all_traces"
        enterReusedLemmas "certify_all_traces" (rawOf ls)
        if ind.isSome then
          certifyAllTracesCore (rawOf srcs) (fuelOf fuel) (rawOf ls) (byInduction := true)
        else byPartsSearched "certify_all_traces" <|
          certifyAllTracesPart (rawOf srcs) (fuelOf fuel) (rawOf ls)

end Tamalean.Engine.Refutation.Interactive
