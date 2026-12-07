module

public import Tamalean.Test.Search.SolvedCheckHarness
public import Tamalean.Test.Search.LeafMoves
public import Tamalean.Test.Search.DeadEndsXor
public import Tamalean.Test.Attacker.XorGap
public import Tamalean.Test.Spthy.MinimalSpthy
public import Tamalean.Test.Attacker.UnionGap
public import Tamalean.Test.Redundancy.UnionElements
public import Tamalean.Test.Sources.MultisetSources
public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Test.Search.SolvedCheckHarness
meta import Tamalean.Test.Search.LeafMoves
meta import Tamalean.Test.Search.DeadEndsXor
meta import Tamalean.Test.Attacker.XorGap
meta import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Test.Attacker.UnionGap
meta import Tamalean.Test.Redundancy.UnionElements
meta import Tamalean.Test.Sources.MultisetSources
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Examples.Minimal.Pattern
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The solved check

The solved check (`SolvedForm.firstFailure`, `Tamalean/Engine/Search/SolvedCheck.lean`) says when
an open leaf of a failed search describes a non-redundant trace that the construction builds.
This file has

* **the conditions**, each on a small context built by hand: the context that passes, and one
  context for each way a condition fails, with the failure the check returns, grouped by what
  answers it (`SolvedForm.Failure`);
* **the check in the kernel**: `solvedB` is total and structural, and the kernel evaluates it;
* **the realization the construction records**, on that leaf: the time point of its slot, and
  the theorem that the leaf has a valid non-redundant trace that realizes it, from four kernel
  evaluations on the trace and the realization, written out;
* **the check against the construction, on the corpus** (`solved_table`, of
  `SolvedCheckHarness.lean`): every failing search of `certify` that the tests under
  `Tamalean/Test/` pin, with a line for each open leaf: whether the check accepts it, and whether
  the construction builds a trace from it, the kernel accepts the witness check of the trace,
  the built-in criteria keep it, and it realizes the leaf under the valuations the construction
  recorded (`Witness.realizesB`, by the kernel).  No leaf the check rejects gives a trace, and
  every leaf the check accepts has all four but two of nonce secrecy without its escape and two
  of the negation of `executable`, which the tables mark: the criteria do not keep their traces,
  in which the attacker builds a ciphertext that he received before (deconstruction before
  construction), a gap of the check.  Three of these searches are over multiset union, outside
  the fragment the check is designed for: none of their leaves is solved;
* **the same on searches cut short** (`solved_sweep`): a search stopped at every fuel value
  leaves open the leaves of a search in progress.  On a lemma that holds, none of them is
  solved; on a false one, the solved ones are those with a trace, but for leaves of the two
  searches above, and for one leaf of a secrecy search cut at fuel 7 that has a trace and that
  the check rejects: a `KD` premise of a step there has no edge or chain into it yet, and the
  check asks for one, as Tamarin asks for its chain;
* **a model of its own** (`Vault`), whose attacks need a decryption, a projection and a hash:
  the same tables, and an attack that needs a third chase of a fact of one shape on a path,
  which the search takes past `chaseBound`; a leaf in which one step takes a fresh name twice,
  the search closes (`freshTwiceClash`);
* **a leaf that is not solved for a gap the search is known to have**, with the reports of
  `certify`: two consumers of one linear fact that a single step concludes, where the search runs
  out of fuel before the edge that supplies the second;
* **two instances of one rule at one step** that a merge fact by fact would not equate: the
  search merges the two nodes parameter by parameter (`nodeEq`), the leaf is solved, and
  `certify` prints the attack; and two instances one only modulo the theory, which the search,
  the check and the construction all read as one.

The conditions are tested on contexts built by hand; the check itself is for the leaves the
checker reaches from a seed of the scope, open (`Search.Scope`, `Search.Reached`), so a context
that a closer or a forbidden pattern closes, or that is outside the scope, is shown so instead.
-/

@[expose] public section

namespace Tamalean.Test.Search.SolvedCheck.Conditions

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Refutation.SolvedForm
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern

abbrev S := protocolSig

/-- The data of MinimalPSK's criteria: the four built-in ones. -/
abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

/-- The first condition `ctx` fails, with the certificate `cert`. -/
private def failure (ctx : Ctx S) (cert : Certificate S := {}) :
    Option (SolvedForm.Failure S) :=
  firstFailure registry D [] ctx cert

private def ltI (a b : Nat) : Constraint S := Constraint.ltIdx ⟨a⟩ ⟨b⟩
private def eqI (a b : Nat) : Constraint S := Constraint.eqIdx ⟨a⟩ ⟨b⟩
private def isFreshC (p : TermPattern) : Constraint S := .termCondition (.isFresh p)

/-! ### A solved leaf

The attacker knows a message he never sends: the negated lemma `KU(x) @ i ⇒ ∃ j. K(x) @ j` at
its root.  `x` is a message variable that nothing constrains, so its `KU` is trivial, and the
universal has no match.  The trace is `fr`, `gen_fresh`. -/

private def knownUnsent : Ctx S :=
  [.observed (.KU (mv 0)) ⟨0⟩, .formula (.allT ⟨1⟩ (.atom false (.action (.K (mv 0)) ⟨1⟩)))]

#guard (failure knownUnsent).isNone
#guard solvedB registry D [] knownUnsent {}
#guard (laidTrace registry knownUnsent {}).length == 2

/-! ### Equations and sorts -/

-- `?0 = h(?1)` defines `?0`, so `?0 = h(h(?1))` does not hold after the definitions
#guard failure [Constraint.eqTerm (mv 0) (hashP (hashP (mv 1))),
  Constraint.eqTerm (mv 0) (hashP (mv 1))] matches some (.equations (.equation ..))
#guard failure [.formula (.atom false (.mEq (mv 0) (mv 0)))] matches
  some (.equations (.disequation ..))
#guard failure [isFreshC (constP "c")] matches some (.equations (.sort _))
-- a variable sorted fresh and public gets a public name
#guard failure [isFreshC (mv 0), .termCondition (.isConst (mv 0))] matches
  some (.equations (.sort _))

/-! ### Classes and instances

A negated equality of two slots of one class is not a condition: the leaf closer closes it
(`slotEqClash`), and the check is asked of open leaves only. -/

#guard leafCloses registry [.formula (.atom false (.tEq ⟨0⟩ ⟨1⟩)), eqI 1 2, eqI 0 2]

/-- Two rules at two slots that a third identifies: the closer for two rules at one step reads
one equality, and does not close this; the search closes it by `nodeEq`, which the checker
accepts with no case, two nodes of one step with two rules (`nodeEqMove?`). -/
private def twoRules : Ctx S :=
  [.node ⟨0⟩ ⟨registerPsk, [mv 0, mv 1, mv 2]⟩, .node ⟨1⟩ ⟨revealPsk, [mv 3, mv 4]⟩, eqI 0 2,
   eqI 1 2]

#guard failure twoRules matches some (.graph (.twoRules ..))
#guard !leafCloses registry twoRules
#guard acceptedMoves registry D twoRules {} matches [(.nodeEq ⟨0⟩ ⟨1⟩, [])]

/-- `registerPsk` twice at `#0`, with one key `~psk`, its first parameter, for the agents `a`
and `b`: the two instances cannot agree in their second parameter. -/
private def twoInstances : Ctx S :=
  [.node ⟨0⟩ ⟨registerPsk, [mv 0, constP "a", mv 2]⟩,
   .node ⟨0⟩ ⟨registerPsk, [mv 0, constP "b", mv 2]⟩]

#guard failure twoInstances matches some (.graph (.twoInstances ..))

/-- The same for two agents the leaf leaves open: the check reads the leaf as it is, and two
instances whose parameters are not `equated` are two, which `nodeEq` would make one. -/
private def oneInstance : Ctx S :=
  [.node ⟨0⟩ ⟨registerPsk, [mv 0, mv 1, mv 2]⟩, .node ⟨0⟩ ⟨registerPsk, [mv 0, mv 3, mv 2]⟩]

#guard failure oneInstance matches some (.graph (.twoInstances ..))
-- with the leaf's equation between the two agents, they are one
#guard !(failure (Constraint.eqTerm (mv 1) (mv 3) :: oneInstance) matches
  some (.graph (.twoInstances ..)))

/-- Two instances one only modulo the theory, at two slots the leaf identifies: `fst(<?1, ?4>)`
and `?1` as the first agent (a destructor in a node, so outside the scope).  The search reads
them as one (`equated`, which `nodeEq` tests: the carrier compares open terms), and so do the
check and the construction, which lays out one step for each class of slots: the class has one
step, not two. -/
private def moduloTheory : Ctx S :=
  [.node ⟨0⟩ ⟨registerPsk, [mv 0, .func .fst [pairP (mv 1) (mv 4)], mv 2]⟩,
   .node ⟨1⟩ ⟨registerPsk, [mv 0, mv 1, mv 2]⟩, eqI 1 0]

#guard equated registry [] 1 (.func .fst [pairP (mv 1) (mv 4)]) (mv 1)
#guard !(failure moduloTheory matches some (.graph (.twoInstances ..)))
#guard (laidOrder moduloTheory).length == 1
#guard (laidTrace registry moduloTheory (({} : Certificate S).withNodes moduloTheory)).length == 1

/-! ### The layout

Orderings with a cycle, a refuted negated ordering and a slot between two that no step lies
between are not conditions: the leaf closer closes each (`cyclicOrder`, `orderClash`,
`adjacentClash`). -/

#guard leafCloses registry [ltI 0 1, ltI 1 0]
#guard failure [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩))] matches some (.graph (.notBefore ..))
-- decided: the context orders `#1` before `#0`
#guard !(failure [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), ltI 1 0] matches
  some (.graph (.notBefore ..)))
-- refuted: the context orders `#0` before `#1`, and the leaf closes
#guard leafCloses registry [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), ltI 0 1]
-- `#2` between `#0` and `#1`, between which no step lies
#guard leafCloses registry [Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩, ltI 0 2, ltI 2 1]

/-! ### The steps' instances

The check reads a step's side conditions, and its rule, premises and conclusions off its node, as
the realization does. -/

/-- `registerPsk` at `#0`, as the reduction that introduces the step records it: a node, with its
side conditions and its actions, and its `Fr` premise exploited (`withExploit`): the `fr` step at
`#10` that generated the name, with its edge. -/
private def registered : Ctx S := withExploit registry (matchedRuleBody registerPsk [] 0 ⟨0⟩) 10
private def registeredCert : Certificate S :=
  { nodes := [⟨⟨0⟩, registerPsk, [mv 0, mv 1, mv 2]⟩] }

-- the instance is the node's: the certificate takes it from the context
#guard ((Certificate.withNodes {} registered).nodes.filter (·.slot == ⟨0⟩)).map (·.params) ==
  registeredCert.nodes.map (·.params)
-- the step alone is solved: its `Fr` premise has the edge from the `fr` step
#guard (failure registered {}).isNone

/-! ### Supplies -/

-- a premise of a node that no edge ends at: the `Fr` premise of `registerPsk` at its position
#guard failure (matchedRuleBody registerPsk [] 0 ⟨0⟩) {} matches
  some (.goal (.premise (.unsupplied (.Fr _) ⟨0⟩ 0)))

/-- A second `fr` step, at `#11`, with an edge into the `Fr` premise of `registerPsk` at `#0`,
which the `fr` step at `#10` supplies already. -/
private def twoProviders : Ctx S :=
  nodeBody ⟨AttackerRules.fr S, [mv 0]⟩ ⟨11⟩ ++ [.edge ⟨11⟩ 0 ⟨0⟩ 0] ++ registered

-- two edges into one premise from two steps: edge uniqueness makes them one, which the leaf does
-- not yet say; the search's eager `edgeUnique` does
#guard failure twoProviders {} matches some (.goal (.premise (.sharedEdge ..)))
#guard (acceptedMoves registry D twoProviders {}).map (Search.reductionTag ·.1) ==
  ["edgeUnique"]

/-- Two `registerPsk` steps that take one fresh name. -/
private def twice : Ctx S :=
  withExploit registry (matchedRuleBody registerPsk [(⟨0⟩, mv 0)] 3 ⟨1⟩) 20 ++ registered

#guard failure twice {} matches some (.goal (.premise (.freshTwice ..)))

/-! ### Observed actions -/

#guard failure (.observed (.ProtoAction .Finish []) ⟨0⟩ :: registered) {} matches
  some (.goal (.action (.foreignAction ..)))
#guard failure [.observed (.ProtoAction .Finish []) ⟨0⟩] matches
  some (.goal (.action (.actionWithoutStep ..)))
#guard failure [.formula (.atom false (.action (.KU (mv 0)) ⟨0⟩)), .observed (.KU (mv 0)) ⟨0⟩]
  matches some (.goal (.action (.negatedLogged ..)))

/-! ### Attacker facts -/

-- a fresh name is no name of the attacker's own
#guard failure [.observed (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)] matches
  some (.goal (.attacker (.unexplained ..)))
-- an application of a constructor is a goal, as in Tamarin: a step of its construction rule, or a
-- `coerce` with a chain, solves it, whether or not its arguments are derived
#guard failure [.observed (.KU (hashP (mv 0))) ⟨0⟩] matches
  some (.goal (.attacker (.unexplained ..)))
#guard failure [.observed (.KU (hashP (mv 0))) ⟨0⟩, isFreshC (mv 0)] matches
  some (.goal (.attacker (.unexplained ..)))

/-! ### Formulas -/

#guard failure [.formula (.and .tt .tt)] matches some (.goal (.formula (.unopened _)))
-- a universal with a match: the `K` of a sending step
#guard failure (nodeBody ⟨AttackerRules.isend S, [mv 0]⟩ ⟨2⟩ ++ knownUnsent) matches
  some (.goal (.formula (.uninstantiated _)))
-- a universal guarded by the built-in `Fresh`: the `fr` steps the construction adds in front log
-- `Fresh` actions the leaf does not observe, so the check does not decide it
#guard failure [.formula (.allT ⟨1⟩ (.atom false (.action (.Fresh (mv 0)) ⟨1⟩)))] matches
  some (.goal (.formula (.unrecordedGuard _)))
#guard !Ctx.guardedUniversalsB
  [Constraint.formula (Sig := S) (.allT ⟨1⟩ (.atom false (.action (.Fresh (mv 0)) ⟨1⟩)))]
-- a universal guarded by `KU` is decided as any other guarded universal: the trace read off a
-- solved leaf logs a `KU` only where the leaf observes it.  Where the leaf observes none, the
-- universal holds; where it observes one, its instance there is pending
#guard Ctx.guardedUniversalsB
  [Constraint.formula (Sig := S) (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))]
#guard (failure [.formula (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))]).isNone
#guard failure [.observed (.KU (mv 0)) ⟨0⟩,
    .formula (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))] matches
  some (.goal (.formula (.uninstantiated _)))
-- a universal without a guard is outside the scope the check is for
#guard !Ctx.guardedUniversalsB
  [Constraint.formula (Sig := S) (.allT ⟨1⟩ (.atom false (.tLt ⟨1⟩ ⟨0⟩)))]
-- a seeded lemma is exempt
#guard (firstFailure registry D [.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩))]
  [.formula (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))] {}).isNone

/-! ### The criteria

A `coerce` of a transparent application and a `KD` of a term without a fresh name are not
conditions: the criteria's forbidden patterns close them (`illegalCoerce`, `kdFresh`). -/

#guard failure [.observed (.KU (pairP (mv 0) (mv 1))) ⟨0⟩] matches
  some (.normalForm (.unsplit _))
#guard patternCloses D [.node ⟨0⟩ ⟨AttackerRules.coerce S, [constP "c"]⟩]
#guard failure [.observed (.KU (mv 0)) ⟨0⟩, .observed (.KU (mv 0)) ⟨1⟩] matches
  some (.normalForm (.unmerged _))
-- without criteria, two loggings of one `KU` still fail: the trace would derive it twice
#guard firstFailure registry {} [] [.observed (.KU (mv 0)) ⟨0⟩, .observed (.KU (mv 0)) ⟨1⟩] {}
  matches some (.normalForm (.unmerged _))

/-! ### A `KD` of a message variable that a step concludes

The failure above is what is left of a chain of deconstruction steps that reaches a message
variable: under the leaf's valuation the variable is a name of the attacker's own, whose `KU`
comes first.  Where the leaf records the step that concludes the `KD`, as the steps of a chain
are recorded (`stepRecord`), and has the variable's `KU` logged before that step, the search has
its move: it orders the step before the logging (`Search.kdBeforeKuMoves`), and the orderings
have a cycle.  Tamarin closes such a system the same way: its simplifier orders the node that
concludes `KD(x)` before the `KU(x)` action (N6), `by contradiction /* cyclic */`. -/

/-- `kd_sdec` at `#1`, which reads `KD(senc(?0, ?1))` with the key `KU(?1)` and concludes
`KD(?0)`. -/
private def decrypted : Ctx S :=
  stepRecord (AttackerRules.kdApply S sdecAxiom) (fun m => mv m.val) ⟨1⟩

/-- The attacker logs `KU(?0)` at `#0`, before the step. -/
private def knownBefore : Ctx S := [.observed (.KU (mv 0)) ⟨0⟩, ltI 0 1] ++ decrypted

#guard decrypted.hasConclusion (.KD (mv 0)) ⟨1⟩

/-- The check's condition on deconstruction before construction, on its own: the first
condition these two contexts fail is an earlier one, since nothing in them concludes the `KD`
the step reads. -/
private def orderOf (ctx : Ctx S) : Option (SolvedForm.Failure S) :=
  let cert := Certificate.withNodes {} ctx
  let read := readCtx ctx
  orderFailure registry D (View.of registry read cert) ctx (.of registry read)

#guard failure decrypted {} matches some (.goal (.attacker (.unexplained ..)))
-- the step alone: a `KD` of a variable that nothing constrains; the search's one move is the chain
-- to the step's `KD` premise, which no source abstracts
#guard orderOf decrypted matches some (.normalForm (.kdOfVariable ..))
#guard (acceptedMoves registry D decrypted {}).map
  (Search.reductionTag ·.1) == ["solvePremise"]
-- with the variable's `KU` logged before the step: a move is pending, the ordering
#guard orderOf knownBefore matches some (.normalForm (.unordered (.kdBeforeKu ..)))

/-! A chain that starts at a message variable is no chain of a solved system: Tamarin closes it
where a `KU` of the variable comes before (`hasForbiddenChain`), and the variable came in through
a message the attacker sent.  The check reads the chain's start by position, the `KD` conclusion
of the step at the chain's start, and, where the criteria order deconstruction before
construction, reports it with the condition on that criterion; without the criterion the chain
is open.  So a solved leaf has no chain that waits at a variable
(`Search.chainUnfolded_of_solved`). -/

/-- A step of `irecv` at `#3`, whose `KD(?5)` starts a chain to the `KD` premise of the step of
`kd_sdec` at `#1`; `?5` is a variable nothing constrains, and the leaf records no conclusion
next to the node. -/
private def waiting : Ctx S :=
  [.node ⟨3⟩ (Checker.Node.ofSubst (AttackerRules.irecv S) fun _ => mv 5),
    .chain ⟨3⟩ 0 ⟨1⟩ 0] ++ decrypted

/-- The view of `ctx` the check reads, with the instances of its nodes. -/
private def viewOf (ctx : Ctx S) : View S :=
  View.of registry (readCtx ctx) (Certificate.withNodes {} ctx)

#guard chainWaits (viewOf waiting) ⟨3⟩ 0 == some (mv 5)
-- with the criteria: no open goal of the attacker facts, and a `KD` of a variable at its start
#guard chainSettled true (viewOf waiting) (readCtx waiting) ⟨3⟩ 0 ⟨1⟩ 0
#guard (orderGoals registry D (viewOf waiting) (readCtx waiting)
  (.of registry (readCtx waiting))).any (· matches .kdOfVariable (.metaVar ⟨5⟩) ⟨3⟩)
-- without the criterion: an open chain
#guard !chainSettled false (viewOf waiting) (readCtx waiting) ⟨3⟩ 0 ⟨1⟩ 0

/-- The kinds of the moves the search takes from `ctx`, each the first it accepts and of one
case, until the leaf closes or it has none (at most `n`); and whether the leaf closes. -/
private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c.2 (memo.update registry D ctx r)
          (reductionTag r :: rest.1, rest.2)
      | _ => ([], false)

-- the search orders the step before the logging, and the leaf closes
#guard movesFrom 4 knownBefore {} == (["kdBeforeKu"], true)

/-- The same move as a plan, which the kernel checks: no non-redundant trace deconstructs a
message to a variable whose `KU` the attacker had before. -/
example : checkPlanR registry D knownBefore
    (.reduce (.kdBeforeKu (mv 0) ⟨1⟩ ⟨0⟩) [.close .contra]) = true := by decide +kernel

/-! ### The trace -/

-- a step the registry lacks: without `pub`, nothing derives the `KU` of a public name, and the
-- trace read off the leaf does not replay
#guard firstFailure ({ rules := [], theory := registry.theory } : GRuleRegistry S) D []
  [.observed (.KU (constP "c")) ⟨0⟩] {} matches some (.trace _)

/-! ### An action without a step

The construction reads no step off a class without a node that observes an action other than a
`KU`, a built-in `Fresh` or a `K` among them: the trace read off the leaf does not replay, and the
check wants the step, which the search adds by the action's origin (`solveAction`), as Tamarin
solves that action goal by the `Fresh` rule or the sending rule. -/

private def freshObserved : Ctx S := [.observed (.Fresh (mv 0)) ⟨0⟩]
private def sendObserved : Ctx S := [.observed (.K (mv 0)) ⟨0⟩]

#guard failure freshObserved matches some (.goal (.action (.actionWithoutStep ..)))
#guard (Witness.replayD registry (laidTrace registry freshObserved {})).isNone
#guard failure sendObserved matches some (.goal (.action (.actionWithoutStep ..)))
#guard (Witness.replayD registry (laidTrace registry sendObserved {})).isNone

/-! ### In the kernel

`solvedB` is a structural definition: the kernel evaluates it, here on the solved leaf above,
with the criteria's data as the model's criteria give it. -/

example : solvedB registry D [] knownUnsent {} = true := by decide +kernel

example : solvedB registry D [] [.observed (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)] {} = false := by
  decide +kernel

/-! ### The realization

The construction records, with the trace, how it realizes the leaf (`laidRealization`).  On
the solved leaf above the trace is `fr`, `gen_fresh`, of a name of the attacker's own for `?0`;
the slot `#0`, which observes `KU(?0)`, is at the step that logs it, the second.  (`#1` is bound
by the universal, and has no time point.) -/

#guard ((laidTrace registry knownUnsent {}).map (·.rule),
    (laidRealization registry knownUnsent {}).times.map fun p => (p.1.val, p.2)) ==
  ([registry.rules.findIdx (·.name == "fr"), registry.rules.findIdx (·.name == "gen_fresh")],
    [(0, 1)])

/-- The trace of the solved leaf, and its realization, written out. -/
private def knownUnsentTrace : List (Witness.StepD S) :=
  Witness.ofNamed registry [("fr", [.fresh 0]), ("gen_fresh", [.fresh 0])]

private def knownUnsentRealization : Witness.Realization S :=
  { terms := [(⟨0⟩, .fresh 0)], times := [(⟨0⟩, 1)], providers := [((1, 0), (0, 0))] }

#guard ((laidTrace registry knownUnsent {}).map (·.vals),
    (laidRealization registry knownUnsent {}).terms.map fun p => (p.1.val, p.2)) ==
  (knownUnsentTrace.map (·.vals), knownUnsentRealization.terms.map fun p => (p.1.val, p.2))

/-- **The solved leaf has a valid non-redundant trace that realizes it**: the five checks of
`Builtin.realized_of_realizesB`, each evaluated by the kernel on the trace and the realization
above.  Nothing is searched for, and no construction code is evaluated. -/
example : ∃ dt, registry.ValidTrace dt ∧
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt ∧
    CtxRealized registry dt knownUnsent :=
  Witness.realized_of_realizesB (w := knownUnsentTrace) (tv := knownUnsentRealization.tv)
    (iv := knownUnsentRealization.iv) (π := knownUnsentRealization.π) (by decide +kernel)
    (by decide +kernel)
    (Builtin.nonRedundant_of_nonRedundantB
      (D := (HasRedundancyCriteria.criteria (registry := registry)).checkerData) rfl rfl rfl rfl rfl
      rfl rfl (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

end Tamalean.Test.Search.SolvedCheck.Conditions

/-! ## The corpus: every failing search of `certify` the tests pin

The goal is the all-traces lemma whose search fails: for an exists-trace lemma, which `certify`
proves by a trace, the lemma that its formula has no trace. -/

namespace Tamalean.Test.Search.SolvedCheck.Minimal

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK

/-! `Tamalean/Test/Search/AttackExtraction.lean`: the attacker knows a name he never sends; an
initiator starts a run no responder commits to; nonce secrecy without its escape, every leaf of
whose search is solved; `executable`, whose leaves are solved too; and a nonce some initiator
generates.  Every trace built is one the criteria keep: a leaf in which the attacker decrypts the
initiator's message, and builds the same message again for the responder, is closed by the
ordering of deconstruction before construction. -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  solved_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
    ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j := by
  solved_table

/--
error: 5 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. solved: builds yes, checks yes, non-redundant yes, realizes yes
  5. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  solved_table

/--
error: 3 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (.neg (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) := by
  solved_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (.neg (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩)))) := by
  solved_table

/-! `Tamalean/Test/Search/DeadEnds.lean` and `AttackExtraction.lean`: out of fuel after three
steps. -/

/--
error: 1 open leaf
  1. not solved (supplies: no edge ends at the premise St_I_1(?0, ?5, ?1, ?7, ~?2) (position 0) of the step at #0), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  solved_table 3

/--
error: 1 open leaf
  1. not solved (attacker facts: nothing explains KU(senc(pair($2, h(~?4)), ~?3)), needed at #4: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (.neg (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) := by
  solved_table 3

end Tamalean.Test.Search.SolvedCheck.Minimal

/-! `Tamalean/Test/Search/LeafMoves.lean`: two producers for two consumers of one linear fact,
and the lemma on which the search, with too little fuel, ends at a leaf that is not solved; the
two orders of two unrelated steps; two instances of one rule at one
step. -/

namespace Tamalean.Test.Search.LeafMoves.Twice

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All x #i #j. Used(x) @ #i & Used(x) @ #j ==> #i = #j := by
  solved_table

/-- error: solved_table: the search finds a plan -/
#guard_msgs in
example : tamarinProperty All x n #i #j #k. Used(x) @ #i & Used(x) @ #j & Started(n) @ #k
    ==> (#i = #j) | (Ex m #l. Started(m) @ #l & not (#l = #k)) := by
  solved_table

/-! **Two consumers of one linear fact that one step concludes.**  The lemma holds: with a
single `Start`, two `Use` steps would consume the one `St` it concludes.  No fresh name
identifies the two `Use` steps.  Each `St` premise is solved by an edge from a `Start`
(`solvePremise`), the lemma's restriction identifies the two `Start` steps, and the two edges
out of the one linear conclusion go to one premise (`edgeUnique`): the two `Use` steps are one,
against `#i ≠ #j`.  With fuel 5 the search runs out before the second premise: the leaf is not
solved (supplies), and its next move is that premise's edge. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 5 proof steps; the search's next move there: `chase St 2` — case-split the sources of St($?0) at #0
  raise it (`certify 10`) or continue by hand
  the leaf is not solved: supplies: no edge ends at the premise St($?0) (position 0) of the step at #0
path from the goal (12 steps):
  1. decompose (#0 ≠ #1 ∧ (∀?2. (∀#3. (¬Started(?2) @ #3 ∨ #3 = #2))))
  2. `origin Used 1` — the step that emitted Used($?0) → Use at #0
  3. `origin Started` — the step that emitted Started(~?1) → Start at #2
  4. `origin Used 3` — the step that emitted Used($?0) → Use at #1
  5. `chase St 1` — case-split the sources of St($?0) → Start at #5
  6. instantiate (∀?2. (∀#3. (¬Started(?2) @ #3 ∨ #3 = #2))) with ?2 ↦ ~?1, #3 ↦ #5 → #2 = #5
  7. #2 and #5 are one step: its nodes have one rule, and equal parameters
  8. substitute $?0 for ?4, which the context defines so
  9. substitute ~?1 for ?5, which the context defines so
  10. the edges #6.0 → #5.0 and #4.0 → #2.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #4 = #6
  11. #4 = #6: rename #6 to #4, and keep one copy of what becomes one
  12. #2 = #5: rename #5 to #2, and keep one copy of what becomes one
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  Use
    consumes: St($?0)
    actions:  Used($?0)
■ #4 = #6  fr
    actions:  FreshBuiltin(~?1)
    ⤷ before #2  [Fr(~?1)]
■ #2 = #5  Start
    consumes: Fr(~?1)
    actions:  Started(~?1)
    ⤷ before #1  [St($?0)]
■ #1  Use
    consumes: St($?0)
    actions:  Used($?0)
constraints: (∀?2. (∀#3. (¬Started(?2) @ #3 ∨ #3 = #2))); #0 ≠ #1
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : tamarinProperty All x n #i #j #k. Used(x) @ #i & Used(x) @ #j & Started(n) @ #k
    ==> (#i = #j) | (Ex m #l. Started(m) @ #l & not (#l = #k)) := by
  certify 5

/-- With the default fuel the search finds the plan. -/
example : tamarinProperty All x n #i #j #k. Used(x) @ #i & Used(x) @ #j & Started(n) @ #k
    ==> (#i = #j) | (Ex m #l. Started(m) @ #l & not (#l = #k)) := by
  certify

end Tamalean.Test.Search.LeafMoves.Twice

namespace Tamalean.Test.Search.LeafMoves.Apart

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All a b #i #j. A(a) @ #i & B(b) @ #j ==> #i < #j := by
  solved_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All a b #i #j. A(a) @ #i & A(b) @ #j ==> #i = #j := by
  solved_table

end Tamalean.Test.Search.LeafMoves.Apart

namespace Tamalean.Test.Search.LeafMoves.Quiet

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j) := by
  solved_table

end Tamalean.Test.Search.LeafMoves.Quiet

/-! `Tamalean/Test/Search/DeadEnds.lean` and `DeadEndsXor.lean`: two models over xor, outside
the fragment the check is designed for.  The frontend registers each one's source table under its
criteria; the sweeps here read the pair gap without it (its own source is named in a `using`
clause), and LAK06 with its table's entry of a fresh name alone, as before the tables were
registered: with the entry of `KU(h(?0))` too, the failing search on LAK06 reaches the heartbeat
limit (`DeadEndsXor.lean`). -/

namespace Tamalean.Test.Search.SolvedCheck.Xor

open Tamalean.Core Tamalean.Test.Attacker Tamalean.Examples.Xor

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria XorPairGap.registry := ⟨[]⟩

open Refutation.Checker LAK06 in
local instance (priority := high) : DefaultGraphSourcesUnderCriteria registry :=
  ⟨SourceEntry.graphSources [registry_sourceTable.entry1]⟩

open Refutation.Checker LAK06 in
local instance (priority := high) : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    (SourceEntry.graphSources [registry_sourceTable.entry1]) :=
  ⟨SourceEntry.graphSourcesExtendOn registry _ fun e he => registry_sourceTable.checked e (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; simp [registry_sourceTable])⟩

/-! The pair gap without its source: nothing solves the attacker's knowledge of the secret. -/

section Raw

/--
error: 31 open leaves
  1. not solved (attacker facts: the chain from conclusion 0 at #53 to premise 0 at #52 is open: it has not ended, and it was not unfolded), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  2. not solved (attacker facts: the chain from conclusion 0 at #53 to premise 0 at #52 is open: it has not ended, and it was not unfolded), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  3. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) is no public name, and the leaf sorts it public), out of fuel: builds yes, checks no, non-redundant yes, realizes no (isConst(?28) does not hold: )
  4. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) is no fresh name, and the leaf sorts it fresh), out of fuel: builds yes, checks no, non-redundant yes, realizes no (isFresh(xor(xor(xor(xor(xor(xor(xor(xor(?0, ?7), ?13), ?19), ?25), pair(?5, ?6)), pair(?11, ?12)), pair(?17, ?18)), pair(?23, ?24))) does not hold: )
  5. not solved (supplies: no edge ends at the premise Out(?30) (position 0) of the step at #56), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  6. not solved (attacker facts: nothing explains KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), needed at #53: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  7. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), $?30), ?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), needed at #53: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  8. not solved (attacker facts: nothing explains KD(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), needed at #53: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  9. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?30), ?31), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), needed at #53: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  10. not solved (equations and sorts: the equation zero() = xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) does not hold once the leaf's definitions are substituted: zero() ≠ xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ~?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  11. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), ?28), ?30), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24))), needed at #55: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  12. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)), pair(?30, ?31))), needed at #52: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  13. not solved (attacker facts: nothing explains KU(xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29))), needed at #49: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  14. not solved (attacker facts: nothing explains KU(xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29))), needed at #49: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  15. not solved (attacker facts: the chain from conclusion 0 at #42 to premise 0 at #41 is open: it has not ended, and it was not unfolded), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  16. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ?22), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))), needed at #41: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  17. not solved (equations and sorts: the equation pair(?22, ?23) = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) does not hold once the leaf's definitions are substituted: pair(?22, ?23) ≠ xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  18. not solved (attacker facts: nothing explains KU(xor(xor(~?19, pair(~?17, ~?18)), pair(?22, ?23))), needed at #38: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  19. not solved (attacker facts: nothing explains KU(xor(xor(~?19, pair(~?17, ~?18)), pair(?22, ?23))), needed at #38: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  20. not solved (attacker facts: the chain from conclusion 0 at #31 to premise 0 at #30 is open: it has not ended, and it was not unfolded), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  21. not solved (equations and sorts: xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) is no public name, and the leaf sorts it public), out of fuel: builds yes, checks no, non-redundant yes, realizes no (isConst(?16) does not hold: )
  22. not solved (equations and sorts: xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) is no fresh name, and the leaf sorts it fresh), out of fuel: builds yes, checks no, non-redundant yes, realizes no (isFresh(xor(xor(xor(xor(?0, ?7), ?13), pair(?5, ?6)), pair(?11, ?12))) does not hold: )
  23. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ?16), pair(~?5, ~?6)), pair(~?11, ~?12))), needed at #30: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  24. not solved (attacker facts: nothing explains KU(xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))), needed at #27: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  25. not solved (attacker facts: nothing explains KU(xor(xor(~?13, pair(~?11, ~?12)), pair(?16, ?17))), needed at #27: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  26. not solved (attacker facts: the chain from conclusion 0 at #20 to premise 0 at #19 is open: it has not ended, and it was not unfolded), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  27. not solved (attacker facts: nothing explains KU(xor(xor(xor(~?0, ~?7), ?10), pair(~?5, ~?6))), needed at #19: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  28. not solved (equations and sorts: the equation pair(?10, ?11) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(~?0, ~?7), pair(~?5, ~?6))), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  29. not solved (attacker facts: nothing explains KU(xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))), needed at #16: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  30. not solved (attacker facts: nothing explains KU(xor(xor(~?7, pair(~?5, ~?6)), pair(?10, ?11))), needed at #16: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  31. not solved (attacker facts: the chain from conclusion 0 at #9 to premise 0 at #3 is open: it has not ended, and it was not unfolded), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  solved_table

end Raw

/-! The pair gap with the source its model states (`Tamalean/Test/Attacker/XorGap.lean`), the
table entry of `KU` of a fresh name, whose cases receive the outputs of the rule and unfold the
chains from them, through `d_xor` too.  The rule has three `Fr` premises and two outputs, so two
steps of it that the search identifies are merged parameter by parameter (`Reduction.nodeEq`),
where a merge fact by fact would keep two instances; a step of it that takes one fresh name at two
of its premises is closed (`freshTwiceClash`).  The table is the summary of the sweep at fuel 22:
at the default fuel, 26, the search leaves 98 leaves open, whose construction takes the sweep past
the heartbeats below.  With the model's source in its former fact form the search left 42 leaves
open, two of them solved, each with an attack; over its graph sources since it solves none, and
the attack is expected back once the search handles xor as Tamarin does (`XorGap.lean`). -/

/--
error:   fuel 22: 80 open, 0 solved, 0 with a trace, 0 of them rejected
in all: 80 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
-- the search, which takes the chases past `chaseBound` where it has no other move, and the
-- construction of each of its leaves take more than the default heartbeats
set_option maxHeartbeats 400000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  solved_sweep 22 22 using XorPairGap.Sources.graphSources

/-! LAK06, whose source for its criteria, the table entry of `KU` of a fresh name, refines the
attacker's knowledge of a fresh name only: nothing explains his knowledge of a hash. -/

/--
error: 30 open leaves
  1. not solved (equations and sorts: xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8) is no fresh name, and the leaf sorts it fresh), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  2. not solved (equations and sorts: xor(xor(~?1, ~?5), ~?6) is no fresh name, and the leaf sorts it fresh), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  3. not solved (equations and sorts: xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8) is no fresh name, and the leaf sorts it fresh), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  4. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)), needed at #32: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  5. not solved (supplies: no edge ends at the premise Tag(~?17) (position 0) of the step at #46), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  6. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16) is no fresh name, and the leaf sorts it fresh), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  7. not solved (supplies: no edge ends at the premise Tag(~?18) (position 0) of the step at #46), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  8. not solved (supplies: no edge ends at the premise Tag(~?18) (position 0) of the step at #46), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  9. not solved (supplies: no edge ends at the premise ReaderState1(~?18, ~?19) (position 0) of the step at #46), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  10. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16) is no public name, and the leaf sorts it public): builds yes, checks no, non-redundant yes, realizes no (isConst(?17) does not hold: )
  11. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16) is no fresh name, and the leaf sorts it fresh): builds yes, checks no, non-redundant yes, realizes no (isFresh(?17) does not hold: )
  12. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), $?16), ?17)), needed at #42: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  13. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ~?16)), needed at #32: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  14. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12), ?14), ?16)), needed at #44: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  15. not solved (equations and sorts: the equation zero() = xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12) does not hold once the leaf's definitions are substituted: zero() ≠ xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  16. not solved (supplies: no edge ends at the premise Tag(~?13) (position 0) of the step at #36), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  17. not solved (supplies: no edge ends at the premise ReaderState1(~?13, ~?14) (position 0) of the step at #36), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  18. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), $?12)), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  19. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ~?12)), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  20. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8), ?10), ?12)), needed at #34: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  21. not solved (supplies: no edge ends at the premise Tag(~?9) (position 0) of the step at #26), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  22. not solved (supplies: no edge ends at the premise ReaderState1(~?9, ~?10) (position 0) of the step at #26), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  23. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), $?8)), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  24. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), ~?8)), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  25. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(xor(~?1, ~?2), ?3), ~?5), ~?6), ?8)), needed at #21: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  26. not solved (attacker facts: nothing explains KU(xor(xor(xor(~?1, ~?2), ~?5), ~?6)), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  27. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), h(?8))), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  28. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(~?1, ~?2), ~?5), ~?6), pair(?8, ?9))), needed at #6: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  29. not solved (supplies: no edge ends at the premise ReaderState1(~?5, ~?6) (position 0) of the step at #15), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
  30. not solved (attacker facts: nothing explains KU(xor(xor(~?1, ~?2), ?3)), needed at #7: no step of the leaf concludes it, and no source case solved it), out of fuel: builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  solved_table

end Tamalean.Test.Search.SolvedCheck.Xor

/-! `Tamalean/Test/Spthy/MinimalSpthy.lean`: the model read from `minimal.spthy`, with its source
tables, where the search proves the lemma. -/

namespace Tamalean.Test.Search.SolvedCheck.Raw

open Tamalean.Core Tamalean.Test.Spthy

/--
error: solved_table: the search finds a plan
-/
#guard_msgs in
example : MinimalExample.Lemmas.runningImpliesFreshLemma := by
  unfold MinimalExample.Lemmas.runningImpliesFreshLemma
  solved_table

end Tamalean.Test.Search.SolvedCheck.Raw

/-! `Tamalean/Test/Attacker/UnionGap.lean`, `Tamalean/Test/Redundancy/UnionElements.lean` and
`Tamalean/Test/Sources/MultisetSources.lean`: three models over multiset union, outside the
fragment the check is designed for.  They have an equational builtin, and their criteria have
union elements, which is no condition of the check; "non-redundant" is the verdict of the
built-in criteria on the trace (`Witness.nonRedundantB`), which does not decide union elements
either.  Their sources are the exposure analysis's graph source, which the frontend registers
where the carrier collapses no constructor to a name.  Only the union gap's leaf is solved: the
attack Tamarin finds. -/

namespace Tamalean.Test.Search.SolvedCheck.Multiset

open Tamalean.Core

/-! `secret_s` of the union gap, which Tamarin falsifies: the search's chain step at the union
`~s ++ 'a'` takes one element out, as Tamarin's does, and the case that takes `~s` out ends at
the attacker's `coerce`: one leaf, solved, whose trace is the attack, as in
`Tamalean/Test/Attacker/UnionGap.lean`.  From fuel 8 on the search reaches it. -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s := by
  unfold Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s
  solved_table

/--
error:   fuel 0 to 7: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 8 to 26: 1 open, 1 solved, 1 with a trace, 0 of them rejected
in all: 27 open leaves, 19 solved, 19 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s := by
  unfold Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s
  solved_sweep 0 26

/-! A part of a union known before it, over non-redundant traces.  The leaf passes the
conditions on its constraints: the negated lemma's universal, guarded by `KU`, has no instance.
The trace read off the leaf derives the union by its construction rule, from parts that no step
before it derives: it does not replay, so it is no violation, and the providers it records are
no provider assignment of it.  The check's last condition rejects it: union elements, the
criterion that the elements of a union are known before it, is no condition of the check. -/

/--
error: 1 open leaf
  1. not solved (the trace: the trace read off the leaf's graph is none: step 0 (ku_mun) cannot fire: its premise KU(~0) is not in the state): builds yes, checks no, non-redundant yes, realizes no (the providers the construction recorded are no provider assignment of the trace)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example :
    ModuloTheory.HoldsNonRedundant Tamalean.Test.Redundancy.UnionElements.registry
      (tamarinFormula All x y #i. KU(mun(x, y)) @ #i ==> Ex #j. KU(x) @ #j & #j < #i) := by
  solved_table

/-! `secret_s` of the multiset secrecy model, which Tamarin verifies, and which the search proves
with the exposure analysis's graph source.  And the model's `key_secret`, which `certify` proves:
no leaf of a search cut short is solved. -/

/--
error: solved_table: the search finds a plan
-/
#guard_msgs in
example : Tamalean.Test.Sources.MultisetSecrecy.Lemmas.secret_s := by
  unfold Tamalean.Test.Sources.MultisetSecrecy.Lemmas.secret_s
  solved_table

/--
error:   fuel 0 to 3: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 4 to 26: the search finds a plan
in all: 4 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : Tamalean.Test.Sources.MultisetSecrecy.Lemmas.key_secret := by
  unfold Tamalean.Test.Sources.MultisetSecrecy.Lemmas.key_secret
  solved_sweep 0 26

end Tamalean.Test.Search.SolvedCheck.Multiset

/-! ## Searches cut short

A search stopped at a fuel value leaves the leaves of a search in progress open: contexts with
a premise not yet chased, a universal not yet instantiated, two steps not yet merged.  Every
fuel value from 0 to 26 is one search.  The lemmas that hold have no trace that violates them,
so none of their leaves may be solved: nonce secrecy, with and without a seeded lemma, and the
initiator's injective agreement.  The false ones have solved leaves from the fuel at which the
search first completes one, and every solved leaf has a trace. -/

namespace Tamalean.Test.Search.SolvedCheck.Sweep

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties Tamalean.Test.Reuse.Lemmas

set_option maxHeartbeats 2000000

/--
error:   fuel 0 to 3: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 4 to 5: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6: 3 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 7: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 8 to 26: the search finds a plan
in all: 12 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  solved_sweep 0 26

/--
error:   fuel 0 to 4: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 5 to 26: the search finds a plan
in all: 5 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  solved_sweep 0 26 with [secrecyKU]

/--
error:   fuel 0 to 1: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 2: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 3 to 5: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6 to 26: the search finds a plan
in all: 7 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  solved_sweep 0 26

/--
error:   fuel 0 to 2: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 3 to 4: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 5: 3 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6: 3 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 7: 4 open, 2 solved, 3 with a trace, 1 of them rejected
  fuel 8: 5 open, 3 solved, 3 with a trace, 0 of them rejected
  fuel 9: 7 open, 3 solved, 3 with a trace, 0 of them rejected
  fuel 10: 7 open, 5 solved, 5 with a trace, 0 of them rejected
  fuel 11: 6 open, 5 solved, 5 with a trace, 0 of them rejected
  fuel 12 to 26: 5 open, 5 solved, 5 with a trace, 0 of them rejected
in all: 117 open leaves, 94 solved, 95 with a trace, 1 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  solved_sweep 0 26

/--
error:   fuel 0 to 3: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 4: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 5 to 6: 3 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 7: 3 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 8: 4 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 9 to 26: 3 open, 3 solved, 3 with a trace, 0 of them rejected
in all: 73 open leaves, 60 solved, 60 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (.neg (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) := by
  solved_sweep 0 26

/-! Lemmas about `KU`, over the traces the criteria keep, whose negations have universals guarded
by `KU`, which the check reads as any other guarded universal: the trace read off a solved leaf
logs a `KU` only where the leaf observes it.  A component of a pair known after the pair, which is
false: the split logs the component's `KU` before the pair's, where the universal
`∀ #j. ¬ KU(x) @ #j ∨ ¬ #i < #j` has its instance.  A lemma in the shape of a sources lemma, a
nonce a step keeps as a secret is an initiator's or known to the attacker before, which the search
proves: no leaf of it is solved.  And the same lemma without the initiator, which is false.  Every
solved leaf has a trace that realizes it, its universal guarded by `KU` among its constraints, and
every leaf with such a trace is solved: before the check read these universals, it rejected every
one of them. -/

/--
error:   fuel 0 to 26: 1 open, 1 solved, 1 with a trace, 0 of them rejected
in all: 27 open leaves, 27 solved, 27 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j & #i < #j) := by
  solved_sweep 0 26

/--
error:   fuel 0 to 1: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 2: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 3: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 4 to 26: the search finds a plan
in all: 5 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All A B n #i. Secret(A, B, n) @ #i
      ==> (Ex X Y #j. Running("R", "I", ⟨⟨X, Y⟩, n⟩) @ #j) | (Ex #k. KU(n) @ #k & #k < #i)) := by
  solved_sweep 0 26

/--
error:   fuel 0: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 1 to 2: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 3: 3 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 4 to 7: 3 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 8 to 26: 2 open, 2 solved, 2 with a trace, 0 of them rejected
in all: 58 open leaves, 47 solved, 47 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All A B n #i. Secret(A, B, n) @ #i ==> Ex #k. KU(n) @ #k & #k < #i) := by
  solved_sweep 0 26

end Tamalean.Test.Search.SolvedCheck.Sweep

/-! ## A model of its own

A key, a message encrypted under it that pairs two fresh names, a rule that leaks the key, and
a rule that accepts a hash of a pair.  The attacks decrypt, project and hash. -/

namespace Tamalean.Test.Search.SolvedCheck

open Tamalean.Core.Frontend

tamarin_theory Vault
functions: h/1, senc/2, sdec/2, pair/2, fst/1, snd/1
equations:
  fst(<x, y>) = x,
  snd(<x, y>) = y,
  sdec(senc(m, k), k) = m
rule Key:
  [ Fr(~k) ]
  --[ Key(~k) ]->
  [ !Key(~k) ]
rule Send:
  [ !Key(k), Fr(~m), Fr(~n) ]
  --[ Sent(~m, ~n) ]->
  [ Out(senc(<~m, ~n>, k)) ]
rule Leak:
  [ !Key(k) ]
  --[ Leaked(k) ]->
  [ Out(k) ]
rule Accept:
  [ In(h(<x, y>)) ]
  --[ Accepted(x, y) ]->
  [ ]
end

end Tamalean.Test.Search.SolvedCheck

namespace Tamalean.Test.Search.SolvedCheck.Vault

open Tamalean.Core

/-! The first component of the pair is not secret: the key leaks, and the attacker decrypts and
projects.  Nor is the hash of the second, which he builds from it. -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(m) @ #j) := by
  solved_table

/--
error:   fuel 0 to 6: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 7 to 26: 1 open, 1 solved, 1 with a trace, 0 of them rejected
in all: 27 open leaves, 20 solved, 20 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(h(n)) @ #j) := by
  solved_sweep 0 26

/-! `Accept` takes a hash the attacker builds from two names of his own. -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All x y #i. Accepted(x, y) @ #i ==> Ex #j. Sent(x, y) @ #j := by
  solved_table

/-! With the escape the lemma holds, and no leaf of a search cut short is solved. -/

/--
error:   fuel 0 to 5: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6 to 26: the search finds a plan
in all: 6 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i
    ==> not (Ex #j. K(m) @ #j) | (Ex k #r. Leaked(k) @ #r) := by
  solved_sweep 0 26

/-! **An attack past the chase bound.**  The pair of the two names, swapped, is not secret
either.  The attack needs the attacker's knowledge of three fresh names, a third chase of a fact
of one shape on a path, which the search defers past `chaseBound` and takes where it has no other
move (`Search.goalTiers`): its one open leaf is solved, and `certify` prints the attack,
where the bound used to withhold the chase.  Another leaf took the second name of one `Send` for
the first name of another, which identifies the two steps and then the two names: one `Send`
that takes one fresh name twice.  No trace has such a step, and the search closes that leaf with
the checker's closer for it (`freshTwiceClash`). -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(⟨n, m⟩) @ #j) := by
  solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (16 steps; ~n is a fresh name, $c a public name):
   0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
   1. fr: [] --[FreshBuiltin(~1)]-> [Fr(~1)]
   2. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
   3. Key: [Fr(~4)] --[Key(~4)]-> [Key(~4)]
   4. Send: [Key(~4), Fr(~0), Fr(~1)] --[Sent(~0, ~1)]-> [Out(senc(pair(~0, ~1), ~4))]
   5. irecv: [Out(senc(pair(~0, ~1), ~4))] --[]-> [KD(senc(pair(~0, ~1), ~4))]
   6. Leak: [Key(~4)] --[Leaked(~4)]-> [Out(~4)]
   7. irecv: [Out(~4)] --[]-> [KD(~4)]
   8. coerce: [KD(~4)] --[KU(~4)]-> [KU(~4)]
   9. kd_sdec: [KD(senc(pair(~0, ~1), ~4)), KU(~4)] --[]-> [KD(pair(~0, ~1))]
  10. kd_snd: [KD(pair(~0, ~1))] --[]-> [KD(~1)]
  11. coerce: [KD(~1)] --[KU(~1)]-> [KU(~1)]
  12. kd_fst: [KD(pair(~0, ~1))] --[]-> [KD(~0)]
  13. coerce: [KD(~0)] --[KU(~0)]-> [KU(~0)]
  14. ku_pair: [KU(~1), KU(~0)] --[KU(pair(~1, ~0))]-> [KU(pair(~1, ~0))]
  15. isend: [KU(pair(~1, ~0))] --[K(pair(~1, ~0))]-> [In(pair(~1, ~0))]
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(⟨n, m⟩) @ #j) := by
  certify

end Tamalean.Test.Search.SolvedCheck.Vault

/-! ## Two instances of one rule at one step

A rule with two premises of one shape.  The negated lemma has `Act(n)` at two time points and
their equality: two instances of `R` at one step.  Either `In` premise of one instance could be
an instance of either `In` pattern of the other; the steps are nodes, which the search merges
parameter by parameter (`nodeEq`), as Tamarin unifies them position by position.  The leaf is solved, and `certify` prints the attack. -/

namespace Tamalean.Test.Search.SolvedCheck

open Tamalean.Core.Frontend

tamarin_theory TwoIn
rule R:
  [ Fr(~n), In(x), In(y) ]
  --[ Act(~n) ]->
  [ ]
end

end Tamalean.Test.Search.SolvedCheck

namespace Tamalean.Test.Search.SolvedCheck.TwoIn

open Tamalean.Core

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j) := by
  solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (8 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
  2. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  3. gen_fresh: [Fr(~2)] --[KU(~2)]-> [KU(~2)]
  4. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
  5. gen_fresh: [Fr(~3)] --[KU(~3)]-> [KU(~3)]
  6. isend: [KU(~3)] --[K(~3)]-> [In(~3)]
  7. R: [Fr(~0), In(~2), In(~3)] --[Act(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j) := by
  certify

end Tamalean.Test.Search.SolvedCheck.TwoIn

/-! ## Two steps with one output

`A` outputs the hash of what it receives, and `B` receives a hash.  An open leaf of the first
lemma has two `A` steps with the same output `h(c)`, from which the attacker can get `h(c)`.  In
`EchoTwice`, `C` receives `h(h(y))`, and some leaves have two such steps in a row.  Every solved
leaf builds a trace that realizes it. -/

namespace Tamalean.Test.Search.SolvedCheck

open Tamalean.Core.Frontend

tamarin_theory EchoHash
functions: h/1
rule A:
  [ In(x) ]
  --[ Got(x) ]->
  [ Out(h(x)) ]
rule B:
  [ In(h(y)) ]
  --[ Fin(y) ]->
  [ ]
end

tamarin_theory EchoTwice
functions: h/1
rule A:
  [ In(x) ]
  --[ Got(x) ]->
  [ Out(h(x)) ]
rule C:
  [ In(h(h(y))) ]
  --[ Fin(y) ]->
  [ ]
end

end Tamalean.Test.Search.SolvedCheck

namespace Tamalean.Test.Search.SolvedCheck.EchoHash

open Tamalean.Core

/--
error: 2 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All y #i #j. Fin(y) @ #i & Got(y) @ #j ==> #i < #j := by
  solved_table

/--
error: 2 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All x #i. Got(x) @ #i ==> not (Ex #j. K(h(x)) @ #j) := by
  solved_table

end Tamalean.Test.Search.SolvedCheck.EchoHash

namespace Tamalean.Test.Search.SolvedCheck.EchoTwice

open Tamalean.Core

/--
error: 4 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All x #i. Got(x) @ #i ==> not (Ex #j. Fin(x) @ #j) := by
  solved_table

/--
error: 4 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All x #i #j. Fin(x) @ #i & Got(x) @ #j ==> #i < #j := by
  solved_table

end Tamalean.Test.Search.SolvedCheck.EchoTwice

/-! ## Leaves that stress the trace read off the graph

Two extractions from one output, a pair the attacker both receives and could build, a ciphertext
forwarded with its key, and a persistent fact whose only producer the leaf could order after its
use (the search gives that premise its edge, so the true lemma is proved).  Before the
construction read the trace off the graph, it assembled the trace message by message and searched
the orders of the classes; these leaves were the ones an order could refuse.  The trace read off
each solved leaf is one. -/

namespace Tamalean.Test.Search.SolvedCheck

tamarin_theory_file "../Spthy/spthy/placement_probes.spthy"

end Tamalean.Test.Search.SolvedCheck

namespace Tamalean.Test.Search.SolvedCheck.PlacementProbes

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.halves := by solved_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.pair_forward := by solved_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.enc_forward := by solved_table


example : Lemmas.made_before := by certify

end Tamalean.Test.Search.SolvedCheck.PlacementProbes
