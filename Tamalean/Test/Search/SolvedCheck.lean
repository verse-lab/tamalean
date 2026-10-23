import Tamalean.Test.Sources.DerivedFamilies
import Tamalean.Test.Search.SolvedCheckHarness
import Tamalean.Test.Search.LeafMoves
import Tamalean.Test.Search.DeadEndsXor
import Tamalean.Test.Attacker.XorGap
import Tamalean.Test.Spthy.MinimalSpthy
import Tamalean.Test.Attacker.UnionGap
import Tamalean.Test.Redundancy.UnionElements
import Tamalean.Test.Sources.MultisetSources
import Tamalean.Test.Reuse.Lemmas
import Tamalean.Examples.Minimal.Properties
import Tamalean.Examples.Minimal.Pattern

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
  searches above;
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

namespace Tamalean.Test.Search.SolvedCheck.Conditions

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Refutation.SolvedForm
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Pattern

private abbrev S := protocolSig

/-- The data of MinimalPSK's criteria: the four built-in ones. -/
private abbrev D : CriteriaData S :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

/-- The first condition `ctx` fails, with the certificate `cert`. -/
private def failure (ctx : Ctx S) (cert : Certificate S := {}) :
    Option (SolvedForm.Failure S) :=
  firstFailure registry D [] ctx cert

private def ltI (a b : Nat) : Constraint S := Constraint.ltIdx ⟨a⟩ ⟨b⟩
private def eqI (a b : Nat) : Constraint S := Constraint.eqIdx ⟨a⟩ ⟨b⟩
private def isFreshC (p : TermPattern) : Constraint S := .termCondition (.isFresh p)

/-- A source case with no ingredient, as an explanation of `F` at `#0`. -/
private def explained (F : GFactPattern S) (derivation : Option DerivationShape) :
    Certificate S :=
  { explanations := [⟨F, ⟨0⟩, { description := "by hand", ingredientFacts := [], derivation }, 1⟩] }

/-! ### A solved leaf

The attacker knows a message he never sends: the negated lemma `KU(x) @ i ⇒ ∃ j. K(x) @ j` at
its root.  `x` is a message variable that nothing constrains, so its `KU` is trivial, and the
universal has no match.  The trace is `fr`, `gen_fresh`. -/

private def knownUnsent : Ctx S :=
  [.observed (.KU (mv 0)) ⟨0⟩, .formula (.allT ⟨1⟩ (.atom false (.action (.K (mv 0)) ⟨1⟩)))]

#guard (failure knownUnsent).isNone
#guard solvedB registry D [] knownUnsent {}
#guard (buildFrom registry D knownUnsent {}).toOption.map (·.length) == some 2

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
#guard acceptedMoves registry [] D twoRules {} matches [(.nodeEq ⟨0⟩ ⟨1⟩, [])]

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
check and the construction, which takes two steps whose values have one normal form for one step
(`sameStep`): the class has one step, not two. -/
private def moduloTheory : Ctx S :=
  [.node ⟨0⟩ ⟨registerPsk, [mv 0, .func .fst [pairP (mv 1) (mv 4)], mv 2]⟩,
   .node ⟨1⟩ ⟨registerPsk, [mv 0, mv 1, mv 2]⟩, eqI 1 0]

#guard equated registry [] 1 (.func .fst [pairP (mv 1) (mv 4)]) (mv 1)
#guard !(failure moduloTheory matches some (.graph (.twoInstances ..)))
#guard sameStep registry.theory registerPsk
  ⟨0, [.fresh 0, .func .fst [.func .pair [.const "A", .const "B"]], .const "C"]⟩
  ⟨0, [.fresh 0, .const "A", .const "C"]⟩
#guard (groups registry (readCtx moduloTheory) (({} : Certificate S).withNodes moduloTheory)
  (valuation registry (readCtx moduloTheory))).toOption.map (·.map (·.nodes.length)) ==
    some [1]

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

/-! ### The steps' instances -/

#guard failure [.premiseAt (.KU (mv 0)) ⟨0⟩] matches some (.graph (.notOfStep _))
-- a step recorded loosely is outside the scope the check is for: its leaves record every step
-- as a node
#guard !Ctx.noRuleB [Constraint.ruleAt registerPsk ⟨0⟩]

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
-- a premise that is none of its instance's
#guard failure (.premiseAt (.KU (mv 5)) ⟨0⟩ :: registered) {} matches
  some (.graph (.notOfStep _))

/-! ### Supplies -/

#guard failure [.factInState (.Out (mv 0)) ⟨0⟩] matches some (.goal (.premise (.unsupplied ..)))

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
#guard failure [.factInState (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)] (explained (.KU (mv 0)) none)
  matches some (.goal (.attacker (.inexact ..)))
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
#guard failure [.formula (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))] matches
  some (.goal (.formula (.unrecordedGuard _)))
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
#guard patternCloses D [.factInState (.KD (constP "c")) ⟨0⟩]
#guard failure [.observed (.KU (mv 0)) ⟨0⟩, .observed (.KU (mv 0)) ⟨1⟩] matches
  some (.normalForm (.unmerged _))
#guard failure [.factInState (.KD (mv 0)) ⟨0⟩] (explained (.KD (mv 0)) (some (.extract [])))
  matches some (.normalForm (.kdOfVariable ..))
-- without criteria, two loggings of one `KU` still fail: the construction derives it once
#guard firstFailure registry {} [] [.observed (.KU (mv 0)) ⟨0⟩, .observed (.KU (mv 0)) ⟨1⟩] {}
  matches some (.normalForm (.unmerged _))

/-! ### A `KD` of a message variable that a step concludes

The failure above is what is left of a chain of deconstruction steps that reaches a message
variable: under the leaf's valuation the variable is a name of the attacker's own, whose `KU`
comes first.  Where the leaf records the step that concludes the `KD`, as the steps of a chain
are recorded (`stepRecord`), and has the variable's `KU` before that step, the search has its
moves: it logs the `KU` (`Search.orderLogMoves`) and orders the step before the logging
(`Search.kdBeforeKuMoves`), and the orderings have a cycle.  Tamarin closes such a system the
same way: its simplifier orders the node that concludes `KD(x)` before the `KU(x)` action (N6),
`by contradiction /* cyclic */`. -/

/-- `kd_sdec` at `#1`, which reads `KD(senc(?0, ?1))` with the key `KU(?1)` and concludes
`KD(?0)`. -/
private def decrypted : Ctx S :=
  stepRecord (AttackerRules.kdApply S sdecAxiom) (fun m => mv m.val) ⟨1⟩

/-- The attacker has `KU(?0)` in the state at `#0`, before the step. -/
private def knownBefore : Ctx S := [.factInState (.KU (mv 0)) ⟨0⟩, ltI 0 1] ++ decrypted

#guard decrypted.expand.contains (.conclusionAt (.KD (mv 0)) ⟨1⟩)

/-- The check's condition on deconstruction before construction, on its own: the first
condition these two contexts fail is an earlier one, since nothing in them concludes the `KD`
the step reads. -/
private def orderOf (ctx : Ctx S) : Option (SolvedForm.Failure S) :=
  let cert := Certificate.withNodes {} ctx
  let ctx := readCtx ctx
  orderFailure registry D (View.of registry ctx cert) ctx (.of registry ctx)

#guard failure decrypted {} matches some (.goal (.attacker (.unexplained ..)))
-- the step alone: a `KD` of a variable that nothing constrains; the search's one move is the chain
-- to the step's `KD` premise, which no source abstracts
#guard orderOf decrypted matches some (.normalForm (.kdOfVariable ..))
#guard (acceptedMoves registry DefaultSources.sources D decrypted {}).map
  (Search.reductionTag ·.1) == ["solvePremise"]
-- with the variable's `KU` before the step: a move is pending, the logging of that `KU`
#guard orderOf knownBefore matches some (.normalForm (.unordered (.kuLog ..)))

/-- The kinds of the moves the search takes from `ctx`, each the first it accepts and of one
case, until the leaf closes or it has none (at most `n`); and whether the leaf closes. -/
private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry DefaultSources.sources D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c.2 (memo.update registry DefaultSources.sources D ctx r)
          (reductionTag r :: rest.1, rest.2)
      | _ => ([], false)

-- the search logs the `KU`, orders the step before the logging, and the leaf closes
#guard movesFrom 4 knownBefore {} == (["kuLog", "kdBeforeKu"], true)

/-- The same two moves as a plan, which the kernel checks: no non-redundant trace deconstructs
a message to a variable whose `KU` the attacker had before. -/
example : checkPlanR registry DefaultSources.sources D knownBefore
    (.reduce (.kuLog (mv 0) ⟨0⟩) [.reduce (.kdBeforeKu (mv 0) ⟨1⟩ ⟨2⟩) [.close .contra]]) =
    true := by decide +kernel

/-! ### The assembly -/

-- a derivation that does not exist at the instance: a lift with nothing to lift
#guard failure [.factInState (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)]
  (explained (.KU (mv 0)) (some .lift)) matches some (.assembly _)

/-! ### An action without a step

The construction inserts no step for an action other than a `KU` observed at a slot without a
step, a built-in `Fresh` or a `K` among them: the check wants the step, which the search adds by
the action's origin (`solveAction`), as Tamarin solves that action goal by the `Fresh` rule or
the sending rule. -/

private def freshObserved : Ctx S := [.observed (.Fresh (mv 0)) ⟨0⟩]
private def sendObserved : Ctx S := [.observed (.K (mv 0)) ⟨0⟩]

#guard failure freshObserved matches some (.goal (.action (.actionWithoutStep ..)))
#guard (buildFrom registry D freshObserved {}).toOption.isNone
#guard failure sendObserved matches some (.goal (.action (.actionWithoutStep ..)))
#guard (buildFrom registry D sendObserved {}).toOption.isNone

/-! ### In the kernel

`solvedB` is a structural definition: the kernel evaluates it, here on the solved leaf above,
with the criteria's data as the model's criteria give it. -/

example : solvedB registry D [] knownUnsent {} = true := by decide +kernel

example : solvedB registry D [] [.observed (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)] {} = false := by
  decide +kernel

/-! ### The realization

The construction records, with the trace, how it realizes the leaf (`buildRealizedFrom`).  On
the solved leaf above the trace is `fr`, `gen_fresh`, of a name of the attacker's own for `?0`;
the slot `#0`, which observes `KU(?0)`, is at the step that logs it, the second.  (`#1` is bound
by the universal, and has no time point.)  The trace is the one `buildFrom` gives. -/

#guard (buildRealizedFrom registry D knownUnsent {}).toOption.map (·.1.map (·.vals)) ==
  (buildFrom registry D knownUnsent {}).toOption.map (·.map (·.vals))

#guard (buildRealizedFrom registry D knownUnsent {}).toOption.map
    (fun x => (x.1.map (·.rule), x.2.times.map fun p => (p.1.val, p.2))) ==
  some ([registry.rules.findIdx (·.name == "fr"), registry.rules.findIdx (·.name == "gen_fresh")],
    [(0, 1)])

/-- The trace of the solved leaf, and its realization, written out. -/
private def knownUnsentTrace : List (Witness.StepD S) :=
  Witness.ofNamed registry [("fr", [.fresh 0]), ("gen_fresh", [.fresh 0])]

private def knownUnsentRealization : Witness.Realization S :=
  { terms := [(⟨0⟩, .fresh 0)], times := [(⟨0⟩, 1)], providers := [((1, 0), (0, 0))] }

#guard (buildRealizedFrom registry D knownUnsent {}).toOption.map
    (fun x => (x.1.map (·.vals), x.2.terms.map fun p => (p.1.val, p.2))) ==
  some (knownUnsentTrace.map (·.vals), knownUnsentRealization.terms.map fun p => (p.1.val, p.2))

/-- **The solved leaf has a valid non-redundant trace that realizes it**: the five checks of
`Builtin.realized_of_realizesB`, each evaluated by the kernel on the trace and the realization
above.  Nothing is searched for, and no construction code is evaluated. -/
example : ∃ dt, registry.ValidTrace dt ∧
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt ∧
    CtxRealized registry dt knownUnsent :=
  Witness.realized_of_realizesB (w := knownUnsentTrace) (tv := knownUnsentRealization.tv)
    (iv := knownUnsentRealization.iv) (π := knownUnsentRealization.π) (by decide +kernel)
    (by decide +kernel)
    (Builtin.nonRedundant_of_checkerData registry_mergeFacts (by decide +kernel))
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
generates.  Every trace built is one the criteria keep: the source cases record the attacker's
steps of their derivations (`FactSourceCase.concluded`, `built`), so that a leaf in which the
attacker decrypts the initiator's message, and builds the same message again for the responder,
is closed by the ordering of deconstruction before construction. -/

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
  1. not solved (supplies: no edge ends at the premise St_I_1(?0, ?5, ?1, ?7, ~?2) (position 0) of the step at #0), out of fuel: builds no (St_I_1(~0, ~5, ~1, ~7, ~2), needed at #0, is not in the state: no step of the leaf supplies it)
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
  1. not solved (supplies: no edge ends at the premise Setup_I(?0, ?1, ?2, ?3) (position 0) of the step at #6), out of fuel: builds no (KU(senc(pair($2, h(~4)), ~3)) at #5: KU(~4) is not explained: no source case of the leaf derives it)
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
attack extraction: no trace could be built from this leaf: St($A'), needed at #1, is not in the state: no step of the leaf supplies it
path from the goal (10 steps):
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
the fragment the check is designed for.  The frontend computes no source table for them, and each
states its own: the pair gap's is named in a `using` clause, LAK06's are graph sources it
registers. -/

namespace Tamalean.Test.Search.SolvedCheck.Xor

open Tamalean.Core Tamalean.Test.Attacker Tamalean.Examples.Xor

/-! The pair gap without its source: no source case solves the attacker's knowledge of the
secret. -/

section Raw

/--
error: 33 open leaves
  1. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #53 (coerce): KD(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24))) is not explained: no source case of the leaf derives it)
  2. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) is no public name, and the leaf sorts it public), out of fuel: builds no (the step at #53 (pub): pub cannot fire: its parameter xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24)) is not a public name)
  3. not solved (equations and sorts: xor(xor(xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), ~?25), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)), pair(~?23, ~?24)) is no fresh name, and the leaf sorts it fresh), out of fuel: builds no (the step at #54 (fr): fr cannot fire: its parameter xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24)) is not a fresh name)
  4. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (KU(xor(xor(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~25), ~28), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18)), pair(~23, ~24))) at #56: KU(~0) is not explained: no source case of the leaf derives it)
  5. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #53 (coerce): KD(xor(xor(~25, pair(~23, ~24)), pair(~28, ~29))) is not explained: no source case of the leaf derives it)
  6. not solved (equations and sorts: xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29)) is no public name, and the leaf sorts it public), out of fuel: builds no (the step at #53 (pub): pub cannot fire: its parameter xor(xor(~25, pair(~23, ~24)), pair(~28, ~29)) is not a public name)
  7. not solved (equations and sorts: xor(xor(~?25, pair(~?23, ~?24)), pair(?28, ?29)) is no fresh name, and the leaf sorts it fresh), out of fuel: builds no (the step at #55 (fr): fr cannot fire: its parameter xor(xor(~25, pair(~23, ~24)), pair(~28, ~29)) is not a fresh name)
  8. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (KU(xor(xor(xor(~25, ~30), pair(~23, ~24)), pair(~28, ~29))) at #57: KU(~25) is not explained: no source case of the leaf derives it)
  9. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #42 (coerce): KD(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18))) is not explained: no source case of the leaf derives it)
  10. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #42 (coerce): KD(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18))) is not explained: no source case of the leaf derives it)
  11. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #42 (coerce): KD(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18))) is not explained: no source case of the leaf derives it)
  12. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (KU(xor(xor(xor(xor(xor(xor(xor(~0, ~7), ~13), ~19), ~22), pair(~5, ~6)), pair(~11, ~12)), pair(~17, ~18))) at #45: KU(~0) is not explained: no source case of the leaf derives it)
  13. not solved (equations and sorts: the equation pair(?22, ?23) = xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18)) does not hold once the leaf's definitions are substituted: pair(?22, ?23) ≠ xor(xor(xor(xor(xor(xor(~?0, ~?7), ~?13), ~?19), pair(~?5, ~?6)), pair(~?11, ~?12)), pair(~?17, ~?18))), out of fuel: builds no (the step at #39 (d_xor_0): KU(~0) is not explained: no source case of the leaf derives it)
  14. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #31 (coerce): KD(xor(xor(xor(xor(~0, ~7), ~13), pair(~5, ~6)), pair(~11, ~12))) is not explained: no source case of the leaf derives it)
  15. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #31 (coerce): KD(xor(xor(xor(xor(~0, ~7), ~13), pair(~5, ~6)), pair(~11, ~12))) is not explained: no source case of the leaf derives it)
  16. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #31 (coerce): KD(xor(xor(xor(xor(~0, ~7), ~13), pair(~5, ~6)), pair(~11, ~12))) is not explained: no source case of the leaf derives it)
  17. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #31 (coerce): KD(xor(xor(xor(xor(~0, ~7), ~13), pair(~5, ~6)), pair(~11, ~12))) is not explained: no source case of the leaf derives it)
  18. not solved (equations and sorts: xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) is no public name, and the leaf sorts it public), out of fuel: builds no (the step at #31 (pub): pub cannot fire: its parameter xor(xor(xor(xor(~0, ~7), ~13), pair(~5, ~6)), pair(~11, ~12)) is not a public name)
  19. not solved (equations and sorts: xor(xor(xor(xor(~?0, ~?7), ~?13), pair(~?5, ~?6)), pair(~?11, ~?12)) is no fresh name, and the leaf sorts it fresh), out of fuel: builds no (the step at #32 (fr): fr cannot fire: its parameter xor(xor(xor(xor(~0, ~7), ~13), pair(~5, ~6)), pair(~11, ~12)) is not a fresh name)
  20. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (KU(xor(xor(xor(xor(xor(~0, ~7), ~13), ~16), pair(~5, ~6)), pair(~11, ~12))) at #34: KU(~0) is not explained: no source case of the leaf derives it)
  21. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #19 (coerce): KD(xor(xor(~0, ~7), pair(~5, ~6))) is not explained: no source case of the leaf derives it)
  22. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #19 (coerce): KD(xor(xor(~0, ~7), pair(~5, ~6))) is not explained: no source case of the leaf derives it)
  23. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #19 (coerce): KD(xor(xor(~0, ~7), pair(~5, ~6))) is not explained: no source case of the leaf derives it)
  24. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (the step at #19 (coerce): KD(xor(xor(~0, ~7), pair(~5, ~6))) is not explained: no source case of the leaf derives it)
  25. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (KU(xor(xor(xor(~0, ~7), ~10), pair(~5, ~6))) at #23: KU(~0) is not explained: no source case of the leaf derives it)
  26. not solved (equations and sorts: the equation pair(?10, ?11) = xor(xor(~?0, ~?7), pair(~?5, ~?6)) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(~?0, ~?7), pair(~?5, ~?6))), out of fuel: builds no (the step at #16 (d_xor_0): KU(~0) is not explained: no source case of the leaf derives it)
  27. not solved (equations and sorts: xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6))) is no public name, and the leaf sorts it public), out of fuel: builds no (KU(xor(xor(~0, ~7), pair(~5, ~6))) at #19: KU(~0) is not explained: no source case of the leaf derives it)
  28. not solved (equations and sorts: xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6))) is no fresh name, and the leaf sorts it fresh), out of fuel: builds no (KU(xor(xor(~0, ~7), pair(~5, ~6))) at #19: KU(~0) is not explained: no source case of the leaf derives it)
  29. not solved (the steps' instances: KU(xor(xor(pair(~?5, ~?6), ~?7), xor(xor(~?0, ~?7), pair(~?5, ~?6)))) in the state at #2 is none of its step's instance's), out of fuel: builds no (KU(xor(xor(~0, ~7), pair(~5, ~6))) at #19: KU(~0) is not explained: no source case of the leaf derives it)
  30. not solved (attacker facts: nothing explains KD(pair(?10, ?11)), needed at #20: no step of the leaf concludes it, and no source case solved it), out of fuel: builds no (the step at #3 (coerce): KD(~0) is not explained: no source case of the leaf derives it)
  31. not solved (attacker facts: nothing explains KD(pair(?10, ?11)), needed at #20: no step of the leaf concludes it, and no source case solved it), out of fuel: builds no (the step at #3 (coerce): KD(~0) is not explained: no source case of the leaf derives it)
  32. not solved (attacker facts: the chain from conclusion 0 at #20 to premise 0 at #3 is open: it has not ended, it was not unfolded, and it starts at no message variable), out of fuel: builds no (the step at #3 (coerce): KD(~0) is not explained: no source case of the leaf derives it)
  33. not solved (attacker facts: the chain from conclusion 0 at #9 to premise 0 at #3 is open: it has not ended, it was not unfolded, and it starts at no message variable), out of fuel: builds no (the step at #3 (coerce): KD(~0) is not explained: no source case of the leaf derives it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  solved_table

end Raw

/-! The pair gap with the source its model states (`Tamalean/Test/Attacker/XorGap.lean`),
whose cases record derivations through xor: `certify` finds the attack there.  The rule has
three `Fr` premises and two outputs, so two steps of it that the search identifies are merged
parameter by parameter (`Reduction.nodeEq`), where a merge fact by fact would keep two
instances; a step of it that takes one fresh name at two of its premises is closed
(`freshTwiceClash`).  The search leaves 42 leaves open, so the table is the summary of the sweep
at the default fuel: two leaves are solved, each with an attack.  In the second the attacker's
`KU(~m)` is solved by the exposure case "R outputs it", the output `~m` itself, which records its
receipt and lift; before that case recorded a derivation, the leaf was unverifiable. -/

/--
error:   fuel 26: 42 open, 2 solved, 2 with a trace, 0 of them rejected
in all: 42 open leaves, 2 solved, 2 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
-- the search, which takes the chases past `chaseBound` where it has no other move, and the
-- construction of each of its leaves take more than the default heartbeats
set_option maxHeartbeats 400000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  solved_sweep 26 26 using [XorPairGap.Sources.source]

/-! LAK06, whose source refines the attacker's knowledge of an honest fresh name only: nothing
explains his knowledge of a hash. -/

/--
error: 31 open leaves
  1. not solved (supplies: no edge ends at the premise Reader(~?17) (position 0) of the step at #48), out of fuel: builds no (KU(xor(xor(xor(xor(~4, ~8), ~12), ~16), h(xor(xor(~1, ~2), ~3)))) at #55: KU(~16) is not explained: no source case of the leaf derives it)
  2. not solved (supplies: no edge ends at the premise Reader(~?17) (position 0) of the step at #48), out of fuel: builds no (KU(xor(~16, pair(~20, ~21))) at #55: KU(~16) is not explained: no source case of the leaf derives it)
  3. not solved (supplies: no edge ends at the premise Reader(~?17) (position 0) of the step at #48), out of fuel: builds no (KU(xor(~16, pair(~20, ~21))) at #55: KU(~16) is not explained: no source case of the leaf derives it)
  4. not solved (supplies: no edge ends at the premise Reader(~?17) (position 0) of the step at #48), out of fuel: builds no (Reader(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  5. not solved (supplies: no edge ends at the premise Tag(~?17) (position 0) of the step at #48), out of fuel: builds no (Tag(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  6. not solved (supplies: no edge ends at the premise Tag(~?17) (position 0) of the step at #48), out of fuel: builds no (Tag(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  7. not solved (equations and sorts: the equation xor(pair(~?18, h(xor(xor(?19, ~?18), ~?17))), ?21) = xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3))) does not hold once the leaf's definitions are substituted: xor(pair(~?18, h(xor(xor(?19, ~?18), ~?17))), ?21) ≠ xor(xor(xor(~?4, ~?8), ~?12), h(xor(xor(~?1, ~?2), ?3)))), out of fuel: builds no (Tag(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  8. not solved (equations and sorts: the equation pair(?22, ?23) = xor(pair(~?18, h(xor(xor(?19, ~?18), ~?17))), ?21) does not hold once the leaf's definitions are substituted: pair(?22, ?23) ≠ xor(pair(~?18, h(xor(xor(?19, ~?18), ~?17))), ?21)), out of fuel: builds no (Tag(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  9. not solved (equations and sorts: the equation pair(?22, ?23) = xor(pair(~?18, h(xor(xor(?19, ~?18), ~?17))), ?21) does not hold once the leaf's definitions are substituted: pair(?22, ?23) ≠ xor(pair(~?18, h(xor(xor(?19, ~?18), ~?17))), ?21)), out of fuel: builds no (Tag(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  10. not solved (supplies: no edge ends at the premise Tag(~?17) (position 0) of the step at #48), out of fuel: builds no (Tag(~17), needed at #48, is not in the state: no step of the leaf supplies it)
  11. not solved (supplies: no edge ends at the premise ReaderState1(~?17, ~?18) (position 0) of the step at #48), out of fuel: builds no (ReaderState1(~17, ~18), needed at #48, is not in the state: no step of the leaf supplies it)
  12. not solved (attacker facts: nothing explains KU(xor(xor(xor(xor(~?4, ~?8), ~?12), ?16), h(xor(xor(~?1, ~?2), ?3)))), needed at #44: no step of the leaf concludes it, and no source case solved it), out of fuel: builds no (KU(xor(xor(xor(xor(~4, ~8), ~12), ~16), h(xor(xor(~1, ~2), ~3)))) at #49: KU(~1) is not explained: no source case of the leaf derives it)
  13. not solved (supplies: no edge ends at the premise Reader(~?13) (position 0) of the step at #37), out of fuel: builds no (KU(xor(~12, pair(~16, ~17))) at #44: KU(~12) is not explained: no source case of the leaf derives it)
  14. not solved (supplies: no edge ends at the premise Reader(~?13) (position 0) of the step at #37), out of fuel: builds no (KU(xor(~12, pair(~16, ~17))) at #44: KU(~12) is not explained: no source case of the leaf derives it)
  15. not solved (supplies: no edge ends at the premise Reader(~?13) (position 0) of the step at #37), out of fuel: builds no (Reader(~13), needed at #37, is not in the state: no step of the leaf supplies it)
  16. not solved (supplies: no edge ends at the premise Tag(~?13) (position 0) of the step at #37), out of fuel: builds no (Tag(~13), needed at #37, is not in the state: no step of the leaf supplies it)
  17. not solved (supplies: no edge ends at the premise ReaderState1(~?13, ~?14) (position 0) of the step at #37), out of fuel: builds no (ReaderState1(~13, ~14), needed at #37, is not in the state: no step of the leaf supplies it)
  18. not solved (attacker facts: nothing explains KU(xor(xor(xor(~?4, ~?8), ?12), h(xor(xor(~?1, ~?2), ?3)))), needed at #33: no step of the leaf concludes it, and no source case solved it), out of fuel: builds no (KU(xor(xor(xor(~4, ~8), ~12), h(xor(xor(~1, ~2), ~3)))) at #38: KU(~1) is not explained: no source case of the leaf derives it)
  19. not solved (equations and sorts: the equation h(?12) = xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3))) does not hold once the leaf's definitions are substituted: h(?12) ≠ xor(xor(~?4, ~?8), h(xor(xor(~?1, ~?2), ?3)))), out of fuel: builds no (the step at #30 (d_xor_0): KU(~1) is not explained: no source case of the leaf derives it)
  20. not solved (equations and sorts: the equation pair(?12, ?13) = xor(~?8, ?11) does not hold once the leaf's definitions are substituted: pair(?12, ?13) ≠ xor(~?8, ?11)), out of fuel: builds no (Reader(~9), needed at #26, is not in the state: no step of the leaf supplies it)
  21. not solved (equations and sorts: the equation pair(?12, ?13) = xor(~?8, ?11) does not hold once the leaf's definitions are substituted: pair(?12, ?13) ≠ xor(~?8, ?11)), out of fuel: builds no (Reader(~9), needed at #26, is not in the state: no step of the leaf supplies it)
  22. not solved (supplies: no edge ends at the premise Reader(~?9) (position 0) of the step at #26), out of fuel: builds no (Reader(~9), needed at #26, is not in the state: no step of the leaf supplies it)
  23. not solved (supplies: no edge ends at the premise Tag(~?9) (position 0) of the step at #26), out of fuel: builds no (Tag(~9), needed at #26, is not in the state: no step of the leaf supplies it)
  24. not solved (supplies: no edge ends at the premise ReaderState1(~?9, ~?10) (position 0) of the step at #26), out of fuel: builds no (ReaderState1(~9, ~10), needed at #26, is not in the state: no step of the leaf supplies it)
  25. not solved (attacker facts: nothing explains KU(xor(xor(~?4, ?8), h(xor(xor(~?1, ~?2), ?3)))), needed at #22: no step of the leaf concludes it, and no source case solved it), out of fuel: builds no (KU(xor(xor(~4, ~8), h(xor(xor(~1, ~2), ~3)))) at #27: KU(~1) is not explained: no source case of the leaf derives it)
  26. not solved (equations and sorts: the equation pair(?8, ?9) = xor(~?4, ?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(~?4, ?7)), out of fuel: builds no (Reader(~5), needed at #15, is not in the state: no step of the leaf supplies it)
  27. not solved (equations and sorts: the equation pair(?8, ?9) = xor(~?4, ?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(~?4, ?7)), out of fuel: builds no (Reader(~5), needed at #15, is not in the state: no step of the leaf supplies it)
  28. not solved (supplies: no edge ends at the premise Reader(~?5) (position 0) of the step at #15), out of fuel: builds no (Reader(~5), needed at #15, is not in the state: no step of the leaf supplies it)
  29. not solved (supplies: no edge ends at the premise Tag(~?5) (position 0) of the step at #15), out of fuel: builds no (Tag(~5), needed at #15, is not in the state: no step of the leaf supplies it)
  30. not solved (supplies: no edge ends at the premise ReaderState1(~?5, ~?6) (position 0) of the step at #15), out of fuel: builds no (ReaderState1(~5, ~6), needed at #15, is not in the state: no step of the leaf supplies it)
  31. not solved (attacker facts: nothing explains KU(xor(xor(~?2, ?3), ~?1)), needed at #7: no step of the leaf concludes it, and no source case solved it), out of fuel: builds no (KU(xor(xor(~1, ~2), ~3)) at #14: KU(~1) is not explained: no source case of the leaf derives it)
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
where the carrier collapses no constructor to a name.  No leaf is solved, also on the searches
cut short. -/

namespace Tamalean.Test.Search.SolvedCheck.Multiset

open Tamalean.Core

/-! `secret_s` of the union gap, which Tamarin falsifies: the search identifies the two steps of
`R` that take the name, and with them the `fr` steps that generate it (one provider for one
premise).  The search runs out of fuel chasing the outputs of `R` through the union
deconstruction, as in `Tamalean/Test/Attacker/UnionGap.lean`, and no leaf is solved. -/

/--
error: 20 open leaves
  1. not solved (equations and sorts: the equation mun(~?20, $a) = mun(?18, ?19) does not hold once the leaf's definitions are substituted: mun(~?20, $a) ≠ mun(?18, ?19)), out of fuel: builds no (Out(mun(~3, ~4)), needed at #11, is not in the state: no step of the leaf supplies it)
  2. not solved (equations and sorts: the equation mun(?24, ?25) = mun(~?23, $a) does not hold once the leaf's definitions are substituted: mun(?24, ?25) ≠ mun(~?23, $a)), out of fuel: builds no (the step at #36 (d_mun): KD(mun(~24, ~25)) is not explained: no source case of the leaf derives it)
  3. not solved (equations and sorts: the equation mun(?23, ?24) = mun(~?22, $a) does not hold once the leaf's definitions are substituted: mun(?23, ?24) ≠ mun(~?22, $a)), out of fuel: builds no (the step at #36 (d_mun): KD(mun(~23, ~24)) is not explained: no source case of the leaf derives it)
  4. not solved (equations and sorts: the equation mun(~?23, $a) = mun(mun(?18, ?19), ?21) does not hold once the leaf's definitions are substituted: mun(~?23, $a) ≠ mun(mun(?18, ?19), ?21)), out of fuel: builds no (the step at #32 (d_mun): KD(mun(mun(~18, ~19), ~21)) is not explained: no source case of the leaf derives it)
  5. not solved (equations and sorts: the equation mun(?24, ?25) = mun(~?23, $a) does not hold once the leaf's definitions are substituted: mun(?24, ?25) ≠ mun(~?23, $a)), out of fuel: builds no (the step at #36 (d_mun): KD(mun(~24, ~25)) is not explained: no source case of the leaf derives it)
  6. not solved (equations and sorts: the equation mun(?24, ?25) = mun(~?23, $a) does not hold once the leaf's definitions are substituted: mun(?24, ?25) ≠ mun(~?23, $a)), out of fuel: builds no (the step at #36 (d_mun): KD(mun(~24, ~25)) is not explained: no source case of the leaf derives it)
  7. not solved (equations and sorts: the equation mun(?25, ?26) = mun(~?24, $a) does not hold once the leaf's definitions are substituted: mun(?25, ?26) ≠ mun(~?24, $a)), out of fuel: builds no (Out(mun(~3, ~4)), needed at #11, is not in the state: no step of the leaf supplies it)
  8. not solved (equations and sorts: the equation mun(?25, ?26) = mun(~?24, $a) does not hold once the leaf's definitions are substituted: mun(?25, ?26) ≠ mun(~?24, $a)), out of fuel: builds no (the step at #35 (kd_fst): KD(pair(mun(~25, ~26), ~28)) is not explained: no source case of the leaf derives it)
  9. not solved (equations and sorts: the equation mun(?25, ?26) = mun(~?24, $a) does not hold once the leaf's definitions are substituted: mun(?25, ?26) ≠ mun(~?24, $a)), out of fuel: builds no (the step at #35 (kd_snd): KD(pair(~27, mun(~25, ~26))) is not explained: no source case of the leaf derives it)
  10. not solved (equations and sorts: the equation mun(?25, ?26) = mun(~?24, $a) does not hold once the leaf's definitions are substituted: mun(?25, ?26) ≠ mun(~?24, $a)), out of fuel: builds no (the step at #35 (d_mun): KD(mun(mun(~25, ~26), ~28)) is not explained: no source case of the leaf derives it)
  11. not solved (equations and sorts: the equation mun(?19, ?20) = mun(~?18, $a) does not hold once the leaf's definitions are substituted: mun(?19, ?20) ≠ mun(~?18, $a)), out of fuel: builds no (the step at #30 (kd_snd): KD(pair(~21, mun(~19, ~20))) is not explained: no source case of the leaf derives it)
  12. not solved (equations and sorts: the equation mun(?19, ?20) = mun(~?18, $a) does not hold once the leaf's definitions are substituted: mun(?19, ?20) ≠ mun(~?18, $a)), out of fuel: builds no (the step at #30 (d_mun): KD(mun(mun(~19, ~20), ~22)) is not explained: no source case of the leaf derives it)
  13. not solved (equations and sorts: the equation mun(?13, ?14) = mun(~?12, $a) does not hold once the leaf's definitions are substituted: mun(?13, ?14) ≠ mun(~?12, $a)), out of fuel: builds no (the step at #25 (kd_snd): KD(pair(~15, mun(~13, ~14))) is not explained: no source case of the leaf derives it)
  14. not solved (equations and sorts: the equation mun(?13, ?14) = mun(~?12, $a) does not hold once the leaf's definitions are substituted: mun(?13, ?14) ≠ mun(~?12, $a)), out of fuel: builds no (the step at #25 (d_mun): KD(mun(mun(~13, ~14), ~16)) is not explained: no source case of the leaf derives it)
  15. not solved (equations and sorts: the equation mun(?8, ?9) = mun(~?7, $a) does not hold once the leaf's definitions are substituted: mun(?8, ?9) ≠ mun(~?7, $a)), out of fuel: builds no (the step at #18 (kd_fst): KD(pair(mun(~8, ~9), ~11)) is not explained: no source case of the leaf derives it)
  16. not solved (equations and sorts: the equation mun(?8, ?9) = mun(~?7, $a) does not hold once the leaf's definitions are substituted: mun(?8, ?9) ≠ mun(~?7, $a)), out of fuel: builds no (the step at #18 (kd_snd): KD(pair(~10, mun(~8, ~9))) is not explained: no source case of the leaf derives it)
  17. not solved (equations and sorts: the equation mun(?8, ?9) = mun(~?7, $a) does not hold once the leaf's definitions are substituted: mun(?8, ?9) ≠ mun(~?7, $a)), out of fuel: builds no (the step at #18 (d_mun): KD(mun(mun(~8, ~9), ~11)) is not explained: no source case of the leaf derives it)
  18. not solved (equations and sorts: the equation mun(?3, ?4) = mun(~?2, $a) does not hold once the leaf's definitions are substituted: mun(?3, ?4) ≠ mun(~?2, $a)), out of fuel: builds no (the step at #11 (kd_fst): KD(pair(mun(~3, ~4), ~6)) is not explained: no source case of the leaf derives it)
  19. not solved (equations and sorts: the equation mun(?3, ?4) = mun(~?2, $a) does not hold once the leaf's definitions are substituted: mun(?3, ?4) ≠ mun(~?2, $a)), out of fuel: builds no (the step at #11 (kd_snd): KD(pair(~5, mun(~3, ~4))) is not explained: no source case of the leaf derives it)
  20. not solved (equations and sorts: the equation mun(?3, ?4) = mun(~?2, $a) does not hold once the leaf's definitions are substituted: mun(?3, ?4) ≠ mun(~?2, $a)), out of fuel: builds no (the step at #11 (d_mun): KD(mun(mun(~3, ~4), ~6)) is not explained: no source case of the leaf derives it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s := by
  unfold Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s
  solved_table

/--
error:   fuel 0 to 7: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 8 to 10: 4 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 11: 5 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 12 to 14: 10 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 15: 11 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 16: 14 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 17 to 19: 13 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 20: 14 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 21: 17 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 22 to 24: 16 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 25: 17 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 26: 20 open, 0 solved, 0 with a trace, 0 of them rejected
in all: 235 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s := by
  unfold Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s
  solved_sweep 0 26

/-! A part of a union known before it, over non-redundant traces: the negated lemma's universal
is guarded by `KU`, which the check does not decide.  The trace built from the leaf constructs
the union from its parts, so it logs `KU(x)` first and is no violation; under the recorded time
points it does not realize the leaf either, at that universal. -/

/--
error: 1 open leaf
  1. not solved (formulas: (∀#1. (¬KU(?0) @ #1 ∨ #1 ≮ #0)) is guarded by `KU` or the built-in
`Fresh`: the steps the trace's construction adds log such actions, and the leaf does not record
them): builds yes, checks no, non-redundant yes, realizes no ((∀#1. (¬KU(?0) @ #1 ∨ #1 ≮ #0))
does not hold: #0 at 4)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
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
  fuel 4 to 6: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 7: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 8: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 9: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 10 to 26: the search finds a plan
in all: 14 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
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
  fuel 3 to 7: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 8 to 26: the search finds a plan
in all: 9 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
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
  fuel 3 to 6: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 7: 4 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 8: 5 open, 3 solved, 3 with a trace, 0 of them rejected
  fuel 9: 5 open, 4 solved, 4 with a trace, 0 of them rejected
  fuel 10 to 26: 5 open, 5 solved, 5 with a trace, 0 of them rejected
in all: 110 open leaves, 93 solved, 93 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  solved_sweep 0 26

/--
error:   fuel 0 to 5: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 7 to 8: 3 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 9 to 10: 3 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 11 to 26: 3 open, 3 solved, 3 with a trace, 0 of them rejected
in all: 68 open leaves, 54 solved, 54 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (.neg (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) := by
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
move (`Search.deferredMoves`): its one open leaf is solved, and `certify` prints the attack,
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
   2. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
   3. Key: [Fr(~2)] --[Key(~2)]-> [Key(~2)]
   4. Send: [Key(~2), Fr(~0), Fr(~1)] --[Sent(~0, ~1)]-> [Out(senc(pair(~0, ~1), ~2))]
   5. irecv: [Out(senc(pair(~0, ~1), ~2))] --[]-> [KD(senc(pair(~0, ~1), ~2))]
   6. Leak: [Key(~2)] --[Leaked(~2)]-> [Out(~2)]
   7. irecv: [Out(~2)] --[]-> [KD(~2)]
   8. coerce: [KD(~2)] --[KU(~2)]-> [KU(~2)]
   9. kd_sdec: [KD(senc(pair(~0, ~1), ~2)), KU(~2)] --[]-> [KD(pair(~0, ~1))]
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
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  2. gen_fresh: [Fr(~2)] --[KU(~2)]-> [KU(~2)]
  3. isend: [KU(~2)] --[K(~2)]-> [In(~2)]
  4. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
  5. gen_fresh: [Fr(~3)] --[KU(~3)]-> [KU(~3)]
  6. isend: [KU(~3)] --[K(~3)]-> [In(~3)]
  7. R: [Fr(~0), In(~2), In(~3)] --[Act(~0)]-> []
-/
#guard_msgs in
example : tamarinProperty All n #i #j. Act(n) @ #i & Act(n) @ #j ==> not (#i = #j) := by
  certify

end Tamalean.Test.Search.SolvedCheck.TwoIn

/-! ## A source case's derivation after its ingredients

`A` outputs the hash of what it receives, and `B` receives a hash.  An open leaf of the first
lemma has two `A` steps with the same output `h(c)`.  The attacker's source case for `h(c)` takes
the output of the second `A` step from the state, deconstructs it and coerces it.  The leaf does
not order the slot of that output before the derivation.  The construction prefers to place the
second `A` step and the slot of its output before the derivation (`SolvedForm.derivationEdges`).
Then a step lies between that slot and the step that sends `h(c)`, and every class gets a time
point.  In `EchoTwice`, `C` receives `h(h(y))`, and some leaves have two such slots in a row.  The
searches below read the sources derived from each registry (`derived_families`), whose cases
record derivations; with the models' source tables no case records one. -/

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

-- the sources derived from the two registries, whose cases record derivations
namespace EchoHash
derived_families registry [A, B] ([Fun.h] : List Fun)
end EchoHash

namespace EchoTwice
derived_families registry [A, C] ([Fun.h] : List Fun)
end EchoTwice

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
  solved_table using DefaultSources.sources

/--
error: 2 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All x #i. Got(x) @ #i ==> not (Ex #j. K(h(x)) @ #j) := by
  solved_table using DefaultSources.sources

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
  solved_table using DefaultSources.sources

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
  solved_table using DefaultSources.sources

end Tamalean.Test.Search.SolvedCheck.EchoTwice

/-! ## The order of the classes, with backtracking

The construction tries the orders of the classes, its order of preference first, until one gives
every class a time point (`SolvedForm.scheduleBack`).  Here the order of preference is the leaf's
orderings alone, as it was before the orderings of the source cases' derivations were added
(`placement_table`), with the sources derived from each model's registry, whose cases record
derivations (`derived_families`): the first order refuses a leaf of each model above, and
backtracking finds an order that gives every class a time point, whose trace realizes the leaf.
(With the models' source tables, which every tactic reads, no case records a derivation, and the
first order places every leaf.) -/

namespace Tamalean.Test.Search.SolvedCheck.EchoHash

open Tamalean.Core

/--
error: 2 open leaves
  1. the leaf's orderings alone: refused (no step of the trace stands for the class of #2: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  2. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
-/
#guard_msgs in
example : tamarinProperty All y #i #j. Fin(y) @ #i & Got(y) @ #j ==> #i < #j := by
  placement_table using DefaultSources.sources

end Tamalean.Test.Search.SolvedCheck.EchoHash

namespace Tamalean.Test.Search.SolvedCheck.EchoTwice

open Tamalean.Core

/--
error: 4 open leaves
  1. the leaf's orderings alone: refused (no step of the trace stands for the class of #10: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  2. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  3. the leaf's orderings alone: refused (no step of the trace stands for the class of #4: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  4. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
-/
#guard_msgs in
example : tamarinProperty All x #i. Got(x) @ #i ==> not (Ex #j. Fin(x) @ #j) := by
  placement_table using DefaultSources.sources

/--
error: 4 open leaves
  1. the leaf's orderings alone: refused (no step of the trace stands for the class of #9: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  2. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  3. the leaf's orderings alone: refused (no step of the trace stands for the class of #3: the trace had what its step concludes from another step, or the criteria put another step in its place or left it out); with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
  4. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
-/
#guard_msgs in
example : tamarinProperty All x #i #j. Fin(x) @ #i & Got(x) @ #j ==> #i < #j := by
  placement_table using DefaultSources.sources

end Tamalean.Test.Search.SolvedCheck.EchoTwice

/-! ## Leaves an order of the classes could refuse

The construction refuses an order of the classes where a class gets no time point
(`SolvedForm.scheduleBack`), and the gap `AssemblyMoves.blocked` asks that some order gives every
class one, on every leaf whose constraints pass the check.  These leaves stress it: two
extractions from one output, a pair the attacker both receives and could build, a ciphertext
forwarded with its key, and a persistent fact whose only producer the leaf could order after its
use (the search gives that premise its edge, so the true lemma is proved).  The construction gives
every class a time point in each, in every order it tries. -/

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
  1. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
-/
#guard_msgs in
example : Lemmas.halves := by placement_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.pair_forward := by solved_table

/--
error: 1 open leaf
  1. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
-/
#guard_msgs in
example : Lemmas.pair_forward := by placement_table

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.enc_forward := by solved_table

/--
error: 1 open leaf
  1. the leaf's orderings alone: placed, realizes yes; with backtracking: placed, realizes yes; the order of preference: placed, realizes yes
-/
#guard_msgs in
example : Lemmas.enc_forward := by placement_table


example : Lemmas.made_before := by certify

end Tamalean.Test.Search.SolvedCheck.PlacementProbes
