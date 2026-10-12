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
  context for each way a condition fails, with the failure the check returns;
* **the check in the kernel**: `solvedB` is total and structural, and the kernel evaluates it;
* **the realization the construction records**, on that leaf: the time point of its slot, and
  the theorem that the leaf has a valid non-redundant trace that realizes it, from four kernel
  evaluations on the trace and the realization, written out;
* **the check against the construction, on the corpus** (`solved_table`, of
  `SolvedCheckHarness.lean`): every failing search of `certify` that the tests under
  `Tamalean/Test/` pin, with a line for each open leaf: whether the check accepts it, and whether
  the construction builds a trace from it, the kernel accepts the witness check of the trace,
  the built-in criteria keep it, and it realizes the leaf under the valuations the construction
  recorded (`Witness.realizesB`, by the kernel).  Every leaf the check accepts has all four, and
  no leaf the check rejects gives a trace.  Three of these searches are over multiset union,
  outside the fragment the check is designed for: none of their leaves is solved;
* **the same on searches cut short** (`solved_sweep`): a search stopped at every fuel value
  leaves open the leaves of a search in progress.  On a lemma that holds, none of them is
  solved; on a false one, the solved ones are exactly those with a trace;
* **a model of its own** (`Vault`), whose attacks need a decryption, a projection and a hash:
  the same tables, and a leaf the search is stuck at, in which one step takes a fresh name
  twice;
* **a leaf that is not solved for a gap the search is known to have**, with the reports of
  `certify`: two consumers of one linear fact that a single step concludes, where the search's
  move adds a producer that the leaf identifies with the one it has, and the search, which
  chases an occurrence once on a path, does not propose it again;
* **two instances of one rule at one step** that no reduction of the search equates, and the
  construction does: the check reads the leaf as the construction does, the leaf is solved, and
  `certify` prints the attack.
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
  Constraint.eqTerm (mv 0) (hashP (mv 1))] matches some (.equation ..)
#guard failure [.formula (.atom false (.mEq (mv 0) (mv 0)))] matches some (.disequation ..)
#guard failure [isFreshC (constP "c")] matches some (.sort _)
-- a variable sorted fresh and public gets a public name
#guard failure [isFreshC (mv 0), .termCondition (.isConst (mv 0))] matches some (.sort _)

/-! ### Classes and instances -/

#guard failure [.formula (.atom false (.tEq ⟨0⟩ ⟨1⟩)), eqI 1 2, eqI 0 2] matches
  some (.sameSlot ..)

/-- Two rules at two slots that a third identifies: the closer for two rules at one step reads
one equality, and does not close this. -/
private def twoRules : Ctx S := [.ruleAt registerPsk ⟨0⟩, .ruleAt revealPsk ⟨1⟩, eqI 0 2, eqI 1 2]

#guard failure twoRules matches some (.twoRules ..)
#guard !leafCloses registry twoRules

/-- `registerPsk` twice at `#0`, with one key `~psk`, its first parameter, for the agents `a`
and `b`: the two instances cannot agree in their second parameter. -/
private def twoInstances : Certificate S :=
  { nodes := [⟨⟨0⟩, registerPsk, [mv 0, constP "a", mv 2]⟩,
      ⟨⟨0⟩, registerPsk, [mv 0, constP "b", mv 2]⟩] }

#guard failure [.ruleAt registerPsk ⟨0⟩, .ruleAt registerPsk ⟨0⟩] twoInstances matches
  some (.twoInstances ..)

/-- The same for two agents the leaf leaves open: the construction equates them, parameter by
parameter (`instanceEquations`), and the check reads the context as the construction does. -/
private def oneInstance : Certificate S :=
  { nodes := [⟨⟨0⟩, registerPsk, [mv 0, mv 1, mv 2]⟩, ⟨⟨0⟩, registerPsk, [mv 0, mv 3, mv 2]⟩] }

#guard !(failure [.ruleAt registerPsk ⟨0⟩, .ruleAt registerPsk ⟨0⟩] oneInstance matches
  some (.twoInstances ..))

/-! ### The layout -/

#guard failure [ltI 0 1, ltI 1 0] matches some (.cycle ..)
#guard failure [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩))] matches some (.notBefore ..)
-- decided: the context orders `#1` before `#0`
#guard !(failure [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), ltI 1 0] matches some (.notBefore ..))
-- `#2` between `#0` and `#1`, between which no step lies
#guard failure [Constraint.adjacent ⟨0⟩ ⟨1⟩ ⟨9⟩, ltI 0 2, ltI 2 1] matches some (.between ..)

/-! ### The steps' instances -/

#guard failure [.ruleAt registerPsk ⟨0⟩] matches some (.noInstance ..)
#guard failure [.premiseAt (.KU (mv 0)) ⟨0⟩] matches some (.notOfStep _)

/-- `registerPsk` at `#0`, as the reduction that introduces the step records it: a node, with its
side conditions and its actions. -/
private def registered : Ctx S := matchedRuleBody registerPsk [] 0 ⟨0⟩
private def registeredCert : Certificate S :=
  { nodes := [⟨⟨0⟩, registerPsk, [mv 0, mv 1, mv 2]⟩] }

-- the instance is the node's: the certificate takes it from the context
#guard (Certificate.withNodes {} registered).nodes.map (·.params) ==
  registeredCert.nodes.map (·.params)
-- the step alone is solved: its `Fr` premise is supplied by an inserted `fr`
#guard (failure registered {}).isNone
-- a premise that is none of its instance's
#guard failure (.premiseAt (.KU (mv 5)) ⟨0⟩ :: registered) {} matches some (.notOfStep _)
-- an instance with an action the context does not record: the step recorded loosely, its rule
-- and its facts without its actions, and its instance in the certificate
#guard failure (registered.expand.filter fun c => !(c matches .formula _)) registeredCert
  matches some (.unrecorded ..)

/-! ### Supplies -/

#guard failure [.factInState (.Out (mv 0)) ⟨0⟩] matches some (.unsupplied ..)

/-- Two `registerPsk` steps that take one fresh name. -/
private def twice : Ctx S := matchedRuleBody registerPsk [(⟨0⟩, mv 0)] 3 ⟨1⟩ ++ registered

#guard failure twice {} matches some (.freshTwice ..)

/-! ### Observed actions -/

#guard failure (.observed (.ProtoAction .Finish []) ⟨0⟩ :: registered) {} matches
  some (.foreignAction ..)
#guard failure [.observed (.ProtoAction .Finish []) ⟨0⟩] matches some (.actionWithoutStep ..)
#guard failure [.formula (.atom false (.action (.KU (mv 0)) ⟨0⟩)), .observed (.KU (mv 0)) ⟨0⟩]
  matches some (.negatedLogged ..)

/-! ### Attacker facts -/

-- a fresh name is no name of the attacker's own
#guard failure [.observed (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)] matches some (.unexplained ..)
#guard failure [.factInState (.KU (mv 0)) ⟨0⟩, isFreshC (mv 0)] (explained (.KU (mv 0)) none)
  matches some (.inexact ..)
-- an application of a constructor is a goal, as in Tamarin: a step of its construction rule, or a
-- `coerce` with a chain, solves it, whether or not its arguments are derived
#guard failure [.observed (.KU (hashP (mv 0))) ⟨0⟩] matches some (.unexplained ..)
#guard failure [.observed (.KU (hashP (mv 0))) ⟨0⟩, isFreshC (mv 0)] matches
  some (.unexplained ..)

/-! ### Formulas -/

#guard failure [.formula (.and .tt .tt)] matches some (.unopened _)
-- a universal with a match
#guard failure (.observed (.K (mv 0)) ⟨2⟩ :: knownUnsent) matches some (.uninstantiated _)
#guard failure [.formula (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))] matches
  some (.unrecordedGuard _)
#guard failure [.formula (.allT ⟨1⟩ (.atom false (.tLt ⟨1⟩ ⟨0⟩)))] matches some (.unguarded _)
-- a seeded lemma is exempt
#guard (firstFailure registry D [.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩))]
  [.formula (.allT ⟨1⟩ (.atom false (.action (.KU (mv 0)) ⟨1⟩)))] {}).isNone

/-! ### The criteria -/

#guard failure [.observed (.KU (pairP (mv 0) (mv 1))) ⟨0⟩] matches some (.unsplit _)
#guard failure [.factInState (.KD (constP "c")) ⟨0⟩]
  (explained (.KD (constP "c")) (some (.extract []))) matches some (.kdWithoutFreshName ..)
#guard failure [.observed (.KU (mv 0)) ⟨0⟩, .observed (.KU (mv 0)) ⟨1⟩] matches
  some (.unmerged _)
#guard failure [.factInState (.KD (mv 0)) ⟨0⟩] (explained (.KD (mv 0)) (some (.extract [])))
  matches some (.kdOfVariable ..)
-- without criteria, two loggings of one `KU` still fail: the construction derives it once
#guard firstFailure registry {} [] [.observed (.KU (mv 0)) ⟨0⟩, .observed (.KU (mv 0)) ⟨1⟩] {}
  matches some (.unmerged _)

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

#guard failure decrypted {} matches some (.unexplained ..)
-- the step alone: a `KD` of a variable that nothing constrains; the search's one move is the chain
-- to the step's `KD` premise, which no source abstracts
#guard orderOf decrypted matches some (.kdOfVariable ..)
#guard (acceptedMoves registry DefaultSources.sources D decrypted {}).map
  (Search.reductionTag ·.1) == ["solvePremise"]
-- with the variable's `KU` before the step: a move is pending, the logging of that `KU`
#guard orderOf knownBefore matches some (.unordered (.kuLog ..))

/-- The kinds of the moves the search takes from `ctx`, each the first it accepts and of one
case, until the leaf closes or it has none (at most `n`); and whether the leaf closes. -/
private def movesFrom : Nat → Ctx S → Memo S → List String × Bool
  | 0, ctx, _ => ([], leafCloses registry ctx)
  | n + 1, ctx, memo =>
      if leafCloses registry ctx then ([], true) else
      match acceptedMoves registry DefaultSources.sources D ctx memo with
      | (r, [c]) :: _ =>
          let rest := movesFrom n c (memo.update registry DefaultSources.sources ctx r)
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
  (explained (.KU (mv 0)) (some .lift)) matches some (.blocked _)

/-! ### Where the construction is laxer

The construction also builds a trace from some leaves the check rejects.  It inserts an `fr`
step for a built-in `Fresh` observed at a slot without a step, where the check wants the step:
Tamarin solves that action goal by the `Fresh` rule.  No leaf of the searches below is of this
kind. -/

private def freshObserved : Ctx S := [.observed (.Fresh (mv 0)) ⟨0⟩]

#guard failure freshObserved matches some (.actionWithoutStep ..)
#guard (buildFrom registry D freshObserved {}).toOption.map (·.length) == some 1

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

set_option maxRecDepth 8000

/-! `Tamalean/Test/Search/AttackExtraction.lean`: the attacker knows a name he never sends; an
initiator starts a run no responder commits to; nonce secrecy without its escape, whose search
has two solved leaves, the responder's and the initiator's; `executable`; and a nonce some
initiator generates. -/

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
error: 7 open leaves
  1. not solved (supplies: no step supplies Psk(?10, ?11, ~?6) at #25): builds no (Out(~6), needed at #3, is not in the state: no step of the leaf supplies it)
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. not solved (supplies: no step supplies Psk(?13, ?14, ~?6) at #35): builds no (Out(~6), needed at #3, is not in the state: no step of the leaf supplies it)
  4. not solved (supplies: no step supplies Psk(?10, ?11, ~?6) at #33): builds no (Out(senc(pair($2, h(~2)), ~6)), needed at #7, is not in the state: no step of the leaf supplies it)
  5. solved: builds yes, checks yes, non-redundant yes, realizes yes
  6. not solved (supplies: no step supplies Psk($?18, $?16, ~?6) at #41): builds no (Out(senc(pair($2, h(~2)), ~6)), needed at #7, is not in the state: no step of the leaf supplies it)
  7. not solved (supplies: no step supplies Psk($?18, $?16, ?15) at #41): builds no (Out(senc(pair($2, h(~2)), ~15)), needed at #7, is not in the state: no step of the leaf supplies it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  solved_table

/--
error: 5 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. not solved (supplies: no step supplies Psk(?11, ?12, ~?3) at #39): builds no (Out(senc(pair($2, h(~4)), ~3)), needed at #5, is not in the state: no step of the leaf supplies it)
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. not solved (supplies: no step supplies Psk($?13, $?11, ~?3) at #33): builds no (Out(senc(pair($2, h(~4)), ~3)), needed at #5, is not in the state: no step of the leaf supplies it)
  5. not solved (supplies: no step supplies Psk($?13, $?11, ?10) at #33): builds no (Out(senc(pair($2, h(~4)), ~10)), needed at #5, is not in the state: no step of the leaf supplies it)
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
  1. not solved (supplies: no step supplies St_I_1(?0, ?5, ?1, ?7, ~?2) at #0), out of fuel: builds
no (St_I_1(~0, ~5, ~1, ~7, ~2), needed at #0, is not in the state: no step of the leaf supplies it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so
although the check rejects them: 0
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
  1. not solved (supplies: no step supplies Setup_I(?0, ?1, ?2, ?3) at #6), out of fuel: builds no (KU(senc(pair($2, h(~4)), ~3)) at #5: KU(~4) is not explained: no source case of the leaf derives it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry
    (.neg (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩))) := by
  solved_table 3

end Tamalean.Test.Search.SolvedCheck.Minimal

/-! `Tamalean/Test/Search/LeafMoves.lean`: two producers for two consumers of one linear fact,
and the lemma on which the search chases an occurrence without a supplier once and ends at a
leaf that is not solved; the two orders of two unrelated steps; two instances of one rule at one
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
against `#i ≠ #j`.  With fuel 7 the search runs out before the second premise: the leaf is not
solved (supplies), and its next move is that premise's edge. -/

/--
error: certify: out of fuel: this path used up the fuel bound of 7 proof steps; the search's next move there: `chase St 2` — case-split the sources of St($?0) at #0
  raise it (`certify 14`) or continue by hand
  the leaf is not solved: supplies: no step supplies St($?0) at #0
attack extraction: no trace could be built from this leaf: St($A), needed at #1, is not in the state: no step of the leaf supplies it
path from the goal (11 steps):
  1. decompose (#0 ≠ #1 ∧ (∀?2. (∀#3. (¬Started(?2) @ #3 ∨ #3 = #2))))
  2. Used($?0) consumes St($?0) from the state → St($?0) at #0
  3. Started(~?1) consumes Fr(~?1) from the state
  4. `origin Used 1` — the step that emitted Used($?0) → Use at #0
  5. `origin Started` — the step that emitted Started(~?1) → Start at #2
  6. `origin Used 3` — the step that emitted Used($?0) → Use at #1
  7. `chase St 1` — case-split the sources of St($?0) → Start at #5
  8. instantiate (∀?2. (∀#3. (¬Started(?2) @ #3 ∨ #3 = #2))) with ?2 ↦ ~?1, #3 ↦ #5 → #2 = #5
  9. #5 and #2 are one step: St($?0) = St($?4) → $?0 = $?0
  10. #2 and #5 are one step: its nodes have one rule, and equal parameters
  11. the edges #6.0 → #5.0 and #4.0 → #2.0 are one edge: one provider for a premise, one consumer for a linear conclusion → #4 = #6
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
  certify 7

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
the fragment the check is designed for.  The frontend derives no sources for them, and each
registers its own. -/

namespace Tamalean.Test.Search.SolvedCheck.Xor

open Tamalean.Core Tamalean.Test.Attacker Tamalean.Examples.Xor

set_option maxRecDepth 8000

/-! The pair gap on the raw sources, which a model has when it registers none: no source case
solves the attacker's knowledge of the secret. -/

section Raw

local instance (priority := high) : DefaultSources XorPairGap.registry := ⟨[]⟩

/--
error: 8 open leaves
  1. not solved (equations and sorts: xor(pair(~?5, ~?6), ~?7) is no fresh name, and the leaf sorts it fresh): builds no (the step at #4 (fr): fr cannot fire: its parameter xor(~7, pair(~5, ~6)) is not a fresh name)
  2. not solved (equations and sorts: the equation pair(?8, ?9) = xor(pair(~?5, ~?6), ~?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(pair(~?5, ~?6), ~?7)): builds no (the step at #17 (kd_fst): KD(pair(~8, ~9)) is not explained: no source case of the leaf derives it)
  3. not solved (equations and sorts: the equation pair(?8, ?9) = xor(pair(~?5, ~?6), ~?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(pair(~?5, ~?6), ~?7)): builds no (the step at #17 (kd_snd): KD(pair(~8, ~9)) is not explained: no source case of the leaf derives it)
  4. not solved (equations and sorts: xor(xor(pair(~?5, ~?6), ~?7), ?9) is no fresh name, and the leaf sorts it fresh): builds no (the step at #4 (fr): fr cannot fire: its parameter xor(xor(~7, ~9), pair(~5, ~6)) is not a fresh name)
  5. not solved (equations and sorts: the equation pair(?10, ?11) = xor(xor(pair(~?5, ~?6), ~?7), ?9) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(pair(~?5, ~?6), ~?7), ?9)): builds no (the step at #21 (kd_fst): KD(pair(~10, ~11)) is not explained: no source case of the leaf derives it)
  6. not solved (equations and sorts: the equation pair(?10, ?11) = xor(xor(pair(~?5, ~?6), ~?7), ?9) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(pair(~?5, ~?6), ~?7), ?9)): builds no (the step at #21 (kd_snd): KD(pair(~10, ~11)) is not explained: no source case of the leaf derives it)
  7. not solved (equations and sorts: xor(xor(xor(pair(~?5, ~?6), ~?7), ?9), ?11) is no fresh name, and the leaf sorts it fresh): builds no (the step at #4 (fr): fr cannot fire: its parameter xor(xor(xor(~7, ~9), ~11), pair(~5, ~6)) is not a fresh name)
  8. not solved (equations and sorts: the equation pair(?12, ?13) = xor(xor(xor(pair(~?5, ~?6), ~?7), ?9), ?11) does not hold once the leaf's definitions are substituted: pair(?12, ?13) ≠ xor(xor(xor(pair(~?5, ~?6), ~?7), ?9), ?11)): builds no (the step at #25 (kd_fst): KD(pair(~12, ~13)) is not explained: no source case of the leaf derives it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  solved_table

end Raw

/-! The pair gap with the sources its model registers (`Tamalean/Test/Attacker/XorGap.lean`),
whose cases record derivations through xor: `certify` finds the attack there.  The rule has
three `Fr` premises and two outputs, so two steps of it that the search identifies are merged
parameter by parameter (`Reduction.nodeEq`), where a merge fact by fact would keep two
instances.  The search leaves 55 leaves open, so the table is the summary of the sweep at the
default fuel: one leaf is solved, the one with the attack. -/

/--
error:   fuel 26: 55 open, 1 solved, 1 with a trace, 0 of them rejected
in all: 55 open leaves, 1 solved, 1 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
set_option maxHeartbeats 2000000 in
example : XorPairGap.secret_s := by
  unfold XorPairGap.secret_s
  solved_sweep 26 26

/-! LAK06, whose source refines the attacker's knowledge of an honest fresh name only: nothing
explains his knowledge of a hash. -/

/--
error: 8 open leaves
  1. not solved (equations and sorts: the equation xor(~?4, ?7) = h(xor(xor(~?2, ?3), ~?1)) does not hold once the leaf's definitions are substituted: xor(~?4, ?7) ≠ h(xor(xor(~?2, ?3), ~?1))): builds no (the step at #16 (coerce): KD(h(xor(xor(~1, ~2), ~3))) is not explained: no source case of the leaf derives it)
  2. not solved (equations and sorts: the equation pair(?8, ?9) = xor(~?4, ?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(~?4, ?7)): builds no (the step at #26 (kd_fst): KD(pair(~8, ~9)) is not explained: no source case of the leaf derives it)
  3. not solved (equations and sorts: the equation pair(?8, ?9) = xor(~?4, ?7) does not hold once the leaf's definitions are substituted: pair(?8, ?9) ≠ xor(~?4, ?7)): builds no (the step at #26 (kd_snd): KD(pair(~8, ~9)) is not explained: no source case of the leaf derives it)
  4. not solved (equations and sorts: the equation xor(xor(~?4, ?7), ?9) = h(xor(xor(~?2, ?3), ~?1)) does not hold once the leaf's definitions are substituted: xor(xor(~?4, ?7), ?9) ≠ h(xor(xor(~?2, ?3), ~?1))): builds no (the step at #16 (coerce): KD(h(xor(xor(~1, ~2), ~3))) is not explained: no source case of the leaf derives it)
  5. not solved (equations and sorts: the equation pair(?10, ?11) = xor(xor(~?4, ?7), ?9) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(~?4, ?7), ?9)): builds no (the step at #30 (kd_fst): KD(pair(~10, ~11)) is not explained: no source case of the leaf derives it)
  6. not solved (equations and sorts: the equation pair(?10, ?11) = xor(xor(~?4, ?7), ?9) does not hold once the leaf's definitions are substituted: pair(?10, ?11) ≠ xor(xor(~?4, ?7), ?9)): builds no (the step at #30 (kd_snd): KD(pair(~10, ~11)) is not explained: no source case of the leaf derives it)
  7. not solved (attacker facts: the chain from conclusion 0 at #30 to premise 0 at #16 is open: it has not ended, it was not unfolded, and it starts at no message variable): builds no (the step at #16 (coerce): KD(h(xor(xor(~1, ~2), ~3))) is not explained: no source case of the leaf derives it)
  8. not solved (equations and sorts: the equation xor(~?6, ?9) = h(xor(xor(~?2, ?3), ~?1)) does not hold once the leaf's definitions are substituted: xor(~?6, ?9) ≠ h(xor(xor(~?2, ?3), ~?1))): builds no (the step at #16 (coerce): KD(h(xor(xor(~1, ~2), ~3))) is not explained: no source case of the leaf derives it)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  solved_table

end Tamalean.Test.Search.SolvedCheck.Xor

/-! `Tamalean/Test/Spthy/MinimalSpthy.lean`: the model read from `minimal.spthy`, on the raw
sources alone, where the search proves the lemma: it solves the attacker's knowledge by the rules
and by chains. -/

namespace Tamalean.Test.Search.SolvedCheck.Raw

open Tamalean.Core Tamalean.Test.Spthy

set_option maxRecDepth 8000

local instance (priority := high) : Tamalean.Core.DefaultSources MinimalExample.registry := ⟨[]⟩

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
either.  Their sources are the exposure analysis's, whose cases record no derivation, so a leaf
that uses one builds no trace.  No leaf is solved, also on the searches cut short: at every
fuel the one open leaf is rejected. -/

namespace Tamalean.Test.Search.SolvedCheck.Multiset

open Tamalean.Core

set_option maxRecDepth 8000

/-! `secret_s` of the union gap, which Tamarin falsifies: the search identifies the two steps of
`R` that take the name, and with them the `fr` steps that generate it (one provider for one
premise).  The leaf is not solved: the attacker's `KU(~s)` is solved there only by a source case
that records no derivation. -/

/--
error: 1 open leaf
  1. not solved (attacker facts: KU(~?0) at #2 was solved by the source case "R outputs it", which records no derivation): builds no (KU(~0) at #3: unverifiable: KU(~0) at #2 was solved by the source case "R outputs it", which records no derivation)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s := by
  unfold Tamalean.Test.Attacker.UnionGap.Lemmas.secret_s
  solved_table

/--
error:   fuel 0 to 26: 1 open, 0 solved, 0 with a trace, 0 of them rejected
in all: 27 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
set_option maxHeartbeats 2000000 in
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

/-! `secret_s` of the multiset secrecy model, which Tamarin verifies: the attacker's `KU(~s)` is
solved only by an exposure case without a derivation.  And the model's `key_secret`, which
`certify` proves: no leaf of a search cut short is solved. -/

/--
error: 1 open leaf
  1. not solved (attacker facts: KU(~?0) at #2 was solved by the source case "Send outputs it", which records no derivation): builds no (KU(~0) at #3: unverifiable: KU(~0) at #2 was solved by the source case "Send outputs it", which records no derivation)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Tamalean.Test.Sources.MultisetSecrecy.Lemmas.secret_s := by
  unfold Tamalean.Test.Sources.MultisetSecrecy.Lemmas.secret_s
  solved_table

/--
error:   fuel 0 to 5: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6 to 26: the search finds a plan
in all: 6 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
set_option maxHeartbeats 2000000 in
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
search first completes one, and every solved leaf has a trace.  A leaf with a trace may be one
the check rejects: at fuel 12 to 14 of nonce secrecy without its escape, a leaf whose attacker
knows a hash of a name he derives, which the construction builds by the hash's construction rule
and which the check, as Tamarin, takes for a goal that no step of the leaf solves. -/

namespace Tamalean.Test.Search.SolvedCheck.Sweep

open Tamalean.Core Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties Tamalean.Test.Reuse.Lemmas

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/--
error:   fuel 0 to 4: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 5 to 8: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 9 to 10: 4 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 11 to 12: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 13 to 14: 3 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 15 to 16: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 17: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 18 to 26: the search finds a plan
in all: 36 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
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
  fuel 3 to 6: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 7 to 8: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 9: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 10 to 26: the search finds a plan
in all: 13 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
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
error:   fuel 0 to 3: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 4 to 7: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 8 to 10: 4 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 11: 4 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 12: 6 open, 1 solved, 2 with a trace, 1 of them rejected
  fuel 13 to 14: 5 open, 1 solved, 2 with a trace, 1 of them rejected
  fuel 15 to 16: 7 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 17 to 18: 6 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 19 to 26: 7 open, 2 solved, 2 with a trace, 0 of them rejected
in all: 126 open leaves, 28 solved, 31 with a trace, 3 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : tamarinProperty All A B s #i. Secret(A, B, s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  solved_sweep 0 26

/--
error:   fuel 0 to 5: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 6 to 10: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 11: 4 open, 1 solved, 1 with a trace, 0 of them rejected
  fuel 12 to 13: 5 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 14: 4 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 15 to 16: 5 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 17: 6 open, 2 solved, 2 with a trace, 0 of them rejected
  fuel 18 to 26: 5 open, 2 solved, 2 with a trace, 0 of them rejected
in all: 95 open leaves, 31 solved, 31 with a trace, 0 of them rejected by the check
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

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-! The first component of the pair is not secret: the key leaks, and the attacker decrypts and
projects.  Nor is the hash of the second, which he builds from it. -/

/--
error: 2 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. not solved (supplies: the step at #13 takes the fresh name ~?0 twice): builds no (the step at #13 (Send): Send cannot fire: it consumes Fr(~0) 2 times, and the state has it 1 times)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(m) @ #j) := by
  solved_table

/--
error:   fuel 0 to 8: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 9: 3 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 10 to 11: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 12 to 26: 2 open, 1 solved, 1 with a trace, 0 of them rejected
in all: 46 open leaves, 15 solved, 15 with a trace, 0 of them rejected by the check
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
error:   fuel 0 to 8: 1 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 9: 3 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 10 to 11: 2 open, 0 solved, 0 with a trace, 0 of them rejected
  fuel 12 to 26: the search finds a plan
in all: 16 open leaves, 0 solved, 0 with a trace, 0 of them rejected by the check
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i
    ==> not (Ex #j. K(m) @ #j) | (Ex k #r. Leaked(k) @ #r) := by
  solved_sweep 0 26

/-! **A leaf the search is stuck at.**  The pair of the two names, swapped, is not secret
either, and the search does not find that attack: it needs the attacker's knowledge of three
fresh names, and the search chases a fact of one shape twice on a path (`chaseBound`).  Its
other leaf takes the second name of one `Send` for the first name of another, which identifies
the two steps and then the two names: one `Send` that takes one fresh name twice.  No trace has
such a step, and no closer of the checker sees it.  The check does: the leaf is not solved, the
search has no move for it, and the report of `certify` says that it is stuck there, and why. -/

/--
error: 2 open leaves
  1. not solved (attacker facts: nothing explains KU(~?1), needed at #12: no step of the leaf concludes it, and no source case solved it): builds no (KU(~1) at #4: KU(~1) is not explained: no source case of the leaf derives it)
  2. not solved (supplies: the step at #18 takes the fresh name ~?0 twice): builds no (the step at #18 (Send): Send cannot fire: it consumes Fr(~0) 2 times, and the state has it 1 times)
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(⟨n, m⟩) @ #j) := by
  solved_table

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (supplies: the step at #18 takes the fresh name ~?0 twice)
  a known gap: no closer sees one `Fr` fact consumed at two premises of one step
attack extraction: no trace could be built from this leaf: the step at #18 (Send): Send cannot fire: it consumes Fr(~0) 2 times, and the state has it 1 times (and none of the other 1 open leaf gives one)
path from the goal (21 steps):
  1. open the witness of (∃#1. K(pair(~?0, ~?0)) @ #1) → K(pair(~?0, ~?0)) @ #2
  2. K(pair(~?0, ~?0)) consumes KU(pair(~?0, ~?0)) from the state → KU(pair(~?0, ~?0)) at #2
  3. KU(pair(~?0, ~?0)) at #2 was logged earlier
  4. split KU(pair(~?0, ~?0)) at #3 into its components' KU, earlier
  5. Sent(~?0, ~?0) consumes Fr(~?0) from the state
  6. Sent(~?0, ~?0) consumes Fr(~?0) from the state
  7. `origin K` — the step that emitted K(pair(~?0, ~?0)) → isend at #2
  8. KU(pair(~?0, ~?0)) logged at #3 and #6: one step, #3 = #6 → #3 = #6
  9. `origin Sent` — the step that emitted Sent(~?0, ~?0) → Send at #0
  10. KU(~?0) logged at #4 is known after it → KU(~?0) at #12
  11. KU(~?0) logged at #5 is known after it → KU(~?0) at #14
  12. `chase KU 1` — case-split the sources of KU(~?0) → case 2 of 3: Out(senc(pair(~?0, ~?0), ~?2)) at #16, KU(~?2) at #17
  13. `chase Out` — case-split the sources of Out(senc(pair(~?0, ~?0), ~?2)) → case 1 of 2: Send at #18
  14. `collide 0` — the two consumers of Fr(~?0) coincide
  15. #18 and #0 are one step: Out(senc(pair(~?4, ~?0), ~?2)) = Out(senc(pair(~?0, ~?1), ~?2)) → senc(pair(~?0, ~?0), ~?2) = senc(pair(~?0, ~?0), ~?2)
  16. the edges #21.0 → #18.1 and #9.0 → #0.1 are one edge: one provider for a premise, one consumer for a linear conclusion → #9 = #21
  17. the edges #23.0 → #18.2 and #11.0 → #0.2 are one edge: one provider for a premise, one consumer for a linear conclusion → #11 = #23
  18. KU(~?0) logged at #4 and #5: one step, #4 = #5 → #4 = #5
  19. `chase Key 1` — case-split the sources of Key(~?2) → Key at #24
  20. `chase KU 1` — case-split the sources of KU(~?2) → Out(~?2) at #26
  21. `chase Out 1` — case-split the sources of Out(~?2) → Leak at #27
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4 = #5  KU(~?0)
    ⤷ before #14  [KU(~?0) ?]
    ⤷ before #12  [KU(~?0)]
    ⤷ before #3
■ #9 = #21  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?]
■ #11 = #23  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?]
■ #25  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #24  [Fr(~?2)]
■ #27  Leak
    consumes: Key(~?2)
    actions:  Leaked(~?2)
    ⤷ before #26  [Out(~?2)]
■ #3 = #6  KU(pair(~?0, ~?0))
    ⤷ before #2  [KU(pair(~?0, ~?0))]
■ #12  ?
    in state: KU(~?0)
■ #24  Key
    consumes: Fr(~?2)
    actions:  Key(~?2)
    ⤷ before #0  [Key(~?2)]
■ #26  ?
    in state: Out(~?2)
    ⤷ before #17  [KU(~?2)]
■ #0 = #18  Send
    consumes: Key(~?2), Fr(~?0)
    actions:  Sent(~?0, ~?0)
    ⤷ before #16  [Out(senc(pair(~?0, ~?0), ~?2))]
■ #2  isend
    consumes: KU(pair(~?0, ~?0))
    actions:  K(pair(~?0, ~?0))
■ #17  ?
    in state: KU(~?2)
    ⤷ before #14  [KU(~?0) ?]
■ #16  ?
    in state: Out(senc(pair(~?0, ~?0), ~?2))
    ⤷ before #14  [KU(~?0) ?]
■ #14  ?
    in state: KU(~?0)
constraints: (∀#15. (#5 ≮ #15 ∨ #15 ≮ #14)); (∀#13. (#4 ≮ #13 ∨ #13 ≮ #12)); (∃#1. K(pair(~?0, ~?0)) @ #1)
1 other open leaf, in the search's order:
  - the chase bound withholds KU(~?1) at #12: facts of its shape were chased 2 times on this path already (chaseBound = 2)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : tamarinProperty All m n #i. Sent(m, n) @ #i ==> not (Ex #j. K(⟨n, m⟩) @ #j) := by
  certify

end Tamalean.Test.Search.SolvedCheck.Vault

/-! ## Two instances of one rule at one step

A rule with two premises of one shape.  The negated lemma has `Act(n)` at two time points and
their equality: two instances of `R` at one step.  A context records that a fact is a premise of
a step, not which one, so a merge fact by fact (`instanceEq`) would equate neither `In` of one
instance with an `In` of the other (the rule has two patterns either can be an instance of).
The steps are nodes, which the search merges parameter by parameter (`nodeEq`), as Tamarin
unifies them position by position.  The leaf is solved, and `certify` prints the attack. -/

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
