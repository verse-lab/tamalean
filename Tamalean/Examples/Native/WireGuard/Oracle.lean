/-
Third-party content: this file ports a Tamarin oracle, a Python script, to Lean.
Origin: wireguard/model/wireguard.oracle of
https://github.com/viperproject/protocol-verification-refinement at commit
99938516dfd3612fbb6ec25d43ea88d06822453e (the file last changed in commit 9e637bd), the
artifact of Arquint et al., "Sound Verification of Security Protocols: From Design to
Interoperable Implementations", IEEE S&P 2023.
Copyright: the source names no copyright holder.
Licence: Mozilla Public License 2.0, the licence of the source.
Changed for Tamalean (2026-11-27): ported to Lean.
SPDX-License-Identifier: MPL-2.0
-/
module

public import Tamalean.Examples.Native.WireGuard.Model
meta import Tamalean.Examples.Native.WireGuard.Model

/-!
# WireGuard's oracle

The model's authors run Tamarin with the model's oracle, `wireguard.oracle` in the model's
directory upstream (`--heuristic=O --oraclename=wireguard.oracle`).  Tamarin hands the oracle the
lemma's name and its open goals, as it prints them, numbered in the order of its smart ranking
`s`; the oracle returns the numbers of the goals it ranks, and Tamarin solves those first, in that
order, then the others in the smart order (`OracleSmartRanking`, `oracleRanking`,
`Theory/Constraint/Solver/ProofMethod.hs:487` and `:601-631`).  This file ports the oracle:
`oracleLines` is the script, its lines read as goal patterns (`GoalOracle.ofLines`), and
`oracle` is Tamarin's `O` with it
(`Heuristic.tamarinSmart registry (oracle := some (GoalOracle.ofLines "sources" oracleLines))`),
which ranks every proof of the example (`Sources.lean`, `Lemmas.lean`), as Tamarin's run of the
model does.

**The script.**  For the lemma `sources` it gives each goal the priority of the first of these
regular expressions that matches the goal's text, and returns the goals by priority, the larger
first, each priority's goals in the order it reads them; for every other lemma it returns nothing,
so that Tamarin ranks those lemmas' goals by `s` alone.  Each expression is read here as the goals
whose text it matches, which a census of Tamarin's 869 calls of the oracle in its proof of
`sources` confirms (Tamarin 1.12.0, the calls Tamarin logs; the count is of goals over all calls):

| Priority | Expression | The goals it matches in Tamarin | The goals here |
|---|---|---|---|
| 95 | `.*last.*` | the disjunctions of the instances of the induction hypothesis, which print `last(#t)` and `¬(last(#t))` (801) | the split of a disjunction with an ordering on the last position: `¬(#t < L)`, Tamarin's `last(#t)`, or `#t < L`, its `¬last(#t)` (`mentionsLast`) |
| 90 | `.*KU. format4.*` | `!KU( format4(…) ) @ #k` (86) | a move on the `KU` goal of a `format4(…)` term (`SmartGoal.ku`), which includes the `In` premise of a step, as Tamarin turns it into that goal at once |
| 85 | `.*SendSIDR.*`, `.*SendSIDI.*` | the step case's disjunction of the five conjuncts (1) | an action goal `SendSIDR(…)` or `SendSIDI(…)`, and the split of a disjunction with such an action |
| 80 | `.*Init_3.*`, `.*Resp_3.*` | the premises `St_Init_3( … ) ▶ #i` and `St_Resp_3( … ) ▶ #i` (226 each) | a premise goal of a fact whose name has `Init_3` or `Resp_3` |

**Where the reading is not the same.**  The line at 85 ranks no goal of either tool's proof:
`certify by_induction` splits the lemma's five conjuncts into five step cases before it searches,
and the action goals `SendSIDR(…)` and `SendSIDI(…)` are no goals in Tamarin, whose simplifier
solves an action only one rule has (`solveUniqueActions`,
`Theory/Constraint/Solver/Simplify.hs:280-301`); here their moves are among those that come
before every goal Tamarin ranks.  Tamarin splits a disjunction into all of its cases in one step;
the search splits off one disjunct at a time, and what is left of an instance of the hypothesis
still has an ordering on the last position, so it keeps the priority 95.  The rest is the
difference of the two constraint systems, as for `tamarinSmart` (`TamarinRanking.lean`).

A ranking is guidance for the search only: it orders the moves the search takes at a leaf, and
cannot add or drop one.  Which plans the kernel accepts does not depend on it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.WireGuard

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.TamarinRanking

/-- **`wireguard.oracle`'s lines**: for the lemma `sources`, a goal gets the priority of the first
of the script's expressions that matches it, read as the table of the module's documentation
says (`GoalOracle.ofLines`); for every other lemma none. -/
def oracleLines : List (GoalPattern × Nat) :=
  [(.lastOrdering, 95),             -- `.*last.*`
   (.kuOf "format4", 90),           -- `.*KU. format4.*`
   (.action "SendSIDR", 85),        -- `.*SendSIDR.*`
   (.action "SendSIDI", 85),        -- `.*SendSIDI.*`
   (.premiseWith "Init_3", 80),     -- `.*Init_3.*`
   (.premiseWith "Resp_3", 80)]     -- `.*Resp_3.*`

/-- **WireGuard's oracle**, Tamarin's `O` with `wireguard.oracle`: the goals the oracle ranks
first, by its priority, the others in the order of Tamarin's smart ranking.  The oracle is
applied here, where the heuristic is built, so that it stays the engine's compiled function: a
definition of the oracle as a function would be one of this file, which no library precompiles. -/
def oracle : Heuristic protocolSig :=
  (Heuristic.tamarinSmart registry
    (oracle := some (GoalOracle.ofLines "sources" oracleLines))).withName "WireGuard's oracle"

end Tamalean.Examples.Native.WireGuard
