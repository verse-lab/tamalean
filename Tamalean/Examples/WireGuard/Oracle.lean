module

public import Tamalean.Examples.WireGuard.Model
meta import Tamalean.Examples.WireGuard.Model

/-!
# WireGuard's oracle

The model's authors run Tamarin with the model's oracle, `wireguard.oracle` in the model's
directory upstream (`--heuristic=O --oraclename=wireguard.oracle`).  Tamarin hands the oracle the
lemma's name and its open goals, as it prints them, numbered in the order of its smart ranking
`s`; the oracle returns the numbers of the goals it ranks, and Tamarin solves those first, in that
order, then the others in the smart order (`OracleSmartRanking`, `oracleRanking`,
`Theory/Constraint/Solver/ProofMethod.hs:487` and `:601-631`).  This file ports the oracle:
`oraclePriority` is the script, and `oracle` is Tamarin's `O` with it
(`Heuristic.tamarinSmart registry (oracle := some oraclePriority)`), which ranks every proof of
the example (`Sources.lean`, `Lemmas.lean`), as Tamarin's run of the model does.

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

namespace Tamalean.Examples.WireGuard

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.TamarinRanking

/-- **An ordering of `φ` ends at a last position of `ctx`**: `#t < L` or `¬(#t < L)`, with
`last L` in `ctx`; the induction hypothesis writes Tamarin's `¬last(#t)` and `last(#t)` so
(`Induction.relativize`). -/
def mentionsLast {Sig : GProtocolSignature} (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .atom _ (.tLt _ j) => (lastSlots ctx).contains j
  | .and a b | .or a b => mentionsLast ctx a || mentionsLast ctx b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => mentionsLast ctx a
  | _ => false

/-- **`φ` has an action named `name`.** -/
def mentionsAction {Sig : GProtocolSignature} (name : String) : NNFFormula Sig → Bool
  | .atom _ (.action (.ProtoAction a _) _) => Sig.actionName a == name
  | .and a b | .or a b => mentionsAction name a || mentionsAction name b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => mentionsAction name a
  | _ => false

/-- **`wireguard.oracle`**: for the lemma `sources`, the priority of the goal `g` at the leaf
`info`, by the first of the script's expressions that matches it, read as the table of the
module's documentation says; for every other lemma none. -/
def oraclePriority : GoalOracle protocolSig := fun info g =>
  let c := g.candidate
  -- the disjunction the move splits, if it splits one
  let disjunction? : Option (NNFFormula protocolSig) := match c.move with
    | .decomposeFormula φ@(.or _ _) => some φ
    | _ => none
  -- `.*last.*`
  let last := disjunction?.any (mentionsLast info.ctx)
  -- `.*KU. format4.*`
  let kuFormat4 := match g.ku with
    | some (.func f _) => protocolSig.funName f == "format4"
    | _ => false
  -- `.*SendSIDR.*` and `.*SendSIDI.*`
  let action := fun (name : String) => match c.view with
    | .action a _ => a == name
    | _ => disjunction?.any (mentionsAction name)
  -- `.*Init_3.*` and `.*Resp_3.*`
  let premise := fun (part : String) => match c.view with
    | .premise f .. => f.contains part
    | _ => false
  if info.lemma != "sources" then none
  else if last then some 95
  else if kuFormat4 then some 90
  else if action "SendSIDR" then some 85
  else if action "SendSIDI" then some 85
  else if premise "Init_3" then some 80
  else if premise "Resp_3" then some 80
  else none

/-- **WireGuard's oracle**, Tamarin's `O` with `wireguard.oracle`: the goals the oracle ranks
first, by its priority, the others in the order of Tamarin's smart ranking. -/
def oracle : Heuristic protocolSig :=
  { Heuristic.tamarinSmart registry (oracle := some oraclePriority) with
    name := "WireGuard's oracle" }

end Tamalean.Examples.WireGuard
