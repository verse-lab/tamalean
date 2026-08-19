import TamaleanCore.Match
import TamaleanCore.BackwardSearch
import TamaleanMinimalExample.Registry
import TamaleanCore.RefutationSearch

/-!
# MinimalPSK: matcher and source-enumeration tests

The query carries the property's variables `I, R, n` as query metas `?10, ?11,
?12` (a range disjoint from the rules' parameters), exactly as the proof's
backward search sees them.
-/

namespace TamaleanMinimalExample.BackwardSearchTests

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

/-- Property variables as query metas. -/
def qI : TermPattern := mv 10
def qR : TermPattern := mv 11
def qN : TermPattern := mv 12

/-- The observed action `Running("R", "I", ⟨⟨I,R⟩,n⟩)`. -/
def runningQuery : GActionPattern protocolSig :=
  .ProtoAction .running [constP "R", constP "I", pairP (pairP qI qR) qN]

/-- The freshness query `Fr(n)`. -/
def frQuery : GFactPattern protocolSig := .Fr qN

-- Matching i1Send's action against the query binds I↦?10, R↦?11, n↦?12
example : (i1SendRule.actions.filterMap fun ap => matchActionPat ap runningQuery []) =
    [[(⟨4⟩, qN), (⟨2⟩, qR), (⟨0⟩, qI)]] := by rfl

-- The action sources of the running query: exactly i1Send
example : (registry.actionSources runningQuery).map (·.rule.name) = ["i1Send"] := by rfl

-- … and its subgoals are `Setup_I(I, ?1, R, ?3)` and `Fr(n)` —
-- I, R, n projected from the query; sid (?1), psk (?3) left undetermined.
example : (registry.actionSources runningQuery).map (·.subgoals) =
    [[.ProtoFact .setupI [qI, mv 1, qR, mv 3], .Fr qN]] := by rfl

-- b2Send also emits a Running, but with the roles swapped ("I","R") — no match
example : (registry.actionSources
    (.ProtoAction .running [constP "I", constP "R", pairP (pairP qI qR) qN])).map
      (·.rule.name) = ["b2Send"] := by rfl

-- The fact sources of `Fr(n)`: only the attacker's `fr`, binding ?0 ↦ n
example : (registry.factSources frQuery).map (fun s => (s.rule.name, s.bindings)) =
    [("fr", [(⟨0⟩, qN)])] := by rfl

-- … and `fr` has no premises, so the branch closes
example : (registry.factSources frQuery).map (·.subgoals) = [[]] := by rfl


-- ============================================================================
-- The full backward search
-- ============================================================================

/-- The consequent action `Fresh(n)`. -/
def freshConsequent : GActionPattern protocolSig := .Fresh qN

-- The search derives the `running_implies_fresh` certificate from the
-- registry: trace `Running` to `i1Send`, chase its `Fr(n)` premise to `fr`,
-- which emits `Fresh(n)`.
#guard (registry.backwardSearch runningQuery freshConsequent).isSome

-- The certificate's shape: `i1Send` then `fr`.
#guard ((registry.backwardSearch runningQuery freshConsequent).map Certificate.ruleNames)
  = some ["i1Send", "fr"]

-- Show the certificate
#eval (registry.backwardSearch runningQuery freshConsequent).map Certificate.render

-- A consequent the protocol cannot establish from `Running` fails the search
-- (no backward chain from `Running` reaches a `Secret` action)
#guard (registry.backwardSearch runningQuery (.ProtoAction .secret [qI, qR, qN])).isNone

/-! ## Solved premises are judged **per occurrence**

A `producer` chase pins the producing rule with an edge into the consuming
slot, so that occurrence is *solved* (Tamarin's premise with an incoming edge)
and the applicable-steps list stops offering it.  The judgement is per
**occurrence**, never per fact: a second protocol session contributes facts of
the same shape at its own slots, and solving one session's premise must not
mark the other's solved.  (The listing hides a chase only when *every*
occurrence is solved; the search itself is not gated — `ltIdx` edges have other
sources, so a false "solved" reading must never cost the prover a move.) -/

section SolvedPremises
open TamaleanCore.Refutation TamaleanCore.Refutation.Checker

private def frOf (slot : Nat) : Constraint protocolSig := .factInState (.Fr (mv 4)) ⟨slot⟩
private def producerInto (p c : Nat) : List (Constraint protocolSig) :=
  [.ruleAt (AttackerRules.fr protocolSig) ⟨p⟩, .formula (.atom true (.tLt ⟨p⟩ ⟨c⟩))]

/-- Two sessions' `Fr(?4)` premises, at slots 0 and 1. -/
private def twoSessions : Ctx protocolSig := [frOf 0, frOf 1]

private def solvedAt (ctx : Ctx protocolSig) (slot : Nat) : Bool :=
  Search.hasProducerAt ctx (.Fr (mv 4)) ⟨slot⟩

-- both open
#guard !solvedAt twoSessions 0 && !solvedAt twoSessions 1
-- session 1 solved; session 2 (same fact shape, other slot) is still open
#guard solvedAt (twoSessions ++ producerInto 2 0) 0
#guard !solvedAt (twoSessions ++ producerInto 2 0) 1
-- symmetric
#guard solvedAt (twoSessions ++ producerInto 2 1) 1
#guard !solvedAt (twoSessions ++ producerInto 2 1) 0
-- both solved
#guard solvedAt (twoSessions ++ producerInto 2 0 ++ producerInto 3 1) 0
#guard solvedAt (twoSessions ++ producerInto 2 0 ++ producerInto 3 1) 1
-- the search is never gated by this: every occurrence still yields its move
#guard (Search.producerMoves registry [] (twoSessions ++ producerInto 2 0) {}).length = 1

end SolvedPremises

end TamaleanMinimalExample.BackwardSearchTests
