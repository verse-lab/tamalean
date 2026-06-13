import TamaleanCore.Match
import TamaleanMinimalExample.Registry

/-!
# MinimalPSK: matcher and source-enumeration tests

The query carries the property's variables `I, R, n` as query metas `?10, ?11,
?12` (a range disjoint from the rules' parameters), exactly as the proof's
backward search sees them.
-/

namespace TamaleanMinimalExample.SearchTests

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

end TamaleanMinimalExample.SearchTests
