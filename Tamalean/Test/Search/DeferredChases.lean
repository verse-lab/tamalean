import Tamalean.Core
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Chases past the chase bound and the last-resort bound

The search chases facts of one shape `chaseBound` times on a path, and facts whose schema is a
last resort `lastResortBound` times, before it defers the rest (`Search.PremiseGate.deferred`):
it takes a deferred chase only where it accepts no other move, the last tier of
`Search.acceptedMoves` (`Search.deferredMoves`), and the chase costs fuel.  So a search that
succeeds without such chases takes the steps it took before, and one that needs them takes them,
until its fuel runs out.  Two models with no equational builtin, whose lemmas hold, and that
`certify` proves at its default fuel; before the bounds deferred, they withheld the chase, and
the search ended there:

* **`KeyChain`**: three symmetric keys, each encrypting the next, the last never sent.  That the
  secret stays secret needs the attacker's knowledge of three fresh names on one path, the
  secret's and two keys' (`KU(~s)`, `KU(~k1)`, `KU(~k2)`): the third is past `chaseBound`;
* **`TwoHashes`**: a rule that takes the hashes of two names, one the attacker learns and one it
  never does.  That the rule never fires needs two chases through the last-resort schema of a
  hash, `KU(h(~a))`, which the attacker builds, and `KU(h(~b))`: the second is past
  `lastResortBound`.
-/

namespace Tamalean.Test.Search.DeferredChases

open Tamalean.Core Tamalean.Core.Frontend

tamarin_theory KeyChain

builtins: symmetric-encryption

rule K2:
  [ Fr(~k2) ] --> [ !Key2(~k2) ]

rule K1:
  [ Fr(~k1), !Key2(k2) ] --> [ !Key1(~k1), Out(senc(~k1, k2)) ]

rule S:
  [ Fr(~s), !Key1(k1) ] --[ Secret(~s) ]-> [ Out(senc(~s, k1)) ]

end

tamarin_theory TwoHashes

builtins: hashing

rule GenA:
  [ Fr(~a) ] --> [ !A(~a), Out(~a) ]

rule GenB:
  [ Fr(~b) ] --> [ !B(~b) ]

rule Rel:
  [ !A(a), !B(b), In(h(a)), In(h(b)) ] --[ Rel(a) ]-> [ ]

rule Z:
  [ Fr(~z) ] --[ Zed(~z) ]-> [ ]

end

set_option tamalean.certifyStats true in
/--
info: certify: plan of 24 nodes, 7 leaves, all closed in Lean's context, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: freshUnique 7, solveAction 5, substitute 4, openExistsAction 1; 4 substitute steps right after a source case or table entry; 20 nodes below a fresh name's source, 2 of them below a freshUnique at its case
-/
#guard_msgs in
open KeyChain in
/-- **The secret of `KeyChain` stays secret**: the search chases `KU` of a fresh name a third
time on a path, past `chaseBound`. -/
theorem keyChain_secret :
    tamarinProperty All s #i. Secret(s) @ #i ==> not (Ex #j. K(s) @ #j) := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 14 nodes, 3 leaves, all closed in Lean's context, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 5, freshUnique 3, solvePremise 2, substitute 1; 1 substitute steps right after a source case or table entry; 9 nodes below a fresh name's source, 2 of them below a freshUnique at its case
-/
#guard_msgs in
open TwoHashes in
/-- **`Rel` never fires**: the search chases a second hash through its last-resort schema, past
`lastResortBound`. -/
theorem twoHashes_rel : tamarinProperty All a #i. Rel(a) @ #i ==> Ex #j. Zed(a) @ #j := by
  certify

end Tamalean.Test.Search.DeferredChases
