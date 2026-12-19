module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Chases past the chase bound

The search chases facts of one shape `chaseBound` times on a path before it defers the rest
(`Search.PremiseGate.deferred`): it takes a deferred chase only where it accepts no other move,
a later tier of the goal moves (`Search.goalTiers`), and the chase costs fuel.  So
a search that succeeds without such chases takes the steps it took before, and one that needs
them takes them, until its fuel runs out.  Two models with no equational builtin, whose lemmas
hold, and that `certify` proves at its default fuel; before the bounds deferred, they withheld
the chase, and the search ended there:

* **`KeyChain`**: three symmetric keys, each encrypting the next, the last never sent.  That the
  secret stays secret needs the attacker's knowledge of three fresh names on one path, the
  secret's and two keys' (`KU(~s)`, `KU(~k1)`, `KU(~k2)`);
* **`TwoHashes`**: a rule that takes the hashes of two names, one the attacker learns and one it
  never does.  That the rule never fires needs the attacker's knowledge of two hashes,
  `KU(h(~a))`, which the attacker builds, and `KU(h(~b))`.

With the model's source table, the search takes the origin of each such `KU` through the table
(`solveAction`), which no bound defers.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.DeferredChases

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend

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
info: certify: plan of 22 nodes, 7 leaves, all by a reflected closer: freshTwiceClash ×7, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substituteSlot 10, substitute 7, freshUnique 5, solveAction 5, nodeEq 3, openExistsAction 1, solvePremise 1; 4 substitute steps right after a source case or table entry; 34 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
open KeyChain in
/-- **The secret of `KeyChain` stays secret**: the search takes the origin of `KU` of a fresh
name three times on a path. -/
theorem keyChain_secret :
    model.Holds (tamarinFormula All s #i. Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)) := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 6 nodes, 2 leaves, all by a reflected closer: freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, solvePremise 2; 0 substitute steps right after a source case or table entry; 2 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
open TwoHashes in
/-- **`Rel` never fires**: the search takes the origins of the two hashes. -/
theorem twoHashes_rel : model.Holds
    (tamarinFormula All a #i. Rel(a) @ #i ==> Ex #j. Zed(a) @ #j) := by
  certify

end Tamalean.Test.Search.DeferredChases
