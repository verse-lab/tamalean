module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The constraints a leaf's proof reads

For each leaf it hints to a reflected closer, the search names the constraints the test that
judged the leaf closed needs (`Search.leafKeep`), on which the kernel evaluates the closer; for a
leaf in Lean's context, the tactics read those first, and fall back to a wider part
(`Search.leafKeepWide`).  The first is found by shrinking a mask (`Search.shrinkMask`): chunks of
constraints, then single ones, are turned off as long as the test still closes the rest.  These
tests check the shrinking on masks, and the two masks of a leaf that `sortedClash` closes among
constraints the clash does not read.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.LeafMasks

open Tamalean.Engine.Frontend

tamarin_theory Hashed

builtins: hashing

rule Send:
  [ Fr(~x) ] --[ Sent(~x) ]-> [ Out(h(~x)) ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

/-! ## Shrinking a mask -/

/- A test that needs positions 2 and 5 keeps those two. -/
#guard shrinkMask (fun m => m.getD 2 false && m.getD 5 false) (List.replicate 8 true) ==
  [false, false, true, false, false, true, false, false]
/- A test that needs nothing keeps nothing, and one that needs everything keeps everything. -/
#guard shrinkMask (fun _ => true) (List.replicate 5 true) == List.replicate 5 false
#guard shrinkMask (fun m => m.all id) (List.replicate 5 true) == List.replicate 5 true
/- A position the mask starts without stays off. -/
#guard shrinkMask (fun m => m.getD 1 false) [false, true, true] == [false, true, false]

/-! ## The masks of a leaf -/

namespace Leaf

open Hashed

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)

/-- `?1` is a fresh name and the hash `h(?2)`, which `sortedClash` refutes, among constraints the
clash does not read: two other fresh names, an ordering and another equation. -/
private def leaf : Ctx S :=
  [isFresh (mv 3), eq (mv 1) (.func Fun.h [mv 2]), isFresh (mv 4),
    .formula (.atom true (.tLt ⟨0⟩ ⟨1⟩)), isFresh (mv 1), eq (mv 5) (mv 6)]

#guard NamedCloser.sortedClash.check registry {} leaf
/- The closer reads the equation and the sort condition the clash is between… -/
#guard leafKeep registry {} (some .sortedClash) leaf ==
  [false, true, false, false, true, false]
/- …and a proof in Lean's context falls back to every constraint: the leaf has no facts of steps
to leave out. -/
#guard leafKeepWide registry {} (some .sortedClash) leaf == List.replicate 6 true
/- A leaf no closer judged closed keeps every constraint. -/
#guard leafKeep registry {} none leaf == List.replicate 6 true

end Leaf

end Tamalean.Test.Search.LeafMasks
