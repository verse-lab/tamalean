import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# A theory's leaf that Lean's automation does not close falls back to its reflected closer

`certify` sends a leaf that a closer modulo an equational theory judges closed to Lean's context
when the model has the theory's lemma set (a `Leaf.LeafTheory` instance), and keeps that closer
as the leaf's fallback: when `omega` and `grind` do not close the leaf, the plan hints it to the
closer instead, which the kernel evaluates (`Search.LeafPlanData.fallBack`,
`Interactive.closeWithLeafPlan`).  No leaf of the corpus needs it: with the lemma sets of the
three theories, every leaf of `certify`'s plans that goes to Lean's context closes there.

So here the Diffie–Hellman model of `Examples/DH` gets a lemma set that states nothing: a
`LeafTheory` instance of higher priority than the frontend's, with no `grind` attribute.  The
search still sends the theory's leaves to Lean's context, where `grind` now has the translation
lemmas alone.  Those do not identify `(g^x)^y` with `(g^y)^x` (`grind` sees `T.normTerm` as an
uninterpreted function), nor, on the part of a leaf its proof reads, refute `'g'^~y` as a fresh
name: of the plan of `ni_agreement_init`, the leaf `openContra` judges closed and the one
`atomDistinctClash` judges closed fall back to those closers, and `certify` proves the lemma.
-/

namespace Tamalean.Test.Tactics.GrindLeavesFallback

open Tamalean.Core Tamalean.Examples.DH

/-- A lemma set for the DH model that states nothing: `grind` gets the translation lemmas alone. -/
local instance (priority := high) noLemmaSet :
    Tamalean.Core.Refutation.Leaf.LeafTheory DH.baseRegistry where
  fact := True
  proof := trivial
  attrs := []

/--
info: Tamalean.Examples.DH.Certified.niAgreementInit_base: 8 leaves; 8 in Lean's context, 6 closed; 2 by the fallback to its reflected closer: 2 (openContra), 5 (atomDistinctClash)
total: 8 leaves; 8 in Lean's context, 6 closed, 2 by the fallback; 0 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [Tamalean.Examples.DH.Certified.niAgreementInit_base]

set_option tamalean.certifyStats true in
/--
info: certify: plan of 22 nodes, 8 leaves (6 closed in Lean's context, 2 by a reflected closer as a fallback: openContra ×1, atomDistinctClash ×1), 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 5, producer 4, decomposeFormula 2, freshUnique 1, nodeEq 1, solveAction 1; 0 substitute steps right after a source case or table entry
-/
#guard_msgs in
/-- `ni_agreement_init` over the base model, by `certify`, with the lemma set that states
nothing: two of its leaves fall back to their reflected closers. -/
theorem niAgreementInit_fallback :
    ModuloTheory.Holds DH.baseRegistry Properties.niAgreementInitFormula := by
  certify

/--
info: 'Tamalean.Test.Tactics.GrindLeavesFallback.niAgreementInit_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms niAgreementInit_fallback

end Tamalean.Test.Tactics.GrindLeavesFallback
