module

public import Tamalean.Examples.DH.Types
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Test.Tactics.GrindLeaves

/-!
# `certify` needs no lemma set: every leaf of its plans has a reflected closer

`certify` closes every leaf of its plans by the reflected closer of the test that judged it closed,
which the kernel evaluates on the constraints the search names, and none in Lean's context.  The
theory's lemma set for Lean's context is not needed.

So here the Diffie–Hellman model of `Examples/DH` gets a lemma set that states nothing: a
`LeafTheory` instance of higher priority than the frontend's, with no `grind` attribute.  `certify`
proves `ni_agreement_init` all the same.  Two of its leaves are closed modulo the theory
(`openContra`, `(g^x)^y` against `(g^y)^x`), one of which `grind` with the translation lemmas alone
does not close (it sees `T.normTerm` as an uninterpreted function): the harness says so.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.CertifyWithoutLemmaSet

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH Tamalean.Test.Frontend

/-- A lemma set for the DH model that states nothing: `grind` gets the translation lemmas alone. -/
local instance (priority := high) noLemmaSet :
    Tamalean.Metatheory.Refutation.Leaf.LeafTheory Dh.registry where
  fact := True
  proof := trivial
  attrs := []

set_option tamalean.certifyStats true in
/--
info: certify: plan of 13 nodes, 4 leaves, all by a reflected closer: clashEquation ×1, openContra ×2, freshTwiceClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, decomposeFormula 2, substitute 2, freshUnique 1, nodeEq 1, solvePremise 1; 1 substitute steps right after a source case or table entry; 5 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- `ni_agreement_init` against the registry's attacker, by `certify`, with the lemma set that
states nothing: every leaf by a reflected closer. -/
theorem niAgreementInit_noLemmaSet :
    ModuloTheory.Holds Dh.registry DHModel.niAgreementInitFormula := by
  certify

/--
info: niAgreementInit_noLemmaSet: 4 leaves; 4 by a reflected closer (clashEquation ×1, openContra ×2, freshTwiceClash ×1), the leaf tactics close 3, not 1 (openContra)
total: 4 leaves; 0 in Lean's context, all closed; 4 by a reflected closer, of which the leaf tactics close 3; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_noLemmaSet]

/--
info: 'Tamalean.Test.Tactics.CertifyWithoutLemmaSet.niAgreementInit_noLemmaSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms niAgreementInit_noLemmaSet

end Tamalean.Test.Tactics.CertifyWithoutLemmaSet
