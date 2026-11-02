module

public import Tamalean.Examples.DH.Certified
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.DH.Certified
meta import Tamalean.Test.Tactics.GrindLeaves

/-!
# `certify` needs no lemma set: every leaf of its plans has a reflected closer

`certify` closes every leaf of its plans by the reflected closer of the test that judged it closed,
which the kernel evaluates on the constraints the search names, and none in Lean's context, but
for the leaves of the two tests of a theory with a table of variants or a group that have no
reflected closer (`Search.LeafTest`).  The theory's lemma set for Lean's context is not needed.

So here the Diffie–Hellman model of `Examples/DH` gets a lemma set that states nothing: a
`LeafTheory` instance of higher priority than the frontend's, with no `grind` attribute.  `certify`
proves `ni_agreement_init` all the same.  Two of its leaves are closed modulo the theory
(`openContra`, `(g^x)^y` against `(g^y)^x`), which `grind` with the translation lemmas alone does
not close (it sees `T.normTerm` as an uninterpreted function): the harness says so.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.CertifyWithoutLemmaSet

open Tamalean.Core Tamalean.Examples.DH

/-- A lemma set for the DH model that states nothing: `grind` gets the translation lemmas alone. -/
local instance (priority := high) noLemmaSet :
    Tamalean.Core.Refutation.Leaf.LeafTheory DH.baseRegistry where
  fact := True
  proof := trivial
  attrs := []

/--
info: Tamalean.Examples.DH.Certified.niAgreementInit_base: 6 leaves; 6 by a reflected closer (sortedClash ×1, openContra ×3, clashEquation ×1, syntactic ×1), the leaf tactics close 4, not 1 (openContra), 3 (openContra)
total: 6 leaves; 0 in Lean's context, all closed; 6 by a reflected closer, of which the leaf tactics close 4; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [Tamalean.Examples.DH.Certified.niAgreementInit_base]

set_option tamalean.certifyStats true in
/--
info: certify: plan of 20 nodes, 6 leaves, all by a reflected closer: sortedClash ×1, openContra ×3, clashEquation ×1, syntactic ×1, 0 eager splits, 1 merges, checked over non-redundant traces
---
info: certify: census: solvePremise 6, solveAction 3, decomposeFormula 2, freshUnique 1, kuUnique 1, nodeEq 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- `ni_agreement_init` over the base model, by `certify`, with the lemma set that states
nothing: every leaf by a reflected closer. -/
theorem niAgreementInit_noLemmaSet :
    ModuloTheory.Holds DH.baseRegistry Properties.niAgreementInitFormula := by
  certify

/--
info: 'Tamalean.Test.Tactics.CertifyWithoutLemmaSet.niAgreementInit_noLemmaSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms niAgreementInit_noLemmaSet

end Tamalean.Test.Tactics.CertifyWithoutLemmaSet
