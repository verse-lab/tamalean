module

public import Tamalean.Examples.DH.Types
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Test.Tactics.GrindLeaves

/-!
# Two theories' facts for the leaf tactics together

A model over two theories hands the leaf tactics both records in one (`Leaf.LeafTheory.and`).
Here the Diffie–Hellman model of `Examples/DH` gets its own record twice over: the leaf tactics still
close the leaf of `ni_agreement_init` that needs the theory's lemma set (`openContra`), and read
each lemma set's name once.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.LeafTheoryAnd

open Lean Meta Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH Tamalean.Test.Frontend
open Tamalean.Metatheory.Refutation.Leaf (LeafTheory)

/-- The model's own facts, twice. -/
local instance (priority := high) twice : LeafTheory Dh.registry :=
  let own : LeafTheory Dh.registry := inferInstance
  own.and own

/-- `ni_agreement_init` against the registry's attacker, with the doubled record. -/
theorem niAgreementInit_twice :
    TraceFormula.Holds Dh.registry DHModel.niAgreementInitFormula := by
  certify

/--
info: niAgreementInit_twice: 4 leaves; 4 by a reflected closer (clashEquation ×1, openContra ×2, freshTwiceClash ×1), all closed by the leaf tactics too
total: 4 leaves; 0 in Lean's context, all closed; 4 by a reflected closer, of which the leaf tactics close 4; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_twice]

/-- info: attributes: [tamalean_dh, tamalean_ac], on degrees: [tamalean_dh_degree] -/
#guard_msgs in
#eval show MetaM Unit from do
  let reg := mkConst ``Dh.registry
  let sig := (← Tamalean.Engine.Refutation.Checker.registrySigInst reg).1
  let (_, attrs, groupAttrs) ← Tamalean.Engine.Refutation.Leaf.theoryFacts sig reg
  logInfo m!"attributes: {attrs}, on degrees: {groupAttrs}"

end Tamalean.Test.Tactics.LeafTheoryAnd
