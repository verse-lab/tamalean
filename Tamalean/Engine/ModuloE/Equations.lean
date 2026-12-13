module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Spec.Syntax.Equations

/-!
# Equational theories and equality modulo `E`

An equational theory `E` is a list of pattern pairs: metavariables are the equation's
variables, and an instance is both sides evaluated at one valuation.  `EquationalEq E` is
its equational closure: reflexivity, symmetry, transitivity, congruence, and the instances
of `E`.  `NormalizationSpec.lean` says what a normalizer must satisfy to decide it.

The proofs about these definitions are in `EquationsSound.lean`.
-/

public section
