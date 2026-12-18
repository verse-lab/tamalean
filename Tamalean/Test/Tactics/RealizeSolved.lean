module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The leaf tactics at a leaf that opened an existential

`chase` opens an existential of a leaf: it adds the existential's instance and records the
existential as opened (`Constraint.solved`).  The leaf tactics (`realize`, `grind_leaf`, and the
leaves `check_open_partial` closes in Lean's context) realize such a leaf without the record,
through `Leaf.ctxRealized_sublist`: the instance the opening added is in the leaf.

The lemma below holds over every trace of MinimalPSK's registry, and is proved there.  Its negation
has an existential in the consequent, `∃#j. KU(x) @ #j ∧ #i ≠ #j ∧ #i ≮ #j ∧ #j ≮ #i`, which the
first `chase` opens.  The leaf it leaves holds the time points' contradiction as three
constraints, and the record:

    [KU(?0) @ #2, #0 ≠ #2, #0 ≮ #2, #2 ≮ #0, opened (∃#1. …), KU(?0) @ #0, ∃#1. …]

`realize` states the six constraints besides the record as `h0 … h5`, in their order, and the
comparisons `h1`, `h2`, `h3` alone give `omega` the contradiction, by hand.  The step that splits
the negated ordering `#0 ≮ #2` into `#0 = #2` and `#2 < #0` closes the same leaf: the closers
close both cases.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.RealizeSolved

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

/-- Two time points of the attacker's knowledge of one term are ordered, over every trace. -/
abbrev trichotomyFormula : TraceFormula protocolSig :=
  tamarinFormula
    All x #i. KU(x) @ #i ==> All #j. KU(x) @ #j ==> ((#i = #j | #i < #j) | #j < #i)

/-- `realize` at the leaf the opening leaves: the record gets no hypothesis, and the comparisons
are `h1`, `h2`, `h3`. -/
theorem trichotomy_realize : ModuloTheory.Holds registry trichotomyFormula := by
  rw [ModuloTheory.holds_iff, RedundancyCriteria.holds_iff_none]
  refute_enter
  chase
  realize
  clear h0 h4 h5
  omega

/-- At the same leaf, the step that splits the negated ordering; the closers close both cases. -/
theorem trichotomy_split : ModuloTheory.Holds registry trichotomyFormula := by
  rw [ModuloTheory.holds_iff, RedundancyCriteria.holds_iff_none]
  refute_enter
  chase
  rstep_raw (.splitNotBefore ⟨0⟩ ⟨2⟩)

/--
info: 'Tamalean.Test.Tactics.RealizeSolved.trichotomy_realize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trichotomy_realize

end Tamalean.Test.Tactics.RealizeSolved
