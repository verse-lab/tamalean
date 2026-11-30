module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The binders of a universal at argument-wise positions of its guards

The saturation reads a guarded universal's instances by matching its action guards one at a time,
in the formula's order (`findGuardMatch`).  Over
Diffie–Hellman a guard binds a binder below a product at the factors the observation writes, and a
later guard can need other factors of the same product.  The completeness statements are about
seeds whose universals bind every binder at argument-wise positions of the guard that binds it
(`Ctx.guardsArgwiseB`, `SeedScope.guardsArgwise`).

`GuardMult` is such a lemma, true and admitted by the frontend, whose negation's universal
`∀x y #a #b #c. ¬B(x*y) @ #a ∨ ¬C(x) @ #b ∨ ¬D(y) @ #c` binds `x` and `y` below a product: it is
outside the scope.  The search stops on it at a solved leaf whose trace is no attack
(`LIMITATIONS.md`).  The same lemma with its guards in another order binds `x` and `y` in `C(x)`
and `D(y)` first, and is inside.
-/

@[expose] public section

namespace Tamalean.Test.Search.GuardScope

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search

tamarin_theory_file "../Spthy/spthy/guard_mult.spthy"

namespace GuardMult

/-- The trace formula a lemma's proposition holds of. -/
abbrev holdsFormula (φ : TraceFormula protocolSig) {P : Prop}
    (_ : P = ModuloTheory.Holds registry.withDestructorConstructions φ) :
    TraceFormula protocolSig :=
  φ

abbrev guardMult : TraceFormula protocolSig := holdsFormula _ (P := Lemmas.guard_mult) rfl

abbrev guardMultSwapped : TraceFormula protocolSig :=
  holdsFormula _ (P := Lemmas.guard_mult_swapped) rfl

/-- **`guard_mult` is outside the scope**: its seed binds `x` and `y` below a product in the first
guard that mentions them. -/
example : (Seed.certifySeed guardMult ([] : List (ReusableLemma registry))).guardsArgwiseB
    registry.theory = false := by decide +kernel

example : (Seed.certifySeed guardMult ([] : List (ReusableLemma registry))).seedScopeB
    registry.theory = false := by decide +kernel

/-- **With its guards in another order it is inside**: `C(x)` and `D(y)` bind `x` and `y`, and
`B(x*y)` binds nothing. -/
example : (Seed.certifySeed guardMultSwapped ([] : List (ReusableLemma registry))).seedScopeB
    registry.theory = true := by decide +kernel

end GuardMult

end Tamalean.Test.Search.GuardScope

/-! The proofs of the matches over normal forms and of the invariant use no axiom beyond the
usual ones. -/

/--
info: 'Tamalean.Core.Refutation.SolvedForm.matchRead_of_guardsObservedN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.SolvedForm.matchRead_of_guardsObservedN

/--
info: 'Tamalean.Core.Refutation.Search.argwiseB_of_guardsArgwiseIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.Search.argwiseB_of_guardsArgwiseIn
