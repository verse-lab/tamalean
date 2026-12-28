module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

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
outside the scope.  `certify` warns of it before it searches, and proposes the order of the
guards that puts it inside; the search then stops on it at a solved leaf whose trace is no attack
(`LIMITATIONS.md`).  The same lemma with its guards in that order binds `x` and `y` in `C(x)` and
`D(y)` first, and is inside.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.GuardScope

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

tamarin_theory_file "../Spthy/spthy/guard_mult.spthy"

namespace GuardMult

/-- The numbered trace formula a lemma's proposition holds of. -/
abbrev holdsFormula (φ : TraceFormula modelSig) {P : Prop}
    (_ : P = model.Holds φ) :
    TraceFormula protocolSig :=
  SymbolRenaming.formula numbering φ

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

/-- **The order `certify`'s warning proposes puts the seed inside**: the seed with the action
guards of each universal outside in that order (`reorderGuards`) passes the checks, as the kernel
decides.  The warning proposes the order only where this check passes. -/
example : Ctx.seedScopeB registry.theory
    ((Seed.certifySeed guardMult ([] : List (ReusableLemma registry))).map fun c => match c with
      | .formula φ => Constraint.formula (reorderGuards (argwiseGate registry.theory) false φ)
      | c => c) = true := by decide +kernel

-- `certify` warns of `guard_mult` before it searches: the universal of its negation binds `x` and
-- `y`, the seed's `?1` and `?2`, below the product in `B(x*y)`, and writing `C(x)` and `D(y)`
-- before it puts the lemma inside.  The search then stops at a solved leaf whose trace is no
-- attack, and its report points back to the warning.
/--
warning: certify: the lemma `guard_mult` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the universal `∀ ?1 ?2 #1 #2 #3. ¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2 ∨ ¬D(?2) @ #3` of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, the first of its guards that mentions them: the search matches a universal's guards one at a time, in this order, and a match below the product `mult` can bind `?1` and `?2` to other values than a later guard needs.  Writing `C(?1)` and `D(?2)` before `B(mult(?1, ?2))` puts the lemma inside.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃#0. (Start(?0) @ #0 ∧ (∀?1. (∀?2. (∀#1. (∀#2. (∀#3. ((¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2) ∨ ¬D(?2) @ #3))))))))) (its candidates: [~0])
no leaf the search stopped at with no move left gives a trace that is accepted, and this is the first of them; on a model and a seed the completeness statements cover, the trace of such a leaf is accepted, so this goal lies outside them
the lemma `guard_mult` is outside the completeness statements, as the warning before the search says: the universal `∀ ?1 ?2 #1 #2 #3. ¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2 ∨ ¬D(?2) @ #3` of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, the first of its guards that mentions them
path from the goal (1 step):
  1. `origin Start` — the step that emitted Start(~?0) → R at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #4  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?4) ?, Fr(~?5) ?]
■ #6  fr
    actions:  FreshBuiltin(~?4)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?4) ?, Fr(~?5) ?]
■ #8  fr
    actions:  FreshBuiltin(~?5)
    ⤷ before #0  [Fr(~?0) ?, Fr(~?4) ?, Fr(~?5) ?]
■ #0  R
    consumes: Fr(~?0), Fr(~?4), Fr(~?5)
    actions:  Start(~?0), B(mult(~?0, ~?4)), C(mult(~?0, inv(~?5))), D(mult(~?4, ~?5))
constraints: (∀?1. (∀?2. (∀#1. (∀#2. (∀#3. ((¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2) ∨ ¬D(?2) @ #3))))))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Lemmas.guard_mult := by certify

/-- **Written in that order, the lemma is proved**, and `certify` warns of nothing. -/
theorem swapped_certified : Lemmas.guard_mult_swapped := by certify

-- `certify by_induction` warns of the step case as `certify` warns of the seed: its context has
-- the negated conjunct, whose universal binds `x` and `y` below the product.
/--
warning: certify: the step case of the lemma `guard_mult` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the universal `∀ ?1 ?2 #1 #2 #3. ¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2 ∨ ¬D(?2) @ #3` of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, the first of its guards that mentions them: the search matches a universal's guards one at a time, in this order, and a match below the product `mult` can bind `?1` and `?2` to other values than a later guard needs.  Writing `C(?1)` and `D(?2)` before `B(mult(?1, ?2))` puts the lemma inside.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify by_induction: the step case:
certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃#0. (Start(?0) @ #0 ∧ (∀?1. (∀?2. (∀#1. (∀#2. (∀#3. ((¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2) ∨ ¬D(?2) @ #3))))))))) (its candidates: [~0])
no leaf the search stopped at with no move left gives a trace that is accepted, and this is the first of them; on a model and a seed the completeness statements cover, the trace of such a leaf is accepted, so this goal lies outside them
the step case of the lemma `guard_mult` is outside the completeness statements, as the warning before the search says: the universal `∀ ?1 ?2 #1 #2 #3. ¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2 ∨ ¬D(?2) @ #3` of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, the first of its guards that mentions them
path from the goal (5 steps):
  1. instantiate (∀?3. (∀#5. (#5 ≮ #4 ∨ (¬Start(?3) @ #5 ∨ (∃?4. (∃?5. (∃#6. (∃#7. (∃#8. (#6 < #4 ∧ (#7 < #4 ∧ (#8 < #4 ∧ ((B(mult(?4, ?5)) @ #6 ∧ C(?4) @ #7) ∧ D(?5) @ #8))))))))))))) with ?3 ↦ ~?0, #5 ↦ #0 → (#0 ≮ #4 ∨ (∃?4. (∃?5. (∃#6. (∃#7. (∃#8. (#6 < #4 ∧ (#7 < #4 ∧ (#8 < #4 ∧ ((B(mult(?4, ?5)) @ #6 ∧ C(?4) @ #7) ∧ D(?5) @ #8))))))))))
  2. `origin Start` — the step that emitted Start(~?0) → R at #0
  3. decompose (#0 ≮ #4 ∨ (∃?4. (∃?5. (∃#6. (∃#7. (∃#8. (#6 < #4 ∧ (#7 < #4 ∧ (#8 < #4 ∧ ((B(mult(?4, ?5)) @ #6 ∧ C(?4) @ #7) ∧ D(?5) @ #8)))))))))) → case 1 of 2: #0 ≮ #4
  4. #0 ≮ #4, with #0 at or before #4 → #0 = #4
  5. #4 = #0: rename #0 to #4, and keep one copy of what becomes one
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #9  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #4  [Fr(~?0) ?, Fr(~?7) ?, Fr(~?8) ?]
■ #11  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #4  [Fr(~?0) ?, Fr(~?7) ?, Fr(~?8) ?]
■ #13  fr
    actions:  FreshBuiltin(~?8)
    ⤷ before #4  [Fr(~?0) ?, Fr(~?7) ?, Fr(~?8) ?]
■ #4  R
    consumes: Fr(~?0), Fr(~?7), Fr(~?8)
    actions:  B(mult(~?0, ~?7)), C(mult(~?0, inv(~?8))), D(mult(~?7, ~?8)), Start(~?0)
constraints: #4 ≮ #4; (#4 ≮ #4 ∨ (∃?4. (∃?5. (∃#6. (∃#7. (∃#8. (#6 < #4 ∧ (#7 < #4 ∧ (#8 < #4 ∧ ((B(mult(?4, ?5)) @ #6 ∧ C(?4) @ #7) ∧ D(?5) @ #8)))))))))); (∀?1. (∀?2. (∀#1. (∀#2. (∀#3. ((¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2) ∨ ¬D(?2) @ #3)))))); (∀?3. (∀#5. (#5 ≮ #4 ∨ (¬Start(?3) @ #5 ∨ (∃?4. (∃?5. (∃#6. (∃#7. (∃#8. (#6 < #4 ∧ (#7 < #4 ∧ (#8 < #4 ∧ ((B(mult(?4, ?5)) @ #6 ∧ C(?4) @ #7) ∧ D(?5) @ #8))))))))))))); last: #4
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Lemmas.guard_mult := by certify by_induction

end GuardMult

end Tamalean.Test.Search.GuardScope

/-! The proofs of the matches over normal forms and of the invariant use no axiom beyond the
usual ones. -/

/--
info: 'Tamalean.Metatheory.Refutation.SolvedForm.matchRead_of_guardsObservedN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.SolvedForm.matchRead_of_guardsObservedN

/--
info: 'Tamalean.Metatheory.Refutation.Search.argwiseB_of_guardsArgwiseIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Search.argwiseB_of_guardsArgwiseIn
