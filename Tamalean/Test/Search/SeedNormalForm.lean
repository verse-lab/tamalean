module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# A lemma's seed, in normal form

A lemma may write a term another way than its normal form: `('g'^x)^1` for `'g'^x`, or a product
whose factors stand in another order than the carrier's.  The tactics write the seed of a lemma in
normal form before the search (`Ctx.toNormal`), as the checker writes every constraint it adds,
and as Tamarin keeps every term of a constraint system in normal form; a trace realizes the seed
exactly where it realizes its normal form (`CtxRealized.toNormal_iff`).  The completeness
statements take the seed in normal form too, and ask their checks of it (`LemmaScope.seed`), so a
lemma is in their scope where its seed in normal form passes them, however it writes its terms
(`SeedScope.normal` holds of every seed in normal form, `Ctx.normal_toNormal`).

* **`key_unit`** writes `('g'^x)^1` in its guard: its seed observes
  `Key(?0, exp(exp('g', ?0), one))` as written, and `Key(?0, 'g'^?0)` in normal form.
* **`shared_order`** writes `'g'^(y*x)`: its seed observes `exp('g', mult(?1, ?0))` as written, and
  the carrier's order `exp('g', mult(?0, ?1))` in normal form.

Neither seed as written is in normal form.  Each seed in normal form passes the lemma's part of
the scope, by the kernel's decision.  `certify` proves both lemmas, and `refute_enter` leaves the
seed in normal form, which one instantiation closes.  An exists-trace lemma that writes
`('g'^x)^1` under its binder gets its witness too.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.SeedNormalForm

open Tamalean.Engine.Frontend

tamarin_theory_file "../Spthy/spthy/dh_seed_normal.spthy"

namespace DHSeedNormal

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

/-- The formula of an all-traces lemma of the file, read off its statement by unification. -/
abbrev holdsFormula (φ : TraceFormula protocolSig) {P : Prop}
    (_ : P = model.Holds φ) :
    TraceFormula protocolSig :=
  φ

/-- The formula of `lemma key_unit`. -/
abbrev keyUnitFormula : TraceFormula protocolSig := holdsFormula _ (P := Lemmas.key_unit) rfl

/-- The formula of `lemma shared_order`. -/
abbrev sharedOrderFormula : TraceFormula protocolSig :=
  holdsFormula _ (P := Lemmas.shared_order) rfl

abbrev Pat := protocolSig.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def g : Pat := .const "g"
def expP (b e : Pat) : Pat := .func .exp [b, e]
def multP (a b : Pat) : Pat := .func .mult [a, b]
def oneP : Pat := .func .one []

/-- The seed of `key_unit`, with no lemma seeded, as the lemma writes it. -/
abbrev keyUnitSeed : Ctx protocolSig :=
  Seed.certifySeed keyUnitFormula ([] : List (ReusableLemma registry))

/-- The seed of `shared_order`, with no lemma seeded, as the lemma writes it. -/
abbrev sharedOrderSeed : Ctx protocolSig :=
  Seed.certifySeed sharedOrderFormula ([] : List (ReusableLemma registry))

/-! ## `('g'^x)^1` in a guard -/

/-- As written, the seed observes `Key(?0, exp(exp('g', ?0), one))`, and it is not in normal
form. -/
example : keyUnitSeed.head? =
      some (.observed (.ProtoAction .Key [mv 0, expP (expP g (mv 0)) oneP]) ⟨0⟩) ∧
    ctxNormalB registry.theory keyUnitSeed = false := by
  decide +kernel

/-- In normal form, the seed observes `Key(?0, 'g'^?0)`. -/
example : (keyUnitSeed.toNormal registry.theory).head? =
    some (.observed (.ProtoAction .Key [mv 0, expP g (mv 0)]) ⟨0⟩) := by
  decide +kernel

/-- **The lemma's part of the scope** (`LemmaScope`'s `closed`, `seed`, `negationDecided` and
`guarded`), by the kernel's decision: the seed's checks read the seed in normal form. -/
example : (keyUnitFormula.toNNF true).closed = true ∧
    (keyUnitSeed.toNormal registry.theory).seedScopeB registry.theory = true ∧
    TraceEval.decidesB registry.theory (keyUnitFormula.toNNF false) = true ∧
    keyUnitFormula.guardedB = true := by
  decide +kernel

theorem key_unit : Lemmas.key_unit := by
  certify

/-- The exists-trace lemma: `certify` searches for its witness from the seed of its negation,
`∀x #i. ¬Key(x, exp(exp('g', x), one)) @ #i`, whose normal form keeps the term under the binder
of `x` as written (`GTermPattern.normFree`); the checker writes its instance in normal form. -/
theorem key_unit_exists : Lemmas.key_unit_exists := by
  certify

/-! `refute_enter` leaves the seed in normal form, `Key(?0, 'g'^?0) @ #0` with the negated
consequent, which one instantiation closes. -/

/--
info: applicable steps (bare `chase` applies the first):
  1. `chase` — instantiate (∀#1. (¬Key(?0, exp($g, ?0)) @ #1 ∨ #1 ≠ #0)) with #1 ↦ #0 — closes this goal
---
info: Applicable steps:
  [apply] chase -- instantiate (∀#1. (¬Key(?0, exp($g, ?0)) @ #1 ∨ #1 ≠ #0)) with #1 ↦ #0 — closes this goal
-/
#guard_msgs in
example : Lemmas.key_unit := by
  refute_enter
  steps?
  chase

/-! ## A product against the carrier's order -/

/-- As written, the seed observes `exp('g', mult(?1, ?0))`, and it is not in normal form. -/
example : sharedOrderSeed.head? =
      some (.observed (.ProtoAction .Shared [mv 0, mv 1, expP g (multP (mv 1) (mv 0))]) ⟨0⟩) ∧
    ctxNormalB registry.theory sharedOrderSeed = false := by
  decide +kernel

/-- In normal form, the seed observes `exp('g', mult(?0, ?1))`, the carrier's order. -/
example : (sharedOrderSeed.toNormal registry.theory).head? =
    some (.observed (.ProtoAction .Shared [mv 0, mv 1, expP g (multP (mv 0) (mv 1))]) ⟨0⟩) := by
  decide +kernel

/-- **The lemma's part of the scope**, by the kernel's decision. -/
example : (sharedOrderFormula.toNNF true).closed = true ∧
    (sharedOrderSeed.toNormal registry.theory).seedScopeB registry.theory = true ∧
    TraceEval.decidesB registry.theory (sharedOrderFormula.toNNF false) = true ∧
    sharedOrderFormula.guardedB = true := by
  decide +kernel

theorem shared_order : Lemmas.shared_order := by
  certify

/--
info: 'Tamalean.Test.Search.SeedNormalForm.DHSeedNormal.key_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms key_unit

/--
info: 'Tamalean.Test.Search.SeedNormalForm.DHSeedNormal.key_unit_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms key_unit_exists

/--
info: 'Tamalean.Test.Search.SeedNormalForm.DHSeedNormal.shared_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shared_order

end DHSeedNormal

end Tamalean.Test.Search.SeedNormalForm
