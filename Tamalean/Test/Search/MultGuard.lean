module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# A product in a lemma's conclusion: the model of tamarin-prover #1011 and tamarin-rs #61

`spthy/mult_guard.spthy` has one rule, `R`, which draws a fresh `~a` and logs `B(~a)`, under
`builtins: diffie-hellman`, and four lemmas:

    mult_guard:                                 All a #i. B(a) @ #i ==> Ex x y #j. B(x*y) @ #j
    mult_guard_negation (exists-trace):         Ex a #i. B(a) @ #i & not (Ex x y #j. B(x*y) @ #j)
    mult_guard_neutral:                         All a #i. B(a) @ #i ==> Ex x #j. B(x*1) @ #j
    mult_guard_negation_neutral (exists-trace): Ex a #i. B(a) @ #i & not (Ex x #j. B(x*1) @ #j)

`mult_guard` and `mult_guard_neutral` are true, and their negations are false: on any trace with
`B(a)` at `#i`, take `x = a`, `y = one` (the unit of `*`, written `1`) and `#j = #i`.  The equation
`x * one = x` of the theory makes `B(x*y)` the action `B(a)` at `#i`.

The negation of `mult_guard`, and `mult_guard_negation` itself, have the universal
`∀x y #j. ¬B(x*y) @ #j`, which binds `x` and `y` below the product (`LIMITATIONS.md`, §6.2;
`GuardScope.lean` has an older form of the case).  What is checked here:

* what `certify` does on `mult_guard` and `mult_guard_negation`: it gives no verdict.  It warns that
  the lemma is outside the completeness statements, and reaches a solved leaf: one step of `R`,
  with `B(~a)`.  The trace built from that leaf is then rejected: the evaluator does not decide
  the universal, whose `x` has no guard outside the product;
* what `certify` does on `mult_guard_neutral` and `mult_guard_negation_neutral`, where the unit is
  written out: it proves the first, and finds a proof of the second's negation;
* the verdicts, proved by hand from the equation `x * one = x`: `mult_guard` holds, and no trace
  satisfies `mult_guard_negation` or `mult_guard_negation_neutral`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search

tamarin_theory_file "../Spthy/spthy/mult_guard.spthy"

namespace MultGuard

open Tamalean.Metatheory Tamalean.Engine

abbrev S := protocolSig

/-- The model's equations: those of the textbook attacker's lemmas. -/
abbrev E : Equations S.toGTermSignature := ModuloTheory.equations registry.textbook

/-! ## What `certify` does -/

/--
warning: certify: the lemma `mult_guard` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1`.
- the witness evaluator reads no guard of `?1` in the universal `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1` of the lemma's negation: it needs an action in which `?1` occurs below no symbol at which the theory is not argument-wise, or an equation whose other side is fixed further out.
- the universal `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1` of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, the first of its guards that mentions them: the search matches a universal's guards one at a time, in this order, and a match below the product `mult` can bind `?1` and `?2` to other values than a later guard needs.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: the formula is outside the fragment the evaluator decides: the quantifier ∀?1 of (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1))) is not decided: ?1 has no guard, an action of its premise in which it occurs where normalization keeps it (not under a theory symbol), or an equation whose other side is fixed further out or guarded in turn
no leaf the search stopped at with no move left gives a trace that is accepted, and this is the first of them; on a model and a seed the completeness statements cover, the trace of such a leaf is accepted, so this goal lies outside them
the lemma `mult_guard` is outside the completeness statements, as the warning before the search says: the witness evaluator does not decide its negation: it reads no guard of `?1` in `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1` (and 2 more, which the warning lists)
path from the goal (1 step):
  1. `origin B` — the step that emitted B(~?0) → R at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  fr
    actions:  FreshBuiltin(~?0)
    ⤷ before #0  [Fr(~?0)]
■ #0  R
    consumes: Fr(~?0)
    actions:  B(~?0)
constraints: (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1)))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Lemmas.mult_guard := by certify

/--
warning: certify: the lemma `mult_guard_negation` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1`.
- the witness evaluator reads no guard of `?1` in the universal `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1` of the lemma's negation: it needs an action in which `?1` occurs below no symbol at which the theory is not argument-wise, or an equation whose other side is fixed further out.
- the universal `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1` of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, the first of its guards that mentions them: the search matches a universal's guards one at a time, in this order, and a match below the product `mult` can bind `?1` and `?2` to other values than a later guard needs.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: no witness trace: the search for a proof of the formula's negation failed and gave no trace.  Its report:
this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
  outside the scope the solved check is designed for: the model has an equational builtin
witness extraction: the trace built from this leaf is no witness: the formula is outside the fragment the evaluator decides: the quantifier ∀?1 of (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1))) is not decided: ?1 has no guard, an action of its premise in which it occurs where normalization keeps it (not under a theory symbol), or an equation whose other side is fixed further out or guarded in turn
no leaf the search stopped at with no move left gives a trace that is accepted, and this is the first of them; on a model and a seed the completeness statements cover, the trace of such a leaf is accepted, so this goal lies outside them
the lemma `mult_guard_negation` is outside the completeness statements, as the warning before the search says: the witness evaluator does not decide its negation: it reads no guard of `?1` in `∀ ?1 ?2 #1. ¬B(mult(?1, ?2)) @ #1` (and 2 more, which the warning lists)
path from the goal (4 steps):
  1. open (∃?0. (∃#0. (B(?0) @ #0 ∧ (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1)))))) → (∃#0. (B(~?3) @ #0 ∧ (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1)))))
  2. open (∃#0. (B(~?3) @ #0 ∧ (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1))))) → (B(~?3) @ #2 ∧ (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1))))
  3. decompose (B(~?3) @ #2 ∧ (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1))))
  4. `origin B` — the step that emitted B(~?3) → R at #2
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #3  fr
    actions:  FreshBuiltin(~?3)
    ⤷ before #2  [Fr(~?3)]
■ #2  R
    consumes: Fr(~?3)
    actions:  B(~?3)
constraints: (∀?1. (∀?2. (∀#1. ¬B(mult(?1, ?2)) @ #1))); ⊤
(supply the trace by hand with `witness w`.)
-/
#guard_msgs in
example : Lemmas.mult_guard_negation := by certify

/-! ## With the unit written out

`mult_guard_neutral` and `mult_guard_negation_neutral` take `y = one` themselves.  `certify` warns as
above, and then decides both: it proves `mult_guard_neutral`, and it finds a proof of the
negation of `mult_guard_negation_neutral`, so that lemma fails with that verdict. -/

/--
warning: certify: the lemma `mult_guard_neutral` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∀ ?1 #1. ¬B(mult(?1, one())) @ #1`.
- the witness evaluator reads no guard of `?1` in the universal `∀ ?1 #1. ¬B(mult(?1, one())) @ #1` of the lemma's negation: it needs an action in which `?1` occurs below no symbol at which the theory is not argument-wise, or an equation whose other side is fixed further out.
- the universal `∀ ?1 #1. ¬B(mult(?1, one())) @ #1` of the lemma's negation binds `?1` below the product `mult` in `B(mult(?1, one()))`, the first of its guards that mentions it: the search matches a universal's guards one at a time, in this order, and a match below the product `mult` can bind `?1` to other values than a later guard needs.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs in
theorem mult_guard_neutral_certified : Lemmas.mult_guard_neutral := by certify

/--
info: 'Tamalean.Test.Search.MultGuard.mult_guard_neutral_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mult_guard_neutral_certified

/--
warning: certify: the lemma `mult_guard_negation_neutral` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∀ ?1 #1. ¬B(mult(?1, one())) @ #1`.
- the witness evaluator reads no guard of `?1` in the universal `∀ ?1 #1. ¬B(mult(?1, one())) @ #1` of the lemma's negation: it needs an action in which `?1` occurs below no symbol at which the theory is not argument-wise, or an equation whose other side is fixed further out.
- the universal `∀ ?1 #1. ¬B(mult(?1, one())) @ #1` of the lemma's negation binds `?1` below the product `mult` in `B(mult(?1, one()))`, the first of its guards that mentions it: the search matches a universal's guards one at a time, in this order, and a match below the product `mult` can bind `?1` to other values than a later guard needs.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: no trace of the textbook attacker satisfies the formula: the search found a proof of its negation against the registry's attacker, which the bridge from the textbook attacker carries over
-/
#guard_msgs in
example : Lemmas.mult_guard_negation_neutral := by certify

/-! ## The verdicts, by hand -/

/-- **`B(a*one)` is `B(a)` modulo the equations**, by the equation `x * one = x`. -/
theorem b_mult_one (a : S.GTerm) :
    (Quot.mk (GAction.EqModE E) (.ProtoAction .B [.func Fun.mult [a, .func Fun.one []]]) : QAction E) =
      Quot.mk _ (.ProtoAction .B [a]) := by
  apply Quot.sound
  refine .ProtoAction _ (.cons ?_ .nil)
  have h := EquationalEq.equation (E := E)
    (lhs := .func Fun.mult [GTermPattern.x, .func Fun.one []]) (rhs := GTermPattern.x)
    (by decide) (fun _ => a)
  simpa [GTermPattern.x] using h

/-- **`mult_guard` holds**: at `x = a`, `y = one` and `#j = #i`. -/
theorem mult_guard_holds : Lemmas.mult_guard := (model_holds_iff (by decide +kernel)).mpr <| by
  intro dt _ _
  simp only [TraceFormula.evalE]
  intro a _ k hB
  refine ⟨a, trivial, .func Fun.one [], trivial, k, ?_⟩
  change dt.actionAtIdx E (Quot.mk _ (.ProtoAction .B [a])) k at hB
  change dt.actionAtIdx E (Quot.mk _ (.ProtoAction .B [.func Fun.mult [a, .func Fun.one []]])) k
  rw [b_mult_one]
  exact hB

/-- **No trace satisfies `mult_guard_negation`**: on a trace with `B(a)` at `#i`, `B(a*one)`
holds at `#i`. -/
theorem mult_guard_negation_false : ¬ Lemmas.mult_guard_negation := fun h => by
  obtain ⟨dt, _, _, a, _, k, hB, hno⟩ := (model_sat_iff (by decide +kernel)).mp h
  change dt.actionAtIdx E (Quot.mk _ (.ProtoAction .B [a])) k at hB
  refine hno ⟨a, trivial, .func Fun.one [], trivial, k, ?_⟩
  change dt.actionAtIdx E (Quot.mk _ (.ProtoAction .B [.func Fun.mult [a, .func Fun.one []]])) k
  rw [b_mult_one]
  exact hB

/-- **No trace satisfies `mult_guard_negation_neutral`**, in the same way: `B(a*one)` holds at `#i`.
(`certify`'s verdict above is the failure of the lemma, not a theorem; this states it as one.) -/
theorem mult_guard_negation_neutral_false : ¬ Lemmas.mult_guard_negation_neutral := fun h => by
  obtain ⟨dt, _, _, a, _, k, hB, hno⟩ := (model_sat_iff (by decide +kernel)).mp h
  change dt.actionAtIdx E (Quot.mk _ (.ProtoAction .B [a])) k at hB
  refine hno ⟨a, trivial, k, ?_⟩
  change dt.actionAtIdx E (Quot.mk _ (.ProtoAction .B [.func Fun.mult [a, .func Fun.one []]])) k
  rw [b_mult_one]
  exact hB

/--
info: 'Tamalean.Test.Search.MultGuard.mult_guard_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mult_guard_holds

/--
info: 'Tamalean.Test.Search.MultGuard.mult_guard_negation_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mult_guard_negation_false

/--
info: 'Tamalean.Test.Search.MultGuard.mult_guard_negation_neutral_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mult_guard_negation_neutral_false

end MultGuard

end Tamalean.Test.Search
