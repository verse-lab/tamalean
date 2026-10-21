import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Search.SolvedCheckHarness

/-!
# Formulas of a solved leaf and the built trace

Three models in the scope of the completeness statements, each with a false lemma (Tamarin 1.10.0
falsifies them) whose search reached a leaf that the solved check accepted, while the trace the
construction built from it did not realize it: a formula of the leaf was false on the trace.
`certify` stayed sound, since the witness check rejected the trace, but found no attack.  Every
solved leaf of the three now realizes its leaf, and `certify` reports each attack.  A fourth,
`SolvedTwoSends`, has a universal guarded by `K` and two receipts of one message, where the
construction could add a sending step the leaf does not record; it does not.  A fifth,
`SolvedGuardOrder`, pins a case that still fails: two true lemmas whose universals have their
equation guards in an order that the saturation's matcher cannot follow, so that `certify` ends
at a solved leaf whose built trace falsifies a universal.

* **A universal whose guard's variable a definition fixes** (`SolvedUniversal`): the negation of
  the lemma has `∀#4. ¬Pa(?0) @ #4 ∨ #4 = #2 ∨ #4 = #3`, and a leaf had `?0 = 'c'` and three
  more steps of `P`, chased for the `S` that the two steps of `Q` take, which log `Pa('c')`.  The
  saturation bound the guard's free `?0` to itself, which does not match `Pa('c')`, so the check
  found the universal saturated, and the built trace had the five steps of `P`.  The saturation
  now binds a free variable of a guard to what the context's definitions resolve it to
  (`Search.saturationMove?`), so it takes the universal's instances at those steps.  Every
  solved leaf now realizes its leaf, and `certify` finds the attack that the model's comment
  names: two steps of `P` and one of `Q`, whose one `E('c')` stands for both `E` of the lemma.
* **The construction's public names, in a disequation** (`SolvedNames`): the rules mention every
  name the construction tried for one public variable (`A` to `Z`, `A1`), and `P0`; the
  construction fell back to `P` and the variable's number, `P0`, which the leaf's `?0 ≠ 'P0'`
  excludes.  This was where the gap `ConstructionGaps.formulasLeft` failed, which is now proved
  and removed (`SolvedForm.SolvedBuilt.evalT_formulas`).
* **The construction's public names, in a universal** (`SolvedUniversalNames`).  The lemma
  `All x #i. Got(x) @ i ==> Ex #j. Got('P0') @ j` is false: one step of `Pub` at a name other than
  `'P0'` violates it.  The negation has `∀#1. ¬Got('P0') @ #1` and the observation `Got(?0)`,
  which the guard does not match, since `?0` has no definition, so the check finds the universal
  saturated.  The construction gave `?0` the name `P0`, as in `SolvedNames`, and the built trace
  falsified the universal.  This was where the gap on the universals, now `ConstructionGaps.guardsMatched`, failed.

The construction now gives the `i`-th public variable a leaf leaves open the `i`-th column name
followed by a prime: `A'`, `B'`, …, `Z'`, `AA'`, … (`SolvedForm.publicName`).  No quoted name of
Tamarin contains a prime, so the name is none the rules or the lemma mention, and the
construction does not test it against them.  In both models it gives `?0` the name `A'`: the step
of `Pub` at `A'` falsifies the lemma, and `certify` reports it.
-/

namespace Tamalean.Test.Search.SolvedFormulas

tamarin_theory_file "../Spthy/spthy/solved_universal.spthy"
tamarin_theory_file "../Spthy/spthy/solved_names.spthy"
tamarin_theory_file "../Spthy/spthy/solved_universal_names.spthy"
tamarin_theory_file "../Spthy/spthy/solved_two_sends.spthy"
tamarin_theory_file "../Spthy/spthy/solved_guard_order.spthy"

namespace SolvedUniversal

/--
error: 4 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.third_producer := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. P: [] --[Pa($c)]-> [S($c)]
  1. Q: [S($c)] --[E($c)]-> []
  2. P: [] --[Pa($c)]-> [S($c)]
-/
#guard_msgs in
example : Lemmas.third_producer := by certify

end SolvedUniversal

namespace SolvedNames

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.only_p := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (1 steps; ~n is a fresh name, $c a public name):
  0. Pub: [] --[Got($A'), Cs($A, $B, $C, $D, $E, $F, $G, $H, $I, $J, $K, $L, $M, $N, $O, $P, $Q, $R, $S, $T, $U, $V, $W, $X, $Y, $Z, $A1, $P0, $P1, $P2, $P3)]-> []
-/
#guard_msgs in
example : Lemmas.only_p := by certify

end SolvedNames

namespace SolvedUniversalNames

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.some_p0 := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (1 steps; ~n is a fresh name, $c a public name):
  0. Pub: [] --[Got($A'), Cs($A, $B, $C, $D, $E, $F, $G, $H, $I, $J, $K, $L, $M, $N, $O, $P, $Q, $R, $S, $T, $U, $V, $W, $X, $Y, $Z, $A1, $P0)]-> []
-/
#guard_msgs in
example : Lemmas.some_p0 := by certify

end SolvedUniversalNames

namespace SolvedTwoSends

/-! A universal guarded by `K` holds on the built trace, with two receipts of one message: each
`In` premise has its own sending step in the leaf, which the construction places where the leaf
does, so no other step logs a `K` the guard could match.  The attack sends twice before the first
receipt. -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.sent_between := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. gen_fresh: [Fr(~0)] --[KU(~0)]-> [KU(~0)]
  2. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
  3. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
  4. S: [In(~0)] --[Got(~0)]-> []
  5. S: [In(~0)] --[Got(~0)]-> []
-/
#guard_msgs in
example : Lemmas.sent_between := by certify

end SolvedTwoSends

namespace SolvedGuardOrder

/-! **Equation guards that the matcher reads in an order it cannot follow** (a test of the
current behaviour).  Each pair of lemmas states one true property, with the equations of a
universal's antecedent in two orders.  In the negation of `out_of_order` and of
`ex_out_of_order`, the universal `∀x y z #i. ¬B(x) @ #i ∨ y ≠ z ∨ y ≠ x ∨ z ≠ x ∨ …` is guarded
(`Search.guardedOf`): `B(x)` binds `x`, and the equations bind `y` and `z` in one pass, which
skips `y = z` while neither side is bound.  The saturation's matcher reads the equation guards in
that order too (`Search.matchEqGuards`), and returns no match at `y = z`, both of whose sides
have a binder no guard before it has bound.  So the saturation never takes the instance at
`x = y = z = 'c'`, the solved check finds the universal saturated, and the trace built from the
leaf falsifies it: `certify` reports no attack and no proof.  The universal is no seeded lemma,
and the lemmas are in the scope of the completeness statements, so this is where
`ConstructionGaps.guardsMatched` fails.  With the equations in the order `in_order` and
`ex_in_order` have, each equation has a bound side when it is read, and `certify` proves the
lemma.  The checker's acceptance of an instance (`instantiateE`) does not read the guards. -/

example : Lemmas.in_order := by certify

/--
error: certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: at ?0 = $c: at ?1 = $c: at ?2 = $c: at #0 = 0: neither side of ((((¬B(?0) @ #0 ∨ ?1 ≠ ?2) ∨ ?1 ≠ ?0) ∨ ?2 ≠ ?0) ∨ C(?1) @ #0) holds: neither side of (((¬B(?0) @ #0 ∨ ?1 ≠ ?2) ∨ ?1 ≠ ?0) ∨ ?2 ≠ ?0) holds: neither side of ((¬B(?0) @ #0 ∨ ?1 ≠ ?2) ∨ ?1 ≠ ?0) holds: neither side of (¬B(?0) @ #0 ∨ ?1 ≠ ?2) holds: B($c) occurs at step 0 (#0); and $c = $c; and $c = $c; and $c = $c; and C($c) does not occur at step 0 (#0)
path from the goal (5 steps):
  1. open (∃?0. (∃#0. (A(?0) @ #0 ∧ (∀#1. ¬C($c) @ #1)))) → (∃#0. (A($d) @ #0 ∧ (∀#1. ¬C($c) @ #1)))
  2. open (∃#0. (A($d) @ #0 ∧ (∀#1. ¬C($c) @ #1))) → (A($d) @ #2 ∧ (∀#1. ¬C($c) @ #1))
  3. decompose (A($d) @ #2 ∧ (∀#1. ¬C($c) @ #1))
  4. `origin A` — the step that emitted A($d) → P at #2
  5. substitute $d for ?3, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  P
    actions:  A($d), B($c)
constraints: (∀#1. ¬C($c) @ #1); (∀?0. (∀?1. (∀?2. (∀#0. ((((¬B(?0) @ #0 ∨ ?1 ≠ ?2) ∨ ?1 ≠ ?0) ∨ ?2 ≠ ?0) ∨ C(?1) @ #0)))))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Lemmas.out_of_order := by certify

/--
error: 1 open leaf
  1. solved: builds yes, checks no, non-redundant yes, realizes no ((∀?0. (∀?1. (∀?2. (∀#0. ((((¬B(?0) @ #0 ∨ ?1 ≠ ?2) ∨ ?1 ≠ ?0) ∨ ?2 ≠ ?0) ∨ C(?1) @ #0))))) does not hold: )  ← NOT AS THE CHECK SAYS
every solved leaf builds, checks, is non-redundant and realizes its leaf: no; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.out_of_order := by solved_table

example : Lemmas.ex_in_order := by certify

/--
error: certify: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃#0. (A(?0) @ #0 ∧ (∀?1. (∀?2. (∀?3. (∀#1. (((¬B(?1) @ #1 ∨ ?2 ≠ ?3) ∨ ?2 ≠ ?1) ∨ ?3 ≠ ?1)))))))) (its candidates: [$d])
path from the goal (2 steps):
  1. `origin A` — the step that emitted A($d) → P at #0
  2. substitute $d for ?0, which the context defines so
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #0  P
    actions:  A($d), B($c)
constraints: (∀?1. (∀?2. (∀?3. (∀#1. (((¬B(?1) @ #1 ∨ ?2 ≠ ?3) ∨ ?2 ≠ ?1) ∨ ?3 ≠ ?1)))))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
example : Lemmas.ex_out_of_order := by certify

/--
error: 1 open leaf
  1. solved: builds yes, checks no, non-redundant yes, realizes no ((∀?1. (∀?2. (∀?3. (∀#1. (((¬B(?1) @ #1 ∨ ?2 ≠ ?3) ∨ ?2 ≠ ?1) ∨ ?3 ≠ ?1))))) does not hold: )  ← NOT AS THE CHECK SAYS
every solved leaf builds, checks, is non-redundant and realizes its leaf: no; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.ex_out_of_order := by solved_table

end SolvedGuardOrder

end Tamalean.Test.Search.SolvedFormulas
