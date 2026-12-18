module

public import Tamalean.Examples.UserTheory.Model
public import Tamalean.Examples.UserTheory.Cancellation
meta import Tamalean.Examples.UserTheory.Model

/-!
# The lemmas of `comb_key.spthy`, modulo the theory of `comb`

The model has no redundancy criteria (none of the built-in ones covers a commutative symbol), so
`same_key` is proved by a trace, and `key_secret_A` and `key_secret_B` over every trace.

`key_secret_A` follows `certify_all_traces` up to the step where the attacker knows the key
`comb(~na, ~nb)`, and closes its cases by hand.  Two of them sort `comb(…)` as a name, which
`grind_leaf` refutes with the union's lemmas.  In the construction from `KU(x)` and `KU(y)`, with
`comb(x, y) = comb(~na, ~nb)`, the search has no move: it splits an equation of `comb` only when
both sides are over fresh names.  Splitting on `x = ~na` and `y = ~na` leaves the attacker
knowing `~na` in two cases, which `certify_leaf` closes, and a third that the theory's
cancellation lemma (`Cancellation.eq_or_eq_of_fresh`) refutes in Lean's context.  `key_secret_B`,
for B's key, is proved the same way.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.UserTheory

open Tamalean.Metatheory Tamalean.Engine CombKey

/-- **`lemma same_key: exists-trace`**: both parties end with the key, `comb(~na, ~nb)` and
`comb(~nb, ~na)`, one term modulo the theory. -/
theorem same_key : Lemmas.same_key := by
  certify

/-- **`lemma key_secret_A`**, over every trace:

    All key #i. KeyA(key) @ #i ==> (not (Ex #j. K(key) @ #j)) | (Ex n #r. Reveal(n) @ #r)
-/
theorem key_secret_A : Lemmas.key_secret_A := by
  refute_enter
  chase
  origin KeyA
  chase
  chase
  origin K
  chase StA
  chase ToA
  chase ToB
  origin KU
  · certify_leaf
  · grind_leaf
  · grind_leaf
  · -- `ku_comb`, from `KU(?5)` and `KU(?6)`, with `comb(?5, ?6) = comb(?2, ?3)`
    rstep (.splitEq ⟨5⟩ ⟨2⟩)
    · certify_leaf
    · rstep (.splitEq ⟨6⟩ ⟨2⟩)
      · certify_leaf
      · realize
        obtain h | h := Cancellation.eq_or_eq_of_fresh ‹_› (hnv ⟨5⟩) (hnv ⟨6⟩)
          (a := nv ⟨2⟩) (b := nv ⟨3⟩) ‹_› ‹_› ‹_› <;> exact absurd h ‹_›

/-- **`lemma key_secret_B`**, over every trace:

    All key #i. KeyB(key) @ #i ==> (not (Ex #j. K(key) @ #j)) | (Ex n #r. Reveal(n) @ #r)
-/
theorem key_secret_B : Lemmas.key_secret_B := by
  refute_enter
  chase
  origin KeyB
  chase
  chase
  origin K
  chase ToB
  origin KU
  · certify_leaf
  · grind_leaf
  · grind_leaf
  · -- `ku_comb`, from `KU(?4)` and `KU(?5)`, with `comb(?4, ?5) = comb(?2, ?3)`
    rstep (.splitEq ⟨4⟩ ⟨2⟩)
    · certify_leaf
    · rstep (.splitEq ⟨5⟩ ⟨2⟩)
      · certify_leaf
      · realize
        obtain h | h := Cancellation.eq_or_eq_of_fresh ‹_› (hnv ⟨4⟩) (hnv ⟨5⟩)
          (a := nv ⟨2⟩) (b := nv ⟨3⟩) ‹_› ‹_› ‹_› <;> exact absurd h ‹_›

/-- info: 'Tamalean.Examples.UserTheory.same_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_key

/-- info: 'Tamalean.Examples.UserTheory.key_secret_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_secret_A

/-- info: 'Tamalean.Examples.UserTheory.key_secret_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms key_secret_B

end Tamalean.Examples.UserTheory
