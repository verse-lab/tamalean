module

public import Tamalean.Examples.UserTheory.Model
meta import Tamalean.Examples.UserTheory.Model

/-!
# The lemmas of `comb_key.spthy`, modulo the theory of `comb`

The model has no redundancy criteria (none of the built-in ones covers a commutative symbol), so
`same_key` is proved by a trace, and `key_secret_A` and `key_secret_B` over every trace.

`key_secret_A` and `key_secret_B` are proved by the search alone.  The carrier records `comb` as a
union (`GTheory.unions`, from the theory's `leafUnion?`), so the search matches the equation
`comb(x, y) = comb(~na, ~nb)` of the construction from `KU(x)` and `KU(y)`: two cases, one per way
to distribute `~na` and `~nb` over `x` and `y`; and the sort closers refute a `comb(…)` sorted as a
name.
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
  certify_all_traces

/-- **`lemma key_secret_B`**, over every trace:

    All key #i. KeyB(key) @ #i ==> (not (Ex #j. K(key) @ #j)) | (Ex n #r. Reveal(n) @ #r)
-/
theorem key_secret_B : Lemmas.key_secret_B := by
  certify_all_traces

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
