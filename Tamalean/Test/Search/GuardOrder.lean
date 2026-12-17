module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# Equation guards in either order: the model of tamarin-prover #1010 and tamarin-rs #60

`spthy/guard_order.spthy` has one rule, `P`, which logs `A()` and `B('c')` at one step, and two
lemmas that differ only in the order of the equations in their conclusion:

    in_order:     All #i. A() @ #i ==> Ex x y z #j. B(x) @ #j & y = x & z = x & y = z
    out_of_order: All #i. A() @ #i ==> Ex x y z #j. B(x) @ #j & y = z & y = x & z = x

Both are true: the step of `P` that logs `A()` at `#i` also logs `B('c')` at `#i`, so
`x = y = z = 'c'` and `#j = #i` satisfy the conclusion of both.

In the negation of `out_of_order`, the universal `∀x y z #j. ¬B(x) @ #j ∨ y ≠ z ∨ y ≠ x ∨ z ≠ x`
has `y = z` as its first equation guard, and `B(x)` binds neither of its sides.  The
saturation's matcher reads the equation guards in passes (`Search.matchEqGuards`): the first pass
leaves `y = z` and binds `y` and `z` by the two equations after it, the second reads `y = z`.  So
the saturation takes the instance at `x = y = z = 'c'`, and `certify` proves both lemmas.
`SolvedFormulas.lean` (`SolvedGuardOrder`) has a larger model of the same case.
-/

@[expose] public section

namespace Tamalean.Test.Search

tamarin_theory_file "../Spthy/spthy/guard_order.spthy"

namespace GuardOrder

example : Lemmas.in_order := by certify

example : Lemmas.out_of_order := by certify

end GuardOrder

end Tamalean.Test.Search
