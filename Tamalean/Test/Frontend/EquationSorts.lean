module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# Sort markers in equations are errors

Tamarin reads a sort marker on a variable of an equation (`~x` fresh, `$x` public: `equations`
reads both sides with `llitNoPub`, whose `msgvar` takes a sort,
`lib/theory/src/Theory/Text/Parser/Signature.hs:246`, `Term.hs:56–57`), and the equation then
applies only where that variable is a name of that sort.  Tamalean's equations carry no sorts.
Both front ends dropped the marker, so the equation held for every message there: over
`err_eq_sort.spthy`, `certify` proved the exists-trace lemma `leak`, which Tamarin falsifies
(through `tamarin-prover` 1.12.0: all wellformedness checks succeed, `secret` is verified and
`leak` falsified, since `~k` is no public name).  Sorted equation variables are now an error.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.EquationSorts

open Tamalean.Metatheory Tamalean.Engine

/--
error: ../Spthy/spthy/err_eq_sort.spthy:4:16: tamarin_theory: `$x` in an equation: sorted equation variables are not supported.  Tamarin applies the equation only where `x` is a public name, but Tamalean's equations carry no sorts, so it would hold for every message in its place
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_eq_sort.spthy"

/--
error: tamarin_theory: `$x` in an equation: sorted equation variables are not supported.  Tamarin applies the equation only where `x` is a public name, but Tamalean's equations carry no sorts, so it would hold for every message in its place
-/
#guard_msgs in
tamarin_theory SortedPublic
functions: f/2
equations: f($x, y) = y
rule R: [ In(x) ] --> [ Out(x) ]
end

/--
error: tamarin_theory: `~k` in an equation: sorted equation variables are not supported.  Tamarin applies the equation only where `k` is a fresh name, but Tamalean's equations carry no sorts, so it would hold for every message in its place
-/
#guard_msgs in
tamarin_theory SortedFresh
functions: g/2, f/1
equations: f(g(~k, y)) = y
rule R: [ In(x) ] --> [ Out(x) ]
end

/-! ## A builtin's symbol in an equation

Tamarin rejects a name it reserves for its builtins (`exp`, `mult`, `inv`, `one`, `xor`, …) in an
equation, applied or not, with "is a reserved function name for builtins" (`reservedBuiltins`,
`naryOpApp`, `lib/theory/src/Theory/Text/Parser/Term.hs:73–91`), and does not read the builtins'
infix operators there.  The reader failed later, with an internal `decide` error.  Through
`tamarin-prover` 1.12.0 stops on `err_eq_builtin.spthy` with the message that `"inv"` is a
reserved function name for builtins. -/

/--
error: ../Spthy/spthy/err_eq_builtin.spthy:5:14: tamarin_theory: `inv` in an equation: it is a reserved function name for builtins, which Tamarin rejects in an equation
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_eq_builtin.spthy"

/--
error: tamarin_theory: `^` in an equation: `exp` is a builtin's symbol, which Tamarin does not read in an equation
-/
#guard_msgs in
tamarin_theory InfixInEquation
builtins: diffie-hellman
functions: f/1
equations: f(x ^ y) = x
rule R: [ In(x) ] --> [ Out(x) ]
end

end Tamalean.Test.Frontend.EquationSorts
