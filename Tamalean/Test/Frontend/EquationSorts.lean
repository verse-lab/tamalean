module

public import Tamalean.Core
meta import Tamalean.Core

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

namespace Tamalean.Test.Frontend.EquationSorts

open Tamalean.Core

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

end Tamalean.Test.Frontend.EquationSorts
