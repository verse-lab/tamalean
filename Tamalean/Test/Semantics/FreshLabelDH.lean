module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# `dh.spthy`: the built-in `Fresh` label of the `fr` rule

The attacker's `fr` rule logs the built-in action `GAction.Fresh`, and trace validity
(`GDetailedTrace.FreshUnique`) is stated on that label, where Tamarin states uniqueness of
fresh names on rule instances (constraint rule DG4).  Both are deliberate differences from
Tamarin (`LIMITATIONS.md`, §3.1).  The model of `dh.spthy`, over Tamarin's full DH theory,
passes the registry check `frFromFreshB` by `decide`, so on its traces the two readings of
freshness coincide, and its lemmas mean what they mean in Tamarin.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.FreshLabelDH

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH.Dh

/-- The model passes the registry check: only `fr` concludes `Fr` or logs the built-in
`Fresh`. -/
theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

/-- On the model's traces, trace validity (two steps logging the same built-in `Fresh t` are one
step) is Tamarin's DG4 (two steps concluding the same `Fr t` are one step). -/
theorem freshUnique_iff_freshInstanceUnique {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) : dt.FreshUnique ↔ dt.FreshInstanceUnique :=
  registry.freshUnique_iff_freshInstanceUnique frFromFresh htr

end Tamalean.Test.Semantics.FreshLabelDH
