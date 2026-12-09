module

public import Tamalean.Examples.DH.Completeness
public import Tamalean.Examples.WireGuard.Completeness
public import Tamalean.Core.Search.Invariant.SplitRecordsSources

/-!
# The models' graph sources name every goal metavariable outside a normal-form condition

The fresh-name proof reads of the data's graph sources that each goal has every metavariable free
in a constraint other than a normal-form condition (`GraphSource.NamesOutsideNormal`, decided by
`GraphSource.namesOutsideNormalB`): then a case of a source at a use the check accepts names below
the supply only the using context's free metavariables (`GraphSource.caseAt_freeMetas_of_goalAt`),
and every recorded split holds at every leaf the search reaches
(`SearchReachable.splitsHeld_of_sources`).  The data `certify` proves WireGuard's and
`dh.spthy`'s lemmas with have it, for the lemmas after `sources` (`D`) and for the step cases of
the lemmas proved by induction (`Dc`).  The checks are the kernel's.
-/

namespace Tamalean.Test.Search.SplitRecordsSources

open Tamalean.Core.Refutation.Checker

/-- `dh.spthy`'s data have graph sources: the check below reads them. -/
example : Tamalean.Examples.DH.Completeness.D.graphSources ≠ [] := by decide +kernel

example : Tamalean.Examples.DH.Completeness.D.graphSources.all
    GraphSource.namesOutsideNormalB = true := by decide +kernel

example : Tamalean.Examples.DH.Completeness.Dc.graphSources.all
    GraphSource.namesOutsideNormalB = true := by decide +kernel

/-- WireGuard's data have graph sources: the check below reads them. -/
example : Tamalean.Examples.WireGuard.Completeness.D.graphSources ≠ [] := by decide +kernel

example : Tamalean.Examples.WireGuard.Completeness.D.graphSources.all
    GraphSource.namesOutsideNormalB = true := by decide +kernel

example : Tamalean.Examples.WireGuard.Completeness.Dc.graphSources.all
    GraphSource.namesOutsideNormalB = true := by decide +kernel

end Tamalean.Test.Search.SplitRecordsSources
