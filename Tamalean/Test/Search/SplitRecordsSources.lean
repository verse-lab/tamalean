module

public import Tamalean.Examples.DH.Completeness
public import Tamalean.Examples.Native.WireGuard.Completeness
public import Tamalean.Core.Search.Invariant.SplitRecordsSources

/-!
# The models' premise sources number their rules' parameters without a gap

The fresh-name proof reads of the data's graph sources that each goal has every metavariable free
outside its normal-form conditions (`GraphSource.NamesOutsideNormal`), which the sources of the
scope have where the rules of the premise sources number their parameters without a gap
(`GraphScope.namesOutsideNormal`).  The frontend decides that of every rule of every model it reads
and emits the fact (`registry_paramsGapFree`); the data `certify` proves WireGuard's and
`dh.spthy`'s lemmas with then give it of their premise sources (`premiseGoals_paramsGapFree`).
The checks are the kernel's.
-/

namespace Tamalean.Test.Search.SplitRecordsSources

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

/-- `dh.spthy`'s emitted fact: its rules number their parameters without a gap. -/
example : Tamalean.Examples.DH.Dh.registry.rules.all GLawfulProtocolRule.paramsGapFreeB = true :=
  Tamalean.Examples.DH.Dh.registry_paramsGapFree

/-- WireGuard's emitted fact. -/
example : Tamalean.Examples.Native.WireGuard.registry.rules.all
    GLawfulProtocolRule.paramsGapFreeB = true :=
  Tamalean.Examples.Native.WireGuard.registry_paramsGapFree

/-- `dh.spthy`'s premise sources have rules without a gap in their parameters. -/
example : ∀ g ∈ Tamalean.Examples.DH.Completeness.D.graphSources, ∀ s lr,
    g.goal = [.node s (Node.ofSubst lr .metaVar)] → lr.paramsGapFreeB = true :=
  premiseGoals_paramsGapFree rfl Tamalean.Examples.DH.Completeness.tableScope
    Tamalean.Examples.DH.Completeness.premiseTableScope
    Tamalean.Examples.DH.Dh.registry_paramsGapFree

/-- WireGuard's premise sources have rules without a gap in their parameters. -/
example : ∀ g ∈ Tamalean.Examples.Native.WireGuard.Completeness.D.graphSources, ∀ s lr,
    g.goal = [.node s (Node.ofSubst lr .metaVar)] → lr.paramsGapFreeB = true :=
  premiseGoals_paramsGapFree rfl Tamalean.Examples.Native.WireGuard.Completeness.tableScope
    Tamalean.Examples.Native.WireGuard.registry_premiseTableScope
    Tamalean.Examples.Native.WireGuard.registry_paramsGapFree

end Tamalean.Test.Search.SplitRecordsSources
