/-
Third-party content: WireGuard's oracle, as `Tamalean/Examples/Native/WireGuard/Oracle.lean` ports
it, over this variant's registry.
Origin: wireguard/model/wireguard.oracle of
https://github.com/viperproject/protocol-verification-refinement at commit
99938516dfd3612fbb6ec25d43ea88d06822453e (the file last changed in commit 9e637bd), the
artifact of Arquint et al., "Sound Verification of Security Protocols: From Design to
Interoperable Implementations", IEEE S&P 2023.
Copyright: the source names no copyright holder.
Licence: Mozilla Public License 2.0, the licence of the source.
Changed for Tamalean (2026-12-22): ported to Lean, over the additive variant's registry.
SPDX-License-Identifier: MPL-2.0
-/
module

public import Tamalean.Examples.Native.WireGuardAdditive.Model
meta import Tamalean.Examples.Native.WireGuardAdditive.Model

/-!
# WireGuard's oracle, over the additive variant

The lines of `wireguard.oracle` as `Examples/Native/WireGuard/Oracle.lean` reads them, which
documents them, applied to this variant's registry.  The proofs here are ranked by it, as
WireGuard's are.  The lines are repeated, not imported: importing WireGuard's oracle would build
WireGuard's model too.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.WireGuardAdditive.WireGuard

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.TamarinRanking

/-- **`wireguard.oracle`'s lines**, as `Examples.Native.WireGuard.oracleLines`: for the lemma
`sources`, a goal gets the priority of the first line that matches it; for every other lemma
none. -/
def oracleLines : List (GoalPattern × Nat) :=
  [(.lastOrdering, 95),             -- `.*last.*`
   (.kuOf "format4", 90),           -- `.*KU. format4.*`
   (.action "SendSIDR", 85),        -- `.*SendSIDR.*`
   (.action "SendSIDI", 85),        -- `.*SendSIDI.*`
   (.premiseWith "Init_3", 80),     -- `.*Init_3.*`
   (.premiseWith "Resp_3", 80)]     -- `.*Resp_3.*`

/-- **WireGuard's oracle over this registry**: Tamarin's `O` with `wireguard.oracle`, the goals
the oracle ranks first, the others in the order of Tamarin's smart ranking. -/
def oracle : Heuristic protocolSig :=
  (Heuristic.tamarinSmart registry
    (oracle := some (GoalOracle.ofLines "sources" oracleLines))).withName "WireGuard's oracle"

end Tamalean.Examples.Native.WireGuardAdditive.WireGuard
