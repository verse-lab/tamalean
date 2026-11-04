module

public import Tamalean.Test.Redundancy.DeductionFresh
public import Tamalean.Test.Redundancy.GroundCriteria
meta import Tamalean.Test.Redundancy.DeductionFresh
meta import Tamalean.Test.Redundancy.GroundCriteria

/-!
# The forbidden pattern of fresh names reads normal forms

The forbidden pattern of fresh names (`kdFresh`, `kdFreshShape`) closes a context that places
`KD t` in a state, or records it as a step's conclusion, where no instance of `t` has a fresh
name.  It reads `t`'s open normal form after the context's definitions, as Tamarin's
`hasForbiddenKD` reads terms that its constraint systems keep in normal form.  A pattern with fresh
names that normalization cancels is such a `t`: under signing a valid signature check
`verify(sign(~m, ~k), ~m, pk(~k))` is `true`, and under Diffie–Hellman `('g'^~x)^inv(~x)` is
`'g'`.  Read as it stands, such a pattern has fresh names, so the pattern did not fire.  A search
that solved a premise by an output carrying one then followed a branch that no trace the
criteria keep realizes, and could run out of fuel there.  Here a `coerce` of each of them, with its
`KD` in the state, is closed by the pattern.
-/

public section

open Tamalean.Core Tamalean.Core.Refutation.Checker

namespace Tamalean.Test.Redundancy.FreshNamesNormalForm

/-! ## Under signing -/

namespace Signing

open Tamalean.Test.Redundancy.GroundCriteria.GroundSend

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- `verify(sign(?0, ?1), ?0, pk(?1))`: a valid signature check, `true` whatever `?0` and `?1`
are. -/
def checkPat : S.GTermPattern :=
  .func .verify [.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨0⟩, .func .pk [.metaVar ⟨1⟩]]

/-- A logged `KU` of the check at `#0`, from a `coerce` with its `KD` in the state, where `?0` and
`?1` are fresh names. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [checkPat]⟩, Constraint.observed (.KU checkPat) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩)), .termCondition (.isFresh (.metaVar ⟨1⟩))]

/-- The pattern has fresh names as it stands, and its normal form `true` has none: `kdFresh`
closes the context. -/
example : (criteria.patterns.filter fun p => p.check coerceCtx).map (·.name) = ["kdFresh"] := by
  decide

end Signing

/-! ## Under Diffie–Hellman -/

namespace DH

open Tamalean.Test.Redundancy.DeductionFresh.DhFresh

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- `('g'^?0)^inv(?0)`, which is `'g'` whatever `?0` is. -/
def towerPat : S.GTermPattern :=
  .func .exp [.func .exp [.const "g", .metaVar ⟨0⟩], .func .inv [.metaVar ⟨0⟩]]

/-- A logged `KU` of the tower at `#0`, from a `coerce` with its `KD` in the state, where `?0` is a
fresh name. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [towerPat]⟩, Constraint.observed (.KU towerPat) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩))]

/-- Its normal form `'g'` has no fresh name: `kdFresh` closes the context. -/
example : (criteria.patterns.filter fun p => p.check coerceCtx).map (·.name) = ["kdFresh"] := by
  decide +kernel

end DH

end Tamalean.Test.Redundancy.FreshNamesNormalForm
