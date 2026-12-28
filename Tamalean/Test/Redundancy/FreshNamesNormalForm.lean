module

public import Tamalean.Test.Redundancy.DeductionFresh
public import Tamalean.Test.Redundancy.GroundCriteria
meta import Tamalean.Test.Redundancy.DeductionFresh
meta import Tamalean.Test.Redundancy.GroundCriteria

/-!
# The forbidden pattern of fresh names reads normal forms

The forbidden pattern of fresh names (`kdFresh`, `kdFreshShape`) closes a context that places
`KD t` in a state, or records it as a step's conclusion, where no instance of `t` has a fresh
name.  It reads `t` after the context's definitions in open normal form (`resolveNorm`), as
Tamarin's `hasForbiddenKD` reads terms that its constraint systems keep in normal form.  A
pattern with fresh names that normalization cancels is such a `t`: under signing a valid
signature check `verify(sign(~m, ~k), ~m, pk(~k))` is `true`, and under Diffie–Hellman
`('g'^~x)^inv(~x)` is `'g'`.  Read as it stands, such a pattern has fresh names, so the pattern did not fire.  A search
that solved a premise by an output carrying one then followed a branch that no trace the
criteria keep realizes, and could run out of fuel there.  Here a `coerce` of each of them, with
its `KD` in the state, written by hand (the checker writes a node's instance in normal form), and a
step of `d_exp` whose conclusion is the second, built over an instance in normal form, are closed
by the pattern.

The checker reads a term as written, not in normal form, where `normNodeTerm` keeps it: over a
carrier structural at constructors, every term.  There a term that applies a destructor is
tested as written, which is sound but closes less: over symmetric encryption a `coerce` of
`sdec(senc('c', ~k), ~k)`, whose normal form is `'c'`, is not closed.  No search inside the
completeness statements' scope writes such a term: there neither a rule nor the lemma applies a
destructor.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Redundancy.FreshNamesNormalForm

/-! ## Under signing -/

namespace Signing

open Tamalean.Test.Redundancy.GroundCriteria.GroundSend

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- `verify(sign(?0, ?1), ?0, pk(?1))`: a valid signature check, `true` whatever `?0` and `?1`
are. -/
def checkPat : S.GTermPattern :=
  .func Fun.verify
    [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨0⟩, .func Fun.pk [.metaVar ⟨1⟩]]

/-- A logged `KU` of the check at `#0`, from a `coerce` with its `KD` in the state, where `?0` and
`?1` are fresh names. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [checkPat]⟩, Constraint.observed (.KU checkPat) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩)), .termCondition (.isFresh (.metaVar ⟨1⟩))]

/-- The pattern has fresh names as it stands, and its normal form `true` has none: `kdFresh`
closes the context. -/
example : (criteria.patterns.filter fun p => p.check (.of coerceCtx) coerceCtx).map (·.name) = ["kdFresh"] := by
  decide

end Signing

/-! ## Under Diffie–Hellman -/

namespace DH

open Tamalean.Test.Redundancy.DeductionFresh.DhFresh

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- `('g'^?0)^inv(?0)`, which is `'g'` whatever `?0` is. -/
def towerPat : S.GTermPattern :=
  .func Fun.exp [.func Fun.exp [.const "g", .metaVar ⟨0⟩], .func Fun.inv [.metaVar ⟨0⟩]]

/-- A logged `KU` of the tower at `#0`, from a `coerce` with its `KD` in the state, where `?0` is a
fresh name: written by hand, since the checker writes the instance `'g'`. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [towerPat]⟩, Constraint.observed (.KU towerPat) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩))]

/-- The checker reads the tower in normal form, `'g'`, which has no fresh name: `kdFresh` closes
the context. -/
example : (criteria.patterns.filter fun p => p.check (.of coerceCtx) coerceCtx).map (·.name) = ["kdFresh"] := by
  decide +kernel

/-- A step of `d_exp_0` on `'g'^?0` and `inv(?0)`, where `?0` is a fresh name: its instance is in
normal form, and its conclusion is `KD(('g'^?0)^inv(?0))`, which is `'g'` whatever `?0` is. -/
def dexpCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.kdTheory S Fun.exp 0 (by decide),
      [.func Fun.exp [.const "g", .metaVar ⟨0⟩], .func Fun.inv [.metaVar ⟨0⟩]]⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩))]

/-- The conclusion's normal form `'g'` has no fresh name: `kdFresh` closes the context. -/
example : (criteria.patterns.filter fun p => p.check (.of dexpCtx) dexpCtx).map (·.name) = ["kdFresh"] := by
  decide +kernel

end DH

/-! ## Over a carrier structural at constructors -/

namespace Structural

-- A model over symmetric encryption, whose carrier is structural at constructors.
tamarin_theory FreshNamesStructural
builtins: symmetric-encryption
rule Publish: [ Fr(~k) ] --> [ Out(senc('c', ~k)) ]
end

open FreshNamesStructural

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The carrier is structural at constructors, and the model's criteria, the built-in ones, have the
pattern `kdFresh` (with those of the theory's criteria, which a model without theory symbols never
meets). -/
example : registry.theory.constructorStructural = true ∧
    criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise",
      "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain"] := by
  decide

/-- `sdec(senc('c', ?0), ?0)`, whose normal form is `'c'` whatever `?0` is. -/
def decPat : S.GTermPattern :=
  .func Fun.sdec [.func Fun.senc [.const "c", .metaVar ⟨0⟩], .metaVar ⟨0⟩]

example : registry.theory.normTerm (decPat.eval fun _ => .fresh 0) = .const "c" := by decide

/-- A logged `KU` of it at `#0`, from a `coerce` with its `KD` in the state, where `?0` is a fresh
name. -/
def coerceCtx : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.coerce S, [decPat]⟩, Constraint.observed (.KU decPat) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩))]

/-- Over this carrier the checker reads the term as written, which applies a destructor, so
`kdFresh` does not close the context; nothing else does either.  This is sound, and no search in
the completeness statements' scope writes such a term. -/
example : (criteria.patterns.filter fun p => p.check (.of coerceCtx) coerceCtx).map (·.name) = [] := by
  decide

end Structural

end Tamalean.Test.Redundancy.FreshNamesNormalForm
