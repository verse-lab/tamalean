module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Special fact names in any capitalization

Tamarin's parser compares a fact's name in upper case: `OUT(t)`, `In(t)`, `FR(t)` are its
network and fresh facts, and `Ku(t)`, `KD(t)`, `DED(t)` the attacker's (`mkProtoFact`,
`lib/theory/src/Theory/Text/Parser/Fact.hs:56–62`).  Both front ends recognized only `Out`, `In`
and `Fr`, so `OUT(t)` was a protocol fact that never reached the network.  `certify` then proved
the secrecy lemma `secret` of `special_fact_case.spthy`, which Tamarin falsifies.

`special_fact_case.spthy`, through `tamarin-prover` 1.12.0: all wellformedness checks succeed,
`secret` and `known` are falsified, and `leak` and `got` are verified.

A protocol rule may not use the attacker's facts, in any capitalization, nor log `Out`, `In` or
`Fr` as an action: Tamarin's wellformedness check reports both (`reservedFactNameRules'`,
`lib/theory/src/Theory/Tools/Wellformedness.hs:606–626`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.SpecialFacts

open Tamalean.Metatheory Tamalean.Engine

tamarin_theory_file "../Spthy/spthy/special_fact_case.spthy" restating_non_redundant [known]

namespace SpecialFactCase

/-- `rule Send: [ FR(~s) ] --[ Sec(~s) ]-> [ OUT(~s) ]`: the fresh and the network fact. -/
example : SendRule =
    { name := "Send", params := [⟨0⟩]
      premises := [.Fr (.metaVar ⟨0⟩)]
      actions := [.ProtoAction .Sec [.metaVar ⟨0⟩]]
      conclusions := [.Out (.metaVar ⟨0⟩)]
      sideConditions := [.isFresh (.metaVar ⟨0⟩)] } := rfl

/-- `rule Recv: [ IN(x) ] --[ Got(x) ]-> [ ]`: the network fact. -/
example : RecvRule =
    { name := "Recv", params := [⟨0⟩]
      premises := [.In (.metaVar ⟨0⟩)]
      actions := [.ProtoAction .Got [.metaVar ⟨0⟩]]
      conclusions := []
      sideConditions := [] } := rfl

/-- `Ku(s) @ j` in a lemma is the attacker's `KU(s)`, and so the command names the layer of
`known`: the model's non-redundant traces, Tamarin's reading. -/
example : Lemmas.known =
    ModuloTheory.HoldsNonRedundant registry
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩
        (.imp (.action (.ProtoAction .Sec [.metaVar ⟨0⟩]) ⟨0⟩)
          (.neg (.exT ⟨1⟩ (.action (.KU (.metaVar ⟨0⟩)) ⟨1⟩)))))) := rfl

theorem leak : Lemmas.leak := by certify

theorem got : Lemmas.got := by certify

end SpecialFactCase

/-! ## The embedded syntax -/

tamarin_theory EmbeddedCase
rule Send: [ FR(~s) ] --[ Sec(~s) ]-> [ OUT(~s) ]
end

example : EmbeddedCase.SendRule =
    { name := "Send", params := [⟨0⟩]
      premises := [.Fr (.metaVar ⟨0⟩)]
      actions := [.ProtoAction .Sec [.metaVar ⟨0⟩]]
      conclusions := [.Out (.metaVar ⟨0⟩)]
      sideConditions := [.isFresh (.metaVar ⟨0⟩)] } := rfl

/-! ## What a rule may not use -/

/--
error: tamarin_theory: `Ku` is a reserved fact name (the attacker's knowledge); a protocol rule may not use it
-/
#guard_msgs in
tamarin_theory ReservedKu
rule R: [ Ku(x) ] --> [ ]
end

/--
error: tamarin_theory: `DED` is a reserved action name (the attacker's knowledge); a protocol rule may not use it
-/
#guard_msgs in
tamarin_theory ReservedDed
rule R: [ In(x) ] --[ DED(x) ]-> [ ]
end

/--
error: tamarin_theory: `OUT` is Tamarin's built-in fact `Out`, which a rule may not log as an action (its wellformedness check reports this)
-/
#guard_msgs in
tamarin_theory ActionOut
rule R: [ Fr(~k) ] --[ OUT(~k) ]-> [ ]
end

/--
error: tamarin_theory: `OUT` is the linear built-in fact `Out`; `!OUT` is not allowed
-/
#guard_msgs in
tamarin_theory PersistentOut
rule R: [ Fr(~k) ] --> [ !OUT(~k) ]
end

/--
error: tamarin_theory: `OuT` in a rule's premise; Tamarin allows `Out` only in conclusions (its wellformedness check rejects this)
-/
#guard_msgs in
tamarin_theory PremiseOut
rule R: [ OuT(x) ] --> [ ]
end

end Tamalean.Test.Frontend.SpecialFacts
