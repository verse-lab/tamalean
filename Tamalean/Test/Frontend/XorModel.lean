module

public import Tamalean.Examples.Xor.Model
public import Tamalean.Examples.Xor.Properties
meta import Tamalean.Examples.Xor.Model
meta import Tamalean.Examples.Xor.Properties
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The LAK06 model, pinned down

What the frontend generates for `LAK06.spthy` (`Tamalean/Examples/Xor/Model.lean`): the attacker's
theory rules, the carrier and its equations, the axioms and the rules' metavariables; and what
the property DSL makes of two of its lemmas (`Tamalean/Examples/Xor/Properties.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.XorModel

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Examples.Xor
  Tamalean.Examples.Xor.LAK06

/-- The KD-side theory rules are Tamarin's two `d_xor` rules, one per argument position
(`zero` is 0-ary and has none). -/
example : (AttackerRules.kdTheoryRules protocolSig builtinSymbols).map (·.rule.name)
    = ["d_xor_0", "d_xor_1"] := by decide

/-- The carrier: the xor rewrite theory with the two projections layered on top. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl

example : rtheory.equations
    = (Tamalean.Metatheory.Theories.Xor.rtheory Fun.xor Fun.zero).equations
        ++ destructors.equations := rfl

/-- The statements' equations, in the order of the model's theories: the two projections (pairing
comes first), then xor's (AC, unit, nilpotence). -/
example : ModuloTheory.equations registry = destructors.equations
    ++ (Tamalean.Metatheory.Theories.Xor.rtheory Fun.xor Fun.zero).equations := rfl

example : axioms.map (·.rule) = [fstAxiom, sndAxiom] := rfl

/-- The metavariable order the frontend assigned (first occurrence: premises, actions,
conclusions): `tag1` is `k ?0, r1 ?1, r0 ?2`; `acceptreader` is `k ?0, r0 ?1, r1 ?2`;
`accepttag` is `k ?0, r1 ?1, r0 ?2`. -/
example : tag1Rule.params.length = 3 ∧ acceptreaderRule.params.length = 3 ∧
    accepttagRule.params.length = 3 := ⟨rfl, rfl, rfl⟩

/-! ## The statements are the modulo-`E` ones

A lemma is the model's statement `model.Holds φ`,
against the textbook attacker, with `φ` the formula as written. -/

example : Properties.helpingSecrecy = model.Holds
    (.allM .msg ⟨0⟩ <| .allT ⟨0⟩ <|
      .imp (.action (.ProtoAction .Create [.metaVar ⟨0⟩]) ⟨0⟩)
           (.neg (.exT ⟨1⟩ (.action (.K (.metaVar ⟨0⟩)) ⟨1⟩)))) := rfl

example : Properties.noninjectiveagreementREADER =
    model.Holds
    (.allM .msg ⟨0⟩ <| .allT ⟨0⟩ <|
      .imp (.action (.ProtoAction .Commit [.func ModelFun.pair [.const "R",
              .func ModelFun.pair [.const "T", .metaVar ⟨0⟩]]]) ⟨0⟩)
           (.exT ⟨1⟩ (.action (.ProtoAction .Running [.func ModelFun.pair [.const "R",
              .func ModelFun.pair [.const "T", .metaVar ⟨0⟩]]]) ⟨1⟩))) := rfl

end Tamalean.Test.Frontend.XorModel
