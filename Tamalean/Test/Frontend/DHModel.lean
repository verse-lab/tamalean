module

public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.DH.Modulo
public import Tamalean.Examples.DH.Types
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Examples.DH.Types
import Tamalean.Metatheory.Theories.DHGroup.LeafAttr
meta import Tamalean.Metatheory.Theories.DHGroup.LeafAttr

/-!
# The DH model, pinned down

What the frontend generates for `dh.spthy` (`Tamalean/Examples/DH/Model.lean`): the registry, the
layers of its carrier, the attacker's axioms and the rules' validity; the equations the
model's statements are modulo (`Tamalean/Examples/DH/Modulo.lean`); and the formulas of the file's
lemmas, written out over the numbered twin for the tests that state them over another set of
traces, each the formula the reader states, renamed to positions.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.DHModel

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Examples.DH
  Tamalean.Examples.DH.Dh

/- The whole translated model is a lawful registry using the DH theory. -/
example : registry.rules = defaultAttackerRules protocolSig axioms builtinSymbols ++
    [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend, Bob_init,
      Bob_recvAndSend, Bob_recv] :=
  rfl
/- The attacker gets the theory-deconstruction rules (`d_exp`, …) of the builtin's symbols. -/
example : builtinSymbols = [Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral] := rfl
/- The carrier is Tamarin's full DH theory with the model's equations in one layer on top of it:
the destructor equations and the ground verify equation (`equationRules`).  So `E` is the union of
the three. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl
example : rtheory.equations = (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols).equations ++
    destructors.equations ++ groundRules.equations := by
  erw [rtheory, withDestructors_equations, equationRules, DestructorRules.addGround_equations,
    List.append_assoc]
/- The ground rules hold exactly the upstream equation, and nothing else. -/
example : groundRules.rules = [verifyGroundAxiom] := rfl
example : groundRules.equations =
    [(.func Fun.verify [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func Fun.pk [.metaVar ⟨1⟩]],
      .func Fun.«true» [])] := rfl
/- `verify` and `true` stay constructors: the attacker keeps `c_verify` and `c_true`. -/
example : protocolSig.isDestructor Fun.verify = false := rfl
example : protocolSig.isDestructor Fun.«true» = false := rfl
example : theorySymbols
    = ⟨Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral, by decide, by decide⟩ := rfl
example : Alice_recvAndSendRule.valid .protocol = true := rfl
example : Bob_recvAndSendRule.valid .protocol = true := rfl

/- Implicit pairing's two equations and the six upstream destructor equations, in this order, are
the attacker's `axioms`.  The ground equation is not one of them, so it gives no deconstruction
rule. -/
example : axioms.length = 8 := rfl
example : (axioms.take 2).map (·.rule) = [fstAxiom, sndAxiom] := rfl
example : extractAxiom.valid = true := rfl
example : ex5Axiom.valid = true := rfl

/- The leaf tactics get the DH group's lemma set: the carrier is a carrier of the DH group through
the layer of the model's equations, the ground one among them. -/
example : (inferInstance : Tamalean.Metatheory.Refutation.Leaf.LeafTheory registry).fact =
    (Tamalean.Metatheory.Theories.DHGroup.DHCarrier registry.theory Fun.exp Fun.mult Fun.inv Fun.one
        Fun.DH_neutral ∧ Tamalean.Metatheory.Refutation.Leaf.ACAt registry.theory Fun.mult ∧
      Std.Associative (Tamalean.Metatheory.Refutation.Leaf.opN registry.theory Fun.mult) ∧
      Std.Commutative (Tamalean.Metatheory.Refutation.Leaf.opN registry.theory Fun.mult)) := rfl
example : (inferInstance : Tamalean.Metatheory.Refutation.Leaf.LeafTheory registry).attrs =
    ["tamalean_dh", "tamalean_ac"] := rfl

/-! ## The equations the statements are modulo

`Modulo.dhE`, which `Tamalean/Examples/DH/Modulo.lean` names: the registry's own equations. -/

open Tamalean.Examples.DH.Modulo

/-- The builtin half of the carrier's rewrite theory is Tamarin's own DH theory, with its
thirteen rules; `dhE` states the builtin by the specification's axioms, which prove the same
(`Modulo.dhE_iff`). -/
example : (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols).equations
    = EquationalTheory.equations dhSyms := rfl

/-- `dhE` is exactly the equations the registry's statements are about (its theory is
`GTheory.ofRTheory rtheory`, above). -/
example : ModuloTheory.equations registry = dhE := rfl

/-- A sample of the builtin part: the axiom `exp(x, one) = x`.
Commutation of exponents alone does not give it. -/
example : ((.func Fun.exp [.metaVar ⟨0⟩, .func Fun.one []], .metaVar ⟨0⟩) :
    protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide

/-- A sample of the destructor part: `extract(sign(m, k)) = m`. -/
example : ((.func Fun.extract [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], .metaVar ⟨0⟩) :
    protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide

/-- **Every entry of the model's source table is in the completeness statements' scope**
(`SourceEntry.scopeB`), by the kernel's verdict: the two whose goals say that the application is
irreducible too, a condition as the checker writes it (`Constraint.normalShapedB`). -/
example : registry_sourceTable.map (·.scopeB registry.theory) =
      [true, true, true, true, true, true] ∧
    registry_sourceTable.map (·.goal.formulasAndSortsB) =
      [false, true, true, false, true, true] := by
  decide +kernel

/-! ## The file's lemmas, as formulas

The reader states each lemma of the file against the textbook attacker (`Dh.Lemmas`).  The tests
that state one over another set of traces (the registry's attacker, its non-redundant traces) take
its formula from here.  Each is the formula the reader states, by `rfl`, but `forward_secrecy`'s,
whose binders the file writes time point first (`All #i A B m.`) and `tamarinFormula` message
variables first: the two formulas say the same.  The reader groups `|` to the left, as Tamarin's
parser does, and the formulas here write the parentheses out. -/

section Formulas

open Tamalean.Engine.Frontend

/-- The formula of `lemma ni_agreement_init`. -/
abbrev niAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k))
          | (Ex #l. Corrupt(B) @ #l))

example : Lemmas.ni_agreement_init =
    model.Holds (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols)
      niAgreementInitFormula) := by kernel_rfl

/-- The formula of `lemma i_agreement_init`. -/
abbrev iAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (((((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii)))
          | (Ex #k. Corrupt(A) @ #k))
          | (Ex #l. Corrupt(B) @ #l))

example : Lemmas.i_agreement_init =
    model.Holds (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols)
      iAgreementInitFormula) := by kernel_rfl

/-- The formula of `lemma ni_agreement_resp`. -/
abbrev niAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k))
          | (Ex #l. Corrupt(B) @ #l))

example : Lemmas.ni_agreement_resp =
    model.Holds (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols)
      niAgreementRespFormula) := by kernel_rfl

/-- The formula of `lemma i_agreement_resp`. -/
abbrev iAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (((((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii)))
          | (Ex #k. Corrupt(A) @ #k))
          | (Ex #l. Corrupt(B) @ #l))

example : Lemmas.i_agreement_resp =
    model.Holds (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols)
      iAgreementRespFormula) := by kernel_rfl

/-- The formula of `lemma forward_secrecy`, with the message variables bound first. -/
abbrev forwardSecrecyFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B m #i.
      Secret(A, B, m) @ #i
        ==> (((not (Ex #j. K(m) @ #j))
          | (Ex #j. Corrupt(A) @ #j & #j < #i))
          | (Ex #k. Corrupt(B) @ #k & #k < #i))

/-- The formula of `lemma exec`, an exists-trace lemma, binders in the file's order. -/
abbrev execFormula : TraceFormula protocolSig :=
  .exT ⟨0⟩ <| .exT ⟨1⟩ <| .exM .msg ⟨0⟩ <| .exM .msg ⟨1⟩ <| .exM .msg ⟨2⟩ <|
    .and
      (.action (.ProtoAction .Commit
        [.const "R", .const "I", .func Fun.pair [.metaVar ⟨0⟩, .func Fun.pair [.metaVar ⟨1⟩,
          .metaVar ⟨2⟩]]]) ⟨0⟩)
      (.action (.ProtoAction .Commit
        [.const "I", .const "R", .func Fun.pair [.metaVar ⟨0⟩, .func Fun.pair [.metaVar ⟨1⟩,
          .metaVar ⟨2⟩]]]) ⟨1⟩)

example : Lemmas.exec =
    model.Sat (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols)
      execFormula) := by kernel_rfl

end Formulas

end Tamalean.Test.Frontend.DHModel
