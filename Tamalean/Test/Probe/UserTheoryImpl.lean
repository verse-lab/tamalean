module

public import Tamalean.Test.Probe.TheoryImplModels
public import Tamalean.Examples.UserTheory.Model
meta import Tamalean.Test.Probe.TheoryImplModels

/-!
# Probe: a theory the model supplies, found from its value

The comb's value (`Comb.theory`, in a module that imports only the specification) is what the
model holds.  Its implementation is declared here, in a module of its own that imports the
engine, from the comb's existing normalizer; Lean finds it at the model's value.
-/

@[expose] public section

namespace Tamalean.Test.Probe.UserTheory

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory Tamalean.Examples.UserTheory

/-- The comb's structure of symbols, from the condition on the model's symbol. -/
def combSymbols {TSig : GTermSignature} (comb : TSig.FunSym)
    (h : ([comb].map TSig.funArity == [2]) = true) : Comb.Symbols TSig :=
  ⟨comb, by simpa using h⟩

/-- **The comb's implementation, at its value**: the existing normalizer and laws. -/
instance Comb.impl {Sig : GProtocolSignature} (comb : Sig.FunSym) : TheoryImpl (Comb.theory comb) where
  ok := [comb].map Sig.funArity == [2]
  rtheory h := Theories.NormalizedEquationalTheory.rtheory (combSymbols comb h)
  equationalEq_iff h s t := SplitAttacker.equationalEq_iff_of_mem
    (Theories.NormalizedEquationalTheory.rtheory_equations (combSymbols comb h)) s t
  composable h := Theories.NormalizedEquationalTheory.composable (combSymbols comb h)
  layerAtomsClosed h := Theories.NormalizedEquationalTheory.layerAtomsClosed (combSymbols comb h)
  leafUnion? := some comb
  leafUnion_unionAt h u hu :=
    Theories.NormalizedEquationalTheory.leafUnion_unionAt (combSymbols comb h) u hu

/-- Found at the model's value. -/
example : TheoryImpl (Comb.theory (Sig := CombKey.protocolSig) .comb) := inferInstance

/-- And through the model's list. -/
example : ((Models.ModelTheories.impls (ts := CombKey.model.theories)
    (self := model_theories% CombKey.model)).map (·.1)) =
    [Comb.theory (Sig := CombKey.protocolSig) .comb] := rfl

end Tamalean.Test.Probe.UserTheory
