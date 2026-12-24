module

public import Tamalean.Test.Probe.TheoryImpl
public import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Probe.TheoryImpl

/-!
# Probe: instances found at the frontend's models

The models of `Test/Frontend/Builtins.lean` (one builtin each, with pairing's equations as a
second theory) hold only the specification's values.  Lean finds the engine's implementation of
their base theory by instance resolution, and the carrier built through it is the frontend's
(`rfl`).
-/

@[expose] public section

namespace Tamalean.Test.Probe.Models

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory Tamalean.Test.Frontend.Builtins

/-! ## Check 2: instance resolution at a model's values -/

example : TheoryImpl (Spec.Theories.Xor.theory (Sig := FbXor.protocolSig) .xor .zero) := inferInstance
example : TheoryImpl (Spec.Theories.DHGroup.theory (Sig := FbDHG.protocolSig) .exp .mult .inv .one
    .DH_neutral) := inferInstance
example : TheoryImpl (Spec.Theories.Multiset.theory (Sig := FbMset.protocolSig) FbMset.Fun.mun) :=
  inferInstance

/-! ## Check 5 (i): a class over the model's list of theories

A layer (`SplitAttacker.isLayer`: destructor and ground equations) needs no implementation of its
own: the split attacker puts its rules on top of the base theories.  Every other theory needs one.
-/

/-- A theory of a model: a layer, or a theory with an implementation. -/
class ModelTheory {Sig : GProtocolSignature} (T : Theory Sig) where
  /-- whether it is a layer -/
  layer : Bool
  /-- the implementation of a theory that is no layer -/
  impl? : Option (TheoryImpl T)

instance {Sig : GProtocolSignature} (T : Theory Sig) [i : TheoryImpl T] : ModelTheory T :=
  ⟨false, some i⟩

/-- A theory written in place (`{ symbols, equations }`): taken as a layer, which the model's
check `SplitAttacker.wellKinded` decides. -/
instance {Sig : GProtocolSignature} (s : List Sig.FunSym) (eqs : Equations Sig.toGTermSignature) :
    ModelTheory (Theory.mk s eqs []) :=
  ⟨true, none⟩

/-- **The theories of a model**, each a layer or implemented. -/
class ModelTheories {Sig : GProtocolSignature} (ts : List (Theory Sig)) : Type where
  /-- the implementations of the base theories, in order -/
  impls : List ((T : Theory Sig) × TheoryImpl T)

instance {Sig : GProtocolSignature} : ModelTheories ([] : List (Theory Sig)) := ⟨[]⟩

instance {Sig : GProtocolSignature} (T : Theory Sig) (ts : List (Theory Sig)) [m : ModelTheory T]
    [r : ModelTheories ts] : ModelTheories (T :: ts) :=
  ⟨(m.impl?.map fun i => ⟨T, i⟩).toList ++ r.impls⟩

/-- At the list as the frontend writes it. -/
example : ModelTheories FbXor.model.theories :=
  inferInstanceAs (ModelTheories [Spec.Theories.Xor.theory (Sig := FbXor.protocolSig) .xor .zero,
    { symbols := [.fst, .pair, .snd]
      equations := [(.func .fst [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], .metaVar ⟨0⟩),
        (.func .snd [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], .metaVar ⟨1⟩)] }])

/-! ## Check 5 (ii): a function that reads the model's list and asks for each instance -/

open Lean Meta Elab Term in
/-- `model_theories% M`: the `ModelTheories` instance of `M.theories`, from the list `M.theories`
unfolds to, each theory's instance found by instance resolution. -/
elab "model_theories% " m:term : term => do
  let M ← elabTerm m none
  let ts ← mkAppM ``Tamalean.Spec.Model.theories #[← mkAppM ``Tamalean.Spec.DYModel.toModel #[M]]
  -- the list the model holds, a literal after unfolding `M`
  let mut elems : Array Expr := #[]
  let mut e ← whnfD ts
  while e.isAppOfArity ``List.cons 3 do
    elems := elems.push e.appFn!.appArg!
    e ← whnfD e.appArg!
  unless e.isAppOfArity ``List.nil 1 do
    throwError "model_theories%: `{ts}` does not unfold to a list"
  let lit ← mkListLit (← inferType elems[0]!) elems.toList
  let inst ← synthInstance (← mkAppM ``ModelTheories #[lit])
  -- `M.theories` is the literal by unfolding
  mkExpectedTypeHint inst (← mkAppM ``ModelTheories #[ts])

example : ModelTheories FbXor.model.theories := model_theories% FbXor.model
example : ModelTheories FbDHG.model.theories := model_theories% FbDHG.model
example : ModelTheories FbMset.model.theories := model_theories% FbMset.model

/-- The base theories the instance found: xor's, and no other. -/
example : ((model_theories% FbXor.model : ModelTheories FbXor.model.theories).impls.map
    (·.1)) = [Spec.Theories.Xor.theory (Sig := FbXor.protocolSig) .xor .zero] := rfl

/-! ## Check 5/6: the carrier through the instance is the frontend's -/

section Xor
open FbXor

/-- xor's rewrite theory, as instance resolution finds it at the model's value. -/
abbrev base : RTheory protocolSig.toGTermSignature :=
  TheoryImpl.rtheory (T := Spec.Theories.Xor.theory (Sig := protocolSig) .xor .zero) rfl

/-- The model's rewrite theory through the instance: the frontend's `rtheory`. -/
def rtheory' : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors base destructors (TheoryImpl.composable _) ⟨by decide, by decide, by decide⟩

example : rtheory' = rtheory := rfl

/-- **The normalizer decides the model's equations**, with the base theory's law from the
instance (`TheoryImpl.hbase`) in place of the frontend's per-builtin proof. -/
theorem isNormalizingFor' :
    Normalization.IsNormalizingFor model.equations (GTheory.ofRTheory rtheory').normTerm :=
  SplitAttacker.isNormalizingFor_equations model model_wellKinded
    (TheoryImpl.hbase (T := Spec.Theories.Xor.theory (Sig := protocolSig) .xor .zero) model rfl rfl)
    (fun s t => (GTheory.ofRTheory_termEq_iff rtheory' s t).symm)

end Xor

section DHG
open FbDHG

abbrev baseDH : RTheory protocolSig.toGTermSignature :=
  TheoryImpl.rtheory (T := Spec.Theories.DHGroup.theory (Sig := protocolSig) .exp .mult .inv .one
    .DH_neutral) (by decide)

def rtheoryDH' : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors baseDH destructors (TheoryImpl.composable _)
    ⟨by decide, by decide, by decide⟩

example : rtheoryDH' = rtheory := rfl

theorem isNormalizingForDH' :
    Normalization.IsNormalizingFor model.equations (GTheory.ofRTheory rtheoryDH').normTerm :=
  SplitAttacker.isNormalizingFor_equations model model_wellKinded
    (TheoryImpl.hbase (T := Spec.Theories.DHGroup.theory (Sig := protocolSig) .exp .mult .inv .one
      .DH_neutral) model rfl (by decide))
    (fun s t => (GTheory.ofRTheory_termEq_iff rtheoryDH' s t).symm)

end DHG

end Tamalean.Test.Probe.Models
