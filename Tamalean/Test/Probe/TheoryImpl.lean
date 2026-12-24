module

public import Tamalean.Metatheory.Theories.NormalizedEquationalTheory
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Metatheory.Theories.Multiset
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.SplitAttacker.Checks
public import Tamalean.Metatheory.Proof.Invariants.ACLayerAtoms

/-!
# Probe: the engine's implementation of a theory, found from the theory's value

The engine's data and laws for a theory, indexed by the specification's value `T` itself
(`TheoryImpl T`), so that Lean finds them by instance resolution at a model's theories: no
structure of symbols at the use site and no `theory_eq` link.  `ok` is what the engine needs of
the model's symbols (arities, distinctness), decided at a model; the laws hold under it.
-/

@[expose] public section

namespace Tamalean.Test.Probe

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

/-- **The engine's implementation of the theory `T`**: a rewrite theory whose equations prove
what `T`'s prove, and the laws the frontend's emitters take, under the condition `ok`. -/
class TheoryImpl {Sig : GProtocolSignature} (T : Theory Sig) where
  /-- what the engine needs of the model's symbols, decided at a model -/
  ok : Bool := true
  /-- the theory as a rewrite theory modulo AC, with its certified normalizer -/
  rtheory [Destructors Sig.toGTermSignature] : ok = true → RTheory Sig.toGTermSignature
  /-- its equations prove what the theory's prove -/
  equationalEq_iff [Destructors Sig.toGTermSignature] (h : ok = true) (s t : Sig.GTerm) :
    EquationalEq (rtheory h).equations s t ↔ EquationalEq T.equations s t
  /-- a model's destructor equations go on top of it (`RTheory.withDestructors`) -/
  composable [Destructors Sig.toGTermSignature] (h : ok = true) : (rtheory h).Composable
  /-- the layer-atom law -/
  layerAtomsClosed [Destructors Sig.toGTermSignature] (h : ok = true) :
    LayerAtomsClosed (fun f => !(rtheory h).isOpaque f) (rtheory h).top
  /-- a symbol at which the rewrite theory is a union; none by default -/
  leafUnion? : Option Sig.FunSym := none
  /-- `leafUnion?`'s symbol is a union -/
  leafUnion_unionAt [Destructors Sig.toGTermSignature] (h : ok = true) (u : Sig.FunSym) :
    leafUnion? = some u → (rtheory h).UnionAt u := by
    intro _ _ _ h
    cases h

namespace TheoryImpl

variable {Sig : GProtocolSignature} {T : Theory Sig} [TheoryImpl T]
  [Destructors Sig.toGTermSignature]

/-- The swap law, from composability. -/
theorem swapAtEach (h : ok T = true) : (rtheory h).SwapAtEach := (composable h).swapAtEach

/-- **The base equations of a model with one base theory `T`**, what
`SplitAttacker.isNormalizingFor_equations` asks of the rewrite theory under the model's layer. -/
theorem hbase (M : DYModel Sig) (hM : SplitAttacker.baseEquations M = T.equations)
    (h : ok T = true) (s t : Sig.GTerm) :
    EquationalEq (rtheory h).equations s t ↔ EquationalEq (SplitAttacker.baseEquations M) s t := by
  rw [hM]; exact equationalEq_iff h s t

end TheoryImpl

/-! ## The builtins' instances, from the engine's existing ones -/

/-- **xor**: the engine's rewrite theory takes the two symbols and needs nothing of them; its
equations are the specification's (`rfl`). -/
instance Xor.impl {Sig : GProtocolSignature} (xor zero : Sig.FunSym) :
    TheoryImpl (Spec.Theories.Xor.theory xor zero) where
  rtheory _ := Theories.Xor.rtheory xor zero
  equationalEq_iff _ _ _ := .rfl
  composable _ := Theories.Xor.rtheory_composable xor zero
  layerAtomsClosed _ := Theories.Xor.rtheory_layerAtomsClosed xor zero

/-- **Multiset**: AC at the union, a union. -/
instance Multiset.impl {Sig : GProtocolSignature} (mun : Sig.FunSym) (h : Sig.funArity mun = 2) :
    TheoryImpl (Spec.Theories.Multiset.theory mun h) where
  rtheory _ := RTheory.ofAC (AC.acSpec₁ mun)
  equationalEq_iff _ _ _ := .rfl
  composable _ := AC.ofAC_composable _
  layerAtomsClosed _ := AC.ofAC_layerAtomsClosed _
  leafUnion? := some mun
  leafUnion_unionAt _ _ h := by
    cases h
    exact Theories.Multiset.unionAt mun

/-- What the engine's DH group needs of the model's five symbols: distinct, with their arities. -/
def DHGroup.okB {TSig : GTermSignature} (exp mult inv one neutral : TSig.FunSym) : Bool :=
  decide [exp, mult, inv, one, neutral].Nodup &&
    [exp, mult, inv, one, neutral].map TSig.funArity == [2, 2, 1, 0, 0]

/-- The engine's structure of the DH group's symbols, built from the condition. -/
def DHGroup.symbolsOf {TSig : GTermSignature} (exp mult inv one neutral : TSig.FunSym)
    (h : DHGroup.okB exp mult inv one neutral = true) : Engine.Theories.DHGroup.Symbols TSig where
  exp := exp
  mult := mult
  inv := inv
  one := one
  neutral := neutral
  distinct := by simp only [DHGroup.okB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  arities := by simp only [DHGroup.okB, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

/-- **The DH group**: the engine's rewrite theory (Tamarin's rules), which proves what the
specification's axioms prove (`DHGroup.equationalEq_iff_spec`). -/
instance DHGroup.impl {Sig : GProtocolSignature} (exp mult inv one neutral : Sig.FunSym) :
    TheoryImpl (Spec.Theories.DHGroup.theory exp mult inv one neutral) where
  ok := DHGroup.okB exp mult inv one neutral
  rtheory h := Theories.DHGroup.rtheory (DHGroup.symbolsOf exp mult inv one neutral h)
  equationalEq_iff h s t := Theories.DHGroup.equationalEq_iff_spec (DHGroup.symbolsOf _ _ _ _ _ h) s t
  composable h := Theories.DHGroup.rtheory_composable (DHGroup.symbolsOf _ _ _ _ _ h)
  layerAtomsClosed h := Theories.DHGroup.rtheory_layerAtomsClosed (DHGroup.symbolsOf _ _ _ _ _ h)

end Tamalean.Test.Probe
