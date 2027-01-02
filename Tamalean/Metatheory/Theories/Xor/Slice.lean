module

public import Tamalean.Metatheory.Theories.Xor.DeductionPatterns
public import Tamalean.Metatheory.Theories.Xor.FreshNames

/-!
# xor's slice

xor's evidence in local form (`Local`, `PatternLocal`) is a slice (`slice`): its tests at its two
symbols, its local closures, its tests on patterns, its order closure, which deconstructs at `⊕`,
and `⊕` as a symbol at which a normal application is its own normal form up to the arrangement of
its summands (`CancelCarrier.normal_xor_acCanon`).  It composes with any other theory's slice
(`Slice.union`).  What it reads of a registry is xor's carrier facts at its two symbols, which a
model over a table with a cancelling entry has (`SymbolNormalizer.cancelCarrier_withDestructors`),
and checks the kernel decides (`PatternLocal.ofCheck`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}

/-- **What xor's slice reads of a registry**, from the carrier's facts at xor's two symbols and the
checks the kernel decides: normal construction's check of the two symbols (`okB`), the registry's
shape, their arities, and the model's theory symbols `inJ`, among them xor's, off whose layer the
other constructors keep their roots. -/
theorem PatternLocal.ofCheck {inJ : Sig.FunSym → Bool}
    (carrier : CancelCarrier registry.theory xr zr)
    (hok : NormalConstruction.okB registry (xorSymbols xr zr) = true)
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (hx : Sig.funArity xr = 2) (hz : Sig.funArity zr = 0)
    (roots : registry.theory.OffLayerRoots inJ) (hxJ : inJ xr = true) (hzJ : inJ zr = true) :
    PatternLocal registry xr zr inJ where
  carrier := carrier
  split := hsplit
  payload := (NormalConstruction.okB_parts hok).2.1
  coerce := (NormalConstruction.okB_parts hok).1
  constructors := ⟨NormalConstruction.okB_not_destructor hok (by simp [xorSymbols]),
    NormalConstruction.okB_not_destructor hok (by simp [xorSymbols])⟩
  arity_xor := hx
  arity_zero := hz
  kdXor := NormalConstruction.okB_kdTheory_mem hok (by simp [xorSymbols]) _ (by rw [hx]; decide)
  argwise := NormalConstruction.okB_not_argwise hok (by simp [xorSymbols])
  roots := roots
  xor_in := hxJ
  zero_in := hzJ

/-- **xor's slice.** -/
def slice {inJ : Sig.FunSym → Bool} (C : PatternLocal registry xr zr inJ)
    (heads : List (TransparentHead registry)) : Slice registry heads where
  tests := localTests xr zr
  onLayer := onLayer_of_normalApp C.carrier C.ok
  notFollows p hp := by
    obtain ⟨hp1, hp2⟩ := TheoryDeduction.mem_notItself.mp hp
    have hx : p.1 = xr := List.mem_singleton.mp hp1
    have h : (localTests xr zr).inT xr = true ∧ 0 < Sig.funArity xr :=
      ⟨by simp [localTests, deduction, xorSymbols], by rw [C.arity_xor]; decide⟩
    rw [hp2, hx]
    exact ⟨h, h⟩
  commutative _ _ _ _ _ := by simp [localTests, deduction, admits]
  canonical g args _ ht := C.carrier.normalApp_of_normal g args ht
  closure := C.toLocal.localClosure
  patterns := C.patterns
  order := some (C.toLocal.localOrderClosure heads)
  irreducibleACAt := [xr]
  irreducibleACAt_sound g hg := by
    rw [List.mem_singleton] at hg
    subst g
    refine ⟨by simp [localTests, deduction, xorSymbols], fun args hlen hargs hn => ?_⟩
    rw [C.arity_xor] at hlen
    match args, hlen with
    | [a, b], _ =>
        have hn' : xorNormal xr zr a b = true := by
          simpa [localTests, deduction, normalApp] using hn
        exact C.carrier.normal_xor_acCanon (hargs a (by simp)) (hargs b (by simp)) hn'

end Tamalean.Metatheory.Theories.Xor
