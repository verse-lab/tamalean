module

public import Tamalean.Metatheory.Theories.PerSymbol
public import Tamalean.Metatheory.Theories.PerSymbol.NonCancelling

/-!
# A theory described per symbol that cancels at most to an argument

`MSum`: a sum `msum`, associative and commutative with no unit, and a kept tag `tag`.  Its table cancels at most to an argument, which the kernel decides entry by entry
(`nonCancellingB_perSymbol`): a sum stays a sum.  So it is a `NonCancellingTheory`, and a model over it gets the built-in
criteria (`Test/Frontend/NonCancellingCriteria.lean`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.PerSymbolNonCancelling

namespace MSum

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.PerSymbol

variable {TSig : GTermSignature}

/-- The two symbols, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- the sum, binary, associative and commutative -/
  msum : TSig.FunSym
  /-- a tag, unary -/
  tag : TSig.FunSym
  distinct : [msum, tag].Nodup
  arities : [msum, tag].map TSig.funArity = [2, 1]

instance theory : EquationalTheory Symbols where
  symbols S := [S.msum, S.tag]
  equations S := Theories.AC.equations S.msum

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.msum, .acOnly), (S.tag, .kept)]
  nodup := S.distinct

variable (S : Symbols TSig)

theorem laws : Laws (perSymbol S) (EquationalTheory.equations S) (perSymbol S).equations := by
  per_symbol_laws [perSymbol]

/-- **The table cancels at most to an argument**, by the kernel's check of its entries. -/
theorem nonCancellingB_perSymbol : nonCancellingB (perSymbol S) = true := by
  have ha := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
  simp [nonCancellingB, entryOkB, perSymbol, ha.1]

/-- The theory with its normalizer described per symbol. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

instance : NonCancellingTheory Symbols :=
  NonCancellingTheory.ofCheck perSymbol (perSymbol · |>.equations) laws nonCancellingB_perSymbol

end MSum


/-! ## Two non-cancelling theories' closures compose -/

namespace Union

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NonCancelling

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The closures of two theories that cancel at most to an argument, with disjoint symbols, are
the closures of their union, where the other constructors keep their roots off its layer. -/
example (hn₁ hn₂ : NormalConstruction.Requirements registry)
    (h₁ : registry.theory.OffLayerArgument hn₁.inT) (h₂ : registry.theory.OffLayerArgument hn₂.inT)
    (heads : List (TransparentHead registry))
    (hdisj : ∀ g, hn₁.inT g = true → hn₂.inT g = false)
    (hroots : ∀ g, Sig.isDestructor g = false →
      ((deduction registry.theory hn₁.inT).union (deduction registry.theory hn₂.inT)).inT g =
        false → ∀ args : List Sig.GTerm, onLayer
          ((deduction registry.theory hn₁.inT).union (deduction registry.theory hn₂.inT)).inT
          (registry.theory.normTerm (.func g args)) = false) :
    TheoryClosure registry
        ((deduction registry.theory hn₁.inT).union (deduction registry.theory hn₂.inT)) ×
      DeductionOrder.OrderClosure registry
        ((deduction registry.theory hn₁.inT).union (deduction registry.theory hn₂.inT)) heads :=
  ⟨((localClosure hn₁.inT hn₁.coerce_mem hn₁.split (fun _ h => hn₁.not_destructor h) h₁).union
      (localClosure hn₂.inT hn₂.coerce_mem hn₂.split (fun _ h => hn₂.not_destructor h) h₂) hdisj
      (by simp [deduction]) (by simp [deduction]) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ _ h => h)).toClosure hroots,
    ((localOrderClosure registry.theory hn₁.inT heads).union
      (localOrderClosure registry.theory hn₂.inT heads) hdisj (by simp [deduction])
      (by simp [deduction]) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)).toOrderClosure hroots⟩

end Union

end Tamalean.Test.Theories.PerSymbolNonCancelling
