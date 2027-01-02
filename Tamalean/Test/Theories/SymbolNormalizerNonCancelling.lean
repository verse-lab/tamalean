module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.NonCancelling
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts

/-!
# A theory described per symbol that cancels at most to an argument

`MSum`: a sum `msum`, associative and commutative with no unit, and a kept tag `tag`.  Its table cancels at most to an argument, which the kernel decides entry by entry
(`nonCancellingB_perSymbol`): a sum stays a sum.  So a model over it gets the built-in criteria from
its table (`Test/Frontend/NonCancellingCriteria.lean`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SymbolNormalizerNonCancelling

namespace MSum

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer

variable {TSig : GTermSignature}

/-- The two symbols, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- the sum, binary, associative and commutative -/
  msum : TSig.FunSym
  /-- a tag, unary -/
  tag : TSig.FunSym
  distinct : [msum, tag].Nodup
  arities : [msum, tag].map TSig.funArity = [2, 1]

/-- The sum. -/
def msum : Decl := ⟨"msum", 2⟩
/-- The tag. -/
def tag : Decl := ⟨"tag", 1⟩

/-- **The theory**: the sum is associative and commutative. -/
def theory : Theory where
  decls := [msum, tag]
  equations := Theories.AC.equations msum.sym

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.msum

/-- In a model with the theory, its two declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ msum.sym, ρ tag.sym, ι.nodup_map (l := [msum.sym, tag.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.msum, .acOnly), (S.tag, .kept)]
  nodup := S.distinct

variable (S : Symbols TSig)

theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [perSymbol]

/-- **The table cancels at most to an argument**, by the kernel's check of its entries. -/
theorem nonCancellingB_perSymbol : nonCancellingB (perSymbol S) = true := by
  have ha := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
  simp [nonCancellingB, entryOkB, perSymbol, ha.1]

/-- The theory with its normalizer described per symbol. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: one theory, which cancels at most to an argument. -/
instance tableParts : Theories.TableParts theory where
  parts := [⟨[msum.sym, tag.sym], some .nonCancelling⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end MSum


/-! ## Two non-cancelling theories' slices compose -/

namespace Union

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
  Tamalean.Metatheory.Theories.NonCancelling

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The slices of two theories that cancel at most to an argument, with disjoint symbols, unite
into a slice with an order closure, so a model over the two gets the built-in criteria
(`Slice.criteria`). -/
example (in₁ in₂ : Sig.FunSym → Bool) (hok₁ : NormalConstruction.okB registry in₁ = true)
    (hok₂ : NormalConstruction.okB registry in₂ = true)
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (h₁ : registry.theory.OffLayerArgument in₁) (h₂ : registry.theory.OffLayerArgument in₂)
    (heads : List (TransparentHead registry)) (hdisj : ∀ g, in₁ g = true → in₂ g = false) :
    ((slice in₁ hok₁ hsplit h₁ heads).union (slice in₂ hok₂ hsplit h₂ heads) hdisj).order.isSome :=
  rfl

end Union

end Tamalean.Test.Theories.SymbolNormalizerNonCancelling
