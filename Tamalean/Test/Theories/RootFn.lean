module

public import Tamalean.Metatheory.Theories.PerSymbol
public import Tamalean.Metatheory.Theories.PerSymbol.Parts

/-!
# A symbol rewritten by a function, as a table

One unary symbol `wrap` and no equations, whose table rewrites it at the root by a function that
never fires (`perSymbol`).  A rule given by a function is no primitive the kernel's checks
recognize, so the table passes none of them: it stands in for such a table
(`Test/Redundancy/TheoryParts.lean`).  `Pair` adds a kept symbol `box`, a theory of the table
that passes a check (`Test/Redundancy/TheoryUnion.lean`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.RootFn

open Tamalean.Metatheory.Theories.PerSymbol

/-- The symbol and its arity. -/
structure Symbols (TSig : GTermSignature) where
  /-- unary -/
  wrap : TSig.FunSym
  /-- its arity -/
  arity : TSig.funArity wrap = 1

variable {TSig : GTermSignature}

/-- **The theory**: one symbol, no equations. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.wrap]
  equations _ := []

/-- **The normalizer, per symbol**: a rule at the root, by a function that never fires. -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.wrap, .root (.fn fun _ => none))]
  nodup := by simp

/-- **The normalizer's laws**: the rule never fires, so its laws hold vacuously. -/
theorem laws [Destructors TSig] (S : Symbols TSig) :
    Laws (perSymbol S) (EquationalTheory.equations S) [] where
  equations e := by
    simp [EquationalTheory.equations, PerSymbol.acSpec, PerSymbol.acDecls, perSymbol,
      AC.ACSpec.equations, SymbolNorm.isAC]
  rules_freshFree := rfl
  inTheory e he := by simp [EquationalTheory.equations] at he
  symbols f k hk := by
    have : k = .root (.fn fun _ => none) := by
      simp [PerSymbol.lookup, perSymbol] at hk
      exact hk.2.symm
    subst this
    have never : ∀ {args t}, RootForm.rewrite (TSig := TSig) f args (.fn fun _ => none) ≠ some t :=
      by simp [RootForm.rewrite]
    exact (⟨fun _ _ h => absurd h never, fun _ _ _ h => absurd h never,
      fun _ _ h => absurd h never⟩ :
      RootLaws _ _ _ _)
  rules_agree e he := by cases he

open Tamalean.Metatheory.Theories in
/-- The theory with its normalizer, and the laws the frontend reads. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofPerSymbol perSymbol (fun _ => []) laws

open Tamalean.Metatheory.Theories in
/-- The theory's table, which the frontend reads. -/
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (fun _ => []) laws

namespace Pair

/-- The two symbols, distinct, and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- unary, rewritten by a function -/
  wrap : TSig.FunSym
  /-- unary, kept -/
  box : TSig.FunSym
  /-- the two symbols are distinct -/
  distinct : [wrap, box].Nodup
  /-- `wrap`'s arity -/
  wrap_arity : TSig.funArity wrap = 1
  /-- `box`'s arity -/
  box_arity : TSig.funArity box = 1

/-- **The theory**: two symbols, no equations. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.wrap, S.box]
  equations _ := []

/-- **The normalizer, per symbol**: `wrap`'s rule, and `box` kept. -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.wrap, .root (.fn fun _ => none)), (S.box, .kept)]
  nodup := S.distinct

/-- **The normalizer's laws**: the rule never fires, and a kept symbol has none. -/
theorem laws [Destructors TSig] (S : Symbols TSig) :
    Laws (perSymbol S) (EquationalTheory.equations S) [] where
  equations e := by
    simp [EquationalTheory.equations, PerSymbol.acSpec, PerSymbol.acDecls, perSymbol,
      AC.ACSpec.equations, SymbolNorm.isAC]
  rules_freshFree := rfl
  inTheory e he := by simp [EquationalTheory.equations] at he
  symbols f k hk := by
    have hk' := mem_of_lookup hk
    simp only [perSymbol, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk'
    rcases hk' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have never : ∀ {args t},
          RootForm.rewrite (TSig := TSig) f args (.fn fun _ => none) ≠ some t := by
        simp [RootForm.rewrite]
      exact (⟨fun _ _ h => absurd h never, fun _ _ _ h => absurd h never,
        fun _ _ h => absurd h never⟩ : RootLaws _ _ _ _)
    · trivial
  rules_agree e he := by cases he

open Tamalean.Metatheory.Theories in
/-- The theory with its normalizer, and the laws the frontend reads. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofPerSymbol perSymbol (fun _ => []) laws

open Tamalean.Metatheory.Theories in
/-- The theory's table, which the frontend reads. -/
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (fun _ => []) laws

end Pair

end Tamalean.Test.Theories.RootFn
