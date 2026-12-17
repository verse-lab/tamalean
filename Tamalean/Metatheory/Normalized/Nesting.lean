module

public import Tamalean.Engine.Normalized.ConstraintNormal
public import Tamalean.Engine.Proof.Checker.Instantiate

/-!
# The nesting of a formula

The count of a formula's connectives and quantifiers on its longest branch (`NNFFormula.nesting`),
which a substitution, a renaming and the normal form keep.  The proofs that a formula of a solved
leaf holds go by induction on it (`FormulasHold.lean`), and the record of an opened existential
says what the formulas less nested than it give (`Search.SolvedBy`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The nesting of a formula**: of its connectives and quantifiers; `0` at an atom, `⊤` and `⊥`.
A substitution keeps it (`NNFFormula.nesting_subst`). -/
@[expose] def NNFFormula.nesting : NNFFormula Sig → Nat
  | .tt | .ff | .atom _ _ => 0
  | .and a b | .or a b => max a.nesting b.nesting + 1
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.nesting + 1

/-- A substitution keeps the nesting of a formula. -/
theorem NNFFormula.nesting_subst :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      (φ.subst σ ρ).nesting = φ.nesting
  | .tt, _, _ | .ff, _, _ | .atom _ _, _, _ => rfl
  | .and a b, σ, ρ | .or a b, σ, ρ => by
      simp only [NNFFormula.subst, NNFFormula.nesting, nesting_subst a, nesting_subst b]
  | .allM _ _ b, _, _ | .exM _ _ b, _, _ | .allT _ b, _, _ | .exT _ b, _, _ => by
      simp only [NNFFormula.subst, NNFFormula.nesting, nesting_subst b]

/-- The normal form keeps the nesting of a formula. -/
theorem NNFFormula.nesting_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), (φ.toNormal T bound).nesting = φ.nesting
  | .tt, _ | .ff, _ | .atom _ _, _ => rfl
  | .and a b, bound | .or a b, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.nesting, nesting_toNormal T a,
        nesting_toNormal T b]
  | .allM _ _ b, _ | .exM _ _ b, _ | .allT _ b, _ | .exT _ b, _ => by
      simp only [NNFFormula.toNormal, NNFFormula.nesting, nesting_toNormal T b]

/-- A renaming keeps the nesting of a formula. -/
theorem NNFFormula.nesting_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).nesting = φ.nesting
  | .tt | .ff | .atom _ _ => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.mapVars, NNFFormula.nesting, nesting_mapVars f g a,
        nesting_mapVars f g b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.mapVars, NNFFormula.nesting, nesting_mapVars f g b]

/-- A substitution with the binders renamed apart keeps the nesting of a formula. -/
theorem NNFFormula.nesting_substApart (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) : (φ.substApart σ ρ).nesting = φ.nesting := by
  unfold NNFFormula.substApart
  split
  · exact nesting_subst φ σ ρ
  · rw [nesting_subst, nesting_mapVars]

end Tamalean.Engine
