module

public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
meta import Tamalean.Engine.Search.RefutationSearch
meta import Tamalean.Metatheory

/-!
# An instance is taken once; its residual is simplified where it stands

The saturation takes an instance of a guarded universal where the context does not yet say what it
says (`Search.usefulInstance`).  The formulas of the context are the record of the instances
taken: an instance whose residual, or a residual an earlier context left, is a formula of the
context is not taken again (`Search.coveredIn`), as Tamarin inserts no implied formula that its
formulas or its solved formulas already have (`insertImpliedFormulas`,
`Theory/Constraint/Solver/Simplify.hs:413`).  Where the context then refutes a disjunct of that
residual, the residual is simplified in place (`Search.simplifyInPlace?`), as Tamarin's simplifier
evaluates the atoms of the formulas it stores (`evalFormulaAtoms`, `Simplify.hs:318`).

On MinimalPSK's signature: `Secret(A, B, s) @ #i & K(s) @ #j ==> #j < #i | Ex X #r. Reveal(X) @ #r`,
with `Secret` observed at `#1` and `K` at `#2`.  The instance leaves `#2 < #1 | Ex X #r. Reveal(X)`.
Once the context orders `#1` before `#2`, the instance would leave `Ex X #r. Reveal(X)` alone: the
saturation does not take it again, and simplifies the residual instead, to the same formula.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Reuse.TakenOnce

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Examples.Minimal.MinimalPSK

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- A lemma as it is seeded: its binders moved above the test contexts' variables. -/
private def seed (f : TraceFormula S) : NNFFormula S :=
  (f.toNNF true).mapVars (shiftM 50) (shiftT 50)

private def lem : TraceFormula S := tamarinFormula
  All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> #j < #i | (Ex X #r. Reveal(X) @ #r)

private def σ : Bindings S := [(⟨52⟩, mv 3), (⟨51⟩, mv 2), (⟨50⟩, mv 1)]
private def ρ : List (TimeMetaId × TimeMetaId) := [(⟨51⟩, ⟨2⟩), (⟨50⟩, ⟨1⟩)]

/-- The move is the instance of `φ` at `σ`, `ρ`. -/
private def isInstance (φ : NNFFormula S) (σ : Bindings S) (ρ : List (TimeMetaId × TimeMetaId)) :
    Option (Refutation.Reduction S) → Bool
  | some (.instantiate φ' σ' ρ') => decide (φ' = φ ∧ σ' = σ ∧ ρ' = ρ)
  | _ => false

private def reveal : NNFFormula S :=
  .exM .msg ⟨53⟩ (.exT ⟨52⟩ (.atom true (.action (.ProtoAction .Reveal [mv 53]) ⟨52⟩)))

/-- The residual of the instance where the context orders neither way. -/
private def residual : NNFFormula S := .or (.atom true (.tLt ⟨2⟩ ⟨1⟩)) reveal

/-- The universal, `Secret` observed at `#1` and `K` of the secret at `#2`. -/
private def ctx₀ : Ctx S :=
  [.formula (seed lem), .observed (.ProtoAction .Secret [mv 1, mv 2, mv 3]) ⟨1⟩,
   .observed (.K (mv 3)) ⟨2⟩]

/-- The saturation takes the instance, which leaves the residual. -/
example : isInstance (seed lem) σ ρ (saturationMove? registry ctx₀ {}) = true := by decide
example : checkReduction registry ctx₀ (.instantiate (seed lem) σ ρ) =
    some [.formula residual :: ctx₀] := by decide

/-- The context with the residual. -/
private def ctx₁ : Ctx S := .formula residual :: ctx₀

/-- Taken, the instance is not taken again. -/
example : (saturationMove? registry ctx₁ {}).isNone = true := by decide

/-- The context orders `#1` before `#2`: the residual's ordering is refuted. -/
private def ctx₂ : Ctx S := .ltIdx ⟨1⟩ ⟨2⟩ :: ctx₁

/-- The instance would now leave `Ex X #r. Reveal(X) @ #r` alone, a formula the context does not
have; it is still not taken again: the context has the residual an earlier context left. -/
example : checkReduction registry ctx₂ (.instantiate (seed lem) σ ρ) =
    some [.formula reveal :: ctx₂] := by decide
example : (saturationMove? registry ctx₂ {}).isNone = true := by decide

/-- The saturation simplifies the residual in place instead: the `instantiate` of the residual
at no binding, which drops the refuted ordering and adds the same formula. -/
example : isInstance residual [] [] (saturationStep? registry ctx₂ {}) = true := by decide
example : checkReduction registry ctx₂ (.instantiate residual [] []) =
    some [.formula reveal :: ctx₂] := by decide

/-- With the simplification in the context, nothing is left to take or simplify. -/
example : (saturationStep? registry (.formula reveal :: ctx₂) {}).isNone = true := by decide

end Tamalean.Test.Reuse.TakenOnce
