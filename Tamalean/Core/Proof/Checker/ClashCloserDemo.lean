import Tamalean.Core.Proof.Constraints.ClashCloserSound
import Tamalean.Core.Proof.Checker.RefutationCheckerSound

/-!
# The theory-aware clash closer, on a one-symbol signature

The evidence for `Tamalean/Core/Proof/Constraints/ClashCloserSound.lean`: on one binary symbol, the
clash closer follows the registry's theory rather than the syntax, alone and through `checkCloserT`
and `checkPlan`.
-/

namespace Tamalean.Core.Refutation.Checker.ClashCloserDemo

open Tamalean.Core Tamalean.Core.Refutation.Checker

/-! ## Evidence: the closer reads the *theory*, not the syntax

One binary symbol is enough to exhibit both directions on the same two constraint
stores.  `towerCtx` is the exponent-tower swap — the free theory declares it
contradictory (correctly, for *its* notion of equality) while the one-tower-symbol AC
carrier `GTheory.ofACSpec (AC.towerSpec₁ .exp)` (exponent commutation) satisfies it, and the
closer follows the registry rather than the syntax. -/

inductive Fun | exp
  deriving DecidableEq

/-- A binary `exp` and nothing else: no protocol facts, no protocol actions. -/
def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .exp => 2
  funName | .exp => "exp"
  funSymbols := [.exp]
  FactSym := Empty
  ActionSym := Empty
  factArity := fun f => f.elim
  actionArity := fun a => a.elim
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName := fun a => a.elim

private def g : sig.GTerm := .const "g"

private def a : sig.GTerm := .fresh 0

private def b : sig.GTerm := .fresh 1

private def ex (s t : sig.GTerm) : sig.GTerm := .func .exp [s, t]

/-- The same rule set under the two theories; only `theory` differs. -/
def freeReg : GRuleRegistry sig := { rules := [] }

def dhReg : GRuleRegistry sig :=
  { rules := [], theory := GTheory.ofACSpec (AC.towerSpec₁ .exp) }

/-- `g^~0 = g^~1`: contradictory under both theories. -/
def distinctCtx : Ctx sig :=
  [Constraint.eqTerm (.concrete (ex g a)) (.concrete (ex g b))]

/-- `(g^~0)^~1 = (g^~1)^~0`: the exponent-tower swap, which the tower theory *satisfies*. -/
def towerCtx : Ctx sig :=
  [Constraint.eqTerm (.concrete (ex (ex g a) b)) (.concrete (ex (ex g b) a))]

/-- An equation with an open side: no closer may fire. -/
def openCtx : Ctx sig :=
  [Constraint.eqTerm (.metaVar ⟨0⟩) (.concrete (ex g a))]

example : clashEquation dhReg distinctCtx = true := by decide

example : clashEquation dhReg towerCtx = false := by decide

example : clashEquation freeReg towerCtx = true := by decide

example : clashEquation dhReg openCtx = false := by decide

/-- The declining cases are not merely undecided: both contexts are realized, so no
sound closer could have fired on them. -/
example : CtxRealized dhReg ([] : GDetailedTrace sig) towerCtx := by
  refine ⟨fun _ => g, fun _ => 0, ?_⟩
  intro c hc
  simp only [towerCtx, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    GTheory.TermEq]
  decide

example : CtxRealized dhReg ([] : GDetailedTrace sig) openCtx := by
  refine ⟨fun _ => ex g a, fun _ => 0, ?_⟩
  intro c hc
  simp only [openCtx, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    GTheory.TermEq]
  decide

/-- The new disjunct fires on a DH-refuted equation … -/
example : checkCloserT dhReg distinctCtx .contra = true := by
  decide

/-- … and declines on the DH-*satisfiable* exponent-tower swap, which the theory-blind
`checkCloser` would also decline, but `GTermPattern.clash` would not. -/
example : checkCloserT dhReg towerCtx .contra = false := by
  decide

/-! The theory-aware leaf closer, end to end through `checkPlan`: the one-node plan
`close contra` is accepted exactly on the branch whose retained equation the registry's
theory refutes. -/

example : checkPlan dhReg [] distinctCtx
    (.close .contra) = true := by decide

example : checkPlan dhReg [] towerCtx
    (.close .contra) = false := by decide

end Tamalean.Core.Refutation.Checker.ClashCloserDemo
