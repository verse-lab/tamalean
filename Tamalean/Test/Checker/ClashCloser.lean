module

public import Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import Tamalean.Metatheory.Theory.DestructorMatchSound
import Tamalean.Engine.Proof.Matching.MatchSound
import Tamalean.Metatheory

/-!
# The theory-aware clash closer, on a one-symbol signature

The evidence for `Tamalean/Metatheory/Proof/Constraints/ClashCloserSound.lean`: on one binary symbol, the
clash closer follows the registry's theory rather than the syntax, alone and through `checkCloserT`
and `checkPlan`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.ClashCloser

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

/-! ## Evidence: the closer reads the *theory*, not the syntax

One binary symbol is enough to exhibit both directions on the same two constraint
stores.  `swapCtx` reorders a union — the free theory declares it contradictory (correctly,
for *its* notion of equality) while the one-symbol AC carrier
`GTheory.ofRTheory (RTheory.ofAC (AC.acSpec₁ .mun))` (multiset union) satisfies it, and the closer follows the
registry rather than the syntax. -/

inductive Fun | mun
  deriving DecidableEq

/-- A binary `mun` and nothing else: no protocol facts, no protocol actions. -/
@[expose] def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .mun => 2
  funName | .mun => "mun"
  funSymbols := [.mun]
  FactSym := Empty
  ActionSym := Empty
  factArity := fun f => f.elim
  actionArity := fun a => a.elim
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName := fun a => a.elim

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig.toGTermSignature := .none _

private def g : sig.GTerm := .const "g"

private def a : sig.GTerm := .fresh 0

private def b : sig.GTerm := .fresh 1

private def un (s t : sig.GTerm) : sig.GTerm := .func .mun [s, t]

/-- The same rule set under the two theories; only `theory` differs. -/
def freeReg : GRuleRegistry sig := { rules := [] }

instance : RegistryCarrier freeReg := .free freeReg

def acReg : GRuleRegistry sig := { rules := [] }

instance : RegistryCarrier acReg := ⟨GTheory.ofRTheory (RTheory.ofAC (AC.acSpec₁ .mun))⟩

/-- `g ∪ ~0 = ~1`: a union and a name, contradictory under both theories. -/
def distinctCtx : Ctx sig :=
  [Constraint.eqTerm ((un g a).toPattern) b.toPattern]

/-- `(g ∪ ~0) ∪ ~1 = (g ∪ ~1) ∪ ~0`: a reordered union, which the AC theory *satisfies*. -/
def swapCtx : Ctx sig :=
  [Constraint.eqTerm ((un (un g a) b).toPattern) ((un (un g b) a).toPattern)]

/-- An equation with an open side: no closer may fire. -/
def openCtx : Ctx sig :=
  [Constraint.eqTerm (.metaVar ⟨0⟩) ((un g a).toPattern)]

example : clashEquation acReg distinctCtx = true := by decide

example : clashEquation acReg swapCtx = false := by decide

example : clashEquation freeReg swapCtx = true := by decide

example : clashEquation acReg openCtx = false := by decide

/-- The declining cases are not merely undecided: both contexts are realized, so no
sound closer could have fired on them. -/
example : CtxRealized acReg ([] : GDetailedTrace sig) swapCtx := by
  refine CtxRealized.of_trace ⟨_, .refl _⟩ (fun _ => g) (fun _ => 0) fun _ => ?_
  intro c hc
  simp only [swapCtx, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    GTheory.TermEq]
  decide

example : CtxRealized acReg ([] : GDetailedTrace sig) openCtx := by
  refine CtxRealized.of_trace ⟨_, .refl _⟩ (fun _ => un g a) (fun _ => 0) fun _ => ?_
  intro c hc
  simp only [openCtx, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    GTheory.TermEq]
  decide

/-- The new disjunct fires on an equation the AC theory refutes … -/
example : checkCloserT acReg distinctCtx .contra = true := by
  decide

/-- … and declines on the reordered union, which the AC theory *satisfies*: the theory-blind
`checkCloserF` would also decline, but `GTermPattern.clash` would not. -/
example : checkCloserT acReg swapCtx .contra = false := by
  decide

/-! The theory-aware leaf closer, end to end through `checkPlan`: the one-node plan
`close contra` is accepted exactly on the branch whose retained equation the registry's
theory refutes. -/

example : checkPlan acReg distinctCtx
    (.close .contra) = true := by decide

example : checkPlan acReg swapCtx
    (.close .contra) = false := by decide

end Tamalean.Test.Checker.ClashCloser
