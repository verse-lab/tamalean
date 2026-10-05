import TamaleanCore.Proof.Constraints.Constraint

/-!
# Closing a branch on a contradictory *equation*, modulo the theory

`checkCloser`'s seven disjuncts all read **logical** shape: complementary signed atoms,
an observed action against a universal negative, two rules at one slot, a fresh term
against a function application.  None of them reads a retained `Constraint.eqTerm`.

That is exactly the gap a non-trivial equational theory opens.  Argument-wise
decomposition at a tower symbol such as DH's `exp` is unsound (equal towers need not have
equal parts), so a theory-aware
producer or `actionOrigin` branch cannot discharge its match obligation by unification;
it *keeps* it, as `Constraint.eqTerm lhs rhs`.  Under the free theory those equations are
consumed by projection matching before a leaf is ever reached, which is why nothing has
needed them until now; under DH they survive to the leaf, and a branch whose retained
equations are contradictory modulo the theory was unclosable.

`clashEquation` closes it.  The decidable test is one line, because the theory carrier
already exposes the right primitive: `GTheory.clashTerm` is a **pattern**-level,
two-valuation-sound non-coincidence test (`GTheory.clashTerm_sound` is stated on
`normTerm (p.eval tv) ≠ normTerm (q.eval tv')`), and `Constraint.eqTerm a b` denotes
precisely `T.TermEq (a.eval tv) (b.eval tv)`.  Instantiating the two valuations to the
one realizing valuation matches the two statements up to `rfl`.  No new algebra is
introduced here and none is needed: the AC/tower carrier `GTheory.ofACSpec` installs the
certified gated `AC.acClash` (DH is an instance), a user normalizer gets `GTermPattern.clashNormalized`, and the free
theory gets `GTermPattern.clash` — each already proved.

The module sits *below* `RefutationChecker` so that the checker can consume it; the
wiring, and the closer's own soundness statement, are `checkCloserT` there.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-- A positive message equation whose two sides provably cannot denote the same term
modulo `T`.  Every other constraint shape declines: the test is a closer, so returning
`false` is always safe, and `clashTerm` is itself only sound in that direction. -/
def clashEqConstraint (T : GTheory Sig) : Constraint Sig → Bool
  | .formula (.atom true (.mEq lhs rhs)) => T.clashTerm lhs rhs
  | _ => false

/-- A realized constraint cannot be a theory-clashing equation.  The two-valuation form
of `GTheory.clashTerm_sound` is instantiated at the *same* valuation twice — the
equation and the clash test speak about one branch. -/
theorem clashEqConstraint_sound (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    {c : Constraint Sig} (hc : c.holds registry dt tv iv)
    (hchk : clashEqConstraint registry.theory c = true) : False := by
  cases c with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ | conclusionAt _ _ =>
      simp [clashEqConstraint] at hchk
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp [clashEqConstraint] at hchk
          | true =>
              cases atom with
              | mEq lhs rhs =>
                  simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                    GTheory.TermEq] at hc
                  exact registry.theory.clashTerm_sound
                    (by simpa [clashEqConstraint] using hchk) tv tv hc
              | action _ _ | tLt _ _ | tEq _ _ => simp [clashEqConstraint] at hchk
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp [clashEqConstraint] at hchk

/-- **The theory-aware leaf closer**: some retained equation of the branch is
contradictory modulo the registry's theory. -/
def clashEquation (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any (clashEqConstraint registry.theory)

/-- **Soundness.**  A context carrying a theory-clashing equation has no realization. -/
theorem clashEquation_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : clashEquation registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  obtain ⟨c, hcmem, hc⟩ := List.any_eq_true.mp hchk
  exact clashEqConstraint_sound registry dt tv iv (henv _ hcmem) hc


/-! ## Evidence: the closer reads the *theory*, not the syntax

One binary symbol is enough to exhibit both directions on the same two constraint
stores.  `towerCtx` is the exponent-tower swap — the free theory declares it
contradictory (correctly, for *its* notion of equality) while the one-tower-symbol AC
carrier `GTheory.ofACSpec (AC.towerSpec₁ .exp)` (the DH fragment) satisfies it, and the
closer follows the registry rather than the syntax. -/

namespace ClashCloserDemo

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

end ClashCloserDemo

end TamaleanCore.Refutation.Checker
