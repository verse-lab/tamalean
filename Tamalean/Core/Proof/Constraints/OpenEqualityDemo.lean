import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# The open-equality closer, on a two-symbol signature

The evidence for `Tamalean/Core/Proof/Constraints/OpenEqualitySound.lean`: the closer substitutes
equations and reads the theory.
-/

namespace Tamalean.Core.Refutation.Checker.OpenEqualityDemo

open Tamalean.Core Tamalean.Core.Refutation.Checker

/-! ## Evidence: the closer substitutes equations and reads the theory

One binary tower symbol `exp`, one argument-wise pairing, and one action `Run`: the
smallest signature on which the DH agreement contradiction can be stated.  Under the
exponent-tower carrier (`AC.towerSpec₁ .exp`, exponent commutation) Alice's and
Bob's key spellings `(g^x)^y` and `(g^y)^x` coincide; under the free theory they do not. -/

inductive Fun | exp | pair
  deriving DecidableEq

inductive Act | run
  deriving DecidableEq

def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .exp => 2 | .pair => 2
  funName | .exp => "exp" | .pair => "pair"
  funSymbols := [.exp, .pair]
  FactSym := Empty
  ActionSym := Act
  factArity := fun f => f.elim
  actionArity | .run => 1
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName | .run => "Run"

private abbrev P := sig.GTermPattern

private def mv (i : Nat) : P := .metaVar ⟨i⟩

private def g : P := .concrete (.const "g")

private def ex (s t : P) : P := .func .exp [s, t]

private def pr (s t : P) : P := .func .pair [s, t]

private def run (t : P) : GActionPattern sig := .ProtoAction .run [t]

private def never (t : P) : Constraint sig :=
  .formula (.allT ⟨9⟩ (.atom false (.action (run t) ⟨9⟩)))

def freeReg : GRuleRegistry sig := { rules := [] }

def towerReg : GRuleRegistry sig :=
  { rules := [], theory := GTheory.ofACSpec (AC.towerSpec₁ .exp) }

/-- Bob logs `Run((g^x)^y)`; the negated property says no `Run((g^y)^x)` ever happens. -/
def keysCtx : Ctx sig :=
  [.observed (run (ex (ex g (mv 0)) (mv 1))) ⟨0⟩, never (ex (ex g (mv 1)) (mv 0))]

/-- The same, with the shares retained as an equation between pairs, as producer and
action-origin reductions leave them: `⟨X, Y⟩ = ⟨g^x, g^y⟩`, `Run(X^y)`, never `Run(Y^x)`. -/
def sharesCtx : Ctx sig :=
  [Constraint.eqTerm (pr (mv 2) (mv 3)) (pr (ex g (mv 0)) (ex g (mv 1))),
   .observed (run (ex (mv 2) (mv 1))) ⟨0⟩, never (ex (mv 3) (mv 0))]

/-- A negated equation between the two spellings. -/
def neqCtx : Ctx sig :=
  [.formula (.atom false (.mEq (ex (ex g (mv 0)) (mv 1)) (ex (ex g (mv 1)) (mv 0))))]

/-- Satisfiable: `(g^x)^y` against `(g^x)^x` differ whenever `x ≠ y`. -/
def distinctCtx : Ctx sig :=
  [.observed (run (ex (ex g (mv 0)) (mv 1))) ⟨0⟩, never (ex (ex g (mv 0)) (mv 0))]

example : openContra towerReg keysCtx = true := by decide

example : openContra towerReg sharesCtx = true := by decide

example : openContra towerReg neqCtx = true := by decide

example : openContra towerReg distinctCtx = false := by decide

/-- Under the free theory the two spellings are different terms. -/
example : openContra freeReg keysCtx = false := by decide

example : openContra freeReg sharesCtx = false := by decide

/-- Substitution alone, under the free theory: `X = g^x`, `Run(X)`, never `Run(g^x)`. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 2) (ex g (mv 0)), .observed (run (mv 2)) ⟨0⟩,
      never (ex g (mv 0))] = true := by decide

/-- A newer alias `?1 = ?2` does not displace the older definition `?2 = g^?0`: the alias
points `?1` at `?2` instead, so `Run(?1)` still meets `never Run(g^?0)`. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 1) (mv 2), Constraint.eqTerm (mv 2) (ex g (mv 0)),
      .observed (run (mv 1)) ⟨0⟩, never (ex g (mv 0))] = true := by decide

/-- A self-referential equation is not used as a definition (substituting it would double
the term every round); the closer declines quickly. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 0) (pr (mv 0) (mv 0)), .observed (run (mv 0)) ⟨0⟩, never g]
      = false := by
  decide

end Tamalean.Core.Refutation.Checker.OpenEqualityDemo
