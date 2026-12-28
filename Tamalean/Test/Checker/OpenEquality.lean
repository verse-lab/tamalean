module

public import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
public import Tamalean.Metatheory.Theory.RTheorySound
import Tamalean.Metatheory

/-!
# The open-equality closer, on a two-symbol signature

The evidence for `Tamalean/Metatheory/Proof/Constraints/OpenEqualitySound.lean`: the closer substitutes
equations and reads the theory.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.OpenEquality

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

/-! ## Evidence: the closer substitutes equations and reads the theory

One binary AC symbol `mun`, one argument-wise pairing, and one action `Run`: the
smallest signature on which an agreement contradiction modulo a theory can be stated.  Under
the AC carrier (`AC.acSpec₁ .mun`, multiset union) the two parties' spellings `(g ∪ x) ∪ y`
and `(g ∪ y) ∪ x` of one value coincide; under the free theory they do not. -/

inductive Fun | mun | pair
  deriving DecidableEq

inductive Act | run
  deriving DecidableEq

@[expose] def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .mun => 2 | .pair => 2
  funName | .mun => "mun" | .pair => "pair"
  funSymbols := [.mun, .pair]
  FactSym := Empty
  ActionSym := Act
  factArity := fun f => f.elim
  actionArity | .run => 1
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName | .run => "Run"

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig.toGTermSignature := .none _

abbrev P := sig.GTermPattern

@[expose] def mv (i : Nat) : P := .metaVar ⟨i⟩

@[expose] def g : P := .const "g"

@[expose] def un (s t : P) : P := .func .mun [s, t]

private def pr (s t : P) : P := .func .pair [s, t]

def run (t : P) : GActionPattern sig := .ProtoAction .run [t]

private def never (t : P) : Constraint sig :=
  .formula (.allT ⟨9⟩ (.atom false (.action (run t) ⟨9⟩)))

@[expose] def freeReg : GRuleRegistry sig := { rules := [] }

instance : RegistryCarrier freeReg := .free freeReg

@[expose] def acReg : GRuleRegistry sig := { rules := [] }

instance : RegistryCarrier acReg := ⟨GTheory.ofRTheory (RTheory.ofAC (AC.acSpec₁ .mun))⟩

/-- One party logs `Run((g ∪ x) ∪ y)`; the negated property says no `Run((g ∪ y) ∪ x)` ever
happens. -/
def keysCtx : Ctx sig :=
  [.observed (run (un (un g (mv 0)) (mv 1))) ⟨0⟩, never (un (un g (mv 1)) (mv 0))]

/-- The same, with the shares retained as an equation between pairs, as producer and
action-origin reductions leave them: `⟨X, Y⟩ = ⟨g ∪ x, g ∪ y⟩`, `Run(X ∪ y)`, never
`Run(Y ∪ x)`. -/
def sharesCtx : Ctx sig :=
  [Constraint.eqTerm (pr (mv 2) (mv 3)) (pr (un g (mv 0)) (un g (mv 1))),
   .observed (run (un (mv 2) (mv 1))) ⟨0⟩, never (un (mv 3) (mv 0))]

/-- A negated equation between the two spellings. -/
def neqCtx : Ctx sig :=
  [.formula (.atom false (.mEq (un (un g (mv 0)) (mv 1)) (un (un g (mv 1)) (mv 0))))]

/-- Satisfiable: `(g ∪ x) ∪ y` against `(g ∪ x) ∪ x` differ whenever `x ≠ y`. -/
def distinctCtx : Ctx sig :=
  [.observed (run (un (un g (mv 0)) (mv 1))) ⟨0⟩, never (un (un g (mv 0)) (mv 0))]

example : openContra acReg keysCtx = true := by decide

example : openContra acReg sharesCtx = true := by decide

example : openContra acReg neqCtx = true := by decide

example : openContra acReg distinctCtx = false := by decide

/-- Under the free theory the two spellings are different terms. -/
example : openContra freeReg keysCtx = false := by decide

example : openContra freeReg sharesCtx = false := by decide

/-- Substitution alone, under the free theory: `X = g ∪ x`, `Run(X)`, never `Run(g ∪ x)`. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 2) (un g (mv 0)), .observed (run (mv 2)) ⟨0⟩,
      never (un g (mv 0))] = true := by decide

/-- A newer alias `?1 = ?2` does not displace the older definition `?2 = g ∪ ?0`: the alias
points `?1` at `?2` instead, so `Run(?1)` still meets `never Run(g ∪ ?0)`. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 1) (mv 2), Constraint.eqTerm (mv 2) (un g (mv 0)),
      .observed (run (mv 1)) ⟨0⟩, never (un g (mv 0))] = true := by decide

/-- A self-referential equation is not used as a definition (substituting it would double
the term every round); the closer declines quickly. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 0) (pr (mv 0) (mv 0)), .observed (run (mv 0)) ⟨0⟩, never g]
      = false := by
  decide

/-! ## An action and its negation at two slots of one class

The time point of an action is its slot's class of the context's time-point equalities: `Run(x)`
at `#0` and `¬Run(x)` at `#1` contradict each other where the context equates `#1` with `#0`,
directly or through other slots (`sameSlot`), and not otherwise. -/

private def runAt (t : P) (i : Nat) : Constraint sig := .observed (run t) ⟨i⟩

private def notRunAt (t : P) (i : Nat) : Constraint sig :=
  .formula (.atom false (.action (run t) ⟨i⟩))

private def teq (i j : Nat) : Constraint sig := .formula (.atom true (.tEq ⟨i⟩ ⟨j⟩))

/-- `Run(x) @ #0`, `#1 = #0`, `¬Run(x) @ #1`. -/
def classCtx : Ctx sig := [runAt (mv 0) 0, teq 1 0, notRunAt (mv 0) 1]

example : openContra freeReg classCtx = true := by decide

/-- Through a third slot, in either orientation: `#1 = #2`, `#0 = #2`. -/
example : openContra freeReg
    [runAt (mv 0) 0, teq 1 2, teq 0 2, notRunAt (mv 0) 1] = true := by decide

/-- After the definitions and modulo the theory, as at one slot: `X = g ∪ x`, `Run(X ∪ y)` at
`#0`, `¬Run((g ∪ y) ∪ x)` at `#1 = #0`. -/
example : openContra acReg
    [Constraint.eqTerm (mv 2) (un g (mv 0)), runAt (un (mv 2) (mv 1)) 0, teq 1 0,
      notRunAt (un (un g (mv 1)) (mv 0)) 1] = true := by decide

/-- Two slots the context does not equate are two time points. -/
example : openContra freeReg [runAt (mv 0) 0, notRunAt (mv 0) 1] = false := by decide

/-- A negated equality is no equality of the slots. -/
example : openContra freeReg
    [runAt (mv 0) 0, .formula (.atom false (.tEq ⟨1⟩ ⟨0⟩)), notRunAt (mv 0) 1] = false := by
  decide

/-- One class, but two actions. -/
example : openContra freeReg [runAt (mv 0) 0, teq 1 0, notRunAt (mv 1) 1] = false := by decide

/-- The kernel's evaluation agrees, and no trace realizes the context (`openContra_sound`). -/
example : openContra freeReg classCtx = true := by decide +kernel

example (dt : GDetailedTrace sig) : ¬ CtxRealized freeReg dt classCtx :=
  openContra_sound freeReg classCtx (by decide +kernel)

end Tamalean.Test.Checker.OpenEquality
