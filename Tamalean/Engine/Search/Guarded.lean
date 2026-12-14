module

public import Tamalean.Engine.Search.Seed

/-!
# Guarded lemmas, as Tamarin checks them

Tamarin loads a lemma only if its formula is *guarded* (`formulaToGuarded`, in Tamarin's
`Theory/Constraint/System/Guarded.hs`), and reports "unguarded variable(s)" otherwise.  Each block
of quantifiers of one kind (consecutive `All`s, or consecutive `Ex`s, of any sort) is checked on its
own:

* `All xs. ante ==> body`: the block's body is an implication, and the top-level conjuncts of its
  antecedent that are actions or equations, the *guards*, guard every variable of `xs`;
* `Ex xs. body`: the top-level conjuncts of the body that are actions or equations guard every
  variable of `xs`.

The guards are read in one pass, the actions first (`sortGAtoms`) and then the equations in their
order (`remainingUnguarded`, which the property DSL's check of a lemma's `All` prefix reads too).  An action `A @ #i` guards `#i` and every variable of `A`.  An
equation `s = t` guards the variables of `t` where every variable of `s` is guarded already, and
else those of `s` where every variable of `t` is.  The check runs on every subformula, through
the connectives and the negation, whatever the polarity: a universal under a negation is still a
block of `All`s with an implication.

`TraceFormula.guardedB` is that check, on the formula as it is written, before `simp` (`simpGoal`).
Tamarin opens a block with fresh variables, which a name of the formula here does not have: the
check asks the variables of a block to be distinct (`blockGuardedB`), which a block of Tamarin's
has, since a variable shadowed inside its own block occurs nowhere and is unguarded.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Seed

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The variables of an action `A @ #i`: `#i` and every message variable of `A`. -/
def actionFrees (A : GActionPattern Sig.toGActionSignature) (i : TimeMetaId) : List Binder :=
  A.metas.map .msg ++ [.time i]

/-- The variables an action among the conjuncts guards. -/
def actionVars : TraceFormula Sig → List Binder
  | .action A i => actionFrees A i
  | _ => []

/-- The variables of the two sides of an equation, of messages or of time points. -/
def eqSides? : TraceFormula Sig → Option (List Binder × List Binder)
  | .tEq i j => some ([.time i], [.time j])
  | .mEq a b => some (a.metas.map .msg, b.metas.map .msg)
  | _ => none

/-- **The block's variables `vs` are guarded by the top-level conjuncts of `φ`**, and are
distinct: the actions among the conjuncts guard their variables, and the equations among them,
read in order, guard the rest (`remainingUnguarded`), as Tamarin's `remainingUnguarded` reads
them and as the property DSL checks the `All` prefix of a lemma (`checkGuarded`). -/
def blockGuardedB (vs : List Binder) (φ : TraceFormula Sig) : Bool :=
  decide vs.Nodup &&
    (remainingUnguarded (vs.filter fun v => !((conjuncts φ).flatMap actionVars).contains v)
      ((conjuncts φ).filterMap eqSides?)).isEmpty

mutual

/-- **The formula is guarded, as Tamarin asks of a lemma** (`formulaToGuarded`): every block of
universals is an implication whose antecedent's guards guard the block's variables
(`allBlockB`), every block of existentials has a body whose guards guard them (`exBlockB`), and
so on in every subformula. -/
def _root_.Tamalean.Spec.Syntax.TraceFormula.guardedB : TraceFormula Sig → Bool
  | .tt | .ff | .action _ _ | .tLt _ _ | .tEq _ _ | .mEq _ _ => true
  | .neg a => a.guardedB
  | .and a b | .or a b | .imp a b => a.guardedB && b.guardedB
  | .allM _ x b => allBlockB [.msg x] b
  | .allT i b => allBlockB [.time i] b
  | .exM _ x b => exBlockB [.msg x] b
  | .exT i b => exBlockB [.time i] b

/-- **A block of universals with the variables `vs` so far, and the formula after them**: more
universals of the block, or an implication whose antecedent guards the block, and whose
antecedent's other conjuncts and consequent are guarded. -/
def allBlockB (vs : List Binder) : TraceFormula Sig → Bool
  | .allM _ x b => allBlockB (vs ++ [.msg x]) b
  | .allT i b => allBlockB (vs ++ [.time i]) b
  | .imp a b => blockGuardedB vs a && restGuardedB a && b.guardedB
  | _ => false

/-- **A block of existentials with the variables `vs` so far, and the formula after them**: more
existentials of the block, or a body whose guards guard the block, and whose other conjuncts are
guarded. -/
def exBlockB (vs : List Binder) : TraceFormula Sig → Bool
  | .exM _ x b => exBlockB (vs ++ [.msg x]) b
  | .exT i b => exBlockB (vs ++ [.time i]) b
  | φ@(.and a b) => blockGuardedB vs φ && restGuardedB a && restGuardedB b
  | φ@.tt | φ@.ff | φ@(.action _ _) | φ@(.tLt _ _) | φ@(.tEq _ _) | φ@(.mEq _ _) =>
      blockGuardedB vs φ
  | φ@(.neg a) => blockGuardedB vs φ && a.guardedB
  | φ@(.or a b) | φ@(.imp a b) => blockGuardedB vs φ && a.guardedB && b.guardedB
  | φ@(.allM _ x b) => blockGuardedB vs φ && allBlockB [.msg x] b
  | φ@(.allT i b) => blockGuardedB vs φ && allBlockB [.time i] b

/-- **The conjuncts of `φ` that are no guards are guarded**: an action or an equation is a guard,
and every other conjunct is checked as a formula. -/
def restGuardedB : TraceFormula Sig → Bool
  | .and a b => restGuardedB a && restGuardedB b
  | .action _ _ | .tEq _ _ | .mEq _ _ => true
  | .tt | .ff | .tLt _ _ => true
  | .neg a => a.guardedB
  | .or a b | .imp a b => a.guardedB && b.guardedB
  | .allM _ x b => allBlockB [.msg x] b
  | .allT i b => allBlockB [.time i] b
  | .exM _ x b => exBlockB [.msg x] b
  | .exT i b => exBlockB [.time i] b

end

end Tamalean.Core.Refutation.Seed
