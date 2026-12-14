module

public import Tamalean.Engine.Normalized.FormulaInst

/-!
# Guarded formulas cannot see `KU` actions or silent steps

A redundancy elimination (`Redundancy.lean`) changes a trace: it adds and drops attacker steps,
and with them `KU` actions and *silent* steps, whose label is empty once its `KU` actions are
dropped.  What it keeps is `GDetailedTrace.kuFreeLabels`: the labels without their `KU` actions,
silent steps dropped, in order.  A formula cannot tell two traces with the same `kuFreeLabels`
apart when it is *bridgeable* (`TraceFormula.bridgeableB`):

* it has no `KU` action atom (`TraceFormula.mentionsKU`), so it reads a label only through its
  other actions;
* every time quantifier is guarded (`NNFFormula.timeGuarded`): by an action atom at its variable,
  or by an equality with a time point that is guarded or bound further out, as Tamarin's guarded
  fragment allows.  So it ranges only over the positions whose label has an action other than
  `KU`, the *visible* positions (`GDetailedTrace.Visible`).  Time points range over all of `Nat`,
  and an unguarded quantifier would also see the silent steps and the positions past the end of
  the trace;
* it is closed, so no free time variable is fixed at a position outside that range.

Positions shift from one trace to the other, but the visible positions of the two correspond in
order (`GDetailedTrace.Corresponding`: the same rank among the visible positions), and
corresponding positions carry the same actions other than `KU`.  The atoms of a formula read the
actions at a time variable (`action`) and compare two time variables (`tLt`, `tEq`); message
equality (`mEq`) reads no trace at all.  No atom compares a time point with the length of the
trace or names its last position, so no atom has to be excluded besides `KU` actions.

This is Tamarin's Lemma 19 (CSF'12, extended version): guarded formulas are invariant under
removing empty trace elements.  Here an element is empty when it has no action other than `KU`,
because the traces of Tamarin's paper have no `KU` actions at all
(`TraceFormula.evalT_congr_kuFreeLabels`).  Neither trace has to be valid.  The negation of a
bridgeable formula is bridgeable (`TraceFormula.bridgeableB_neg`), so the invariance serves both
directions of the bridge to non-redundant traces (`RedundancyCriteria.holds_iff`,
`RedundancyCriteria.sat_iff`): a bridgeable lemma that holds on every non-redundant trace holds on
every trace, and a counterexample on any trace yields a non-redundant one.

The proofs about these definitions are in `GuardedInvarianceSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {Sig : GProtocolSignature}

/-! ## The labels a bridgeable formula reads -/

/-- An action of the attacker's construction knowledge, `KU(t)`. -/
def GAction.isKU : GAction Sig → Bool
  | .KU _ => true
  | .Fresh _ | .K _ | .ProtoAction _ _ => false

/-! ## The bridge's side condition

The formulas that cannot tell a trace from the non-redundant trace its redundancy elimination
yields: no `KU` action, every time quantifier guarded, closed.  An elimination only adds and drops
`KU` labels and silent steps, which such a formula cannot see
(`TraceFormula.evalT_congr_kuFreeLabels`).  The check is on the negation normal form the checker
reads a formula in, and is decided by evaluation. -/

/-- An action pattern of the attacker's construction knowledge, `KU(t)`. -/
def GActionPattern.isKU : GActionPattern Sig → Bool
  | .KU _ => true
  | .Fresh _ | .K _ | .ProtoAction _ _ => false

/-- The formula has an action atom `KU(t) @ i`. -/
def TraceFormula.mentionsKU : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ | .mEq _ _ => false
  | .action A _ => A.isKU
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.mentionsKU
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.mentionsKU || ψ.mentionsKU

end Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

namespace NNFFormula

/-- A positive action atom `A @ i` among the conjuncts of `φ`, looking through further
existential quantifiers: the guard of `∃ #i. φ`.  A quantifier that binds `i` again hides the
atoms below it. -/
def posGuard (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom true (.action _ j) => j == i
  | .and a b => a.posGuard i || b.posGuard i
  | .exM _ _ body => body.posGuard i
  | .exT j body => j != i && body.posGuard i
  | _ => false

/-- A negative action atom `¬ A @ i` among the disjuncts of `φ`, looking through further
universal quantifiers: the guard of `∀ #i. φ`, whose negation normal form reads Tamarin's
`∀ #i. A @ i ∧ … ⇒ ψ` as `∀ #i. ¬ A @ i ∨ … ∨ ψ`. -/
def negGuard (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom false (.action _ j) => j == i
  | .or a b => a.negGuard i || b.negGuard i
  | .allM _ _ body => body.negGuard i
  | .allT j body => j != i && body.negGuard i
  | _ => false

/-! ### Tamarin's guards: actions, then equalities between time points

Tamarin (`formulaToGuarded`, `Theory/Constraint/System/Guarded.hs`) reads a block of quantifiers
of one kind at once, `∀ x⃗ #i⃗.` or `∃ x⃗ #i⃗.`, and its guard: the atoms among the conjuncts of the
antecedent of `∀`'s implication, or of `∃`'s body, that are actions or equalities.  A variable of
the block is guarded when an action of the guard mentions it, or when it is on one side of an
equality of the guard whose other side has no variable of the block that is still unguarded: the
actions first, then the equalities once each, in order (`remainingUnguarded`).  A variable bound
outside the block counts as guarded.  In negation normal form a universal block is a chain of
`allT`/`allM` whose matrix has the guard's atoms negated among its disjuncts, `∀ #i #j. ¬ A @ i ∨
¬ (#j = #i) ∨ ψ`, and an existential block a chain of `exT`/`exM` whose matrix has them among its
conjuncts.  Only the time points matter here: a message equality relates no time point, so the
time points a guard leaves unguarded do not depend on its message equalities. -/

/-- The time points of the negative actions among the disjuncts of `φ`: the actions of a
universal block's guard. -/
def negGuardActs : NNFFormula Sig → List TimeMetaId
  | .atom false (.action _ j) => [j]
  | .or a b => a.negGuardActs ++ b.negGuardActs
  | _ => []

/-- The negative equalities between time points among the disjuncts of `φ`, in order, each as
the variables of its two sides: the time equalities of a universal block's guard. -/
def negGuardEqs : NNFFormula Sig → List (List TimeMetaId × List TimeMetaId)
  | .atom false (.tEq a b) => [([a], [b])]
  | .or a b => a.negGuardEqs ++ b.negGuardEqs
  | _ => []

/-- The time points of the positive actions among the conjuncts of `φ`: the actions of an
existential block's guard. -/
def posGuardActs : NNFFormula Sig → List TimeMetaId
  | .atom true (.action _ j) => [j]
  | .and a b => a.posGuardActs ++ b.posGuardActs
  | _ => []

/-- The positive equalities between time points among the conjuncts of `φ`, in order: the time
equalities of an existential block's guard. -/
def posGuardEqs : NNFFormula Sig → List (List TimeMetaId × List TimeMetaId)
  | .atom true (.tEq a b) => [([a], [b])]
  | .and a b => a.posGuardEqs ++ b.posGuardEqs
  | _ => []

/-- The time points of `ug`, a universal block's, that its matrix `φ` leaves unguarded, as
Tamarin's `remainingUnguarded` computes them: the guard's actions guard their time points, then
each equality, in order, guards one side when the other has no time point still unguarded. -/
def negUnguarded (ug : List TimeMetaId) (φ : NNFFormula Sig) : List TimeMetaId :=
  remainingUnguarded (ug.filter (!φ.negGuardActs.contains ·)) φ.negGuardEqs

/-- The same for an existential block. -/
def posUnguarded (ug : List TimeMetaId) (φ : NNFFormula Sig) : List TimeMetaId :=
  remainingUnguarded (ug.filter (!φ.posGuardActs.contains ·)) φ.posGuardEqs

/-- The universal block that continues below `∀ #i` guards `i`: `ug` holds the block's time
points bound so far, the further universal quantifiers of `φ` add theirs, and their matrix's
guard leaves `i` guarded (`negUnguarded`).  A quantifier that binds `i` again hides it from the
matrix. -/
def negBlockGuards (i : TimeMetaId) (ug : List TimeMetaId) : NNFFormula Sig → Bool
  | .allT j body => j != i && body.negBlockGuards i (ug ++ [j])
  | .allM _ _ body => body.negBlockGuards i ug
  | φ => !(φ.negUnguarded ug).contains i

/-- The existential block that continues below `∃ #i` guards `i`. -/
def posBlockGuards (i : TimeMetaId) (ug : List TimeMetaId) : NNFFormula Sig → Bool
  | .exT j body => j != i && body.posBlockGuards i (ug ++ [j])
  | .exM _ _ body => body.posBlockGuards i ug
  | φ => !(φ.posUnguarded ug).contains i

/-- Every time quantifier of `φ` is guarded, where `φ` continues a universal block whose time
points so far are `blockA`, or an existential one whose time points so far are `blockE` (the
other list is empty).  `∀ #i. φ` is guarded by a negative action at `i` among its disjuncts,
looking through further universal quantifiers (`negGuard`), or as Tamarin guards it, by its
block's guard (`negBlockGuards`), and dually for `∃ #i. φ`.  Time quantifiers range over all of
`Nat` (`TraceFormula.evalT`); a guarded one ranges only over the positions a guard's action
marks, and those equal to such a position or to the position of a time point further out. -/
def timeGuardedIn (blockA blockE : List TimeMetaId) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.timeGuardedIn [] [] && b.timeGuardedIn [] []
  | .allM _ _ body => body.timeGuardedIn blockA []
  | .exM _ _ body => body.timeGuardedIn [] blockE
  | .allT i body => (body.negGuard i || body.negBlockGuards i (blockA ++ [i])) &&
      body.timeGuardedIn (blockA ++ [i]) []
  | .exT i body => (body.posGuard i || body.posBlockGuards i (blockE ++ [i])) &&
      body.timeGuardedIn [] (blockE ++ [i])

/-- Every time quantifier is guarded (`timeGuardedIn`): by an action at its variable, or by an
equality with a time point that is guarded or bound further out, as in Tamarin's guarded
fragment.  Every formula whose time points Tamarin guards passes, with the same reading of the
equalities, once and in order; so do a few that Tamarin rejects, soundly: a guard among the
negated atoms of `∀`'s consequent, or an action under a further quantifier of its block's kind
(`negGuard`, `posGuard`). -/
def timeGuarded (φ : NNFFormula Sig) : Bool := φ.timeGuardedIn [] []

/-- **Every existential time quantifier is guarded**, where `φ` continues an existential block
whose time points so far are `blockE`: the existential half of `timeGuardedIn`, which asks
nothing of a universal.  A witness of such a formula on a prefix of a trace is a position of the
prefix, which is what the hypothesis of Tamarin's induction needs of a lemma
(`InductionStepSound.lean`). -/
def exGuardedIn (blockE : List TimeMetaId) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.exGuardedIn [] && b.exGuardedIn []
  | .allM _ _ body | .allT _ body => body.exGuardedIn []
  | .exM _ _ body => body.exGuardedIn blockE
  | .exT i body => (body.posGuard i || body.posBlockGuards i (blockE ++ [i])) &&
      body.exGuardedIn (blockE ++ [i])

/-- **`#i` is at or before another time point**: among the conjuncts of `φ`, looking through
further message existentials, `#i < #x`, `#i = #x` or `#x = #i`, with `x` another time point. -/
def boundedBy (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom true (.tLt a x) => a == i && x != i
  | .atom true (.tEq a b) => (a == i && b != i) || (b == i && a != i)
  | .and a b => a.boundedBy i || b.boundedBy i
  | .exM _ _ body => body.boundedBy i
  | _ => false

/-- **The formula holds on every prefix of a trace it holds on**, where `φ` continues a universal
block whose time points so far are `blockA`: every universal time quantifier is guarded, as
`timeGuardedIn` guards it, and every existential time point is at or before a time point bound
further out (`boundedBy`).  Tamarin's safety formulas, which have no existential
(`isSafetyFormula`), and a restriction such as "every `A` is preceded by a `B`", whose witness
lies before the time point bound further out. -/
def safeIn (blockA : List TimeMetaId) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.safeIn [] && b.safeIn []
  | .allM _ _ body => body.safeIn blockA
  | .allT i body => (body.negGuard i || body.negBlockGuards i (blockA ++ [i])) &&
      body.safeIn (blockA ++ [i])
  | .exM _ _ body => body.safeIn []
  | .exT i body => body.boundedBy i && body.safeIn []

end NNFFormula

end Tamalean.Core

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {Sig : GProtocolSignature}

/-- **The bridge's side condition**: `φ` mentions no `KU` action, and its negation normal form is
time-guarded and closed (`NNFFormula.closed`: no free variable).  Such a formula sees only a
trace's `kuFreeLabels` (`TraceFormula.evalT_congr_kuFreeLabels`), so holding on every trace and
holding on every non-redundant trace are the same for it, whatever the criteria
(`RedundancyCriteria.holds_iff`). -/
def TraceFormula.bridgeableB (φ : TraceFormula Sig) : Bool :=
  !φ.mentionsKU && (φ.toNNF true).timeGuarded && (φ.toNNF true).closed

end Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Positions in order: ranks in a filtered list -/

namespace GuardedInvariance

variable {α : Type _} (p : α → Bool)

/-- How many elements before position `k` satisfy `p`: the position, in `l.filter p`, of the
element at `k` when it satisfies `p`. -/
def rank (l : List α) (k : Nat) : Nat := ((l.take k).filter p).length

end GuardedInvariance

open GuardedInvariance

/-! ## Formulas without `KU` atoms -/

/-- Every action atom's pattern passes `ok`, in either polarity. -/
def NNFFormula.actionsOk (ok : GActionPattern Sig → Bool) : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ (.action A _) => ok A
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) | .atom _ (.mEq _ _) => true
  | .and a b | .or a b => a.actionsOk ok && b.actionsOk ok
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.actionsOk ok

/-- No `KU` action atom, in either polarity. -/
def NNFFormula.kuFree : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ (.action A _) => !A.isKU
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) | .atom _ (.mEq _ _) => true
  | .and a b | .or a b => a.kuFree && b.kuFree
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.kuFree

end Tamalean.Core
