import Tamalean.Engine.Normalized.FormulaInst

/-!
# Guarded formulas cannot see `KU` actions or silent steps

A redundancy elimination (`Redundancy.lean`) changes a trace: it adds and drops attacker steps,
and with them `KU` actions and *silent* steps, whose label is empty once its `KU` actions are
dropped.  What it keeps is `GDetailedTrace.kuFreeLabels`: the labels without their `KU` actions,
silent steps dropped, in order.  A formula cannot tell two traces with the same `kuFreeLabels`
apart when it is *bridgeable* (`TraceFormula.bridgeableB`):

* it has no `KU` action atom (`TraceFormula.mentionsKU`), so it reads a label only through its
  other actions;
* every time quantifier is guarded by an action atom at its variable (`NNFFormula.timeGuarded`),
  so it ranges only over the positions whose label has an action other than `KU`, the *visible*
  positions (`GDetailedTrace.Visible`).  Time points range over all of `Nat`, and an unguarded
  quantifier would also see the silent steps and the positions past the end of the trace;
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

namespace Tamalean.Core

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

/-- Every time quantifier is guarded by an action atom at its variable: `∃ #i. φ` by a positive
one among `φ`'s conjuncts (`posGuard`), `∀ #i. φ` by a negative one among its disjuncts
(`negGuard`).  Time quantifiers range over all of `Nat` (`TraceFormula.evalT`); a guarded one
ranges only over the positions whose label has the guard's action. -/
def timeGuarded : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.timeGuarded && b.timeGuarded
  | .allM _ _ body | .exM _ _ body => body.timeGuarded
  | .allT i body => body.negGuard i && body.timeGuarded
  | .exT i body => body.posGuard i && body.timeGuarded

end NNFFormula

/-- **The bridge's side condition**: `φ` mentions no `KU` action, and its negation normal form is
time-guarded and closed (`NNFFormula.closed`: no free variable).  Such a formula sees only a
trace's `kuFreeLabels` (`TraceFormula.evalT_congr_kuFreeLabels`), so holding on every trace and
holding on every non-redundant trace are the same for it, whatever the criteria
(`RedundancyCriteria.holds_iff`). -/
def TraceFormula.bridgeableB (φ : TraceFormula Sig) : Bool :=
  !φ.mentionsKU && (φ.toNNF true).timeGuarded && (φ.toNNF true).closed

/-! ## Positions in order: ranks in a filtered list -/

namespace GuardedInvariance

variable {α : Type _} (p : α → Bool)

/-- How many elements before position `k` satisfy `p`: the position, in `l.filter p`, of the
element at `k` when it satisfies `p`. -/
def rank (l : List α) (k : Nat) : Nat := ((l.take k).filter p).length

end GuardedInvariance

open GuardedInvariance

/-! ## Formulas without `KU` atoms -/

/-- No `KU` action atom, in either polarity. -/
def NNFFormula.kuFree : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ (.action A _) => !A.isKU
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) | .atom _ (.mEq _ _) => true
  | .and a b | .or a b => a.kuFree && b.kuFree
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.kuFree

end Tamalean.Core
