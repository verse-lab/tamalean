module

import Tamalean.Engine.Proof.Constraints.Constraint
public import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# Closing a branch on its time points: a cycle of orderings, a negated equality in one class

Tamarin applies a time-point equality as a substitution, so its constraint system has one node
variable per step.  A context here keeps the equality as an atom `#a = #b`, and a slot stands
for its *class*: the slots the context's equalities identify with it, transitively.  The two
closers below read the classes.

* **A cycle of orderings** (`cyclicOrder`), Tamarin's contradiction `Cyclic`
  (`Theory/Constraint/Solver/Contradictions.hs`): the context's `#a < #b` atoms, taken between
  classes, contain a cycle, as `#i < #j`, `#j < #k`, `#k = #i` do.  The orderings whose earlier
  class is the later class of none are on no cycle and are dropped, and so on until nothing
  changes; what is left, if anything, is the orderings on a cycle and those after one.  Time
  points are natural numbers, so nothing can be left: the ordering that is left with the least
  earlier side would have one before it.
* **A negated equality inside one class** (`slotEqClash`): a negated `#a = #b` whose slots the
  context's equalities identify.  In Tamarin the substitution makes the formula `¬(#a = #a)`,
  which is false (the contradiction `FormulasFalse`).  The syntactic closer compares a negated
  atom with the atoms of the context as they stand, so it closes `¬(#a = #b)` next to
  `#a = #b`, and not next to `#b = #a`, nor where two equalities identify the slots.

Neither reads the statements that no step lies between two slots (`Constraint.adjacent`), which
the ordering of `TimeGuard.lean` (`before`) does.

The classes are a table from a slot to the least slot of its class (`slotClasses`), built in
one pass over the context.  The construction of a trace from an open leaf lays out the same
classes (`SolvedForm.lean`).

The closers are the search's judgement that a leaf is closed: the kernel does not evaluate them,
and a leaf they close is closed in Lean's context.  The classes themselves the kernel does read:
the merge of two nodes, edge uniqueness and the open-equality closer take two slots of one class
for one time point (`sameSlot`), and the instance of a universal drops a negated equality between
two such slots (`refutedIn`).  The proofs about the classes and the closers are in
`SlotClassesSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-! ## The classes of the slots -/

/-- The class of the slot `s` in the table `cls` (a slot with the least slot of its class). -/
def classRep (cls : List (Nat × Nat)) (s : Nat) : Nat :=
  ((cls.find? (·.1 == s)).map (·.2)).getD s

/-- The table after the slots `s` and `t` are identified. -/
def mergeClass (cls : List (Nat × Nat)) (s t : Nat) : List (Nat × Nat) :=
  let rs := classRep cls s
  let rt := classRep cls t
  if rs == rt then cls
  else
    let cls := if cls.any (·.1 == s) then cls else (s, rs) :: cls
    let cls := if cls.any (·.1 == t) then cls else (t, rt) :: cls
    cls.map fun (x, r) => if r == max rs rt then (x, min rs rt) else (x, r)

/-- The classes of the slots of a context: the closure of its slot equations. -/
def slotClasses (ctx : Ctx Sig) : List (Nat × Nat) :=
  ctx.foldl (fun cls c => match c with
    | .formula (.atom true (.tEq s t)) => mergeClass cls s.val t.val
    | _ => cls) []

/-- The two slots are one, or two of one class of the context's slot equations. -/
def sameSlot (ctx : Ctx Sig) (s t : TimeMetaId) : Bool :=
  decide (s = t) || (let cls := slotClasses ctx; classRep cls s.val == classRep cls t.val)

/-- The context's orderings `#a < #b`, between the classes of their slots (`cls`, by default the
classes of the context's slot equations; a reader may give them looked up, `LeafView.cls`). -/
def classOrderings (ctx : Ctx Sig) (cls : Nat → Nat := classRep (slotClasses ctx)) :
    List (Nat × Nat) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tLt s t)) => some (cls s.val, cls t.val)
    | _ => none

/-! ## A cycle of orderings -/

/-- The orderings of `es` whose earlier class is the later class of one of them.  An ordering
it drops is on no cycle of `es`: nothing of `es` comes before it. -/
def cycleStep (es : List (Nat × Nat)) : List (Nat × Nat) :=
  es.filter fun e => es.any fun d => d.2 == e.1

/-- `cycleStep`, until it drops nothing, at most `n` times.  Each round but the last drops an
ordering, so `es.length` rounds reach the orderings on a cycle and those after one. -/
def cycleCore : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, es => es
  | n + 1, es =>
      let es' := cycleStep es
      if es'.length == es.length then es else cycleCore n es'

/-- **The cycle leaf closer.**  The context's orderings, between the classes of its slot
equalities, contain a cycle: some of them are left once those on no cycle are dropped, and each
that is left has one of them before it (checked on the result, so the soundness of the closer
does not depend on the number of rounds).  The classes are `cls`, by default the context's. -/
def cyclicOrder (ctx : Ctx Sig) (cls : Nat → Nat := classRep (slotClasses ctx)) : Bool :=
  let es := classOrderings ctx cls
  let core := cycleCore es.length es
  !core.isEmpty && core.all fun e => core.any fun d => d.2 == e.1

/-! ## A negated equality inside one class -/

/-- **The slot-equality leaf closer.**  A negated `#a = #b` whose slots the context's
equalities identify.  The classes are `cls`, by default the context's. -/
def slotEqClash (ctx : Ctx Sig) (cls : Nat → Nat := classRep (slotClasses ctx)) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom false (.tEq a b)) => cls a.val == cls b.val
    | _ => false

end Tamalean.Engine.Refutation.Checker
