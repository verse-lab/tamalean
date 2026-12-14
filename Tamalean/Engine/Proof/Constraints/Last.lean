module

public import Tamalean.Engine.Proof.Constraints.TimeGuard
public import Tamalean.Engine.Proof.Constraints.SlotClasses

/-!
# The last position of the trace

Tamarin's induction (`ginduct`, in Tamarin's `Theory/Constraint/System/Guarded.hs`) proves a
lemma on the shortest prefix of a trace that violates it, and its constraint system records the
prefix's last position (`sLastAtom`): here the constraint `Constraint.last L`.  The induction
hypothesis is the lemma on the positions before `L`, where Tamarin's `last(#t)` is written
`¬(#t < L)` and `¬last(#t)` is written `#t < L`.  What follows from `last L` is read off the
context here, as Tamarin evaluates its atoms against the last node (`safePartialAtomValuation`,
in Tamarin's `Theory/Constraint/System.hs`) and refutes a node after it (`nodesAfterLast`, in
`Solver/Contradictions.hs`):

* **The slots of the trace** (`traceSlots`, Tamarin's `isInTrace`): a node's slot, an observed
  action's, the two ends of an edge or a chain, and a last slot.  Each is a position of the
  trace, so it is at or before `L`: the ordering with the last position (`beforeLast`) reads
  `#s ≤ #L` for each (`lastEdges`), next to everything `before` reads.  Without a last slot
  there are no such edges.
* **The closer** (`lastClash`): a slot of the trace strictly after `L` (Tamarin's
  `NodeAfterLast`); a negated ordering `¬(#a < #b)` that the ordering with the last position
  refutes; or `¬(#t < L)` where the node at `#t` and the node at `L` are of two rules, so that
  `#t` is at or before `L` and not `L` (Tamarin's `nonUnifiableNodes`, by rules only).  The
  last case needs the nodes, so the closer reads the context with them (`Ctx.sourceView`).
* **What an instance of a universal drops** (`refutedIn`, `Instantiate.lean`): `¬(#t < L)`
  where the ordering with the last position puts `#t` before `L` (`lastBefore`: a slot of the
  trace lies after `#t`, Tamarin's `last(#t)` false), and `#i < #j` where `#i` is of `L`'s class
  and `#j` a slot of the trace (`lastNotBefore`, Tamarin's `Less` false at the last node).
  Both are false on a context without a last slot.

* **The split of a negated ordering** (`splitNotBefore`, `RefutationChecker.lean`): where the
  ordering with the last position puts `#t` at or before `#j` (`atOrBeforeLast`), `¬(#t < #j)`
  has the one case `#t = #j`.  So the hypothesis's `last(#t)`, written `¬(#t < L)`, makes `#t`
  the last position with no case split, as Tamarin's insertion of `last(#t)` into a system with
  a last node equates the two (`insertLast`, `Theory/Constraint/Solver/Reduction.hs:406-411`),
  and as its simplifier evaluates `L < #t` to false for a node `#t` of the trace
  (`partialAtomValuation`, `Solver/Simplify.hs:381`).  The search takes that split with the
  simplifier's moves (`lastEqualityMoves`).

Tamarin's other rule has no counterpart: `¬last(#t)` is written `#t < L`, so there is no rule for
it (*S_{¬,last}*).

The proofs are in `LastSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The context's last slots** (`Constraint.last`). -/
def lastSlots (ctx : Ctx Sig) : List TimeMetaId :=
  ctx.filterMap fun c => match c with
    | .last s => some s
    | _ => none

/-- **The slots of the context that are positions of the trace**: a node's, an observed
action's, the two ends of an edge or a chain, and a last slot.  Tamarin's `isInTrace`. -/
def traceSlots (ctx : Ctx Sig) : List TimeMetaId :=
  ctx.flatMap fun c => match c with
    | .node s _ => [s]
    | .formula (.atom true (.action _ s)) => [s]
    | .edge s _ t _ | .chain s _ t _ => [s, t]
    | .last s => [s]
    | _ => []

/-- **`#s ≤ #L` for each slot `#s` of the trace and each last slot `#L`**; none on a context
without a last slot. -/
def lastEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  match lastSlots ctx with
  | [] => []
  | ls =>
      let ts := traceSlots ctx
      ls.flatMap fun L => ts.map fun s => (s, L)

/-- **`#s` is strictly before `#i` by the ordering with the last position**: `before`, with the
edges `#t ≤ #L` of the last slots (`lastEdges`). -/
def beforeLast (ctx : Ctx Sig) (s i : TimeMetaId) : Bool :=
  let lts := ltEdges ctx
  let eqs := eqEdges ctx
  let les := leEdges lts (adjEdges ctx) ++ lastEdges ctx
  (reachN lts eqs les (lts.length + eqs.length + les.length + 1) ([s], [])).2.contains i

/-- **`#s` is at or before `#i` by the ordering with the last position**: `#i` is `#s`, or the
edges `beforeLast` follows reach it from `#s`, strictly or not.  A slot of the trace is at or
before every last slot, by its edge `#s ≤ #L` (`lastEdges`). -/
def atOrBeforeLast (ctx : Ctx Sig) (s i : TimeMetaId) : Bool :=
  let lts := ltEdges ctx
  let eqs := eqEdges ctx
  let les := leEdges lts (adjEdges ctx) ++ lastEdges ctx
  let r := reachN lts eqs les (lts.length + eqs.length + les.length + 1) ([s], [])
  r.1.contains i || r.2.contains i

/-- **`#s < #i` by the ordering with the last position, on a context with a last slot**:
false on every other. -/
def lastBefore (ctx : Ctx Sig) (s i : TimeMetaId) : Bool :=
  !(lastSlots ctx).isEmpty && beforeLast ctx s i

/-- **`#i < #j` is false**: `#i` is of the class of a last slot, and `#j` of the class of a slot
of the trace, so `#j` is at or before `#i`.  Tamarin's `Less` false at the last node. -/
def lastNotBefore (ctx : Ctx Sig) (i j : TimeMetaId) : Bool :=
  (lastSlots ctx).any (fun L => sameSlot ctx i L) && (traceSlots ctx).any (sameSlot ctx j ·)

/-- **Nodes of two rules stand at `#s` and at `#t`**, each at a slot of their class: then `#s` and
`#t` are two positions. -/
def otherRules (ctx : Ctx Sig) (s t : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .node a n => sameSlot ctx a s && ctx.any fun d => match d with
        | .node b m => sameSlot ctx b t && decide (n.rule ≠ m.rule)
        | _ => false
    | _ => false

/-- **The closer of the last position**, on a context with a last slot `#L`: a slot of the
trace strictly after `#L` (Tamarin's `NodeAfterLast`), read as `#L` before itself; a negated
ordering `¬(#a < #b)` that the ordering with the last position refutes; or `¬(#t < #L')`, `#L'`
of `#L`'s class, where nodes of two rules stand at `#t` and at `#L'`. -/
def lastClash (ctx : Ctx Sig) : Bool :=
  let ls := lastSlots ctx
  !ls.isEmpty &&
    (ls.any (fun L => beforeLast ctx L L) ||
      ctx.any fun c => match c with
        | .formula (.atom false (.tLt a b)) =>
            beforeLast ctx a b || (ls.any (fun L => sameSlot ctx b L) && otherRules ctx a b)
        | _ => false)

/-- Without a last slot, `lastBefore` is false. -/
theorem lastBefore_of_nil {ctx : Ctx Sig} (h : lastSlots ctx = []) (s i : TimeMetaId) :
    lastBefore ctx s i = false := by
  simp [lastBefore, h]

/-- Without a last slot, `lastNotBefore` is false. -/
theorem lastNotBefore_of_nil {ctx : Ctx Sig} (h : lastSlots ctx = []) (i j : TimeMetaId) :
    lastNotBefore ctx i j = false := by
  simp [lastNotBefore, h]

/-- Without a last slot, the closer of the last position does not close. -/
theorem lastClash_of_nil {ctx : Ctx Sig} (h : lastSlots ctx = []) : lastClash ctx = false := by
  simp [lastClash, h]

end Tamalean.Core.Refutation.Checker
