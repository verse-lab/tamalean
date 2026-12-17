module

import Tamalean.Engine.Proof.Constraints.AtomDistinct
public import Tamalean.Engine.Proof.Constraints.OpenEquality

/-!
# Closing a branch on an action that happens before a time the property rules out

Properties such as `forward_secrecy` negate to time-guarded universals:
`¬(∃ #j. Corrupt(B) @ #j ∧ #j < #i)` becomes `∀ #j. ¬Corrupt(B) @ #j ∨ ¬(#j < #i)`.
Such a universal is contradicted by an observed `Corrupt(B') @ #s`, with `B'` equal to `B`
modulo the theory, when the context orders `#s` strictly before `#i`.

`before ctx s i` decides that ordering from the context's `#a < #b` and `#a = #b` atoms, and
from its statements that no step lies strictly between two slots (`Constraint.adjacent`): with
nothing between `#a` and `#b`, every `#x < #b` is at or before `#a`,
and every `#y > #a` at or after `#b`.  It closes the set of slots reachable from `#s` (at or
after it, and strictly after it) under those relations, a bounded number of rounds.
`timeGuardClash` is the leaf closer; it compares the actions as `openContra` does (equations
substituted, open terms modulo the theory).

The same ordering refutes a negated ordering atom `¬(#a < #b)` directly (`orderClash`): an
ordering property such as `… ==> #j < #i` negates to `¬(#j < #i)`, and a branch whose steps
order `#j` before `#i` — through a producer edge and a slot equation, say — is closed.  Tamarin
keeps the negated atom as the guarded formula `∀. #j < #i ⇒ ⊥` (`gnotAtom` in
`Theory.Constraint.System.Guarded`) and closes the branch once its ordering implies the guard.

And it refutes an adjacency (`adjacentClash`): a context that says no step lies between `#a`
and `#b`, and orders a slot strictly between them, orders `#a` or `#b` before itself.  Tamarin
has no such statement.

The closers are the search's judgement that a leaf is closed: the kernel does not evaluate them,
and a leaf they close is closed in Lean's context.  Their soundness, and that of `before`, which
the instantiation of a universal reads, is proved in `TimeGuardSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Ordering, read off the context -/

/-- The context's `#a < #b` atoms. -/
def ltEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tLt a b)) => some (a, b)
    | _ => none

/-- The context's `#a = #b` atoms. -/
def eqEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq a b)) => some (a, b)
    | _ => none

/-- The context's statements that no step lies strictly between `#a` and `#b`
(`Constraint.adjacent`), as the pairs `(a, b)`. -/
def adjEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.allT k (.or (.atom false (.tLt a k')) (.atom false (.tLt k'' b)))) =>
        if k' = k ∧ k'' = k ∧ a ≠ k ∧ b ≠ k then some (a, b) else none
    | _ => none

/-- The `#x ≤ #y` that adjacencies give with the `#a < #b` atoms `lts`: with nothing strictly
between `#a` and `#b`, every `#x < #b` is at or before `#a`, and every `#y > #a` at or after
`#b`. -/
def leEdges (lts adjs : List (TimeMetaId × TimeMetaId)) : List (TimeMetaId × TimeMetaId) :=
  adjs.flatMap fun (a, b) =>
    (lts.filterMap fun (x, y) => if y = b ∧ x ≠ a then some (x, a) else none)
      ++ lts.filterMap fun (x, y) => if x = a ∧ y ≠ b then some (b, y) else none

/-- One round: from the slots known at-or-after (`le`) and strictly after (`lt`) the start,
follow every edge once (`#a < #b`, `#a = #b`, `#a ≤ #b`), keeping only slots not known yet. -/
def reachStep (lts eqs les : List (TimeMetaId × TimeMetaId))
    (le lt : List TimeMetaId) : List TimeMetaId × List TimeMetaId :=
  let addLe := ((eqs.filterMap fun e => if le.contains e.1 then some e.2 else none)
    ++ (eqs.filterMap fun e => if le.contains e.2 then some e.1 else none)
    ++ (les.filterMap fun e => if le.contains e.1 then some e.2 else none)).filter
      fun x => !le.contains x
  let addLt :=
    ((lts.filterMap fun e => if le.contains e.1 || lt.contains e.1 then some e.2 else none)
    ++ (eqs.filterMap fun e => if lt.contains e.1 then some e.2 else none)
    ++ (eqs.filterMap fun e => if lt.contains e.2 then some e.1 else none)
    ++ (les.filterMap fun e => if lt.contains e.1 then some e.2 else none)).filter
      fun x => !lt.contains x
  (le ++ addLe, lt ++ addLt)

/-- Rounds of `reachStep`, at most `n`, stopping once a round adds nothing. -/
def reachN (lts eqs les : List (TimeMetaId × TimeMetaId)) :
    Nat → List TimeMetaId × List TimeMetaId → List TimeMetaId × List TimeMetaId
  | 0, st => st
  | n + 1, st =>
      let st' := reachStep lts eqs les st.1 st.2
      if st'.1.length = st.1.length ∧ st'.2.length = st.2.length then st
      else reachN lts eqs les n st'

/-- `#s` is strictly before `#i` by the context's ordering atoms and adjacencies. -/
def before (ctx : Ctx Sig) (s i : TimeMetaId) : Bool :=
  let lts := ltEdges ctx
  let eqs := eqEdges ctx
  let les := leEdges lts (adjEdges ctx)
  (reachN lts eqs les (lts.length + eqs.length + les.length + 1) ([s], [])).2.contains i

/-! ## The closer -/

/-- A time-guarded universal negative action `∀ #j. ¬A @ #j ∨ ¬(#j < #i)` (either disjunct
order), as the action and the bound `#i`. -/
def timeGuards (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.allT j (.or (.atom false (.action A j')) (.atom false (.tLt j'' i)))) =>
        if j' = j ∧ j'' = j ∧ i ≠ j then some (A, i) else none
    | .formula (.allT j (.or (.atom false (.tLt j'' i)) (.atom false (.action A j')))) =>
        if j' = j ∧ j'' = j ∧ i ≠ j then some (A, i) else none
    | _ => none

/-- **The time-guard leaf closer.**  An observed action meets a time-guarded universal
negative of the same action (modulo the theory, after substituting the definitions) at a
slot the context orders before the guard's bound. -/
def timeGuardClash (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Bool :=
  let guards := timeGuards ctx
  !guards.isEmpty &&
    let obs := obsActions ctx
    (guards.any fun g => obs.any fun o => sameHead o.1 g.1) &&
      let defs := ctxDefs registry.theory ctx
      -- the cheap head test first, then the ordering, then the comparison modulo the theory
      guards.any fun g => obs.any fun o =>
        sameHead o.1 g.1 && before ctx o.2 g.2
          && actOpenEq registry.theory defs (defs.length + 1) o.1 g.1

/-- **The ordering leaf closer.**  A negated ordering atom `¬(#a < #b)` whose slots the
context orders, `#a` strictly before `#b`. -/
def orderClash (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom false (.tLt a b)) => before ctx a b
    | _ => false

/-- **The adjacency leaf closer.**  The context says that no step lies between `#a` and `#b`
(`Constraint.adjacent`) and its ordering puts a slot strictly between them: then `#a` or `#b` is
ordered before itself, through the `#x ≤ #a` and `#b ≤ #y` that the adjacency gives (`leEdges`).
Those are read off the orderings that name `#a` or `#b` as they stand, so an adjacency whose
slots the orderings reach only through an equality is not refuted. -/
def adjacentClash (ctx : Ctx Sig) : Bool :=
  (adjEdges ctx).any fun e => before ctx e.1 e.1 || before ctx e.2 e.2

end Tamalean.Engine.Refutation.Checker
