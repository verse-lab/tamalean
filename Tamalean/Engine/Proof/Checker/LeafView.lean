module

public import Tamalean.Engine.Proof.Checker.NodeEq

/-!
# A view of a leaf: what the readers ask of a context

The search's readers of a leaf, and the forbidden patterns, ask three things of its context that
a context written as a list answers by a pass over it:

* the class of a slot under the context's time equalities, by its least slot (`classRep` of
  `slotClasses`);
* the nodes it records at a slot, in context order (`nodesAt`);
* the terms whose `KU` it logs at a slot, in context order (`loggedKUAt`).

A **view of a leaf** (`LeafView`) is these three questions as functions.  The specification is the
view of a context by those passes (`LeafView.of`); the search may give a reader another view of
the same context, one that answers the same faster, as its index of the leaf does
(`Search.LeafIndex.view`, `Search.LeafIndex.view_build`).  Each reader takes the view as an
argument, with the context's own as its default, so that every statement about a reader is about
the specification, and a search that gives a reader a view equal to the context's answers what
the specification answers, by rewriting.

The definitions the context's equations give and its equations split along argument-wise heads
(`ctxDefs`, `ctxEqPairs`) are another question many readers ask; they would be two more fields of
the view, computed by `LeafView.of` when first read.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- The terms whose `KU` a context logs at slot `j` (`KU t @ #j` observed), in context order. -/
def loggedKUAt (ctx : Ctx Sig) (j : TimeMetaId) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action (.KU t) s)) => if s = j then some t else none
    | _ => none

/-- **A view of a leaf**: what the readers ask of its context, as functions. -/
structure LeafView (Sig : GProtocolSignature) where
  /-- The class of a slot under the context's time equalities, by its least slot. -/
  cls : Nat → Nat
  /-- The nodes the context records at a slot, in context order. -/
  nodesAt : TimeMetaId → List (Node Sig)
  /-- The terms whose `KU` the context logs at a slot (`KU t @ #j`), in context order. -/
  loggedKU : TimeMetaId → List Sig.GTermPattern

/-- **The view of a context by passes over it**, the specification: the classes of its slot
equalities (`slotClasses`), computed once for the view, and a pass over the context for the nodes
and for the logged terms at each slot.  Reducible, so that a reader given this view reads, once
unfolded, as it reads the context. -/
@[reducible] def LeafView.of (ctx : Ctx Sig) : LeafView Sig where
  cls := classRep (slotClasses ctx)
  nodesAt := Checker.nodesAt ctx
  loggedKU := Checker.loggedKUAt ctx

/-- **A check of a context that reads no view**, as a pattern's check.  Not inlined, so that a
module that is not precompiled stores this engine function, not a lambda of its own, for the
search to call (`tamalean.searchCompiled`). -/
@[noinline] def LeafView.ignore (f : Ctx Sig → Bool) : LeafView Sig → Ctx Sig → Bool :=
  fun _ ctx => f ctx

/-- **The expansion of a context has its classes**: it keeps its time equalities, in their order,
and adds orderings only. -/
theorem slotClasses_expand (ctx : Ctx Sig) : slotClasses ctx.expand = slotClasses ctx := by
  unfold Ctx.expand
  split
  · unfold slotClasses
    rw [List.foldl_flatMap]
    congr 1
    funext cls c
    cases c with
    | formula φ => rfl
    | node => rfl
    | edge => rfl
    | chain => rfl
    | _ => rfl
  · rfl

end Tamalean.Engine.Refutation.Checker
