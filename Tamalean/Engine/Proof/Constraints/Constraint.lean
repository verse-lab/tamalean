module

public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Normalized.ConstraintNormal
public import Tamalean.Engine.Proof.Matching.Unify

/-!
# The ceilings of a refutation context, and the supply of new names

The first slot and the first term meta a context leaves unused (`ctxSlotCeil`, `ctxTermCeil`).
The constraints themselves, and what they mean on a trace, are in `ConstraintLanguage.lean`.

A reduction does not scan its context for them.  It takes its new slots and metavariables from a
**supply** (`Supply`): the next of each, which the plan checker carries down a plan.  A case of a
reduction is a context with its supply (`Supply × Ctx Sig`): the supply of the reduction's
context, raised above the names of what the case adds (`Supply.case`), so it only grows, and a
name stays taken when its last occurrence leaves the context.  What a case adds is written in
normal form (`Constraint.toNormal`), which names nothing the constraints as given do not.  Every
slot and metavariable of a context is below its supply (`Supply.Bounds`, which the proof library
proves of the checker's cases).  The ceilings are what the supply is at the root of a plan
(`Supply.ofCtx`), and what that invariant is stated with.

The proofs about these definitions are in `ConstraintSound.lean` and `Extending.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

def ctxSlotCeil (ctx : Ctx Sig) : Nat :=
  (ctx.flatMap (fun c => c.timeMetas.map TimeMetaId.val)).foldr
    (fun v acc => max (v + 1) acc) 0

def ctxTermCeil (ctx : Ctx Sig) : Nat :=
  metaCeil (ctx.flatMap Constraint.termMetas)

/-- **A supply of new names**: the next term metavariable and the next slot.  A reduction takes
its new names from the supply of its context, from these two up, and gives each of its cases the
supply after it. -/
structure Supply where
  /-- The next term metavariable. -/
  term : Nat
  /-- The next slot. -/
  slot : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **The supply of a context by itself**: its ceilings.  What the supply is at the root of a
plan, and for one reduction checked on a context: there the context is scanned, once. -/
def Supply.ofCtx (ctx : Ctx Sig) : Supply :=
  ⟨ctxTermCeil ctx, ctxSlotCeil ctx⟩

/-- The supply raised above the names of the constraints `new`. -/
def Supply.over (next : Supply) (new : Ctx Sig) : Supply :=
  ⟨max next.term (ctxTermCeil new), max next.slot (ctxSlotCeil new)⟩

/-- **The case that adds `new` to the context `ctx`**, whose supply is `next`: `new` in front of
`ctx`, each constraint in normal form under the carrier `T` (`Constraint.toNormal`), with the
supply raised above the names of `new`.  Only `new` is scanned; the normal forms name nothing
`new` does not, so the case's supply bounds it, and it is the supply of `new` as given, whatever
the normalizer drops. -/
def Supply.case (next : Supply) (T : GTheory Sig) (new ctx : Ctx Sig) : Supply × Ctx Sig :=
  (next.over new, new.map (Constraint.toNormal T) ++ ctx)

/-- **The supply bounds the context**: every metavariable and every slot of the context is below
it, so a name taken from the supply is new to the context.  The ceilings of a context bound it;
a plan carries a bounding supply down from its root, and so does the search. -/
def Supply.Bounds (next : Supply) (ctx : Ctx Sig) : Prop :=
  ctxTermCeil ctx ≤ next.term ∧ ctxSlotCeil ctx ≤ next.slot

instance (next : Supply) (ctx : Ctx Sig) : Decidable (next.Bounds ctx) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The contexts of a reduction's cases, without their supplies. -/
def caseCtxs (cases : List (Supply × Ctx Sig)) : List (Ctx Sig) :=
  cases.map Prod.snd

end Tamalean.Engine.Refutation.Checker
