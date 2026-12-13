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
normal form (`Constraint.toNormal`), which names nothing the constraints as given do not, and
without the sort conditions the context has already (`dropKnownSorts`): each step brings its
rule's side conditions again.  Every slot and metavariable of a context is below its supply
(`Supply.Bounds`, which the proof library proves of the checker's cases).  The ceilings are what
the supply is at the root of a plan (`Supply.ofCtx`), and what that invariant is stated with.

The proofs about these definitions are in `ConstraintSound.lean` and `Extending.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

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

/-- The constraint is a sort condition (`isFresh`, `isConst`): a side condition of a rule, which
each step of the rule brings again. -/
def Constraint.isSort : Constraint Sig → Bool
  | .termCondition _ => true
  | _ => false

/-- **The context has the sort condition `c`**: `c` is one, and one of the context's sort
conditions is `c`.  It compares `c` with the context's sort conditions only, by their
constructor first, which the kernel reads at little cost (`sortIn_iff`: for a sort condition, it
is membership). -/
def sortIn (ctx : Ctx Sig) : Constraint Sig → Bool
  | .termCondition e => ctx.any fun d => match d with
    | .termCondition e' => decide (e' = e)
    | _ => false
  | _ => false

/-- **The constraints `new` without the sort conditions `ctx` has already**, or that come earlier
in `new`, in order.  A sort condition kept is put in front of `ctx` for the rest of `new`, so a
second copy of it in `new` is dropped too.  Only sort conditions are tested, so a list without
them is kept as it is. -/
def dropKnownSorts (ctx : Ctx Sig) : Ctx Sig → Ctx Sig
  | [] => []
  | c :: new =>
    if c.isSort then
      if sortIn ctx c then dropKnownSorts ctx new else c :: dropKnownSorts (c :: ctx) new
    else c :: dropKnownSorts ctx new

/-- **The case that adds `new` to the context `ctx`**, whose supply is `next`: `new` in front of
`ctx`, each constraint in normal form under the carrier `T` (`Constraint.toNormal`), with the
supply raised above the names of `new`.  A sort condition that `ctx` has already, or that comes
earlier in `new`, is not added again (`dropKnownSorts`): about every step brings its rule's side
conditions as copies.  Only `new` is scanned for the supply; the normal forms name nothing `new`
does not, so the case's supply bounds it, and it is the supply of `new` as given, whatever the
normalizer and the drop leave out. -/
def Supply.case (next : Supply) (T : GTheory Sig) (new ctx : Ctx Sig) : Supply × Ctx Sig :=
  (next.over new, dropKnownSorts ctx (new.map (Constraint.toNormal T)) ++ ctx)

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

end Tamalean.Core.Refutation.Checker
