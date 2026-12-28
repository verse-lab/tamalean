module

public import Tamalean.Spec.Model.Signature

/-!
# Symbol equality that runs compiled, for the search

A model the frontend generates declares its symbols as enumerations (`inductive Fun | … deriving
DecidableEq`) in the user's file, and its signature takes the derived instances.  That file is not
precompiled, so the derived instances run in Lean's interpreter, and the compiled search, which
compares two symbols at almost every step, would call them through an interpreter stub each time
(on a large model, more than half of `certify`'s time).

So the search runs over a copy of the signature, `enumBoxed Sig`, whose equalities are
`enumDecEqBox d`.  `enumDecEqBox d` is `⟨d⟩` to the kernel, so the copy is `Sig` itself (`rfl`).
Its compiled implementation, from the engine's precompiled library, puts a compiled closure in the
box, which compares the two values' runtime representations and asks `d` only when they do not
settle it.  The search tactics evaluate the search with the copy in place of the signature
(`SearchCompiled.boxSymbols`), so the closure the search calls is the compiled one.  The search's
answers are data (plans, traces), which the checker checks over the model's own signature: no
check runs this code, whether the kernel's or compiled code's (`tamalean.check "native"`;
`scripts/guards/AxiomGate.lean` checks).

**Why the compiled closure computes what `d` does, on an enumeration.**  Where its type is a
parameter, as it is in the search, compiled code stores a value of an enumeration (an inductive
type whose constructors take no arguments) as a boxed scalar: the constructor's index `i` as the
word `2i + 1`, an odd number, where an object is a pointer, an even one.  `scalarEq` answers from
the words where it can: equal words are one value (for any type), and two distinct scalars are
two distinct constructors, which `d` tells apart too.  Both answers are `decide (a = b)`, so the
closure returns the `Decidable` value `d` returns (`Decidable (a = b)` has one value per truth
value).  So the compiled search computes the Lean functions the completeness statements are
about, only faster.

The second rule holds for enumerations only: on a quotient, or any type whose equality is not
that of its representation, two distinct scalars may be equal.  So the search tactics box the
equality of a signature's function, fact or action symbols only where that type is an
enumeration, and leave the others as they are (a subtype of declarations, `Fin n`).  The one other caller compares two lists
(`Search.LeafIndex.after`), whose only scalar is the empty list, so that two distinct scalars
never meet there.

No axiom and no proof depends on the compiled code: the kernel reads `enumDecEqBox d` as `⟨d⟩`
and `scalarEq a b k` as `k ()`; `implemented_by` only tells the compiler what to run.
-/

@[expose] public section

namespace Tamalean.Engine

/-- The compiled `scalarEq`: two values with the same runtime representation are equal, two
distinct scalars are different, and only otherwise is `k` asked. -/
@[inline] unsafe def scalarEqUnsafe {α : Type} (a b : α) (k : Unit → Bool) : Bool :=
  let pa := ptrAddrUnsafe a
  let pb := ptrAddrUnsafe b
  if pa == pb then true
  else if pa % 2 == 1 && pb % 2 == 1 then false
  else k ()

/-- `k ()`, where `k ()` decides `a = b` for values of an enumeration; compiled, it is answered
from the two values' runtime representations where they settle it (see the module doc). -/
@[implemented_by scalarEqUnsafe]
def scalarEq {α : Type} (a b : α) (k : Unit → Bool) : Bool := k ()

/-- `d`'s answer, by way of `scalarEq`. -/
def scalarDecEq {α : Type} (d : DecidableEq α) : DecidableEq α := fun a b =>
  match h : scalarEq a b (fun _ => @decide (a = b) (d a b)) with
  | true => .isTrue (of_decide_eq_true (inst := d a b) h)
  | false => .isFalse (of_decide_eq_false (inst := d a b) h)

/-- A decision procedure in a box.  The box is not a function, so interpreted code takes the box
the compiled `enumDecEqBox` returns as it is, with the compiled closure in it, instead of building
a closure of its own. -/
structure EqBox (α : Type) where
  eq : DecidableEq α

/-- The compiled `enumDecEqBox`: the closure is built here, by compiled code. -/
@[noinline, nospecialize] def enumDecEqBoxImpl {α : Type} (d : DecidableEq α) : EqBox α :=
  ⟨scalarDecEq d⟩

/-- `⟨d⟩`, whose compiled closure answers from the runtime representations where they settle it.
For an enumeration's derived instance `d` only (see the module doc). -/
@[reducible, implemented_by enumDecEqBoxImpl]
def enumDecEqBox {α : Type} (d : DecidableEq α) : EqBox α := ⟨d⟩

/-- **The signature `Sig`, its symbols compared by compiled closures**: the equality of the
function, fact and action symbols boxed (`enumDecEqBox`) where `fn`, `fact` and `act` say, so that
the kernel reads it as `Sig`.  Each flag only where that symbol type is an enumeration (see the
module doc); the search tactics run the search over it (`SearchCompiled.boxSymbols`). -/
def enumBoxed (Sig : Tamalean.Spec.GProtocolSignature) (fn fact act : Bool := true) :
    Tamalean.Spec.GProtocolSignature :=
  { Sig with
    deqFun := bif fn then (enumDecEqBox Sig.deqFun).eq else Sig.deqFun
    deqFact := bif fact then (enumDecEqBox Sig.deqFact).eq else Sig.deqFact
    deqAction := bif act then (enumDecEqBox Sig.deqAction).eq else Sig.deqAction }

end Tamalean.Engine
