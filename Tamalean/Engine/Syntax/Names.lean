module

import Tamalean.Engine.Syntax.Formula
import Tamalean.Engine.Syntax.Rule
public import Tamalean.Engine.Syntax.Term

/-!
# Public names without a prime

A public name has a prime when its string contains `'`.  No quoted name of Tamarin has one: its
lexer reads `'…'` up to the next prime or newline, and the `.spthy` reader scans the same way.
The construction of a trace from a solved leaf names the public variables the leaf leaves open
`A'`, `B'`, … (`SolvedForm.publicName`), so that these names are none of a leaf and a model whose
names have no prime.

This module has the test on a name (`unprimedName`) and on a ground term (`GTerm.unprimed`).  A
pattern, a fact, a formula or a rule has no public name with a prime when every leaf of it passes
`GTerm.unprimed`: the shape test `ShapeTest.concrete GTerm.unprimed`, one of the scope's
(`ShapeTest.scope`).
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

/-! ## Public names without a prime -/

/-- **The name has no prime** (`'`), as no quoted name of Tamarin has.  Every name the
construction gives an open public variable has one (`SolvedForm.publicName`). -/
def unprimedName (c : String) : Bool := !c.toList.contains '\''

end Tamalean.Core

namespace Tamalean.Spec.Syntax

open Tamalean.Core

namespace GTerm

variable {TSig : GTermSignature}

mutual
/-- **No public name of the term has a prime** (`unprimedName`), by structural recursion, so that
the kernel decides it. -/
def unprimed : GTerm TSig → Bool
  | .fresh _ => true
  | .const c => unprimedName c
  | .func _ args => unprimedList args

/-- `unprimed` of every term of the list. -/
def unprimedList : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => unprimed t && unprimedList ts
end

@[simp] theorem unprimedList_eq (ts : List (GTerm TSig)) : unprimedList ts = ts.all unprimed := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [unprimedList, ih]

@[simp] theorem unprimed_fresh (n : Nat) : (fresh (TSig := TSig) n).unprimed = true := rfl

@[simp] theorem unprimed_const (c : String) :
    (const (TSig := TSig) c).unprimed = unprimedName c := rfl

@[simp] theorem unprimed_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (func f args).unprimed = args.all unprimed := by
  rw [show (func f args).unprimed = unprimedList args from rfl, unprimedList_eq]

end GTerm

end Tamalean.Spec.Syntax
