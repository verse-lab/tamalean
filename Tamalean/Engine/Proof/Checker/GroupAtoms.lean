module

public import Tamalean.Engine.Proof.Checker.SolveFor

/-!
# Two atoms of an equation in a group: equal or apart

An equation in a group the carrier records is solved for a metavariable of coefficient `1` or
`-1` (`Reduction.solveFor`).  One whose atoms are applications of other symbols, or names, has
no such metavariable, and still has solutions: modulo Diffie–Hellman `h(?0) = h(?3)·~a·~b⁻¹`
holds where `?0 = ?3` and `~a = ~b`, and modulo xor `<~a, ~b> ⊕ ~c = <?x, ?y> ⊕ ~d` where
`?x = ~a`, `?y = ~b` and `~c = ~d`.  Tamarin's unification modulo AC finds them by matching the
factors, or the summands, of the two sides with one another.

`Reduction.splitGroupAtoms l r u v` is the case split behind such a matching, for one pair
(`checkSplitGroupAtomsReduction`): where the context has the equation `l = r` and `u` and `v`
are two different atoms of its sides after the context's definitions, in a group the carrier
records (`SymbolGroup.atomsP`), the two cases are

* **equal**: the equations of their arguments, where both are applications of one symbol the
  carrier normalizes argument-wise (`h(?0)` and `h(?3)` give `?0 = ?3`), and their own equation
  otherwise (a name and a sorted metavariable);
* **apart**: their negated equation.

Why the cases cover the context: under a valuation, the two atoms have one normal form or they
do not.  Where they do, an application at an argument-wise symbol normalizes argument by argument,
so its arguments have one normal form each.  Nothing else is read: the equation and the group
only say which pairs the reduction is for, and a carrier without groups gets no case.

Splitting every pair of a group equation's atoms ends where every two of them are equal or apart:
an atom then equal to another one is the other one after the substitution, and the equation is
one over pairwise-apart atoms.

The proofs about these definitions are in `GroupAtomsSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The equations of two atoms identified**: those of their arguments, where both are
applications of one symbol that the carrier normalizes argument-wise, with as many arguments, and
their own equation otherwise. -/
def atomEquations (T : GTheory Sig) (u v : Sig.GTermPattern) : List (Constraint Sig) :=
  match u, v with
  | .func f as, .func g bs =>
      if T.argwise f && decide (f = g) && as.length == bs.length then
        (as.zip bs).map fun e => Constraint.eqTerm e.1 e.2
      else [Constraint.eqTerm u v]
  | _, _ => [Constraint.eqTerm u v]

/-- `u` and `v` are atoms of the equation `l = r` in a group the carrier records: two of the
leaves of its sides below the group's symbols (`SymbolGroup.atomsP`). -/
def groupAtomsOf (T : GTheory Sig) (l r u v : Sig.GTermPattern) : Bool :=
  T.groups.any fun G =>
    let as := G.atomsP l ++ G.atomsP r
    as.contains u && as.contains v

/-- **The `splitGroupAtoms l r u v` reduction**: the context has the equation `l = r` (in either
orientation), and `u` and `v` are two different atoms of its sides after the context's
definitions, in a group the carrier records.  Two cases: the equations of the two atoms
identified (`atomEquations`), and their negated equation. -/
def checkSplitGroupAtomsReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (l r u v : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  if u != v && ctx.any (isEquationOf l r)
      && groupAtomsOf T (resolveN defs n l) (resolveN defs n r) u v then
    some [next.case registry.theory (atomEquations T u v) ctx,
      next.case registry.theory [.formula (.atom false (.mEq u v))] ctx]
  else none

end Tamalean.Engine.Refutation.Checker
