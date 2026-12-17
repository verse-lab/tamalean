module

public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Proof.Constraints.Constraint

/-!
# Solving an equation in a group for a metavariable

Modulo Diffie–Hellman, decomposing an equation between two irreducible exponentiations leaves an
equation between their exponents: `?E·~y = ?F·~x`, say, from the keys `X^~y` and `Y^~x` of two
parties.  The exponents form a commutative group, and `?E` occurs in the equation once, at the
group's level, with coefficient `1`: the equation has one solution for it, `?E = ?F·~x·~y⁻¹`.
Tamarin solves such an equation by unification modulo AC of the variants of its sides, which may
give several unifiers; in a group, unification with constants is unitary, and the solution is
a definition.

`Reduction.solveFor l r x t` is that step (`checkSolveForReduction`), for a group the carrier
records with its law (`GTheory.groups`, `SymbolGroup.Law`): where the context has the equation
`l = r`, `?x` does not occur in `t`, and the open patterns `?x · t⁻¹` and `l · r⁻¹` are equal
modulo the theory (`openEq`), its one case is the context with **the equation replaced by the
definition** `?x = t`.  The certificate names the equation in the orientation in which `?x` has
coefficient `1` in `l · r⁻¹`: a metavariable with coefficient `-1` is solved from the equation
named the other way round.

Why the case covers the context: under a valuation of the context, `l · r⁻¹` is the unit, so
`?x · t⁻¹` is too, and `?x = t`, by the group's law.  And back: under the definition `?x · t⁻¹`
is the unit, so `l · r⁻¹` is, and `l = r`.  So the case says what the context says, of the same
valuation, and nothing is forgotten by dropping the equation; the definition is then substituted
like any other (`Reduction.substitute`).

The check is structural: `openEq` normalizes the two open patterns and compares them, and the
arithmetic of the coefficients is the normalizer's.  A metavariable with another coefficient
(`?x·?x = ~a`), or with an occurrence inside an application of another symbol
(`?x·h(?x) = ~a`), has no `t` without `?x` that passes the comparison.

Nothing here is about Diffie–Hellman: the group is the carrier's record, and the same reduction
solves an equation in any group a carrier records, xor's included (its own inverse, `zero`).

The proofs about these definitions are in `SolveForSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The constraint is the equation `l = r`, in either orientation. -/
def isEquationOf (l r : Sig.GTermPattern) (c : Constraint Sig) : Bool :=
  c == Constraint.eqTerm l r || c == Constraint.eqTerm r l

/-- **The `solveFor l r x t` reduction**: the context has the equation `l = r` (in either
orientation), `?x` does not occur in `t`, and `?x · t⁻¹` and `l · r⁻¹` are equal modulo the
theory in a group the carrier records.  One case: the context with the equation replaced by the
definition `?x = t`.  A metavariable that leaves the context with the equation stays below the
case's supply, which is the context's, raised above the names of the definition: no later
reduction takes it for a new one. -/
def checkSolveForReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) (x : TermMetaId) (t : Sig.GTermPattern) :
    Option (List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if !t.metas.contains x && ctx.any (isEquationOf l r)
      && T.groups.any (fun G => openEq T (G.divP (.metaVar x) t) (G.divP l r)) then
    some [next.case T [Constraint.eqTerm (.metaVar x) t]
      (ctx.filter (fun c => !isEquationOf l r c))]
  else none

end Tamalean.Engine.Refutation.Checker
