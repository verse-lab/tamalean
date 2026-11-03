module

public import Tamalean.Engine.Proof.Checker.DefVariants

/-!
# Linear moves in a group, and the naming of a sorted group term

An equation in a group whose metavariables all have coefficients other than `±1` is not solved
for any of them (`Reduction.solveFor`): `?x·?x = ~a·~a`, or `?x·?x·?y·?y·?y = ~a` modulo
Diffie–Hellman.  Over the integers it is a linear equation, `2x = 2a` or `2x + 3y = a`, and is
solved as such: by changes of variables, each a step of Euclid's algorithm on two coefficients,
until one metavariable is left or one has coefficient `±1`; and then by a root.  Tamarin unifies
the exponents modulo AC after their variants, which gives several unifiers; in a free abelian
group the unifier is one, and these steps find it.

* `Reduction.changeVar x f s` (`checkChangeVarReduction`) **adds the definition** `?x = ?k · s`,
  where `?k` is the next metavariable of the supply and `·` is `f`, the operation of a group the
  carrier records.  Every value of `?x` is one: `?k` is `?x · s⁻¹`, by the group's law.  From
  `?x·?x·?y·?y·?y = ~a`, the definition `?x = ?k·?y⁻¹` gives `?k·?k·?y = ~a` once substituted,
  which `solveFor` solves for `?y`.
* `Reduction.root l r a b g` (`checkRootReduction`) **replaces the equation** `l = r` by `a = b`,
  where `l · r⁻¹` and `(a · b⁻¹)ᵍ`, `g > 0`, are equal modulo the theory as open patterns (`openEq`)
  in a group the carrier records as torsion-free (`GTheory.torsionFree`).  The two say the same:
  a power of a term is the unit exactly where the term is.  From `?x·?x = ~a·~a`, with `a = ?x`,
  `b = ~a` and `g = 2`, the case is `?x = ~a`.  An equation whose constant part is not a power,
  `?x·?x = ~a`, has no root.

A sort condition on a group term has the same trouble: `isFresh(?x·?y)` is met where `?x·?y`
is a fresh name, and no closer and no move decides it.

* `Reduction.nameTerm c` (`checkNameTermReduction`) **names the term** of the sort condition `c`,
  an application of a symbol of a group the carrier records: the condition is on `?k` instead, the
  next metavariable of the supply, with the equation of the term with `?k`.  From
  `isFresh(?x·?y)`, the case has `isFresh(?k)` and `?x·?y = ?k`, which `solveFor` solves for `?y`.

Each case says what the context says, of a valuation extended at `?k`: the change of variables
and the naming add a definition of a new metavariable, and the root an equivalent equation.
Nothing here is about Diffie–Hellman: the groups are the carrier's records, and xor's sums are a
group too, in which every coefficient is `0` or `1` and so only the naming is needed.

The proofs about these definitions are in `GroupMovesSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The `changeVar x f s` reduction**: `f` is the operation of a group the carrier records,
and `?x` and `s` are not `?k`, the next metavariable of the supply.  One case: the context with
the definition `?x = f(?k, s)`. -/
def checkChangeVarReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (f : Sig.FunSym) (s : Sig.GTermPattern) :
    Option (List (Supply × Ctx Sig)) :=
  let k : TermMetaId := ⟨next.term⟩
  if x != k && !s.metas.contains k && registry.theory.groups.any (·.op == f) then
    some [next.case [Constraint.eqTerm (.metaVar x) (.func f [.metaVar k, s])] ctx]
  else none

/-- **The `root l r a b g` reduction**: the context has the equation `l = r` (in either
orientation), `g` is positive, and `l · r⁻¹` and `(a · b⁻¹)ᵍ` are equal modulo the theory in a
torsion-free group the carrier records.  One case: the context with the equation replaced by
`a = b`. -/
def checkRootReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (l r a b : Sig.GTermPattern) (g : Nat) : Option (List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if decide (0 < g) && ctx.any (isEquationOf l r) && T.groups.any (fun G =>
      T.torsionFree G && openEq T (G.divP l r) (G.powP (G.divP a b) g)) then
    some [next.case [Constraint.eqTerm a b] (ctx.filter (fun c => !isEquationOf l r c))]
  else none

/-- **The `nameTerm c` reduction**: the context has the sort condition `c`, on an application of
a symbol of a group the carrier records.  One case: the context with the condition on `?k`, the
next metavariable of the supply, instead, and the equation of the term with `?k`. -/
def checkNameTermReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Option (List (Supply × Ctx Sig)) :=
  let t := condPattern c
  let k : TermMetaId := ⟨next.term⟩
  if ctx.contains (Constraint.termCondition c) && registry.theory.groups.any (·.headed t) then
    some [next.case [Constraint.termCondition (sortOn c (.metaVar k)),
      Constraint.eqTerm t (.metaVar k)] (ctx.filter fun d => !(d == Constraint.termCondition c))]
  else none

end Tamalean.Core.Refutation.Checker
