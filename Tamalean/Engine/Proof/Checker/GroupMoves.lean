module

public import Tamalean.Engine.Proof.Checker.DefVariants
public import Tamalean.Engine.Proof.Checker.SolveFor

/-!
# The naming of a sorted group term, linear moves in a group, and ring cancellation

A sort condition on a group term has no closer and no move that decides it: `isFresh(?x·?y)` is
met where `?x·?y` is a fresh name, which modulo Diffie–Hellman it can be.

* `Reduction.nameTerm c` (`checkNameTermReduction`) **names the term** of the sort condition `c`,
  an application of a symbol of a group the carrier records: the condition is on `?k` instead, the
  next metavariable of the supply, with the equation of the term with `?k`.  From
  `isFresh(?x·?y)`, the case has `isFresh(?k)` and `?x·?y = ?k`, which `solveFor` solves for `?y`.

An equation in a group whose metavariables all have coefficients other than `±1` is not solved
for any of them (`Reduction.solveFor`): `?x·?x = ~a·~a`, or `?x·?x·?y·?y·?y = ~a` modulo
Diffie–Hellman.  Over the integers it is a linear equation, `2x = 2a` or `2x + 3y = a`, and is
solved as one: by changes of variables, each a step of Euclid's algorithm on two coefficients,
until one metavariable has coefficient `±1`, or one is left; and then by a root.

* `Reduction.changeVar x f s` (`checkChangeVarReduction`) **adds the definition** `?x = ?k · s`,
  where `?k` is the next metavariable of the supply and `·` is `f`, the operation of a group the
  carrier records.  Every value of `?x` is one: `?k` is `?x · s⁻¹`, by the group's law.  From
  `?x·?x·?y·?y·?y = ~a`, the definition `?x = ?k·?y⁻¹` gives `?k·?k·?y = ~a` once
  substituted, which `solveFor` solves for `?y`.
* `Reduction.root l r a b g` (`checkRootReduction`) **replaces the equation** `l = r` by `a = b`,
  where `l · r⁻¹` and `(a · b⁻¹)ᵍ`, `g > 0`, are equal modulo the theory as open patterns (`openEq`)
  in a group the carrier records as torsion-free (`GTheory.torsionFree`).  The two say the same:
  a positive power of a term is the unit exactly where the term is.  From `?x·?x = ~a·~a`, with
  `a = ?x`, `b = ~a` and `g = 2`, the case is `?x = ~a`.  An equation whose other atoms'
  coefficients the metavariable's does not divide, `?x·?x = ~a`, has no root: the divisibility
  test closes it (`atomConflict`).

A product in a commutative ring has no inverse, so `solveFor` does not solve `c·?y = c·~a`; but
where `c` is never zero, the ring's cancellation (`SymbolRing.CancelLaw`) gives `?y = ~a`.

* `Reduction.cancel l r c a b` (`checkCancelReduction`) **replaces the equation** `l = r` by
  `a = b`, where `l` and `c·a`, and `r` and `c·b`, are equal modulo the theory as open patterns,
  in a ring the carrier records (`GTheory.rings`), and `c` is never zero (`neverZero`): it has a
  normal form that is not the zero under every valuation that realizes the context.  From
  `~b·?y = ~a·~b`, with `c = ~b`, `a = ?y` and `b = ~a`, the case is `?y = ~a`.

Each case says what the context says, of a valuation extended at `?k`: the naming and the change
of variables add a definition of a new metavariable, and the root and the cancellation an
equivalent equation.
Nothing here is about Diffie–Hellman: the groups are the carrier's records, and xor's sums are a
group too, in which every coefficient is `0` or `1`, so that only the naming applies; xor's group
is not torsion-free.

The proofs about these definitions are in `GroupMovesSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The `nameTerm c` reduction**: the context has the sort condition `c`, on an application of
a symbol of a group the carrier records.  One case: the context with the condition on `?k`, the
next metavariable of the supply, instead, and the equation of the term with `?k`. -/
def checkNameTermReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Option (List (Supply × Ctx Sig)) :=
  let t := condPattern c
  let k : TermMetaId := ⟨next.term⟩
  if ctx.contains (Constraint.termCondition c) && registry.theory.groups.any (·.headed t) then
    some [next.case registry.theory [Constraint.termCondition (sortOn c (.metaVar k)),
      Constraint.eqTerm t (.metaVar k)] (ctx.filter fun d => !(d == Constraint.termCondition c))]
  else none

/-- **The `changeVar x f s` reduction**: `f` is the operation of a group the carrier records, and
`?x` and `s` are not `?k`, the next metavariable of the supply.  One case: the context with the
definition `?x = f(?k, s)`. -/
def checkChangeVarReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (f : Sig.FunSym) (s : Sig.GTermPattern) :
    Option (List (Supply × Ctx Sig)) :=
  let k : TermMetaId := ⟨next.term⟩
  if x != k && !s.metas.contains k && registry.theory.groups.any (·.op == f) then
    some [next.case registry.theory [Constraint.eqTerm (.metaVar x) (.func f [.metaVar k, s])] ctx]
  else none

/-- **The `root l r a b g` reduction**: the context has the equation `l = r` (in either
orientation), `g` is positive, and `l · r⁻¹` and `(a · b⁻¹)ᵍ` are equal modulo the theory in a
torsion-free group the carrier records.  One case: the context with the equation replaced by
`a = b`. -/
def checkRootReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (l r a b : Sig.GTermPattern) (g : Nat) : Option (List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if decide (0 < g) && ctx.any (isEquationOf l r) && T.groups.any (fun G =>
      T.torsionFree G && openEq T (G.divP l r) (G.powP (G.divP a b) g)) then
    some [next.case T [Constraint.eqTerm a b] (ctx.filter (fun c => !isEquationOf l r c))]
  else none

/-- **A factor that is never zero** in the ring `R`, where the context holds: the head test of the
sorted-clash closer (`mayBeHeaded`), with the metavariables the context sorts as atoms, finds that
no normal form of `c` is headed by the zero, of `c` itself or of `c` after the context's
definitions (as `sortedClash` reads them).  It accepts a name, a sorted metavariable, an
application whose head the carrier keeps (`headKept`) other than the zero, an application where
no case of its head's table that the arguments allow has a result that may be headed by the zero
(`exp('g', ?y)`; `~a·~b`, whose names rule out the cases of a zero factor), and a term the
definitions make one of these.  It refuses an unsorted metavariable (`?z·?x = ?z·?y` holds at
`?z = DH_zero`) and, over `diffie-hellman-additive`, every sum and every negation, whose symbols
have no table: `~1 + ?4` is zero at `?4 = neg(~1)`, but `~1 + ~2` and `neg(~1)` are never zero. -/
def neverZero (T : GTheory Sig) (ctx : Ctx Sig) (R : SymbolRing Sig.toGTermSignature)
    (c : Sig.GTermPattern) : Bool :=
  !mayBeHeaded T (atomMetas ctx) R.zero c ||
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    !mayBeHeaded T (closeUnderDefs defs n (atomMetas ctx)) R.zero (resolveN defs n c)

/-- **The `cancel l r c a b` reduction**: the context has the equation `l = r` (in either
orientation), and in a ring the carrier records, `c` is never zero and `l` and `c·a`, and `r` and
`c·b`, are equal modulo the theory.  One case: the context with the equation replaced by
`a = b`. -/
def checkCancelReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) (l r c a b : Sig.GTermPattern) :
    Option (List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if ctx.any (isEquationOf l r) && T.rings.any (fun R => neverZero T ctx R c &&
      openEq T l (.func R.mul [c, a]) && openEq T r (.func R.mul [c, b])) then
    some [next.case T [Constraint.eqTerm a b] (ctx.filter (fun d => !isEquationOf l r d))]
  else none

end Tamalean.Engine.Refutation.Checker
