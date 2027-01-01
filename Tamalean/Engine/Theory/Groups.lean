module

public import Tamalean.Engine.Syntax.Pattern

/-!
# A group at symbols, as a law of a normalizer

Diffie–Hellman's exponents form a commutative group under `mult`, with `inv` and `one`; xor's
terms one under `⊕`, with `zero`, in which every element is its own inverse.  An equation in
such a group in which a metavariable occurs once at the group's level, with coefficient `1` or
`-1`, has exactly one solution for it: `?x · l = r` gives `?x = r · l⁻¹`.  Unification modulo
the group is unitary, and a step of it is a definition (`Reduction.solveFor`).

A **group at symbols** (`SymbolGroup`) names the operation, the inverse (none where every element
is its own) and the unit.  **The law** (`SymbolGroup.Law`), for a normalizer `nrm`, is five
equations up to `nrm`: `a · a⁻¹ = 1`, `(a · b⁻¹) · b = a`, `1 · a = a`, `a · b = b · a` and
`(a · b) · c = a · (b · c)`.  The first three are what the solving step's soundness needs: with
the congruence of normalization, an equation `l = r` gives `l · r⁻¹ = 1`, and `a · b⁻¹ = 1` gives
`a = b` (`Law.div_eq_unit`, `Law.eq_of_div_eq_unit`).  Commutativity and associativity are what
its completeness needs: the search reads the solution off the normalizer, `t` the normal form of
`?x · r · l⁻¹`, and the step accepts it where `?x · t⁻¹` and `l · r⁻¹` are equal open terms,
which holds in every commutative group (`Law.div_solution`).  The carrier records the groups it
has the law for (`GTheory.groups`).

The law is five equations, so a layer of further equations keeps it: equal normal forms below
are equal normal forms above (`Law.of_coarser`).

**The degree** of a term in the group (`SymbolGroup.degree`) counts the atoms of a kind with their
signs: an application of the operation adds its arguments' degrees, one of the inverse negates its
argument's, the unit has none, and every other term is an atom, of degree `1` if it is of the
kind and `0` if not.  **The degree law** (`SymbolGroup.DegreeLaw`), for a normalizer: on normal
forms the degree of every kind is additive, modulo `2` in a group whose every element is its own
inverse (`SymbolGroup.modulus`).  Normalizing cancels an atom against its inverse, or two copies
of an atom whose square is the unit, so it changes no degree; nor does identifying two atoms of
one kind.  So a term whose degree differs from another's never equals it, whatever its atoms are:
of all atoms, `(~a·~b)·(~c·~d)⁻¹` has degree `0`, so it is no name, no hash and no
exponentiation, which are atoms, and `~x ⊕ h(m)` has degree `0` modulo `2`, so it is no name
either; of the hashes, `~a·~b·~c⁻¹` has degree `0`, so it is no hash.  The search reads the law
to judge such a leaf closed (`Checker.groupConflict`), and the carrier records it next to the law
of each of its groups (`GTheory.groups`).  The law does not give it: in a group whose every
element is its own inverse, but whose inverse is a symbol `i` with `i(x) = x`, the three
equations hold, and `~a·~a` is the unit, of degree `0`, though the degrees of its factors add up
to `2`.
A layer of further equations keeps the degree law where it normalizes the group's symbols as
the theory below does (`DegreeLaw.of_layer`).

**A group with a merge** combines its atoms of one key: `henc(x, k)·henc(y, k)` is
`henc(x + y, k)`, or the unit.  That changes how many atoms there are, so the degree does not
count an atom with such a head (`SymbolGroup.keyed`), and the degree law holds of the rest.  What
this leaves out is stated where a table records such a group (`SymbolNormalizer.groups`).

**Torsion-freeness** (`SymbolGroup.TorsionFree`): a positive power of a term is the unit only
where the term is.  With it, an equation `zᵍ = dᵍ` has the one solution `z = d`: the root that an
equation whose metavariables all have coefficients other than `±1` (`?x·?x = ~a·~a`) needs.  A
carrier records which of its groups are torsion-free (`GTheory.torsionFree`), and the root of an
equation in such a group is a step of the checker (`Reduction.root`), with the change of variables
that brings an equation to one (`Reduction.changeVar`).

Only a normalizer is mentioned, so it sits in the engine, below the carrier, and a theory's group
is in the theory's library.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {TSig : GTermSignature}

/-- **A group at symbols**: its binary operation, its unary inverse (`none`: every element is its
own inverse, as for xor), and its unit, a symbol without arguments. -/
structure SymbolGroup (TSig : GTermSignature) where
  /-- the operation, binary -/
  op : TSig.FunSym
  /-- the inverse, unary; `none` when every element is its own -/
  inv : Option TSig.FunSym
  /-- the unit, without arguments -/
  unit : TSig.FunSym
  /-- the heads of the atoms a merge combines (`henc`, where `henc(x, k)·henc(y, k)` is
  `henc(x + y, k)`), which the degree does not count; none for a group without a merge -/
  keyed : List TSig.FunSym

namespace SymbolGroup

/-- The term is an application of a keyed head. -/
@[simp] def keyedAt (G : SymbolGroup TSig) : GTerm TSig → Bool
  | .func f _ => G.keyed.contains f
  | _ => false

/-- The product of two terms. -/
def mulT (G : SymbolGroup TSig) (a b : GTerm TSig) : GTerm TSig := .func G.op [a, b]

/-- The inverse of a term: the term itself where every element is its own inverse. -/
def invT (G : SymbolGroup TSig) (a : GTerm TSig) : GTerm TSig :=
  match G.inv with
  | some i => .func i [a]
  | none => a

/-- The unit. -/
def unitT (G : SymbolGroup TSig) : GTerm TSig := .func G.unit []

/-- `a · b⁻¹`, of two patterns. -/
def divP (G : SymbolGroup TSig) (a b : GTermPattern TSig) : GTermPattern TSig :=
  .func G.op [a, match G.inv with
    | some i => .func i [b]
    | none => b]

/-- **The atoms of a pattern in the group**: its leaves below the group's symbols, as the degree
counts them (`degree`). -/
def atomsP (G : SymbolGroup TSig) : GTermPattern TSig → List (GTermPattern TSig)
  | .func f [a, b] => if f = G.op then G.atomsP a ++ G.atomsP b else [.func f [a, b]]
  | .func f [a] => if G.inv = some f then G.atomsP a else [.func f [a]]
  | .func f [] => if f = G.unit then [] else [.func f []]
  | p => [p]

/-- **The law of a group at symbols**, for the normalizer `nrm`: a term times its inverse is the
unit, dividing by a term and multiplying by it again gives the term back, the unit times a
term is the term, and the operation is commutative and associative, up to `nrm`. -/
structure Law (nrm : GTerm TSig → GTerm TSig) (G : SymbolGroup TSig) : Prop where
  inv_right : ∀ a, nrm (G.mulT a (G.invT a)) = nrm G.unitT
  cancel : ∀ a b, nrm (G.mulT (G.mulT a (G.invT b)) b) = nrm a
  unit_left : ∀ a, nrm (G.mulT G.unitT a) = nrm a
  comm : ∀ a b, nrm (G.mulT a b) = nrm (G.mulT b a)
  assoc : ∀ a b c, nrm (G.mulT (G.mulT a b) c) = nrm (G.mulT a (G.mulT b c))

/-- The `n`-th power of a term: the unit for `0`, and `a · aⁿ` above. -/
def powT (G : SymbolGroup TSig) (a : GTerm TSig) : Nat → GTerm TSig
  | 0 => G.unitT
  | n + 1 => G.mulT a (G.powT a n)

/-- The `n`-th power of a pattern: the unit for `0`, and `a · aⁿ` above (`powT` of patterns). -/
def powP (G : SymbolGroup TSig) (a : GTermPattern TSig) : Nat → GTermPattern TSig
  | 0 => .func G.unit []
  | n + 1 => .func G.op [a, G.powP a n]

/-- The pattern is an application of a symbol of the group. -/
def headed (G : SymbolGroup TSig) : GTermPattern TSig → Bool
  | .func f _ => f == G.op || G.inv == some f || f == G.unit
  | _ => false

/-- **Torsion-freeness**, for the normalizer `nrm`: a positive power of a term is the unit only
where the term is.  Diffie–Hellman's exponents are a free abelian group, which is; xor's sums,
each its own inverse, are not. -/
def TorsionFree (nrm : GTerm TSig → GTerm TSig) (G : SymbolGroup TSig) : Prop :=
  ∀ n a, nrm (G.powT a (n + 1)) = nrm G.unitT → nrm a = nrm G.unitT

/-- **The degree of a term in the group**, of the atoms of the kind `p`: an application of the
operation adds its arguments' degrees, one of the inverse negates its argument's, the unit has
degree `0`, and every other term is an atom, of degree `1` if it is of the kind and its head is
not keyed, and `0` if not. -/
def degree (G : SymbolGroup TSig) (p : GTerm TSig → Bool) : GTerm TSig → Int
  | .func f [a, b] =>
      if f = G.op then G.degree p a + G.degree p b
      else bif p (.func f [a, b]) && !G.keyed.contains f then 1 else 0
  | .func f [a] =>
      if G.inv = some f then - G.degree p a
      else bif p (.func f [a]) && !G.keyed.contains f then 1 else 0
  | .func f [] => if f = G.unit then 0 else bif p (.func f []) && !G.keyed.contains f then 1 else 0
  | t => bif p t && !G.keyedAt t then 1 else 0

/-- What degrees are compared modulo: `0` (as integers) in a group with an inverse, `2` in one
whose every element is its own inverse. -/
def modulus (G : SymbolGroup TSig) : Int := if G.inv.isSome then 0 else 2

/-- **The degree law**, for the normalizer `nrm`: on normal forms the degree of a product is the
sum of the factors' degrees, that of an inverse the negation, and that of the unit `0`, of every
kind of atoms, modulo the group's modulus. -/
structure DegreeLaw (nrm : GTerm TSig → GTerm TSig) (G : SymbolGroup TSig) : Prop where
  mul : ∀ p a b, G.degree p (nrm (G.mulT a b)) % G.modulus =
    (G.degree p (nrm a) + G.degree p (nrm b)) % G.modulus
  inv : ∀ p a, G.degree p (nrm (G.invT a)) % G.modulus = (- G.degree p (nrm a)) % G.modulus
  unit : ∀ p, G.degree p (nrm G.unitT) % G.modulus = 0

/-- **The coefficient of `u` in `t`**: the occurrences of `u` among the atoms of `t`, with their
signs (the degree of the atoms equal to `u`). -/
def coeff (G : SymbolGroup TSig) (u t : GTerm TSig) : Int :=
  G.degree (fun s => decide (s = u)) t

/-- **The coefficient law**, the per-atom form of the degree law, for the normalizer `nrm`: on
normal forms the coefficient of every term in a product is the sum of its coefficients in the
factors, in an inverse the negation, and in the unit `0`, modulo the group's modulus.  So the
coefficient of a term in a group term's normal form is a sum over the group term's atoms, which
`Checker.atomConflict` reads: an equation between two group terms holds only where every term
has one coefficient on both sides.  The degree law gives it (`DegreeLaw.coeffLaw`). -/
structure CoeffLaw (nrm : GTerm TSig → GTerm TSig) (G : SymbolGroup TSig) : Prop where
  mul : ∀ u a b, G.coeff u (nrm (G.mulT a b)) % G.modulus =
    (G.coeff u (nrm a) + G.coeff u (nrm b)) % G.modulus
  inv : ∀ u a, G.coeff u (nrm (G.invT a)) % G.modulus = (- G.coeff u (nrm a)) % G.modulus
  unit : ∀ u, G.coeff u (nrm G.unitT) % G.modulus = 0

/-- The group's symbols, its operation, its inverse and its unit, are symbols of the theory
(`isOpaque` is `false` at each). -/
def inTheory (isOpaque : TSig.FunSym → Bool) (G : SymbolGroup TSig) : Bool :=
  !isOpaque G.op && G.inv.all (!isOpaque ·) && !isOpaque G.unit

/-- The group has an inverse symbol. -/
@[noinline] def hasInverse (G : SymbolGroup TSig) : Bool := G.inv.isSome

end SymbolGroup

/-- **A commutative ring at symbols**: its product, its sum with the sum's inverse and unit (the
ring's zero), and the product's unit.  Diffie–Hellman's additive exponents are one. -/
structure SymbolRing (TSig : GTermSignature) where
  /-- the product, binary -/
  mul : TSig.FunSym
  /-- the sum, binary -/
  add : TSig.FunSym
  /-- the sum's inverse, unary -/
  neg : TSig.FunSym
  /-- the zero, without arguments -/
  zero : TSig.FunSym
  /-- the product's unit, without arguments -/
  one : TSig.FunSym

namespace SymbolRing

/-- **Cancellation**, for the normalizer `nrm`: the zero is a normal form, and a factor that is
not zero cancels, `c·a = c·b` giving `a = b`, up to `nrm`.  A ring whose normal forms denote
the elements of an integral domain has it: there `c·(a - b) = 0` gives `a = b`. -/
structure CancelLaw (nrm : GTerm TSig → GTerm TSig) (R : SymbolRing TSig) : Prop where
  zero : nrm (.func R.zero []) = .func R.zero []
  cancel : ∀ c a b, nrm c ≠ .func R.zero [] →
    nrm (.func R.mul [c, a]) = nrm (.func R.mul [c, b]) → nrm a = nrm b

/-- The product and the zero are symbols of the theory (`isOpaque` is `false` at each). -/
def inTheory (isOpaque : TSig.FunSym → Bool) (R : SymbolRing TSig) : Bool :=
  !isOpaque R.mul && !isOpaque R.zero

end SymbolRing

end Tamalean.Engine
