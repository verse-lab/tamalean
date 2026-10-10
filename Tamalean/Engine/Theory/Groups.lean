import Tamalean.Engine.Syntax.Pattern

/-!
# A group at symbols, as a law of a normalizer

Diffie–Hellman's exponents form a commutative group under `mult`, with `inv` and `one`; xor's
terms one under `⊕`, with `zero`, in which every element is its own inverse.  An equation in
such a group in which a metavariable occurs once at the group's level, with coefficient `1` or
`-1`, has exactly one solution for it: `?x · l = r` gives `?x = r · l⁻¹`.  Unification modulo
the group is unitary, and a step of it is a definition (`Reduction.solveFor`).

A **group at symbols** (`SymbolGroup`) names the operation, the inverse (none where every element
is its own) and the unit.  **The law** (`SymbolGroup.Law`), for a normalizer `nrm`, is three
equations up to `nrm`: `a · a⁻¹ = 1`, `(a · b⁻¹) · b = a` and `1 · a = a`.  It is all the solving
step needs: with the congruence of normalization, an equation `l = r` gives `l · r⁻¹ = 1`, and
`a · b⁻¹ = 1` gives `a = b` (`Law.div_eq_unit`, `Law.eq_of_div_eq_unit`).  Commutativity and
associativity are not part of it: the step compares open terms with the normalizer itself
(`openEq`), which uses them.  The carrier records the groups it has the law for
(`GTheory.groups`).

The law is three equations, so a layer of further equations keeps it: equal normal forms below
are equal normal forms above (`Law.of_coarser`).

Only a normalizer is mentioned, so it sits in the engine, below the carrier, and a theory's group
is in the theory's library.
-/

namespace Tamalean.Core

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

namespace SymbolGroup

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

/-- **The law of a group at symbols**, for the normalizer `nrm`: a term times its inverse is the
unit, dividing by a term and multiplying by it again gives the term back, and the unit times a
term is the term, up to `nrm`. -/
structure Law (nrm : GTerm TSig → GTerm TSig) (G : SymbolGroup TSig) : Prop where
  inv_right : ∀ a, nrm (G.mulT a (G.invT a)) = nrm G.unitT
  cancel : ∀ a b, nrm (G.mulT (G.mulT a (G.invT b)) b) = nrm a
  unit_left : ∀ a, nrm (G.mulT G.unitT a) = nrm a

end SymbolGroup

end Tamalean.Core
