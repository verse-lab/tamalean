module

public import Tamalean.Engine.Syntax.Pattern

/-!
# The variants of a symbol, as a law of a normalizer

Tamarin replaces a rule whose terms can be rewritten by its *variants*: the finitely many ways
an application `f(x₁, …, xₙ)` to normal forms normalizes, each with the shape its arguments have
and the result.  Its condition N1 then keeps the rule instances that are normal forms.  For
`fst`, an argument that is a pair `<a, b>` gives `a`, and otherwise `fst(x)` is a normal form;
Diffie–Hellman's `exp` has five such cases (`Tamalean.Metatheory.Theories.DHGroup.expVariants`).

A **table of variants** states this for one symbol (`SymbolVariants`): a list of cases
(`Variant`), each over metavariables of its own, with

* the patterns of the arguments;
* side equations modulo the theory;
* the patterns whose instances are normal forms (the normal-form condition of the case);
* the pattern of the result.

**The law** (`SymbolVariants.Cover`), for a normalizer `nrm`: for all arguments in normal form,
some case and some values in normal form of its metavariables give the arguments, satisfy the
side equations and the normal-form conditions, and the application normalizes to the result's
normal form.  The plan checker splits an equation whose side is such an application on the cases
(`Reduction.variants`); the law is why the cases cover every solution, and nothing says that a
case has one.  The carrier records the tables it has the law for (`GTheory.variants`).

**The rewriting law** (`SymbolVariants.Rewrites`) is about the cases that do not keep the
application (`Variant.keepsApplication`): such a case rewrites it.  Applied to the normal forms of
the case's argument patterns, the symbol gives no normal form, wherever each argument pattern
under a normal-form condition is normal at its root (its normal form is its symbol over its
arguments' normal forms).  `Cover` does not give it: a case that keeps the application and covers
every argument makes the table covering, whatever its other cases say.  Over the free theory, `f`
with the cases `f(?0, ?1)`, irreducible, and `f(f(?0, ?1), ?2) ↦ ?0` has the law `Cover`, and
`f(f(a, b), c)` is a normal form all the same.  A test that refutes an irreducible application
by reading a rewriting case's arguments off it needs the rewriting law.

A rewrite theory records them with a law that a layer of further equations keeps
(`SymbolVariants.CoverIn`): the values may be taken in any set of normal forms that is closed
under subterms and under the theory's own symbols (`NormalClosed`), such as the normal forms of
the layer of a model's equations over the theory.  It asks that the table mentions symbols of the
theory only (`SymbolVariants.inTheory`).

Only a normalizer is mentioned: no definition of a theory is needed to state the law, so it sits
in the engine, below the carrier, and a theory's table is in the theory's library.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {TSig : GTermSignature}

/-! ## Symbol discipline -/

mutual

/-- Every application in the pattern is headed by a symbol of the theory, and there are
no names. -/
def patInTheory (isOpaque : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .fresh _ | .const _ => false
  | .func f ps => !isOpaque f && patInTheoryList isOpaque ps

def patInTheoryList (isOpaque : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patInTheory isOpaque p && patInTheoryList isOpaque ps

end

/-! ## Tables of variants -/

/-- **One variant of an application** `f(x₁, …, xₙ)` to normal forms, over metavariables of its
own (`?0`, `?1`, …, which a split instantiates): the patterns of the arguments, side equations
modulo the theory, the patterns whose instances are normal forms, and the pattern of the
result. -/
structure Variant (TSig : GTermSignature) where
  /-- the patterns of the arguments -/
  args : List (GTermPattern TSig)
  /-- side equations, modulo the theory -/
  eqs : List (GTermPattern TSig × GTermPattern TSig) := []
  /-- the patterns whose instances are normal forms -/
  normal : List (GTermPattern TSig) := []
  /-- the pattern of the result -/
  result : GTermPattern TSig
  /-- the case may leave the application as it is: the rewriting law and the closer of
  irreducible applications do not read it -/
  mayKeep : Bool := false

namespace Variant

/-- Every pattern of the variant. -/
def patterns (c : Variant TSig) : List (GTermPattern TSig) :=
  c.args ++ c.eqs.flatMap (fun e => [e.1, e.2]) ++ c.normal ++ [c.result]

/-- The variant's metavariables. -/
def metas (c : Variant TSig) : List TermMetaId := c.patterns.flatMap (·.metas)

/-- **The values `σ` make the variant the one of `f(args)`**: its argument patterns normalize
to `args`, its side equations hold, the instances of its normal-form patterns are normal forms,
and `f(args)` normalizes to the normal form of its result. -/
def Matches (nrm : GTerm TSig → GTerm TSig) (f : TSig.FunSym) (c : Variant TSig)
    (args : List (GTerm TSig)) (σ : TermValuation TSig) : Prop :=
  c.args.map (fun p => nrm (p.eval σ)) = args ∧
  (∀ e ∈ c.eqs, nrm (e.1.eval σ) = nrm (e.2.eval σ)) ∧
  (∀ p ∈ c.normal, nrm (p.eval σ) = p.eval σ) ∧
  nrm (.func f args) = nrm (c.result.eval σ)

/-- **The case keeps the application** of `f`: its result is `f` of its own argument patterns,
and a normal form of the case.  Every other case rewrites the application
(`SymbolVariants.Rewrites`). -/
def keepsApplication (f : TSig.FunSym) (c : Variant TSig) : Bool :=
  decide (c.result = .func f c.args) && c.normal.contains c.result

/-- **The pattern is normal at its root under `σ`**, for the normalizer `nrm`: an application
whose instance normalizes to its symbol over its arguments' normal forms; a name or a
metavariable always is.  What the rewriting law asks of an argument pattern that a normal-form
condition is on. -/
def RootNormal (nrm : GTerm TSig → GTerm TSig) (σ : TermValuation TSig) :
    GTermPattern TSig → Prop
  | .func g ps => nrm ((GTermPattern.func g ps).eval σ) = .func g (ps.map fun q => nrm (q.eval σ))
  | _ => True

end Variant

/-- **The variants of a symbol**: the symbol, the number of its arguments, and the cases. -/
structure SymbolVariants (TSig : GTermSignature) where
  sym : TSig.FunSym
  arity : Nat
  cases : List (Variant TSig)
  /-- The search splits on the table equations only (`Search.variantEquationMoves`): no
  definition, sort condition or `KU` of an application of the symbol.  The tables of ground
  rules' heads are such (`GroundRules.ruleVariants`).  The checker reads every table alike. -/
  equationsOnly : Bool := false
  /-- The table is for sort conditions: `Reduction.sortVariants` takes it before the symbol's first
  table (`Checker.sortTableOf`), while every other reader that picks one table of a symbol takes
  the first (`Checker.variantsOf`), so a carrier lists it after that one.  A sum that never cancels
  has one (`SymbolNormalizer.sortTable?`). -/
  forSorts : Bool := false

/-- A set `P` of normal forms of `nrm` that is closed under subterms and under the normalized
application of a symbol of the theory (`inTheory`). -/
structure NormalClosed (nrm : GTerm TSig → GTerm TSig) (inTheory : TSig.FunSym → Bool)
    (P : GTerm TSig → Prop) : Prop where
  normal : ∀ t, P t → nrm t = t
  sub : ∀ t u, P t → u.IsSubterm t → P u
  app : ∀ f args, inTheory f = true → (∀ a ∈ args, P a) → P (nrm (.func f args))

namespace SymbolVariants

/-- **The law of a table of variants**, for the normalizer `nrm`: every application of the symbol
to normal forms is an instance of one of the cases, at normal-form values of its
metavariables. -/
def Cover (nrm : GTerm TSig → GTerm TSig) (V : SymbolVariants TSig) : Prop :=
  ∀ args, args.length = V.arity → (∀ a ∈ args, nrm a = a) →
    ∃ c ∈ V.cases, ∃ σ, (∀ m ∈ c.metas, nrm (σ m) = σ m) ∧ c.Matches nrm V.sym args σ

/-- **The law, in every closed set of normal forms** (`NormalClosed`): for arguments in the set,
the values of the case's metavariables can be taken in the set.  With the set of all normal
forms it is `Cover` (when they are closed under subterms); a layer of further equations keeps it,
with the set of its own normal forms. -/
def CoverIn (nrm : GTerm TSig → GTerm TSig) (inTheory : TSig.FunSym → Bool)
    (V : SymbolVariants TSig) : Prop :=
  ∀ P, NormalClosed nrm inTheory P → ∀ args, args.length = V.arity → (∀ a ∈ args, P a) →
    ∃ c ∈ V.cases, ∃ σ, (∀ m ∈ c.metas, P (σ m)) ∧ c.Matches nrm V.sym args σ

/-- **The rewriting law of a table**, for the normalizer `nrm`: a case that does not keep the
application (`Variant.keepsApplication`) and is not marked as one that may (`Variant.mayKeep`)
rewrites it.  At any values under which each of its
argument patterns that a normal-form condition is on is normal at its root
(`Variant.RootNormal`), the symbol applied to the normal forms of its argument patterns is no
normal form. -/
def Rewrites (nrm : GTerm TSig → GTerm TSig) (V : SymbolVariants TSig) : Prop :=
  ∀ c ∈ V.cases, c.keepsApplication V.sym = false → c.mayKeep = false → ∀ σ : TermValuation TSig,
    (∀ p ∈ c.args, p ∈ c.normal → Variant.RootNormal nrm σ p) →
      nrm (.func V.sym (c.args.map fun p => nrm (p.eval σ))) ≠
        .func V.sym (c.args.map fun p => nrm (p.eval σ))

/-- **The cases of a table say what the application is**, for the normalizer `nrm`: at any values
of a case's metavariables that satisfy its side equations, the application of the symbol to the
instances of its argument patterns has the normal form of the instance of its result.  The
converse of the law (`Cover`): a case that holds says no less than the application.  The splits
that replace a constraint by the cases (`defVariants`, `sortVariants`) read it, so that every
case implies what it replaces; a table whose cases are instances of the theory's equations has
it, as Diffie–Hellman's does (`Theories.DHGroup.expVariants_sound`). -/
def Sound (nrm : GTerm TSig → GTerm TSig) (V : SymbolVariants TSig) : Prop :=
  ∀ c ∈ V.cases, ∀ σ : TermValuation TSig, (∀ e ∈ c.eqs, nrm (e.1.eval σ) = nrm (e.2.eval σ)) →
    nrm (.func V.sym (c.args.map (·.eval σ))) = nrm (c.result.eval σ)

/-- The table mentions symbols of the theory only (its own symbol, and those of its cases'
patterns), and no name. -/
def inTheory (isOpaque : TSig.FunSym → Bool) (V : SymbolVariants TSig) : Bool :=
  !isOpaque V.sym && V.cases.all fun c => c.patterns.all (patInTheory isOpaque)

end SymbolVariants

end Tamalean.Engine
