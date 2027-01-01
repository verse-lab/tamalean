module

public import Tamalean.Engine.Theory.ACNormalize
public import Tamalean.Engine.Theory.ClashGated
public import Tamalean.Engine.Theory.Theory

/-!
# Rewriting modulo AC: the upper layer of `E = R ⊎ AC`

Tamarin splits an equational theory into a convergent rewrite system `R` and an AC part
that `R` is taken modulo.  Here the certified AC engine (`ACNormalize*`) is the **lower**
layer; an `RTheory` is the **upper** one: a single bottom-up normalizing constructor
`top` for the whole theory `ac.equations ++ rules`, certified against the
`Normalization.NormalizerCert` specification, whose normal forms are *already AC-normal*
(`acNormal` — "only AC reaches the solver").

There is deliberately no rewrite-to-fixpoint loop and no AC unification (plan decision
D4): at each node the normal form is a function of the already-normal children, and the
kernel never unifies.

What a theory has to supply beyond `NormalizerCert`:

* `rules_freshFree` — no rule mentions a fresh name (decided by evaluation);
* `fresh_occurs` — the **weak** freshness law.  Unit and nilpotence laws genuinely break
  the strong one (`x ⊕ 0 = x` at `x := ~n`), so `GTheory.ofRTheory` sets
  `freshSafe := false`;
* `gated` — which heads keep their shape, and which are argument-wise, under `norm top`,
  so the checker's clash test is sound (`ClashGated.lean`); and optionally `towerHead`, the
  symbols of the theory whose towers over an atom stay in the tower (`TowerTop`), which the clash
  test reads too, and `keepsArgs`, the symbols of the theory at which normalization is
  argument-wise at the declared arity (`KeepsArgs`), whose equations the checker splits;
* `subtermNormal` — a subterm of a normal form is a normal form, which every theory proves
  from its constructor's `TopCanon` (`Normalization.isNormalized_of_subterm`), and which the
  layer of a model's equations keeps.

The carrier of a rewrite theory (`GTheory.ofRTheory`) takes the AC engine at `ac` for its AC
canonicalization (`GTheory.acCanon`), with its law (`ACCanonical`) from `acNormal` and the AC
engine's head law: so the normal-form condition up to the arrangement of AC factors needs nothing
more of a theory.

`RTheory.ofAC A` is the degenerate instance (no rules): `GTheory.ofRTheory` of it normalizes by
the AC normalizer, definitionally, and has the strong freshness law.

The proofs about these definitions are in `RTheorySound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

/-- **A rewrite theory modulo AC.**  One bottom-up normalizing constructor `top`,
certified good for the AC equations together with the rules, whose normal forms are
AC-normal, which never invents a fresh name, and whose clash gates are sound. -/
structure RTheory (TSig : GTermSignature) where
  /-- the AC layer the rules are taken modulo -/
  ac : AC.ACSpec TSig
  /-- the non-AC equations (the rewrite rules, read as equations) -/
  rules : Equations TSig
  /-- the normalizing constructor for the whole theory -/
  top : NormConstructor TSig
  /-- `top` is a good normalizing constructor for `ac.equations ++ rules` -/
  cert : NormalizerCert (ac.equations ++ rules) top
  /-- no rule mentions a fresh name, as in Tamarin, whose equations never do: with it the
  carrier compares open terms (`GTheory.freshSubstStable`) -/
  rules_freshFree : Equations.freshFree rules = true
  /-- the weak freshness law -/
  fresh_occurs : NormFreshOccurs (norm top)
  /-- normal forms are already AC-normal: only AC reaches the solver -/
  acNormal : ∀ t, norm (AC.acTop ac) (norm top t) = norm top t
  /-- a subterm of a normal form is a normal form (`SubtermNormal`) -/
  subtermNormal : SubtermNormal (norm top)
  /-- heads at which normalization is argument-wise -/
  isOpaque : TSig.FunSym → Bool
  /-- heads at which normalization keeps the head symbol and arity -/
  shapeSafe : TSig.FunSym → Bool
  /-- the gates are sound for `norm top` -/
  gated : GTermPattern.GatedShape (norm top) isOpaque shapeSafe
  /-- the AC heads are symbols of the theory: so two theories with no symbol in common have
  distinct AC heads, and their union is a theory (`RTheory.join`) -/
  acInTheory : ∀ d ∈ ac.decls, isOpaque d.head = false
  /-- symbols of the theory whose towers over an atom normalize into the tower over that atom
  (Diffie–Hellman's `exp`), which the clash test separates from other heads
  (`GTermPattern.towerApart`) -/
  towerHead : TSig.FunSym → Bool := constFalse
  towerHead_sound :
      ∀ f, towerHead f = true → isOpaque f = false ∧ GTermPattern.TowerTop top f := by
    intro f h
    simp at h
  /-- symbols at which normalization is argument-wise at the declared arity (`KeepsArgs`), whose
  equations the checker splits (`GTheory.keepsArgs`): homomorphic encryption's `henc`, which no rule
  rewrites on normal arguments.  Kept apart from `isOpaque`, which also says that a symbol is not
  the theory's; like `shapeSafe`, it may admit opaque symbols, which a layer of further equations
  or a union drops -/
  keepsArgs : TSig.FunSym → Bool := constFalse
  keepsArgs_sound : ∀ f, keepsArgs f = true → KeepsArgs (norm top) f := by
    intro f h
    simp at h
  /-- whether the alien-head law is known: a symbol of the theory yields an opaque-headed
  result only by exposing a subterm of an argument -/
  alienHead : Bool := false
  alienHead_sound : alienHead = true → NormOpaqueOccurs (norm top) (fun f => !isOpaque f) := by
    intro h
    simp at h
  /-- the tables of variants the theory has the two laws for (`GTheory.variants`), the covering
  law also in the form a layer of destructor or ground equations keeps: in every closed set of
  normal forms (`SymbolVariants.CoverIn`); over symbols of the theory only, and with the
  rewriting law (`SymbolVariants.Rewrites`), which a layer keeps as it is
  (`SymbolVariants.Rewrites.layer`) -/
  variants : List (SymbolVariants TSig) := []
  variants_sound : ∀ V ∈ variants,
      V.Cover (norm top) ∧ V.CoverIn (norm top) (fun f => !isOpaque f) ∧
        V.inTheory isOpaque = true ∧ V.Rewrites (norm top) := by
    intro V h
    cases h
  /-- the tables of variants the theory has the two laws for at its own normalizer only
  (`GTheory.variants`): a layer of further equations need not keep them.  The tables of the
  ground equations' heads (`DestructorRules.groundVariants`), whose cases mention the base's
  constructors -/
  topVariants : List (SymbolVariants TSig) := []
  topVariants_sound : ∀ V ∈ topVariants, V.Cover (norm top) ∧ V.Rewrites (norm top) := by
    intro V h
    cases h
  /-- the groups at symbols the theory has the two laws for (`GTheory.groups`), over symbols of
  the theory only; a layer of further equations keeps the law
  (`SymbolGroup.Law.of_isNormalizingFor`) and the degree law (`SymbolGroup.DegreeLaw.of_layer`) -/
  groups : List (SymbolGroup TSig) := []
  groups_sound : ∀ G ∈ groups,
      G.Law (norm top) ∧ G.DegreeLaw (norm top) ∧ G.inTheory isOpaque = true := by
    intro G h
    cases h
  /-- the torsion-free groups among them (`GTheory.torsionFree`) -/
  torsionFree : SymbolGroup TSig → Bool := constFalse
  torsionFree_sound : ∀ G ∈ groups, torsionFree G = true → G.TorsionFree (norm top) := by
    intro _ _ h
    simp at h
  /-- the commutative rings at symbols the theory has cancellation for (`GTheory.rings`), whose
  product is a symbol of the theory -/
  rings : List (SymbolRing TSig) := []
  rings_sound : ∀ R ∈ rings, R.CancelLaw (norm top) ∧ isOpaque R.mul = false := by
    intro R h
    cases h
  /-- the unions: symbols the theory declares associative-commutative, of the theory, at which it
  normalizes as the AC engine does (no rule of its own), as multiset union; the carrier's
  (`GTheory.unions`) -/
  unions : List TSig.FunSym := []
  unions_sound : ∀ u ∈ unions, (ac.declFor u).isSome = true ∧ isOpaque u = false ∧
      ∀ args : List (GTerm TSig), top u args = AC.acTop ac u args := by
    intro _ h
    cases h
  /-- the sums that never cancel (`GTheory.sums`), at symbols of the theory -/
  sums : List (List (SumLevel TSig)) := []
  sums_sound : ∀ c ∈ sums,
      SumLevel.Law (norm top) c ∧ c.all (fun L => !isOpaque L.sum) = true := by
    intro _ h
    cases h

namespace RTheory

variable {TSig : GTermSignature}

/-- The theory's normalizer. -/
def rNorm (R : RTheory TSig) : GTerm TSig → GTerm TSig := norm R.top

/-- The symbols of the theory: the heads at which normalization is not argument-wise. -/
@[noinline] def theorySymbol (R : RTheory TSig) (f : TSig.FunSym) : Bool := !R.isOpaque f

/-- The heads whose results expose no alien subterm: every head when the alien-head law is not
known, else the argument-wise ones (`GTheory.alienOpaque`). -/
@[noinline] def alienOpaque (R : RTheory TSig) (f : TSig.FunSym) : Bool := !R.alienHead || R.isOpaque f

/-- The arguments kept at the symbols of the theory: what a layer of further equations keeps. -/
@[noinline] def keptArgs (R : RTheory TSig) (f : TSig.FunSym) : Bool :=
  R.keepsArgs f && !R.isOpaque f

/-- The whole theory: AC equations and rules. -/
def equations (R : RTheory TSig) : Equations TSig := R.ac.equations ++ R.rules

end RTheory

end Tamalean.Engine
