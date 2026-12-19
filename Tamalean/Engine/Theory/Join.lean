module

public import Tamalean.Engine.Theory.RTheory

/-!
# The union of two disjoint rewrite theories

Tamarin puts all of a model's builtins into one Maude module: the operators of every theory, the
union of their rewrite rules, and the union of their AC axioms (`ppTheory`,
`lib/term/src/Term/Maude/Parser.hs`).  Here two rewrite theories with no symbol in common combine
into one normalizing constructor, `joinTop`: at a symbol of the first theory, the first theory's
constructor; at a symbol of the second, the second's; elsewhere, the free constructor.  Since
`norm` is bottom-up, each theory's constructor sees arguments that are already normal for the
union, and treats the other theory's terms as atoms.

This module holds the definitions:

* `RTheory.Disjoint`: every symbol is opaque to at least one of the two theories;
* `joinTop` and `joinOpaque`: the union's constructor and its opacity;
* `acJoin`: the union of two AC specifications with different heads.  The heads of two disjoint
  theories differ, since each theory's AC heads are its own symbols (`RTheory.acInTheory`).

What each component must provide: its certificate and `acInTheory` (every `RTheory` has both),
and the `Composable` law (the one the destructor layer asks of its base).  From these alone,
`JoinSound.lean` proves the union's certificate and builds the union as a rewrite theory
(`RTheory.join`), itself composable, so unions iterate and take a model's destructor layer.
Nothing is proved per pair of theories.

The frontend does not use the union yet: a model has at most one equational builtin today.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-- Two rewrite theories share no symbol: every symbol is opaque to one of them. -/
def RTheory.Disjoint (R₁ R₂ : RTheory TSig) : Prop :=
  ∀ f, R₁.isOpaque f = true ∨ R₂.isOpaque f = true

/-- The union's constructor: dispatch on the theory that owns the head. -/
def joinTop (R₁ R₂ : RTheory TSig) : NormConstructor TSig :=
  fun f args =>
    if R₁.isOpaque f = false then R₁.top f args
    else if R₂.isOpaque f = false then R₂.top f args
    else .func f args

/-- The union's opacity: opaque to both. -/
def joinOpaque (R₁ R₂ : RTheory TSig) (f : TSig.FunSym) : Bool := R₁.isOpaque f && R₂.isOpaque f

/-- The union's arguments kept: those each theory keeps at its own symbols (`RTheory.keptArgs`). -/
@[noinline] def joinKeptArgs (R₁ R₂ : RTheory TSig) (f : TSig.FunSym) : Bool :=
  R₁.keptArgs f || R₂.keptArgs f

/-- The union of two AC specifications whose heads differ. -/
def acJoin (A₁ A₂ : AC.ACSpec TSig)
    (h : ∀ d₁ ∈ A₁.decls, ∀ d₂ ∈ A₂.decls, d₁.head ≠ d₂.head) : AC.ACSpec TSig where
  decls := A₁.decls ++ A₂.decls
  decls_nodup := List.pairwise_append.mpr ⟨A₁.decls_nodup, A₂.decls_nodup, h⟩

end Tamalean.Engine
