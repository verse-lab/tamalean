module

public import Tamalean.Spec.Syntax.Theories.Spine

/-!
# The equations of associative and commutative symbols

The declarations of associative and commutative symbols (`AC.SpineDecl`, `AC.ACSpec`) and their
equations (`AC.ACSpec.equations`, `AC.acSpec₁`), and the union symbol of the multiset theory
(`Theories.Multiset.Symbols`).  Moved from `Engine/Theory/ACNormalize.lean`, which keeps the
normalizer.
-/

@[expose] public section

namespace Tamalean.Core.AC

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-- One **spine declaration**: an associative-commutative function symbol, whose nested
occurrences are flattened into an ordered bag.

There is deliberately no arity field: `acTop` matches `[b, e]` literally, so a
declaration for a head of any other arity is inert. -/
structure SpineDecl (TSig : GTermSignature) where
  /-- the declared symbol -/
  head : TSig.FunSym

/-- A **spine theory**: finitely many declarations, at most one per symbol. -/
structure ACSpec (TSig : GTermSignature) where
  /-- the declarations -/
  decls : List (SpineDecl TSig)
  /-- at most one declaration per symbol -/
  decls_nodup : decls.Pairwise (fun a b => a.head ≠ b.head)

/-! ## The equations a spine theory denotes -/

/-- The equations one declaration denotes: the reordering equation of `Spine`
(`f(f(x,y),z) = f(f(x,z),y)`) and commutativity.  Together those two generate associativity
and commutativity. -/
def SpineDecl.equations (d : SpineDecl TSig) : Equations TSig :=
  Spine.swapEq d.head ++
    [((.func d.head [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
      (.func d.head [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))]

/-- The theory a specification denotes. -/
def ACSpec.equations (A : ACSpec TSig) : Equations TSig :=
  A.decls.flatMap SpineDecl.equations

/-- One AC symbol. -/
def acSpec₁ (f : TSig.FunSym) : ACSpec TSig where
  decls := [⟨f⟩]
  decls_nodup := by simp

end Tamalean.Core.AC

namespace Tamalean.Theories.Multiset

open Tamalean.Core

/-- **The symbol of the multiset theory**: the union `mun`, binary (`by rfl` at a concrete
signature), associative and commutative with no further equation (`AC.acSpec₁ mun`).  The theory
names it, as the Diffie–Hellman theory names its symbols (`DHGroup.Symbols`), and the equations a
registry's statements are about list it among their union symbols (`ModuloTheory.unions`). -/
structure Symbols (TSig : GTermSignature) where
  /-- the union -/
  mun : TSig.FunSym
  /-- it is binary -/
  arity : TSig.funArity mun = 2

end Tamalean.Theories.Multiset
