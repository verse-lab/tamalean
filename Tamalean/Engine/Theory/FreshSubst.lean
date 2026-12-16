module

import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.ModuloE.Equations

/-!
# Substituting fresh atoms, and the law that makes open terms comparable

The checker compares terms that still contain metavariables.  It cannot normalize a
pattern directly, so it replaces each metavariable by a fresh atom that occurs nowhere
else, normalizes the resulting ground term, and compares normal forms.  That is sound
only if equality of normal forms survives putting the metavariables' values back in
for those atoms:

  `N s = N t → N (s[σ]) = N (t[σ])` for every simultaneous replacement `σ` of fresh atoms.

This file states that law (`FreshSubstStable`), and `FreshSubstSound.lean` proves it for every
faithful normalizer whose equations mention no fresh atom (`IsNormalizingFor.freshSubstStable`):
equality modulo `E` is closed under replacing atoms that `E` does not mention, because `E`'s
equations are universally quantified over their variables.  Tamarin's equations never mention fresh
names, so every theory the frontend emits satisfies the side condition, and it is checked by
evaluation (`Equations.freshFree`).

The law is not a consequence of normalization alone: a normalizer that treated one
fresh atom specially would be sound on ground terms but not on encoded open terms.  So every
carrier proves it (`GTheory.freshSubstStable`): a rewrite theory carries the side condition on its
rules (`RTheory.rules_freshFree`, and on the left-hand sides of a model's destructor and ground
rules, which the frontend decides), and a carrier built from a bare normalizer asks for the law.

The proofs about these definitions are in `FreshSubstSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Core
variable {TSig : GTermSignature}

namespace GTerm

mutual

/-- Replace every fresh atom `~n` by `σ n`, simultaneously (the replacements are not
themselves rewritten). -/
def substFresh (σ : Nat → GTerm TSig) : GTerm TSig → GTerm TSig
  | .fresh n => σ n
  | .const s => .const s
  | .func f args => .func f (substFreshList σ args)

def substFreshList (σ : Nat → GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => substFresh σ t :: substFreshList σ ts

end

mutual

/-- No fresh atom occurs in the term. -/
def freshFree : GTerm TSig → Bool
  | .fresh _ => false
  | .const _ => true
  | .func _ args => freshFreeList args

def freshFreeList : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => freshFree t && freshFreeList ts

end

mutual

/-- Every fresh atom of the term is below `bound`. -/
def freshBelow (bound : Nat) : GTerm TSig → Bool
  | .fresh n => decide (n < bound)
  | .const _ => true
  | .func _ args => freshBelowList bound args

def freshBelowList (bound : Nat) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => freshBelow bound t && freshBelowList bound ts

end

mutual

/-- One more than the largest fresh atom (`0` if there is none). -/
def freshCeil : GTerm TSig → Nat
  | .fresh n => n + 1
  | .const _ => 0
  | .func _ args => freshCeilList args

def freshCeilList : List (GTerm TSig) → Nat
  | [] => 0
  | t :: ts => max (freshCeil t) (freshCeilList ts)

end

end GTerm

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

mutual

/-- No fresh atom occurs in the pattern. -/
def freshFree : GTermPattern TSig → Bool
  | .metaVar _ | .const _ => true
  | .fresh _ => false
  | .func _ args => freshFreeList args

def freshFreeList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => freshFree p && freshFreeList ps

end

mutual

/-- Encode a pattern as a ground term: metavariable `?i` becomes the fresh atom
`~(off + i)`. -/
def encodeMetas (off : Nat) : GTermPattern TSig → GTerm TSig
  | .metaVar id => .fresh (off + id.val)
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func f (encodeMetasList off args)

def encodeMetasList (off : Nat) : List (GTermPattern TSig) → List (GTerm TSig)
  | [] => []
  | p :: ps => encodeMetas off p :: encodeMetasList off ps

end

mutual

/-- Every fresh atom of the pattern is below `bound`. -/
def freshBelow (bound : Nat) : GTermPattern TSig → Bool
  | .metaVar _ | .const _ => true
  | .fresh n => decide (n < bound)
  | .func _ args => freshBelowList bound args

def freshBelowList (bound : Nat) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => freshBelow bound p && freshBelowList bound ps

end

mutual

/-- One more than the largest fresh atom of the pattern (`0` if there is none). -/
def freshCeil : GTermPattern TSig → Nat
  | .metaVar _ | .const _ => 0
  | .fresh n => n + 1
  | .func _ args => freshCeilList args

def freshCeilList : List (GTermPattern TSig) → Nat
  | [] => 0
  | p :: ps => max (freshCeil p) (freshCeilList ps)

end

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (encodeMetas encodeMetasList)
end GTerm

end Tamalean.Spec

namespace Tamalean.Core

variable {TSig : GTermSignature}

/-! ## The atoms of an open term

A pattern has two kinds of atoms: its fresh names and its metavariables.  The normalizer knows one
kind, the fresh atoms `~n` of a ground term.  So the open normal form of a pattern (`normPat`)
encodes both kinds into the normalizer's atoms by one injective map, and reads its normal form back
by the inverse (`GTermPattern.encode`, `GTermPattern.decode`).  The map does not depend on the
pattern: a subterm is encoded as it is inside the whole term. -/

/-- **An atom of an open term**: a fresh name `~k` or a metavariable `?n`. -/
inductive OpenAtom where
  | name (k : Nat)
  | metaVar (n : Nat)
  deriving DecidableEq, Repr

namespace OpenAtom

/-- **The normalizer's atom of an atom**: names and metavariables interleaved. -/
def toNat : OpenAtom → Nat
  | .name k => 2 * k
  | .metaVar n => 2 * n + 1

/-- The atom of a normalizer's atom, the inverse of `toNat`. -/
def ofNat (a : Nat) : OpenAtom :=
  if a % 2 = 0 then .name (a / 2) else .metaVar (a / 2)

/-- The value of an atom under a valuation: a name is itself, a metavariable its value. -/
def value (tv : TermValuation TSig) : OpenAtom → GTerm TSig
  | .name k => .fresh k
  | .metaVar n => tv ⟨n⟩

end OpenAtom

end Tamalean.Core

namespace Tamalean.Spec

open Tamalean.Core
variable {TSig : GTermSignature}

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

mutual

/-- **The encoding of a pattern into a ground term**: each atom becomes the normalizer's atom
`~(OpenAtom.toNat a)`. -/
def encode : GTermPattern TSig → GTerm TSig
  | .metaVar id => .fresh (OpenAtom.metaVar id.val).toNat
  | .fresh k => .fresh (OpenAtom.name k).toNat
  | .const s => .const s
  | .func f args => .func f (encodeList args)

def encodeList : List (GTermPattern TSig) → List (GTerm TSig)
  | [] => []
  | p :: ps => encode p :: encodeList ps

end

/-- A normalizer's atom read back as the atom of a pattern it encodes. -/
def decodeAtom : OpenAtom → GTermPattern TSig
  | .name k => .fresh k
  | .metaVar n => .metaVar ⟨n⟩

mutual

/-- **A ground term read back as a pattern**: the inverse of `encode`. -/
def decode : GTerm TSig → GTermPattern TSig
  | .fresh a => decodeAtom (OpenAtom.ofNat a)
  | .const c => .const c
  | .func f args => .func f (decodeList args)

def decodeList : List (GTerm TSig) → List (GTermPattern TSig)
  | [] => []
  | t :: ts => decode t :: decodeList ts

end

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (encode encodeList decodeAtom decode decodeList)
end GTerm

end Tamalean.Spec

namespace Tamalean.Core

variable {TSig : GTermSignature}

end Tamalean.Core

namespace Tamalean.Spec

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-- No equation mentions a fresh atom.  Decided by evaluation. -/
def Equations.freshFree (E : Equations TSig) : Bool :=
  E.all fun e => e.1.freshFree && e.2.freshFree

end Tamalean.Spec

namespace Tamalean.Core

variable {TSig : GTermSignature}
namespace Normalization

/-- **The open-comparison law**: equality of normal forms survives replacing fresh atoms
simultaneously by arbitrary terms.  This is what licenses deciding an equation between
open terms by normalizing encodings in which each metavariable is a reserved fresh atom. -/
def FreshSubstStable (N : GTerm TSig → GTerm TSig) : Prop :=
  ∀ (σ : Nat → GTerm TSig) (s t : GTerm TSig), N s = N t →
    N (s.substFresh σ) = N (t.substFresh σ)

/-- The identity (the free theory) satisfies the law. -/
theorem freshSubstStable_id : FreshSubstStable (fun t : GTerm TSig => t) := by
  intro σ s t h
  simp only at h ⊢
  rw [h]

end Normalization

end Tamalean.Core
