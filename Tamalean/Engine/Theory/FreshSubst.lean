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

open Tamalean.Engine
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

/-- No fresh atom occurs in the term (a variable is none). -/
def freshFree {V : Type} : GTerm TSig V → Bool
  | .metaVar _ | .const _ => true
  | .fresh _ => false
  | .func _ args => freshFreeList args

def freshFreeList {V : Type} : List (GTerm TSig V) → Bool
  | [] => true
  | t :: ts => freshFree t && freshFreeList ts

end

mutual

/-- Every fresh atom of the term is below `bound`. -/
def freshBelow {V : Type} (bound : Nat) : GTerm TSig V → Bool
  | .metaVar _ | .const _ => true
  | .fresh n => decide (n < bound)
  | .func _ args => freshBelowList bound args

def freshBelowList {V : Type} (bound : Nat) : List (GTerm TSig V) → Bool
  | [] => true
  | t :: ts => freshBelow bound t && freshBelowList bound ts

end

mutual

/-- One more than the largest fresh atom (`0` if there is none). -/
def freshCeil {V : Type} : GTerm TSig V → Nat
  | .metaVar _ | .const _ => 0
  | .fresh n => n + 1
  | .func _ args => freshCeilList args

def freshCeilList {V : Type} : List (GTerm TSig V) → Nat
  | [] => 0
  | t :: ts => max (freshCeil t) (freshCeilList ts)

end

end GTerm

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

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

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (encodeMetas encodeMetasList)
end GTerm

end Tamalean.Spec

namespace Tamalean.Engine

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

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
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

namespace Tamalean.Engine

variable {TSig : GTermSignature}

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

/-- No equation mentions a fresh atom.  Decided by evaluation. -/
def Equations.freshFree (E : Equations TSig) : Bool :=
  E.all fun e => e.1.freshFree && e.2.freshFree

end Tamalean.Spec

namespace Tamalean.Engine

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

end Tamalean.Engine

/-! ## Genericity -/

namespace Tamalean.Spec.GTerm

variable {TSig : GTermSignature}

@[simp] theorem substFreshList_eq (σ : Nat → GTerm TSig) (ts : List (GTerm TSig)) :
    substFreshList σ ts = ts.map (substFresh σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [substFreshList, ih]

@[simp] theorem substFresh_fresh (σ : Nat → GTerm TSig) (n : Nat) :
    (GTerm.fresh n : GTerm TSig).substFresh σ = σ n := rfl

@[simp] theorem substFresh_const (σ : Nat → GTerm TSig) (s : String) :
    (GTerm.const s : GTerm TSig).substFresh σ = .const s := rfl

@[simp] theorem substFresh_func (σ : Nat → GTerm TSig) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    (GTerm.func f args).substFresh σ = .func f (args.map (substFresh σ)) := by
  rw [show (GTerm.func f args).substFresh σ = .func f (substFreshList σ args) from rfl,
    substFreshList_eq]

end Tamalean.Spec.GTerm

namespace Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Engine

mutual

/-- The public names of a term. -/
def termConsts {TSig : GTermSignature} : GTerm TSig → List String
  | .fresh _ => []
  | .const c => [c]
  | .func _ args => termConstsList args

def termConstsList {TSig : GTermSignature} : List (GTerm TSig) → List String
  | [] => []
  | t :: ts => termConsts t ++ termConstsList ts

end

@[simp] theorem termConstsList_eq {TSig : GTermSignature} (ts : List (GTerm TSig)) :
    termConstsList ts = ts.flatMap termConsts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [termConstsList, ih]

/-- The public names of an application are its arguments'. -/
theorem termConsts_func {TSig : GTermSignature} (f : TSig.FunSym) (args : List (GTerm TSig)) :
    termConsts (.func f args) = args.flatMap termConsts := by
  simp [termConsts]

variable {TSig : GTermSignature} [Destructors TSig]

/-- **Replacing fresh atoms keeps two terms apart** where the replacement is injective, gives
atoms, and gives no public name of the two terms. -/
theorem GTerm.eq_of_substFresh_eq {σ : Nat → GTerm TSig}
    (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) :
    ∀ s t : GTerm TSig, (∀ k c, σ k = .const c → c ∉ termConsts s ∧ c ∉ termConsts t) →
      s.substFresh σ = t.substFresh σ → s = t := by
  intro s
  induction s using GTerm.inductionOn with
  | fresh n =>
      intro t hc h
      cases t with
      | metaVar e => exact e.elim
      | fresh n' => simp only [GTerm.substFresh_fresh] at h; rw [hinj n n' h]
      | const c =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_const] at h
          exact absurd (List.mem_singleton_self c) (by
            have := (hc n c h).2; simp [termConsts] at this)
      | func g bs =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_func] at h
          rcases hatom n with ⟨m, hm⟩ | ⟨c, hm⟩ <;> rw [hm] at h <;> cases h
  | const c =>
      intro t hc h
      cases t with
      | metaVar e => exact e.elim
      | fresh n' =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_const] at h
          exact absurd (List.mem_singleton_self c) (by
            have := (hc n' c h.symm).1; simp [termConsts] at this)
      | const c' => simp only [GTerm.substFresh_const] at h; rw [h]
      | func g bs => simp at h
  | func f as ih =>
      intro t hc h
      cases t with
      | metaVar e => exact e.elim
      | fresh n' =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_func] at h
          rcases hatom n' with ⟨m, hm⟩ | ⟨c, hm⟩ <;> rw [hm] at h <;> cases h
      | const c' => simp at h
      | func g bs =>
          simp only [GTerm.substFresh_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          congr 1
          have key : ∀ (xs ys : List (GTerm TSig)), (∀ a ∈ xs, a ∈ as) →
              (∀ k c, σ k = .const c → c ∉ xs.flatMap termConsts ∧ c ∉ ys.flatMap termConsts) →
              xs.map (GTerm.substFresh σ) = ys.map (GTerm.substFresh σ) → xs = ys := by
            intro xs
            induction xs with
            | nil => intro ys _ _ h; cases ys <;> simp_all
            | cons x xs ihx =>
                intro ys hsub hcs h
                cases ys with
                | nil => simp at h
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at h
                    have hxy := ih x (hsub x List.mem_cons_self) y (fun k c hk => by
                      have := hcs k c hk
                      simp only [List.flatMap_cons, List.mem_append, not_or] at this
                      exact ⟨this.1.1, this.2.1⟩) h.1
                    rw [hxy, ihx ys (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
                      (fun k c hk => by
                        have := hcs k c hk
                        simp only [List.flatMap_cons, List.mem_append, not_or] at this
                        exact ⟨this.1.2, this.2.2⟩) h.2]
          exact key as bs (fun _ h => h) (fun k c hk => by
            have := hc k c hk
            rw [termConsts_func, termConsts_func] at this
            exact this) hmap

end Tamalean.Engine.Refutation.SolvedForm

namespace Tamalean.Engine.Normalization

open Tamalean.Engine.Refutation.SolvedForm (termConsts)

variable {TSig : GTermSignature} [Destructors TSig]

/-- **Genericity of a normalizer**: an injective renaming of fresh atoms into atoms, fresh names
or public names, that gives no public name of two terms without destructors reflects equality of
their normal forms.  The construction's names for the variables a leaf leaves open are such a
renaming of the encodings the check compares (`openEq`), so two patterns the check does not
identify have two values on the built trace (`Refutation.SolvedForm.evalT_ne_of_not_equated`); and
the values of the metavariables of an equation over names are one, so the check identifies two
sides that are equal there (`openEq_of_generic`). -/
def Generic (N : GTerm TSig → GTerm TSig) : Prop :=
  ∀ σ : Nat → GTerm TSig, (∀ k k', σ k = σ k' → k = k') →
    (∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) →
    ∀ s t : GTerm TSig, s.constructorOnly = true → t.constructorOnly = true →
      (∀ k c, σ k = .const c → c ∉ termConsts s ∧ c ∉ termConsts t) →
      N (s.substFresh σ) = N (t.substFresh σ) → N s = N t

/-- The identity (the free theory) is generic: an injective renaming into atoms that the two
terms do not mention keeps them apart (`GTerm.eq_of_substFresh_eq`). -/
theorem generic_id : Generic (fun t : GTerm TSig => t) :=
  fun _ hinj hatom s t _ _ hc hst =>
    Refutation.SolvedForm.GTerm.eq_of_substFresh_eq hinj hatom s t hc hst

end Tamalean.Engine.Normalization
