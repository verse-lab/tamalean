import TamaleanCore.Theory.NormalizationSpec

/-!
# Substituting fresh atoms, and the law that makes open terms comparable

The checker compares terms that still contain metavariables.  It cannot normalize a
pattern directly, so it replaces each metavariable by a fresh atom that occurs nowhere
else, normalizes the resulting ground term, and compares normal forms.  That is sound
only if equality of normal forms survives putting the metavariables' values back in
for those atoms:

  `N s = N t → N (s[σ]) = N (t[σ])` for every simultaneous replacement `σ` of fresh atoms.

This file states that law (`FreshSubstStable`) and proves it for every faithful
normalizer whose equations mention no fresh atom (`IsNormalizingFor.freshSubstStable`):
equality modulo `E` is closed under replacing atoms that `E` does not mention, because
`E`'s equations are universally quantified over their variables.  Tamarin's equations
never mention fresh names, so every theory the frontend emits satisfies the side
condition, and it is checked by evaluation (`Equations.freshFree`).

The law is not a consequence of normalization alone: a normalizer that treated one
fresh atom specially would be sound on ground terms but not on encoded open terms.
-/

namespace TamaleanCore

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

/-- Two replacements in a row are one. -/
theorem substFresh_substFresh (σ τ : Nat → GTerm TSig) :
    ∀ t : GTerm TSig,
      (t.substFresh σ).substFresh τ = t.substFresh (fun n => (σ n).substFresh τ) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      simp only [substFresh_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha)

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

@[simp] theorem freshFreeList_eq (ts : List (GTerm TSig)) :
    freshFreeList ts = ts.all freshFree := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [freshFreeList, ih]

@[simp] theorem freshFree_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).freshFree = args.all freshFree := by
  rw [show (GTerm.func f args).freshFree = freshFreeList args from rfl, freshFreeList_eq]

/-- Replacing fresh atoms leaves a fresh-free term alone. -/
theorem substFresh_of_freshFree (σ : Nat → GTerm TSig) :
    ∀ t : GTerm TSig, t.freshFree = true → t.substFresh σ = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; simp [freshFree] at h
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshFree_func, List.all_eq_true] at h
      rw [substFresh_func]
      congr 1
      have hid : ∀ a ∈ args, substFresh σ a = id a := fun a ha => ih a ha (h a ha)
      rw [List.map_congr_left hid, List.map_id]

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

@[simp] theorem freshBelowList_eq (bound : Nat) (ts : List (GTerm TSig)) :
    freshBelowList bound ts = ts.all (freshBelow bound) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [freshBelowList, ih]

@[simp] theorem freshBelow_func (bound : Nat) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).freshBelow bound = args.all (freshBelow bound) := by
  rw [show (GTerm.func f args).freshBelow bound = freshBelowList bound args from rfl,
    freshBelowList_eq]

/-- A replacement that is the identity below `bound` leaves a term with all atoms below
`bound` alone. -/
theorem substFresh_of_freshBelow {σ : Nat → GTerm TSig} {bound : Nat}
    (hσ : ∀ n, n < bound → σ n = .fresh n) :
    ∀ t : GTerm TSig, t.freshBelow bound = true → t.substFresh σ = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; simpa [freshBelow] using hσ n (by simpa [freshBelow] using h)
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true] at h
      rw [substFresh_func]
      congr 1
      have hid : ∀ a ∈ args, substFresh σ a = id a := fun a ha => ih a ha (h a ha)
      rw [List.map_congr_left hid, List.map_id]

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

theorem freshCeil_le_of_mem {t : GTerm TSig} :
    ∀ {ts : List (GTerm TSig)}, t ∈ ts → t.freshCeil ≤ freshCeilList ts
  | [], h => by simp at h
  | u :: us, h => by
      simp only [freshCeilList]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (freshCeil_le_of_mem h) (Nat.le_max_right _ _)

/-- Every fresh atom lies below the ceiling. -/
theorem freshBelow_of_freshCeil_le {bound : Nat} :
    ∀ t : GTerm TSig, t.freshCeil ≤ bound → t.freshBelow bound = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro h; simp only [freshBelow, freshCeil] at h ⊢; exact decide_eq_true (by omega)
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true]
      intro a ha
      exact ih a ha (Nat.le_trans (freshCeil_le_of_mem ha) h)

end GTerm

namespace GTermPattern

mutual

/-- No fresh atom occurs in the pattern's concrete parts. -/
def freshFree : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.freshFree
  | .func _ args => freshFreeList args

def freshFreeList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => freshFree p && freshFreeList ps

end

@[simp] theorem freshFreeList_eq (ps : List (GTermPattern TSig)) :
    freshFreeList ps = ps.all freshFree := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [freshFreeList, ih]

@[simp] theorem freshFree_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).freshFree = args.all freshFree := by
  rw [show (GTermPattern.func f args).freshFree = freshFreeList args from rfl,
    freshFreeList_eq]

/-- Replacing fresh atoms commutes with evaluating a pattern whose concrete parts carry
none: the replacement then only reaches the valuation's values. -/
theorem eval_substFresh (σ : Nat → GTerm TSig) (tv : TermValuation TSig) :
    ∀ p : GTermPattern TSig, p.freshFree = true →
      (p.eval tv).substFresh σ = p.eval (fun id => (tv id).substFresh σ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | concrete t =>
      intro h
      exact GTerm.substFresh_of_freshFree σ t h
  | func f args ih =>
      intro h
      rw [freshFree_func, List.all_eq_true] at h
      simp only [eval_func, GTerm.substFresh_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha (h a ha))

mutual

/-- Encode a pattern as a ground term: metavariable `?i` becomes the fresh atom
`~(off + i)`. -/
def encodeMetas (off : Nat) : GTermPattern TSig → GTerm TSig
  | .metaVar id => .fresh (off + id.val)
  | .concrete t => t
  | .func f args => .func f (encodeMetasList off args)

def encodeMetasList (off : Nat) : List (GTermPattern TSig) → List (GTerm TSig)
  | [] => []
  | p :: ps => encodeMetas off p :: encodeMetasList off ps

end

@[simp] theorem encodeMetasList_eq (off : Nat) (ps : List (GTermPattern TSig)) :
    encodeMetasList off ps = ps.map (encodeMetas off) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [encodeMetasList, ih]

@[simp] theorem encodeMetas_func (off : Nat) (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    encodeMetas off (.func f args) = .func f (args.map (encodeMetas off)) := by
  rw [show encodeMetas off (.func f args) = .func f (encodeMetasList off args) from rfl,
    encodeMetasList_eq]

mutual

/-- Every fresh atom in the pattern's concrete parts is below `bound`. -/
def freshBelow (bound : Nat) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.freshBelow bound
  | .func _ args => freshBelowList bound args

def freshBelowList (bound : Nat) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => freshBelow bound p && freshBelowList bound ps

end

@[simp] theorem freshBelowList_eq (bound : Nat) (ps : List (GTermPattern TSig)) :
    freshBelowList bound ps = ps.all (freshBelow bound) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [freshBelowList, ih]

@[simp] theorem freshBelow_func (bound : Nat) (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).freshBelow bound = args.all (freshBelow bound) := by
  rw [show (GTermPattern.func f args).freshBelow bound = freshBelowList bound args from rfl,
    freshBelowList_eq]

mutual

/-- One more than the largest fresh atom in the pattern's concrete parts. -/
def freshCeil : GTermPattern TSig → Nat
  | .metaVar _ => 0
  | .concrete t => t.freshCeil
  | .func _ args => freshCeilList args

def freshCeilList : List (GTermPattern TSig) → Nat
  | [] => 0
  | p :: ps => max (freshCeil p) (freshCeilList ps)

end

theorem freshCeil_le_of_mem {p : GTermPattern TSig} :
    ∀ {ps : List (GTermPattern TSig)}, p ∈ ps → p.freshCeil ≤ freshCeilList ps
  | [], h => by simp at h
  | q :: qs, h => by
      simp only [freshCeilList]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (freshCeil_le_of_mem h) (Nat.le_max_right _ _)

/-- Every fresh atom of the concrete parts lies below the ceiling. -/
theorem freshBelow_of_freshCeil_le {bound : Nat} :
    ∀ p : GTermPattern TSig, p.freshCeil ≤ bound → p.freshBelow bound = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | concrete t =>
      intro h
      exact GTerm.freshBelow_of_freshCeil_le t h
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true]
      intro a ha
      exact ih a ha (Nat.le_trans (freshCeil_le_of_mem ha) h)

/-- Putting the valuation back in for the encoding atoms recovers the evaluation. -/
theorem encodeMetas_substFresh (off : Nat) (tv : TermValuation TSig) :
    ∀ p : GTermPattern TSig, p.freshBelow off = true →
      (encodeMetas off p).substFresh
          (fun n => if off ≤ n then tv ⟨n - off⟩ else .fresh n) = p.eval tv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro _
      simp only [encodeMetas, GTerm.substFresh_fresh, eval_metaVar, Nat.le_add_right,
        ↓reduceIte, Nat.add_sub_cancel_left]
  | concrete t =>
      intro h
      apply GTerm.substFresh_of_freshBelow _ t h
      intro n hn
      simp only [ite_eq_right_iff]
      intro h
      omega
  | func f args ih =>
      intro h
      rw [freshBelow_func, List.all_eq_true] at h
      simp only [encodeMetas_func, GTerm.substFresh_func, eval_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha (h a ha))


end GTermPattern

namespace Normalization

/-- No equation mentions a fresh atom.  Decided by evaluation. -/
def Equations.freshFree (E : Equations TSig) : Bool :=
  E.all fun e => e.1.freshFree && e.2.freshFree

/-- **Equality modulo `E` is closed under replacing fresh atoms** that `E` does not
mention: an equation instance at valuation `tv` becomes the instance at the replaced
valuation, and the closure rules are congruences. -/
theorem EquationalEq.substFresh {E : Equations TSig} (hE : Equations.freshFree E = true)
    (σ : Nat → GTerm TSig) {s t : GTerm TSig} (h : EquationalEq E s t) :
    EquationalEq E (s.substFresh σ) (t.substFresh σ) := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ =>
      EquationalEqList E (as.map (GTerm.substFresh σ)) (bs.map (GTerm.substFresh σ))) with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih =>
      rw [GTerm.substFresh_func, GTerm.substFresh_func]
      exact .congr ih
  | equation hmem tv =>
      have hfree := (List.all_eq_true.mp hE) _ hmem
      simp only [Bool.and_eq_true] at hfree
      rw [GTermPattern.eval_substFresh σ tv _ hfree.1,
        GTermPattern.eval_substFresh σ tv _ hfree.2]
      exact .equation hmem _
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

/-- **The open-comparison law**: equality of normal forms survives replacing fresh atoms
simultaneously by arbitrary terms.  This is what licenses deciding an equation between
open terms by normalizing encodings in which each metavariable is a reserved fresh atom. -/
def FreshSubstStable (N : GTerm TSig → GTerm TSig) : Prop :=
  ∀ (σ : Nat → GTerm TSig) (s t : GTerm TSig), N s = N t →
    N (s.substFresh σ) = N (t.substFresh σ)

/-- A faithful normalizer for fresh-free equations satisfies the law. -/
theorem IsNormalizingFor.freshSubstStable {E : Equations TSig} {N : GTerm TSig → GTerm TSig}
    (h : IsNormalizingFor E N) (hE : Equations.freshFree E = true) : FreshSubstStable N :=
  fun σ s t hst => (h _ _).mp (EquationalEq.substFresh hE σ ((h s t).mpr hst))

/-- The identity (the free theory) satisfies the law. -/
theorem freshSubstStable_id : FreshSubstStable (fun t : GTerm TSig => t) := by
  intro σ s t h
  simp only at h ⊢
  rw [h]

end Normalization

end TamaleanCore
