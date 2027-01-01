module

public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Metatheory.Theory.ACNormalizeSpec
public import Tamalean.Metatheory.Theory.ClashGatedSound
public import Tamalean.Metatheory.Theory.TheorySound
public import Tamalean.Metatheory.Theory.RTheoryFreshSound
public import Tamalean.Metatheory.Theory.NameFreeGeneric

/-!
# Rewriting modulo AC: the proofs

A rewrite theory modulo AC as a theory carrier (`GTheory.ofRTheory`, `RTheory.ofAC`), with its laws.
The code they are about is in `RTheory.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

namespace RTheory

variable {TSig : GTermSignature} [Destructors TSig]

theorem rNorm_idempotent (R : RTheory TSig) (t : GTerm TSig) :
    R.rNorm (R.rNorm t) = R.rNorm t :=
  norm_idempotent R.cert.toSoundNormalizer t

/-- **The payoff.**  Equal normal forms is equality modulo the whole theory. -/
theorem rNorm_isNormalizingFor (R : RTheory TSig) :
    IsNormalizingFor R.equations R.rNorm :=
  isNormalizingFor R.cert

/-- Normal forms are fixed points of the AC normalizer. -/
theorem rNorm_ac (R : RTheory TSig) (t : GTerm TSig) :
    AC.acNorm R.ac (R.rNorm t) = R.rNorm t :=
  R.acNormal t

theorem rNorm_func_congr (R : RTheory TSig) (f : TSig.FunSym) (as bs : List (GTerm TSig))
    (h : as.map R.rNorm = bs.map R.rNorm) : R.rNorm (.func f as) = R.rNorm (.func f bs) :=
  norm_func_congr R.top f as bs h

/-- No equation of the theory mentions a fresh name: the AC layer's never do, the rules' by
`rules_freshFree`. -/
theorem equations_freshFree (R : RTheory TSig) : R.equations.freshFree = true := by
  rw [RTheory.equations, Equations.freshFree_append, R.ac.equations_freshFree, R.rules_freshFree]
  rfl

/-- **The open-comparison law**: the normalizer is faithful for fresh-free equations. -/
theorem rNorm_freshSubstStable (R : RTheory TSig) : FreshSubstStable R.rNorm :=
  R.rNorm_isNormalizingFor.freshSubstStable R.equations_freshFree

/-- **The tower law** of every tower head, for the theory's normalizer. -/
theorem rNorm_towerLaw (R : RTheory TSig) (f : TSig.FunSym) (h : R.towerHead f = true) :
    GTermPattern.TowerLaw R.rNorm f :=
  GTermPattern.towerLaw_of_top (R.towerHead_sound f h).2

omit [Destructors TSig] in
/-- **A shape-safe symbol keeps its head** (`KeepsHead`): its normal forms keep the top shape. -/
theorem _root_.Tamalean.Spec.GTermPattern.GatedShape.keepsHead {N : GTerm TSig → GTerm TSig}
    {isOpaque shapeSafe : TSig.FunSym → Bool} (hN : GTermPattern.GatedShape N isOpaque shapeSafe)
    {f : TSig.FunSym} (hs : shapeSafe f = true) : KeepsHead N f := by
  intro args _
  have h := hN.shape f hs args
  revert h
  cases N (.func f args) with
  | func g bs =>
      intro h
      simp only [Spine.topShape, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨bs, by rw [h.1]⟩
  | _ => simp [Spine.topShape]

omit [Destructors TSig] in
/-- **A symbol the constructor leaves applied to its arguments keeps them** (`KeepsArgs`): the
normalizer is bottom-up (`norm_func`).  So a theory declares `keepsArgs` at a symbol none of whose
rules has it at the root. -/
theorem _root_.Tamalean.Engine.Normalization.NormConstructor.keepsArgs {top : NormConstructor TSig}
    {f : TSig.FunSym}
    (h : ∀ args : List (GTerm TSig), args.length = TSig.funArity f → top f args = .func f args) :
    KeepsArgs (norm top) f := fun args hl => by
  rw [norm_func, h _ (by rw [List.length_map, hl])]

theorem rNorm_atomsFixed (R : RTheory TSig) :
    (∀ n, R.rNorm (.fresh n) = .fresh n) ∧ ∀ c, R.rNorm (.const c) = .const c :=
  ⟨fun n => by simp [RTheory.rNorm], fun c => by simp [RTheory.rNorm]⟩

/-- **A union of the theory is a union of its normalizer** (`AC.UnionLaw`): there the normalizer
is the AC engine's, which merges the sorted elements of the arguments' normal forms, and a normal
form is the comb over its sorted elements. -/
theorem unionLaw (R : RTheory TSig) {u : TSig.FunSym} (hu : u ∈ R.unions) :
    AC.UnionLaw R.rNorm u := by
  obtain ⟨hdecl, -, htop⟩ := R.unions_sound u hu
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdecl
  have canon : ∀ t, AC.Canon R.ac (norm R.top t) := fun t =>
    AC.canon_of_isNormalized R.ac (R.acNormal t)
  refine ⟨fun x y => ?_, fun t t' hn hn' hp => ?_⟩
  · show (AC.bag u (norm R.top (.func u [x, y]))).Perm
      (AC.bag u (norm R.top x) ++ AC.bag u (norm R.top y))
    rw [norm_func, htop]
    simp only [List.map_cons, List.map_nil]
    rw [AC.bag_acTop_ac R.ac hd (canon x) (canon y)]
    simpa using Sorted.insertAll_perm (AC.bag u (norm R.top x) ++ AC.bag u (norm R.top y)) []
  · have hc : AC.Canon R.ac t := by rw [← hn]; exact canon t
    have hc' : AC.Canon R.ac t' := by rw [← hn']; exact canon t'
    have hbag : AC.bag u t = AC.bag u t' :=
      Sorted.sorted_eq_of_perm (AC.canon_bag_ac R.ac hd t hc).1 (AC.canon_bag_ac R.ac hd t' hc').1
        hp
    have h₁ : AC.comb u (AC.bag u t) = t := Spine.rebuild_spineOf u t
    have h₂ : AC.comb u (AC.bag u t') = t' := Spine.rebuild_spineOf u t'
    rw [← h₁, ← h₂, hbag]

/-- **The degenerate instance**: pure AC, no rules.  Its normalizer is `AC.acNorm A`. -/
def ofAC (A : AC.ACSpec TSig) : RTheory TSig where
  ac := A
  rules := []
  top := AC.acTop A
  cert := by rw [List.append_nil]; exact AC.acTop_cert A
  rules_freshFree := rfl
  fresh_occurs := .of_not_fresh (AC.acNorm_not_fresh A)
  acNormal := AC.acNorm_idempotent A
  subtermNormal := AC.acNorm_subtermNormal A
  isOpaque := A.undeclared
  shapeSafe := constTrue
  gated := AC.acGatedShape A
  acInTheory d hd := by simp [AC.declFor_of_mem A hd]
  unions := A.decls.map (·.head)
  unions_sound u hu := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
    exact ⟨by simp [AC.declFor_of_mem A hd], by simp [AC.declFor_of_mem A hd], fun _ => rfl⟩

theorem ofAC_rNorm (A : AC.ACSpec TSig) : (ofAC A).rNorm = AC.acNorm A := rfl

/-- **A symbol the theory declares associative-commutative is commutative**: the normalizer
agrees on both sides of the commutativity equation, which is one of the theory's. -/
theorem rNorm_comm (R : RTheory TSig) {f : TSig.FunSym} (hf : f ∈ R.ac.decls.map (·.head))
    (x y : GTerm TSig) : R.rNorm (.func f [x, y]) = R.rNorm (.func f [y, x]) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
  have := R.cert.equations_agree _ _ (List.mem_append_left _ (AC.commEq_mem R.ac hd))
    (fun id => if id.val = 0 then x else y)
  show norm R.top _ = norm R.top _
  simpa using this

end RTheory

namespace GTheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A rewrite theory modulo AC as a theory carrier.**  It has the strong freshness law
(`freshSafe`) when its rules pass the test `Equations.noFreshCollapse`; a rule with a bare
variable side (unit, nilpotence, destructors) fails it.  The clash test is the gated one, with the theory's own gates and tower heads; the heads kept are its
shape-safe ones (`GatedShape.keepsHead`), and the arguments kept are the theory's
(`RTheory.keepsArgs`).  It is generic where the theory's equations mention no name
(`IsNormalizingFor.generic`). -/
def ofRTheory (R : RTheory Sig.toGTermSignature) : GTheory Sig where
  normTerm := R.rNorm
  normFact := GFact.mapTerms R.rNorm
  normAction := GAction.mapTerms R.rNorm
  normTerm_idempotent := R.rNorm_idempotent
  normFreshOccurs := R.fresh_occurs
  freshSafe := R.rules.noFreshCollapse
  freshSafe_sound := R.rNorm_not_fresh_of_rules
  normFunc_congr := R.rNorm_func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  argwise := R.isOpaque
  argwise_sound := R.gated.argwise
  clashTerm := GTermPattern.clashGated R.rNorm R.isOpaque R.shapeSafe R.towerHead
  clashTerm_sound := GTermPattern.clashGated_sound R.gated R.rNorm_towerLaw
  freshSubstStable := R.rNorm_freshSubstStable
  atomsFixed := R.rNorm_atomsFixed
  subtermNormal := R.subtermNormal
  acCanon := AC.acNorm R.ac
  acCanon_law := ⟨AC.acNorm_head R.ac, R.rNorm_ac⟩
  keepsHead := R.shapeSafe
  keepsHead_sound _ h := R.gated.keepsHead h
  keepsArgs := R.keepsArgs
  keepsArgs_sound := R.keepsArgs_sound
  alienOpaque := R.alienOpaque
  alienOpaque_sound := by
    intro f args hf g bs h hg
    simp only [RTheory.alienOpaque] at hf hg
    cases hA : R.alienHead
    · simp [hA] at hf
    · simp only [hA, Bool.not_true, Bool.false_or] at hf hg
      exact R.alienHead_sound hA f args hf g bs h hg
  variants := R.variants ++ R.topVariants
  variants_sound := fun V h => (List.mem_append.mp h).elim
    (fun h => ⟨(R.variants_sound V h).1, (R.variants_sound V h).2.2.2⟩) (R.topVariants_sound V)
  groups := R.groups
  groups_sound := fun G h => ⟨(R.groups_sound G h).1, (R.groups_sound G h).2.1⟩
  torsionFree := R.torsionFree
  torsionFree_sound := R.torsionFree_sound
  rings := R.rings
  rings_sound := fun S h => (R.rings_sound S h).1
  commutative := R.ac.decls.map (·.head)
  commutative_sound := fun _ hf => R.rNorm_comm hf
  unions := R.unions
  unions_sound := fun _ hu => R.unionLaw hu
  sums := R.sums
  sums_sound := fun c h => (R.sums_sound c h).1
  generic := R.equations.nameFree
  generic_sound := R.rNorm_isNormalizingFor.generic

theorem ofRTheory_freshSafe (R : RTheory Sig.toGTermSignature) :
    (ofRTheory R).freshSafe = R.rules.noFreshCollapse := rfl

/-- The carrier represents precisely the equation closure of the whole theory. -/
theorem ofRTheory_termEq_iff (R : RTheory Sig.toGTermSignature) (s t : Sig.GTerm) :
    (ofRTheory R).TermEq s t ↔ EquationalEq R.equations s t :=
  (R.rNorm_isNormalizingFor s t).symm

/-- With no rules, the carrier normalizes by the AC normalizer, definitionally. -/
theorem ofRTheory_ofAC_normTerm (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheory (RTheory.ofAC A)).normTerm = AC.acNorm A := rfl

end GTheory

end Tamalean.Engine
