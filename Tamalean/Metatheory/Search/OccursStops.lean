module

public import Tamalean.Engine.Search.RefutationSearch

/-!
# Where the occurs check stops

The occurs check (`occursClash`) follows a metavariable `?x` into a term below argument-wise heads
and below applications the context marks irreducible.  The search splits an application at which
it stops, where it stands (`occursSplitTargets`, in `variantEquationMoves`).  This file has what
the proofs read of such an application: it is an application of the term, so its metavariables are
the term's, it passes every shape test the term passes, and which applications are marked counts
only by membership.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- `occursStopsList` is `occursStops` of each pattern, one after the other. -/
@[simp] theorem occursStopsList_eq (argwise : Sig.FunSym → Bool) (irrs : List Sig.GTermPattern)
    (x : TermMetaId) (ps : List Sig.GTermPattern) :
    occursStopsList argwise irrs x ps = ps.flatMap (occursStops argwise irrs x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [occursStopsList, ih]

/-- **An application at which the occurs check stops is an application of the pattern**: it is
an application, its metavariables are the pattern's, and it passes every shape test the pattern
passes. -/
theorem of_mem_occursStops {argwise : Sig.FunSym → Bool} {irrs : List Sig.GTermPattern}
    {x : TermMetaId} {P : ShapeTest Sig} :
    ∀ (p : Sig.GTermPattern) {t : Sig.GTermPattern}, t ∈ occursStops argwise irrs x p →
      (∃ g as, t = .func g as) ∧ (∀ y ∈ t.metas, y ∈ p.metas) ∧
        (p.passes P = true → t.passes P = true) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro t ht; simp [occursStops] at ht
  | func f args ih =>
      intro t ht
      simp only [occursStops, occursStopsList_eq] at ht
      split at ht
      · obtain ⟨a, ha, hta⟩ := List.mem_flatMap.mp ht
        obtain ⟨hg, hm, hp⟩ := ih a ha hta
        refine ⟨hg, fun y hy => ?_, fun hP => hp (GTermPattern.args_passes hP a ha)⟩
        simp only [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨a, ha, hm y hy⟩
      · split at ht
        · rw [List.mem_singleton.mp ht]
          exact ⟨⟨f, args, rfl⟩, fun _ h => h, fun h => h⟩
        · cases ht

/-- **An application below the root at which the occurs check stops is an application of the
term** (`of_mem_occursStops`), whose root is an application. -/
theorem of_mem_occursSplitTargets {argwise : Sig.FunSym → Bool} {irrs : List Sig.GTermPattern}
    {x : TermMetaId} {P : ShapeTest Sig} {R t : Sig.GTermPattern}
    (ht : t ∈ occursSplitTargets argwise irrs x R) :
    (∃ f rs, R = .func f rs) ∧ (∃ g as, t = .func g as) ∧ (∀ y ∈ t.metas, y ∈ R.metas) ∧
      (R.passes P = true → t.passes P = true) := by
  cases R with
  | metaVar _ | fresh _ | const _ => simp [occursSplitTargets] at ht
  | func f rs =>
      simp only [occursSplitTargets, occursStopsList_eq] at ht
      split at ht
      · obtain ⟨a, ha, hta⟩ := List.mem_flatMap.mp ht
        obtain ⟨hg, hm, hp⟩ := of_mem_occursStops (P := P) a hta
        refine ⟨⟨f, rs, rfl⟩, hg, fun y hy => ?_, fun hP => hp (GTermPattern.args_passes hP a ha)⟩
        simp only [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨a, ha, hm y hy⟩
      · cases ht

/-- **Where the occurs check stops reads the marked applications only by membership.** -/
theorem occursStops_congr {argwise : Sig.FunSym → Bool} {irrs irrs' : List Sig.GTermPattern}
    (h : ∀ q, irrs.contains q = irrs'.contains q) (x : TermMetaId) :
    ∀ p : Sig.GTermPattern, occursStops argwise irrs x p = occursStops argwise irrs' x p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [occursStops, occursStopsList_eq, h, List.flatMap_def]
      rw [List.map_congr_left fun a ha => ih a ha]

/-- `occursSplitTargets` reads the marked applications only by membership
(`occursStops_congr`). -/
theorem occursSplitTargets_congr {argwise : Sig.FunSym → Bool}
    {irrs irrs' : List Sig.GTermPattern} (h : ∀ q, irrs.contains q = irrs'.contains q)
    (x : TermMetaId) (R : Sig.GTermPattern) :
    occursSplitTargets argwise irrs x R = occursSplitTargets argwise irrs' x R := by
  cases R with
  | metaVar _ | fresh _ | const _ => rfl
  | func f rs =>
      simp only [occursSplitTargets, occursStopsList_eq, h, List.flatMap_def]
      rw [List.map_congr_left fun a _ => occursStops_congr h x a]

/-- **An application to split on the way to a metavariable passes every shape test both sides of
its equation pass** (`occursTargetsOf`). -/
theorem passes_of_mem_occursTargetsOf {argwise : Sig.FunSym → Bool}
    {irrs : List Sig.GTermPattern} {P : ShapeTest Sig} {a b t : Sig.GTermPattern}
    (ht : t ∈ occursTargetsOf argwise irrs a b) (ha : a.passes P = true)
    (hb : b.passes P = true) : t.passes P = true := by
  cases a with
  | metaVar x =>
      exact (of_mem_occursSplitTargets (argwise := argwise) (irrs := irrs) (x := x) ht).2.2.2 hb
  | fresh _ | const _ | func _ _ =>
      cases b with
      | metaVar x =>
          exact (of_mem_occursSplitTargets (argwise := argwise) (irrs := irrs) (x := x)
            ht).2.2.2 ha
      | fresh _ | const _ | func _ _ => simp [occursTargetsOf] at ht

end Tamalean.Metatheory.Refutation.Search
