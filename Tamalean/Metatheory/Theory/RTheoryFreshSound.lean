module

public import Tamalean.Engine.Theory.RTheoryFresh
public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Metatheory.Theory.NormalizationSpecSound
public import Tamalean.Metatheory.Theory.ACNormalizeSpec

/-!
# The strong freshness law from the rules

A normalizer certified for equations that never equate a fresh name with anything
(`Equations.noFreshCollapse`, a test on the equations alone) never normalizes an application to a
fresh name: `t ≈_E norm t`, and being a fresh name is invariant under such an `≈_E`.  The AC
equations always pass the test, so a rewrite theory modulo AC whose rules pass it has the strong law
(`RTheory.rNorm_not_fresh_of_rules`); `GTheory.ofRTheory` sets `freshSafe` from the test.  A
destructor rule fails it, as it should: `fst(<~n, y>)` normalizes to `~n`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

theorem GTermPattern.neverFresh_sound {TSig : GTermSignature} {p : GTermPattern TSig}
    (h : p.neverFresh = true) (tv : TermValuation TSig) : ¬ (p.eval tv).IsFresh := by
  cases p with
  | metaVar i | fresh _ => simp [GTermPattern.neverFresh] at h
  | const c => simp [GTerm.IsFresh]
  | func f args => simp [GTerm.eval, GTerm.IsFresh]

variable {TSig : GTermSignature} [Destructors TSig]

@[simp] theorem Equations.noFreshCollapse_nil :
    Equations.noFreshCollapse ([] : Equations TSig) = true := rfl

theorem Equations.noFreshCollapse_append {E E' : Equations TSig} :
    (E ++ E').noFreshCollapse = (E.noFreshCollapse && E'.noFreshCollapse) := by
  simp [Equations.noFreshCollapse, List.all_append]

theorem Equations.noFreshCollapse_mem {E : Equations TSig}
    (h : E.noFreshCollapse = true) {l r : GTermPattern TSig} (hmem : (l, r) ∈ E) :
    l.neverFresh = true ∧ r.neverFresh = true := by
  have := List.all_eq_true.mp h _ hmem
  simpa using this

/-- **Freshness is an invariant of the equational closure** once the test passes: the
theory can neither invent nor destroy a fresh atom. -/
theorem EquationalEq.isFresh_iff {E : Equations TSig} (hE : E.noFreshCollapse = true)
    {s t : GTerm TSig} (h : EquationalEq E s t) : s.IsFresh ↔ t.IsFresh := by
  induction h using EquationalEq.rec (motive_2 := fun _ _ _ => True) with
  | refl t => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ _ => exact Iff.rfl
  | equation hmem tv =>
      obtain ⟨hl, hr⟩ := Equations.noFreshCollapse_mem hE hmem
      exact iff_of_false (GTermPattern.neverFresh_sound hl tv)
        (GTermPattern.neverFresh_sound hr tv)
  | nil => trivial
  | cons _ _ _ _ => trivial

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
namespace Normalization
open Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

/-- Hence any certified normalizer for such a theory satisfies the **strong** freshness
law.  Only `SoundNormalizer` is needed — faithfulness plays no part. -/
theorem NormFuncNotFresh.of_noFreshCollapse {E : Equations TSig} {nm : NormConstructor TSig}
    (hs : SoundNormalizer E nm) (hE : E.noFreshCollapse = true) :
    NormFuncNotFresh (norm nm) := by
  intro f args hfresh
  exact ((eq_norm hs (.func f args)).isFresh_iff hE).mpr hfresh

end Normalization

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
namespace AC
open Tamalean.Metatheory.AC
variable {TSig : GTermSignature} [Destructors TSig]

theorem SpineDecl.equations_noFreshCollapse (d : SpineDecl TSig) :
    (SpineDecl.equations d).noFreshCollapse = true := by
  simp [SpineDecl.equations, Spine.swapEq, Equations.noFreshCollapse,
    GTermPattern.neverFresh]

theorem ACSpec.equations_noFreshCollapse (A : ACSpec TSig) :
    A.equations.noFreshCollapse = true := by
  rw [ACSpec.equations, Equations.noFreshCollapse, List.all_eq_true]
  intro e he
  rw [List.mem_flatMap] at he
  obtain ⟨d, _, hd⟩ := he
  have := List.all_eq_true.mp (SpineDecl.equations_noFreshCollapse d) e hd
  simpa using this

end AC
end Tamalean.Engine

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

namespace RTheory

variable {TSig : GTermSignature} [Destructors TSig]

/-- **The strong freshness law** of a rewrite theory modulo AC whose rules pass the test. -/
theorem rNorm_not_fresh_of_rules (R : RTheory TSig)
    (h : R.rules.noFreshCollapse = true) : NormFuncNotFresh R.rNorm :=
  Normalization.NormFuncNotFresh.of_noFreshCollapse R.cert.toSoundNormalizer
    (by rw [Equations.noFreshCollapse_append, AC.ACSpec.equations_noFreshCollapse, h]; rfl)

end RTheory

end Tamalean.Engine
