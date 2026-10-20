import Tamalean.Core.Proof.Derivations.DerivationSound
import Tamalean.Core.Proof.Derivations.RegistrySourcesDestructorFree
import Tamalean.Core.Proof.Invariants.KeyedOriginSound

/-!
# The signature source records its derivations and its steps

The cases of the signature source (`KeyedOrigin.sources`, one schema, for `KU(sym(?0, ?1))`)
say how the attacker gets the keyed term `sym(m, k)`:

* **an honest output, received**: the case records the receipt's conclusion `KD(sym(m, k))` and
  the derivation `extractLift []` (the receipt and the lift);
* **built from its message and key**: the case records the derivation `construct` and the step
  of `sym`'s construction rule at `m` and `k`.

So the source:

* records its attacker steps (`sources_recordsSteps`, `StepRecordingSources`);
* keeps a context without destructors (`sources_keepsNoDestructor`, `DestructorFreeSources`);
* is exact over a structural normalizer (`originKU_exact`, `sources_exact`, `ExactSources`):
  every case records a derivation, and none is an extraction modulo the equations.

The certificate of the recorded conclusions and steps is the source's own (`refinedKU_sound`,
`KeyedOriginSound.lean`).
-/

namespace Tamalean.Core.KeyedOrigin

open Tamalean.Core Tamalean.Core.DerivedSources.Keyed Tamalean.Core.InvariantCover
open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature} {V : View Sig} {registry : GRuleRegistry Sig}
  {thys : List Sig.FunSym} {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
  {ps : List (GLawfulProtocolRule Sig)} {P : PosTable Sig SF}

/-! ## The cases record their steps -/

/-- Every case of `KU(sym(m, k))` records the attacker steps of its derivation: the receipt's
`KD`, or the step of the construction. -/
theorem casesKU_recordsSteps (sym : Sig.FunSym) (m k : Sig.GTermPattern) :
    ∀ c ∈ casesKU sym m k, c.RecordsSteps (.KU (.func sym [m, k])) := by
  intro c hc
  simp only [casesKU, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨fun _ hG => hG, rfl⟩
  · rfl

/-- **The signature source records its attacker steps.** -/
theorem sources_recordsSteps (hk : Checked V registry thys axioms ps P) :
    ∀ r ∈ sources hk, r.RecordsSteps := by
  simp only [sources, List.mem_singleton]
  rintro r rfl σ R hR next ctx cases hcases c hc
  cases hR
  simp only [refinedKU, Option.some.injEq] at hcases
  subst hcases
  exact casesKU_recordsSteps V.sym _ _ c hc

/-! ## The source is exact -/

/-- **The schema of the signature source is exact** over a structural normalizer: both its
cases record a derivation, and neither is an extraction modulo the equations. -/
theorem originKU_exact (hk : Checked V registry thys axioms ps P)
    (hs : registry.theory.ConstructorStructural) : (originKU hk).Exact := by
  intro σ R hR
  cases hR
  refine RefinedSources.exact_of_recorded hs fun next ctx cases h c hc => ?_
  simp only [refinedKU, Option.some.injEq] at h
  subst h
  simp only [casesKU, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨_, rfl, rfl⟩

/-- **The signature source is exact** over a structural normalizer: its one schema is
(`originKU_exact`).  A model over a carrier without an equational builtin registers it as its
`ExactSources` instance, next to `StepRecordingSources` and `DestructorFreeSources`. -/
theorem sources_exact (hk : Checked V registry thys axioms ps P)
    (hs : registry.theory.ConstructorStructural) : ∀ r ∈ sources hk, r.Exact := by
  simp only [sources, List.mem_singleton]
  rintro r rfl
  exact originKU_exact hk hs

/-! ## The cases apply no destructor -/

/-- The honest case of a keyed term without destructors applies none. -/
theorem sentCase_noDestructor {sym : Sig.FunSym} {m k : Sig.GTermPattern}
    (ht : (GTermPattern.func sym [m, k]).constructorOnly = true) :
    (sentCase sym m k).NoDestructor := by
  refine ⟨nofun, fun F hF => ?_, pathSteps_constructorOnly ht [], nofun⟩
  simp only [sentCase, List.mem_singleton] at hF
  subst hF
  exact ht

/-- The construction case of a keyed term without destructors applies none: its ingredients are
the message and the key, and its step is a constructor's. -/
theorem builtCaseKU_noDestructor {sym : Sig.FunSym} {m k : Sig.GTermPattern}
    (ht : (GTermPattern.func sym [m, k]).constructorOnly = true) :
    (builtCaseKU sym m k).NoDestructor := by
  obtain ⟨hsym, hargs⟩ := argsOf_constructorOnly ht
  have hfacts : ∀ F ∈ (builtCaseKU sym m k).ingredientFacts, F.constructorOnly = true := by
    intro F hF
    simp only [builtCaseKU, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact hargs m (by simp)
    · exact hargs k (by simp)
  refine ⟨nofun, hfacts, nofun, fun n hn => ?_⟩
  simp only [builtCaseKU, Option.mem_def, Option.some.injEq] at hn
  subst hn
  exact Node.constructorOnly_iff.mpr ⟨kuApply_constructorOnly hsym, List.all_eq_true.mpr hargs⟩

/-- **The signature source keeps a context without destructors**: its rules are the registry's,
and every case of a keyed term without destructors applies none. -/
theorem sources_keepsNoDestructor (hk : Checked V registry thys axioms ps P) :
    ∀ r ∈ sources hk, r.KeepsNoDestructor := by
  simp only [sources, List.mem_singleton]
  rintro r rfl σ
  refine ⟨fun _ h => List.mem_of_mem_filter h, fun R hR => ?_⟩
  cases hR
  intro _ _ hF next ctx cases _ h c hc
  simp only [refinedKU, Option.some.injEq] at h
  subst h
  have ht : (GTermPattern.func V.sym [σ.toSubst ⟨0⟩, σ.toSubst ⟨1⟩]).constructorOnly = true :=
    hF
  simp only [casesKU, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact sentCase_noDestructor ht
  · exact builtCaseKU_noDestructor ht

end Tamalean.Core.KeyedOrigin
