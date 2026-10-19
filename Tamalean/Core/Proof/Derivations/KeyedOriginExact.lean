import Tamalean.Core.Proof.Derivations.DerivationSound
import Tamalean.Core.Proof.Derivations.RegistrySourcesDestructorFree
import Tamalean.Core.Proof.Invariants.KeyedOriginSound

/-!
# The signature source records its derivations and its steps

The cases of the signature source (`KeyedOrigin.sources`) say how the attacker gets the keyed
term `sym(m, k)`:

* **an honest output, received**: the case records the receipt's conclusion `KD(sym(m, k))`, and
  the derivation `extractLift []` for `KU` (the receipt and the lift), `extract []` for `KD`;
* **built from its message and key**, for `KU`: the case records the derivation `construct` and
  the step of `sym`'s construction rule at `m` and `k`.

The construction case of `KD` records no derivation: the attacker built the term, and the `KD`
of it comes from an output that echoes it, which the case does not name.  So:

* both schemas record their attacker steps (`sources_recordsSteps`, `StepRecordingSources`);
* both keep a context without destructors (`sources_keepsNoDestructor`, `DestructorFreeSources`);
* the `KU` schema is exact over a structural normalizer (`originKU_exact`), and the `KD` schema
  is not exact.

The certificate of the recorded conclusions and steps is the sources' own (`refinedKU_sound`,
`refinedKD_sound`, `KeyedOriginSound.lean`).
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

/-- Every case of `KD(sym(m, k))` records the attacker steps of its derivation: the receipt's
`KD`, or nothing, for the case without a derivation. -/
theorem casesKD_recordsSteps (sym : Sig.FunSym) (m k : Sig.GTermPattern) :
    ∀ c ∈ casesKD sym m k, c.RecordsSteps (.KD (.func sym [m, k])) := by
  intro c hc
  simp only [casesKD, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨fun _ hG => hG, rfl⟩
  · rfl

/-- **The signature source records its attacker steps.** -/
theorem sources_recordsSteps (hk : Checked V registry thys axioms ps P) :
    ∀ r ∈ sources hk, r.RecordsSteps := by
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl) σ R hR next ctx cases hcases c hc
  · cases hR
    simp only [refinedKU, Option.some.injEq] at hcases
    subst hcases
    exact casesKU_recordsSteps V.sym _ _ c hc
  · cases hR
    simp only [refinedKD, Option.some.injEq] at hcases
    subst hcases
    exact casesKD_recordsSteps V.sym _ _ c hc

/-! ## The `KU` schema is exact -/

/-- **The `KU` schema of the signature source is exact** over a structural normalizer: both its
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

/-! ## The cases apply no destructor -/

/-- The honest case of a keyed term without destructors applies none. -/
theorem sentCase_noDestructor {sym : Sig.FunSym} {m k : Sig.GTermPattern} (d : DerivationShape)
    (ht : (GTermPattern.func sym [m, k]).constructorOnly = true) :
    (sentCase sym m k d).NoDestructor := by
  refine ⟨nofun, fun F hF => ?_, pathSteps_constructorOnly ht [], nofun⟩
  simp only [sentCase, List.mem_singleton] at hF
  subst hF
  exact ht

/-- The construction cases of a keyed term without destructors apply none: their ingredients
are the message and the key, and the step of `KU`'s case is a constructor's. -/
theorem builtCases_noDestructor {sym : Sig.FunSym} {m k : Sig.GTermPattern}
    (ht : (GTermPattern.func sym [m, k]).constructorOnly = true) :
    (builtCaseKD m k).NoDestructor ∧ (builtCaseKU sym m k).NoDestructor := by
  obtain ⟨hsym, hargs⟩ := argsOf_constructorOnly ht
  have hfacts : ∀ F ∈ (builtCaseKD m k).ingredientFacts, F.constructorOnly = true := by
    intro F hF
    simp only [builtCaseKD, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact hargs m (by simp)
    · exact hargs k (by simp)
  refine ⟨⟨nofun, hfacts, nofun, nofun⟩, ⟨nofun, hfacts, nofun, fun n hn => ?_⟩⟩
  simp only [builtCaseKU, Option.mem_def, Option.some.injEq] at hn
  subst hn
  exact Node.constructorOnly_iff.mpr ⟨kuApply_constructorOnly hsym, List.all_eq_true.mpr hargs⟩

/-- **The signature source keeps a context without destructors**: its rules are the registry's,
and every case of a keyed term without destructors applies none. -/
theorem sources_keepsNoDestructor (hk : Checked V registry thys axioms ps P) :
    ∀ r ∈ sources hk, r.KeepsNoDestructor := by
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl) σ
  · refine ⟨fun _ h => List.mem_of_mem_filter h, fun R hR => ?_⟩
    cases hR
    intro _ _ hF next ctx cases _ h c hc
    simp only [refinedKU, Option.some.injEq] at h
    subst h
    have ht : (GTermPattern.func V.sym [σ.toSubst ⟨0⟩, σ.toSubst ⟨1⟩]).constructorOnly = true :=
      hF
    simp only [casesKU, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact sentCase_noDestructor _ ht
    · exact (builtCases_noDestructor ht).2
  · refine ⟨fun _ h => List.mem_of_mem_filter h, fun R hR => ?_⟩
    cases hR
    intro _ _ hF next ctx cases _ h c hc
    simp only [refinedKD, Option.some.injEq] at h
    subst h
    have ht : (GTermPattern.func V.sym [σ.toSubst ⟨0⟩, σ.toSubst ⟨1⟩]).constructorOnly = true :=
      hF
    simp only [casesKD, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact sentCase_noDestructor _ ht
    · exact (builtCases_noDestructor ht).1

end Tamalean.Core.KeyedOrigin
