import TamaleanCore.DestructorLayer
import TamaleanCore.TheorySources
import TamaleanCore.ACComposable
import TamaleanTheories.Xor.Composable
import TamaleanTheories.DHGroup.Composable

/-!
# L4: the alien-head law for the combined (builtin + destructors) carrier
-/

namespace TamaleanCore

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

/-- Unpacking the combined gate. -/
theorem destrOpaque_iff {f : TSig.FunSym} :
    destrOpaque R D f = true ↔ R.isOpaque f = true ∧ D.ruleFor f = none := by
  simp only [destrOpaque, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

variable (hc : R.Composable) (hd : D.DisjointFrom R)
include hc hd

theorem destrTop_opaque_occurs :
    NormOpaqueOccurs (norm (destrTop R D)) (fun f => !destrOpaque R D f) := by
  intro f args hf g bs h hg
  have hgd : destrOpaque R D g = true := by simpa using hg
  obtain ⟨hgo, hgnone⟩ := (destrOpaque_iff R D).mp hgd
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsR : ∀ c ∈ cs, Canon R.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r R D hc hd (canon_norm (destrTop_topCanon R D hc hd) a)
  suffices hsuf : ∃ c ∈ cs, (GTerm.func g bs).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := hsuf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hfr : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hfr
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [destrTop_of_match R D hfr hm] at h
          obtain ⟨c, hcmem, hsub⟩ := match_result_subterm D hr hm
          exact ⟨c, hcmem, h ▸ hsub⟩
      | none =>
          rw [destrTop_of_nomatch R D hfr hm,
            top_opaque_id R D hc hd (hd.head_opaque r hr) hcsR] at h
          injection h with h1 _
          subst h1
          exact absurd (hfr.symm.trans hgnone) (by simp)
  | none =>
      rw [destrTop_of_none R D hfr] at h
      have hop : R.isOpaque f = false := by
        have hfd : destrOpaque R D f = false := by simpa using hf
        simpa [destrOpaque, hfr] using hfd
      refine hc.alien_subterm f hop cs (.func g bs) (by rw [h]; exact .refl _) ?_
      intro g' bs' heq
      cases heq
      exact hgo

/-- `hargwise` for the combined carrier: direct from the layer's certified gate. -/
theorem destrTop_argwise (g : TSig.FunSym) (hg : (!destrOpaque R D g) = false)
    (args : List (GTerm TSig)) :
    norm (destrTop R D) (.func g args) = .func g (args.map (norm (destrTop R D))) :=
  (destrTop_gated R D hc hd).argwise g (by simpa using hg) args

theorem withDestructors_opaque_occurs :
    NormOpaqueOccurs (RTheory.withDestructors R D hc hd).rNorm
      (fun f => !(RTheory.withDestructors R D hc hd).isOpaque f) :=
  destrTop_opaque_occurs R D hc hd

end Layer

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature}

theorem withDestructors_theory_opaque_occurs
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R) :
    NormOpaqueOccurs (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm
      (fun f => !destrOpaque R D f) :=
  destrTop_opaque_occurs R D hc hd

theorem withDestructors_theory_argwise
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (g : Sig.FunSym) (hg : (!destrOpaque R D g) = false) (args : List Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func g args) =
      .func g (args.map (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm) :=
  destrTop_argwise R D hc hd g hg args

/-- **`KU` sources at any combined-opaque constructor, over builtin ⊎ destructors.** -/
theorem ku_opaque_sources_withDestructors
    {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hth : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (f : Sig.FunSym) (hf : destrOpaque R D f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine ku_opaque_sources_weak hstd (fun g => !destrOpaque R D g) ?_ ?_ f
    (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact withDestructors_theory_opaque_occurs R D hc hd
  · intro g hg as
    rw [hth]
    exact withDestructors_theory_argwise R D hc hd g hg as

end TamaleanCore

/-! ## Sanity: the law now holds for every composable builtin, with no per-theory proof -/

namespace TamaleanCore.L4Sanity

open TamaleanCore

/-- Any AC builtin (including the free theory, `ACSpec.empty`) plus the model's
destructors. -/
example {TSig : GTermSignature} (A : AC.ACSpec TSig) (D : DestructorRules TSig)
    (hd : D.DisjointFrom (RTheory.ofAC A)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (RTheory.ofAC A) D (AC.ofAC_composable A) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (RTheory.ofAC A) D (AC.ofAC_composable A) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

/-- xor plus the model's destructors. -/
example {TSig : GTermSignature} (xr zr : TSig.FunSym) (D : DestructorRules TSig)
    (hd : D.DisjointFrom (TamaleanTheories.Xor.xorTheory xr zr)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (TamaleanTheories.Xor.xorTheory xr zr) D
          (TamaleanTheories.Xor.xorTheory_composable xr zr) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (TamaleanTheories.Xor.xorTheory xr zr) D
            (TamaleanTheories.Xor.xorTheory_composable xr zr) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

/-- Tamarin's full DH theory plus the model's destructors. -/
example {TSig : GTermSignature} (S : TamaleanTheories.DHGroup.Symbols TSig)
    (D : DestructorRules TSig)
    (hd : D.DisjointFrom (TamaleanTheories.DHGroup.rtheory S)) :
    NormOpaqueOccurs
        (RTheory.withDestructors (TamaleanTheories.DHGroup.rtheory S) D
          (TamaleanTheories.DHGroup.rtheory_composable S) hd).rNorm
        (fun f =>
          !(RTheory.withDestructors (TamaleanTheories.DHGroup.rtheory S) D
            (TamaleanTheories.DHGroup.rtheory_composable S) hd).isOpaque f) :=
  withDestructors_opaque_occurs _ _ _ _

end TamaleanCore.L4Sanity

