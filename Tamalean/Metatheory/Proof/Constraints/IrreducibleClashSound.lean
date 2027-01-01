module

public import Tamalean.Metatheory.Proof.Constraints.GroupConflictSound
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# The irreducibility test is sound

The search's irreducibility test (`irreducibleClash`) refutes a context where an application it
marks irreducible, after its definitions, is a name a sort condition says it is, equals a term
whose normal form is never an application of its symbol, or is rewritten by a case of its symbol's
table (`rewritingVariant`).  The last is Tamarin's normal-form filter at a normal-form condition:
Tamarin drops a case of a split whose substitution makes a node's term no normal form
(`substCreatesNonNormalTerms`, `lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161-169`,
which `simpMinimize` applies, `lib/theory/src/Theory/Tools/EquationStore.hs:363-385`).

A case of the table that does not keep the application rewrites it wherever its argument patterns
under a normal-form condition are normal at their root (`SymbolVariants.Rewrites`).  The test
matches the case's argument patterns against the arguments as they stand or normalized by the
carrier (`normPat`, which has the arguments' normal forms, `normTerm_eval_normPat`), and asks of
each argument under such a pattern that it be normal at its root in every instance (`rootNormal`):

* an application the context marks irreducible is, by what a mark means (`irreducibleApps_res`);
* an application of a symbol at which the carrier normalizes argument-wise is, by its law;
* an application of a symbol with a table whose every case keeps the application or does not
  apply is, by the table's covering law (`SymbolVariants.Cover`): the case that covers its normal
  arguments is not pruned (`variantPruned_false`, `degreePruned_sound`), so it keeps the
  application, whose instance is then its own normal form.

`degreePruned_sound` reads the degree law of the carrier's groups (`patDegree_sound`): a case's
argument pattern without metavariables, `one` say, has one degree, and an argument of another
degree, `~a·~b`, never has its normal form.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A case pruned by degrees covers no arguments** (`degreePruned`): where the case's argument
patterns normalize under `σ` to the arguments' normal forms under `tv`, a pattern without
metavariables has the normal form of its argument, so its degree in every group the carrier
records, which `patDegree` reads off both. -/
theorem degreePruned_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {args : List Sig.GTermPattern} {c : Variant Sig.toGTermSignature} {σ : Sig.TermValuation}
    (hmatch : c.args.map (fun p => registry.theory.normTerm (p.eval σ)) =
      args.map (fun a => registry.theory.normTerm (a.eval tv)))
    (h : degreePruned registry.theory (closeUnderDefs (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx))
      ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1))) args c = true) : False := by
  unfold degreePruned at h
  simp only [List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨a, p⟩, hap, hpm, G, hG, k, -, hk⟩ := h
  have hlaw := (registry.theory.groups_sound G hG).2
  have hm : G.modulus = 0 ∨ G.modulus = 2 := by
    unfold SymbolGroup.modulus; split <;> simp
  have key := patDegree_sound registry.theory hlaw (countAtom_degreeAtom registry henv G)
  have heq : registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (p.eval tv) := by
    rw [eq_of_mem_zip_of_map_eq₂ _ _ hmatch.symm hap]
    congr 1
    exact GTermPattern.eval_congr _ (by rw [List.isEmpty_iff.mp hpm]; intro _ h; cases h)
  dsimp only at hk
  split at hk
  · rename_i x y hx hy
    have h1 := key k _ hx
    have h2 := key k _ hy
    rw [heq] at h1
    simp only [bne_iff_ne, ne_eq] at hk
    rcases hm with hm | hm <;> rw [hm] at h1 h2 hk <;>
      (try simp only [Int.emod_zero] at h1 h2 hk) <;> omega
  · cases hk

/-- **What `rootNormal` accepts is normal at its root** under every valuation that realizes the
context: a marked application by what the mark means (`irreducibleApps_res`), an argument-wise one
by the carrier's law, and one whose table's cases all keep the application or do not apply by the
table's covering law, whose covering case is then one that keeps it. -/
theorem rootNormal_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {π : Nat → Nat → Option (Nat × Nat)} (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {g : Sig.FunSym} {bs : List Sig.GTermPattern}
    (h : rootNormal registry.theory (closeUnderDefs (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx))
      ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1))) (.func g bs) = true) :
    registry.theory.normTerm ((GTermPattern.func g bs).eval tv) =
      .func g (bs.map fun b => registry.theory.normTerm (b.eval tv)) := by
  have hdefs := ctxDefs_sound registry henv
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  simp only [rootNormal, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · obtain ⟨f, args, hfa, hn⟩ := irreducibleApps_res registry henv h
    obtain ⟨rfl, rfl⟩ := GTerm.func.inj hfa
    exact hn
  · rw [GTermPattern.eval_func, registry.theory.argwise_sound g h, List.map_map]
    rfl
  · split at h
    · rename_i V hV
      have hVmem := List.mem_of_find?_eq_some hV
      have hVf := List.find?_some hV
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
      obtain ⟨hsym, har⟩ := hVf
      have hlen : (bs.map fun b => registry.theory.normTerm (b.eval tv)).length = V.arity := by
        rw [List.length_map, har]
      obtain ⟨c, hc, σ, -, hm₁, -, hm₃, hm₄⟩ := (registry.theory.variants_sound V hVmem).1 _ hlen
        (fun a ha => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
          exact registry.theory.normTerm_idempotent _)
      have hc' := List.all_eq_true.mp h c hc
      simp only [Bool.or_eq_true] at hc'
      rcases hc' with (hk | hp) | hd
      · -- the covering case keeps the application: its instance is its own normal form
        simp only [Variant.keepsApplication, Bool.and_eq_true, decide_eq_true_eq,
          List.contains_iff_mem] at hk
        obtain ⟨hres, hnr⟩ := hk
        have hnormres := hm₃ _ hnr
        rw [hres, GTermPattern.eval_func] at hnormres
        have hargs : c.args.map (·.eval σ) =
            bs.map fun b => registry.theory.normTerm (b.eval tv) := by
          rw [← hm₁]
          refine List.map_congr_left fun q hq => ?_
          exact (registry.theory.subtermNormal _ _ hnormres
            (.func (List.mem_map_of_mem hq) (.refl _))).symm
        have hcongr : registry.theory.normTerm ((GTermPattern.func g bs).eval tv) =
            registry.theory.normTerm
              (.func g (bs.map fun b => registry.theory.normTerm (b.eval tv))) := by
          rw [GTermPattern.eval_func]
          apply registry.theory.normFunc_congr
          simp only [List.map_map]
          exact List.map_congr_left fun b _ => (registry.theory.normTerm_idempotent _).symm
        rw [hcongr, ← hsym, hm₄, hres, GTermPattern.eval_func, hnormres, hargs, hsym]
      · exact absurd (variantPruned_false registry.theory hat hm₃ hm₁) (by simp [hp])
      · exact (degreePruned_sound registry henv hm₁ hd).elim
    · cases h

/-- **The test as it read the arguments before**: a case of the table that does not keep the
application, nor is marked as one that may, whose argument patterns match the arguments as they
stand, with every argument under a normal-form pattern among the irreducible applications `rirrs`,
makes `rewritingVariant` hold: such an argument is normal at its root (`rootNormal`). -/
theorem rewritingVariant_of_marked {T : GTheory Sig} {atoms : List TermMetaId}
    {rirrs : List Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    {V : SymbolVariants Sig.toGTermSignature} (hV : variantsOf T f args.length = some V)
    {c : Variant Sig.toGTermSignature} (hc : c ∈ V.cases) (hk : c.keepsApplication f = false)
    (hmk : c.mayKeep = false) (hm : (matchTermPatList c.args args []).isSome = true)
    (hall : ∀ pa ∈ c.args.zip args, pa.1 ∈ c.normal → pa.2 ∈ rirrs) :
    rewritingVariant T atoms rirrs f args = true := by
  unfold rewritingVariant
  rw [hV]
  refine Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨c, hc, ?_⟩))
  simp only [hk, hmk, hm, Bool.not_false, Bool.true_and, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  intro pa hpa
  by_cases hn : pa.1 ∈ c.normal
  · refine .inr ?_
    have hr := hall pa hpa hn
    cases h : pa.2 with
    | func g bs =>
        rw [h] at hr
        simp [rootNormal, hr]
    | metaVar _ | fresh _ | const _ => rfl
  · exact .inl (by simpa using hn)

/-- **The irreducibility test is sound** (`irreducibleClash`): no valuation realizes a context it
refutes.  Where the context says an application is irreducible up to the arrangement of AC
factors, by the closer by heads (`irreducibleHead_sound`).  Otherwise an irreducible application
of `f`, after the definitions, normalizes to `f` over its arguments' normal forms
(`irreducibleApps_res`): no name, which a sort condition would make it; no term whose normal form
is not an application of `f`, which an equation would equate it with; and no instance of the
arguments of a case of `f`'s table that rewrites the application, by the table's rewriting law
(`SymbolVariants.Rewrites`), since an argument under a normal-form condition of the case is one
of the irreducible applications, normal at its root. -/
theorem irreducibleClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : irreducibleClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  unfold irreducibleClash at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact irreducibleHead_sound registry ctx (Bool.and_eq_true_iff.mp h).2 hreal
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨-, p, hp, hcase⟩ := h
  obtain ⟨f, args, rfl, hnorm⟩ := irreducibleApps_res registry henv hp
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcase
  rcases hcase with (⟨c', hc', hcp⟩ | ⟨e', he', hb⟩) | hrw
  · -- a sort condition is on the irreducible application
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    have hatom := sortConds_atom registry henv c hc
    rw [IsAtomNorm, ← hres, hcp, hnorm] at hatom
    rcases hatom with hatom | hatom <;> exact hatom
  · -- an equation with a term whose normal form is never an application of `f`
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    dsimp only at hb
    have heq := ctxEqPairs_sound registry henv e he
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals
      rcases h2 with (h2 | ⟨x, hx, hxm⟩) | ⟨hclosed, hhead⟩
      · -- its shape rules an application of `f` out
        refine mayBeHeaded_sound registry.theory hat f _ (by simpa using h2)
          (args.map fun a => registry.theory.normTerm (a.eval tv)) ?_
        first
          | (rw [hres, ← heq, ← hres, sameValue_sound _ h1, hnorm])
          | (rw [hres, heq, ← hres, sameValue_sound _ h1, hnorm])
      · -- an irreducible application of another symbol
        obtain ⟨g, bs, rfl, hq'⟩ := irreducibleApps_res registry henv hx
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hxm
        obtain ⟨hgf, hxe⟩ := hxm
        have hfx : registry.theory.normTerm ((GTermPattern.func g bs).eval tv) =
            .func f (args.map fun a => registry.theory.normTerm (a.eval tv)) := by
          rw [← hxe]
          first
            | (rw [hres, ← heq, ← hres, sameValue_sound _ h1, hnorm])
            | (rw [hres, heq, ← hres, sameValue_sound _ h1, hnorm])
        exact hgf (GTerm.func.inj (hq'.symm.trans hfx)).1
      · -- a closed term whose normal form is none
        rw [List.isEmpty_iff] at hclosed
        rw [GTermPattern.eval_congr _ (tv₂ := tv) fun id hid => by simp [hclosed] at hid] at hhead
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hhead
        refine hhead ?_
        first
          | (rw [hres, ← heq, ← hres, sameValue_sound _ h1, hnorm]; rfl)
          | (rw [hres, heq, ← hres, sameValue_sound _ h1, hnorm]; rfl)
  · -- the arguments, as they stand or normalized, are those of a case of `f`'s table that
    -- rewrites the application
    unfold rewritingVariant at hrw
    split at hrw
    · cases hrw
    rename_i V hV
    have hVmem := List.mem_of_find?_eq_some hV
    have hVf := List.find?_some hV
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
    obtain ⟨hsym, -⟩ := hVf
    -- either reading: arguments `as` with the normal forms of the application's arguments
    have key : ∀ as : List Sig.GTermPattern,
        as.map (fun a => registry.theory.normTerm (a.eval tv)) =
          args.map (fun a => registry.theory.normTerm (a.eval tv)) →
        (V.cases.any fun c => !c.keepsApplication f && !c.mayKeep
          && (matchTermPatList c.args as []).isSome
          && (c.args.zip as).all fun pa => !c.normal.contains pa.1 ||
            rootNormal registry.theory (closeUnderDefs (ctxDefs registry.theory ctx)
              ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx))
              ((irreducibleApps ctx).map (resolveN (ctxDefs registry.theory ctx)
                ((ctxDefs registry.theory ctx).length + 1))) pa.2) = true → False := by
      intro as has hcase'
      obtain ⟨c, hc, hcase⟩ := List.any_eq_true.mp hcase'
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hcase
      obtain ⟨⟨⟨hk, hmk⟩, hmatch⟩, hall⟩ := hcase
      obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.mp hmatch
      have hargs : c.args.map (·.subst θ.toSubst) = as :=
        GTermPattern.matchTermPatList_subst hθ θ (Bindings.Sub.refl _)
      let σ : Sig.TermValuation := fun m => (θ.toSubst m).eval tv
      have hσ : ∀ q : Sig.GTermPattern, (q.subst θ.toSubst).eval tv = q.eval σ :=
        fun q => GTermPattern.eval_subst _ _ _
      have hlaw := (registry.theory.variants_sound V hVmem).2 c hc (hsym ▸ hk) hmk σ (by
        intro q hq hn
        have hmem : (q, q.subst θ.toSubst) ∈ c.args.zip as := by
          rw [← hargs]
          exact mem_zip_map_self _ hq
        have hrn := List.all_eq_true.mp hall _ hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hrn
        rcases hrn with hrn | hrn
        · rw [List.contains_iff_mem.mpr hn] at hrn
          cases hrn
        cases q with
        | func g ps =>
            rw [GTermPattern.subst_func] at hrn
            have hroot := rootNormal_sound registry henv hrn
            show registry.theory.normTerm ((GTermPattern.func g ps).eval σ) = _
            rw [← hσ, GTermPattern.subst_func, hroot, List.map_map]
            congr 1
            exact List.map_congr_left fun q _ => by simp [Function.comp, hσ]
        | metaVar _ | fresh _ | const _ => trivial)
      apply hlaw
      have hmap : (c.args.map fun q => registry.theory.normTerm (q.eval σ)) =
          args.map fun a => registry.theory.normTerm (a.eval tv) := by
        rw [← has, ← hargs, List.map_map]
        exact List.map_congr_left fun q _ => by simp [Function.comp, hσ]
      rw [hsym, hmap, ← hnorm, registry.theory.normTerm_idempotent]
    dsimp only at hrw
    rcases Bool.or_eq_true_iff.mp hrw with h | h
    · exact key args rfl h
    · refine key _ ?_ h
      rw [List.map_map]
      exact List.map_congr_left fun a _ => normTerm_eval_normPat registry.theory a tv

end Tamalean.Metatheory.Refutation.Checker
