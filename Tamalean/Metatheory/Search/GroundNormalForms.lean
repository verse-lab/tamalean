module

public import Tamalean.Metatheory.Search.GroundProgress
public import Tamalean.Metatheory.Search.Completeness
import Tamalean.Metatheory.Search.EncodedMatch
import Tamalean.Metatheory.Theory.FreshSubstSound
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Normal-form conditions at the heads of ground equations

The solved check fails a leaf with a normal-form condition `irreducible p` whose instance is no
normal form at the values it gives the variables: each the value its definition resolves to,
normalized, with a fresh name of its own for each variable the definitions leave open
(`normalValues`, `reducible_of_firstFailure`).  Over a carrier with ground equations over a base
without heads of its own (`GroundHeads … fun _ => false`, as over free constructors), such a
condition is closed, or its pattern has a rule head inside an argument after the definitions
(`groundNormal_of_failure`, `GroundNormalResidual`):

* **where the arguments mention no rule head**, the values of the condition's instance are the
  encodings of the resolved arguments, metavariables as fresh names, and those are normal forms
  (`normTerm_encode_of_avoids`): the carrier normalizes argument-wise at every other symbol but
  the constants of the right-hand sides, which are their own normal forms;
* so the instance is reducible only at a rule head, and only where the rule's argument patterns
  match the encodings (`GroundHeads.reduces`), hence match the resolved arguments themselves
  (`matchTermPatList_of_encode`: a pattern without fresh names matches a pattern whose encoding
  is one of its instances);
* and that match is the closer's test (`rewritingVariant`, in `irreducibleClash`): the rule's
  case of the head's table rewrites the application.

Over a base with heads of its own, such as Diffie–Hellman's, the encoding of a resolved pattern
need not be a normal form, and this file says nothing.

What is left: a condition whose resolved arguments have a rule head inside, such as
`irreducible verify(?s, ?m, ?k)` with `?s` defined as `verify(…)`, where the check normalizes the
inner application and the closer, which reads the arguments as they stand, does not; and a
condition up to the arrangement of AC factors, which no move over such a carrier adds.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normal forms of encodings -/

/-- **The resolutions of a pattern's metavariables avoid heads its substitute avoids.** -/
theorem patAvoids_subst {heads : Sig.FunSym → Bool} {σ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, patAvoids heads (p.subst σ) = true →
      ∀ m ∈ p.metas, patAvoids heads (σ m) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro h m hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      simpa using h
  | fresh _ | const _ => intro _ m hm; simp at hm
  | func f args ih =>
      intro h m hm
      simp only [GTermPattern.subst_func, patAvoids, Bool.and_eq_true, patAvoidsList_iff,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      exact ih a ha (h.2 a ha) m hma

/-- **The encoding of a pattern without destructors and rule heads is a normal form**, over a
carrier with ground equations: the carrier normalizes argument-wise at its other symbols but the
right-hand sides' constants, which are their own normal forms, and fixes names. -/
theorem normTerm_encode_of_avoids {T : GTheory Sig} {G : GroundRules Sig.toGTermSignature}
    (hG : GroundHeads T G fun _ => false) (off : Nat) :
    ∀ q : Sig.GTermPattern, q.constructorOnly = true → q.wellFormed = true →
      patAvoids G.hasRule q = true → T.normTerm (q.encodeMetas off) = q.encodeMetas off := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar m => intro _ _ _; exact T.atomsFixed.1 _
  | fresh n => intro _ _ _; exact T.atomsFixed.1 _
  | const c => intro _ _ _; exact T.atomsFixed.2 _
  | func f qs ih =>
      intro hco hwf hav
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true] at hco
      simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hwf
      simp only [patAvoids, Bool.and_eq_true, Bool.not_eq_true', patAvoidsList_iff] at hav
      cases hrh : G.isRhsHead f with
      | true =>
          obtain ⟨h0, -, hn⟩ := hG.rhsHead f hrh
          have : qs = [] := List.eq_nil_of_length_eq_zero (hwf.1.trans h0)
          subst this
          simpa using hn
      | false =>
          rw [GTermPattern.encodeMetas_func, T.argwise_sound f (hG.argwise f hco.1 hav.1 hrh rfl),
            List.map_map]
          congr 1
          exact List.map_congr_left fun a ha => ih a ha (hco.2 a ha) (hwf.2 a ha) (hav.2 a ha)

/-- **The check's instance of a normal-form condition is the encoding of the resolved pattern**,
where no metavariable of the pattern resolves to a term with a rule head, in a context without
destructors: each value is the encoding of a resolution, a normal form already
(`normTerm_encode_of_avoids`), at an offset above every fresh name of the resolved pattern. -/
theorem eval_normalValues {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {G : GroundRules Sig.toGTermSignature}
    (hG : GroundHeads registry.theory G fun _ => false)
    {ctx : Ctx Sig} (hsh : Passes ShapeTest.scope ctx)
    {p : Sig.GTermPattern}
    (hav : ∀ m ∈ p.metas, patAvoids G.hasRule (resolvedIn registry ctx (.metaVar m)) = true) :
    ∃ off, (resolvedIn registry ctx p).freshCeil ≤ off ∧
      p.eval (normalValues registry ctx p) = (resolvedIn registry ctx p).encodeMetas off := by
  refine ⟨(p.metas.map fun m => (resolvedIn registry ctx (.metaVar m)).freshCeil).foldl max
    p.freshCeil, ?_, ?_⟩
  · rw [resolvedIn, resolveN_eq_subst]
    exact freshCeil_subst_le p (foldl_max_ge_init _ _) fun m hm =>
      foldl_max_ge_of_mem _ (List.mem_map_of_mem hm)
  · have hval : ∀ m ∈ p.metas, normalValues registry ctx p m =
        (resolvedIn registry ctx (.metaVar m)).encodeMetas
          ((p.metas.map fun m => (resolvedIn registry ctx (.metaVar m)).freshCeil).foldl max
            p.freshCeil) := by
      intro m hm
      exact normTerm_encode_of_avoids hG _ _
        (hsh.expand.resolveN_constructorOnly registry.theory _ rfl)
        (hsh.expand.resolveN_wellFormed registry.theory _ rfl) (hav m hm)
    rw [GTermPattern.eval_congr p hval, resolvedIn, resolveN_eq_subst, encodeMetas_eq_eval,
      GTermPattern.eval_subst]
    congr 1
    funext m
    exact encodeMetas_eq_eval _ _

/-! ## The closer of irreducible applications reads the rule's match -/

/-- **A rule's match on the arguments of an application of its head is a variant that rewrites
it** (`rewritingVariant`): the rule's case of the head's table, which marks nothing irreducible. -/
theorem rewritingVariant_of_match {T : GTheory Sig} {G : GroundRules Sig.toGTermSignature}
    (hG : GroundHeads T G fun _ => false)
    {r₀ : GRewriteRule Sig.toGTermSignature} (hr₀ : r₀ ∈ G.rules)
    {atoms : List TermMetaId} {irrs args : List Sig.GTermPattern} (hlen : args.length = r₀.args.length)
    (hm : (matchTermPatList r₀.args args []).isSome = true) :
    rewritingVariant T atoms irrs r₀.head args = true := by
  obtain ⟨-, -, htab⟩ := hG.ruleHead r₀ hr₀
  unfold rewritingVariant
  rw [hlen, htab]
  simp [GroundRules.ruleVariants, Variant.keepsApplication, hm]

/-! ## The failure of a normal-form condition -/

/-- **What the closers at the ground heads leave of a normal-form condition the leaf does not
meet.**

* **`nested`**: after the definitions, an argument of the condition's application has a rule
  head inside, `irreducible verify(?s, ?m, ?k)` with `?s` defined as `verify(…)`.  The check
  normalizes the inner application; the closer reads the arguments as they stand
  (`rewritingVariant`).
* **`ac`**: a condition up to the arrangement of AC factors, which no move over a carrier with
  ground equations and without AC symbols adds; its closer reads heads only (`irreducibleHead`). -/
inductive GroundNormalResidual (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (G : GroundRules Sig.toGTermSignature)
    (ctx : Ctx Sig) : Prop where
  | nested (p : Sig.GTermPattern) (f : Sig.FunSym) (args : List Sig.GTermPattern) :
      Constraint.irreducible p ∈ ctx → resolvedIn registry ctx p = .func f args →
      (∃ a ∈ args, patAvoids G.hasRule a = false) → GroundNormalResidual registry G ctx
  | ac (p : Sig.GTermPattern) :
      Constraint.irreducibleAC p ∈ ctx → GroundNormalResidual registry G ctx

/-- **A normal-form failure at a leaf the leaf test leaves open is a residual case**, over a
carrier with ground equations, in a context without destructors: the case of `reducible` in
`SearchReachable.move_of_unsolved`.  Where the condition's resolved arguments have no rule head
inside, its instance is the encoding of the resolved application, whose arguments are normal forms
(`eval_normalValues`, `normTerm_encode_of_avoids`): a variable's or a name's is its own normal form,
and an application's head is a rule head, the carrier being argument-wise at every other but at the
right-hand sides' constants.  So the rule matches the encodings (`GroundHeads.reduces`), hence the
resolved arguments (`matchTermPatList_of_encode`), which the closer reads
(`rewritingVariant_of_match`, `leafCloses_of_rewritingVariant`). -/
theorem groundNormal_of_failure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {G : GroundRules Sig.toGTermSignature}
    (hG : GroundHeads registry.theory G fun _ => false)
    {ctx : Ctx Sig} (hsh : Passes ShapeTest.scope ctx)
    (hopen : leafCloses registry ctx = false) {cert : Certificate Sig} {next : Supply}
    {p : Sig.GTermPattern}
    (hff : firstFailure registry D lemmas ctx cert next = some (.equations (.reducible p))) :
    GroundNormalResidual registry G ctx := by
  rcases reducible_of_firstFailure hff with ⟨hc, hred⟩ | hac
  swap
  · exact .ac p hac
  have hpp := hsh _ hc
  have hco : p.constructorOnly = true := GTermPattern.constructorOnly_of_scope hpp
  have hwf : p.wellFormed = true := GTermPattern.wellFormed_of_scope hpp
  cases p with
  | metaVar m =>
      exact absurd (registry.theory.normTerm_idempotent _) (by simpa [normalValues] using hred)
  | fresh n => exact absurd (registry.theory.atomsFixed.1 n) (by simpa using hred)
  | const c => exact absurd (registry.theory.atomsFixed.2 c) (by simpa using hred)
  | func f ps =>
      have hres : resolvedIn registry ctx (.func f ps) =
          .func f (ps.map (resolvedIn registry ctx)) := resolveN_func_map _ f ps
      by_cases hav : ∀ a ∈ ps.map (resolvedIn registry ctx), patAvoids G.hasRule a = true
      swap
      · simp only [not_forall, Bool.not_eq_true] at hav
        obtain ⟨a, ha, haf⟩ := hav
        exact .nested _ f _ hc hres ⟨a, ha, haf⟩
      exfalso
      -- the metavariables resolve to terms without rule heads
      have hmetas : ∀ m ∈ (GTermPattern.func f ps).metas,
          patAvoids G.hasRule (resolvedIn registry ctx (.metaVar m)) = true := by
        intro m hm
        simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨a, ha, hma⟩ := hm
        have := hav _ (List.mem_map_of_mem ha)
        rw [resolvedIn, resolveN_eq_subst] at this
        exact patAvoids_subst a this m hma
      obtain ⟨off, hoff, heval⟩ := eval_normalValues hG hsh hmetas
      rw [heval, hres, GTermPattern.encodeMetas_func] at hred
      -- the resolved application's arguments: no destructor, at their arity
      have hco' := hsh.expand.resolveN_constructorOnly registry.theory
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) hco
      have hwf' := hsh.expand.resolveN_wellFormed registry.theory
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) hwf
      change (resolvedIn registry ctx (.func f ps)).constructorOnly = true at hco'
      change (resolvedIn registry ctx (.func f ps)).wellFormed = true at hwf'
      rw [hres] at hco' hwf' hoff
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true] at hco'
      simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hwf'
      have hnorm : (ps.map (resolvedIn registry ctx)).map (registry.theory.normTerm ∘
          GTermPattern.encodeMetas off) = (ps.map (resolvedIn registry ctx)).map
            (GTermPattern.encodeMetas off) :=
        List.map_congr_left fun a ha => normTerm_encode_of_avoids hG off a (hco'.2 a ha)
          (hwf'.2 a ha) (hav a ha)
      cases hgr : G.hasRule f with
      | true =>
          obtain ⟨r₀, hrf⟩ := G.hasRule_iff.mp hgr
          obtain ⟨hr₀, rfl⟩ := G.ruleFor_some hrf
          obtain ⟨-, har, -⟩ := hG.ruleHead r₀ hr₀
          obtain ⟨θ, hθ⟩ := hG.reduces r₀ hr₀ _ (fun v hv => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
            exact normTerm_encode_of_avoids hG off a (hco'.2 a ha) (hwf'.2 a ha) (hav a ha)) hred
          obtain ⟨σ', hm, -⟩ := matchTermPatList_of_encode r₀.args _ []
            (by simpa using G.args_freshFree r₀ hr₀)
            (fun a ha => Nat.le_trans (GTermPattern.freshCeil_le_of_mem ha) hoff)
            (bindsEncoded_nil off θ) hθ
          have hlen : (ps.map (resolvedIn registry ctx)).length = r₀.args.length := by
            rw [hwf'.1, har]
          have := leafCloses_of_rewritingVariant hc
            (rewritingVariant_of_match hG hr₀ hlen (by simp [hm]))
          rw [hopen] at this
          cases this
      | false =>
          cases hrh : G.isRhsHead f with
          | true =>
              obtain ⟨h0, -, hn⟩ := hG.rhsHead f hrh
              have : ps = [] := by simpa using hwf'.1.trans h0
              subst this
              exact hred (by simpa using hn)
          | false =>
              rw [registry.theory.argwise_sound f (hG.argwise f hco'.1 hgr hrh rfl), List.map_map]
                at hred
              exact hred (by rw [hnorm])

end Tamalean.Metatheory.Refutation.Search
