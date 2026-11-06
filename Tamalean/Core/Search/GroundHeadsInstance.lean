module

public import Tamalean.Core.Search.GroundProgress
public import Tamalean.Core.Theory.GroundLayerSound
import Tamalean.Core.Theory.DestructorMatchSound
import Tamalean.Core.Theory.Canon
import Tamalean.Core.Theory.NormalizationSpecSound
import Tamalean.Core.Theory.DestructorLayerSound

/-!
# A ground layer has what the progress cases read

The progress cases at the heads of ground equations (`GroundProgress.lean`,
`GroundNormalForms.lean`) read a carrier through `GroundHeads`.  The frontend's carrier for a
model with ground equations is a ground layer (`RTheory.withGround`) over a carrier `B`, for
`builtins: signing` a destructor layer over free constructors.  This file proves `GroundHeads`
for every such layer once (`GroundHeads.of_withGround`), from what `B` and the rules are:

* `B` normalizes argument-wise at every symbol that is no destructor, and has no table of
  variants (both hold of a destructor layer over free constructors);
* each rule's head is at the rule's arity, each right-hand side is a nullary application at
  arity zero, and each rule has a metavariable that is none of its argument patterns by itself;

all decidable for a model.  The rest is the ground layer's own: its constructor reduces an
application of a rule head exactly where the rule's argument patterns match (`groundTop`), its
tables are the rules' (`GroundRules.variants`), and its gates drop the ground heads
(`groundOpaque`, `groundShapeSafe`).  At a symbol foreign to `B` its normalizer keeps the
application or gives a constant (`norm_groundTop_func`), so it makes no term without destructors
larger (`sizeOf_decode_norm`) and keeps the names an instance of a rule's argument pattern gives
(`mem_metas_decode_norm`).  A model decides what this asks of its rules by one test
(`GroundHeads.rulesB`, `GroundHeads.of_withGroundB`).

What this does not give:
* a ground layer over a base with a table of variants, such as Diffie–Hellman, xor or multiset
  union (`B.variants = []` fails), or over a base with an equation at a symbol that is no
  destructor (`B.isOpaque` fails there): a model with signing and Diffie–Hellman is not covered;
* coverage by the completeness theorem: no statement reads `GroundHeads` yet, and the theorem's
  scope still excludes carriers with tables (`ModelScope.theory`).

The last precondition, a metavariable that is none of the argument patterns by itself, is what the
proof of progress needs, not what the search needs (`GroundHeads.hidden`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker Normalization

variable {Sig : GProtocolSignature}

/-- **The table of a rule head is the rule's**, among the tables of rules with pairwise different
heads. -/
theorem find?_ruleVariants {r : GRewriteRule Sig.toGTermSignature} :
    ∀ {rs : List (GRewriteRule Sig.toGTermSignature)}, rs.Pairwise (fun a b => a.head ≠ b.head) →
      r ∈ rs → (rs.map GroundRules.ruleVariants).find?
        (fun V => decide (V.sym = r.head) && V.arity == r.args.length) =
          some (GroundRules.ruleVariants r)
  | [], _, h => by simp at h
  | r' :: rs, hp, h => by
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp h with rfl | h
      · simp [GroundRules.ruleVariants]
      · have hne : r'.head ≠ r.head := hp.1 r h
        rw [List.map_cons, List.find?_cons]
        simp only [GroundRules.ruleVariants, hne, decide_false, Bool.false_and]
        exact find?_ruleVariants hp.2 h

/-- **A table of a ground layer whose base has none is a rule head's.** -/
theorem hasRule_of_find?_ruleVariants (G : GroundRules Sig.toGTermSignature) {f : Sig.FunSym}
    {n : Nat} {V : SymbolVariants Sig.toGTermSignature}
    (h : (G.rules.map GroundRules.ruleVariants).find?
      (fun V => decide (V.sym = f) && V.arity == n) = some V) : G.hasRule f = true := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← hp.1]
  exact G.hasRule_of_mem hr

/-! ## What the normalizer does at a symbol foreign to the base -/

/-- **At a symbol foreign to the base, the ground layer's normalizer keeps the application with its
arguments' normal forms, or, where a ground rule applies, gives its constant.** -/
theorem norm_groundTop_func (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    {f : Sig.FunSym} (hf : B.isOpaque f = true) (args : List Sig.GTerm) :
    norm (groundTop B G) (.func f args) = .func f (args.map (norm (groundTop B G))) ∨
      ∃ c, norm (groundTop B G) (.func f args) = .func c [] := by
  have hcanon : ∀ v ∈ args.map (norm (groundTop B G)), Canon B.top v := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hv
    exact canon_g_to_b B G hG (canon_norm (groundTop_topCanon B G hB hG) a)
  rw [norm_func]
  cases hrf : G.ruleFor f with
  | none =>
      left
      rw [groundTop_of_none B G hrf]
      exact B.top_eq_of_opaque hf hcanon
  | some r =>
      cases hm : dmatchList r.args (args.map (norm (groundTop B G))) [] with
      | none =>
          left
          rw [groundTop_of_nomatch B G hrf hm]
          exact B.top_eq_of_opaque hf hcanon
      | some σ =>
          right
          obtain ⟨hr, -⟩ := G.ruleFor_some hrf
          obtain ⟨c, hc, -⟩ := hrhs r hr
          refine ⟨c, ?_⟩
          rw [groundTop_of_match B G hrf hm, hc]
          rfl

/-- A list is no larger where each member is no larger. -/
theorem sizeOf_map_le {α β : Type} [SizeOf β] {g h : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, sizeOf (g a) ≤ sizeOf (h a)) → sizeOf (l.map g) ≤ sizeOf (l.map h)
  | [], _ => Nat.le_refl _
  | a :: l, hle => by
      simp only [List.map_cons, List.cons.sizeOf_spec]
      have h₁ := hle a List.mem_cons_self
      have h₂ := sizeOf_map_le (l := l) fun b hb => hle b (List.mem_cons_of_mem _ hb)
      omega

/-- A list has size one at least. -/
theorem one_le_sizeOf_list {β : Type} [SizeOf β] : ∀ l : List β, 1 ≤ sizeOf l
  | [] => by simp
  | b :: l => by simp only [List.cons.sizeOf_spec]; omega

/-- **The ground layer's normalizer makes no term without destructors larger**, read back as a
pattern, under every instance of its metavariables: it keeps an application or gives a constant
(`norm_groundTop_func`). -/
theorem sizeOf_decode_norm (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (θ : TermMetaId → Sig.GTermPattern) :
    ∀ u : Sig.GTerm, u.constructorOnly = true →
      sizeOf ((GTermPattern.decode (norm (groundTop B G) u)).subst θ) ≤
        sizeOf ((GTermPattern.decode u).subst θ) := by
  intro u
  induction u using GTerm.inductionOn with
  | fresh n => intro _; exact Nat.le_refl _
  | const c => intro _; exact Nat.le_refl _
  | func f args ih =>
      intro hco
      rw [GTerm.constructorOnly_func, Bool.and_eq_true] at hco
      have hf : Sig.isDestructor f = false := by simpa using hco.1
      have hargs : ∀ a ∈ args, a.constructorOnly = true := fun a ha =>
        (List.all_eq_true.mp (by simpa using hco.2)) a ha
      rcases norm_groundTop_func B G hB hG hrhs (hop f hf) args with h | ⟨c, h⟩ <;> rw [h]
      · rw [GTermPattern.decode_func, GTermPattern.decode_func,
          GTermPattern.subst_func, GTermPattern.subst_func, GTermPattern.func.sizeOf_spec,
          GTermPattern.func.sizeOf_spec, List.map_map, List.map_map, List.map_map]
        have := sizeOf_map_le (l := args)
          (g := fun a => (GTermPattern.decode (norm (groundTop B G) a)).subst θ)
          (h := fun a => (GTermPattern.decode a).subst θ)
          fun a ha => ih a ha (hargs a ha)
        exact Nat.add_le_add_left this _
      · rw [GTermPattern.decode_func, GTermPattern.decode_func,
          GTermPattern.subst_func, GTermPattern.subst_func, GTermPattern.func.sizeOf_spec,
          GTermPattern.func.sizeOf_spec]
        have hl := one_le_sizeOf_list ((args.map GTermPattern.decode).map
          (GTermPattern.subst θ))
        have hc : sizeOf c = 0 := rfl
        have hf0 : sizeOf f = 0 := rfl
        simp only [List.map_nil, List.nil.sizeOf_spec]
        omega

/-- **The ground layer's normalizer keeps the name that an instance of a constructor pattern
gives one of the pattern's metavariables**: the pattern's symbols are foreign to the base and have
no ground rule, so the normalizer keeps their applications. -/
theorem mem_metas_decode_norm (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    {j m : TermMetaId} {θ : TermMetaId → Sig.GTermPattern} (hθ : θ j = .metaVar m) :
    ∀ a : Sig.GTermPattern, patConstructor B.isOpaque G.hasRule a = true → j ∈ a.metas →
      m ∈ (GTermPattern.decode (norm (groundTop B G) (a.subst θ).encode)).metas := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar j' =>
      intro _ hj
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hj
      subst hj
      rw [GTermPattern.subst_metaVar, hθ]
      simp [GTermPattern.encode, GTermPattern.decode, GTermPattern.decodeAtom]
  | fresh _ | const _ => intro _ hj; simp at hj
  | func f args ih =>
      intro hpc hj
      simp only [patConstructor, Bool.and_eq_true, Bool.not_eq_true'] at hpc
      obtain ⟨⟨hfo, hnr⟩, hl⟩ := hpc
      have hl' := patConstructorList_iff.mp hl
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hj
      obtain ⟨a, ha, hja⟩ := hj
      have hcanon : ∀ v ∈ (args.map (fun p => (p.subst θ).encode)).map
          (norm (groundTop B G)), Canon B.top v := by
        intro v hv
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
        exact canon_g_to_b B G hG (canon_norm (groundTop_topCanon B G hB hG) w)
      have hkeep : norm (groundTop B G) ((GTermPattern.func f args).subst θ |>.encode) =
          .func f ((args.map (fun p => (p.subst θ).encode)).map
            (norm (groundTop B G))) := by
        rw [GTermPattern.subst_func, GTermPattern.encode_func, List.map_map, norm_func,
          groundTop_of_none B G (G.hasRule_eq_false.mp hnr)]
        exact B.top_eq_of_opaque hfo hcanon
      rw [hkeep, GTermPattern.decode_func, GTermPattern.metas_func, List.mem_flatMap]
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩,
        rfl⟩, ?_⟩
      exact ih a ha (hl' a ha) hja

/-- **The ground layer's open normal form makes no term without destructors larger**, under every
instance of its metavariables (`sizeOf_decode_norm`). -/
theorem sizeOf_normPat_subst (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (θ : TermMetaId → Sig.GTermPattern) {t : Sig.GTermPattern} (ht : t.constructorOnly = true) :
    sizeOf ((normPat (GTheory.ofRTheory (RTheory.withGround B G hB hG)) t).subst θ) ≤
      sizeOf (t.subst θ) := by
  have h := sizeOf_decode_norm B G hB hG hop hrhs θ t.encode (encode_constructorOnly t ht)
  rw [GTermPattern.decode_encode] at h
  unfold normPat
  exact h

/-- **The engine's reading over the ground layer makes no term without destructors larger**,
under every instance of its metavariables: where it takes the open normal form, by
`sizeOf_normPat_subst`; where it keeps a head, argument by argument. -/
theorem sizeOf_normBelow_subst (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (θ : TermMetaId → Sig.GTermPattern) :
    ∀ t : Sig.GTermPattern, t.constructorOnly = true →
      sizeOf ((normBelow (GTheory.ofRTheory (RTheory.withGround B G hB hG)) t).subst θ) ≤
        sizeOf (t.subst θ) := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      intro ht
      cases h : normAccepts (normPat (GTheory.ofRTheory (RTheory.withGround B G hB hG))
          (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts h]
        have hargs : ∀ a ∈ args, a.constructorOnly = true := fun a ha => by
          rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at ht
          exact ht.2 a ha
        show sizeOf ((GTermPattern.func f (args.map (normBelow _))).subst θ) ≤ _
        rw [GTermPattern.subst_func, GTermPattern.subst_func, GTermPattern.func.sizeOf_spec,
          GTermPattern.func.sizeOf_spec, List.map_map]
        have := sizeOf_map_le (l := args)
          (g := fun a => (normBelow (GTheory.ofRTheory (RTheory.withGround B G hB hG)) a).subst θ)
          (h := fun a => a.subst θ) fun a ha => ih a ha (hargs a ha)
        exact Nat.add_le_add_left this _
      · rw [normBelow_of_accepts h]
        exact sizeOf_normPat_subst B G hB hG hop hrhs θ ht
  | metaVar _ | fresh _ | const _ =>
      intro ht
      rw [normBelow_eq, normOr]
      split
      · exact sizeOf_normPat_subst B G hB hG hop hrhs θ ht
      · exact Nat.le_refl _

/-- **The engine's reading over the ground layer keeps the name that an instance of a constructor
pattern gives one of the pattern's metavariables**: where it takes the open normal form, by
`mem_metas_decode_norm`; where it keeps a head, in the argument that has the metavariable. -/
theorem mem_metas_normBelow_subst (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    {j m : TermMetaId} {θ : TermMetaId → Sig.GTermPattern} (hθ : θ j = .metaVar m) :
    ∀ a : Sig.GTermPattern, patConstructor B.isOpaque G.hasRule a = true → j ∈ a.metas →
      m ∈ (normBelow (GTheory.ofRTheory (RTheory.withGround B G hB hG)) (a.subst θ)).metas := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar j' =>
      intro hpc hj
      have hn : m ∈ (normPat (GTheory.ofRTheory (RTheory.withGround B G hB hG))
          ((GTermPattern.metaVar j').subst θ)).metas := by
        unfold normPat
        exact mem_metas_decode_norm B G hB hG hθ _ hpc hj
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hj
      subst hj
      rw [normBelow_eq, normOr]
      split
      · exact hn
      · rw [GTermPattern.subst_metaVar, hθ]
        simp [belowArgs]
  | fresh _ | const _ => intro _ hj; simp at hj
  | func f args ih =>
      intro hpc hj
      cases h : normAccepts (normPat (GTheory.ofRTheory (RTheory.withGround B G hB hG))
          ((GTermPattern.func f args).subst θ)) ((GTermPattern.func f args).subst θ)
      · rw [normBelow_of_not_accepts h, GTermPattern.subst_func]
        simp only [patConstructor, Bool.and_eq_true] at hpc
        have hl' := patConstructorList_iff.mp hpc.2
        simp only [GTermPattern.metas_func, List.mem_flatMap] at hj
        obtain ⟨a, ha, hja⟩ := hj
        show m ∈ (GTermPattern.func f ((args.map (GTermPattern.subst θ)).map
          (normBelow _))).metas
        rw [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩, ih a ha (hl' a ha) hja⟩
      · rw [normBelow_of_accepts h]
        unfold normPat
        exact mem_metas_decode_norm B G hB hG hθ _ hpc hj

/-- **Every ground layer over a carrier without tables that is argument-wise at every symbol but
the destructors has what the progress cases read**, given that the rules' heads are at their
rules' arities, their right-hand sides nullary applications at arity zero, and each rule has a
metavariable that is none of its argument patterns by itself.  Its normalizer makes no pattern
without destructors larger, and keeps that metavariable's name in every instance (the argument
patterns are constructor patterns, `GroundRules.DisjointFrom.args_constructor`). -/
theorem GroundHeads.of_withGround (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true) (hv : B.variants = [])
    (har : ∀ r ∈ G.rules, Sig.funArity r.head = r.args.length)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (hhid : ∀ r ∈ G.rules, ∃ j : TermMetaId, ∃ a ∈ r.args, j ∈ a.metas ∧
      ∀ b ∈ r.args, b ≠ .metaVar j) :
    GroundHeads (GTheory.ofRTheory (RTheory.withGround B G hB hG)) G := by
  have hidem := groundTop_idem B G hB hG
  have htop := groundTop_topCanon B G hB hG
  -- the carrier's tables are the rules'
  have hvars : ∀ f n, variantsOf (GTheory.ofRTheory (RTheory.withGround B G hB hG)) f n =
      (G.rules.map GroundRules.ruleVariants).find?
        (fun V => decide (V.sym = f) && V.arity == n) := by
    intro f n
    simp [variantsOf, GTheory.ofRTheory, RTheory.withGround, hv, GroundRules.variants]
  -- what a right-hand side's head is
  have hrhsHead : ∀ c, G.isRhsHead c = true →
      Sig.funArity c = 0 ∧ G.ruleFor c = none ∧ B.isOpaque c = true := by
    intro c hc
    unfold GroundRules.isRhsHead at hc
    obtain ⟨r, hr, hrc⟩ := List.any_eq_true.mp hc
    obtain ⟨c', hc', h0⟩ := hrhs r hr
    simp only [hc', GroundRules.rhsHead?, decide_eq_true_eq, Option.some.injEq] at hrc
    subst hrc
    rcases ground_result_cases B G hG hr with ⟨s, hs⟩ | ⟨c'', hc'', -, hop'', hnone, -⟩
    · rw [hc'] at hs; cases hs
    · rw [hc'] at hc''
      cases hc''
      exact ⟨h0, hnone, hop''⟩
  have hshape : ∀ f, B.isOpaque f = true → G.hasRule f = false →
      groundShapeSafe B G f = true := fun f hf hr => by
    simp [groundShapeSafe, B.gated.opaque_shape f hf, hr]
  refine
    { argwise := fun f hd hr hrh => (groundOpaque_iff B G).mpr ⟨hop f hd, G.hasRule_eq_false.mp hr,
        hrh⟩
      ruleHead := fun r hr => ⟨by
          show groundOpaque B G r.head = false
          simp [groundOpaque, G.hasRule_of_mem hr], har r hr,
        by rw [hvars]; exact find?_ruleVariants G.heads_nodup hr⟩
      rhs := fun r hr => (hrhs r hr).imp fun _ h => h.1
      rhsHead := fun c hc => by
        obtain ⟨h0, hnone, hopc⟩ := hrhsHead c hc
        refine ⟨h0, G.hasRule_eq_false.mpr hnone, ?_⟩
        show norm (groundTop B G) (.func c []) = .func c []
        rw [norm_func, List.map_nil, groundTop_of_none B G hnone]
        exact B.top_eq_of_opaque hopc (by simp)
      hidden := fun r hr => by
        obtain ⟨j, a, ha, hja, hbare⟩ := hhid r hr
        refine ⟨j, a, ha, hja, hbare, fun θ m hθ => ?_⟩
        have hpc := patConstructorList_iff.mp (hG.args_constructor r hr) a ha
        have hin : m ∈ (a.subst θ).metas := mem_metas_subst_of_mem θ a hja (by simp [hθ])
        -- the engine reads the instance as it is, or below a head its open normal form, which
        -- keeps `?m`
        unfold normNodeTerm
        split
        · exact hin
        · exact mem_metas_normBelow_subst B G hB hG hθ a hpc hja
      size := fun θ t ht => by
        unfold normNodeTerm
        split
        · exact Nat.le_refl _
        · exact sizeOf_normBelow_subst B G hB hG hop hrhs θ t ht
      reduces := fun r hr vs hvs hne => by
        change norm (groundTop B G) (.func r.head vs) ≠ .func r.head vs at hne
        have hmap : vs.map (norm (groundTop B G)) = vs :=
          (List.map_congr_left (g := id) hvs).trans (List.map_id _)
        rw [norm_func, hmap] at hne
        cases hm : dmatchList r.args vs [] with
        | some σ => exact ⟨DBind.toVal σ, dmatchList_sound hm σ (DBind.Extends.refl σ)⟩
        | none =>
            exfalso
            rw [groundTop_of_nomatch B G (G.ruleFor_of_mem hr) hm] at hne
            exact hne (B.top_eq_of_opaque (hG.head_opaque r hr) fun a ha => canon_g_to_b B G hG
              ((isNormalized_iff_canon htop a).mp (hvs a ha)))
      sound := fun r hr => by
        intro c hc σ _
        simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · -- the rule's case: the application reduces to the right-hand side
          change norm (groundTop B G) (.func r.head (r.args.map (·.eval σ))) =
            norm (groundTop B G) (r.rhs.eval σ)
          let τ : TermValuation Sig.toGTermSignature := fun m => norm (groundTop B G) (σ m)
          have hτ : ∀ x, Canon (groundTop B G) (τ x) := fun x => canon_norm htop (σ x)
          have hcons := patConstructorList_iff.mp (hG.args_constructor r hr)
          have hargs : (r.args.map (·.eval σ)).map (norm (groundTop B G)) =
              r.args.map (·.eval τ) := by
            rw [List.map_map]
            exact List.map_congr_left fun p hp => by
              simp only [Function.comp_apply]
              rw [norm_eval_normTerm_valuation hidem σ p]
              exact norm_g_constructor B G hB hG hτ (hcons p hp)
          obtain ⟨σ', hm, -, -⟩ := dmatchList_complete r.args τ [] fun _ _ h => by cases h
          rw [norm_func, hargs, groundTop_of_match B G (G.ruleFor_of_mem hr) hm,
            norm_ground_rhs B G hG hr]
        · -- the normal form's case: the result is the application itself
          simp [GroundRules.ruleVariants, GroundRules.bareApp, GTermPattern.eval_func]
      tables := fun f n V h => by
        rw [hvars] at h
        exact hasRule_of_find?_ruleVariants G h
      rhsClash := fun c hc q hq => by
        obtain ⟨-, hnone, hopc⟩ := hrhsHead c hc
        have hcs := hshape c hopc (G.hasRule_eq_false.mpr hnone)
        show GTermPattern.clashGated _ (groundOpaque B G) (groundShapeSafe B G) B.towerHead
            (.func c []) q = true ∧
          GTermPattern.clashGated _ (groundOpaque B G) (groundShapeSafe B G) B.towerHead q
            (.func c []) = true
        rcases hq with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨g, qs, rfl, hgd, hgr, hgc⟩
        · simp [GTermPattern.clashGated, hcs]
        · simp [GTermPattern.clashGated, hcs]
        · have hgs := hshape g (hop g hgd) hgr
          simp [GTermPattern.clashGated, hcs, hgs, hgc, Ne.symm hgc] }

/-! ## What a model decides of its rules, as one test -/

/-- **What `GroundHeads.of_withGround` asks of the rules, as one test**: each rule's head is at the
rule's arity, its right-hand side is an application of a symbol at arity zero to no argument, and
an argument pattern has a metavariable that is none of the argument patterns by itself.  Every
model decides it at once (`GroundHeads.of_withGroundB`). -/
@[expose] def GroundHeads.rulesB (G : GroundRules Sig.toGTermSignature) : Bool :=
  G.rules.all fun r =>
    decide (Sig.funArity r.head = r.args.length) &&
    (match r.rhs with
      | .func c [] => decide (Sig.funArity c = 0)
      | _ => false) &&
    r.args.any fun a => a.metas.any fun j => r.args.all fun b => !decide (b = .metaVar j)

/-- **The test says what `GroundHeads.of_withGround` asks of the rules.** -/
theorem GroundHeads.of_rulesB {G : GroundRules Sig.toGTermSignature}
    (h : GroundHeads.rulesB G = true) :
    (∀ r ∈ G.rules, Sig.funArity r.head = r.args.length) ∧
      (∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0) ∧
      (∀ r ∈ G.rules, ∃ j : TermMetaId, ∃ a ∈ r.args, j ∈ a.metas ∧
        ∀ b ∈ r.args, b ≠ .metaVar j) := by
  simp only [GroundHeads.rulesB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun r hr => (h r hr).1.1, fun r hr => ?_, fun r hr => ?_⟩
  · have hc := (h r hr).1.2
    split at hc
    · rename_i c heq
      exact ⟨c, heq, by simpa using hc⟩
    · cases hc
  · obtain ⟨a, ha, hj⟩ := List.any_eq_true.mp (h r hr).2
    obtain ⟨j, hj, hall⟩ := List.any_eq_true.mp hj
    exact ⟨j, a, ha, hj, fun b hb => by simpa using List.all_eq_true.mp hall b hb⟩

/-- **A ground layer whose rules pass the test (`GroundHeads.rulesB`) has what the progress cases
read**, over a carrier without tables that is argument-wise at every symbol but the destructors
(`GroundHeads.of_withGround`). -/
theorem GroundHeads.of_withGroundB (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true) (hv : B.variants = [])
    (hr : GroundHeads.rulesB G = true) :
    GroundHeads (GTheory.ofRTheory (RTheory.withGround B G hB hG)) G :=
  have h := GroundHeads.of_rulesB hr
  GroundHeads.of_withGround B G hB hG hop hv h.1 h.2.1 h.2.2

/-- **Every table of a ground layer whose base has none says what the application is**
(`SymbolVariants.Sound`): it is a rule head's (`GroundHeads.sound`).  The first law of the tables
the invariant reads (`TableLaws.sound`). -/
theorem withGround_tables_sound (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hop : ∀ f, Sig.isDestructor f = false → B.isOpaque f = true) (hv : B.variants = [])
    (har : ∀ r ∈ G.rules, Sig.funArity r.head = r.args.length)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (hhid : ∀ r ∈ G.rules, ∃ j : TermMetaId, ∃ a ∈ r.args, j ∈ a.metas ∧
      ∀ b ∈ r.args, b ≠ .metaVar j) :
    ∀ V ∈ (GTheory.ofRTheory (RTheory.withGround B G hB hG)).variants,
      V.Sound (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm := by
  intro V hV
  have hV' : V ∈ G.rules.map GroundRules.ruleVariants := by
    simpa [GTheory.ofRTheory, RTheory.withGround, hv, GroundRules.variants] using hV
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hV'
  exact (GroundHeads.of_withGround B G hB hG hop hv har hrhs hhid).sound r hr

end Tamalean.Core.Refutation.Search
