module

public import Tamalean.Metatheory.Search.GroundProgress
public import Tamalean.Metatheory.Search.Completeness
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theory.Weight
import Tamalean.Metatheory.Theory.DestructorMatchSound
import Tamalean.Metatheory.Theory.Canon
import Tamalean.Metatheory.Theory.NormalizationSpecSound

/-!
# The layer with ground equations has what the progress cases read

The progress cases at the heads of ground equations (`GroundProgress.lean`,
`GroundNormalForms.lean`) read a carrier through `GroundHeads`.  The frontend's carrier for a
model with ground equations is the layer of its destructor equations `D` and its ground
equations `G` over a theory `R` (`RTheory.withDestructors R (D.addGround G _)`): free
constructors for `builtins: signing`, the Diffie–Hellman group for WireGuard.  This file proves
`GroundHeads` for every such layer once (`GroundHeads.of_addGround`), with the base's heads any
set `B` that has every symbol at which `R` is not argument-wise, from what `R` and the rules are:

* `R`'s normalizing constructor makes no application heavier (`Normalization.NoHeavier`): free
  constructors' keeps it (`NoHeavier.of_id`), Diffie–Hellman's normalizes a product to a comb of
  at most its atoms and an exponentiation of an exponentiation to one exponentiation
  (`DHGroup.top_noHeavier`);
* the destructor equations are at destructors and have variable right-hand sides;
* each ground rule's head is at the rule's arity, each right-hand side is a nullary application at
  arity zero, and each rule has a metavariable that is none of its argument patterns by itself;

all but the first decidable for a model.  The rest is the layer's own: its constructor reduces an
application of a ground rule's head exactly where the rule's argument patterns match (`destrTop`),
its tables are `R`'s, at `R`'s own symbols (`RTheory.variants_sound`), and the ground rules'
(`DestructorRules.groundVariants`), and its gates drop the rule heads and the right-hand sides'
heads (`destrOpaque`, `destrShapeSafe`).  The ground rules' heads and right-hand sides are
foreign to `R` (`DestructorRules.DisjointFrom`), so they are none of `R`'s symbols.  At a
constructor its normalizer gives `R`'s constructor of the arguments' normal forms or a constant
(`norm_addGround_func`), so it makes no term without destructors larger (`sizeOf_decode_norm`)
and keeps the names an instance of a rule's argument pattern gives (`mem_metas_decode_norm`).  A
model decides what this asks of its rules by one test (`GroundHeads.rulesB`,
`GroundHeads.of_addGroundB`).

What this gives the completeness statements: the gap on equations names, over such a layer,
only an equation at one of `B`'s heads and the cases the ground heads leave
(`equation_residual`, `EquationResidual`), as on WireGuard's carrier
(`Examples/Native/WireGuard/Completeness.lean`).  What it does not give: the progress cases hand an
equation or a sort condition at one of `B`'s heads to the base's progress cases, which are proved
for no base with heads of its own (the certificate's gaps, `CarrierGaps`).  The last precondition on the rules, a metavariable that is
none of the argument patterns by itself, is what the proof of progress needs, not what the search
needs (`GroundHeads.hidden`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-- **A table of the layer whose base has none is a ground rule head's.** -/
theorem hasRule_of_find?_ruleVariants (G : GroundRules Sig.toGTermSignature) {f : Sig.FunSym}
    {n : Nat} {V : SymbolVariants Sig.toGTermSignature}
    (h : (G.rules.map GroundRules.ruleVariants).find?
      (fun V => decide (V.sym = f) && V.arity == n) = some V) : G.hasRule f = true := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← hp.1]
  exact G.hasRule_of_mem hr

/-! ## What the normalizer does at a constructor -/

/-- At a constructor, the layer's rule is a ground one: the destructor equations are at
destructors. -/
theorem addGround_ruleFor_ctor (D : DestructorRules Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true) {f : Sig.FunSym}
    (hf : Sig.isDestructor f = false) : (D.addGround G hnd).ruleFor f = G.ruleFor f := by
  rw [DestructorRules.addGround_ruleFor]
  cases hD : D.ruleFor f with
  | none => rfl
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hD
      rw [hDd r hr] at hf
      cases hf

/-- A layer whose rules' right-hand sides are all variables has no right-hand-side head. -/
theorem isRhsHead_of_groundRules_nil (D : DestructorRules Sig.toGTermSignature)
    (hDg : D.groundRules = []) (f : Sig.FunSym) : D.isRhsHead f = false := by
  unfold DestructorRules.isRhsHead
  rw [List.any_eq_false]
  intro r hr hrf
  rcases D.rhs_cases hr with ⟨x, hx, -⟩ | hg
  · simp [hx, GRewriteRule.rhsHead?] at hrf
  · have : r ∈ D.groundRules := D.mem_groundRules.mpr ⟨hr, hg⟩
    rw [hDg] at this
    cases this

/-- **At a constructor, the layer's normalizer gives the base's constructor of its arguments'
normal forms, or, where a ground rule applies, the rule's constant.** -/
theorem norm_addGround_func (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    {f : Sig.FunSym} (hfd : Sig.isDestructor f = false) (args : List Sig.GTerm) :
    norm (destrTop R (D.addGround G hnd)) (.func f args) =
        R.top f (args.map (norm (destrTop R (D.addGround G hnd)))) ∨
      ∃ c, norm (destrTop R (D.addGround G hnd)) (.func f args) = .func c [] := by
  have hE := addGround_ruleFor_ctor D G hnd hDd hfd
  rw [norm_func]
  cases hrf : G.ruleFor f with
  | none =>
      left
      rw [destrTop_of_none R _ (hE.trans hrf)]
  | some r =>
      cases hm : dmatchList r.args (args.map (norm (destrTop R (D.addGround G hnd)))) [] with
      | none =>
          left
          rw [destrTop_of_nomatch R _ (hE.trans hrf) hm]
      | some σ =>
          right
          obtain ⟨hr, -⟩ := G.ruleFor_some hrf
          obtain ⟨c, hc, -⟩ := hrhs r hr
          refine ⟨c, ?_⟩
          rw [destrTop_of_match R _ (hE.trans hrf) hm, hc]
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

/-- **The layer's normalizer makes no term without destructors larger**, read back as a
pattern, under every instance of its metavariables: at a constructor it gives the base's
constructor of its arguments' normal forms, no heavier (`Normalization.NoHeavier`), or a constant
(`norm_addGround_func`). -/
theorem sizeOf_decode_norm (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hsz : NoHeavier R.top)
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (θ : TermMetaId → Sig.GTermPattern) :
    ∀ u : Sig.GTerm, u.constructorOnly = true →
      sizeOf ((GTermPattern.decode (norm (destrTop R (D.addGround G hnd)) u)).subst θ) ≤
        sizeOf ((GTermPattern.decode u).subst θ) := by
  have hw := TermWeight.decodeSubst (TSig := Sig.toGTermSignature) θ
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
      -- the arguments' normal forms are no heavier
      have hle := hw.func_le f (g := norm (destrTop R (D.addGround G hnd))) (h := id)
        (args := args) fun a ha => ih a ha (hargs a ha)
      rw [List.map_id] at hle
      rcases norm_addGround_func R D G hnd hDd hrhs hf args with h | ⟨c, h⟩ <;> rw [h]
      · exact Nat.le_trans (hsz _ hw f _) hle
      · have h2 := hw.two_le f args
        have hc : sizeOf ((GTermPattern.decode (GTerm.func c [])).subst θ) = 2 := hw c []
        exact hc ▸ h2

/-- **The layer's normalizer keeps the name that an instance of a constructor pattern
gives one of the pattern's metavariables**: the pattern's symbols are foreign to the base and have
no ground rule, so the normalizer keeps their applications. -/
theorem mem_metas_decode_norm (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R)
    {j m : TermMetaId} {θ : TermMetaId → Sig.GTermPattern} (hθ : θ j = .metaVar m) :
    ∀ a : Sig.GTermPattern, patConstructor R.isOpaque (fun g => ((D.addGround G hnd).ruleFor g).isSome) a = true → j ∈ a.metas →
      m ∈ (GTermPattern.decode (norm (destrTop R (D.addGround G hnd)) (a.subst θ).encode)).metas := by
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
          (norm (destrTop R (D.addGround G hnd))), Canon R.top v := by
        intro v hv
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
        exact canon_c_to_r R (D.addGround G hnd) hdR
          (canon_norm (destrTop_topCanon R (D.addGround G hnd) hcR hdR) w)
      have hkeep : norm (destrTop R (D.addGround G hnd)) ((GTermPattern.func f args).subst θ |>.encode) =
          .func f ((args.map (fun p => (p.subst θ).encode)).map
            (norm (destrTop R (D.addGround G hnd)))) := by
        rw [GTermPattern.subst_func, GTermPattern.encode_func, List.map_map, norm_func,
          destrTop_of_none R _ (by simpa using hnr)]
        exact top_opaque_id R hfo hcanon
      rw [hkeep, GTermPattern.decode_func, GTermPattern.metas_func, List.mem_flatMap]
      refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩,
        rfl⟩, ?_⟩
      exact ih a ha (hl' a ha) hja

/-- **The layer's open normal form makes no term without destructors larger**, under every
instance of its metavariables (`sizeOf_decode_norm`). -/
theorem sizeOf_normPat_subst (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R)
    (hsz : NoHeavier R.top)
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (θ : TermMetaId → Sig.GTermPattern) {t : Sig.GTermPattern} (ht : t.constructorOnly = true) :
    sizeOf ((normPat (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) t).subst θ) ≤
      sizeOf (t.subst θ) := by
  have h := sizeOf_decode_norm R D G hnd hsz hDd hrhs θ t.encode (encode_constructorOnly t ht)
  rw [GTermPattern.decode_encode] at h
  unfold normPat
  exact h

/-- **The engine's reading over the layer makes no term without destructors larger**,
under every instance of its metavariables: where it takes the open normal form, by
`sizeOf_normPat_subst`; where it keeps a head, argument by argument. -/
theorem sizeOf_normBelow_subst (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R)
    (hsz : NoHeavier R.top)
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (θ : TermMetaId → Sig.GTermPattern) :
    ∀ t : Sig.GTermPattern, t.constructorOnly = true →
      sizeOf ((normBelow (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) t).subst θ) ≤
        sizeOf (t.subst θ) := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      intro ht
      cases h : normAccepts (normPat (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR))
          (.func f args)) (.func f args)
      · rw [normBelow_of_not_accepts h]
        have hargs : ∀ a ∈ args, a.constructorOnly = true := fun a ha => by
          rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at ht
          exact ht.2 a ha
        show sizeOf ((GTermPattern.func f (args.map (normBelow _))).subst θ) ≤ _
        rw [GTermPattern.subst_func, GTermPattern.subst_func, GTerm.func.sizeOf_spec,
          GTerm.func.sizeOf_spec, List.map_map]
        have := sizeOf_map_le (l := args)
          (g := fun a => (normBelow (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) a).subst θ)
          (h := fun a => a.subst θ) fun a ha => ih a ha (hargs a ha)
        exact Nat.add_le_add_left this _
      · rw [normBelow_of_accepts h]
        exact sizeOf_normPat_subst R D G hnd hcR hdR hsz hDd hrhs θ ht
  | metaVar _ | fresh _ | const _ =>
      intro ht
      rw [normBelow_eq]
      split
      · exact sizeOf_normPat_subst R D G hnd hcR hdR hsz hDd hrhs θ ht
      · exact Nat.le_refl _

/-- **The engine's reading over the layer keeps the name that an instance of a constructor
pattern gives one of the pattern's metavariables**: where it takes the open normal form, by
`mem_metas_decode_norm`; where it keeps a head, in the argument that has the metavariable. -/
theorem mem_metas_normBelow_subst (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R)
    {j m : TermMetaId} {θ : TermMetaId → Sig.GTermPattern} (hθ : θ j = .metaVar m) :
    ∀ a : Sig.GTermPattern, patConstructor R.isOpaque (fun g => ((D.addGround G hnd).ruleFor g).isSome) a = true → j ∈ a.metas →
      m ∈ (normBelow (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) (a.subst θ)).metas := by
  intro a
  induction a using GTermPattern.inductionOn with
  | metaVar j' =>
      intro hpc hj
      have hn : m ∈ (normPat (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR))
          ((GTermPattern.metaVar j').subst θ)).metas := by
        unfold normPat
        exact mem_metas_decode_norm R D G hnd hcR hdR hθ _ hpc hj
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hj
      subst hj
      rw [normBelow_eq]
      split
      · exact hn
      · rw [GTermPattern.subst_metaVar, hθ]
        simp [belowArgs]
  | fresh _ | const _ => intro _ hj; simp at hj
  | func f args ih =>
      intro hpc hj
      cases h : normAccepts (normPat (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR))
          ((GTermPattern.func f args).subst θ)) ((GTermPattern.func f args).subst θ)
      · rw [normBelow_of_not_accepts h, GTermPattern.subst_func]
        simp only [patConstructor, Bool.and_eq_true] at hpc
        have hl' := patConstructorList_iff.mp hpc.2
        simp only [GTermPattern.metas_func, List.mem_flatMap] at hj
        obtain ⟨a, ha, hja⟩ := hj
        show m ∈ (GTermPattern.func f ((args.map (GTerm.subst θ)).map
          (normBelow _))).metas
        rw [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩, ih a ha (hl' a ha) hja⟩
      · rw [normBelow_of_accepts h]
        unfold normPat
        exact mem_metas_decode_norm R D G hnd hcR hdR hθ _ hpc hj

/-- **Every layer of a model's equations has what the progress cases read**, over a base whose
normalizing constructor makes no application heavier, with the base's heads any set `B` that has
every symbol at which the base is not argument-wise, where the destructor equations are at
destructors and have variable right-hand sides, and given that the ground rules' heads are at their
rules' arities, their right-hand sides nullary applications at arity zero, and each rule has a
metavariable that is none of its argument patterns by itself.  The base's tables are at its own
symbols (`RTheory.variants_sound`), so in `B`, and the ground rules' heads and right-hand sides
are none of its symbols (`DestructorRules.DisjointFrom`).  Its normalizer makes no pattern without
destructors larger, and keeps that metavariable's name in every instance (the argument patterns
are constructor patterns, `DestructorRules.DisjointFrom.args_constructor`). -/
theorem GroundHeads.of_addGround (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R) (hsz : NoHeavier R.top)
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true) (hDg : D.groundRules = [])
    {B : Sig.FunSym → Bool} (hB : ∀ f, R.isOpaque f = false → B f = true)
    (har : ∀ r ∈ G.rules, Sig.funArity r.head = r.args.length)
    (hrhs : ∀ r ∈ G.rules, ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0)
    (hhid : ∀ r ∈ G.rules, ∃ j : TermMetaId, ∃ a ∈ r.args, j ∈ a.metas ∧
      ∀ b ∈ r.args, b ≠ .metaVar j) :
    GroundHeads (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) G
      B := by
  set E := D.addGround G hnd with hE
  have hidem := destrTop_idem R E hcR hdR
  have htop := destrTop_topCanon R E hcR hdR
  have hmemE : ∀ r ∈ G.rules, r ∈ E.rules := fun r hr => List.mem_append_right _ hr
  have hruleE : ∀ r ∈ G.rules, E.ruleFor r.head = some r := fun r hr =>
    E.ruleFor_of_mem (hmemE r hr)
  -- the carrier's tables are the base's, at its own symbols, and the rules'
  have hvars : ∀ f n, variantsOf (GTheory.ofRTheory (RTheory.withDestructors R E hcR hdR)) f n =
      (R.variants.find? (fun V => decide (V.sym = f) && V.arity == n)).or
        ((G.rules.map GroundRules.ruleVariants).find?
          (fun V => decide (V.sym = f) && V.arity == n)) := by
    intro f n
    simp [variantsOf, GTheory.ofRTheory, RTheory.withDestructors, List.find?_append,
      DestructorRules.groundVariants, hE, DestructorRules.addGround_groundRules D G hnd hDg]
  have hbaseSym : ∀ V ∈ R.variants, R.isOpaque V.sym = false := fun V hV => by
    have := (R.variants_sound V hV).2.2.1
    simp only [SymbolVariants.inTheory, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1
  have hbaseNone : ∀ r ∈ G.rules, ∀ n,
      R.variants.find? (fun V => decide (V.sym = r.head) && V.arity == n) = none := by
    intro r hr n
    refine List.find?_eq_none.mpr fun V hV h => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ := hbaseSym V hV
    rw [h.1, hdR.head_opaque r (hmemE r hr)] at h₁
    cases h₁
  have hopB : ∀ f, B f = false → R.isOpaque f = true := fun f hf => by
    cases h : R.isOpaque f
    · rw [hB f h] at hf
      cases hf
    · rfl
  -- what a right-hand side's head is
  have hrhsHead : ∀ c, G.isRhsHead c = true →
      Sig.funArity c = 0 ∧ E.ruleFor c = none ∧ R.isOpaque c = true := by
    intro c hc
    unfold GroundRules.isRhsHead at hc
    obtain ⟨r, hr, hrc⟩ := List.any_eq_true.mp hc
    obtain ⟨c', hc', h0⟩ := hrhs r hr
    simp only [hc', GRewriteRule.rhsHead?, decide_eq_true_eq, Option.some.injEq] at hrc
    subst hrc
    rcases ground_result_cases R E hdR (hmemE r hr) (G.rhs_ground r hr) (fun _ => .const "") with
      ⟨s, hs⟩ | ⟨c'', hc'', -, hop'', hnone, -⟩
    · rw [hc'] at hs; cases hs
    · rw [hc'] at hc''
      cases hc''
      exact ⟨h0, hnone, hop''⟩
  have hshape : ∀ f, R.isOpaque f = true → E.ruleFor f = none →
      destrShapeSafe R E f = true := fun f hf hr => by
    simp [destrShapeSafe, R.gated.opaque_shape f hf, hr]
  have hctor : ∀ f, Sig.isDestructor f = false → G.hasRule f = false → E.ruleFor f = none :=
    fun f hfd hr => (addGround_ruleFor_ctor D G hnd hDd hfd).trans (G.hasRule_eq_false.mp hr)
  refine
    { argwise := fun f hfd hr hrh hfB => (destrOpaque_iff R E).mpr ⟨hopB f hfB, hctor f hfd hr, by
        rw [hE, DestructorRules.addGround_isRhsHead, isRhsHead_of_groundRules_nil D hDg, hrh]
        rfl⟩
      ruleHead := fun r hr => ⟨by
          show destrOpaque R E r.head = false
          simp [destrOpaque, hruleE r hr], har r hr,
        by rw [hvars, hbaseNone r hr, Option.none_or]; exact find?_ruleVariants G.heads_nodup hr⟩
      rhs := fun r hr => (hrhs r hr).imp fun _ h => h.1
      rhsHead := fun c hc => by
        obtain ⟨h0, hnone, hopc⟩ := hrhsHead c hc
        have hGnone : G.ruleFor c = none := by
          have := hnone
          rw [hE, DestructorRules.addGround_ruleFor, Option.or_eq_none_iff] at this
          exact this.2
        refine ⟨h0, G.hasRule_eq_false.mpr hGnone, ?_⟩
        show norm (destrTop R E) (.func c []) = .func c []
        rw [norm_func, List.map_nil, destrTop_of_none R E hnone]
        exact top_opaque_id R hopc (by simp)
      hidden := fun r hr => by
        obtain ⟨j, a, ha, hja, hbare⟩ := hhid r hr
        refine ⟨j, a, ha, hja, hbare, fun θ m hθ => ?_⟩
        have hpc := patConstructorList_iff.mp (hdR.args_constructor r (hmemE r hr)) a ha
        have hin : m ∈ (a.subst θ).metas := mem_metas_subst_of_mem θ a hja (by simp [hθ])
        -- the engine reads the instance as it is, or below a head its open normal form, which
        -- keeps `?m`
        unfold normNodeTerm
        split
        · exact hin
        · exact mem_metas_normBelow_subst R D G hnd hcR hdR hθ a hpc hja
      size := fun θ t ht => by
        unfold normNodeTerm
        split
        · exact Nat.le_refl _
        · exact sizeOf_normBelow_subst R D G hnd hcR hdR hsz hDd hrhs θ t ht
      reduces := fun r hr vs hvs hne => by
        change norm (destrTop R E) (.func r.head vs) ≠ .func r.head vs at hne
        have hmap : vs.map (norm (destrTop R E)) = vs :=
          (List.map_congr_left (g := id) hvs).trans (List.map_id _)
        rw [norm_func, hmap] at hne
        cases hm : dmatchList r.args vs [] with
        | some σ => exact ⟨DBind.toVal σ, dmatchList_sound hm σ (DBind.Extends.refl σ)⟩
        | none =>
            exfalso
            rw [destrTop_of_nomatch R E (hruleE r hr) hm] at hne
            exact hne (top_opaque_id R (hdR.head_opaque r (hmemE r hr)) fun a ha =>
              canon_c_to_r R E hdR ((isNormalized_iff_canon htop a).mp (hvs a ha)))
      sound := fun r hr => by
        intro c hc σ _
        simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · -- the rule's case: the application reduces to the right-hand side
          change norm (destrTop R E) (.func r.head (r.args.map (·.eval σ))) =
            norm (destrTop R E) (r.rhs.eval σ)
          let τ : TermValuation Sig.toGTermSignature := fun m => norm (destrTop R E) (σ m)
          have hτ : ∀ x, Canon (destrTop R E) (τ x) := fun x => canon_norm htop (σ x)
          have hcons := patConstructorList_iff.mp (hdR.args_constructor r (hmemE r hr))
          have hargs : (r.args.map (·.eval σ)).map (norm (destrTop R E)) =
              r.args.map (·.eval τ) := by
            rw [List.map_map]
            exact List.map_congr_left fun p hp => by
              simp only [Function.comp_apply]
              rw [norm_eval_normTerm_valuation hidem σ p]
              exact norm_c_constructor R E hcR hdR hτ (hcons p hp)
          obtain ⟨σ', hm, -, -⟩ := dmatchList_complete r.args τ [] fun _ _ h => by cases h
          rw [norm_func, hargs, destrTop_of_match R E (hruleE r hr) hm,
            canon_norm_eq (ground_canon R E hdR (hmemE r hr) (G.rhs_ground r hr) σ)]
          exact GRewriteRule.publicGround_eval_indep (G.rhs_ground r hr) _ _
        · -- the normal form's case: the result is the application itself
          simp [GroundRules.ruleVariants, GroundRules.bareApp, GTermPattern.eval_func]
      tables := fun f n V h => by
        rw [hvars] at h
        cases hR : R.variants.find? (fun V => decide (V.sym = f) && V.arity == n) with
        | none =>
            rw [hR, Option.none_or] at h
            exact .inl (hasRule_of_find?_ruleVariants G h)
        | some V' =>
            have hp := List.find?_some hR
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            refine .inr (hB f ?_)
            rw [← hp.1]
            exact hbaseSym V' (List.mem_of_find?_eq_some hR)
      rhsClash := fun c hc q hq => by
        obtain ⟨-, hnone, hopc⟩ := hrhsHead c hc
        have hcs := hshape c hopc hnone
        show GTermPattern.clashGated _ (destrOpaque R E) (destrShapeSafe R E) R.towerHead
            R.towerSinks (.func c []) q = true ∧
          GTermPattern.clashGated _ (destrOpaque R E) (destrShapeSafe R E) R.towerHead
            R.towerSinks q (.func c []) = true
        rcases hq with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨g, qs, rfl, hgd, hgr, hgB, hgc⟩
        · simp [GTermPattern.clashGated, hcs]
        · simp [GTermPattern.clashGated, hcs]
        · have hgs := hshape g (hopB g hgB) (hctor g hgd hgr)
          simp [GTermPattern.clashGated, hcs, hgs, hgc, Ne.symm hgc] }

/-! ## What a model decides of its rules, as one test -/

/-- **What `GroundHeads.of_addGround` asks of the rules, as one test**: each rule's head is at the
rule's arity, its right-hand side is an application of a symbol at arity zero to no argument, and
an argument pattern has a metavariable that is none of the argument patterns by itself.  Every
model decides it at once (`GroundHeads.of_addGroundB`). -/
@[expose] def GroundHeads.rulesB (G : GroundRules Sig.toGTermSignature) : Bool :=
  G.rules.all fun r =>
    decide (Sig.funArity r.head = r.args.length) &&
    (match r.rhs with
      | .func c [] => decide (Sig.funArity c = 0)
      | _ => false) &&
    r.args.any fun a => a.metas.any fun j => r.args.all fun b => !decide (b = .metaVar j)

/-- **The test says what `GroundHeads.of_addGround` asks of the rules.** -/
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

/-- **The layer of a model's equations whose ground rules pass the test (`GroundHeads.rulesB`) has
what the progress cases read**, over a base whose normalizing constructor makes no application
heavier, with the base's heads any set that has every symbol at which the base is not argument-wise
(`GroundHeads.of_addGround`). -/
theorem GroundHeads.of_addGroundB (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R) (hsz : NoHeavier R.top)
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true) (hDg : D.groundRules = [])
    {B : Sig.FunSym → Bool} (hB : ∀ f, R.isOpaque f = false → B f = true)
    (hr : GroundHeads.rulesB G = true) :
    GroundHeads (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) G B :=
  have h := GroundHeads.of_rulesB hr
  GroundHeads.of_addGround R D G hnd hcR hdR hsz hDd hDg hB h.1 h.2.1 h.2.2

/-- **Over a base argument-wise at every symbol, the layer has what the progress cases read with no
heads of the base**: its normalizing constructor keeps every application of normal forms, and makes
none heavier (`GroundHeads.of_addGroundB`), as for `builtins: signing` over free constructors. -/
theorem GroundHeads.of_addGroundB_free (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hnd : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) (hcR : R.Composable)
    (hdR : (D.addGround G hnd).DisjointFrom R) (hid : ∀ f args, R.top f args = .func f args)
    (hop : ∀ f, R.isOpaque f = true)
    (hDd : ∀ r ∈ D.rules, Sig.isDestructor r.head = true) (hDg : D.groundRules = [])
    (hr : GroundHeads.rulesB G = true) :
    GroundHeads (GTheory.ofRTheory (RTheory.withDestructors R (D.addGround G hnd) hcR hdR)) G
      fun _ => false :=
  GroundHeads.of_addGroundB R D G hnd hcR hdR (NoHeavier.of_id hid) hDd hDg
    (fun f h => by rw [hop f] at h; cases h) hr

end Tamalean.Metatheory.Refutation.Search
