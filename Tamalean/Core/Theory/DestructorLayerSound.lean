module

public import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Core.Theory.RTheorySound
public import Tamalean.Core.Theory.Canon
import Tamalean.Core.Theory.DestructorMatchSound
import Tamalean.Core.Theory.VariantsSound
public import Tamalean.Core.Theory.GroupsSound
public import Mathlib.Tactic.Set
import Tamalean.Core.ModuloE.EquationsSound

/-!
# The destructor layer: the proofs

The alien-head law, canonicity of the combination's results, and the certificate of a certified
theory combined with a model's destructor equations (`RTheory.withDestructors`).  The code they are
about is in `DestructorLayer.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-! ## Destructor rules -/

namespace DestructorRules

variable (D : DestructorRules TSig)

theorem ruleFor_some {f : TSig.FunSym} {r : GRewriteRule TSig} (h : D.ruleFor f = some r) :
    r ∈ D.rules ∧ r.head = f := by
  unfold ruleFor at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem ruleFor_of_mem_aux :
    ∀ (rs : List (GRewriteRule TSig)), rs.Pairwise (fun a b => a.head ≠ b.head) →
      ∀ {r : GRewriteRule TSig}, r ∈ rs → rs.find? (fun r' => r'.head = r.head) = some r
  | [], _, _, h => by simp at h
  | r' :: rs, hp, r, h => by
      rw [List.pairwise_cons] at hp
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp [List.find?]
      · have hne : r'.head ≠ r.head := hp.1 r h
        simp only [List.find?, decide_eq_false hne]
        exact ruleFor_of_mem_aux rs hp.2 h

theorem ruleFor_of_mem {r : GRewriteRule TSig} (h : r ∈ D.rules) : D.ruleFor r.head = some r :=
  ruleFor_of_mem_aux D.rules D.heads_nodup h

theorem mem_equations {r : GRewriteRule TSig} (h : r ∈ D.rules) :
    ((.func r.head r.args : GTermPattern TSig), r.rhs) ∈ D.equations :=
  List.mem_map_of_mem h

theorem rhs_eq {r : GRewriteRule TSig} (h : r ∈ D.rules) :
    ∃ x, r.rhs = .metaVar x ∧ ∃ p ∈ r.args, x ∈ p.metas := by
  have := D.rhs_var r h
  unfold GRewriteRule.rhsIsArgVar at this
  split at this
  · next x hx =>
      simp only [decide_eq_true_eq, GTermPattern.metasList_eq, List.mem_flatMap] at this
      exact ⟨x, hx, this⟩
  · cases this

/-- No equation of the rules mentions a fresh name: the left-hand sides by `args_freshFree`,
the right-hand sides are metavariables. -/
theorem equations_freshFree : D.equations.freshFree = true := by
  rw [equations, Equations.freshFree, List.all_eq_true]
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  obtain ⟨x, hx, -⟩ := D.rhs_eq hr
  have := D.args_freshFree r hr
  rw [GTermPattern.freshFreeList_eq] at this
  simp [hx, this, GTermPattern.freshFree]

end DestructorRules

/-! ## Symbol discipline -/

/-- A pattern over the symbols of a theory is one over the symbols of a theory that has them. -/
theorem patInTheory_mono {o₁ o₂ : TSig.FunSym → Bool} (h : ∀ f, o₁ f = false → o₂ f = false) :
    ∀ p : GTermPattern TSig, patInTheory o₁ p = true → patInTheory o₂ p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ | const _ => intro hp; simp [patInTheory] at hp
  | func f args ih =>
      intro hp
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp ⊢
      exact ⟨h f hp.1, patInTheoryList_iff.mpr fun q hq =>
        ih q hq (patInTheoryList_iff.mp hp.2 q hq)⟩

theorem patConstructorList_iff {isOpaque hasRule : TSig.FunSym → Bool} :
    ∀ {ps : List (GTermPattern TSig)},
      patConstructorList isOpaque hasRule ps = true ↔
        ∀ p ∈ ps, patConstructor isOpaque hasRule p = true
  | [] => by simp [patConstructorList]
  | p :: ps => by
      simp only [patConstructorList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => patConstructorList_iff

/-- What the combination needs from the base theory `R`. -/
structure RTheory.Composable (R : RTheory TSig) : Prop where
  topCanon : TopCanon R.top
  alien_subterm : ∀ f, R.isOpaque f = false → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
    u.IsSubterm (R.top f args) → (∀ g bs, u = .func g bs → R.isOpaque g = true) →
    ∃ a ∈ args, u.IsSubterm a
  equations_inTheory : ∀ e ∈ R.equations,
    patInTheory R.isOpaque e.1 = true ∧ patInTheory R.isOpaque e.2 = true

/-- **The alien-head law, generically.**  `Composable.alien_subterm` already says that a
symbol *of the theory* never manufactures foreign structure; `NormOpaqueOccurs` is that
statement specialized to the whole result being foreign-headed.  No theory needs its own
proof. -/
theorem RTheory.Composable.opaque_occurs {R : RTheory TSig} (hc : R.Composable) :
    NormOpaqueOccurs (norm R.top) (fun f => !R.isOpaque f) := by
  intro f args hf g bs h hg
  have hf' : R.isOpaque f = false := by simpa using hf
  have hg' : R.isOpaque g = true := by simpa using hg
  rw [norm_func] at h
  obtain ⟨c, hcm, hsub⟩ := hc.alien_subterm f hf' _ (.func g bs) (by rw [h]; exact .refl _)
    (fun _ _ heq => by cases heq; exact hg')
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
  exact ⟨a, ha, hsub⟩

/-- The destructor rules are foreign to `R`: heads opaque, argument patterns built from
constructors (opaque symbols without rules) and atoms. -/
structure DestructorRules.DisjointFrom (D : DestructorRules TSig) (R : RTheory TSig) : Prop where
  head_opaque : ∀ r ∈ D.rules, R.isOpaque r.head = true
  args_constructor : ∀ r ∈ D.rules,
    patConstructorList R.isOpaque (fun g => (D.ruleFor g).isSome) r.args = true

/-! ## The combined constructor -/

/-- A fresh atom inside an application sits inside one of its arguments (`refl` is
impossible: `~n` is not an application). -/
theorem GTerm.IsSubterm.fresh_func {n : Nat} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : (GTerm.fresh n).IsSubterm (.func f args)) :
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm a := by
  cases h with
  | func ha hsub => exact ⟨_, ha, hsub⟩

/-- **The generic law.**  Every composable rewrite theory modulo AC never invents a fresh
atom as a subterm. -/
theorem RTheory.Composable.normFreshSubterm {R : RTheory TSig} (hc : R.Composable) :
    NormFreshSubterm R.rNorm := by
  intro f args n h
  change (GTerm.fresh n).IsSubterm (norm R.top (.func f args)) at h
  show ∃ a ∈ args, (GTerm.fresh n).IsSubterm (norm R.top a)
  cases hf : R.isOpaque f with
  | true =>
      rw [R.gated.argwise f hf args] at h
      obtain ⟨c, hcm, hsub⟩ := GTerm.IsSubterm.fresh_func h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
      exact ⟨a, ha, hsub⟩
  | false =>
      rw [norm_func] at h
      obtain ⟨c, hcm, hsub⟩ :=
        hc.alien_subterm f hf _ _ h (fun _ _ heq => by cases heq)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
      exact ⟨a, ha, hsub⟩

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

theorem destrTop_of_none {f : TSig.FunSym} (h : D.ruleFor f = none) (args : List (GTerm TSig)) :
    destrTop R D f args = R.top f args := by
  simp [destrTop, h]

theorem destrTop_of_nomatch {f : TSig.FunSym} {r : GRewriteRule TSig} (h : D.ruleFor f = some r)
    {args : List (GTerm TSig)} (hm : dmatchList r.args args [] = none) :
    destrTop R D f args = R.top f args := by
  simp [destrTop, h, hm]

theorem destrTop_of_match {f : TSig.FunSym} {r : GRewriteRule TSig} (h : D.ruleFor f = some r)
    {args : List (GTerm TSig)} {σ : DBind TSig} (hm : dmatchList r.args args [] = some σ) :
    destrTop R D f args = r.rhs.eval (DBind.toVal σ) := by
  simp [destrTop, h, hm]

/-- A projection is a strict subterm of an argument. -/
theorem match_result_subterm {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    {args : List (GTerm TSig)} {σ : DBind TSig} (hm : dmatchList r.args args [] = some σ) :
    ∃ a ∈ args, (r.rhs.eval (DBind.toVal σ)).IsSubterm a := by
  obtain ⟨x, hrhs, p, hp, hx⟩ := D.rhs_eq hr
  have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
  refine ⟨p.eval (DBind.toVal σ), hargs ▸ List.mem_map_of_mem hp, ?_⟩
  rw [hrhs, GTermPattern.eval_metaVar]
  exact eval_subterm_of_mem_metas _ hx

/-- A subterm is no larger than the term. -/
theorem IsSubterm.sizeOf_le {u t : GTerm TSig} (h : u.IsSubterm t) : sizeOf u ≤ sizeOf t := by
  induction h with
  | refl => exact Nat.le_refl _
  | func hb _ ih =>
      have := List.sizeOf_lt_of_mem hb
      simp only [GTerm.func.sizeOf_spec]
      omega

/-- …hence never the whole application. -/
theorem match_result_ne {r : GRewriteRule TSig} (hr : r ∈ D.rules) {f : TSig.FunSym}
    {args : List (GTerm TSig)} {σ : DBind TSig} (hm : dmatchList r.args args [] = some σ) :
    r.rhs.eval (DBind.toVal σ) ≠ .func f args := by
  intro heq
  obtain ⟨a, ha, hsub⟩ := match_result_subterm D hr hm
  have h1 := IsSubterm.sizeOf_le hsub
  have h2 := List.sizeOf_lt_of_mem ha
  have h3 := congrArg sizeOf heq
  simp only [GTerm.func.sizeOf_spec] at h3
  omega

variable (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd

omit hc in
/-- A symbol of the theory has no destructor rule. -/
theorem ruleFor_of_inTheory {f : TSig.FunSym} (hf : R.isOpaque f = false) : D.ruleFor f = none := by
  cases h : D.ruleFor f with
  | none => rfl
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some h
      have := hd.head_opaque r hr
      rw [hf] at this; cases this

omit hc hd in
/-- On canonical (for `R`) arguments, `R.top` is the identity at opaque heads. -/
theorem top_opaque_id {f : TSig.FunSym} (hf : R.isOpaque f = true) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Canon R.top a) : R.top f args = .func f args := by
  have h := R.gated.argwise f hf args
  have hmap : args.map (norm R.top) = args :=
    (List.map_congr_left fun a ha => canon_norm_eq (hargs a ha)).trans (List.map_id _)
  rw [norm_func, hmap] at h
  exact h

omit hc hd in
/-- **Canonical for the combination ⇒ canonical for `R`.** -/
theorem canon_c_to_r : ∀ {t : GTerm TSig}, Canon (destrTop R D) t → Canon R.top t
  | .fresh _, _ => trivial
  | .const _, _ => trivial
  | .func g bs, h => by
      obtain ⟨hbs, hfix⟩ := canon_func.mp h
      have hbs' : ∀ b ∈ bs, Canon R.top b := fun b hb => canon_c_to_r (hbs b hb)
      refine canon_func.mpr ⟨hbs', ?_⟩
      cases hg : D.ruleFor g with
      | none => rw [destrTop_of_none R D hg] at hfix; exact hfix
      | some r =>
          obtain ⟨hr, rfl⟩ := D.ruleFor_some hg
          cases hm : dmatchList r.args bs [] with
          | none => rw [destrTop_of_nomatch R D hg hm] at hfix; exact hfix
          | some σ =>
              rw [destrTop_of_match R D hg hm] at hfix
              exact absurd hfix (match_result_ne D hr hm)

omit hc in
/-- **Canonical for `R`, with combination-canonical foreign subterms ⇒ canonical for the
combination.** -/
theorem canon_r_to_c : ∀ {u : GTerm TSig}, Canon R.top u →
    (∀ v, v.IsSubterm u → (∀ g bs, v = .func g bs → R.isOpaque g = true) →
      Canon (destrTop R D) v) →
    Canon (destrTop R D) u
  | .fresh _, _, _ => trivial
  | .const _, _, _ => trivial
  | .func g bs, h, halien => by
      cases hg : R.isOpaque g with
      | true => exact halien _ (.refl _) (fun _ _ heq => by cases heq; exact hg)
      | false =>
          obtain ⟨hbs, hfix⟩ := canon_func.mp h
          refine canon_func.mpr ⟨?_, ?_⟩
          · intro b hb
            exact canon_r_to_c (hbs b hb) fun v hv hal =>
              halien v (hv.trans (.func hb (.refl _))) hal
          · rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd hg)]
            exact hfix

/-- **The combination sends canonical arguments to a canonical result.** -/
theorem destrTop_topCanon : TopCanon (destrTop R D) := by
  intro f args hargs
  have hargs' : ∀ a ∈ args, Canon (destrTop R D) a := canonList_iff.mp hargs
  have hargsR : ∀ a ∈ args, Canon R.top a := fun a ha => canon_c_to_r R D (hargs' a ha)
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args args [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm]
          obtain ⟨a, ha, hsub⟩ := match_result_subterm D hr hm
          exact canon_of_subterm hsub (hargs' a ha)
      | none =>
          rw [destrTop_of_nomatch R D hf hm, top_opaque_id R (hd.head_opaque r hr) hargsR]
          refine canon_func.mpr ⟨hargs', ?_⟩
          rw [destrTop_of_nomatch R D hf hm, top_opaque_id R (hd.head_opaque r hr) hargsR]
  | none =>
      rw [destrTop_of_none R D hf]
      cases hop : R.isOpaque f with
      | true =>
          rw [top_opaque_id R hop hargsR]
          refine canon_func.mpr ⟨hargs', ?_⟩
          rw [destrTop_of_none R D hf, top_opaque_id R hop hargsR]
      | false =>
          refine canon_r_to_c R D hd (hc.topCanon f args (canonList_iff.mpr hargsR)) ?_
          intro v hv hal
          obtain ⟨a, ha, hva⟩ := hc.alien_subterm f hop args v hv hal
          exact canon_of_subterm hva (hargs' a ha)

theorem destrTop_idem (t : GTerm TSig) :
    norm (destrTop R D) (norm (destrTop R D) t) = norm (destrTop R D) t :=
  norm_idempotent_of_topCanon (destrTop_topCanon R D hc hd) t

omit hc in
/-- On a pattern over theory symbols, evaluated at combination-canonical values, the
combination normalizes exactly as `R` does. -/
theorem norm_c_eq_norm_r {τ : TermValuation TSig} (hτ : ∀ x, Canon (destrTop R D) (τ x)) :
    ∀ {p : GTermPattern TSig}, patInTheory R.isOpaque p = true →
      norm (destrTop R D) (p.eval τ) = norm R.top (p.eval τ)
  | .metaVar x, _ => by
      simp only [GTermPattern.eval_metaVar]
      rw [canon_norm_eq (hτ x), canon_norm_eq (canon_c_to_r R D (hτ x))]
  | .fresh _, h | .const _, h => by simp [patInTheory] at h
  | .func f ps, h => by
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hf, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd hf)]
      congr 1
      exact List.map_congr_left fun p hp =>
        norm_c_eq_norm_r hτ (patInTheoryList_iff.mp hps p hp)

/-- On a constructor pattern, evaluated at combination-canonical values, the combination
is the identity. -/
theorem norm_c_constructor {τ : TermValuation TSig} (hτ : ∀ x, Canon (destrTop R D) (τ x)) :
    ∀ {p : GTermPattern TSig},
      patConstructor R.isOpaque (fun g => (D.ruleFor g).isSome) p = true →
      norm (destrTop R D) (p.eval τ) = p.eval τ
  | .metaVar x, _ => by simp only [GTermPattern.eval_metaVar]; exact canon_norm_eq (hτ x)
  | .fresh _, _ | .const _, _ => rfl
  | .func f ps, h => by
      simp only [patConstructor, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hf, hrule⟩, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      have hmap : ps.map (fun p => norm (destrTop R D) (p.eval τ)) = ps.map (·.eval τ) :=
        List.map_congr_left fun p hp => norm_c_constructor hτ (patConstructorList_iff.mp hps p hp)
      rw [hmap, destrTop_of_none R D hrule]
      refine top_opaque_id R hf ?_
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := norm_c_constructor hτ (patConstructorList_iff.mp hps p hp)
      exact canon_c_to_r R D ((isNormalized_iff_canon (destrTop_topCanon R D hc hd) _).mp this)

/-! ## The certificate -/

omit hc hd in
theorem destrTop_stays_equal (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq (R.equations ++ D.equations) (.func f args) (destrTop R D f args) := by
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args args [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm]
          have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
          have hmem := D.mem_equations hr
          have := EquationalEq.equation (E := R.equations ++ D.equations)
            (List.mem_append_right _ hmem) (DBind.toVal σ)
          simpa [GTermPattern.eval_func, hargs] using this
      | none =>
          rw [destrTop_of_nomatch R D hf hm]
          exact (R.cert.stays_equal _ _).mono (List.subset_append_left _ _)
  | none =>
      rw [destrTop_of_none R D hf]
      exact (R.cert.stays_equal _ _).mono (List.subset_append_left _ _)

theorem destrTop_equations_agree (lhs rhs : GTermPattern TSig)
    (hmem : (lhs, rhs) ∈ R.equations ++ D.equations) (tv : TermValuation TSig) :
    norm (destrTop R D) (lhs.eval tv) = norm (destrTop R D) (rhs.eval tv) := by
  have hidem := destrTop_idem R D hc hd
  set τ : TermValuation TSig := fun x => norm (destrTop R D) (tv x) with hτdef
  have hτ : ∀ x, Canon (destrTop R D) (τ x) := fun x =>
    canon_norm (destrTop_topCanon R D hc hd) (tv x)
  rw [norm_eval_normTerm_valuation hidem tv lhs, norm_eval_normTerm_valuation hidem tv rhs]
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨hl, hr⟩ := hc.equations_inTheory _ h
    rw [norm_c_eq_norm_r R D hd hτ hl, norm_c_eq_norm_r R D hd hτ hr]
    exact R.cert.equations_agree lhs rhs h τ
  · obtain ⟨r, hr, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨x, hrhs, p, hp, hx⟩ := D.rhs_eq hr
    have hcons := patConstructorList_iff.mp (hd.args_constructor r hr)
    -- the left-hand side: arguments normalize to themselves, then the rule fires
    have hargs : r.args.map (fun q => norm (destrTop R D) (q.eval τ)) = r.args.map (·.eval τ) :=
      List.map_congr_left fun q hq => norm_c_constructor R D hc hd hτ (hcons q hq)
    obtain ⟨σ, hσ, hcons', hbind⟩ := dmatchList_complete r.args τ [] (fun _ _ h => by
      simp [DBind.lookup?] at h)
    simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
    rw [hargs, destrTop_of_match R D (D.ruleFor_of_mem hr) hσ, hrhs]
    simp only [GTermPattern.eval_metaVar]
    rw [DBind.toVal_of_lookup (hbind x p hp hx)]
    exact (canon_norm_eq (hτ x)).symm

theorem destrTop_cert : NormalizerCert (R.equations ++ D.equations) (destrTop R D) where
  stays_equal := destrTop_stays_equal R D
  output_normal := output_normal_of_topCanon (destrTop_topCanon R D hc hd)
  equations_agree := fun lhs rhs hmem tv => destrTop_equations_agree R D hc hd lhs rhs hmem tv

/-! ## The remaining `RTheory` obligations -/

theorem destrTop_fresh_occurs : NormFreshOccurs (norm (destrTop R D)) := by
  intro f args n h
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsC : ∀ c ∈ cs, Canon (destrTop R D) c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D (hcsC c h')
  -- reduce to a statement about `cs`
  suffices ∃ c ∈ cs, (GTerm.fresh n).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm] at h
          obtain ⟨c, hcmem, hsub⟩ := match_result_subterm D hr hm
          exact ⟨c, hcmem, h ▸ hsub⟩
      | none =>
          rw [destrTop_of_nomatch R D hf hm, top_opaque_id R (hd.head_opaque r hr) hcsR] at h
          cases h
  | none =>
      rw [destrTop_of_none R D hf] at h
      have := R.fresh_occurs f cs n (by
        rw [norm_func]
        have hmap : cs.map (norm R.top) = cs :=
          (List.map_congr_left fun c h' => canon_norm_eq (hcsR c h')).trans (List.map_id _)
        rw [hmap]; exact h)
      obtain ⟨c, hcmem, hsub⟩ := this
      exact ⟨c, hcmem, by rwa [canon_norm_eq (hcsR c hcmem)] at hsub⟩

theorem destrTop_acNormal (t : GTerm TSig) :
    norm (AC.acTop R.ac) (norm (destrTop R D) t) = norm (destrTop R D) t := by
  have hR : Canon R.top (norm (destrTop R D) t) :=
    canon_c_to_r R D (canon_norm (destrTop_topCanon R D hc hd) t)
  have := R.acNormal (norm (destrTop R D) t)
  rwa [canon_norm_eq hR] at this

theorem destrTop_gated :
    GTermPattern.GatedShape (norm (destrTop R D)) (destrOpaque R D) (destrShapeSafe R D) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    simp only [destrShapeSafe, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf
    rw [norm_func, destrTop_of_none R D hf.2]
    set cs := args.map (norm (destrTop R D)) with hcs
    have hcsR : ∀ c ∈ cs, Canon R.top c := by
      intro c hc'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
      exact canon_c_to_r R D (canon_norm (destrTop_topCanon R D hc hd) a)
    have hmap : cs.map (norm R.top) = cs :=
      (List.map_congr_left fun c h' => canon_norm_eq (hcsR c h')).trans (List.map_id _)
    have := R.gated.shape f hf.1 cs
    rw [norm_func, hmap] at this
    rw [this]
    simp [hcs]
  argwise f hf args := by
    simp only [destrOpaque, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf
    rw [norm_func, destrTop_of_none R D hf.2]
    set cs := args.map (norm (destrTop R D)) with hcs
    have hcsR : ∀ c ∈ cs, Canon R.top c := by
      intro c hc'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
      exact canon_c_to_r R D (canon_norm (destrTop_topCanon R D hc hd) a)
    exact top_opaque_id R hf.1 hcsR
  opaque_shape f hf := by
    simp only [destrOpaque, destrShapeSafe, Bool.and_eq_true] at hf ⊢
    exact ⟨R.gated.opaque_shape f hf.1, hf.2⟩

omit hc hd in
/-- Unpacking the combined gate. -/
theorem destrOpaque_iff {f : TSig.FunSym} :
    destrOpaque R D f = true ↔ R.isOpaque f = true ∧ D.ruleFor f = none := by
  simp only [destrOpaque, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- **The alien-head law for the combined carrier**: a theory or destructor symbol yields an
opaque-headed result only by exposing a subterm of an argument. -/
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
    exact canon_c_to_r R D (canon_norm (destrTop_topCanon R D hc hd) a)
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
            top_opaque_id R (hd.head_opaque r hr) hcsR] at h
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

/-- The combination's normal forms are normal forms of `R`. -/
theorem destrTop_normal (t : GTerm TSig) (ht : norm (destrTop R D) t = t) : norm R.top t = t :=
  canon_norm_eq (canon_c_to_r R D ((isNormalized_iff_canon (destrTop_topCanon R D hc hd) t).mp ht))

/-- On its own normal forms, the combination normalizes an application of a symbol of `R`'s
theory as `R` does. -/
theorem destrTop_app {f : TSig.FunSym} (hf : R.isOpaque f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, norm (destrTop R D) a = a) :
    norm (destrTop R D) (.func f args) = norm R.top (.func f args) := by
  have h₂ : args.map (norm (destrTop R D)) = args :=
    (List.map_congr_left (g := id) hargs).trans (List.map_id _)
  have h₁ : args.map (norm R.top) = args :=
    (List.map_congr_left (g := id) fun a ha => destrTop_normal R D hc hd a (hargs a ha)).trans
      (List.map_id _)
  rw [norm_func, norm_func, h₂, h₁, destrTop_of_none R D (ruleFor_of_inTheory R D hd hf)]

/-- An instance of a pattern over `R`'s symbols normalizes in the combination as it does in `R`
at the combination's normal forms of the values. -/
theorem destrTop_pat {p : GTermPattern TSig} (hp : patInTheory R.isOpaque p = true)
    (σ : TermValuation TSig) :
    norm (destrTop R D) (p.eval σ) = norm R.top (p.eval fun m => norm (destrTop R D) (σ m)) := by
  rw [norm_eval_normTerm_valuation (destrTop_idem R D hc hd) σ p]
  exact norm_c_eq_norm_r R D hd (fun x => canon_norm (destrTop_topCanon R D hc hd) (σ x)) hp

/-- **The combination keeps the tables of variants of `R`**: they mention symbols of `R` only,
which have no destructor rule, so the combination normalizes their patterns, on its own normal
forms, as `R` does (`norm_c_eq_norm_r`); so it keeps their covering law and their rewriting
law. -/
theorem destrTop_variants {V : SymbolVariants TSig} (h : V ∈ R.variants) :
    V.Cover (norm (destrTop R D)) ∧
      V.CoverIn (norm (destrTop R D)) (fun f => !destrOpaque R D f) ∧
      V.inTheory (destrOpaque R D) = true ∧ V.Rewrites (norm (destrTop R D)) := by
  obtain ⟨-, hin, hth, hrw⟩ := R.variants_sound V h
  obtain ⟨hsym, hpats⟩ := SymbolVariants.patInTheory_of_inTheory hth
  have htop := destrTop_topCanon R D hc hd
  have hmono : ∀ f, R.isOpaque f = false → destrOpaque R D f = false := fun f hf => by
    simp [destrOpaque, hf]
  have hcover : V.CoverIn (norm (destrTop R D)) (fun f => !destrOpaque R D f) := by
    refine hin.layer (by simp [hsym]) (fun f hf => by simpa using hmono f (by simpa using hf))
      (destrTop_normal R D hc hd) (fun f args hf hargs => destrTop_app R D hc hd (by simpa using hf)
        args hargs) ?_
    intro c hc' p hp σ hσ
    -- the values outside the pattern do not matter: take canonical ones there
    let τ : TermValuation TSig := fun m => if m ∈ p.metas then σ m else .const ""
    have hτ : ∀ x, Canon (destrTop R D) (τ x) := by
      intro x
      by_cases hx : x ∈ p.metas
      · simp only [τ, hx, ↓reduceIte]
        exact (isNormalized_iff_canon htop _).mp (hσ x hx)
      · simp only [τ, hx, ↓reduceIte]
        trivial
    have heval : p.eval τ = p.eval σ := GTermPattern.eval_congr p fun m hm => by simp [τ, hm]
    rw [← heval]
    exact norm_c_eq_norm_r R D hd hτ (hpats c hc' p hp)
  refine ⟨hcover.cover (SymbolVariants.normalClosed_of_topCanon htop _), hcover, ?_,
    hrw.layer hth (destrTop_idem R D hc hd) (destrTop_app R D hc hd hsym)
      fun p hp σ => destrTop_pat R D hc hd hp σ⟩
  simp only [SymbolVariants.inTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.all_eq_true]
  exact ⟨hmono _ hsym, fun c hc' p hp => patInTheory_mono hmono p (hpats c hc' p hp)⟩

/-- **The combination keeps the groups of `R`**: their law, as a faithful normalizer of more
equations (`Law.of_isNormalizingFor`), and their degree law, since their symbols are symbols of
`R`'s theory, which the combination normalizes as `R` does (`DegreeLaw.of_layer`). -/
theorem destrTop_groups {G : SymbolGroup TSig} (h : G ∈ R.groups) :
    G.Law (norm (destrTop R D)) ∧ G.DegreeLaw (norm (destrTop R D)) ∧
      G.inTheory (destrOpaque R D) = true := by
  obtain ⟨hlaw, hdeg, hth⟩ := R.groups_sound G h
  refine ⟨hlaw.of_isNormalizingFor (Normalization.isNormalizingFor R.cert)
      (Normalization.isNormalizingFor (destrTop_cert R D hc hd)) (List.subset_append_left _ _),
    hdeg.of_layer (fun t => destrTop_normal R D hc hd _ (destrTop_idem R D hc hd t))
      fun f args hf => ?_,
    SymbolGroup.inTheory_mono (fun f hf => by simp [destrOpaque, hf]) hth⟩
  rw [← destrTop_app R D hc hd (SymbolGroup.inTheory_sym hth f hf) _ fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact destrTop_idem R D hc hd b]
  rw [norm_func, norm_func, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => (destrTop_idem R D hc hd a).symm

omit hc in
/-- **The layer keeps the tower heads**: a tower head is a symbol of the theory, so it has no
destructor rule, and the combined constructor is `R`'s there. -/
theorem destrTop_towerHead (f : TSig.FunSym) (h : R.towerHead f = true) :
    destrOpaque R D f = false ∧ GTermPattern.TowerTop (destrTop R D) f := by
  obtain ⟨hop, ht⟩ := R.towerHead_sound f h
  refine ⟨by simp [destrOpaque, hop], fun a ha w e => ?_⟩
  simp only [destrTop, ruleFor_of_inTheory R D hd hop]
  exact ht a ha w e

/-- The combined constructor inherits the subterm law from `R.top`. -/
theorem destrTop_normFreshSubterm (hR : NormFreshSubterm R.rNorm) :
    NormFreshSubterm (norm (destrTop R D)) := by
  intro f args n h
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsC : ∀ c ∈ cs, Canon (destrTop R D) c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D (hcsC c h')
  suffices ∃ c ∈ cs, (GTerm.fresh n).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm] at h
          obtain ⟨c, hcmem, hsub⟩ := match_result_subterm D hr hm
          exact ⟨c, hcmem, h.trans hsub⟩
      | none =>
          rw [destrTop_of_nomatch R D hf hm,
            top_opaque_id R (hd.head_opaque r hr) hcsR] at h
          exact GTerm.IsSubterm.fresh_func h
  | none =>
      rw [destrTop_of_none R D hf] at h
      have hmap : cs.map (norm R.top) = cs :=
        (List.map_congr_left fun c h' => canon_norm_eq (hcsR c h')).trans (List.map_id _)
      obtain ⟨c, hcmem, hsub⟩ := hR f cs n (by
        change (GTerm.fresh n).IsSubterm (norm R.top (.func f cs))
        rw [norm_func, hmap]; exact h)
      refine ⟨c, hcmem, ?_⟩
      change (GTerm.fresh n).IsSubterm (norm R.top c) at hsub
      rwa [canon_norm_eq (hcsR c hcmem)] at hsub

/-- **The combined rewrite theory**: `R`'s AC part, `R`'s rules together with the destructor
equations, and the combined constructor — certified. -/
def _root_.Tamalean.Core.RTheory.withDestructors : RTheory TSig where
  ac := R.ac
  rules := R.rules ++ D.equations
  top := destrTop R D
  cert := by
    have := destrTop_cert R D hc hd
    rwa [RTheory.equations, List.append_assoc] at this
  rules_freshFree := by
    rw [Equations.freshFree_append, R.rules_freshFree, D.equations_freshFree]
    rfl
  fresh_occurs := destrTop_fresh_occurs R D hc hd
  acNormal := destrTop_acNormal R D hc hd
  subtermNormal := fun _ _ ht hsub =>
    isNormalized_of_subterm (destrTop_topCanon R D hc hd) hsub ht
  isOpaque := destrOpaque R D
  shapeSafe := destrShapeSafe R D
  gated := destrTop_gated R D hc hd
  towerHead := R.towerHead
  towerHead_sound := destrTop_towerHead R D hd
  alienHead := true
  alienHead_sound := fun _ => destrTop_opaque_occurs R D hc hd
  freshKept := true
  freshKept_sound := fun _ => destrTop_normFreshSubterm R D hc hd hc.normFreshSubterm
  variants := R.variants
  variants_sound := fun _ h => destrTop_variants R D hc hd h
  groups := R.groups
  groups_sound := fun _ h => destrTop_groups R D hc hd h

theorem withDestructors_equations :
    (RTheory.withDestructors R D hc hd).equations = R.equations ++ D.equations := by
  simp [RTheory.equations, RTheory.withDestructors, List.append_assoc]

theorem withDestructors_rNorm :
    (RTheory.withDestructors R D hc hd).rNorm = norm (destrTop R D) := rfl

end Layer

end Tamalean.Core
