module

public import Tamalean.Engine.Theory.GroundLayer
public import Tamalean.Core.Theory.DestructorLayerSound
import Tamalean.Core.Theory.DestructorAlienHead
import Tamalean.Core.Theory.FreshSubtermSound
public import Tamalean.Engine.Theory.FreshSubterm
import Tamalean.Core.ModuloE.EquationsSound
import Tamalean.Core.Theory.DestructorMatchSound
import Tamalean.Core.Theory.VariantsSound

/-!
# The ground layer: the proofs

What the ground layer needs from its base, what a ground rule returns, canonicity of the
combination's results, and the certificate of a certified theory with ground equations
(`RTheory.withGround`).  The code they are about is in `GroundLayer.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-! ## Ground rules -/

namespace GroundRules

variable (G : GroundRules TSig)

theorem ruleFor_some {f : TSig.FunSym} {r : GRewriteRule TSig} (h : G.ruleFor f = some r) :
    r ∈ G.rules ∧ r.head = f := by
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

theorem ruleFor_of_mem {r : GRewriteRule TSig} (h : r ∈ G.rules) : G.ruleFor r.head = some r :=
  ruleFor_of_mem_aux G.rules G.heads_nodup h

theorem hasRule_iff {f : TSig.FunSym} : G.hasRule f = true ↔ ∃ r, G.ruleFor f = some r := by
  unfold hasRule
  exact Option.isSome_iff_exists

theorem hasRule_eq_false {f : TSig.FunSym} : G.hasRule f = false ↔ G.ruleFor f = none := by
  unfold hasRule
  simp

theorem hasRule_of_mem {r : GRewriteRule TSig} (h : r ∈ G.rules) : G.hasRule r.head = true :=
  G.hasRule_iff.mpr ⟨r, G.ruleFor_of_mem h⟩

theorem mem_equations {r : GRewriteRule TSig} (h : r ∈ G.rules) :
    ((.func r.head r.args : GTermPattern TSig), r.rhs) ∈ G.equations :=
  List.mem_map_of_mem h

theorem isRhsHead_of_mem {r : GRewriteRule TSig} (hr : r ∈ G.rules) {c : TSig.FunSym}
    {ps : List (GTermPattern TSig)} (h : r.rhs = .func c ps) : G.isRhsHead c = true := by
  unfold isRhsHead
  exact List.any_eq_true.mpr ⟨r, hr, by simp [h, rhsHead?]⟩

/-- No equation of the rules mentions a fresh name: the left-hand sides by `args_freshFree`,
the right-hand sides are public ground terms. -/
theorem equations_freshFree : G.equations.freshFree = true := by
  rw [equations, Equations.freshFree, List.all_eq_true]
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have hg := G.rhs_ground r hr
  have := G.args_freshFree r hr
  rw [GTermPattern.freshFreeList_eq] at this
  simp only [GTermPattern.freshFree_func, this, Bool.true_and]
  revert hg
  cases r.rhs with
  | metaVar _ | const _ => intro _; rfl
  | fresh _ => simp [GRewriteRule.publicGround]
  | func f ps => cases ps <;> simp [GRewriteRule.publicGround]

end GroundRules

/-! ## Ground right-hand sides -/

/-- A public ground pattern is a quoted constant or a nullary application. -/
theorem GRewriteRule.publicGround_cases {p : GTermPattern TSig}
    (h : GRewriteRule.publicGround p = true) :
    (∃ s, p = .const s) ∨ ∃ c, p = .func c [] := by
  cases p with
  | metaVar _ | fresh _ => simp [GRewriteRule.publicGround] at h
  | const s => exact .inl ⟨s, rfl⟩
  | func c ps =>
      cases ps with
      | nil => exact .inr ⟨c, rfl⟩
      | cons _ _ => simp [GRewriteRule.publicGround] at h

/-- A public ground pattern evaluates the same under every valuation. -/
theorem GRewriteRule.publicGround_eval_indep {p : GTermPattern TSig}
    (h : GRewriteRule.publicGround p = true) (τ τ' : TermValuation TSig) :
    p.eval τ = p.eval τ' := by
  rcases GRewriteRule.publicGround_cases h with ⟨s, rfl⟩ | ⟨c, rfl⟩ <;> rfl

/-! ## Avoiding a set of heads -/

theorem patAvoidsList_iff {heads : TSig.FunSym → Bool} :
    ∀ {ps : List (GTermPattern TSig)},
      patAvoidsList heads ps = true ↔ ∀ p ∈ ps, patAvoids heads p = true
  | [] => by simp [patAvoidsList]
  | p :: ps => by
      simp only [patAvoidsList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => patAvoidsList_iff

/-- A pattern over the symbols of a theory avoids the heads that are none of them. -/
theorem patAvoids_of_patInTheory {isOpaque heads : TSig.FunSym → Bool}
    (h : ∀ f, isOpaque f = false → heads f = false) :
    ∀ p : GTermPattern TSig, patInTheory isOpaque p = true → patAvoids heads p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ | const _ => intro hp; simp [patInTheory] at hp
  | func f args ih =>
      intro hp
      simp only [patInTheory, patAvoids, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hp ⊢
      exact ⟨h f hp.1, patAvoidsList_iff.mpr fun q hq =>
        ih q hq (patInTheoryList_iff.mp hp.2 q hq)⟩

/-! ## What the layer needs from the base theory -/

/-- **What the ground layer needs from its base `B`**: `B.top` sends canonical arguments to a
canonical result, and at a symbol of `B`'s theory it never manufactures foreign structure out
of *canonical* arguments — every subterm of `B.top f args` that is an atom or `B`-opaque-headed
lies in an argument.

This is `Composable`'s `topCanon` and `alien_subterm` with a canonical-arguments hypothesis
added, and without `equations_inTheory` (the ground layer checks the weaker, decidable
`patAvoids` instead).  The hypothesis is what makes the law provable for a destructor layer,
whose unmatched heads are inert only on canonical arguments. -/
structure RTheory.AlienSubterm (B : RTheory TSig) : Prop where
  topCanon : TopCanon B.top
  alien_subterm : ∀ f, B.isOpaque f = false → ∀ (args : List (GTerm TSig)),
    (∀ a ∈ args, Canon B.top a) → ∀ (u : GTerm TSig),
    u.IsSubterm (B.top f args) → (∀ g bs, u = .func g bs → B.isOpaque g = true) →
    ∃ a ∈ args, u.IsSubterm a

/-- Every composable theory has the law (it does not even need canonical arguments). -/
theorem RTheory.Composable.toAlienSubterm {R : RTheory TSig} (hc : R.Composable) :
    R.AlienSubterm where
  topCanon := hc.topCanon
  alien_subterm f hf args _ u hu hal := hc.alien_subterm f hf args u hu hal

/-- On canonical arguments, `B.top` is the identity at a `B`-opaque head.  (The destructor
layer's `top_opaque_id`, in `RTheory`'s namespace.) -/
theorem RTheory.top_eq_of_opaque (B : RTheory TSig) {f : TSig.FunSym} (hf : B.isOpaque f = true)
    {args : List (GTerm TSig)} (hargs : ∀ a ∈ args, Canon B.top a) :
    B.top f args = .func f args := by
  have h := B.gated.argwise f hf args
  have hmap : args.map (norm B.top) = args :=
    (List.map_congr_left fun a ha => canon_norm_eq (hargs a ha)).trans (List.map_id _)
  rw [norm_func, hmap] at h
  exact h

/-- **Every folded model has the law**: a composable builtin together with the model's
destructor equations.  At a destructor head a match projects to a subterm of an argument, and
a non-match is inert on canonical arguments (so the only new subterm is the application itself,
whose destructor head is not opaque for the combination); elsewhere it is the builtin's own
`alien_subterm`. -/
theorem withDestructors_alienSubterm (R : RTheory TSig) (D : DestructorRules TSig)
    (hc : R.Composable) (hd : D.DisjointFrom R) :
    (RTheory.withDestructors R D hc hd).AlienSubterm where
  topCanon := destrTop_topCanon R D hc hd
  alien_subterm f hf args hargs u hu hal := by
    change destrOpaque R D f = false at hf
    change ∀ a ∈ args, Canon (destrTop R D) a at hargs
    change u.IsSubterm (destrTop R D f args) at hu
    change ∀ g bs, u = .func g bs → destrOpaque R D g = true at hal
    cases hfr : D.ruleFor f with
    | some r =>
        obtain ⟨hr, rfl⟩ := D.ruleFor_some hfr
        cases hm : dmatchList r.args args [] with
        | some σ =>
            rw [destrTop_of_match R D hfr hm] at hu
            obtain ⟨a, ha, hsub⟩ := match_result_subterm D hr hm
            exact ⟨a, ha, hu.trans hsub⟩
        | none =>
            have hargsR : ∀ a ∈ args, Canon R.top a := fun a ha =>
              canon_c_to_r R D (hargs a ha)
            rw [destrTop_of_nomatch R D hfr hm,
              top_opaque_id R (hd.head_opaque r hr) hargsR] at hu
            cases hu with
            | refl =>
                have hnone := ((destrOpaque_iff R D).mp (hal _ _ rfl)).2
                rw [hfr] at hnone
                cases hnone
            | func ha hsub => exact ⟨_, ha, hsub⟩
    | none =>
        have hop : R.isOpaque f = false := by simpa [destrOpaque, hfr] using hf
        rw [destrTop_of_none R D hfr] at hu
        exact hc.alien_subterm f hop args u hu fun g bs heq =>
          ((destrOpaque_iff R D).mp (hal g bs heq)).1

/-! ## Disjointness -/

/-- The ground rules are foreign to `B`, and `B`'s equations never mention them.  Every field
is decidable. -/
structure GroundRules.DisjointFrom (G : GroundRules TSig) (B : RTheory TSig) : Prop where
  head_opaque : ∀ r ∈ G.rules, B.isOpaque r.head = true
  args_constructor : ∀ r ∈ G.rules, patConstructorList B.isOpaque G.hasRule r.args = true
  rhs_constructor : ∀ r ∈ G.rules, patConstructor B.isOpaque G.hasRule r.rhs = true
  equations_avoid : ∀ e ∈ B.equations,
    patAvoids G.hasRule e.1 = true ∧ patAvoids G.hasRule e.2 = true

/-! ## The combined constructor -/

section Layer

variable (B : RTheory TSig) (G : GroundRules TSig)

theorem groundTop_of_none {f : TSig.FunSym} (h : G.ruleFor f = none) (args : List (GTerm TSig)) :
    groundTop B G f args = B.top f args := by
  simp [groundTop, h]

theorem groundTop_of_nomatch {f : TSig.FunSym} {r : GRewriteRule TSig} (h : G.ruleFor f = some r)
    {args : List (GTerm TSig)} (hm : dmatchList r.args args [] = none) :
    groundTop B G f args = B.top f args := by
  simp [groundTop, h, hm]

theorem groundTop_of_match {f : TSig.FunSym} {r : GRewriteRule TSig} (h : G.ruleFor f = some r)
    {args : List (GTerm TSig)} {σ : DBind TSig} (hm : dmatchList r.args args [] = some σ) :
    groundTop B G f args = r.rhs.eval (fun _ => .const "") := by
  simp [groundTop, h, hm]

/-- Canonical arguments stay put under `norm B.top`. -/
theorem map_norm_of_canon {cs : List (GTerm TSig)} (h : ∀ c ∈ cs, Canon B.top c) :
    cs.map (norm B.top) = cs :=
  (List.map_congr_left fun c hc => canon_norm_eq (h c hc)).trans (List.map_id _)

variable (hB : B.AlienSubterm) (hG : G.DisjointFrom B)

include hB hG

omit hB in
/-- A symbol of `B`'s theory has no ground rule. -/
theorem ruleFor_of_not_opaque {f : TSig.FunSym} (hf : B.isOpaque f = false) : G.ruleFor f = none := by
  cases h : G.ruleFor f with
  | none => rfl
  | some r =>
      obtain ⟨hr, rfl⟩ := G.ruleFor_some h
      have := hG.head_opaque r hr
      rw [hf] at this; cases this

omit hB in
/-- **What a ground rule returns**: a quoted constant, or a nullary application of a
`B`-opaque symbol that has no ground rule and is a right-hand-side head. -/
theorem ground_result_cases {r : GRewriteRule TSig} (hr : r ∈ G.rules) :
    (∃ s, r.rhs.eval (fun _ => .const "") = .const s) ∨
      ∃ c, r.rhs = .func c [] ∧ r.rhs.eval (fun _ => .const "") = .func c [] ∧
        B.isOpaque c = true ∧ G.ruleFor c = none ∧ G.isRhsHead c = true := by
  rcases GRewriteRule.publicGround_cases (G.rhs_ground r hr) with ⟨s, hs⟩ | ⟨c, hc⟩
  · exact .inl ⟨s, by rw [hs]; rfl⟩
  · have hcons := hG.rhs_constructor r hr
    rw [hc] at hcons
    simp only [patConstructor, patConstructorList, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hcons
    exact .inr ⟨c, hc, by rw [hc]; rfl, hcons.1, G.hasRule_eq_false.mp hcons.2,
      G.isRhsHead_of_mem hr hc⟩

omit hB in
/-- A ground result is never the application it replaced: its head has no ground rule. -/
theorem ground_ne {r : GRewriteRule TSig} (hr : r ∈ G.rules) (args : List (GTerm TSig)) :
    r.rhs.eval (fun _ => .const "") ≠ .func r.head args := by
  intro heq
  rcases ground_result_cases B G hG hr with ⟨s, hs⟩ | ⟨c, -, hv, -, hnone, -⟩
  · rw [hs] at heq; cases heq
  · rw [hv] at heq
    injection heq with h1 _
    rw [h1, G.ruleFor_of_mem hr] at hnone
    cases hnone

omit hB in
/-- A ground result contains no fresh atom. -/
theorem ground_no_fresh {r : GRewriteRule TSig} (hr : r ∈ G.rules) (n : Nat) :
    ¬ (GTerm.fresh n).IsSubterm (r.rhs.eval (fun _ => .const "")) := by
  intro hsub
  rcases ground_result_cases B G hG hr with ⟨s, hs⟩ | ⟨c, -, hv, -, -, -⟩
  · rw [hs] at hsub; cases hsub
  · rw [hv] at hsub
    obtain ⟨a, ha, -⟩ := GTerm.IsSubterm.fresh_func hsub
    cases ha

omit hB in
/-- **Canonical for the combination ⇒ canonical for `B`.** -/
theorem canon_g_to_b : ∀ {t : GTerm TSig}, Canon (groundTop B G) t → Canon B.top t
  | .fresh _, _ => trivial
  | .const _, _ => trivial
  | .func g bs, h => by
      obtain ⟨hbs, hfix⟩ := canon_func.mp h
      have hbs' : ∀ b ∈ bs, Canon B.top b := fun b hb => canon_g_to_b (hbs b hb)
      refine canon_func.mpr ⟨hbs', ?_⟩
      cases hg : G.ruleFor g with
      | none => rw [groundTop_of_none B G hg] at hfix; exact hfix
      | some r =>
          obtain ⟨hr, rfl⟩ := G.ruleFor_some hg
          cases hm : dmatchList r.args bs [] with
          | none => rw [groundTop_of_nomatch B G hg hm] at hfix; exact hfix
          | some σ =>
              rw [groundTop_of_match B G hg hm] at hfix
              exact absurd hfix (ground_ne B G hG hr bs)

omit hB hG in
/-- **Canonical for `B`, with combination-canonical ground-rule-headed subterms ⇒ canonical
for the combination.** -/
theorem canon_b_to_g : ∀ {u : GTerm TSig}, Canon B.top u →
    (∀ v, v.IsSubterm u → (∀ g bs, v = .func g bs → G.hasRule g = true) →
      Canon (groundTop B G) v) →
    Canon (groundTop B G) u
  | .fresh _, _, _ => trivial
  | .const _, _, _ => trivial
  | .func g bs, h, hred => by
      cases hg : G.ruleFor g with
      | some r =>
          exact hred _ (.refl _) fun _ _ heq => by
            cases heq; exact G.hasRule_iff.mpr ⟨r, hg⟩
      | none =>
          obtain ⟨hbs, hfix⟩ := canon_func.mp h
          refine canon_func.mpr ⟨?_, ?_⟩
          · intro b hb
            exact canon_b_to_g (hbs b hb) fun v hv hh =>
              hred v (hv.trans (.func hb (.refl _))) hh
          · rw [groundTop_of_none B G hg]
            exact hfix

omit hB in
/-- A ground result is canonical for the combination. -/
theorem ground_canon {r : GRewriteRule TSig} (hr : r ∈ G.rules) :
    Canon (groundTop B G) (r.rhs.eval (fun _ => .const "")) := by
  rcases ground_result_cases B G hG hr with ⟨s, hs⟩ | ⟨c, -, hv, hco, hnone, -⟩
  · rw [hs]; trivial
  · rw [hv]
    refine canon_func.mpr ⟨(fun a ha => by cases ha), ?_⟩
    rw [groundTop_of_none B G hnone]
    exact B.top_eq_of_opaque hco fun a ha => by cases ha

/-- **The combination sends canonical arguments to a canonical result.** -/
theorem groundTop_topCanon : TopCanon (groundTop B G) := by
  intro f args hargs
  have hargs' : ∀ a ∈ args, Canon (groundTop B G) a := canonList_iff.mp hargs
  have hargsB : ∀ a ∈ args, Canon B.top a := fun a ha => canon_g_to_b B G hG (hargs' a ha)
  cases hf : G.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := G.ruleFor_some hf
      cases hm : dmatchList r.args args [] with
      | some σ =>
          rw [groundTop_of_match B G hf hm]
          exact ground_canon B G hG hr
      | none =>
          have hid : groundTop B G r.head args = .func r.head args := by
            rw [groundTop_of_nomatch B G hf hm, B.top_eq_of_opaque (hG.head_opaque r hr) hargsB]
          rw [hid]
          exact canon_func.mpr ⟨hargs', hid⟩
  | none =>
      rw [groundTop_of_none B G hf]
      cases hop : B.isOpaque f with
      | true =>
          rw [B.top_eq_of_opaque hop hargsB]
          refine canon_func.mpr ⟨hargs', ?_⟩
          rw [groundTop_of_none B G hf, B.top_eq_of_opaque hop hargsB]
      | false =>
          refine canon_b_to_g B G (hB.topCanon f args (canonList_iff.mpr hargsB)) ?_
          intro v hv hh
          have hal : ∀ g bs, v = .func g bs → B.isOpaque g = true := by
            intro g bs heq
            obtain ⟨r, hr⟩ := G.hasRule_iff.mp (hh g bs heq)
            obtain ⟨hrm, rfl⟩ := G.ruleFor_some hr
            exact hG.head_opaque r hrm
          obtain ⟨a, ha, hva⟩ := hB.alien_subterm f hop args hargsB v hv hal
          exact canon_of_subterm hva (hargs' a ha)

theorem groundTop_idem (t : GTerm TSig) :
    norm (groundTop B G) (norm (groundTop B G) t) = norm (groundTop B G) t :=
  norm_idempotent_of_topCanon (groundTop_topCanon B G hB hG) t

/-- Every argument list the combination's `norm` hands to a node is canonical for `B`. -/
theorem canon_b_of_norm (args : List (GTerm TSig)) :
    ∀ c ∈ args.map (norm (groundTop B G)), Canon B.top c := by
  intro c hc'
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
  exact canon_g_to_b B G hG (canon_norm (groundTop_topCanon B G hB hG) a)

omit hB in
/-- **The key lemma.**  On a pattern avoiding the ground-rule heads, evaluated at
combination-canonical values, the combination normalizes exactly as `B` does. -/
theorem norm_g_eq_norm_b {τ : TermValuation TSig} (hτ : ∀ x, Canon (groundTop B G) (τ x)) :
    ∀ {p : GTermPattern TSig}, patAvoids G.hasRule p = true →
      norm (groundTop B G) (p.eval τ) = norm B.top (p.eval τ)
  | .metaVar x, _ => by
      simp only [GTermPattern.eval_metaVar]
      rw [canon_norm_eq (hτ x), canon_norm_eq (canon_g_to_b B G hG (hτ x))]
  | .fresh _, _ | .const _, _ => rfl
  | .func f ps, h => by
      simp only [patAvoids, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hf, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      rw [groundTop_of_none B G (G.hasRule_eq_false.mp hf)]
      congr 1
      exact List.map_congr_left fun p hp =>
        norm_g_eq_norm_b hτ (patAvoidsList_iff.mp hps p hp)

/-- On a constructor pattern, evaluated at combination-canonical values, the combination is
the identity. -/
theorem norm_g_constructor {τ : TermValuation TSig} (hτ : ∀ x, Canon (groundTop B G) (τ x)) :
    ∀ {p : GTermPattern TSig}, patConstructor B.isOpaque G.hasRule p = true →
      norm (groundTop B G) (p.eval τ) = p.eval τ
  | .metaVar x, _ => by simp only [GTermPattern.eval_metaVar]; exact canon_norm_eq (hτ x)
  | .fresh _, _ | .const _, _ => rfl
  | .func f ps, h => by
      simp only [patConstructor, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨hf, hrule⟩, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      have hmap : ps.map (fun p => norm (groundTop B G) (p.eval τ)) = ps.map (·.eval τ) :=
        List.map_congr_left fun p hp => norm_g_constructor hτ (patConstructorList_iff.mp hps p hp)
      rw [hmap, groundTop_of_none B G (G.hasRule_eq_false.mp hrule)]
      refine B.top_eq_of_opaque hf ?_
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := norm_g_constructor hτ (patConstructorList_iff.mp hps p hp)
      exact canon_g_to_b B G hG
        ((isNormalized_iff_canon (groundTop_topCanon B G hB hG) _).mp this)

omit hB in
/-- A ground right-hand side, at any valuation, normalizes to itself. -/
theorem norm_ground_rhs {r : GRewriteRule TSig} (hr : r ∈ G.rules) (τ : TermValuation TSig) :
    norm (groundTop B G) (r.rhs.eval τ) = r.rhs.eval (fun _ => .const "") := by
  rw [GRewriteRule.publicGround_eval_indep (G.rhs_ground r hr) τ (fun _ => .const "")]
  exact canon_norm_eq (ground_canon B G hG hr)

/-! ## The certificate -/

omit hB hG in
theorem groundTop_stays_equal (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq (B.equations ++ G.equations) (.func f args) (groundTop B G f args) := by
  cases hf : G.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := G.ruleFor_some hf
      cases hm : dmatchList r.args args [] with
      | some σ =>
          rw [groundTop_of_match B G hf hm]
          have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
          have := EquationalEq.equation (E := B.equations ++ G.equations)
            (List.mem_append_right _ (G.mem_equations hr)) (DBind.toVal σ)
          rw [GRewriteRule.publicGround_eval_indep (G.rhs_ground r hr) (DBind.toVal σ)
            (fun _ => .const "")] at this
          simpa [GTermPattern.eval_func, hargs] using this
      | none =>
          rw [groundTop_of_nomatch B G hf hm]
          exact (B.cert.stays_equal _ _).mono (List.subset_append_left _ _)
  | none =>
      rw [groundTop_of_none B G hf]
      exact (B.cert.stays_equal _ _).mono (List.subset_append_left _ _)

theorem groundTop_equations_agree (lhs rhs : GTermPattern TSig)
    (hmem : (lhs, rhs) ∈ B.equations ++ G.equations) (tv : TermValuation TSig) :
    norm (groundTop B G) (lhs.eval tv) = norm (groundTop B G) (rhs.eval tv) := by
  have hidem := groundTop_idem B G hB hG
  set τ : TermValuation TSig := fun x => norm (groundTop B G) (tv x) with hτdef
  have hτ : ∀ x, Canon (groundTop B G) (τ x) := fun x =>
    canon_norm (groundTop_topCanon B G hB hG) (tv x)
  rw [norm_eval_normTerm_valuation hidem tv lhs, norm_eval_normTerm_valuation hidem tv rhs]
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨hl, hr⟩ := hG.equations_avoid _ h
    rw [norm_g_eq_norm_b B G hG hτ hl, norm_g_eq_norm_b B G hG hτ hr]
    exact B.cert.equations_agree lhs rhs h τ
  · obtain ⟨r, hr, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hcons := patConstructorList_iff.mp (hG.args_constructor r hr)
    -- the left-hand side: arguments normalize to themselves, then the rule fires
    have hargs : r.args.map (fun q => norm (groundTop B G) (q.eval τ)) = r.args.map (·.eval τ) :=
      List.map_congr_left fun q hq => norm_g_constructor B G hB hG hτ (hcons q hq)
    obtain ⟨σ, hσ, -, -⟩ := dmatchList_complete r.args τ [] (fun _ _ h => by
      simp [DBind.lookup?] at h)
    simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
    rw [hargs, groundTop_of_match B G (G.ruleFor_of_mem hr) hσ, norm_ground_rhs B G hG hr]

/-- **The certificate** for the union `B.equations ++ G.equations`. -/
theorem groundTop_cert : NormalizerCert (B.equations ++ G.equations) (groundTop B G) where
  stays_equal := groundTop_stays_equal B G
  output_normal := output_normal_of_topCanon (groundTop_topCanon B G hB hG)
  equations_agree := fun lhs rhs hmem tv => groundTop_equations_agree B G hB hG lhs rhs hmem tv

/-- `B`-normalizing first changes nothing: `E_B ⊆ E_B ++ E_G`, and the combination is
faithful to the latter. -/
theorem norm_g_norm_b (t : GTerm TSig) :
    norm (groundTop B G) (norm B.top t) = norm (groundTop B G) t := by
  have hB' : EquationalEq (B.equations ++ G.equations) t (norm B.top t) :=
    (eq_norm B.cert.toSoundNormalizer t).mono (List.subset_append_left _ _)
  exact (norm_eq_of_eq (groundTop_cert B G hB hG) hB').symm

/-- `B` does nothing to a normal form of the combination. -/
theorem norm_b_norm_g (t : GTerm TSig) :
    norm B.top (norm (groundTop B G) t) = norm (groundTop B G) t :=
  canon_norm_eq (canon_g_to_b B G hG (canon_norm (groundTop_topCanon B G hB hG) t))

/-- **Conservativity at a pattern.**  On a pattern avoiding the ground-rule heads, `B`'s normal
form at the combination-normalized valuation *is* the combination's normal form.  This is what
relates a step of the base carrier (at valuation `norm (groundTop B G) ∘ tv`) to the same step of
the combined one (at `tv`). -/
theorem norm_b_eval_norm_g {p : GTermPattern TSig} (hp : patAvoids G.hasRule p = true)
    (tv : TermValuation TSig) :
    norm B.top (p.eval fun x => norm (groundTop B G) (tv x)) =
      norm (groundTop B G) (p.eval tv) := by
  rw [norm_eval_normTerm_valuation (groundTop_idem B G hB hG) tv p]
  exact (norm_g_eq_norm_b B G hG
    (fun x => canon_norm (groundTop_topCanon B G hB hG) (tv x)) hp).symm

/-! ## The remaining `RTheory` obligations -/

theorem groundTop_fresh_occurs : NormFreshOccurs (norm (groundTop B G)) := by
  intro f args n h
  rw [norm_func] at h
  set cs := args.map (norm (groundTop B G)) with hcs
  have hcsB : ∀ c ∈ cs, Canon B.top c := canon_b_of_norm B G hB hG args
  suffices ∃ c ∈ cs, (GTerm.fresh n).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hf : G.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := G.ruleFor_some hf
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [groundTop_of_match B G hf hm] at h
          exact absurd (h ▸ GTerm.IsSubterm.refl _) (ground_no_fresh B G hG hr n)
      | none =>
          rw [groundTop_of_nomatch B G hf hm, B.top_eq_of_opaque (hG.head_opaque r hr) hcsB] at h
          cases h
  | none =>
      rw [groundTop_of_none B G hf] at h
      obtain ⟨c, hcmem, hsub⟩ := B.fresh_occurs f cs n (by
        rw [norm_func, map_norm_of_canon B hcsB]; exact h)
      exact ⟨c, hcmem, by rwa [canon_norm_eq (hcsB c hcmem)] at hsub⟩

theorem groundTop_acNormal (t : GTerm TSig) :
    norm (AC.acTop B.ac) (norm (groundTop B G) t) = norm (groundTop B G) t := by
  have hB' : Canon B.top (norm (groundTop B G) t) :=
    canon_g_to_b B G hG (canon_norm (groundTop_topCanon B G hB hG) t)
  have := B.acNormal (norm (groundTop B G) t)
  rwa [canon_norm_eq hB'] at this

omit hB hG in
/-- Unpacking the combined argument-wise gate. -/
theorem groundOpaque_iff {f : TSig.FunSym} :
    groundOpaque B G f = true ↔
      B.isOpaque f = true ∧ G.ruleFor f = none ∧ G.isRhsHead f = false := by
  simp only [groundOpaque, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    G.hasRule_eq_false, and_assoc]

theorem groundTop_gated :
    GTermPattern.GatedShape (norm (groundTop B G)) (groundOpaque B G) (groundShapeSafe B G) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    simp only [groundShapeSafe, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
    rw [norm_func, groundTop_of_none B G (G.hasRule_eq_false.mp hf.2)]
    have := B.gated.shape f hf.1 (args.map (norm (groundTop B G)))
    rw [norm_func, map_norm_of_canon B (canon_b_of_norm B G hB hG args)] at this
    rw [this]
    simp
  argwise f hf args := by
    obtain ⟨hop, hnone, -⟩ := (groundOpaque_iff B G).mp hf
    rw [norm_func, groundTop_of_none B G hnone]
    exact B.top_eq_of_opaque hop (canon_b_of_norm B G hB hG args)
  opaque_shape f hf := by
    simp only [groundOpaque, groundShapeSafe, Bool.and_eq_true] at hf ⊢
    exact ⟨B.gated.opaque_shape f hf.1.1, hf.1.2⟩

/-- The combination's normal forms are normal forms of `B`. -/
theorem groundTop_normal (t : GTerm TSig) (ht : norm (groundTop B G) t = t) : norm B.top t = t :=
  canon_norm_eq
    (canon_g_to_b B G hG ((isNormalized_iff_canon (groundTop_topCanon B G hB hG) t).mp ht))

/-- On its own normal forms, the combination normalizes an application of a symbol of `B`'s
theory as `B` does. -/
theorem groundTop_app {f : TSig.FunSym} (hf : B.isOpaque f = false) (args : List (GTerm TSig))
    (hargs : ∀ a ∈ args, norm (groundTop B G) a = a) :
    norm (groundTop B G) (.func f args) = norm B.top (.func f args) := by
  have h₂ : args.map (norm (groundTop B G)) = args :=
    (List.map_congr_left (g := id) hargs).trans (List.map_id _)
  have h₁ : args.map (norm B.top) = args :=
    (List.map_congr_left (g := id) fun a ha => groundTop_normal B G hB hG a (hargs a ha)).trans
      (List.map_id _)
  rw [norm_func, norm_func, h₂, h₁, groundTop_of_none B G (ruleFor_of_not_opaque B G hG hf)]

/-- An instance of a pattern over `B`'s symbols normalizes in the combination as it does in `B`
at the combination's normal forms of the values. -/
theorem groundTop_pat {p : GTermPattern TSig} (hp : patInTheory B.isOpaque p = true)
    (σ : TermValuation TSig) :
    norm (groundTop B G) (p.eval σ) = norm B.top (p.eval fun m => norm (groundTop B G) (σ m)) := by
  rw [norm_eval_normTerm_valuation (groundTop_idem B G hB hG) σ p]
  exact norm_g_eq_norm_b B G hG (fun x => canon_norm (groundTop_topCanon B G hB hG) (σ x))
    (patAvoids_of_patInTheory (fun f hf => G.hasRule_eq_false.mpr (ruleFor_of_not_opaque B G hG hf))
      p hp)

/-- **The combination keeps the tables of variants of `B`**: they mention symbols of `B` only,
which have no ground rule, so the combination normalizes their patterns, on its own normal forms,
as `B` does (`norm_g_eq_norm_b`); so it keeps their covering law and their rewriting law. -/
theorem groundTop_variants {V : SymbolVariants TSig} (h : V ∈ B.variants) :
    V.Cover (norm (groundTop B G)) ∧
      V.CoverIn (norm (groundTop B G)) (fun f => !groundOpaque B G f) ∧
      V.inTheory (groundOpaque B G) = true ∧ V.Rewrites (norm (groundTop B G)) := by
  obtain ⟨-, hin, hth, hrw⟩ := B.variants_sound V h
  obtain ⟨hsym, hpats⟩ := SymbolVariants.patInTheory_of_inTheory hth
  have htop := groundTop_topCanon B G hB hG
  have hmono : ∀ f, B.isOpaque f = false → groundOpaque B G f = false := fun f hf => by
    simp [groundOpaque, hf]
  have hrule : ∀ f, B.isOpaque f = false → G.hasRule f = false := fun f hf =>
    G.hasRule_eq_false.mpr (ruleFor_of_not_opaque B G hG hf)
  have hcover : V.CoverIn (norm (groundTop B G)) (fun f => !groundOpaque B G f) := by
    refine hin.layer (by simp [hsym]) (fun f hf => by simpa using hmono f (by simpa using hf))
      (groundTop_normal B G hB hG) (fun f args hf hargs => groundTop_app B G hB hG
        (by simpa using hf) args hargs) ?_
    intro c hc' p hp σ hσ
    -- the values outside the pattern do not matter: take canonical ones there
    let τ : TermValuation TSig := fun m => if m ∈ p.metas then σ m else .const ""
    have hτ : ∀ x, Canon (groundTop B G) (τ x) := by
      intro x
      by_cases hx : x ∈ p.metas
      · simp only [τ, hx, ↓reduceIte]
        exact (isNormalized_iff_canon htop _).mp (hσ x hx)
      · simp only [τ, hx, ↓reduceIte]
        trivial
    have heval : p.eval τ = p.eval σ := GTermPattern.eval_congr p fun m hm => by simp [τ, hm]
    rw [← heval]
    exact norm_g_eq_norm_b B G hG hτ (patAvoids_of_patInTheory hrule p (hpats c hc' p hp))
  refine ⟨hcover.cover (SymbolVariants.normalClosed_of_topCanon htop _), hcover, ?_,
    hrw.layer hth (groundTop_idem B G hB hG) (groundTop_app B G hB hG hsym)
      fun p hp σ => groundTop_pat B G hB hG hp σ⟩
  simp only [SymbolVariants.inTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.all_eq_true]
  exact ⟨hmono _ hsym, fun c hc' p hp => patInTheory_mono hmono p (hpats c hc' p hp)⟩

/-- **The law of a rule head's table** (`GroundRules.ruleVariants`), for every ground layer: at
arguments in normal form the rule matches, and the application normalizes to the right-hand side;
or it does not, and the application is its own normal form, since its head is `B`-opaque. -/
theorem groundTop_ruleVariants {r : GRewriteRule TSig} (hr : r ∈ G.rules) :
    (GroundRules.ruleVariants r).Cover (norm (groundTop B G)) := by
  intro args hlen hargs
  have hidem := groundTop_idem B G hB hG
  have hmap : args.map (norm (groundTop B G)) = args :=
    (List.map_congr_left (g := id) hargs).trans (List.map_id _)
  have happ : norm (groundTop B G) (.func r.head args) = groundTop B G r.head args := by
    rw [norm_func, hmap]
  have hrule := G.ruleFor_of_mem hr
  cases hm : dmatchList r.args args [] with
  | some σ =>
      -- the rule's case, at the normal forms of the values the match gives
      have hσ := dmatchList_sound hm σ (DBind.Extends.refl σ)
      refine ⟨_, List.mem_cons_self .., fun m => norm (groundTop B G) (DBind.toVal σ m),
        fun m _ => hidem _, ?_, by simp, by simp, ?_⟩
      · change r.args.map (fun p => norm (groundTop B G)
          (p.eval fun m => norm (groundTop B G) (DBind.toVal σ m))) = args
        rw [← hmap, ← hσ, List.map_map]
        exact List.map_congr_left fun p _ =>
          (norm_eval_normTerm_valuation hidem (DBind.toVal σ) p).symm
      · show norm (groundTop B G) (.func r.head args) = norm (groundTop B G) (r.rhs.eval _)
        rw [happ, groundTop_of_match B G hrule hm, norm_ground_rhs B G hG hr]
  | none =>
      -- the normal form: the arguments are the values of `?0`, …
      have hlen' : args.length = r.args.length := hlen
      have hlist : (List.range r.args.length).map (fun i => args.getD i (.const "")) = args :=
        List.ext_getElem (by simp [hlen']) fun i h₁ h₂ => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
      have hbare : (GroundRules.bareApp r.head r.args.length).eval
          (fun m => args.getD m.val (.const "")) = .func r.head args := by
        simp only [GroundRules.bareApp, GTermPattern.eval_func, List.map_map, Function.comp_def,
          GTermPattern.eval_metaVar]
        rw [hlist]
      have hnormal : norm (groundTop B G) (.func r.head args) = .func r.head args := by
        rw [happ, groundTop_of_nomatch B G hrule hm]
        exact B.top_eq_of_opaque (hG.head_opaque r hr) fun a ha => canon_g_to_b B G hG
          ((isNormalized_iff_canon (groundTop_topCanon B G hB hG) a).mp (hargs a ha))
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        fun m => args.getD m.val (.const ""), fun m _ => ?_, ?_, by simp, ?_, ?_⟩
      · change norm (groundTop B G) (args.getD m.val (.const "")) = args.getD m.val (.const "")
        rw [List.getD_eq_getElem?_getD]
        cases h : args[m.val]? with
        | some a => exact hargs a (List.mem_of_getElem? h)
        | none => simp
      · change ((List.range r.args.length).map fun i => GTermPattern.metaVar ⟨i⟩).map
          (fun p => norm (groundTop B G) (p.eval fun m => args.getD m.val (.const ""))) = args
        rw [List.map_map]
        conv_rhs => rw [← hmap, ← hlist, List.map_map]
        rfl
      · simp only [List.mem_singleton, forall_eq]
        rw [hbare, hnormal]
      · change _ = norm (groundTop B G) ((GroundRules.bareApp r.head r.args.length).eval
          fun m => args.getD m.val (.const ""))
        rw [hbare]
        rfl

/-- **The rewriting law of a rule head's table**: its one case that does not keep the application
is the rule's own.  Its argument patterns are constructor patterns (`DisjointFrom.args_constructor`),
so at any values their normal forms are their instances at the values' normal forms
(`norm_g_constructor`), which the rule matches (`dmatchList_complete`): the application reduces to
the right-hand side, which is not it (`ground_ne`). -/
theorem groundTop_ruleVariants_rewrites {r : GRewriteRule TSig} (hr : r ∈ G.rules) :
    (GroundRules.ruleVariants r).Rewrites (norm (groundTop B G)) := by
  intro c hc hk σ _
  simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- the rule's case: the application reduces
    have htop := groundTop_topCanon B G hB hG
    let τ : TermValuation TSig := fun m => norm (groundTop B G) (σ m)
    have hτ : ∀ x, Canon (groundTop B G) (τ x) := fun x => canon_norm htop (σ x)
    have hcons := patConstructorList_iff.mp (hG.args_constructor r hr)
    have hargs : r.args.map (fun p => norm (groundTop B G) (p.eval σ)) = r.args.map (·.eval τ) :=
      List.map_congr_left fun p hp => by
        rw [norm_eval_normTerm_valuation (groundTop_idem B G hB hG) σ p]
        exact norm_g_constructor B G hB hG hτ (hcons p hp)
    have hnorm : (r.args.map (·.eval τ)).map (norm (groundTop B G)) = r.args.map (·.eval τ) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => norm_g_constructor B G hB hG hτ (hcons p hp)
    obtain ⟨σ', hm, -, -⟩ := dmatchList_complete r.args τ [] fun _ _ h => by cases h
    show norm (groundTop B G) (.func r.head (r.args.map fun p => norm (groundTop B G) (p.eval σ)))
      ≠ .func r.head (r.args.map fun p => norm (groundTop B G) (p.eval σ))
    rw [hargs, norm_func, hnorm, groundTop_of_match B G (G.ruleFor_of_mem hr) hm,
      GRewriteRule.publicGround_eval_indep (G.rhs_ground r hr) _ (fun _ => .const "")]
    exact ground_ne B G hG hr _
  · -- the application to `?0`, …, a normal form, keeps the application
    simp [Variant.keepsApplication, GroundRules.bareApp, GroundRules.ruleVariants] at hk

/-- **The combination keeps the groups of `B`**: their law, as a faithful normalizer of more
equations (`Law.of_isNormalizingFor`), and their degree law, since their symbols are symbols of
`B`'s theory, which the combination normalizes as `B` does (`DegreeLaw.of_layer`). -/
theorem groundTop_groups {A : SymbolGroup TSig} (h : A ∈ B.groups) :
    A.Law (norm (groundTop B G)) ∧ A.DegreeLaw (norm (groundTop B G)) ∧
      A.inTheory (groundOpaque B G) = true := by
  obtain ⟨hlaw, hdeg, hth⟩ := B.groups_sound A h
  refine ⟨hlaw.of_isNormalizingFor (Normalization.isNormalizingFor B.cert)
      (Normalization.isNormalizingFor (groundTop_cert B G hB hG)) (List.subset_append_left _ _),
    hdeg.of_layer (fun t => groundTop_normal B G hB hG _ (groundTop_idem B G hB hG t))
      fun f args hf => ?_,
    SymbolGroup.inTheory_mono (fun f hf => by simp [groundOpaque, hf]) hth⟩
  rw [← groundTop_app B G hB hG (SymbolGroup.inTheory_sym hth f hf) _ fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact groundTop_idem B G hB hG b]
  rw [norm_func, norm_func, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => (groundTop_idem B G hB hG a).symm

omit hB in
/-- **The layer keeps the tower heads**: a tower head is a symbol of `B`'s theory, so it has no
ground rule, and the combined constructor is `B`'s there. -/
theorem groundTop_towerHead (f : TSig.FunSym) (h : B.towerHead f = true) :
    groundOpaque B G f = false ∧ GTermPattern.TowerTop (groundTop B G) f := by
  obtain ⟨hop, ht⟩ := B.towerHead_sound f h
  refine ⟨by simp [groundOpaque, hop], fun a ha w e => ?_⟩
  simp only [groundTop, ruleFor_of_not_opaque B G hG hop]
  exact ht a ha w e

/-- **The layer keeps the torsion-freeness of a group** whose operation and unit have no ground
rule, as the destructor layer does (`destrTop_torsionFree`): a normal form of the layer is
canonical for `B` (`canon_g_to_b`), and on the group's symbols the layer normalizes as `B`
does. -/
theorem groundTop_torsionFree {A : SymbolGroup TSig} (h : A.TorsionFree (norm B.top))
    (hop : G.ruleFor A.op = none) (hunit : G.ruleFor A.unit = none) :
    A.TorsionFree (norm (groundTop B G)) := by
  intro n a ha
  have hx : norm B.top (norm (groundTop B G) a) = norm (groundTop B G) a :=
    canon_norm_eq (canon_g_to_b B G hG (canon_norm (groundTop_topCanon B G hB hG) a))
  have hu : norm (groundTop B G) A.unitT = norm B.top A.unitT := by
    simp only [SymbolGroup.unitT, norm_func, List.map_nil, groundTop_of_none B G hunit]
  have hpow : ∀ k, norm (groundTop B G) (A.powT a k) =
      norm B.top (A.powT (norm (groundTop B G) a) k) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, norm_func, List.map_cons, List.map_nil,
          groundTop_of_none B G hop, ih, hx]
  rw [hpow, hu] at ha
  have := h n _ ha
  rw [hx] at this
  rw [this, hu]

/-- **The combined rewrite theory**: `B`'s AC part, `B`'s rules together with the ground
equations, and the combined constructor — certified. -/
def _root_.Tamalean.Core.RTheory.withGround : RTheory TSig where
  ac := B.ac
  rules := B.rules ++ G.equations
  top := groundTop B G
  cert := by
    have := groundTop_cert B G hB hG
    rwa [RTheory.equations, List.append_assoc] at this
  rules_freshFree := by
    rw [Equations.freshFree_append, B.rules_freshFree, G.equations_freshFree]
    rfl
  fresh_occurs := groundTop_fresh_occurs B G hB hG
  acNormal := groundTop_acNormal B G hB hG
  subtermNormal := fun _ _ ht hsub =>
    isNormalized_of_subterm (groundTop_topCanon B G hB hG) hsub ht
  isOpaque := groundOpaque B G
  shapeSafe := groundShapeSafe B G
  gated := groundTop_gated B G hB hG
  towerHead := B.towerHead
  towerHead_sound := groundTop_towerHead B G hG
  variants := B.variants
  variants_sound := fun _ h => groundTop_variants B G hB hG h
  topVariants := G.variants
  topVariants_sound := fun _ h => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨groundTop_ruleVariants B G hB hG hr, groundTop_ruleVariants_rewrites B G hB hG hr⟩
  groups := B.groups
  groups_sound := fun _ h => groundTop_groups B G hB hG h
  torsionFree A := B.torsionFree A && (G.ruleFor A.op).isNone && (G.ruleFor A.unit).isNone
  torsionFree_sound A hA h := by
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact groundTop_torsionFree B G hB hG (B.torsionFree_sound A hA h.1.1) h.1.2 h.2

theorem withGround_equations :
    (RTheory.withGround B G hB hG).equations = B.equations ++ G.equations := by
  simp [RTheory.equations, RTheory.withGround, List.append_assoc]

theorem withGround_rNorm : (RTheory.withGround B G hB hG).rNorm = norm (groundTop B G) := rfl

/-- **Faithfulness**, in the form everything downstream consumes: equal normal forms is
equality modulo `B`'s equations together with the ground ones. -/
theorem withGround_isNormalizingFor :
    IsNormalizingFor (B.equations ++ G.equations) (RTheory.withGround B G hB hG).rNorm :=
  isNormalizingFor (groundTop_cert B G hB hG)

/-! ## Downstream laws -/

/-- **The alien-head law** at the combined gate.  A ground result is a right-hand-side head
(excluded from the gate) or a constant, an unmatched ground-rule head is inert, and at every
other non-gated head `B`'s alien law applies. -/
theorem groundTop_opaque_occurs :
    NormOpaqueOccurs (norm (groundTop B G)) (fun f => !groundOpaque B G f) := by
  intro f args hf g bs h hg
  have hgd : groundOpaque B G g = true := by simpa using hg
  obtain ⟨hgo, hgnone, hgrhs⟩ := (groundOpaque_iff B G).mp hgd
  rw [norm_func] at h
  set cs := args.map (norm (groundTop B G)) with hcs
  have hcsB : ∀ c ∈ cs, Canon B.top c := canon_b_of_norm B G hB hG args
  suffices hsuf : ∃ c ∈ cs, (GTerm.func g bs).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := hsuf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hfr : G.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := G.ruleFor_some hfr
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [groundTop_of_match B G hfr hm] at h
          rcases ground_result_cases B G hG hr with ⟨s, hs⟩ | ⟨c, -, hv, -, -, hcr⟩
          · rw [hs] at h; cases h
          · rw [hv] at h
            injection h with h1 _
            subst h1
            rw [hcr] at hgrhs
            cases hgrhs
      | none =>
          rw [groundTop_of_nomatch B G hfr hm,
            B.top_eq_of_opaque (hG.head_opaque r hr) hcsB] at h
          injection h with h1 _
          subst h1
          rw [hfr] at hgnone
          cases hgnone
  | none =>
      rw [groundTop_of_none B G hfr] at h
      cases hop : B.isOpaque f with
      | true =>
          rw [B.top_eq_of_opaque hop hcsB] at h
          injection h with h1 _
          subst h1
          simp [hgd] at hf
      | false =>
          exact hB.alien_subterm f hop cs hcsB (.func g bs) (by rw [h]; exact .refl _)
            fun g' bs' heq => by cases heq; exact hgo

/-- `hargwise` for the combined carrier: direct from the layer's certified gate. -/
theorem groundTop_argwise (g : TSig.FunSym) (hg : (!groundOpaque B G g) = false)
    (args : List (GTerm TSig)) :
    norm (groundTop B G) (.func g args) = .func g (args.map (norm (groundTop B G))) :=
  (groundTop_gated B G hB hG).argwise g (by simpa using hg) args

/-- **Normalization never invents a fresh atom as a subterm**, through the ground layer.  A
ground result has no atom but a constant; everything else is `B`'s alien law (a fresh atom is
alien to every theory). -/
theorem groundTop_normFreshSubterm : NormFreshSubterm (norm (groundTop B G)) := by
  intro f args n h
  rw [norm_func] at h
  set cs := args.map (norm (groundTop B G)) with hcs
  have hcsB : ∀ c ∈ cs, Canon B.top c := canon_b_of_norm B G hB hG args
  suffices ∃ c ∈ cs, (GTerm.fresh n).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hfr : G.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := G.ruleFor_some hfr
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [groundTop_of_match B G hfr hm] at h
          exact absurd h (ground_no_fresh B G hG hr n)
      | none =>
          rw [groundTop_of_nomatch B G hfr hm,
            B.top_eq_of_opaque (hG.head_opaque r hr) hcsB] at h
          exact GTerm.IsSubterm.fresh_func h
  | none =>
      rw [groundTop_of_none B G hfr] at h
      cases hop : B.isOpaque f with
      | true =>
          rw [B.top_eq_of_opaque hop hcsB] at h
          exact GTerm.IsSubterm.fresh_func h
      | false =>
          exact hB.alien_subterm f hop cs hcsB _ h fun _ _ heq => by cases heq

theorem withGround_opaque_occurs :
    NormOpaqueOccurs (RTheory.withGround B G hB hG).rNorm
      (fun f => !(RTheory.withGround B G hB hG).isOpaque f) :=
  groundTop_opaque_occurs B G hB hG

end Layer

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature}

theorem withGround_theory_opaque_occurs
    (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hB : B.AlienSubterm) (hG : G.DisjointFrom B) :
    NormOpaqueOccurs (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm
      (fun f => !groundOpaque B G f) :=
  groundTop_opaque_occurs B G hB hG

theorem withGround_theory_argwise
    (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (g : Sig.FunSym) (hg : (!groundOpaque B G g) = false) (args : List Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm (.func g args) =
      .func g (args.map (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm) :=
  groundTop_argwise B G hB hG g hg args

theorem withGround_theory_normFreshSubterm
    (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hB : B.AlienSubterm) (hG : G.DisjointFrom B) :
    NormFreshSubterm (GTheory.ofRTheory (RTheory.withGround B G hB hG)).normTerm :=
  groundTop_normFreshSubterm B G hB hG

/-- The carrier represents precisely the equation closure of `B`'s equations together with
the ground ones. -/
theorem withGround_theory_termEq_iff
    (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hB : B.AlienSubterm) (hG : G.DisjointFrom B) (s t : Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).TermEq s t ↔
      EquationalEq (B.equations ++ G.equations) s t := by
  rw [GTheory.ofRTheory_termEq_iff, withGround_equations]

end Tamalean.Core
