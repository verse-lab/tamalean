import TamaleanCore.DestructorLayer
import TamaleanCore.DestructorAlienHead
import TamaleanCore.FreshSubterm

/-!
# The ground layer: equations whose right-hand side is a public constant

Tamarin accepts a subterm-convergent equation whose right-hand side is **ground**, the
canonical example being signature verification

    verify(sign(m, k), pk(k)) = true.

It treats such an equation as an equation *only*: the symbols stay attacker constructors
(`c_verify`, `c_true`) and, in trace mode, a ground public right-hand side produces **no**
deconstruction rule (`IntruderRules.hs`, the `frees rhs /= []` guard of `destructionRules`).
The destructor layer (`DestructorLayer.lean`) cannot host such a rule: its spine lemma
`match_result_subterm` says a rule's result is a subterm of an argument, which is false for
`true`.

This module adds the equations as a **new top layer** over any certified rewrite theory `B`
(in practice a builtin together with the model's destructors, `RTheory.withDestructors`), and
certifies the union `B.equations ++ G.equations` with a single `NormalizerCert`, generically
in `B`.  The combined constructor `groundTop B G` is bottom-up like every other: at a head
with a ground rule whose argument patterns match the (already canonical) arguments it returns
the ground right-hand side; everywhere else it is `B.top`.

What the layer needs from `B` is `RTheory.AlienSubterm`: `TopCanon B.top`, and the alien-head
law **for canonical arguments** — at a symbol of `B`'s theory, a subterm of `B.top f args` that
is an atom or opaque-headed lies in an argument.  Every `Composable` theory has it
(`Composable.toAlienSubterm`), and so does every `withDestructors` carrier
(`withDestructors_alienSubterm`); the canonical-arguments hypothesis is what makes the
destructor case provable (an unmatched destructor head is inert only on canonical arguments).

What the layer needs from the rules is `GroundRules.DisjointFrom G B`, all of it decidable:

* the heads are `B`-opaque (`B` never rewrites at them);
* argument patterns and right-hand sides are built from `B`-opaque symbols without a ground
  rule, and atoms (constructor patterns);
* `B`'s equations never mention a ground-rule head and contain no concrete application
  (`patAvoids`), so `B`'s own equalities are computed identically by the combination
  (`norm_g_eq_norm_b`).

The proof's spine is the destructor layer's, with one change of invariant: a term is canonical
for the combination iff it is canonical for `B` and has no ground redex
(`canon_g_to_b`, `canon_b_to_g`).  A ground result is itself canonical (its head is a
`B`-opaque symbol without a rule, applied to nothing), and `B.top` never creates a redex
because ground-rule heads are `B`-opaque and hence alien to `B`'s theory.

Gates.  The argument-wise gate `groundOpaque` is `B`'s minus the ground-rule heads **and minus
the right-hand-side heads**: `verify(sign(m,k),pk(k))` normalizes to `true`, which lies in no
argument, so `true` must count as "in the theory" for the alien-head law
(`withGround_opaque_occurs`).  The shape gate `groundShapeSafe` drops only the ground-rule
heads: a right-hand-side head keeps its head and arity, so the clash test stays sharp at it.
-/

namespace TamaleanCore

open Normalization

variable {TSig : GTermSignature}

/-! ## Ground rules -/

/-- A set of ground rules: right-hand sides are public ground terms (a quoted constant or a
nullary application), and at most one rule per head. -/
structure GroundRules (TSig : GTermSignature) where
  rules : List (GRewriteRule TSig)
  rhs_ground : ∀ r ∈ rules, GRewriteRule.publicGround r.rhs = true
  heads_nodup : rules.Pairwise (fun a b => a.head ≠ b.head)

namespace GroundRules

/-- The head of a pattern, if it is an application. -/
def rhsHead? : GTermPattern TSig → Option TSig.FunSym
  | .func c _ => some c
  | _ => none

variable (G : GroundRules TSig)

/-- The rule for head `f`, if any. -/
def ruleFor (f : TSig.FunSym) : Option (GRewriteRule TSig) :=
  G.rules.find? (fun r => r.head = f)

/-- `f` is the head of a ground rule. -/
def hasRule (f : TSig.FunSym) : Bool := (G.ruleFor f).isSome

/-- `f` is the head of some rule's (ground) right-hand side. -/
def isRhsHead (f : TSig.FunSym) : Bool :=
  G.rules.any fun r => decide (rhsHead? r.rhs = some f)

/-- The rules read as equations. -/
def equations : Equations TSig :=
  G.rules.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)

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

end GroundRules

/-! ## Ground right-hand sides -/

/-- A public ground pattern is a quoted constant or a nullary application. -/
theorem GRewriteRule.publicGround_cases {p : GTermPattern TSig}
    (h : GRewriteRule.publicGround p = true) :
    (∃ s, p = .concrete (.const s)) ∨ ∃ c, p = .func c [] := by
  cases p with
  | metaVar _ => simp [GRewriteRule.publicGround] at h
  | concrete t =>
      cases t with
      | const s => exact .inl ⟨s, rfl⟩
      | fresh _ => simp [GRewriteRule.publicGround] at h
      | func _ _ => simp [GRewriteRule.publicGround] at h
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

mutual

/-- No application in the pattern is headed by one of `heads`, and concrete subterms are
atoms. -/
def patAvoids (heads : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete (.const _) => true
  | .concrete (.fresh _) => true
  | .concrete (.func _ _) => false
  | .func f ps => !heads f && patAvoidsList heads ps

def patAvoidsList (heads : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patAvoids heads p && patAvoidsList heads ps

end

theorem patAvoidsList_iff {heads : TSig.FunSym → Bool} :
    ∀ {ps : List (GTermPattern TSig)},
      patAvoidsList heads ps = true ↔ ∀ p ∈ ps, patAvoids heads p = true
  | [] => by simp [patAvoidsList]
  | p :: ps => by
      simp only [patAvoidsList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => patAvoidsList_iff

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
layer's `top_opaque_id`, without its layer hypotheses.) -/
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
              canon_c_to_r R D hc hd (hargs a ha)
            rw [destrTop_of_nomatch R D hfr hm,
              top_opaque_id R D hc hd (hd.head_opaque r hr) hargsR] at hu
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

/-- At a head with a ground rule whose arguments match, the ground right-hand side; otherwise
`B.top`. -/
def groundTop (B : RTheory TSig) (G : GroundRules TSig) : NormConstructor TSig :=
  fun f args =>
    match G.ruleFor f with
    | some r =>
        match dmatchList r.args args [] with
        | some _ => r.rhs.eval (fun _ => .const "")
        | none => B.top f args
    | none => B.top f args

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
  | .concrete (.const _), _ => rfl
  | .concrete (.fresh _), _ => rfl
  | .concrete (.func _ _), h => by simp [patAvoids] at h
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
  | .concrete (.const _), _ => rfl
  | .concrete (.fresh _), _ => rfl
  | .concrete (.func _ _), h => by simp [patConstructor] at h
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
/-- The combined argument-wise gate: `B`'s, minus the ground-rule heads and minus the
right-hand-side heads (a ground result lies in no argument). -/
def groundOpaque (f : TSig.FunSym) : Bool :=
  B.isOpaque f && !G.hasRule f && !G.isRhsHead f

omit hB hG in
/-- The combined shape gate: `B`'s, minus the ground-rule heads. -/
def groundShapeSafe (f : TSig.FunSym) : Bool :=
  B.shapeSafe f && !G.hasRule f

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

/-- **The combined rewrite theory**: `B`'s AC part, `B`'s rules together with the ground
equations, and the combined constructor — certified. -/
def _root_.TamaleanCore.RTheory.withGround : RTheory TSig where
  ac := B.ac
  rules := B.rules ++ G.equations
  top := groundTop B G
  cert := by
    have := groundTop_cert B G hB hG
    rwa [RTheory.equations, List.append_assoc] at this
  fresh_occurs := groundTop_fresh_occurs B G hB hG
  acNormal := groundTop_acNormal B G hB hG
  isOpaque := groundOpaque B G
  shapeSafe := groundShapeSafe B G
  gated := groundTop_gated B G hB hG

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

theorem withGround_normFreshSubterm : NormFreshSubterm (RTheory.withGround B G hB hG).rNorm :=
  groundTop_normFreshSubterm B G hB hG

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

/-- **`KU` sources at any combined-opaque constructor, over a base theory ⊎ ground rules** —
`ku_opaque_sources_withDestructors`, one layer up. -/
theorem ku_opaque_sources_withGround
    {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (B : RTheory Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (hth : registry.theory = GTheory.ofRTheory (RTheory.withGround B G hB hG))
    (f : Sig.FunSym) (hf : groundOpaque B G f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine ku_opaque_sources_weak hstd (fun g => !groundOpaque B G g) ?_ ?_ f
    (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact withGround_theory_opaque_occurs B G hB hG
  · intro g hg as
    rw [hth]
    exact withGround_theory_argwise B G hB hG g hg as

end TamaleanCore
