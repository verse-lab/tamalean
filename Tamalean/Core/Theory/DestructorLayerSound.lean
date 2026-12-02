module

public import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Core.Theory.RTheorySound
public import Tamalean.Core.Theory.Canon
import Tamalean.Core.Theory.DestructorMatchSound
public import Tamalean.Core.Theory.VariantsSound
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

/-- **A rule's right-hand side** is a variable of an argument pattern, or a public ground term. -/
theorem rhs_cases {r : GRewriteRule TSig} (h : r ∈ D.rules) :
    (∃ x, r.rhs = .metaVar x ∧ ∃ p ∈ r.args, x ∈ p.metas) ∨
      GRewriteRule.publicGround r.rhs = true := by
  have := D.rhs_admitted r h
  unfold GRewriteRule.rhsAdmitted at this
  rcases Bool.or_eq_true_iff.mp this with h1 | h1
  · left
    unfold GRewriteRule.rhsIsArgVar at h1
    split at h1
    · next x hx =>
        simp only [decide_eq_true_eq, GTermPattern.metasList_eq, List.mem_flatMap] at h1
        exact ⟨x, hx, h1⟩
    · cases h1
  · exact .inr h1

theorem isRhsHead_of_mem {r : GRewriteRule TSig} (hr : r ∈ D.rules) {c : TSig.FunSym}
    {ps : List (GTermPattern TSig)} (h : r.rhs = .func c ps) : D.isRhsHead c = true := by
  unfold isRhsHead
  exact List.any_eq_true.mpr ⟨r, hr, by simp [h, GRewriteRule.rhsHead?]⟩

theorem mem_groundRules {r : GRewriteRule TSig} :
    r ∈ D.groundRules ↔ r ∈ D.rules ∧ GRewriteRule.publicGround r.rhs = true := by
  simp [groundRules]

end DestructorRules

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

/-- A public ground pattern mentions no fresh name. -/
theorem GRewriteRule.freshFree_of_publicGround {p : GTermPattern TSig}
    (h : GRewriteRule.publicGround p = true) : p.freshFree = true := by
  rcases GRewriteRule.publicGround_cases h with ⟨s, rfl⟩ | ⟨c, rfl⟩
  · rfl
  · simp [GTermPattern.freshFree_func]

namespace DestructorRules

variable (D : DestructorRules TSig)

/-- No equation of the rules mentions a fresh name: the left-hand sides by `args_freshFree`,
the right-hand sides are metavariables or public ground terms. -/
theorem equations_freshFree : D.equations.freshFree = true := by
  rw [equations, Equations.freshFree, List.all_eq_true]
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  have := D.args_freshFree r hr
  rw [GTermPattern.freshFreeList_eq] at this
  rcases D.rhs_cases hr with ⟨x, hx, -⟩ | hg
  · simp [hx, this, GTermPattern.freshFree]
  · simp [GTermPattern.freshFree_func, this, GRewriteRule.freshFree_of_publicGround hg]

end DestructorRules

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
  exact List.any_eq_true.mpr ⟨r, hr, by simp [h, GRewriteRule.rhsHead?]⟩

end GroundRules

/-! ## A model's equations in one layer -/

section AddGround

variable (D : DestructorRules TSig) (G : GroundRules TSig)
  (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))

theorem DestructorRules.addGround_ruleFor (f : TSig.FunSym) :
    (D.addGround G h).ruleFor f = (D.ruleFor f).or (G.ruleFor f) := by
  simp [DestructorRules.ruleFor, GroundRules.ruleFor, DestructorRules.addGround]

theorem DestructorRules.addGround_isRhsHead (f : TSig.FunSym) :
    (D.addGround G h).isRhsHead f = (D.isRhsHead f || G.isRhsHead f) := by
  simp [DestructorRules.isRhsHead, GroundRules.isRhsHead, DestructorRules.addGround]

theorem DestructorRules.addGround_equations :
    (D.addGround G h).equations = D.equations ++ G.equations := by
  simp [DestructorRules.equations, GroundRules.equations, DestructorRules.addGround]

/-- The ground rules of the layer are `G`'s, when `D`'s right-hand sides are all variables. -/
theorem DestructorRules.addGround_groundRules (hD : D.groundRules = []) :
    (D.addGround G h).groundRules = G.rules := by
  have hG : G.rules.filter (fun r => GRewriteRule.publicGround r.rhs) = G.rules :=
    List.filter_eq_self.mpr fun r hr => G.rhs_ground r hr
  simp only [DestructorRules.groundRules, DestructorRules.addGround, List.filter_append] at hD ⊢
  rw [hD, hG, List.nil_append]

end AddGround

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
  /-- a right-hand side is a constructor pattern too (trivially so for a variable; for a ground
  one, its head is foreign to `R` and has no rule) -/
  rhs_constructor : ∀ r ∈ D.rules,
    patConstructor R.isOpaque (fun g => (D.ruleFor g).isSome) r.rhs = true

/-! ## The combined constructor -/

/-- A fresh atom inside an application sits inside one of its arguments (`refl` is
impossible: `~n` is not an application). -/
theorem GTerm.IsSubterm.fresh_func {n : Nat} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : (GTerm.fresh n).IsSubterm (.func f args)) :
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm a := by
  cases h with
  | func ha hsub => exact ⟨_, ha, hsub⟩

/-- A public name inside an application sits inside one of its arguments. -/
theorem GTerm.IsSubterm.const_func {c : String} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : (GTerm.const c).IsSubterm (.func f args)) :
    ∃ a ∈ args, (GTerm.const c).IsSubterm a := by
  cases h with
  | func ha hsub => exact ⟨_, ha, hsub⟩

/-- **Every composable rewrite theory modulo AC never invents a public name**: at a symbol of the
theory, an atom of the result is in an argument (`Composable.alien_subterm`), and at an opaque
symbol normalization is argument-wise. -/
theorem RTheory.Composable.normConstSubterm {R : RTheory TSig} (hc : R.Composable) :
    NormConstSubterm R.rNorm := by
  intro f args c h
  change (GTerm.const c).IsSubterm (norm R.top (.func f args)) at h
  show ∃ a ∈ args, (GTerm.const c).IsSubterm (norm R.top a)
  cases hf : R.isOpaque f with
  | true =>
      rw [R.gated.argwise f hf args] at h
      obtain ⟨b, hbm, hsub⟩ := GTerm.IsSubterm.const_func h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
      exact ⟨a, ha, hsub⟩
  | false =>
      rw [norm_func] at h
      obtain ⟨b, hbm, hsub⟩ :=
        hc.alien_subterm f hf _ _ h (fun _ _ heq => by cases heq)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
      exact ⟨a, ha, hsub⟩

/-- **The rule's right-hand side is a public name.** -/
def GRewriteRule.rhsNamed (r : GRewriteRule TSig) : Bool :=
  match r.rhs with
  | .const _ => true
  | _ => false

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


/-- **A theory without tables has every table sound** (`SymbolVariants.SoundModulo`), as the
rewrite theories of xor, of multiset union and without a builtin. -/
theorem RTheory.variants_soundModulo_of_nil (R : RTheory TSig) (h : R.variants = []) :
    ∀ V ∈ R.variants, V.SoundModulo R.equations := by
  intro V hV
  rw [h] at hV
  cases hV

/-- **The table of a ground rule's head is sound modulo the rule's equation**
(`SymbolVariants.SoundModulo`): its first case is the rule, an instance of the equation, and its
second is the application itself. -/
theorem GroundRules.ruleVariants_soundModulo {E : Equations TSig} {r : GRewriteRule TSig}
    (hr : ((.func r.head r.args : GTermPattern TSig), r.rhs) ∈ E) :
    (GroundRules.ruleVariants r).SoundModulo E := by
  intro E' hsub c hc σ _
  simp only [GroundRules.ruleVariants, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  · simpa [GroundRules.ruleVariants] using EquationalEq.equation (hsub hr) σ
  · simp only [GroundRules.ruleVariants, GroundRules.bareApp, GTermPattern.eval_func]
    exact .refl _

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

/-- **What a rule returns**: a projection, a subterm of an argument, or the rule's public ground
right-hand side. -/
theorem match_result_cases {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    {args : List (GTerm TSig)} {σ : DBind TSig} (hm : dmatchList r.args args [] = some σ) :
    (∃ a ∈ args, (r.rhs.eval (DBind.toVal σ)).IsSubterm a) ∨
      GRewriteRule.publicGround r.rhs = true := by
  rcases D.rhs_cases hr with ⟨x, hrhs, p, hp, hx⟩ | hg
  · have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
    refine .inl ⟨p.eval (DBind.toVal σ), hargs ▸ List.mem_map_of_mem hp, ?_⟩
    rw [hrhs, GTermPattern.eval_metaVar]
    exact eval_subterm_of_mem_metas _ hx
  · exact .inr hg

/-- A subterm is no larger than the term. -/
theorem IsSubterm.sizeOf_le {u t : GTerm TSig} (h : u.IsSubterm t) : sizeOf u ≤ sizeOf t := by
  induction h with
  | refl => exact Nat.le_refl _
  | func hb _ ih =>
      have := List.sizeOf_lt_of_mem hb
      simp only [GTerm.func.sizeOf_spec]
      omega

variable (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd

omit hc in
/-- **What a ground rule returns**, at every valuation: a quoted constant, or a nullary
application of a symbol foreign to `R` that has no rule and is a right-hand-side head. -/
theorem ground_result_cases {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    (hg : GRewriteRule.publicGround r.rhs = true) (τ : TermValuation TSig) :
    (∃ s, r.rhs.eval τ = .const s) ∨
      ∃ c, r.rhs = .func c [] ∧ r.rhs.eval τ = .func c [] ∧
        R.isOpaque c = true ∧ D.ruleFor c = none ∧ D.isRhsHead c = true := by
  rcases GRewriteRule.publicGround_cases hg with ⟨s, hs⟩ | ⟨c, hc⟩
  · exact .inl ⟨s, by rw [hs]; rfl⟩
  · have hcons := hd.rhs_constructor r hr
    rw [hc] at hcons
    simp only [patConstructor, patConstructorList, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hcons
    exact .inr ⟨c, hc, by rw [hc]; rfl, hcons.1, hcons.2, D.isRhsHead_of_mem hr hc⟩

omit hc in
/-- A ground result contains no fresh atom. -/
theorem ground_no_fresh {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    (hg : GRewriteRule.publicGround r.rhs = true) (τ : TermValuation TSig) (n : Nat) :
    ¬ (GTerm.fresh n).IsSubterm (r.rhs.eval τ) := by
  intro hsub
  rcases ground_result_cases R D hd hr hg τ with ⟨s, hs⟩ | ⟨c, -, hv, -, -, -⟩
  · rw [hs] at hsub; cases hsub
  · rw [hv] at hsub
    cases hsub with
    | func ha _ => cases ha

omit hc in
/-- …hence never the application it replaced. -/
theorem match_result_ne {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    {args : List (GTerm TSig)} {σ : DBind TSig} (hm : dmatchList r.args args [] = some σ) :
    r.rhs.eval (DBind.toVal σ) ≠ .func r.head args := by
  intro heq
  rcases match_result_cases D hr hm with ⟨a, ha, hsub⟩ | hg
  · have h1 := IsSubterm.sizeOf_le hsub
    have h2 := List.sizeOf_lt_of_mem ha
    have h3 := congrArg sizeOf heq
    simp only [GTerm.func.sizeOf_spec] at h3
    omega
  · rcases ground_result_cases R D hd hr hg (DBind.toVal σ) with ⟨s, hs⟩ | ⟨c, -, hv, -, hnone, -⟩
    · rw [hs] at heq; cases heq
    · rw [hv] at heq
      injection heq with h1 _
      rw [h1, D.ruleFor_of_mem hr] at hnone
      cases hnone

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

omit hc in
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
              exact absurd hfix (match_result_ne R D hd hr hm)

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

omit hc in
/-- A ground result is canonical for the combination. -/
theorem ground_canon {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    (hg : GRewriteRule.publicGround r.rhs = true) (τ : TermValuation TSig) :
    Canon (destrTop R D) (r.rhs.eval τ) := by
  rcases ground_result_cases R D hd hr hg τ with ⟨s, hs⟩ | ⟨c, -, hv, hco, hnone, -⟩
  · rw [hs]; trivial
  · rw [hv]
    refine canon_func.mpr ⟨(fun a ha => by cases ha), ?_⟩
    rw [destrTop_of_none R D hnone]
    exact top_opaque_id R hco fun a ha => by cases ha

/-- **The combination sends canonical arguments to a canonical result.** -/
theorem destrTop_topCanon : TopCanon (destrTop R D) := by
  intro f args hargs
  have hargs' : ∀ a ∈ args, Canon (destrTop R D) a := canonList_iff.mp hargs
  have hargsR : ∀ a ∈ args, Canon R.top a := fun a ha => canon_c_to_r R D hd (hargs' a ha)
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args args [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm]
          rcases match_result_cases D hr hm with ⟨a, ha, hsub⟩ | hg
          · exact canon_of_subterm hsub (hargs' a ha)
          · exact ground_canon R D hd hr hg _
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
      rw [canon_norm_eq (hτ x), canon_norm_eq (canon_c_to_r R D hd (hτ x))]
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
      exact canon_c_to_r R D hd ((isNormalized_iff_canon (destrTop_topCanon R D hc hd) _).mp this)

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
    have hcons := patConstructorList_iff.mp (hd.args_constructor r hr)
    -- the left-hand side: arguments normalize to themselves, then the rule fires
    have hargs : r.args.map (fun q => norm (destrTop R D) (q.eval τ)) = r.args.map (·.eval τ) :=
      List.map_congr_left fun q hq => norm_c_constructor R D hc hd hτ (hcons q hq)
    obtain ⟨σ, hσ, hcons', hbind⟩ := dmatchList_complete r.args τ [] (fun _ _ h => by
      simp [DBind.lookup?] at h)
    simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
    rw [hargs, destrTop_of_match R D (D.ruleFor_of_mem hr) hσ]
    rcases D.rhs_cases hr with ⟨x, hrhs, p, hp, hx⟩ | hg
    · rw [hrhs]
      simp only [GTermPattern.eval_metaVar]
      rw [DBind.toVal_of_lookup (hbind x p hp hx)]
      exact (canon_norm_eq (hτ x)).symm
    · -- a ground right-hand side is the same at every valuation, and canonical
      rw [GRewriteRule.publicGround_eval_indep hg τ (DBind.toVal σ)]
      exact (canon_norm_eq (ground_canon R D hd hr hg _)).symm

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
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hd (hcsC c h')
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
          rcases match_result_cases D hr hm with ⟨c, hcmem, hsub⟩ | hg
          · exact ⟨c, hcmem, h ▸ hsub⟩
          · exact (ground_no_fresh R D hd hr hg _ n (by rw [h]; exact .refl _)).elim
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
    canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) t)
  have := R.acNormal (norm (destrTop R D) t)
  rwa [canon_norm_eq hR] at this

omit hc hd in
/-- Unpacking the combined gate. -/
theorem destrOpaque_iff {f : TSig.FunSym} :
    destrOpaque R D f = true ↔
      R.isOpaque f = true ∧ D.ruleFor f = none ∧ D.isRhsHead f = false := by
  simp only [destrOpaque, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, and_assoc]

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
      exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
    have hmap : cs.map (norm R.top) = cs :=
      (List.map_congr_left fun c h' => canon_norm_eq (hcsR c h')).trans (List.map_id _)
    have := R.gated.shape f hf.1 cs
    rw [norm_func, hmap] at this
    rw [this]
    simp [hcs]
  argwise f hf args := by
    obtain ⟨hop, hnone, -⟩ := (destrOpaque_iff R D).mp hf
    rw [norm_func, destrTop_of_none R D hnone]
    set cs := args.map (norm (destrTop R D)) with hcs
    have hcsR : ∀ c ∈ cs, Canon R.top c := by
      intro c hc'
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
      exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
    exact top_opaque_id R hop hcsR
  opaque_shape f hf := by
    simp only [destrOpaque, destrShapeSafe, Bool.and_eq_true] at hf ⊢
    exact ⟨R.gated.opaque_shape f hf.1.1, hf.1.2⟩

/-- **The alien-head law for the combined carrier**: a theory or destructor symbol yields an
opaque-headed result only by exposing a subterm of an argument. -/
theorem destrTop_opaque_occurs :
    NormOpaqueOccurs (norm (destrTop R D)) (fun f => !destrOpaque R D f) := by
  intro f args hf g bs h hg
  have hgd : destrOpaque R D g = true := by simpa using hg
  obtain ⟨hgo, hgnone, hgrhs⟩ := (destrOpaque_iff R D).mp hgd
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsR : ∀ c ∈ cs, Canon R.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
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
          rcases match_result_cases D hr hm with ⟨c, hcmem, hsub⟩ | hg
          · exact ⟨c, hcmem, h ▸ hsub⟩
          · -- a ground result is a constant or a right-hand-side head, which the gate excludes
            rcases ground_result_cases R D hd hr hg (DBind.toVal σ) with ⟨s, hs⟩ |
              ⟨c, -, hv, -, -, hcr⟩
            · rw [hs] at h; cases h
            · rw [hv] at h
              injection h with h1 _
              subst h1
              rw [hcr] at hgrhs
              cases hgrhs
      | none =>
          rw [destrTop_of_nomatch R D hfr hm,
            top_opaque_id R (hd.head_opaque r hr) hcsR] at h
          injection h with h1 _
          subst h1
          exact absurd (hfr.symm.trans hgnone) (by simp)
  | none =>
      rw [destrTop_of_none R D hfr] at h
      cases hop : R.isOpaque f with
      | true =>
          rw [top_opaque_id R hop hcsR] at h
          injection h with h1 _
          subst h1
          simp [hgd] at hf
      | false =>
          refine hc.alien_subterm f hop cs (.func g bs) (by rw [h]; exact .refl _) ?_
          intro g' bs' heq
          cases heq
          exact hgo

/-- The combination's normal forms are normal forms of `R`. -/
theorem destrTop_normal (t : GTerm TSig) (ht : norm (destrTop R D) t = t) : norm R.top t = t :=
  canon_norm_eq (canon_c_to_r R D hd ((isNormalized_iff_canon (destrTop_topCanon R D hc hd) t).mp ht))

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

/-- **The layer keeps the torsion-freeness of a group** whose operation and unit have no
destructor rule: a normal form of the layer is canonical for `R` (`canon_c_to_r`), and on the
group's symbols the layer normalizes as `R` does, so a power's normal form in the layer is `R`'s
of the power of the normal form. -/
theorem destrTop_torsionFree {G : SymbolGroup TSig} (h : G.TorsionFree (norm R.top))
    (hop : D.ruleFor G.op = none) (hunit : D.ruleFor G.unit = none) :
    G.TorsionFree (norm (destrTop R D)) := by
  intro n a ha
  have hx : norm R.top (norm (destrTop R D) a) = norm (destrTop R D) a :=
    canon_norm_eq (canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a))
  have hu : norm (destrTop R D) G.unitT = norm R.top G.unitT := by
    simp only [SymbolGroup.unitT, norm_func, List.map_nil, destrTop_of_none R D hunit]
  have hpow : ∀ k, norm (destrTop R D) (G.powT a k) =
      norm R.top (G.powT (norm (destrTop R D) a) k) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, norm_func, List.map_cons, List.map_nil,
          destrTop_of_none R D hop, ih, hx]
  rw [hpow, hu] at ha
  have := h n _ ha
  rw [hx] at this
  rw [this, hu]

/-- **The law of a ground rule head's table** (`GroundRules.ruleVariants`): at arguments in normal
form the rule matches, and the application normalizes to the right-hand side; or it does not, and
the application is its own normal form, since its head is `R`-opaque. -/
theorem destrTop_ruleVariants {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    (hg : GRewriteRule.publicGround r.rhs = true) :
    (GroundRules.ruleVariants r).Cover (norm (destrTop R D)) := by
  intro args hlen hargs
  have hidem := destrTop_idem R D hc hd
  have hmap : args.map (norm (destrTop R D)) = args :=
    (List.map_congr_left (g := id) hargs).trans (List.map_id _)
  have happ : norm (destrTop R D) (.func r.head args) = destrTop R D r.head args := by
    rw [norm_func, hmap]
  have hrule := D.ruleFor_of_mem hr
  cases hm : dmatchList r.args args [] with
  | some σ =>
      -- the rule's case, at the normal forms of the values the match gives
      have hσ := dmatchList_sound hm σ (DBind.Extends.refl σ)
      refine ⟨_, List.mem_cons_self .., fun m => norm (destrTop R D) (DBind.toVal σ m),
        fun m _ => hidem _, ?_, by simp, by simp, ?_⟩
      · change r.args.map (fun p => norm (destrTop R D)
          (p.eval fun m => norm (destrTop R D) (DBind.toVal σ m))) = args
        rw [← hmap, ← hσ, List.map_map]
        exact List.map_congr_left fun p _ =>
          (norm_eval_normTerm_valuation hidem (DBind.toVal σ) p).symm
      · show norm (destrTop R D) (.func r.head args) = norm (destrTop R D) (r.rhs.eval _)
        rw [happ, destrTop_of_match R D hrule hm, canon_norm_eq (ground_canon R D hd hr hg _)]
        exact GRewriteRule.publicGround_eval_indep hg _ _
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
      have hnormal : norm (destrTop R D) (.func r.head args) = .func r.head args := by
        rw [happ, destrTop_of_nomatch R D hrule hm]
        exact top_opaque_id R (hd.head_opaque r hr) fun a ha => canon_c_to_r R D hd
          ((isNormalized_iff_canon (destrTop_topCanon R D hc hd) a).mp (hargs a ha))
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
        fun m => args.getD m.val (.const ""), fun m _ => ?_, ?_, by simp, ?_, ?_⟩
      · change norm (destrTop R D) (args.getD m.val (.const "")) = args.getD m.val (.const "")
        rw [List.getD_eq_getElem?_getD]
        cases h : args[m.val]? with
        | some a => exact hargs a (List.mem_of_getElem? h)
        | none => simp
      · change ((List.range r.args.length).map fun i => GTermPattern.metaVar ⟨i⟩).map
          (fun p => norm (destrTop R D) (p.eval fun m => args.getD m.val (.const ""))) = args
        rw [List.map_map]
        conv_rhs => rw [← hmap, ← hlist, List.map_map]
        rfl
      · simp only [List.mem_singleton, forall_eq]
        rw [hbare, hnormal]
      · change _ = norm (destrTop R D) ((GroundRules.bareApp r.head r.args.length).eval
          fun m => args.getD m.val (.const ""))
        rw [hbare]
        rfl

/-- **The rewriting law of a ground rule head's table**: its one case that does not keep the
application is the rule's own.  Its argument patterns are constructor patterns
(`DisjointFrom.args_constructor`), so at any values their normal forms are their instances at the
values' normal forms (`norm_c_constructor`), which the rule matches (`dmatchList_complete`): the
application reduces to the right-hand side, which is not it (`match_result_ne`). -/
theorem destrTop_ruleVariants_rewrites {r : GRewriteRule TSig} (hr : r ∈ D.rules) :
    (GroundRules.ruleVariants r).Rewrites (norm (destrTop R D)) := by
  intro c hc' hk σ _
  simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl
  · -- the rule's case: the application reduces
    have htop := destrTop_topCanon R D hc hd
    let τ : TermValuation TSig := fun m => norm (destrTop R D) (σ m)
    have hτ : ∀ x, Canon (destrTop R D) (τ x) := fun x => canon_norm htop (σ x)
    have hcons := patConstructorList_iff.mp (hd.args_constructor r hr)
    have hargs : r.args.map (fun p => norm (destrTop R D) (p.eval σ)) = r.args.map (·.eval τ) :=
      List.map_congr_left fun p hp => by
        rw [norm_eval_normTerm_valuation (destrTop_idem R D hc hd) σ p]
        exact norm_c_constructor R D hc hd hτ (hcons p hp)
    have hnorm : (r.args.map (·.eval τ)).map (norm (destrTop R D)) = r.args.map (·.eval τ) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => norm_c_constructor R D hc hd hτ (hcons p hp)
    obtain ⟨σ', hm, -, -⟩ := dmatchList_complete r.args τ [] fun _ _ h => by cases h
    show norm (destrTop R D) (.func r.head (r.args.map fun p => norm (destrTop R D) (p.eval σ)))
      ≠ .func r.head (r.args.map fun p => norm (destrTop R D) (p.eval σ))
    rw [hargs, norm_func, hnorm, destrTop_of_match R D (D.ruleFor_of_mem hr) hm]
    exact match_result_ne R D hd hr hm
  · -- the application to `?0`, …, a normal form, keeps the application
    simp [Variant.keepsApplication, GroundRules.bareApp, GroundRules.ruleVariants] at hk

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
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hd (hcsC c h')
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
          rcases match_result_cases D hr hm with ⟨c, hcmem, hsub⟩ | hg
          · exact ⟨c, hcmem, h.trans hsub⟩
          · exact (ground_no_fresh R D hd hr hg _ n h).elim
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

omit hc in
/-- **A ground result names no public name** where the rule's right-hand side is none: it is a
nullary application. -/
theorem ground_no_const {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    (hg : GRewriteRule.publicGround r.rhs = true)
    (hnc : r.rhsNamed = false)
    (τ : TermValuation TSig) (c : String) :
    ¬ (GTerm.const c).IsSubterm (r.rhs.eval τ) := by
  intro hsub
  rcases ground_result_cases R D hd hr hg τ with ⟨s, hs⟩ | ⟨c', hrhs, hv, -, -, -⟩
  · rcases GRewriteRule.publicGround_cases hg with ⟨s', hs'⟩ | ⟨c'', hc''⟩
    · simp [GRewriteRule.rhsNamed, hs'] at hnc
    · rw [hc''] at hs; cases hs
  · rw [hv] at hsub
    cases hsub with
    | func ha _ => cases ha

/-- **The layer of a model's equations keeps the public-name law** where no ground right-hand
side is a public name: a rule projects to a subterm of an argument or returns a nullary
application, an unmatched destructor head is inert, and everywhere else it is the base theory on
canonical arguments. -/
theorem destrTop_normConstSubterm (hR : NormConstSubterm R.rNorm)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) :
    NormConstSubterm (norm (destrTop R D)) := by
  intro f args c h
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsC : ∀ b ∈ cs, Canon (destrTop R D) b := by
    intro b hb'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ b ∈ cs, Canon R.top b := fun b h' => canon_c_to_r R D hd (hcsC b h')
  suffices ∃ b ∈ cs, (GTerm.const c).IsSubterm b by
    obtain ⟨b, hbmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbmem
    exact ⟨a, ha, hsub⟩
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm] at h
          rcases match_result_cases D hr hm with ⟨b, hbmem, hsub⟩ | hg
          · exact ⟨b, hbmem, h.trans hsub⟩
          · exact (ground_no_const R D hd hr hg (hrhs r hr) _ c h).elim
      | none =>
          rw [destrTop_of_nomatch R D hf hm,
            top_opaque_id R (hd.head_opaque r hr) hcsR] at h
          exact GTerm.IsSubterm.const_func h
  | none =>
      rw [destrTop_of_none R D hf] at h
      have hmap : cs.map (norm R.top) = cs :=
        (List.map_congr_left fun b h' => canon_norm_eq (hcsR b h')).trans (List.map_id _)
      obtain ⟨b, hbmem, hsub⟩ := hR f cs c (by
        change (GTerm.const c).IsSubterm (norm R.top (.func f cs))
        rw [norm_func, hmap]; exact h)
      refine ⟨b, hbmem, ?_⟩
      change (GTerm.const c).IsSubterm (norm R.top b) at hsub
      rwa [canon_norm_eq (hcsR b hbmem)] at hsub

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
  -- the law holds of every layer (`destrTop_opaque_occurs`); the carrier records it for a layer
  -- without ground rules only, as the carriers did when the ground rules had a layer of their own
  alienHead := D.groundRules.isEmpty
  alienHead_sound := fun _ => destrTop_opaque_occurs R D hc hd
  namesKept := D.rules.all fun r => !r.rhsNamed
  namesKept_sound h := ⟨destrTop_normFreshSubterm R D hc hd hc.normFreshSubterm,
    destrTop_normConstSubterm R D hc hd hc.normConstSubterm fun r hr => by
      simpa using List.all_eq_true.mp h r hr⟩
  variants := R.variants
  variants_sound := fun _ h => destrTop_variants R D hc hd h
  topVariants := D.groundVariants
  topVariants_sound := fun _ h => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨hrm, hg⟩ := D.mem_groundRules.mp hr
    exact ⟨destrTop_ruleVariants R D hc hd hrm hg, destrTop_ruleVariants_rewrites R D hc hd hrm⟩
  groups := R.groups
  groups_sound := fun _ h => destrTop_groups R D hc hd h
  torsionFree G := R.torsionFree G && (D.ruleFor G.op).isNone && (D.ruleFor G.unit).isNone
  torsionFree_sound G hG h := by
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact destrTop_torsionFree R D hc hd (R.torsionFree_sound G hG h.1.1) h.1.2 h.2

theorem withDestructors_equations :
    (RTheory.withDestructors R D hc hd).equations = R.equations ++ D.equations := by
  simp [RTheory.equations, RTheory.withDestructors, List.append_assoc]

theorem withDestructors_rNorm :
    (RTheory.withDestructors R D hc hd).rNorm = norm (destrTop R D) := rfl

/-- **Every table of the layer is sound modulo every extension of the layer's equations**
(`SymbolVariants.SoundModulo`), where the tables of the theory below are modulo the theory's own:
the layer keeps the theory's tables, whose equations it extends, and the table of a ground rule's
head is sound modulo the rule's equation, one of the layer's (`GroundRules.ruleVariants_soundModulo`).
So the tables of a model's carrier, `GTheory.ofRTheory` or `GTheory.ofRTheoryCS` of the layer, say
what an application is under every normalizer that decides the layer's equations. -/
theorem _root_.Tamalean.Core.RTheory.withDestructors_variants_soundModulo
    (hR : ∀ V ∈ R.variants, V.SoundModulo R.equations) :
    ∀ V ∈ (RTheory.withDestructors R D hc hd).variants ++
        (RTheory.withDestructors R D hc hd).topVariants,
      V.SoundModulo (RTheory.withDestructors R D hc hd).equations := by
  intro V hV
  rw [withDestructors_equations]
  rcases List.mem_append.mp hV with h | h
  · exact (hR V h).mono (List.subset_append_left _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨hrm, -⟩ := D.mem_groundRules.mp hr
    exact GroundRules.ruleVariants_soundModulo
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun r : GRewriteRule TSig =>
        ((.func r.head r.args : GTermPattern TSig), r.rhs)) hrm))

end Layer

end Tamalean.Core
