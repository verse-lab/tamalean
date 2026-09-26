import TamaleanCore.RTheory
import TamaleanCore.Canon
import TamaleanCore.DestructorMatch
import TamaleanCore.Rewrite

/-!
# The destructor layer: a certified theory plus the model's own equations

A Tamarin model declares `builtins:` and its own `functions:`/`equations:`.  Its equational
theory is the **union**: the builtin's equations and the model's destructor equations
`d(c(x⃗), …) = xᵢ`.  This module combines a certified rewrite theory `R` (the builtin;
`RTheory.ofAC ACSpec.empty` when there is none) with a list of destructor rules `D` over
symbols foreign to `R`, into one certified rewrite theory `R.withDestructors D`.

The combined constructor `destrTop` is bottom-up like everything else: at a destructor head
it matches the rule's constructor patterns against the (already canonical) arguments and
projects; everywhere else it is `R.top`.  Its certificate for `R.equations ++ D.equations`
follows **generically** from `R`'s certificate and three structural facts about `R`, bundled
as `RTheory.Composable`:

* `topCanon` — `R.top` sends canonical arguments to a canonical result (every certified
  theory proves this on the way to `output_normal`);
* `alien_subterm` — a symbol *of the theory* never manufactures foreign structure: every
  subterm of `R.top f args` that is an atom or foreign-headed is a subterm of an argument;
* `equations_inTheory` — `R`'s equations mention only `R`'s own symbols.

The proof's spine: canonical terms of the combination are canonical for `R`
(`canon_c_to_r`), and conversely an `R`-canonical term all of whose foreign subterms are
combination-canonical is combination-canonical (`canon_r_to_c`).  With those, every
obligation reduces to `R`'s.
-/

namespace TamaleanCore

open Normalization

variable {TSig : GTermSignature}

/-! ## Destructor rules -/

/-- `d(args) → x` with `x` a variable of some argument: checked as a `Bool`. -/
def GRewriteRule.rhsIsArgVar (r : GRewriteRule TSig) : Bool :=
  match r.rhs with
  | .metaVar x => decide (x ∈ GTermPattern.metasList r.args)
  | _ => false

/-- A set of destructor rules: right-hand sides are argument variables, and at most one
rule per destructor. -/
structure DestructorRules (TSig : GTermSignature) where
  rules : List (GRewriteRule TSig)
  rhs_var : ∀ r ∈ rules, r.rhsIsArgVar = true
  heads_nodup : rules.Pairwise (fun a b => a.head ≠ b.head)

namespace DestructorRules

variable (D : DestructorRules TSig)

/-- The rule for head `f`, if any. -/
def ruleFor (f : TSig.FunSym) : Option (GRewriteRule TSig) :=
  D.rules.find? (fun r => r.head = f)

/-- The rules read as equations. -/
def equations : Equations TSig :=
  D.rules.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)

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

end DestructorRules

/-! ## Symbol discipline -/

mutual

/-- Every application in the pattern is headed by a symbol of the theory, and there are
no concrete subterms. -/
def patInTheory (isOpaque : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete _ => false
  | .func f ps => !isOpaque f && patInTheoryList isOpaque ps

def patInTheoryList (isOpaque : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patInTheory isOpaque p && patInTheoryList isOpaque ps

end

mutual

/-- Every application in the pattern is headed by a symbol foreign to the theory and
without a destructor rule (a constructor), and concrete subterms are atoms. -/
def patConstructor (isOpaque : TSig.FunSym → Bool) (hasRule : TSig.FunSym → Bool) :
    GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete (.const _) => true
  | .concrete (.fresh _) => true
  | .concrete (.func _ _) => false
  | .func f ps => isOpaque f && !hasRule f && patConstructorList isOpaque hasRule ps

def patConstructorList (isOpaque : TSig.FunSym → Bool) (hasRule : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patConstructor isOpaque hasRule p && patConstructorList isOpaque hasRule ps

end

theorem patInTheoryList_iff {isOpaque : TSig.FunSym → Bool} :
    ∀ {ps : List (GTermPattern TSig)},
      patInTheoryList isOpaque ps = true ↔ ∀ p ∈ ps, patInTheory isOpaque p = true
  | [] => by simp [patInTheoryList]
  | p :: ps => by
      simp only [patInTheoryList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => patInTheoryList_iff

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

/-- At a destructor head with a matching rule, project; otherwise `R.top`. -/
def destrTop (R : RTheory TSig) (D : DestructorRules TSig) : NormConstructor TSig :=
  fun f args =>
    match D.ruleFor f with
    | some r =>
        match dmatchList r.args args [] with
        | some σ => r.rhs.eval (DBind.toVal σ)
        | none => R.top f args
    | none => R.top f args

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

/-- A symbol of the theory has no destructor rule. -/
theorem ruleFor_of_inTheory {f : TSig.FunSym} (hf : R.isOpaque f = false) : D.ruleFor f = none := by
  cases h : D.ruleFor f with
  | none => rfl
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some h
      have := hd.head_opaque r hr
      rw [hf] at this; cases this

/-- On canonical (for `R`) arguments, `R.top` is the identity at opaque heads. -/
theorem top_opaque_id {f : TSig.FunSym} (hf : R.isOpaque f = true) {args : List (GTerm TSig)}
    (hargs : ∀ a ∈ args, Canon R.top a) : R.top f args = .func f args := by
  have h := R.gated.argwise f hf args
  have hmap : args.map (norm R.top) = args :=
    (List.map_congr_left fun a ha => canon_norm_eq (hargs a ha)).trans (List.map_id _)
  rw [norm_func, hmap] at h
  exact h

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
          · rw [destrTop_of_none R D (ruleFor_of_inTheory R D hc hd hg)]
            exact hfix

/-- **The combination sends canonical arguments to a canonical result.** -/
theorem destrTop_topCanon : TopCanon (destrTop R D) := by
  intro f args hargs
  have hargs' : ∀ a ∈ args, Canon (destrTop R D) a := canonList_iff.mp hargs
  have hargsR : ∀ a ∈ args, Canon R.top a := fun a ha => canon_c_to_r R D hc hd (hargs' a ha)
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args args [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm]
          obtain ⟨a, ha, hsub⟩ := match_result_subterm D hr hm
          exact canon_of_subterm hsub (hargs' a ha)
      | none =>
          rw [destrTop_of_nomatch R D hf hm, top_opaque_id R D hc hd (hd.head_opaque r hr) hargsR]
          refine canon_func.mpr ⟨hargs', ?_⟩
          rw [destrTop_of_nomatch R D hf hm, top_opaque_id R D hc hd (hd.head_opaque r hr) hargsR]
  | none =>
      rw [destrTop_of_none R D hf]
      cases hop : R.isOpaque f with
      | true =>
          rw [top_opaque_id R D hc hd hop hargsR]
          refine canon_func.mpr ⟨hargs', ?_⟩
          rw [destrTop_of_none R D hf, top_opaque_id R D hc hd hop hargsR]
      | false =>
          refine canon_r_to_c R D hc hd (hc.topCanon f args (canonList_iff.mpr hargsR)) ?_
          intro v hv hal
          obtain ⟨a, ha, hva⟩ := hc.alien_subterm f hop args v hv hal
          exact canon_of_subterm hva (hargs' a ha)

theorem destrTop_idem (t : GTerm TSig) :
    norm (destrTop R D) (norm (destrTop R D) t) = norm (destrTop R D) t :=
  norm_idempotent_of_topCanon (destrTop_topCanon R D hc hd) t

/-- On a pattern over theory symbols, evaluated at combination-canonical values, the
combination normalizes exactly as `R` does. -/
theorem norm_c_eq_norm_r {τ : TermValuation TSig} (hτ : ∀ x, Canon (destrTop R D) (τ x)) :
    ∀ {p : GTermPattern TSig}, patInTheory R.isOpaque p = true →
      norm (destrTop R D) (p.eval τ) = norm R.top (p.eval τ)
  | .metaVar x, _ => by
      simp only [GTermPattern.eval_metaVar]
      rw [canon_norm_eq (hτ x), canon_norm_eq (canon_c_to_r R D hc hd (hτ x))]
  | .concrete _, h => by simp [patInTheory] at h
  | .func f ps, h => by
      simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨hf, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      rw [destrTop_of_none R D (ruleFor_of_inTheory R D hc hd hf)]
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
  | .concrete (.const _), _ => rfl
  | .concrete (.fresh _), _ => rfl
  | .concrete (.func _ _), h => by simp [patConstructor] at h
  | .func f ps, h => by
      simp only [patConstructor, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨hf, hrule⟩, hps⟩ := h
      simp only [GTermPattern.eval_func, norm_func, List.map_map, Function.comp_def]
      have hmap : ps.map (fun p => norm (destrTop R D) (p.eval τ)) = ps.map (·.eval τ) :=
        List.map_congr_left fun p hp => norm_c_constructor hτ (patConstructorList_iff.mp hps p hp)
      rw [hmap, destrTop_of_none R D hrule]
      refine top_opaque_id R D hc hd hf ?_
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have := norm_c_constructor hτ (patConstructorList_iff.mp hps p hp)
      exact canon_c_to_r R D hc hd ((isNormalized_iff_canon (destrTop_topCanon R D hc hd) _).mp this)

/-! ## The certificate -/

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
    rw [norm_c_eq_norm_r R D hc hd hτ hl, norm_c_eq_norm_r R D hc hd hτ hr]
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
  stays_equal := destrTop_stays_equal R D hc hd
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
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hc hd (hcsC c h')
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
          rw [destrTop_of_nomatch R D hf hm, top_opaque_id R D hc hd (hd.head_opaque r hr) hcsR] at h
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
    canon_c_to_r R D hc hd (canon_norm (destrTop_topCanon R D hc hd) t)
  have := R.acNormal (norm (destrTop R D) t)
  rwa [canon_norm_eq hR] at this

/-- The combined gates: `R`'s, minus the destructor heads. -/
def destrOpaque (f : TSig.FunSym) : Bool := R.isOpaque f && !(D.ruleFor f).isSome
def destrShapeSafe (f : TSig.FunSym) : Bool := R.shapeSafe f && !(D.ruleFor f).isSome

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
      exact canon_c_to_r R D hc hd (canon_norm (destrTop_topCanon R D hc hd) a)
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
      exact canon_c_to_r R D hc hd (canon_norm (destrTop_topCanon R D hc hd) a)
    exact top_opaque_id R D hc hd hf.1 hcsR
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

/-- **The combined rewrite theory**: `R`'s AC part, `R`'s rules together with the destructor
equations, and the combined constructor — certified. -/
def _root_.TamaleanCore.RTheory.withDestructors : RTheory TSig where
  ac := R.ac
  rules := R.rules ++ D.equations
  top := destrTop R D
  cert := by
    have := destrTop_cert R D hc hd
    rwa [RTheory.equations, List.append_assoc] at this
  fresh_occurs := destrTop_fresh_occurs R D hc hd
  acNormal := destrTop_acNormal R D hc hd
  isOpaque := destrOpaque R D
  shapeSafe := destrShapeSafe R D
  gated := destrTop_gated R D hc hd
  alienHead := true
  alienHead_sound := fun _ => destrTop_opaque_occurs R D hc hd

theorem withDestructors_equations :
    (RTheory.withDestructors R D hc hd).equations = R.equations ++ D.equations := by
  simp [RTheory.equations, RTheory.withDestructors, List.append_assoc]

theorem withDestructors_rNorm :
    (RTheory.withDestructors R D hc hd).rNorm = norm (destrTop R D) := rfl

end Layer

end TamaleanCore
