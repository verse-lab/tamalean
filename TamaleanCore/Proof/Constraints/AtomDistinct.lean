import TamaleanCore.Proof.Constraints.SortedClash

/-!
# Closing a branch on an equation that distinct fresh names cannot satisfy

The DH agreement lemmas end in equations such as `(g^y₁)^x₁ = (g^y₂)^x₂` between terms
built from fresh nonces.  Tamarin solves them by unification modulo the theory and splits
on the unifiers.  Tamalean splits instead on whether two nonces are equal (a sound case
distinction), and closes every branch in which the nonces that remain are pairwise
distinct and the two sides still differ modulo the theory.

The closer compares the two sides with the open comparison of `OpenEquality`, which encodes
every metavariable as its own fresh atom.  That comparison is exact here: when every
metavariable denotes a fresh name and distinct metavariables denote distinct names, the
valuation is an atom renaming, and equality modulo the theory survives renaming the names
back (`Normalization.FreshSubstStable`, applied to the inverse renaming).  So if the
encodings differ, so do the terms.

Soundness needs the carrier's open-comparison law (`GTheory.openSubst`), and that neither
side mentions a concrete fresh name (otherwise a metavariable might denote it).
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Equality modulo the theory is exact for distinct fresh names -/

/-- Encoding leaves a pattern alone under a replacement that fixes the encoding atoms, when
its concrete parts mention no fresh name. -/
theorem encodeMetas_substFresh_self (off : Nat) (ρ : Nat → Sig.GTerm) :
    ∀ p : Sig.GTermPattern, p.freshCeil = 0 →
      (∀ m ∈ p.metas, ρ (off + m.val) = .fresh (off + m.val)) →
      (p.encodeMetas off).substFresh ρ = p.encodeMetas off := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _ h
      simpa [GTermPattern.encodeMetas] using h m (by simp)
  | concrete t =>
      intro h _
      apply GTerm.substFresh_of_freshBelow (bound := 0) (fun n hn => absurd hn (Nat.not_lt_zero n))
      exact GTerm.freshBelow_of_freshCeil_le t (by simpa [GTermPattern.freshCeil] using h)
  | func f args ih =>
      intro h hρ
      rw [GTermPattern.encodeMetas_func, GTerm.substFresh_func]
      congr 1
      rw [List.map_map]
      have hid : ∀ a ∈ args, ((GTerm.substFresh ρ) ∘ GTermPattern.encodeMetas off) a =
          GTermPattern.encodeMetas off a := by
        intro a ha
        apply ih a ha
        · have := GTermPattern.freshCeil_le_of_mem ha
          simp only [GTermPattern.freshCeil] at h
          omega
        · intro m hm
          exact hρ m (by
            simp only [GTermPattern.metas_func, List.mem_flatMap]
            exact ⟨a, ha, hm⟩)
      exact List.map_congr_left hid

/-- **The renaming.**  Under a valuation sending the metavariables of `ps` to fresh names,
distinct ones to distinct names, with no concrete fresh name in `ps`, one renaming of fresh
atoms to fresh atoms carries every term normalizing like a `p ∈ ps` to `p`'s encoding, modulo
the theory: the valuation is an atom renaming, which `FreshSubstStable` lets us undo. -/
theorem encode_rename (T : GTheory Sig) (hs : T.openSubst = true)
    {ps : List Sig.GTermPattern} (hp : ∀ p ∈ ps, p.freshCeil = 0) (tv : Sig.TermValuation)
    (hfresh : ∀ m ∈ ps.flatMap (·.metas), ∃ n, T.normTerm (tv m) = .fresh n)
    (hinj : ∀ a ∈ ps.flatMap (·.metas), ∀ b ∈ ps.flatMap (·.metas),
      T.normTerm (tv a) = T.normTerm (tv b) → a = b) :
    ∃ τ : Nat → Sig.GTerm, (∀ k, ∃ j, τ k = .fresh j) ∧
      ∀ p ∈ ps, ∀ t, T.normTerm t = T.normTerm (p.eval tv) →
        T.normTerm (p.encodeMetas 0) = T.normTerm (t.substFresh τ) := by
  let tv' : Sig.TermValuation := fun m => T.normTerm (tv m)
  have hnorm : ∀ r : Sig.GTermPattern, T.normTerm (r.eval tv') = T.normTerm (r.eval tv) :=
    fun r => normEval_congr T r (fun id _ => T.normTerm_idempotent (tv id))
  let σ : Nat → Sig.GTerm := fun n => if 0 ≤ n then tv' ⟨n - 0⟩ else .fresh n
  let ms := ps.flatMap (·.metas)
  -- rename each metavariable's name back to its encoding atom
  let τ : Nat → Sig.GTerm := fun n =>
    match ms.find? (fun m => decide (tv' m = .fresh n)) with
    | some m => .fresh (0 + m.val)
    | none => .fresh n
  have hτ : ∀ k, ∃ j, τ k = .fresh j := by
    intro k
    simp only [τ]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hback : ∀ m ∈ ms, ((σ (0 + m.val)).substFresh τ) = .fresh (0 + m.val) := by
    intro m hm
    obtain ⟨n, hn⟩ := hfresh m hm
    have hσm : σ (0 + m.val) = .fresh n := by
      simp only [σ, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
      exact hn
    rw [hσm, GTerm.substFresh_fresh]
    simp only [τ]
    cases hfind : ms.find? (fun m => decide (tv' m = .fresh n)) with
    | none =>
        exact absurd (List.find?_eq_none.mp hfind m hm) (by simpa [tv'] using hn)
    | some m' =>
        have hm' := List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq, tv'] at hpred
        rw [hinj m' hm' m hm (hpred.trans hn.symm)]
  refine ⟨τ, hτ, fun p hpmem t ht => ?_⟩
  have hp0 := hp p hpmem
  have hpσ : (p.encodeMetas 0).substFresh σ = p.eval tv' :=
    GTermPattern.encodeMetas_substFresh 0 tv' p
      (GTermPattern.freshBelow_of_freshCeil_le p (by omega))
  have hself : ((p.encodeMetas 0).substFresh σ).substFresh τ = p.encodeMetas 0 := by
    rw [GTerm.substFresh_substFresh]
    exact encodeMetas_substFresh_self 0 _ p hp0 (fun m hm => hback m
      (List.mem_flatMap.mpr ⟨p, hpmem, hm⟩))
  have hstep := T.openSubst_sound hs τ _ _ (show T.normTerm ((p.encodeMetas 0).substFresh σ) =
      T.normTerm t by rw [hpσ, hnorm, ht])
  rw [hself] at hstep
  exact hstep

/-- **Exactness.**  If every metavariable of `p` and `q` denotes a fresh name, distinct ones
denote distinct names, and neither side mentions a concrete fresh name, then `p` and `q`
denote equal terms modulo the theory only if the open comparison identifies them. -/
theorem openEq_of_freshInjective (T : GTheory Sig) (hs : T.openSubst = true)
    {p q : Sig.GTermPattern} (hp : p.freshCeil = 0) (hq : q.freshCeil = 0)
    (tv : Sig.TermValuation)
    (hfresh : ∀ m ∈ p.metas ++ q.metas, ∃ n, T.normTerm (tv m) = .fresh n)
    (hinj : ∀ a ∈ p.metas ++ q.metas, ∀ b ∈ p.metas ++ q.metas,
      T.normTerm (tv a) = T.normTerm (tv b) → a = b)
    (heq : T.normTerm (p.eval tv) = T.normTerm (q.eval tv)) : openEq T p q = true := by
  have hms : [p, q].flatMap (·.metas) = p.metas ++ q.metas := by simp
  obtain ⟨τ, -, hτ⟩ := encode_rename T hs (ps := [p, q])
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption) tv
    (by rw [hms]; exact hfresh) (by rw [hms]; exact hinj)
  have h1 := hτ p (by simp) (q.eval tv) heq.symm
  have h2 := hτ q (by simp) (q.eval tv) rfl
  simp only [openEq, decide_eq_true_eq, hp, hq, Nat.max_self]
  exact h1.trans h2.symm

/-! ## Distinctness, read off the context -/

/-- Metavariables the context pins to a fresh name. -/
def freshMetas (ctx : Ctx Sig) : List TermMetaId :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isFresh (.metaVar m)) => some m
    | _ => none

theorem freshMetas_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ m ∈ freshMetas ctx, ∃ n, registry.theory.normTerm (tv m) = .fresh n := by
  intro m hm
  simp only [freshMetas, List.mem_filterMap] at hm
  obtain ⟨c, hc, hcm⟩ := hm
  split at hcm
  · cases hcm
    have h := henv _ hc
    simp only [Constraint.holds, GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    revert h
    cases registry.theory.normTerm (tv m) with
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; exact absurd h (by simp [GTerm.IsFresh])
    | func _ _ => intro h; exact absurd h (by simp [GTerm.IsFresh])
  · simp at hcm

/-- `freshMetas`, closed under the context's definitions (`closeUnderDefs`): a rule
parameter pinned fresh and renamed to an older metavariable keeps its sort. -/
def freshMetasR (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (ctx : Ctx Sig) :
    List TermMetaId :=
  closeUnderDefs defs n (freshMetas ctx)

theorem freshMetasR_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (n : Nat) :
    ∀ m ∈ freshMetasR defs n ctx, ∃ k, registry.theory.normTerm (tv m) = .fresh k :=
  closeUnderDefs_sound registry.theory tv hdefs n
    (fun t => ∃ k, registry.theory.normTerm t = .fresh k)
    (fun _ _ h hk => h ▸ hk) (freshMetas_sound registry henv)

/-- A negated equation of the context whose two sides resolve to `?a` and `?b`. -/
def knownDistinct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (a b : TermMetaId) : Bool :=
  neqs.any fun uv =>
    let u := resolveN defs n uv.1
    let v := resolveN defs n uv.2
    (decide (u = .metaVar a) && decide (v = .metaVar b))
      || (decide (u = .metaVar b) && decide (v = .metaVar a))

theorem knownDistinct_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs, T.normTerm (uv.1.eval tv) ≠ T.normTerm (uv.2.eval tv))
    {a b : TermMetaId} (h : knownDistinct defs n neqs a b = true) :
    T.normTerm (tv a) ≠ T.normTerm (tv b) := by
  simp only [knownDistinct, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨uv, huv, hab⟩ := h
  have hu := resolveN_sound T tv hdefs n uv.1
  have hv := resolveN_sound T tv hdefs n uv.2
  have hne := hneqs uv huv
  rcases hab with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · rw [hu', GTermPattern.eval_metaVar] at hu
    rw [hv', GTermPattern.eval_metaVar] at hv
    rw [hu, hv]; exact hne
  · rw [hu', GTermPattern.eval_metaVar] at hu
    rw [hv', GTermPattern.eval_metaVar] at hv
    rw [← hu, ← hv] at hne
    exact fun h => hne h.symm

/-- Every two distinct metavariables of the list are known distinct. -/
def pairwiseDistinct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) : List TermMetaId → Bool
  | [] => true
  | a :: as => as.all (fun b => decide (a = b) || knownDistinct defs n neqs a b)
      && pairwiseDistinct defs n neqs as

theorem pairwiseDistinct_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs, T.normTerm (uv.1.eval tv) ≠ T.normTerm (uv.2.eval tv)) :
    ∀ ms : List TermMetaId, pairwiseDistinct defs n neqs ms = true →
      ∀ a ∈ ms, ∀ b ∈ ms, T.normTerm (tv a) = T.normTerm (tv b) → a = b := by
  intro ms
  induction ms with
  | nil => intro _ a ha; simp at ha
  | cons x xs ih =>
      intro h a ha b hb hab
      simp only [pairwiseDistinct, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at h
      obtain ⟨hx, hxs⟩ := h
      rcases List.mem_cons.mp ha with hax | hax <;> rcases List.mem_cons.mp hb with hbx | hbx
      · rw [hax, hbx]
      · subst hax
        rcases hx b hbx with h | h
        · exact h
        · exact absurd hab (knownDistinct_sound T tv hdefs n hneqs h)
      · subst hbx
        rcases hx a hax with h | h
        · exact h.symm
        · exact absurd hab.symm (knownDistinct_sound T tv hdefs n hneqs h)
      · exact ih hxs a hax b hbx hab

/-! ## The closer -/

/-- `l = r` (after substituting the definitions) cannot hold: both sides are over fresh
names only, pairwise known distinct, and the open comparison separates them. -/
def distinctClash (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (l r : Sig.GTermPattern) : Bool :=
  let l' := resolveN defs n l
  let r' := resolveN defs n r
  let ms := l'.metas ++ r'.metas
  l'.freshCeil == 0 && r'.freshCeil == 0 && ms.all (fresh.contains ·)
    && pairwiseDistinct defs n neqs ms.eraseDups && !openEq T l' r'

/-- Whether a term is an application. -/
def isApp : Sig.GTerm → Bool
  | .func _ _ => true
  | _ => false

/-- A sort condition (`isFresh p`, `isConst p`) that `p` cannot meet: after substituting the
definitions it is built over pairwise-distinct fresh names only, and its open normal form is
an application, which renaming the names never turns into an atom.  (Tamarin's unification
is sorted; this is the check that `'g'^~x` is not a fresh name.) -/
def openSortClash (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (c : GTermCondition Sig.toGTermSignature) : Bool :=
  let q := resolveN defs n (condPattern c)
  let ms := q.metas.eraseDups
  q.freshCeil == 0 && ms.all (fresh.contains ·) && pairwiseDistinct defs n neqs ms
    && isApp (T.normTerm (q.encodeMetas 0))

/-- **The distinct-names leaf closer.**  An equation, or a sort condition, that terms over
pairwise-distinct fresh names cannot satisfy. -/
def atomDistinctClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  registry.theory.openSubst &&
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    let neqs := negEqs ctx
    let fresh := freshMetasR defs n ctx
    ((ctxEqPairs registry.theory ctx).any fun ab =>
        distinctClash registry.theory defs n fresh neqs ab.1 ab.2)
      || (sortConds ctx).any (openSortClash registry.theory defs n fresh neqs)

theorem negEqs_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ uv ∈ negEqs ctx,
      registry.theory.normTerm (uv.1.eval tv) ≠ registry.theory.normTerm (uv.2.eval tv) := by
  intro uv huv
  simp only [negEqs, List.mem_filterMap] at huv
  obtain ⟨c, hc, hcuv⟩ := huv
  split at hcuv
  · cases hcuv
    have h := henv _ hc
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using h
  · simp at hcuv

/-- A sort condition's pattern that `openSortClash` accepts is not an atom. -/
theorem openSortClash_sound (T : GTheory Sig) (hs : T.openSubst = true)
    (tv : Sig.TermValuation) {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    {fresh : List TermMetaId} (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hneqs : ∀ uv ∈ neqs, T.normTerm (uv.1.eval tv) ≠ T.normTerm (uv.2.eval tv))
    {c : GTermCondition Sig.toGTermSignature}
    (h : openSortClash T defs n fresh neqs c = true) :
    ¬ IsAtomNorm T ((condPattern c).eval tv) := by
  simp only [openSortClash, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hq0, hall⟩, hpw⟩, happ⟩ := h
  set q := resolveN defs n (condPattern c)
  have hinj := pairwiseDistinct_sound T tv hdefs n hneqs _ hpw
  have hms : [q].flatMap (·.metas) = q.metas := by simp
  have hfr' : ∀ m ∈ [q].flatMap (·.metas), ∃ k, T.normTerm (tv m) = .fresh k := by
    rw [hms]
    exact fun m hm => hfresh m (hall m (List.mem_eraseDups.mpr hm))
  have hinj' : ∀ a ∈ [q].flatMap (·.metas), ∀ b ∈ [q].flatMap (·.metas),
      T.normTerm (tv a) = T.normTerm (tv b) → a = b := by
    rw [hms]
    exact fun a ha b hb => hinj a (List.mem_eraseDups.mpr ha) b (List.mem_eraseDups.mpr hb)
  obtain ⟨τ, hτ, hren⟩ := encode_rename T hs (ps := [q])
    (by intro r hr; simp only [List.mem_singleton] at hr; rw [hr]; exact hq0) tv hfr' hinj'
  have hres := resolveN_sound T tv hdefs n (condPattern c)
  intro hatom
  unfold IsAtomNorm at hatom
  rw [← hres] at hatom
  -- the value is an atom; so is the renamed atom, and normalization fixes it
  have hidem : T.normTerm (T.normTerm (q.eval tv)) = T.normTerm (q.eval tv) :=
    T.normTerm_idempotent _
  have henc := hren q (by simp) _ hidem
  obtain ⟨hfr, hcn⟩ := T.openAtoms_sound hs
  rcases hatom with hatom | hatom
  · obtain ⟨k, hk⟩ : ∃ k, T.normTerm (q.eval tv) = .fresh k := by
      revert hatom
      cases T.normTerm (q.eval tv) with
      | fresh k => intro _; exact ⟨k, rfl⟩
      | const _ => intro h; simp [GTerm.IsFresh] at h
      | func _ _ => intro h; simp [GTerm.IsFresh] at h
    rw [hk, GTerm.substFresh_fresh] at henc
    obtain ⟨j, hj⟩ := hτ k
    rw [hj, hfr] at henc
    rw [henc] at happ
    simp [isApp] at happ
  · obtain ⟨k, hk⟩ : ∃ k, T.normTerm (q.eval tv) = .const k := by
      revert hatom
      cases T.normTerm (q.eval tv) with
      | const k => intro _; exact ⟨k, rfl⟩
      | fresh _ => intro h; simp [GTerm.IsConst] at h
      | func _ _ => intro h; simp [GTerm.IsConst] at h
    rw [hk, GTerm.substFresh_const, hcn] at henc
    rw [henc] at happ
    simp [isApp] at happ

/-- **Soundness.** -/
theorem atomDistinctClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : atomDistinctClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [atomDistinctClash, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hchk
  obtain ⟨hs, hchk⟩ := hchk
  have hdefs := ctxDefs_sound registry henv
  have hneqs := negEqs_sound registry henv
  have hfr := freshMetasR_sound registry henv hdefs ((ctxDefs registry.theory ctx).length + 1)
  set defs := ctxDefs registry.theory ctx
  set n := defs.length + 1
  rcases hchk with ⟨ab, hab, hcl⟩ | ⟨c, hc, hcl⟩
  · simp only [distinctClash, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.contains_iff_mem, Bool.not_eq_true'] at hcl
    obtain ⟨⟨⟨⟨hl0, hr0⟩, hall⟩, hpw⟩, hne⟩ := hcl
    have hpair := ctxEqPairs_sound registry henv ab hab
    have hl := resolveN_sound registry.theory tv hdefs n ab.1
    have hr := resolveN_sound registry.theory tv hdefs n ab.2
    have hinj := pairwiseDistinct_sound registry.theory tv hdefs n hneqs _ hpw
    have := openEq_of_freshInjective registry.theory hs hl0 hr0 tv
      (fun m hm => hfr m (hall m hm))
      (fun a ha b hb => hinj a (List.mem_eraseDups.mpr ha) b (List.mem_eraseDups.mpr hb))
      (by rw [hl, hr]; exact hpair)
    rw [this] at hne
    exact Bool.noConfusion hne
  · apply openSortClash_sound registry.theory hs tv hdefs n hfr hneqs hcl
    simp only [sortConds, List.mem_filterMap] at hc
    obtain ⟨d, hd, hdc⟩ := hc
    split at hdc
    · rename_i cond
      cases hdc
      have hcond := henv _ hd
      cases c with
      | isFresh p =>
          simp only [Constraint.holds, GTermCondition.evalT] at hcond
          exact .inl hcond
      | isConst p =>
          simp only [Constraint.holds, GTermCondition.evalT] at hcond
          exact .inr hcond
    · simp at hdc

end TamaleanCore.Refutation.Checker
