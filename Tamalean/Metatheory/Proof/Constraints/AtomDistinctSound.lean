module

public import Tamalean.Engine.Proof.Constraints.AtomDistinct
public import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound

/-!
# Equations distinct fresh names cannot satisfy: the proofs

The soundness and exactness of the closer for an equation that distinct fresh names cannot satisfy.
The code they are about is in `AtomDistinct.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Equality modulo the theory is exact for distinct fresh names -/

/-- Encoding leaves a pattern alone under a replacement that fixes the encoding atoms, when
it mentions no fresh name. -/
theorem encodeMetas_substFresh_self (off : Nat) (ρ : Nat → Sig.GTerm) :
    ∀ p : Sig.GTermPattern, p.freshCeil = 0 →
      (∀ m ∈ p.metas, ρ (off + m.val) = .fresh (off + m.val)) →
      (p.encodeMetas off).substFresh ρ = p.encodeMetas off := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _ h
      simpa [GTermPattern.encodeMetas] using h m (by simp)
  | fresh n => intro h; simp [GTerm.freshCeil] at h
  | const c => intro _ _; rfl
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
          simp only [GTerm.freshCeil] at h
          omega
        · intro m hm
          exact hρ m (by
            simp only [GTermPattern.metas_func, List.mem_flatMap]
            exact ⟨a, ha, hm⟩)
      exact List.map_congr_left hid

/-- **The renaming.**  Under a valuation sending the metavariables of `ps` to fresh names,
distinct ones to distinct names, with no fresh name in `ps`, one renaming of fresh
atoms to fresh atoms carries every term normalizing like a `p ∈ ps` to `p`'s encoding, modulo
the theory: the valuation is an atom renaming, which `FreshSubstStable` lets us undo. -/
theorem encode_rename (T : GTheory Sig)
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
  have hstep := T.freshSubstStable τ _ _ (show T.normTerm ((p.encodeMetas 0).substFresh σ) =
      T.normTerm t by rw [hpσ, hnorm, ht])
  rw [hself] at hstep
  exact hstep

/-- **Exactness.**  If every metavariable of `p` and `q` denotes a fresh name, distinct ones
denote distinct names, and neither side mentions a fresh name, then `p` and `q`
denote equal terms modulo the theory only if the open comparison identifies them. -/
theorem openEq_of_freshInjective (T : GTheory Sig)
    {p q : Sig.GTermPattern} (hp : p.freshCeil = 0) (hq : q.freshCeil = 0)
    (tv : Sig.TermValuation)
    (hfresh : ∀ m ∈ p.metas ++ q.metas, ∃ n, T.normTerm (tv m) = .fresh n)
    (hinj : ∀ a ∈ p.metas ++ q.metas, ∀ b ∈ p.metas ++ q.metas,
      T.normTerm (tv a) = T.normTerm (tv b) → a = b)
    (heq : T.normTerm (p.eval tv) = T.normTerm (q.eval tv)) : openEq T p q = true := by
  have hms : [p, q].flatMap (·.metas) = p.metas ++ q.metas := by simp
  obtain ⟨τ, -, hτ⟩ := encode_rename T (ps := [p, q])
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> assumption) tv
    (by rw [hms]; exact hfresh) (by rw [hms]; exact hinj)
  have h1 := hτ p (by simp) (q.eval tv) heq.symm
  have h2 := hτ q (by simp) (q.eval tv) rfl
  simp only [openEq, decide_eq_true_eq, hp, hq, Nat.max_self]
  exact h1.trans h2.symm

/-- A pattern without metavariables is its own encoding, and its value under every valuation. -/
theorem encodeMetas_eq_eval_of_metas_nil (off : Nat) (tv : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, p.metas = [] → p.encodeMetas off = p.eval tv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; simp at h
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.encodeMetas_func, GTermPattern.eval_func]
      congr 1
      simp only [GTermPattern.metas_func, List.flatMap_eq_nil_iff] at h
      exact List.map_congr_left fun a ha => ih a ha (h a ha)

/-- **Exactness without metavariables.**  Two patterns without metavariables denote the same
terms under every valuation, which the open comparison normalizes as they are: they denote equal
terms modulo the theory only if it identifies them, whatever names they mention. -/
theorem openEq_of_metas_nil (T : GTheory Sig) {p q : Sig.GTermPattern}
    (hp : p.metas = []) (hq : q.metas = []) (tv : Sig.TermValuation)
    (heq : T.normTerm (p.eval tv) = T.normTerm (q.eval tv)) : openEq T p q = true := by
  simp only [openEq, decide_eq_true_eq]
  rw [encodeMetas_eq_eval_of_metas_nil _ tv p hp, encodeMetas_eq_eval_of_metas_nil _ tv q hq]
  exact heq

/-! ## Distinctness, read off the context -/

theorem freshMetas_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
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
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; exact absurd h (by simp [GTerm.IsFresh])
    | func _ _ => intro h; exact absurd h (by simp [GTerm.IsFresh])
  · simp at hcm

theorem freshMetasR_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (n : Nat) :
    ∀ m ∈ freshMetasR defs n ctx, ∃ k, registry.theory.normTerm (tv m) = .fresh k :=
  closeUnderDefs_sound registry.theory tv hdefs n
    (fun t => ∃ k, registry.theory.normTerm t = .fresh k)
    (fun _ _ h hk => h ▸ hk) (freshMetas_sound registry henv)

theorem pubMetas_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ m ∈ pubMetas ctx, ∃ c, registry.theory.normTerm (tv m) = .const c := by
  intro m hm
  simp only [pubMetas, List.mem_filterMap] at hm
  obtain ⟨c, hc, hcm⟩ := hm
  split at hcm
  · cases hcm
    have h := henv _ hc
    simp only [Constraint.holds, GTermCondition.evalT, GTermPattern.eval_metaVar] at h
    revert h
    cases registry.theory.normTerm (tv m) with
    | metaVar e => exact e.elim
    | const s => intro _; exact ⟨s, rfl⟩
    | fresh _ => intro h; exact absurd h (by simp [GTerm.IsConst])
    | func _ _ => intro h; exact absurd h (by simp [GTerm.IsConst])
  · simp at hcm

theorem pubMetasR_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (n : Nat) :
    ∀ m ∈ pubMetasR defs n ctx, ∃ c, registry.theory.normTerm (tv m) = .const c :=
  closeUnderDefs_sound registry.theory tv hdefs n
    (fun t => ∃ c, registry.theory.normTerm t = .const c)
    (fun _ _ h hk => h ▸ hk) (pubMetas_sound registry henv)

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

theorem negEqs_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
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
theorem openSortClash_sound (T : GTheory Sig)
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
  obtain ⟨τ, hτ, hren⟩ := encode_rename T (ps := [q])
    (by intro r hr; simp only [List.mem_singleton] at hr; rw [hr]; exact hq0) tv hfr' hinj'
  have hres := resolveN_sound T tv hdefs n (condPattern c)
  intro hatom
  unfold IsAtomNorm at hatom
  rw [← hres] at hatom
  -- the value is an atom; so is the renamed atom, and normalization fixes it
  have hidem : T.normTerm (T.normTerm (q.eval tv)) = T.normTerm (q.eval tv) :=
    T.normTerm_idempotent _
  have henc := hren q (by simp) _ hidem
  obtain ⟨hfr, hcn⟩ := T.atomsFixed
  rcases hatom with hatom | hatom
  · obtain ⟨k, hk⟩ : ∃ k, T.normTerm (q.eval tv) = .fresh k := by
      revert hatom
      cases T.normTerm (q.eval tv) with
      | metaVar e => exact e.elim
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
      | metaVar e => exact e.elim
      | const k => intro _; exact ⟨k, rfl⟩
      | fresh _ => intro h; simp [GTerm.IsConst] at h
      | func _ _ => intro h; simp [GTerm.IsConst] at h
    rw [hk, GTerm.substFresh_const, hcn] at henc
    rw [henc] at happ
    simp [isApp] at happ

/-- A sort condition's pattern that `openSortSplit` accepts is not an atom: the two cases of a split
cover every valuation, which sends the two metavariables to one name or to two. -/
theorem openSortSplit_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {fresh : List TermMetaId} (hfresh : ∀ m ∈ fresh, ∃ k, T.normTerm (tv m) = .fresh k)
    (c : GTermCondition Sig.toGTermSignature) (k : Nat) :
    ∀ {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
      {neqs : List (Sig.GTermPattern × Sig.GTermPattern)},
      (∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) →
      (∀ uv ∈ neqs, T.normTerm (uv.1.eval tv) ≠ T.normTerm (uv.2.eval tv)) →
      openSortSplit T defs n fresh neqs c k = true →
      ¬ IsAtomNorm T ((condPattern c).eval tv) := by
  induction k with
  | zero =>
      intro defs n neqs hdefs hneqs h
      exact openSortClash_sound T tv hdefs n hfresh hneqs h
  | succ k ih =>
      intro defs n neqs hdefs hneqs h
      simp only [openSortSplit, Bool.or_eq_true] at h
      rcases h with h | h
      · exact openSortClash_sound T tv hdefs n hfresh hneqs h
      · split at h
        · rename_i a b _
          simp only [Bool.and_eq_true] at h
          -- one name or two
          by_cases hab : T.normTerm (tv a) = T.normTerm (tv b)
          · exact ih (List.forall_mem_cons.mpr ⟨by simpa using hab, hdefs⟩) hneqs h.1
          · exact ih hdefs (List.forall_mem_cons.mpr ⟨by simpa using hab, hneqs⟩) h.2
        · simp at h

/-- **Soundness.** -/
theorem atomDistinctClash_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : atomDistinctClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  simp only [atomDistinctClash, Bool.or_eq_true, List.any_eq_true] at hchk
  have hdefs := ctxDefs_sound registry henv
  have hneqs := negEqs_sound registry henv
  have hfr := freshMetasR_sound registry henv hdefs ((ctxDefs registry.theory ctx).length + 1)
  set defs := ctxDefs registry.theory ctx
  set n := defs.length + 1
  rcases hchk with ⟨ab, hab, hcl⟩ | ⟨c, hc, hcl⟩
  · simp only [distinctClash, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      List.contains_iff_mem, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hcl
    obtain ⟨⟨⟨hside, hall⟩, hpw⟩, hne⟩ := hcl
    have hpair := ctxEqPairs_sound registry henv ab hab
    have hl := resolveN_sound registry.theory tv hdefs n ab.1
    have hr := resolveN_sound registry.theory tv hdefs n ab.2
    have hinj := pairwiseDistinct_sound registry.theory tv hdefs n hneqs _ hpw
    have : openEq registry.theory (resolveN defs n ab.1) (resolveN defs n ab.2) = true := by
      rcases hside with ⟨hlm, hrm⟩ | ⟨hl0, hr0⟩
      · -- no metavariable: the two values, compared as they are
        exact openEq_of_metas_nil registry.theory hlm hrm tv (by rw [hl, hr]; exact hpair)
      · exact openEq_of_freshInjective registry.theory hl0 hr0 tv
          (fun m hm => hfr m (hall m hm))
          (fun a ha b hb => hinj a (List.mem_eraseDups.mpr ha) b (List.mem_eraseDups.mpr hb))
          (by rw [hl, hr]; exact hpair)
    rw [this] at hne
    exact Bool.noConfusion hne
  · apply openSortSplit_sound registry.theory tv hfr c _ hdefs hneqs hcl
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

end Tamalean.Metatheory.Refutation.Checker
