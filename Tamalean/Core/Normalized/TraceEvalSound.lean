import Tamalean.Engine.Normalized.TraceEval
import Tamalean.Core.Normalized.TraceFormula

/-!
# Evaluating a formula on a concrete trace: soundness

`evalG_sound`: when the evaluator of `TraceEval.lean` decides a formula on the labels of a detailed
trace, its value is the formula's value on the trace, as `NNFFormula.evalT` reads it.  The two
facts behind it:

* **the candidates are complete** (`mem_cands_of_posGuards`, `mem_cands_of_negGuards`): when a
  guarded formula holds (or fails) at a normalized value of its variable, that value is among the
  candidates.  The variable sits at an argument-wise position of its guard, and normalization
  commutes with the symbols on the path to it (`GTheory.argwise_sound`), so the normal form of the
  guard has the value itself at that position (`termAt?_argwisePath`).  A guard that reads a
  variable `y` bound inside runs through `y`'s own guards, which do not read `y` or the guarded
  variable, so they admit `y`'s value whatever the quantifier gives it (`mem_cands_subst`);
* **the time candidates are complete** (`admits_of_posTimeGuards`, `admits_of_negTimeGuards`):
  when a time-guarded formula holds (or fails), a guard admits its time point's position: an
  action the positions of the trace, an equality the position of the other time point.  A guard
  that runs through a time point `j` bound inside is replaced by `j`'s own guards, which do not
  mention `j`, so they admit `j`'s position whatever value the quantifier gives it
  (`admits_subst`).
-/

namespace Tamalean.Core.TraceEval

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The labels of a trace -/

/-- The labels of a detailed trace: each step's actions, normalized (`GStep.label`, as a list). -/
def labelsOf (dt : GDetailedTrace Sig) : Labels Sig :=
  dt.map fun st => st.lawfulRule.rule.actions.map (·.evalT st.theory st.valuation)

@[simp] theorem length_labelsOf (dt : GDetailedTrace Sig) : (labelsOf dt).length = dt.length := by
  simp [labelsOf]

/-- An action occurs at a position of the trace exactly when it is in the label there. -/
theorem actionAtIdx_iff (dt : GDetailedTrace Sig) (a : GAction Sig) (k : Nat) :
    dt.actionAtIdx a k ↔ ∃ l, (labelsOf dt)[k]? = some l ∧ a ∈ l := by
  constructor
  · rintro ⟨hk, ha⟩
    refine ⟨_, by rw [labelsOf, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some],
      ?_⟩
    simpa [GStep.label] using ha
  · rintro ⟨l, hl, ha⟩
    simp only [labelsOf, List.getElem?_map] at hl
    cases hk : dt[k]? with
    | none => simp [hk] at hl
    | some st =>
        simp only [hk, Option.map_some, Option.some.injEq] at hl
        obtain ⟨hlt, hst⟩ := List.getElem?_eq_some_iff.mp hk
        refine ⟨hlt, ?_⟩
        rw [hst]
        simpa [GStep.label, ← hl] using ha

/-- An atom, decided on the labels, is the atom on the trace. -/
theorem atomB_iff (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) (a : FormulaAtom Sig) :
    atomB T (labelsOf dt) tv iv a = true ↔ a.evalT T dt tv iv := by
  cases a with
  | action A i =>
      simp only [atomB, FormulaAtom.evalT, actionAtIdx_iff]
      cases h : (labelsOf dt)[iv i]? with
      | none => simp
      | some l => simp
  | tLt i j => simp [atomB, FormulaAtom.evalT]
  | tEq i j => simp [atomB, FormulaAtom.evalT]
  | mEq a b => simp [atomB, FormulaAtom.evalT, GTheory.TermEq]

/-! ## Positions: normalization keeps an argument-wise position -/

section Positions

variable {TSig : GTermSignature}

theorem argwisePathList_some (argwise : TSig.FunSym → Bool) (x : TermMetaId) :
    ∀ (ps : List (GTermPattern TSig)) (n : Nat) (π : List Nat),
      argwisePathList argwise x n ps = some π →
        ∃ j p ρ, π = (n + j) :: ρ ∧ ps[j]? = some p ∧ argwisePath? argwise x p = some ρ
  | [], n, π, h => by simp [argwisePathList] at h
  | p :: ps, n, π, h => by
      rw [argwisePathList] at h
      split at h
      · rename_i ρ hρ
        simp only [Option.some.injEq] at h
        exact ⟨0, p, ρ, by simp [← h], by simp, hρ⟩
      · obtain ⟨j, q, ρ, rfl, hq, hρ⟩ := argwisePathList_some argwise x ps (n + 1) π h
        exact ⟨j + 1, q, ρ, by simp [Nat.add_assoc, Nat.add_comm 1 j], by simpa using hq, hρ⟩

end Positions

/-- **The position of a variable survives normalization**: at an argument-wise path to `x` in
`p`, the normal form of `p` has the normal form of `x`'s value. -/
theorem termAt?_argwisePath (T : GTheory Sig) (x : TermMetaId) (tv : Sig.TermValuation) :
    ∀ (p : Sig.GTermPattern) (π : List Nat), argwisePath? T.argwise x p = some π →
      termAt? (T.normTerm (p.eval tv)) π = some (T.normTerm (tv x)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro π h
      rw [argwisePath?] at h
      split_ifs at h with hy
      subst hy
      simp only [Option.some.injEq] at h
      subst h
      rfl
  | concrete t => intro π h; simp [argwisePath?] at h
  | func f args ih =>
      intro π h
      rw [argwisePath?] at h
      split_ifs at h with hf
      obtain ⟨j, q, ρ, rfl, hq, hρ⟩ := argwisePathList_some T.argwise x args 0 π h
      rw [GTermPattern.eval_func, T.argwise_sound f hf, Nat.zero_add, termAt?]
      have hmem : q ∈ args := List.mem_of_getElem? hq
      simp only [List.map_map, List.getElem?_map, hq, Option.map_some, Function.comp_apply]
      exact ih q hmem ρ hρ

/-- The same, in an action pattern. -/
theorem actionTermAt?_actionPath (T : GTheory Sig) (x : TermMetaId) (tv : Sig.TermValuation)
    (A : GActionPattern Sig) (π : List Nat) (h : actionPath? T.argwise x A = some π) :
    actionTermAt? (A.evalT T tv) π = some (T.normTerm (tv x)) := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [actionPath?, Option.map_eq_some_iff] at h
      obtain ⟨ρ, hρ, rfl⟩ := h
      simp only [GActionPattern.evalT, T.normAction_eq, GActionPattern.eval, GAction.mapTerms,
        actionTermAt?]
      exact termAt?_argwisePath T x tv t ρ hρ
  | ProtoAction a args =>
      simp only [actionPath?] at h
      obtain ⟨j, q, ρ, rfl, hq, hρ⟩ := argwisePathList_some T.argwise x args 0 π h
      simp only [GActionPattern.evalT, T.normAction_eq, GActionPattern.eval, GAction.mapTerms,
        Nat.zero_add, actionTermAt?, List.map_map, List.getElem?_map, hq, Option.map_some,
        Function.comp_apply]
      exact termAt?_argwisePath T x tv q ρ hρ

theorem sameHead_evalT (T : GTheory Sig) (A : GActionPattern Sig) (tv : Sig.TermValuation) :
    sameHead A (A.evalT T tv) = true := by
  cases A <;> simp [sameHead, GActionPattern.evalT, T.normAction_eq, GActionPattern.eval,
    GAction.mapTerms]

/-! ## The candidates are complete -/

theorem preferGuards_eq {ga gb : Option (List (Guard Sig))} {gs : List (Guard Sig)}
    (h : preferGuards ga gb = some gs) : ga = some gs ∨ gb = some gs := by
  unfold preferGuards at h
  split at h
  · split_ifs at h <;> simp_all
  · simp_all
  · simp_all

/-- An action guard admits the value at its position in every label action of the trace. -/
theorem mem_cands_action (T : GTheory Sig) (dt : GDetailedTrace Sig) (x : TermMetaId)
    (tv tv₀ : Sig.TermValuation) (iv : TimeValuation) (A : GActionPattern Sig) (i : TimeMetaId)
    (π : List Nat) (hπ : actionPath? T.argwise x A = some π) (hx : T.normTerm (tv x) = tv x)
    (h : (FormulaAtom.action A i).evalT T dt tv iv) :
    tv x ∈ (Guard.action A π).cands T (labelsOf dt) tv₀ := by
  simp only [FormulaAtom.evalT, actionAtIdx_iff] at h
  obtain ⟨l, hl, ha⟩ := h
  simp only [Guard.cands, List.mem_flatMap, List.mem_filterMap]
  refine ⟨l, List.mem_of_getElem? hl, A.evalT T tv, ha, ?_⟩
  simp only [sameHead_evalT, ↓reduceIte, actionTermAt?_actionPath T x tv A π hπ, hx]

theorem fixedB_spec {x : TermMetaId} {bound : List TermMetaId} {s : Sig.GTermPattern}
    (h : fixedB x bound s = true) : ∀ z ∈ s.metas, z ≠ x ∧ z ∉ bound := by
  intro z hz
  simpa using List.all_eq_true.mp h z hz

/-- An equality guard admits the value at its position in the normal form of its fixed side. -/
theorem mem_cands_eqGuard (T : GTheory Sig) (dt : GDetailedTrace Sig) (x : TermMetaId)
    (bound : List TermMetaId) (tv tv₀ : Sig.TermValuation) (a b : Sig.GTermPattern)
    (gs : List (Guard Sig)) (hg : eqGuard T x bound a b = some gs)
    (hagree : ∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) (hx : T.normTerm (tv x) = tv x)
    (h : T.normTerm (a.eval tv) = T.normTerm (b.eval tv)) :
    tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  -- the fixed side evaluates alike under `tv` and `tv₀`
  have side : ∀ (p : List Nat) (s q : Sig.GTermPattern),
      argwisePath? T.argwise x q = some p → fixedB x bound s = true →
      T.normTerm (q.eval tv) = T.normTerm (s.eval tv) →
      tv x ∈ [Guard.eq p s].flatMap (Guard.cands T (labelsOf dt) tv₀) := by
    intro p s q hp hs he
    have hs₀ : s.eval tv₀ = s.eval tv := GTermPattern.eval_congr s fun z hz => by
      obtain ⟨hzx, hzb⟩ := fixedB_spec hs z hz
      exact (hagree z hzb hzx).symm
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Guard.cands, hs₀, ← he,
      termAt?_argwisePath T x tv q p hp, hx, Option.toList_some, List.mem_singleton]
  unfold eqGuard at hg
  cases hpa : argwisePath? T.argwise x a with
  | some p =>
      by_cases hfb : fixedB x bound b = true
      · simp only [hpa, hfb, ↓reduceIte, Option.some.injEq] at hg
        subst hg; exact side p b a hpa hfb h
      · cases hpb : argwisePath? T.argwise x b with
        | some q =>
            by_cases hfa : fixedB x bound a = true
            · simp only [hpa, hpb, hfb, hfa, ↓reduceIte, Option.some.injEq,
                Bool.false_eq_true] at hg
              subst hg; exact side q a b hpb hfa h.symm
            · simp [hpa, hpb, hfb, hfa] at hg
        | none => simp [hpa, hpb, hfb] at hg
  | none =>
      cases hpb : argwisePath? T.argwise x b with
      | some q =>
          by_cases hfa : fixedB x bound a = true
          · simp only [hpa, hpb, hfa, ↓reduceIte, Option.some.injEq] at hg
            subst hg; exact side q a b hpb hfa h.symm
          · simp [hpa, hpb, hfa] at hg
      | none => simp [hpa, hpb] at hg

/-- A guard admits the same values under two valuations that agree on the variables it reads. -/
theorem Guard.cands_congr (T : GTheory Sig) (L : Labels Sig) :
    ∀ (g : Guard Sig) (tv tv' : Sig.TermValuation), (∀ z, g.reads z = true → tv z = tv' z) →
      g.cands T L tv = g.cands T L tv'
  | .action _ _, _, _, _ => rfl
  | .eq p s, tv, tv', h => by
      simp only [Guard.cands]
      rw [GTermPattern.eval_congr s fun z hz => h z (by simp [Guard.reads, hz])]
  | .through y hg g, tv, tv', h => by
      simp only [Guard.cands]
      rw [Guard.cands_congr T L hg tv tv' fun z hz => h z (by simp [Guard.reads, hz])]
      congr 1
      funext c
      refine Guard.cands_congr T L g _ _ fun z hz => ?_
      by_cases hzy : z = y
      · simp [TermValuation.set, hzy]
      · simp only [TermValuation.set, hzy, ↓reduceIte]
        exact h z (by simp [Guard.reads, hz, Ne.symm hzy])

/-- **Through a variable bound inside**: when the guards `gs` admit `v` with `y` at `c`, and the
guards `hs` of `y` admit `c`, then `gs` with `y` at each value `hs` admits admit `v`. -/
theorem mem_cands_subst (T : GTheory Sig) (L : Labels Sig) {y : TermMetaId}
    {hs gs : List (Guard Sig)} {tv : Sig.TermValuation} {c v : Sig.GTerm}
    (hv : v ∈ gs.flatMap (Guard.cands T L (tv.set y c)))
    (hc : c ∈ hs.flatMap (Guard.cands T L tv)) :
    v ∈ (Guard.subst y hs gs).flatMap (Guard.cands T L tv) := by
  obtain ⟨g, hg, hvg⟩ := List.mem_flatMap.mp hv
  obtain ⟨h, hh, hch⟩ := List.mem_flatMap.mp hc
  simp only [Guard.subst, List.flatMap_assoc, List.mem_flatMap]
  refine ⟨g, hg, ?_⟩
  by_cases hr : g.reads y = true
  · refine ⟨.through y h g, by simp [Guard.substOne, hr, hh], ?_⟩
    simp only [Guard.cands, List.mem_flatMap]
    exact ⟨c, hch, hvg⟩
  · refine ⟨g, by simp [Guard.substOne, hr], ?_⟩
    rwa [Guard.cands_congr T L g tv (tv.set y c) fun z hz => by
      have hzy : z ≠ y := fun e => hr (e ▸ hz)
      simp [TermValuation.set, hzy]]

/-- **Completeness of the candidates for `∃`**: when `φ` holds at a normalized value of `x`, the
value is admitted by one of the guards `posGuards` finds. -/
theorem mem_cands_of_posGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (x : TermMetaId) (bound : List TermMetaId) (gs : List (Guard Sig))
      (tv tv₀ : Sig.TermValuation) (iv : TimeValuation),
      posGuards T x bound φ = some gs → (∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) →
      T.normTerm (tv x) = tv x → φ.evalT T dt tv iv →
      tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  intro φ
  induction φ with
  | tt => intro x bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | ff => intro x bound gs tv tv₀ iv _ _ _ h; exact absurd h (by simp [NNFFormula.evalT])
  | atom pos a =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      cases pos <;> cases a <;> simp only [posGuards, reduceCtorEq] at hg
      case true.action A i =>
        obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hg
        simpa using mem_cands_action T dt x tv tv₀ iv A i π hπ hx h
      case true.mEq a b =>
        exact mem_cands_eqGuard T dt x bound tv tv₀ a b gs hg hagree hx h
  | and a b iha ihb =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      rcases preferGuards_eq hg with hg | hg
      · exact iha x bound gs tv tv₀ iv hg hagree hx h.1
      · exact ihb x bound gs tv tv₀ iv hg hagree hx h.2
  | or a b iha ihb =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      simp only [posGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
      rw [List.flatMap_append, List.mem_append]
      rcases h with h | h
      · exact Or.inl (iha x bound ga tv tv₀ iv hga hagree hx h)
      · exact Or.inr (ihb x bound gb tv tv₀ iv hgb hagree hx h)
  | allM s y body ih => intro x bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | exM s y body ih =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      simp only [posGuards] at hg
      split_ifs at hg with hyx
      obtain ⟨t, -, ht⟩ := h
      have hset : (tv.set y (T.normTerm t)) x = tv x := by
        simp [TermValuation.set, Ne.symm hyx]
      rw [← hset]
      split at hg
      · rename_i gs' hgs'
        simp only [Option.some.injEq] at hg; subst hg
        refine ih x (y :: bound) gs' _ tv₀ iv hgs' (fun z hz hzx => ?_) (by rw [hset]; exact hx)
          ht
        have hzy : z ≠ y := fun e => hz (by simp [e])
        simp only [TermValuation.set, hzy, ↓reduceIte]
        exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) hzx
      · -- through `y`: `x`'s guards with `y` at its value, and `y`'s guards without `x`
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hg
        obtain ⟨ga, hga, hs, hhs, rfl⟩ := hg
        have hxa := ih x bound ga _ (tv₀.set y (T.normTerm t)) iv hga (fun z hz hzx => by
            by_cases hzy : z = y
            · simp [TermValuation.set, hzy]
            · simp only [TermValuation.set, hzy, ↓reduceIte]
              exact hagree z hz hzx)
          (by rw [hset]; exact hx) ht
        have hyh := ih y (x :: bound) hs _ tv₀ iv hhs (fun z hz hzy => by
            simp only [TermValuation.set, hzy, ↓reduceIte]
            exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) (fun e => hz (by simp [e])))
          (by simp [TermValuation.set, T.normTerm_idempotent]) ht
        simp only [TermValuation.set, ↓reduceIte] at hyh
        exact mem_cands_subst T _ hxa hyh
  | allT i body ih => intro x bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | exT i body ih =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      obtain ⟨k, hk⟩ := h
      exact ih x bound gs tv tv₀ _ hg hagree hx hk

/-- **Completeness of the candidates for `∀`**: when `φ` fails at a normalized value of `x`, the
value is admitted by one of the guards `negGuards` finds. -/
theorem mem_cands_of_negGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (x : TermMetaId) (bound : List TermMetaId) (gs : List (Guard Sig))
      (tv tv₀ : Sig.TermValuation) (iv : TimeValuation),
      negGuards T x bound φ = some gs → (∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) →
      T.normTerm (tv x) = tv x → ¬ φ.evalT T dt tv iv →
      tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  intro φ
  induction φ with
  | tt => intro x bound gs tv tv₀ iv _ _ _ h; exact absurd trivial h
  | ff => intro x bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | atom pos a =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      cases pos <;> cases a <;> simp only [negGuards, reduceCtorEq] at hg
      case false.action A i =>
        obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hg
        simp only [NNFFormula.evalT, not_not] at h
        simpa using mem_cands_action T dt x tv tv₀ iv A i π hπ hx h
      case false.mEq a b =>
        simp only [NNFFormula.evalT, not_not, FormulaAtom.evalT, GTheory.TermEq] at h
        exact mem_cands_eqGuard T dt x bound tv tv₀ a b gs hg hagree hx h
  | or a b iha ihb =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      simp only [NNFFormula.evalT, not_or] at h
      rcases preferGuards_eq hg with hg | hg
      · exact iha x bound gs tv tv₀ iv hg hagree hx h.1
      · exact ihb x bound gs tv tv₀ iv hg hagree hx h.2
  | and a b iha ihb =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      simp only [negGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
      rw [List.flatMap_append, List.mem_append]
      simp only [NNFFormula.evalT, not_and_or] at h
      rcases h with h | h
      · exact Or.inl (iha x bound ga tv tv₀ iv hga hagree hx h)
      · exact Or.inr (ihb x bound gb tv tv₀ iv hgb hagree hx h)
  | exM s y body ih => intro x bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | allM s y body ih =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      simp only [negGuards] at hg
      split_ifs at hg with hyx
      simp only [NNFFormula.evalT, not_forall] at h
      obtain ⟨t, -, ht⟩ := h
      have hset : (tv.set y (T.normTerm t)) x = tv x := by
        simp [TermValuation.set, Ne.symm hyx]
      rw [← hset]
      split at hg
      · rename_i gs' hgs'
        simp only [Option.some.injEq] at hg; subst hg
        refine ih x (y :: bound) gs' _ tv₀ iv hgs' (fun z hz hzx => ?_) (by rw [hset]; exact hx)
          ht
        have hzy : z ≠ y := fun e => hz (by simp [e])
        simp only [TermValuation.set, hzy, ↓reduceIte]
        exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) hzx
      · -- through `y`: `x`'s guards with `y` at its value, and `y`'s guards without `x`
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hg
        obtain ⟨ga, hga, hs, hhs, rfl⟩ := hg
        have hxa := ih x bound ga _ (tv₀.set y (T.normTerm t)) iv hga (fun z hz hzx => by
            by_cases hzy : z = y
            · simp [TermValuation.set, hzy]
            · simp only [TermValuation.set, hzy, ↓reduceIte]
              exact hagree z hz hzx)
          (by rw [hset]; exact hx) ht
        have hyh := ih y (x :: bound) hs _ tv₀ iv hhs (fun z hz hzy => by
            simp only [TermValuation.set, hzy, ↓reduceIte]
            exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) (fun e => hz (by simp [e])))
          (by simp [TermValuation.set, T.normTerm_idempotent]) ht
        simp only [TermValuation.set, ↓reduceIte] at hyh
        exact mem_cands_subst T _ hxa hyh
  | exT i body ih => intro x bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | allT i body ih =>
      intro x bound gs tv tv₀ iv hg hagree hx h
      simp only [NNFFormula.evalT, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact ih x bound gs tv tv₀ _ hg hagree hx hk

/-! ## Time quantifiers range over the positions their guards admit -/

/-- The guard admits the position `k`, on a trace of length `n`, with the time points at `iv`. -/
def TimeGuard.Admits (n : Nat) (iv : TimeValuation) (k : Nat) : TimeGuard → Prop
  | .trace => k < n
  | .eq j => k = iv j

/-- The guard mentions no time point of `vs`. -/
def TimeGuard.Avoids (vs : List TimeMetaId) : TimeGuard → Prop
  | .trace => True
  | .eq j => j ∉ vs

theorem TimeGuard.Avoids.mono {vs ws : List TimeMetaId} {g : TimeGuard} (h : g.Avoids vs)
    (hws : ∀ v ∈ ws, v ∈ vs) : g.Avoids ws := by
  cases g with
  | trace => trivial
  | eq j => exact fun hj => h (hws j hj)

/-- A guard that does not mention `j` admits the same positions whatever `j`'s. -/
theorem TimeGuard.admits_set {n : Nat} {iv : TimeValuation} {k m : Nat} {j : TimeMetaId}
    {vs : List TimeMetaId} {g : TimeGuard} (h : g.Avoids vs) (hj : j ∈ vs) :
    g.Admits n (iv.set j m) k ↔ g.Admits n iv k := by
  cases g with
  | trace => rfl
  | eq l =>
      have hl : l ≠ j := fun e => h (e ▸ hj)
      simp [TimeGuard.Admits, TimeValuation.set, hl]

/-- A position a guard admits is among the candidates. -/
theorem mem_timeCands {n : Nat} {iv : TimeValuation} {k : Nat} {gs : List TimeGuard}
    {g : TimeGuard} (hg : g ∈ gs) (h : g.Admits n iv k) : k ∈ timeCands n iv gs := by
  cases g with
  | trace =>
      have : gs.any TimeGuard.isTrace = true := List.any_eq_true.mpr ⟨_, hg, rfl⟩
      simp only [timeCands, this, ↓reduceIte, List.mem_append, List.mem_range]
      exact Or.inl h
  | eq j =>
      simp only [timeCands, List.mem_append, List.mem_filterMap]
      exact Or.inr ⟨_, hg, by simp [TimeGuard.Admits] at h; simp [TimeGuard.point?, h]⟩

theorem preferTimeGuards_eq {ga gb : Option (List TimeGuard)} {gs : List TimeGuard}
    (h : preferTimeGuards ga gb = some gs) : ga = some gs ∨ gb = some gs := by
  unfold preferTimeGuards at h
  split at h
  · split_ifs at h <;> simp_all
  · simp_all
  · simp_all

theorem tEqGuard_avoids {i : TimeMetaId} {avoid : List TimeMetaId} {a b : TimeMetaId}
    {gs : List TimeGuard} (h : tEqGuard i avoid a b = some gs) :
    ∀ g ∈ gs, g.Avoids (i :: avoid) := by
  unfold tEqGuard at h
  split_ifs at h with h₁ h₂ <;> simp only [Option.some.injEq] at h <;> subst h <;>
    simp_all [TimeGuard.Avoids]

theorem tEqGuard_admits {i : TimeMetaId} {avoid : List TimeMetaId} {a b : TimeMetaId}
    {gs : List TimeGuard} {n : Nat} {iv : TimeValuation} (h : tEqGuard i avoid a b = some gs)
    (he : iv a = iv b) : ∃ g ∈ gs, g.Admits n iv (iv i) := by
  unfold tEqGuard at h
  split_ifs at h with h₁ h₂ <;> simp only [Option.some.injEq] at h <;> subst h
  · exact ⟨_, List.mem_singleton_self _, by simp [TimeGuard.Admits, ← h₁.1, he]⟩
  · exact ⟨_, List.mem_singleton_self _, by simp [TimeGuard.Admits, ← h₂.1, he]⟩

theorem subst_avoids {j : TimeMetaId} {hs gs : List TimeGuard} {vs : List TimeMetaId}
    (hgs : ∀ g ∈ gs, g.Avoids vs) (hhs : ∀ h ∈ hs, h.Avoids vs) :
    ∀ g ∈ TimeGuard.subst j hs gs, g.Avoids vs := by
  intro g hg
  simp only [TimeGuard.subst, List.mem_flatMap] at hg
  obtain ⟨g', hg', hmem⟩ := hg
  cases g' with
  | trace =>
      simp only [TimeGuard.substOne, List.mem_singleton] at hmem; subst hmem; trivial
  | eq k =>
      simp only [TimeGuard.substOne] at hmem
      split_ifs at hmem
      · exact hhs g hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact hgs _ hg'

/-- **Through a time point bound inside**: when the guards `gs` admit `i`'s position at a value
`m` of `j`, and `j`'s guards `hs`, which do not mention `j`, admit `m`, then `gs` with `j`'s
equality replaced by `hs` admit `i`'s position whatever `j`'s. -/
theorem admits_subst {n : Nat} {iv : TimeValuation} {k m : Nat} {j : TimeMetaId}
    {vs : List TimeMetaId} {gs hs : List TimeGuard} (hj : j ∈ vs) (hhs : ∀ h ∈ hs, h.Avoids vs)
    (hg : ∃ g ∈ gs, g.Admits n (iv.set j m) k) (hh : ∃ h ∈ hs, h.Admits n (iv.set j m) m) :
    ∃ g ∈ TimeGuard.subst j hs gs, g.Admits n iv k := by
  obtain ⟨g, hg, hgk⟩ := hg
  cases g with
  | trace => exact ⟨.trace, List.mem_flatMap.mpr ⟨_, hg, by simp [TimeGuard.substOne]⟩, hgk⟩
  | eq l =>
      by_cases hl : l = j
      · subst hl
        obtain ⟨h, hh, hhm⟩ := hh
        have hkm : k = m := by simpa [TimeGuard.Admits, TimeValuation.set] using hgk
        subst hkm
        exact ⟨h, List.mem_flatMap.mpr ⟨_, hg, by simpa [TimeGuard.substOne] using hh⟩,
          (TimeGuard.admits_set (hhs h hh) hj).mp hhm⟩
      · exact ⟨.eq l, List.mem_flatMap.mpr ⟨_, hg, by simp [TimeGuard.substOne, hl]⟩,
          by simpa [TimeGuard.Admits, TimeValuation.set, hl] using hgk⟩

/-- The guards `posTimeGuards` finds mention neither the time point nor one of `avoid`. -/
theorem posTimeGuards_avoids :
    ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (avoid : List TimeMetaId) (gs : List TimeGuard),
      posTimeGuards i avoid φ = some gs → ∀ g ∈ gs, g.Avoids (i :: avoid) := by
  intro φ
  induction φ with
  | tt => intro i avoid gs h; simp [posTimeGuards] at h
  | ff => intro i avoid gs h; simp only [posTimeGuards, Option.some.injEq] at h; simp [← h]
  | atom pos a =>
      intro i avoid gs h
      cases pos <;> cases a <;> simp only [posTimeGuards, reduceCtorEq] at h
      case true.action A j =>
        split_ifs at h; simp only [Option.some.injEq] at h; subst h; simp [TimeGuard.Avoids]
      case true.tEq a b => exact tEqGuard_avoids h
  | and a b iha ihb =>
      intro i avoid gs h
      rcases preferTimeGuards_eq h with h | h
      · exact iha i avoid gs h
      · exact ihb i avoid gs h
  | or a b iha ihb =>
      intro i avoid gs h
      simp only [posTimeGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact iha i avoid ga hga g hg
      · exact ihb i avoid gb hgb g hg
  | exM s y body ih => intro i avoid gs h; exact ih i avoid gs h
  | allM s y body ih =>
      intro i avoid gs h
      cases s <;> simp only [posTimeGuards, reduceCtorEq] at h
      exact ih i avoid gs h
  | exT j body ih =>
      intro i avoid gs h
      simp only [posTimeGuards] at h
      split_ifs at h with hji
      split at h
      · rename_i gs' hgs'
        simp only [Option.some.injEq] at h; subst h
        exact fun g hg => (ih i (j :: avoid) gs' hgs' g hg).mono (by simp_all)
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨ga, hga, hs, hhs, rfl⟩ := h
        exact subst_avoids (ih i avoid ga hga)
          (fun g hg => (ih j (i :: avoid) hs hhs g hg).mono (by simp_all))
  | allT j body ih =>
      intro i avoid gs h
      simp only [posTimeGuards] at h
      split_ifs at h with hji
      exact fun g hg => (ih i (j :: avoid) gs h g hg).mono (by simp_all)

/-- **The guards of a time point are complete for `∃`**: when `φ` holds, its guards admit `i`'s
position. -/
theorem admits_of_posTimeGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (avoid : List TimeMetaId) (gs : List TimeGuard)
      (tv : Sig.TermValuation) (iv : TimeValuation),
      posTimeGuards i avoid φ = some gs → φ.evalT T dt tv iv →
        ∃ g ∈ gs, g.Admits dt.length iv (iv i) := by
  intro φ
  induction φ with
  | tt => intro i avoid gs tv iv h; simp [posTimeGuards] at h
  | ff => intro i avoid gs tv iv _ he; exact absurd he (by simp [NNFFormula.evalT])
  | atom pos a =>
      intro i avoid gs tv iv h he
      cases pos <;> cases a <;> simp only [posTimeGuards, reduceCtorEq] at h
      case true.action A j =>
        split_ifs at h with hj
        simp only [Option.some.injEq] at h; subst h hj
        exact ⟨.trace, List.mem_singleton_self _, he.1⟩
      case true.tEq a b => exact tEqGuard_admits h he
  | and a b iha ihb =>
      intro i avoid gs tv iv h he
      rcases preferTimeGuards_eq h with h | h
      · exact iha i avoid gs tv iv h he.1
      · exact ihb i avoid gs tv iv h he.2
  | or a b iha ihb =>
      intro i avoid gs tv iv h he
      simp only [posTimeGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
      rcases he with he | he
      · obtain ⟨g, hg, hgi⟩ := iha i avoid ga tv iv hga he
        exact ⟨g, List.mem_append_left _ hg, hgi⟩
      · obtain ⟨g, hg, hgi⟩ := ihb i avoid gb tv iv hgb he
        exact ⟨g, List.mem_append_right _ hg, hgi⟩
  | exM s y body ih =>
      intro i avoid gs tv iv h he
      obtain ⟨t, -, ht⟩ := he
      exact ih i avoid gs _ iv h ht
  | allM s y body ih =>
      intro i avoid gs tv iv h he
      cases s <;> simp only [posTimeGuards, reduceCtorEq] at h
      exact ih i avoid gs _ iv h (he (.const "") trivial)
  | exT j body ih =>
      intro i avoid gs tv iv h he
      obtain ⟨m, hm⟩ := he
      simp only [posTimeGuards] at h
      split_ifs at h with hji
      have hset : (iv.set j m) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      split at h
      · rename_i gs' hgs'
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨g, hg, hgi⟩ := ih i (j :: avoid) gs' tv _ hgs' hm
        rw [hset] at hgi
        exact ⟨g, hg, (TimeGuard.admits_set (posTimeGuards_avoids body i _ gs' hgs' g hg)
          (by simp)).mp hgi⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨ga, hga, hs, hhs, rfl⟩ := h
        have hgi := ih i avoid ga tv _ hga hm
        rw [hset] at hgi
        have hjm := ih j (i :: avoid) hs tv _ hhs hm
        simp only [TimeValuation.set, ↓reduceIte] at hjm
        exact admits_subst (vs := j :: i :: avoid) (by simp)
          (posTimeGuards_avoids body j _ hs hhs) hgi hjm
  | allT j body ih =>
      intro i avoid gs tv iv h he
      simp only [posTimeGuards] at h
      split_ifs at h with hji
      have hset : (iv.set j 0) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      obtain ⟨g, hg, hgi⟩ := ih i (j :: avoid) gs tv _ h (he 0)
      rw [hset] at hgi
      exact ⟨g, hg, (TimeGuard.admits_set (posTimeGuards_avoids body i _ gs h g hg)
        (by simp)).mp hgi⟩

/-- The guards `negTimeGuards` finds mention neither the time point nor one of `avoid`. -/
theorem negTimeGuards_avoids :
    ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (avoid : List TimeMetaId) (gs : List TimeGuard),
      negTimeGuards i avoid φ = some gs → ∀ g ∈ gs, g.Avoids (i :: avoid) := by
  intro φ
  induction φ with
  | tt => intro i avoid gs h; simp only [negTimeGuards, Option.some.injEq] at h; simp [← h]
  | ff => intro i avoid gs h; simp [negTimeGuards] at h
  | atom pos a =>
      intro i avoid gs h
      cases pos <;> cases a <;> simp only [negTimeGuards, reduceCtorEq] at h
      case false.action A j =>
        split_ifs at h; simp only [Option.some.injEq] at h; subst h; simp [TimeGuard.Avoids]
      case false.tEq a b => exact tEqGuard_avoids h
  | or a b iha ihb =>
      intro i avoid gs h
      rcases preferTimeGuards_eq h with h | h
      · exact iha i avoid gs h
      · exact ihb i avoid gs h
  | and a b iha ihb =>
      intro i avoid gs h
      simp only [negTimeGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
      intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact iha i avoid ga hga g hg
      · exact ihb i avoid gb hgb g hg
  | exM s y body ih => intro i avoid gs h; simp [negTimeGuards] at h
  | allM s y body ih => intro i avoid gs h; exact ih i avoid gs h
  | allT j body ih =>
      intro i avoid gs h
      simp only [negTimeGuards] at h
      split_ifs at h with hji
      split at h
      · rename_i gs' hgs'
        simp only [Option.some.injEq] at h; subst h
        exact fun g hg => (ih i (j :: avoid) gs' hgs' g hg).mono (by simp_all)
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨ga, hga, hs, hhs, rfl⟩ := h
        exact subst_avoids (ih i avoid ga hga)
          (fun g hg => (ih j (i :: avoid) hs hhs g hg).mono (by simp_all))
  | exT j body ih =>
      intro i avoid gs h
      simp only [negTimeGuards] at h
      split_ifs at h with hji
      exact fun g hg => (ih i (j :: avoid) gs h g hg).mono (by simp_all)

/-- **The guards of a time point are complete for `∀`**: when `φ` fails, its guards admit `i`'s
position. -/
theorem admits_of_negTimeGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (i : TimeMetaId) (avoid : List TimeMetaId) (gs : List TimeGuard)
      (tv : Sig.TermValuation) (iv : TimeValuation),
      negTimeGuards i avoid φ = some gs → ¬ φ.evalT T dt tv iv →
        ∃ g ∈ gs, g.Admits dt.length iv (iv i) := by
  intro φ
  induction φ with
  | tt => intro i avoid gs tv iv _ he; exact absurd trivial he
  | ff => intro i avoid gs tv iv h; simp [negTimeGuards] at h
  | atom pos a =>
      intro i avoid gs tv iv h he
      cases pos <;> cases a <;> simp only [negTimeGuards, reduceCtorEq] at h
      case false.action A j =>
        split_ifs at h with hj
        simp only [Option.some.injEq] at h; subst h hj
        simp only [NNFFormula.evalT, not_not] at he
        exact ⟨.trace, List.mem_singleton_self _, he.1⟩
      case false.tEq a b =>
        simp only [NNFFormula.evalT, not_not, FormulaAtom.evalT] at he
        exact tEqGuard_admits h he
  | or a b iha ihb =>
      intro i avoid gs tv iv h he
      simp only [NNFFormula.evalT, not_or] at he
      rcases preferTimeGuards_eq h with h | h
      · exact iha i avoid gs tv iv h he.1
      · exact ihb i avoid gs tv iv h he.2
  | and a b iha ihb =>
      intro i avoid gs tv iv h he
      simp only [negTimeGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
      simp only [NNFFormula.evalT, not_and_or] at he
      rcases he with he | he
      · obtain ⟨g, hg, hgi⟩ := iha i avoid ga tv iv hga he
        exact ⟨g, List.mem_append_left _ hg, hgi⟩
      · obtain ⟨g, hg, hgi⟩ := ihb i avoid gb tv iv hgb he
        exact ⟨g, List.mem_append_right _ hg, hgi⟩
  | exM s y body ih => intro i avoid gs tv iv h; simp [negTimeGuards] at h
  | allM s y body ih =>
      intro i avoid gs tv iv h he
      simp only [NNFFormula.evalT, not_forall] at he
      obtain ⟨t, -, ht⟩ := he
      exact ih i avoid gs _ iv h ht
  | allT j body ih =>
      intro i avoid gs tv iv h he
      simp only [NNFFormula.evalT, not_forall] at he
      obtain ⟨m, hm⟩ := he
      simp only [negTimeGuards] at h
      split_ifs at h with hji
      have hset : (iv.set j m) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      split at h
      · rename_i gs' hgs'
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨g, hg, hgi⟩ := ih i (j :: avoid) gs' tv _ hgs' hm
        rw [hset] at hgi
        exact ⟨g, hg, (TimeGuard.admits_set (negTimeGuards_avoids body i _ gs' hgs' g hg)
          (by simp)).mp hgi⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨ga, hga, hs, hhs, rfl⟩ := h
        have hgi := ih i avoid ga tv _ hga hm
        rw [hset] at hgi
        have hjm := ih j (i :: avoid) hs tv _ hhs hm
        simp only [TimeValuation.set, ↓reduceIte] at hjm
        exact admits_subst (vs := j :: i :: avoid) (by simp)
          (negTimeGuards_avoids body j _ hs hhs) hgi hjm
  | exT j body ih =>
      intro i avoid gs tv iv h he
      simp only [negTimeGuards] at h
      split_ifs at h with hji
      have hset : (iv.set j 0) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      have he0 : ¬ body.evalT T dt tv (iv.set j 0) := fun h0 => he ⟨0, h0⟩
      obtain ⟨g, hg, hgi⟩ := ih i (j :: avoid) gs tv _ h he0
      rw [hset] at hgi
      exact ⟨g, hg, (TimeGuard.admits_set (negTimeGuards_avoids body i _ gs h g hg)
        (by simp)).mp hgi⟩

/-! ## The connectives over `Option Bool` -/

theorem andOpt_sound {P Q : Prop} {x y : Option Bool} {r : Bool}
    (hx : ∀ b, x = some b → (P ↔ b = true)) (hy : ∀ b, y = some b → (Q ↔ b = true))
    (h : andOpt x y = some r) : (P ∧ Q ↔ r = true) := by
  rcases x with _ | ⟨_ | _⟩ <;> rcases y with _ | ⟨_ | _⟩ <;>
    simp only [andOpt, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    first
    | (have := hx _ rfl; have := hy _ rfl; simp_all)
    | (have := hx _ rfl; simp_all)
    | (have := hy _ rfl; simp_all)

theorem orOpt_sound {P Q : Prop} {x y : Option Bool} {r : Bool}
    (hx : ∀ b, x = some b → (P ↔ b = true)) (hy : ∀ b, y = some b → (Q ↔ b = true))
    (h : orOpt x y = some r) : (P ∨ Q ↔ r = true) := by
  rcases x with _ | ⟨_ | _⟩ <;> rcases y with _ | ⟨_ | _⟩ <;>
    simp only [orOpt, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    first
    | (have := hx _ rfl; have := hy _ rfl; simp_all)
    | (have := hx _ rfl; simp_all)
    | (have := hy _ rfl; simp_all)

theorem anyOpt_sound {α : Type} (P : α → Prop) (f : α → Option Bool) :
    ∀ (cs : List α) {r : Bool}, (∀ c ∈ cs, ∀ b, f c = some b → (P c ↔ b = true)) →
      anyOpt (cs.map f) = some r → ((∃ c ∈ cs, P c) ↔ r = true)
  | [], r, _, h => by simp only [List.map_nil, anyOpt, Option.some.injEq] at h; subst h; simp
  | c :: cs, r, hf, h => by
      simp only [List.map_cons, anyOpt] at h
      have := orOpt_sound (P := P c) (Q := ∃ c ∈ cs, P c) (hf c (by simp))
        (fun b hb => anyOpt_sound P f cs (fun c' hc' => hf c' (by simp [hc'])) hb) h
      simpa using this

theorem allOpt_sound {α : Type} (P : α → Prop) (f : α → Option Bool) :
    ∀ (cs : List α) {r : Bool}, (∀ c ∈ cs, ∀ b, f c = some b → (P c ↔ b = true)) →
      allOpt (cs.map f) = some r → ((∀ c ∈ cs, P c) ↔ r = true)
  | [], r, _, h => by simp only [List.map_nil, allOpt, Option.some.injEq] at h; subst h; simp
  | c :: cs, r, hf, h => by
      simp only [List.map_cons, allOpt] at h
      have := andOpt_sound (P := P c) (Q := ∀ c ∈ cs, P c) (hf c (by simp))
        (fun b hb => allOpt_sound P f cs (fun c' hc' => hf c' (by simp [hc'])) hb) h
      simpa using this

theorem okB_iff (s : VarSort) (t : Sig.GTerm) :
    s.okB t = true ↔ s.ok t := by
  cases s <;> cases t <;> simp [VarSort.okB, VarSort.ok, GTerm.IsFresh, GTerm.IsConst]

/-! ## Soundness of the evaluator -/

/-- **The evaluator is sound**: when it decides a formula on the labels of a trace, its value is
the formula's value on the trace. -/
theorem evalG_sound (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation) (b : Bool),
      evalG T (labelsOf dt) φ tv iv = some b → (φ.evalT T dt tv iv ↔ b = true) := by
  intro φ
  induction φ with
  | tt => intro tv iv b h; simp only [evalG, Option.some.injEq] at h; subst h; simp [NNFFormula.evalT]
  | ff => intro tv iv b h; simp only [evalG, Option.some.injEq] at h; subst h; simp [NNFFormula.evalT]
  | atom pos a =>
      intro tv iv b h
      simp only [evalG, Option.some.injEq] at h
      subst h
      cases pos <;> cases hb : atomB T (labelsOf dt) tv iv a <;>
        simp [NNFFormula.evalT, ← atomB_iff, hb]
  | and a b iha ihb =>
      intro tv iv r h
      exact andOpt_sound (iha tv iv) (ihb tv iv) h
  | or a b iha ihb =>
      intro tv iv r h
      exact orOpt_sound (iha tv iv) (ihb tv iv) h
  | exM s x body ih =>
      intro tv iv r h
      simp only [evalG] at h
      split at h
      · rename_i gs hg
        have hP := anyOpt_sound
          (fun c => s.ok (T.normTerm c) ∧ body.evalT T dt (tv.set x (T.normTerm c)) iv) _ _
          (fun c _ b hb => by
            split_ifs at hb with hok
            · rw [← ih _ iv b hb, (okB_iff s _).mp hok |> iff_true_intro, true_and]
            · simp only [Option.some.injEq] at hb; subst hb
              simp only [Bool.false_eq_true, iff_false, not_and]
              exact fun h' => absurd ((okB_iff s _).mpr h') hok) h
        rw [← hP]
        constructor
        · rintro ⟨t, hok, ht⟩
          have hn : T.normTerm (T.normTerm t) = T.normTerm t := T.normTerm_idempotent t
          have hmem := mem_cands_of_posGuards T dt body x [] gs (tv.set x (T.normTerm t)) tv iv
            hg (fun z _ hzx => by simp [TermValuation.set, hzx]) (by simpa [TermValuation.set])
            ht
          refine ⟨T.normTerm t, ?_, ?_⟩
          · simpa [cands, TermValuation.set] using hmem
          · rw [hn]; exact ⟨hok, ht⟩
        · rintro ⟨c, -, hc⟩
          exact ⟨c, hc⟩
      · cases h
  | allM s x body ih =>
      intro tv iv r h
      simp only [evalG] at h
      split at h
      · rename_i gs hg
        have hP := allOpt_sound
          (fun c => s.ok (T.normTerm c) → body.evalT T dt (tv.set x (T.normTerm c)) iv) _ _
          (fun c _ b hb => by
            split_ifs at hb with hok
            · rw [← ih _ iv b hb]
              exact ⟨fun h' => h' ((okB_iff s _).mp hok), fun h' _ => h'⟩
            · simp only [Option.some.injEq] at hb; subst hb
              simp only [iff_true]
              exact fun h' => absurd ((okB_iff s _).mpr h') hok) h
        rw [← hP]
        constructor
        · intro hall c _ hok
          exact hall c hok
        · intro hall t hok
          by_contra ht
          have hn : T.normTerm (T.normTerm t) = T.normTerm t := T.normTerm_idempotent t
          have hmem := mem_cands_of_negGuards T dt body x [] gs (tv.set x (T.normTerm t)) tv iv
            hg (fun z _ hzx => by simp [TermValuation.set, hzx]) (by simpa [TermValuation.set])
            ht
          have := hall (T.normTerm t) (by simpa [cands, TermValuation.set] using hmem)
            (by rw [hn]; exact hok)
          rw [hn] at this
          exact ht this
      · cases h
  | exT i body ih =>
      intro tv iv r h
      simp only [evalG] at h
      split at h
      · rename_i gs hg
        have hP := anyOpt_sound (fun k => body.evalT T dt tv (iv.set i k)) _ _
          (fun k _ b hb => ih tv _ b hb) h
        rw [← hP]
        constructor
        · rintro ⟨k, hk⟩
          obtain ⟨g, hgm, hgk⟩ := admits_of_posTimeGuards T dt body i [] gs tv _ hg hk
          simp only [TimeValuation.set, ↓reduceIte] at hgk
          refine ⟨k, mem_timeCands (n := (labelsOf dt).length) hgm ?_, hk⟩
          rw [length_labelsOf]
          exact (TimeGuard.admits_set (posTimeGuards_avoids body i [] gs hg g hgm) (by simp)).mp
            hgk
        · rintro ⟨k, -, hk⟩
          exact ⟨k, hk⟩
      · cases h
  | allT i body ih =>
      intro tv iv r h
      simp only [evalG] at h
      split at h
      · rename_i gs hg
        have hP := allOpt_sound (fun k => body.evalT T dt tv (iv.set i k)) _ _
          (fun k _ b hb => ih tv _ b hb) h
        rw [← hP]
        constructor
        · intro hall k _
          exact hall k
        · intro hall k
          by_contra hk
          obtain ⟨g, hgm, hgk⟩ := admits_of_negTimeGuards T dt body i [] gs tv _ hg hk
          simp only [TimeValuation.set, ↓reduceIte] at hgk
          refine hk (hall k (mem_timeCands (n := (labelsOf dt).length) hgm ?_))
          rw [length_labelsOf]
          exact (TimeGuard.admits_set (negTimeGuards_avoids body i [] gs hg g hgm) (by simp)).mp
            hgk
      · cases h

/-- A formula the evaluator finds true on the labels of a trace holds on the trace. -/
theorem evalT_of_evalG (T : GTheory Sig) (dt : GDetailedTrace Sig) (φ : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (h : evalG T (labelsOf dt) (φ.toNNF true) tv iv = some true) : φ.evalT T dt tv iv := by
  have := (TraceFormula.toNNF_evalT T φ true dt tv iv).mp
    ((evalG_sound T dt _ tv iv true h).mpr rfl)
  simpa using this

end Tamalean.Core.TraceEval
