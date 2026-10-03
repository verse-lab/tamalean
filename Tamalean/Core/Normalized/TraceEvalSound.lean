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
  guard has the value itself at that position (`termAt?_argwisePath`);
* **the time quantifiers range over the trace** (`lt_length_of_inTraceIfTrue`,
  `evalT_of_trueBeyond`).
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

/-- **Completeness of the candidates for `∃`**: when `φ` holds at a normalized value of `x`, the
value is admitted by one of the guards `posGuards` finds. -/
theorem mem_cands_of_posGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) (x : TermMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (gs : List (Guard Sig))
      (tv tv₀ : Sig.TermValuation) (iv : TimeValuation),
      posGuards T x bound φ = some gs → (∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) →
      T.normTerm (tv x) = tv x → φ.evalT T dt tv iv →
      tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  intro φ
  induction φ with
  | tt => intro bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | ff => intro bound gs tv tv₀ iv _ _ _ h; exact absurd h (by simp [NNFFormula.evalT])
  | atom pos a =>
      intro bound gs tv tv₀ iv hg hagree hx h
      cases pos <;> cases a <;> simp only [posGuards, reduceCtorEq] at hg
      case true.action A i =>
        obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hg
        simpa using mem_cands_action T dt x tv tv₀ iv A i π hπ hx h
      case true.mEq a b =>
        exact mem_cands_eqGuard T dt x bound tv tv₀ a b gs hg hagree hx h
  | and a b iha ihb =>
      intro bound gs tv tv₀ iv hg hagree hx h
      rcases preferGuards_eq hg with hg | hg
      · exact iha bound gs tv tv₀ iv hg hagree hx h.1
      · exact ihb bound gs tv tv₀ iv hg hagree hx h.2
  | or a b iha ihb =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [posGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
      rw [List.flatMap_append, List.mem_append]
      rcases h with h | h
      · exact Or.inl (iha bound ga tv tv₀ iv hga hagree hx h)
      · exact Or.inr (ihb bound gb tv tv₀ iv hgb hagree hx h)
  | allM s y body ih => intro bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | exM s y body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [posGuards] at hg
      split_ifs at hg with hyx
      obtain ⟨t, -, ht⟩ := h
      have hset : (tv.set y (T.normTerm t)) x = tv x := by
        simp [TermValuation.set, Ne.symm hyx]
      rw [← hset]
      refine ih (y :: bound) gs _ tv₀ iv hg (fun z hz hzx => ?_) (by rw [hset]; exact hx) ht
      have hzy : z ≠ y := fun e => hz (by simp [e])
      simp only [TermValuation.set, hzy, ↓reduceIte]
      exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) hzx
  | allT i body ih => intro bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | exT i body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      obtain ⟨k, hk⟩ := h
      exact ih bound gs tv tv₀ _ hg hagree hx hk

/-- **Completeness of the candidates for `∀`**: when `φ` fails at a normalized value of `x`, the
value is admitted by one of the guards `negGuards` finds. -/
theorem mem_cands_of_negGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) (x : TermMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (gs : List (Guard Sig))
      (tv tv₀ : Sig.TermValuation) (iv : TimeValuation),
      negGuards T x bound φ = some gs → (∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) →
      T.normTerm (tv x) = tv x → ¬ φ.evalT T dt tv iv →
      tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  intro φ
  induction φ with
  | tt => intro bound gs tv tv₀ iv _ _ _ h; exact absurd trivial h
  | ff => intro bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | atom pos a =>
      intro bound gs tv tv₀ iv hg hagree hx h
      cases pos <;> cases a <;> simp only [negGuards, reduceCtorEq] at hg
      case false.action A i =>
        obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp hg
        simp only [NNFFormula.evalT, not_not] at h
        simpa using mem_cands_action T dt x tv tv₀ iv A i π hπ hx h
      case false.mEq a b =>
        simp only [NNFFormula.evalT, not_not, FormulaAtom.evalT, GTheory.TermEq] at h
        exact mem_cands_eqGuard T dt x bound tv tv₀ a b gs hg hagree hx h
  | or a b iha ihb =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [NNFFormula.evalT, not_or] at h
      rcases preferGuards_eq hg with hg | hg
      · exact iha bound gs tv tv₀ iv hg hagree hx h.1
      · exact ihb bound gs tv tv₀ iv hg hagree hx h.2
  | and a b iha ihb =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [negGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
      rw [List.flatMap_append, List.mem_append]
      simp only [NNFFormula.evalT, not_and_or] at h
      rcases h with h | h
      · exact Or.inl (iha bound ga tv tv₀ iv hga hagree hx h)
      · exact Or.inr (ihb bound gb tv tv₀ iv hgb hagree hx h)
  | exM s y body ih => intro bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | allM s y body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [negGuards] at hg
      split_ifs at hg with hyx
      simp only [NNFFormula.evalT, not_forall] at h
      obtain ⟨t, -, ht⟩ := h
      have hset : (tv.set y (T.normTerm t)) x = tv x := by
        simp [TermValuation.set, Ne.symm hyx]
      rw [← hset]
      refine ih (y :: bound) gs _ tv₀ iv hg (fun z hz hzx => ?_) (by rw [hset]; exact hx) ht
      have hzy : z ≠ y := fun e => hz (by simp [e])
      simp only [TermValuation.set, hzy, ↓reduceIte]
      exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) hzx
  | exT i body ih => intro bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | allT i body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [NNFFormula.evalT, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact ih bound gs tv tv₀ _ hg hagree hx hk

/-! ## Time quantifiers range over the trace -/

theorem lt_length_of_inTraceIfTrue (T : GTheory Sig) (dt : GDetailedTrace Sig) (i : TimeMetaId) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      inTraceIfTrue i φ = true → φ.evalT T dt tv iv → iv i < dt.length := by
  intro φ
  induction φ with
  | tt => intro tv iv h; simp [inTraceIfTrue] at h
  | ff => intro tv iv _ h; exact absurd h (by simp [NNFFormula.evalT])
  | atom pos a =>
      intro tv iv h he
      cases pos <;> cases a <;> simp only [inTraceIfTrue, reduceCtorEq, decide_eq_true_eq] at h
      case true.action A j =>
        subst h
        exact he.1
  | and a b iha ihb =>
      intro tv iv h he
      simp only [inTraceIfTrue, Bool.or_eq_true] at h
      rcases h with h | h
      · exact iha tv iv h he.1
      · exact ihb tv iv h he.2
  | or a b iha ihb =>
      intro tv iv h he
      simp only [inTraceIfTrue, Bool.and_eq_true] at h
      rcases he with he | he
      · exact iha tv iv h.1 he
      · exact ihb tv iv h.2 he
  | exM s y body ih =>
      intro tv iv h he
      obtain ⟨t, -, ht⟩ := he
      exact ih _ iv h ht
  | allM s y body ih =>
      intro tv iv h he
      cases s <;> simp only [inTraceIfTrue, reduceCtorEq] at h
      exact ih _ iv h (he (.const "") trivial)
  | exT j body ih =>
      intro tv iv h he
      simp only [inTraceIfTrue, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨k, hk⟩ := he
      have := ih tv _ h.2 hk
      simpa [TimeValuation.set, Ne.symm h.1] using this
  | allT j body ih =>
      intro tv iv h he
      simp only [inTraceIfTrue, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      have := ih tv _ h.2 (he 0)
      simpa [TimeValuation.set, Ne.symm h.1] using this

theorem evalT_of_trueBeyond (T : GTheory Sig) (dt : GDetailedTrace Sig) (i : TimeMetaId) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      trueBeyond i φ = true → dt.length ≤ iv i → φ.evalT T dt tv iv := by
  intro φ
  induction φ with
  | tt => intro _ _ _ _; trivial
  | ff => intro tv iv h; simp [trueBeyond] at h
  | atom pos a =>
      intro tv iv h hle
      cases pos <;> cases a <;> simp only [trueBeyond, reduceCtorEq, decide_eq_true_eq] at h
      case false.action A j =>
        subst h
        rintro ⟨hlt, -⟩
        omega
  | or a b iha ihb =>
      intro tv iv h hle
      simp only [trueBeyond, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl (iha tv iv h hle)
      · exact Or.inr (ihb tv iv h hle)
  | and a b iha ihb =>
      intro tv iv h hle
      simp only [trueBeyond, Bool.and_eq_true] at h
      exact ⟨iha tv iv h.1 hle, ihb tv iv h.2 hle⟩
  | exM s y body ih => intro tv iv h; simp [trueBeyond] at h
  | allM s y body ih =>
      intro tv iv h hle t _
      exact ih _ iv h hle
  | exT j body ih =>
      intro tv iv h hle
      simp only [trueBeyond, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact ⟨0, ih tv _ h.2 (by simpa [TimeValuation.set, Ne.symm h.1] using hle)⟩
  | allT j body ih =>
      intro tv iv h hle k
      simp only [trueBeyond, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact ih tv _ h.2 (by simpa [TimeValuation.set, Ne.symm h.1] using hle)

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
          have hmem := mem_cands_of_posGuards T dt x body [] gs (tv.set x (T.normTerm t)) tv iv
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
          have hmem := mem_cands_of_negGuards T dt x body [] gs (tv.set x (T.normTerm t)) tv iv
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
      split_ifs at h with hin
      have hP := anyOpt_sound (fun k => body.evalT T dt tv (iv.set i k)) _ _
        (fun k _ b hb => ih tv _ b hb) h
      rw [← hP]
      constructor
      · rintro ⟨k, hk⟩
        have hlt := lt_length_of_inTraceIfTrue T dt i body tv _ hin hk
        exact ⟨k, by simpa [TimeValuation.set] using hlt, hk⟩
      · rintro ⟨k, -, hk⟩
        exact ⟨k, hk⟩
  | allT i body ih =>
      intro tv iv r h
      simp only [evalG] at h
      split_ifs at h with hb
      have hP := allOpt_sound (fun k => body.evalT T dt tv (iv.set i k)) _ _
        (fun k _ b hb => ih tv _ b hb) h
      rw [← hP]
      constructor
      · intro hall k _
        exact hall k
      · intro hall k
        by_cases hk : k < dt.length
        · exact hall k (by simpa using hk)
        · exact evalT_of_trueBeyond T dt i body tv _ hb
            (by simp [TimeValuation.set]; omega)

/-- A formula the evaluator finds true on the labels of a trace holds on the trace. -/
theorem evalT_of_evalG (T : GTheory Sig) (dt : GDetailedTrace Sig) (φ : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (h : evalG T (labelsOf dt) (φ.toNNF true) tv iv = some true) : φ.evalT T dt tv iv := by
  have := (TraceFormula.toNNF_evalT T φ true dt tv iv).mp
    ((evalG_sound T dt _ tv iv true h).mpr rfl)
  simpa using this

end Tamalean.Core.TraceEval
