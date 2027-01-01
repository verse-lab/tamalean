module

public import Tamalean.Engine.Normalized.TraceEval
public import Tamalean.Metatheory.Normalized.TraceFormula

/-!
# Evaluating a formula on a concrete trace: soundness

`evalG_sound`: when the evaluator of `TraceEval.lean` decides a formula on the labels of a detailed
trace, its value is the formula's value on the trace, as `NNFFormula.evalT` reads it.  It rests on
**the candidates being complete**: when a guarded formula holds (or fails) at a value of its
variable, that value is among the candidates.

* For a message variable (`mem_cands_of_posGuards`, `mem_cands_of_negGuards`), the variable sits
  at an argument-wise position of its guard, and normalization commutes with the symbols on the
  path to it (`GTheory.argwise_sound`), so the normal form of the guard has the value itself at
  that position (`termAt?_argwisePath`).
* For a time point (`admits_of_posTimeGuards`, `admits_of_negTimeGuards`), an action puts it at a
  position whose label has an action with the atom's head (`mem_headPositions`), and an equality
  at the other time point's position.

Both are stated at a valuation that agrees with the one the candidates are computed at outside the
variables bound between the quantifier and the subformula.  So a guard through a variable `y`
bound inside is complete: `y`'s own guards do not read the guarded variable, and admit `y`'s value
whatever the quantifier gives it (`mem_cands_subst`, `admits_subst`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.TraceEval
open Tamalean.Engine Tamalean.Engine.TraceEval

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The labels of a trace -/

/-- The labels of a detailed trace: each step's actions, normalized (`GStep.label`, as a list). -/
@[expose] def labelsOf (dt : GDetailedTrace Sig) : Labels Sig :=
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

variable {TSig : GTermSignature} [Destructors TSig]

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
  | fresh _ | const _ => intro π h; simp [argwisePath?] at h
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
      simp only [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms,
        actionTermAt?]
      exact termAt?_argwisePath T x tv t ρ hρ
  | ProtoAction a args =>
      simp only [actionPath?] at h
      obtain ⟨j, q, ρ, rfl, hq, hρ⟩ := argwisePathList_some T.argwise x args 0 π h
      simp only [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms,
        Nat.zero_add, actionTermAt?, List.map_map, List.getElem?_map, hq, Option.map_some,
        Function.comp_apply]
      exact termAt?_argwisePath T x tv q ρ hρ

theorem sameHead_evalT (T : GTheory Sig) (A : GActionPattern Sig) (tv : Sig.TermValuation) :
    sameHead A (A.evalT T tv) = true := by
  cases A <;> simp [sameHead, GActionPattern.evalT, T.normAction_eq, GAction.eval,
    GAction.mapTerms]

/-! ## Guards, of message variables and of time points alike -/

theorem preferGuards_eq {G : Type} {cost : G → Nat} {ga gb : Option (List G)} {gs : List G}
    (h : preferGuards cost ga gb = some gs) : ga = some gs ∨ gb = some gs := by
  unfold preferGuards at h
  split at h
  · split_ifs at h <;> simp_all
  · simp_all
  · simp_all

/-- The guards of `x` under a quantifier that binds `y` are those with `y` bound, or those through
`y`: `x`'s guards with `y` at each value one of `y`'s own guards admits. -/
theorem guardsUnder_eq {V G : Type} [DecidableEq V] {subst : V → List G → List G → List G}
    {guards : V → List V → Option (List G)} {x y : V} {bound : List V} {gs : List G}
    (h : guardsUnder subst guards x y bound = some gs) :
    y ≠ x ∧ (guards x (y :: bound) = some gs ∨
      ∃ ga hs, guards x bound = some ga ∧ guards y (x :: bound) = some hs ∧
        gs = subst y hs ga) := by
  unfold guardsUnder at h
  split_ifs at h with hyx
  refine ⟨hyx, ?_⟩
  split at h
  · rename_i gs' hgs'
    simp only [Option.some.injEq] at h
    subst h
    exact Or.inl hgs'
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ga, hga, hs, hhs, rfl⟩ := h
    exact Or.inr ⟨ga, hs, hga, hhs, rfl⟩

/-! ## Message variables: the candidates are complete -/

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

end Tamalean.Metatheory.TraceEval

namespace Tamalean.Engine.TraceEval
open Tamalean.Metatheory Tamalean.Metatheory.TraceEval
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Engine.TraceEval

namespace Tamalean.Metatheory.TraceEval
open Tamalean.Engine Tamalean.Engine.TraceEval
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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
theorem mem_cands_of_posGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) (x : TermMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (gs : List (Guard Sig))
      (tv tv₀ : Sig.TermValuation) (iv : TimeValuation),
      posGuards T x bound φ = some gs → (∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) →
      T.normTerm (tv x) = tv x → φ.evalT T dt tv iv →
      tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  intro φ
  induction φ generalizing x with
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
      · exact iha x bound gs tv tv₀ iv hg hagree hx h.1
      · exact ihb x bound gs tv tv₀ iv hg hagree hx h.2
  | or a b iha ihb =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [posGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
      rw [List.flatMap_append, List.mem_append]
      rcases h with h | h
      · exact Or.inl (iha x bound ga tv tv₀ iv hga hagree hx h)
      · exact Or.inr (ihb x bound gb tv tv₀ iv hgb hagree hx h)
  | allM s y body ih => intro bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | exM s y body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [posGuards] at hg
      obtain ⟨hyx, hg⟩ := guardsUnder_eq hg
      obtain ⟨t, -, ht⟩ := h
      have hset : (tv.set y (T.normTerm t)) x = tv x := by
        simp [TermValuation.set, Ne.symm hyx]
      rw [← hset]
      rcases hg with hg | ⟨ga, hs, hga, hhs, rfl⟩
      · refine ih x (y :: bound) gs _ tv₀ iv hg (fun z hz hzx => ?_) (by rw [hset]; exact hx) ht
        have hzy : z ≠ y := fun e => hz (by simp [e])
        simp only [TermValuation.set, hzy, ↓reduceIte]
        exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) hzx
      · -- through `y`: `x`'s guards with `y` at its value, and `y`'s guards without `x`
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
  | allT i body ih => intro bound gs tv tv₀ iv hg; simp [posGuards] at hg
  | exT i body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      obtain ⟨k, hk⟩ := h
      exact ih x bound gs tv tv₀ _ hg hagree hx hk

/-- **Completeness of the candidates for `∀`**: when `φ` fails at a normalized value of `x`, the
value is admitted by one of the guards `negGuards` finds. -/
theorem mem_cands_of_negGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) (x : TermMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (gs : List (Guard Sig))
      (tv tv₀ : Sig.TermValuation) (iv : TimeValuation),
      negGuards T x bound φ = some gs → (∀ z, z ∉ bound → z ≠ x → tv z = tv₀ z) →
      T.normTerm (tv x) = tv x → ¬ φ.evalT T dt tv iv →
      tv x ∈ gs.flatMap (Guard.cands T (labelsOf dt) tv₀) := by
  intro φ
  induction φ generalizing x with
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
      · exact iha x bound gs tv tv₀ iv hg hagree hx h.1
      · exact ihb x bound gs tv tv₀ iv hg hagree hx h.2
  | and a b iha ihb =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [negGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := hg
      rw [List.flatMap_append, List.mem_append]
      simp only [NNFFormula.evalT, not_and_or] at h
      rcases h with h | h
      · exact Or.inl (iha x bound ga tv tv₀ iv hga hagree hx h)
      · exact Or.inr (ihb x bound gb tv tv₀ iv hgb hagree hx h)
  | exM s y body ih => intro bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | allM s y body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [negGuards] at hg
      obtain ⟨hyx, hg⟩ := guardsUnder_eq hg
      simp only [NNFFormula.evalT, not_forall] at h
      obtain ⟨t, -, ht⟩ := h
      have hset : (tv.set y (T.normTerm t)) x = tv x := by
        simp [TermValuation.set, Ne.symm hyx]
      rw [← hset]
      rcases hg with hg | ⟨ga, hs, hga, hhs, rfl⟩
      · refine ih x (y :: bound) gs _ tv₀ iv hg (fun z hz hzx => ?_) (by rw [hset]; exact hx) ht
        have hzy : z ≠ y := fun e => hz (by simp [e])
        simp only [TermValuation.set, hzy, ↓reduceIte]
        exact hagree z (fun hm => hz (List.mem_cons_of_mem _ hm)) hzx
      · -- through `y`: `x`'s guards with `y` at its value, and `y`'s guards without `x`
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
  | exT i body ih => intro bound gs tv tv₀ iv hg; simp [negGuards] at hg
  | allT i body ih =>
      intro bound gs tv tv₀ iv hg hagree hx h
      simp only [NNFFormula.evalT, not_forall] at h
      obtain ⟨k, hk⟩ := h
      exact ih x bound gs tv tv₀ _ hg hagree hx hk

/-! ## Time points: the candidates are complete -/

/-- **A position whose label has an action with the head of `A` is among `A`'s positions.** -/
theorem mem_headPositions (A : GActionPattern Sig) :
    ∀ (L : Labels Sig) (n k : Nat) {l : List (GAction Sig)}, L[k]? = some l →
      l.any (sameHead A) = true → n + k ∈ headPositions A n L
  | [], _, _, _, h, _ => by simp at h
  | l' :: L, n, 0, l, h, ha => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [headPositions, ha]
  | l' :: L, n, k + 1, l, h, ha => by
      have := mem_headPositions A L (n + 1) k h ha
      rw [show n + (k + 1) = n + 1 + k by omega, headPositions]
      split <;> simp [this]

/-- An action guard admits the position of its action. -/
theorem mem_cands_of_action (T : GTheory Sig) (dt : GDetailedTrace Sig) {A : GActionPattern Sig}
    {tv : Sig.TermValuation} {iv₀ : TimeValuation} {k : Nat}
    (h : dt.actionAtIdx (A.evalT T tv) k) : k ∈ (TimeGuard.action A).cands (labelsOf dt) iv₀ := by
  obtain ⟨l, hl, ha⟩ := (actionAtIdx_iff dt _ k).mp h
  simpa [TimeGuard.cands] using
    mem_headPositions A _ 0 k hl (List.any_eq_true.mpr ⟨_, ha, sameHead_evalT T A tv⟩)

/-- A position a guard admits is among the candidates. -/
theorem mem_timeCands {L : Labels Sig} {iv : TimeValuation} {k : Nat} {gs : List (TimeGuard Sig)}
    {g : TimeGuard Sig} (hg : g ∈ gs) (h : k ∈ g.cands L iv) : k ∈ timeCands L iv gs := by
  simpa [timeCands] using ⟨g, hg, h⟩

/-- An equality guard admits the position of the other time point. -/
theorem tEqGuard_admits {i : TimeMetaId} {bound : List TimeMetaId} {a b : TimeMetaId}
    {gs : List (TimeGuard Sig)} {L : Labels Sig} {iv iv₀ : TimeValuation}
    (h : tEqGuard i bound a b = some gs)
    (hagree : ∀ j, j ∉ bound → j ≠ i → iv j = iv₀ j) (he : iv a = iv b) :
    ∃ g ∈ gs, iv i ∈ g.cands L iv₀ := by
  unfold tEqGuard at h
  split_ifs at h with h₁ h₂ <;> simp only [Option.some.injEq] at h <;> subst h
  · obtain ⟨rfl, hbi, hbb⟩ := h₁
    exact ⟨_, List.mem_singleton_self _, by simp [TimeGuard.cands, he, hagree b hbb hbi]⟩
  · obtain ⟨rfl, hai, hab⟩ := h₂
    exact ⟨_, List.mem_singleton_self _, by simp [TimeGuard.cands, ← he, hagree a hab hai]⟩

/-- **Through a time point bound inside**: when the guards `gs` admit `k` with `j` at `m`, and the
guards `hs` of `j` admit `m`, then `gs` with `j`'s equality replaced by `hs` admit `k`. -/
theorem admits_subst {L : Labels Sig} {iv : TimeValuation} {k m : Nat} {j : TimeMetaId}
    {gs hs : List (TimeGuard Sig)} (hg : ∃ g ∈ gs, k ∈ g.cands L (iv.set j m))
    (hh : ∃ h ∈ hs, m ∈ h.cands L iv) : ∃ g ∈ TimeGuard.subst j hs gs, k ∈ g.cands L iv := by
  obtain ⟨g, hg, hgk⟩ := hg
  cases g with
  | action A =>
      exact ⟨.action A, List.mem_flatMap.mpr ⟨_, hg, by simp [TimeGuard.substOne]⟩,
        by simpa [TimeGuard.cands] using hgk⟩
  | eq l =>
      by_cases hl : l = j
      · subst hl
        obtain ⟨h, hh, hhm⟩ := hh
        have hkm : k = m := by simpa [TimeGuard.cands, TimeValuation.set] using hgk
        subst hkm
        exact ⟨h, List.mem_flatMap.mpr ⟨_, hg, by simpa [TimeGuard.substOne] using hh⟩, hhm⟩
      · exact ⟨.eq l, List.mem_flatMap.mpr ⟨_, hg, by simp [TimeGuard.substOne, hl]⟩,
          by simpa [TimeGuard.cands, TimeValuation.set, hl] using hgk⟩

/-- **Completeness of the candidates for `∃ #i`**: when `φ` holds, one of the guards
`posTimeGuards` finds admits the position of `i`. -/
theorem admits_of_posTimeGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) (i : TimeMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TimeMetaId) (gs : List (TimeGuard Sig))
      (tv : Sig.TermValuation) (iv iv₀ : TimeValuation),
      posTimeGuards i bound φ = some gs → (∀ j, j ∉ bound → j ≠ i → iv j = iv₀ j) →
      φ.evalT T dt tv iv → ∃ g ∈ gs, iv i ∈ g.cands (labelsOf dt) iv₀ := by
  intro φ
  induction φ generalizing i with
  | tt => intro bound gs tv iv iv₀ h; simp [posTimeGuards] at h
  | ff => intro bound gs tv iv iv₀ _ _ he; exact absurd he (by simp [NNFFormula.evalT])
  | atom pos a =>
      intro bound gs tv iv iv₀ h hagree he
      cases pos <;> cases a <;> simp only [posTimeGuards, reduceCtorEq] at h
      case true.action A j =>
        split_ifs at h with hj
        simp only [Option.some.injEq] at h; subst h hj
        exact ⟨_, List.mem_singleton_self _, mem_cands_of_action T dt he⟩
      case true.tEq a b => exact tEqGuard_admits h hagree he
  | and a b iha ihb =>
      intro bound gs tv iv iv₀ h hagree he
      rcases preferGuards_eq h with h | h
      · exact iha i bound gs tv iv iv₀ h hagree he.1
      · exact ihb i bound gs tv iv iv₀ h hagree he.2
  | or a b iha ihb =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [posTimeGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
      rcases he with he | he
      · obtain ⟨g, hg, hgi⟩ := iha i bound ga tv iv iv₀ hga hagree he
        exact ⟨g, List.mem_append_left _ hg, hgi⟩
      · obtain ⟨g, hg, hgi⟩ := ihb i bound gb tv iv iv₀ hgb hagree he
        exact ⟨g, List.mem_append_right _ hg, hgi⟩
  | exM s y body ih =>
      intro bound gs tv iv iv₀ h hagree he
      obtain ⟨t, -, ht⟩ := he
      exact ih i bound gs _ iv iv₀ h hagree ht
  | allM s y body ih =>
      intro bound gs tv iv iv₀ h hagree he
      cases s <;> simp only [posTimeGuards, reduceCtorEq] at h
      exact ih i bound gs _ iv iv₀ h hagree (he (.const "") trivial)
  | exT j body ih =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [posTimeGuards] at h
      obtain ⟨hji, h⟩ := guardsUnder_eq h
      obtain ⟨m, hm⟩ := he
      have hset : (iv.set j m) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      rw [← hset]
      rcases h with h | ⟨ga, hs, hga, hhs, rfl⟩
      · refine ih i (j :: bound) gs tv _ iv₀ h (fun z hz hzi => ?_) hm
        have hzj : z ≠ j := fun e => hz (by simp [e])
        simp only [TimeValuation.set, hzj, ↓reduceIte]
        exact hagree z (fun hb => hz (List.mem_cons_of_mem _ hb)) hzi
      · -- through `j`: `i`'s guards with `j` at its position, and `j`'s guards without `i`
        have hgi := ih i bound ga tv _ (iv₀.set j m) hga (fun z hz hzi => by
            by_cases hzj : z = j
            · simp [TimeValuation.set, hzj]
            · simp only [TimeValuation.set, hzj, ↓reduceIte]
              exact hagree z hz hzi) hm
        have hjm := ih j (i :: bound) hs tv _ iv₀ hhs (fun z hz hzj => by
            simp only [TimeValuation.set, hzj, ↓reduceIte]
            exact hagree z (fun hb => hz (List.mem_cons_of_mem _ hb)) (fun e => hz (by simp [e])))
          hm
        simp only [TimeValuation.set, ↓reduceIte] at hjm
        exact admits_subst hgi hjm
  | allT j body ih =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [posTimeGuards] at h
      split_ifs at h with hji
      have hset : (iv.set j 0) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      rw [← hset]
      refine ih i (j :: bound) gs tv _ iv₀ h (fun z hz hzi => ?_) (he 0)
      have hzj : z ≠ j := fun e => hz (by simp [e])
      simp only [TimeValuation.set, hzj, ↓reduceIte]
      exact hagree z (fun hb => hz (List.mem_cons_of_mem _ hb)) hzi

/-- **Completeness of the candidates for `∀ #i`**: when `φ` fails, one of the guards
`negTimeGuards` finds admits the position of `i`. -/
theorem admits_of_negTimeGuards (T : GTheory Sig) (dt : GDetailedTrace Sig) (i : TimeMetaId) :
    ∀ (φ : NNFFormula Sig) (bound : List TimeMetaId) (gs : List (TimeGuard Sig))
      (tv : Sig.TermValuation) (iv iv₀ : TimeValuation),
      negTimeGuards i bound φ = some gs → (∀ j, j ∉ bound → j ≠ i → iv j = iv₀ j) →
      ¬ φ.evalT T dt tv iv → ∃ g ∈ gs, iv i ∈ g.cands (labelsOf dt) iv₀ := by
  intro φ
  induction φ generalizing i with
  | tt => intro bound gs tv iv iv₀ _ _ he; exact absurd trivial he
  | ff => intro bound gs tv iv iv₀ h; simp [negTimeGuards] at h
  | atom pos a =>
      intro bound gs tv iv iv₀ h hagree he
      cases pos <;> cases a <;> simp only [negTimeGuards, reduceCtorEq] at h
      case false.action A j =>
        split_ifs at h with hj
        simp only [Option.some.injEq] at h; subst h hj
        simp only [NNFFormula.evalT, not_not] at he
        exact ⟨_, List.mem_singleton_self _, mem_cands_of_action T dt he⟩
      case false.tEq a b =>
        simp only [NNFFormula.evalT, not_not, FormulaAtom.evalT] at he
        exact tEqGuard_admits h hagree he
  | or a b iha ihb =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [NNFFormula.evalT, not_or] at he
      rcases preferGuards_eq h with h | h
      · exact iha i bound gs tv iv iv₀ h hagree he.1
      · exact ihb i bound gs tv iv iv₀ h hagree he.2
  | and a b iha ihb =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [negTimeGuards, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨ga, hga, gb, hgb, rfl⟩ := h
      simp only [NNFFormula.evalT, not_and_or] at he
      rcases he with he | he
      · obtain ⟨g, hg, hgi⟩ := iha i bound ga tv iv iv₀ hga hagree he
        exact ⟨g, List.mem_append_left _ hg, hgi⟩
      · obtain ⟨g, hg, hgi⟩ := ihb i bound gb tv iv iv₀ hgb hagree he
        exact ⟨g, List.mem_append_right _ hg, hgi⟩
  | exM s y body ih => intro bound gs tv iv iv₀ h; simp [negTimeGuards] at h
  | allM s y body ih =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [NNFFormula.evalT, not_forall] at he
      obtain ⟨t, -, ht⟩ := he
      exact ih i bound gs _ iv iv₀ h hagree ht
  | allT j body ih =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [negTimeGuards] at h
      obtain ⟨hji, h⟩ := guardsUnder_eq h
      simp only [NNFFormula.evalT, not_forall] at he
      obtain ⟨m, hm⟩ := he
      have hset : (iv.set j m) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      rw [← hset]
      rcases h with h | ⟨ga, hs, hga, hhs, rfl⟩
      · refine ih i (j :: bound) gs tv _ iv₀ h (fun z hz hzi => ?_) hm
        have hzj : z ≠ j := fun e => hz (by simp [e])
        simp only [TimeValuation.set, hzj, ↓reduceIte]
        exact hagree z (fun hb => hz (List.mem_cons_of_mem _ hb)) hzi
      · -- through `j`: `i`'s guards with `j` at its position, and `j`'s guards without `i`
        have hgi := ih i bound ga tv _ (iv₀.set j m) hga (fun z hz hzi => by
            by_cases hzj : z = j
            · simp [TimeValuation.set, hzj]
            · simp only [TimeValuation.set, hzj, ↓reduceIte]
              exact hagree z hz hzi) hm
        have hjm := ih j (i :: bound) hs tv _ iv₀ hhs (fun z hz hzj => by
            simp only [TimeValuation.set, hzj, ↓reduceIte]
            exact hagree z (fun hb => hz (List.mem_cons_of_mem _ hb)) (fun e => hz (by simp [e])))
          hm
        simp only [TimeValuation.set, ↓reduceIte] at hjm
        exact admits_subst hgi hjm
  | exT j body ih =>
      intro bound gs tv iv iv₀ h hagree he
      simp only [negTimeGuards] at h
      split_ifs at h with hji
      have hset : (iv.set j 0) i = iv i := by simp [TimeValuation.set, Ne.symm hji]
      rw [← hset]
      refine ih i (j :: bound) gs tv _ iv₀ h (fun z hz hzi => ?_) (fun h0 => he ⟨0, h0⟩)
      have hzj : z ≠ j := fun e => hz (by simp [e])
      simp only [TimeValuation.set, hzj, ↓reduceIte]
      exact hagree z (fun hb => hz (List.mem_cons_of_mem _ hb)) hzi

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
      split at h
      · rename_i gs hg
        have hP := anyOpt_sound (fun k => body.evalT T dt tv (iv.set i k)) _ _
          (fun k _ b hb => ih tv _ b hb) h
        rw [← hP]
        constructor
        · rintro ⟨k, hk⟩
          obtain ⟨g, hgm, hgk⟩ := admits_of_posTimeGuards T dt i body [] gs tv _ iv hg
            (fun j _ hji => by simp [TimeValuation.set, hji]) hk
          refine ⟨k, mem_timeCands hgm ?_, hk⟩
          simpa [TimeValuation.set] using hgk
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
          obtain ⟨g, hgm, hgk⟩ := admits_of_negTimeGuards T dt i body [] gs tv _ iv hg
            (fun j _ hji => by simp [TimeValuation.set, hji]) hk
          exact hk (hall k (mem_timeCands hgm (by simpa [TimeValuation.set] using hgk)))
      · cases h

/-- A formula the evaluator finds true on the labels of a trace holds on the trace. -/
theorem evalT_of_evalG (T : GTheory Sig) (dt : GDetailedTrace Sig) (φ : TraceFormula Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (h : evalG T (labelsOf dt) (φ.toNNF true) tv iv = some true) : φ.evalT T dt tv iv := by
  have := (TraceFormula.toNNF_evalT T φ true dt tv iv).mp
    ((evalG_sound T dt _ tv iv true h).mpr rfl)
  simpa using this

end Tamalean.Metatheory.TraceEval
