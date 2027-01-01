module

import Tamalean.Metatheory.Search.Invariant.Shape
import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Metatheory.Search.SolvedFormSound
import Tamalean.Metatheory.Search.OpeningMoves
import Tamalean.Metatheory.Search.ProgressMoves
public import Tamalean.Engine.Search.Driver
public import Tamalean.Metatheory.Normalized.FormulaInstSound
public import Tamalean.Metatheory.Search.MatchedForm
import Tamalean.Metatheory.Search.GraphProgress
public import Mathlib.Data.List.GetD

/-!
# The guards' matcher

Lemmas on the matcher of a guarded universal's guards (`matchEqGuards`, `guardedOf`): the slots
the matching of equation guards binds, and the free slots of the body the check peels.
`GuardsMatch.lean`, `GuardsMatchModulo.lean`, `GuardsApart.lean`, `UniversalsHold.lean` and
`SearchConcrete.lean` read them.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace SearchInstances

/-- A binder of the bindings is bound to one of their slots. -/
theorem lookupSlot_of_key {ρ : List (TimeMetaId × TimeMetaId)} {i : TimeMetaId}
    (h : ∃ c ∈ ρ, c.1 = i) : ∃ c ∈ ρ, lookupSlot ρ i = c.2 := by
  unfold lookupSlot
  cases hf : ρ.find? (fun p => p.1 == i) with
  | some p => exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
  | none =>
      obtain ⟨c, hc, hci⟩ := h
      exact absurd (List.find?_eq_none.mp hf c hc) (by simp [hci])

/-- A guarded universal's slot binders are the time binders of its prefix. -/
theorem guardedOf_is {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    g.is = φ.peelAll.2.1 := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  rfl

theorem mem_freeTimeMetas_of_mem_disjuncts : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    ∀ {y : TimeMetaId}, y ∈ d.freeTimeMetas → y ∈ φ.freeTimeMetas
  | .or l r, d, hd, y, hy => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.freeTimeMetas, List.mem_append]
      exact hd.imp (fun hd => mem_freeTimeMetas_of_mem_disjuncts hd hy)
        (fun hd => mem_freeTimeMetas_of_mem_disjuncts hd hy)
  | .tt, d, hd, _, hy | .ff, d, hd, _, hy | .atom _ _, d, hd, _, hy | .and _ _, d, hd, _, hy
  | .allM _ _ _, d, hd, _, hy | .exM _ _ _, d, hd, _, hy | .allT _ _, d, hd, _, hy
  | .exT _ _, d, hd, _, hy => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact hy

/-- The prefix the check peels keeps the binders it is given. -/
theorem mem_peelAllAux_is : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId)
    {y : TimeMetaId}, y ∈ is → y ∈ (φ.peelAllAux xs is).2.1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_is b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_is b _ _ (List.mem_cons_of_mem _ h)
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by simpa [NNFFormula.peelAllAux] using h

/-- **A free slot of the body the check peels is a free slot of the formula, or one of the time
binders it peels.** -/
theorem mem_freeTimeMetas_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId) {y : TimeMetaId}, y ∈ (φ.peelAllAux xs is).2.2.freeTimeMetas →
    y ∈ φ.freeTimeMetas ∨ y ∈ (φ.peelAllAux xs is).2.1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      simpa [NNFFormula.freeTimeMetas] using mem_freeTimeMetas_peelAllAux b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      rcases mem_freeTimeMetas_peelAllAux b _ _ h with h | h
      · by_cases hyi : y = i
        · subst hyi
          exact .inr (mem_peelAllAux_is b _ _ List.mem_cons_self)
        · exact .inl (by simp [NNFFormula.freeTimeMetas, h, hyi])
      · exact .inr h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      exact .inl h

/-- A negated equality a disjunct is, as an atom, is the disjunct. -/
theorem negEqAtom?_some {d : NNFFormula Sig} {a : FormulaAtom Sig} (h : negEqAtom? d = some a) :
    d = .atom false a := by
  unfold negEqAtom? at h
  split at h <;> cases h <;> rfl

/-- The equalities that guard a binder are among those read. -/
theorem mem_bindingEqs : ∀ {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {es : List (FormulaAtom Sig)} {e : FormulaAtom Sig}, e ∈ (bindingEqs ugM ugT es).1 → e ∈ es
  | _, _, [], e, h => by simp [bindingEqs] at h
  | ugM, ugT, e' :: es, e, h => by
      simp only [bindingEqs] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_bindingEqs h)
      · exact List.mem_cons_of_mem _ (mem_bindingEqs h)

theorem mem_disjuncts_of_split {body d : NNFFormula Sig}
    (h : d ∈ (match body with
      | .or l r => (l.disjuncts, r.disjuncts)
      | d => ([d], [])).1 ∨ d ∈ (match body with
      | .or l r => (l.disjuncts, r.disjuncts)
      | d => ([d], [])).2) : d ∈ body.disjuncts := by
  cases body with
  | or l r => simp only [NNFFormula.disjuncts, List.mem_append]; exact h
  | _ => simp_all [NNFFormula.disjuncts]

/-- The slot a binder is bound to: itself, or one of the bindings'. -/
theorem lookupSlot_cases (ρ : List (TimeMetaId × TimeMetaId)) (i : TimeMetaId) :
    lookupSlot ρ i = i ∨ ∃ e ∈ ρ, lookupSlot ρ i = e.2 := by
  unfold lookupSlot
  split
  · rename_i p hp
    exact .inr ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
  · exact .inl rfl

/-- **What the matcher keeps at each equation guard, its passes keep** (`matchEqGuardsPass`): a
property `I` of the bindings that every extension to a guard of `E` keeps (`matchEqGuard`) holds at
the end of every pass over guards of `E` from bindings that have it, and the guards a pass leaves
are among the ones it reads. -/
theorem matchEqGuardsPass_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2) :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      (∀ e ∈ es, E e) → I σ ρ →
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ, I r.2.1 r.2.2 ∧ r.1.Sublist es
  | [], σ, ρ, _, hI, r, hr => by
      simp only [matchEqGuardsPass, List.mem_singleton] at hr
      subst hr
      exact ⟨hI, .slnil⟩
  | e :: es, σ, ρ, hE, hI, r, hr => by
      have hE' : ∀ e ∈ es, E e := fun e he => hE e (List.mem_cons_of_mem _ he)
      cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es σ ρ hE' hI r' hr'
          exact ⟨h1, .cons_cons e h2⟩
      | some bs =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es b.1 b.2 hE'
            (hstep e σ ρ bs (hE e List.mem_cons_self) hI hm b hb) r hr
          exact ⟨h1, .cons e h2⟩

/-- **What the matcher keeps at each equation guard, its passes to a fixpoint keep**
(`matchEqGuardsFrom`, `matchEqGuardsPass_inv`): each pass reads guards among the ones it is
given. -/
theorem matchEqGuardsFrom_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2) :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ e ∈ es, E e) → I σ ρ →
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ, I r.1 r.2
  | 0, _, _, _, _, _, r, hr => by simp [matchEqGuardsFrom] at hr
  | fuel + 1, es, σ, ρ, hE, hI, r, hr => by
      simp only [matchEqGuardsFrom] at hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es σ ρ hE hI p hp
      split at hr
      · rw [List.mem_singleton.mp hr]
        exact h1
      · split at hr
        · exact matchEqGuardsFrom_inv hstep fuel p.1 p.2.1 p.2.2
            (fun e he => hE e (h2.subset he)) h1 r hr
        · cases hr

/-- **What the matcher keeps at each equation guard, it keeps over the guards, whatever their
order** (`matchEqGuards`, `matchEqGuardsFrom_inv`). -/
theorem matchEqGuards_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2)
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hE : ∀ e ∈ es, E e) (hI : I σ ρ) :
    ∀ r ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ, I r.1 r.2 :=
  matchEqGuardsFrom_inv hstep _ es σ ρ hE hI

/-- The matcher's test that a side of an equation guard is fixed: no slot binder, or bound. -/
theorem fixed_iff {is : List TimeMetaId} {ρ : List (TimeMetaId × TimeMetaId)} {k : TimeMetaId} :
    (!is.contains k || ρ.any (·.1 == k)) = true ↔ k ∉ is ∨ ∃ c ∈ ρ, c.1 = k := by
  have hc : is.contains k = false ↔ k ∉ is := by
    constructor
    · intro h hm; rw [List.contains_iff_mem.mpr hm] at h; cases h
    · intro h
      cases hcont : is.contains k
      · rfl
      · exact absurd (List.contains_iff_mem.mp hcont) h
  rw [Bool.or_eq_true, Bool.not_eq_true', hc, List.any_eq_true]
  exact or_congr_right ⟨fun ⟨c, hc, hck⟩ => ⟨c, hc, beq_iff_eq.mp hck⟩,
    fun ⟨c, hc, hck⟩ => ⟨c, hc, beq_iff_eq.mpr hck⟩⟩

/-- **The slots the matcher binds at an equation guard**, where its binders are slot binders:
slots it was given, or slots of the guard other than slot binders. -/
theorem matchEqGuard_vals {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop} {e : FormulaAtom Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : ∀ t ∈ (NNFFormula.atom false e).timeMetas, t ∈ is ∨ P t)
    (hρ : (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, (∀ c ∈ b.2, P c.2) ∧ ∀ c ∈ b.2, c.1 ∈ is := by
  -- a fixed side is bound to a slot `P` admits
  have hlook : ∀ k, (k ∈ is ∨ P k) → (!is.contains k || ρ.any (·.1 == k)) = true →
      P (lookupSlot ρ k) := by
    intro k hk hfix
    by_cases hkey : ∃ c ∈ ρ, c.1 = k
    · obtain ⟨c, hc, hck⟩ := lookupSlot_of_key hkey
      rw [hck]; exact hρ.1 c hc
    · have hk' : k ∉ is := (fixed_iff.mp hfix).resolve_right hkey
      have hP : P k := hk.resolve_left hk'
      rcases lookupSlot_cases ρ k with h | ⟨c, hc, h⟩
      · rw [h]; exact hP
      · rw [h]; exact hρ.1 c hc
  have hunfixed : ∀ k, ¬(!is.contains k || ρ.any (·.1 == k)) = true → k ∈ is := by
    intro k hk
    by_contra hk'
    exact hk (fixed_iff.mpr (.inl hk'))
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact hρ
  | tEq i j =>
      have hi : i ∈ is ∨ P i := he i (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      have hj : j ∈ is ∨ P j := he j (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · rename_i hij hfi
          cases h
          intro b hb
          rw [List.mem_singleton.mp hb]
          have hjs : j ∈ is := hunfixed j fun hfj => hij (by rw [hfi, hfj]; rfl)
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hlook i hi hfi
            · exact hρ.1 c hc
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hjs
            · exact hρ.2 c hc
        · split at h
          · rename_i hij hfi hfj
            cases h
            intro b hb
            rw [List.mem_singleton.mp hb]
            have his : i ∈ is := hunfixed i hfi
            refine ⟨fun c hc => ?_, fun c hc => ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact hlook j hj hfj
              · exact hρ.1 c hc
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact his
              · exact hρ.2 c hc
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hρ

/-- **The slots the matching of equation guards binds**, where its binders are slot binders: slots
it was given, or slots of the guards other than slot binders (`matchEqGuard_vals`). -/
theorem matchEqGuards_vals {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop}
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hρ : (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (hes : ∀ a ∈ es, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ is ∨ P t)
    (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId))
    (h : (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ) :
    (∀ c ∈ ρ', P c.2) ∧ ∀ c ∈ ρ', c.1 ∈ is :=
  matchEqGuards_inv (E := fun a => ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ is ∨ P t)
    (I := fun _ ρ => (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (fun _ _ _ _ he hρ hm => matchEqGuard_vals he hρ hm) es σ ρ hes hρ (σ', ρ') h

/-- **The slots of a guarded universal's equation guards are its slot binders, or free slots of
the formula.** -/
theorem guardedOf_eqs_free {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ a ∈ g.eqs, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ g.is ∨ t ∈ φ.freeTimeMetas := by
  have his := guardedOf_is h
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : ∀ t ∈ body.freeTimeMetas, t ∈ φ.freeTimeMetas ∨ t ∈ is := fun t ht => by
    have hb : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    have hi : is = (φ.peelAllAux [] []).2.1 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [hb] at ht
    rw [hi]
    exact mem_freeTimeMetas_peelAllAux φ [] [] ht
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  have hfree : ∀ (a : FormulaAtom Sig) t, t ∈ (NNFFormula.atom false a).timeMetas →
      t ∈ (NNFFormula.atom false a).freeTimeMetas := fun a t ht => by
    simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
      NNFFormula.freeTimeMetas] using ht
  intro a ha t ht
  have ht := hfree a t ht
  have key : ∀ d ∈ body.disjuncts, negEqAtom? d = some a → t ∈ φ.freeTimeMetas ∨ t ∈ is :=
    fun d hd hda => by
      rw [← negEqAtom?_some hda] at ht
      exact hbody t (mem_freeTimeMetas_of_mem_disjuncts hd ht)
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
    exact (key d (mem_disjuncts_of_split (.inl hd)) hda).symm
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
    exact (key d (mem_disjuncts_of_split (.inr hd)) hda).symm

end SearchInstances

end Tamalean.Metatheory.Refutation.Search
