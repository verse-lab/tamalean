module

public import Tamalean.Metatheory.Search.GuardsModuloDefs
import Tamalean.Metatheory.Search.MatchModuloComplete
import Tamalean.Metatheory.Search.GuardsMatch
import Tamalean.Metatheory.Search.MatchModuloShapes
import Tamalean.Metatheory.Search.EquationMoves
import Tamalean.Metatheory.Search.RealizationSound
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# The saturation's equation guards over normal forms

Over a carrier that is not structural the saturation matches a guarded universal's equation
guards modulo the theory (`matchEqGuard` with `modE`): at `s = t` one side of which has its
binders bound, it matches the other side syntactically against the bound side after the
bindings, and modulo AC on normal forms (`matchModAC`).  This file proves that the matcher's
passes bind every binder at its value modulo the normalizer (`BindsAtN`), where the guards hold
and the scope's symbolic passes (`eqsArgwise`) find every binder a guard binds at argument-wise
positions of the side that binds it (`mem_matchEqGuards_of_guardedOfN`).

* **In lockstep with the scope.**  From bindings that bind exactly the binders and slot binders
  the scope's run has bound, the matcher reads a guard exactly where the run does
  (`matchEqGuard_isNone_eq`), and binds exactly the binders the run binds after it; so the passes
  of the two read the same guards, and a guard read with a side `pat` that has a binder still
  unbound has those binders at argument-wise positions of `pat`.
* **One guard.**  Where `pat` matches the bound side after the bindings syntactically, each new
  binding is a part of the bound side, whose value the normal form fixes, the binder sitting at an
  argument-wise position (`normTerm_var_eq_of_argwisePath`).  Otherwise the normal form of the
  bound side is the instance of the normal form of `pat` at the normal forms of patterns of the
  binders' values (`exists_pattern_of_subterm_normTerm`, `normPat_subst_instVars`), which the
  matcher modulo AC finds (`matchModAC_complete`); every pattern it binds is a part of a normal
  form, or an AC spine of such parts, so applies no destructor and is well formed
  (`matchModAC_passes`).
* **The definitions.**  No binder is a variable of the leaf's definitions (`BindersApart`), and
  the definitions leave a pattern the matcher may bind alone, its variables having their names
  under the construction's valuation; so the matcher reads both sides as they stand.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-! ## What a match modulo AC binds -/

/-- An `f`-spine of patterns that pass a test passes it, where the test admits `f` with two
arguments and the spine has an element. -/
private theorem acSpine_passes {f : Sig.FunSym} (hf : P.app f 2 = true) :
    ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes P = true) →
      (acSpine f hs).passes P = true
  | [], h, _ => absurd rfl h
  | [p], _, h => h p List.mem_cons_self
  | p :: q :: hs, _, h => by
      have hrest := acSpine_passes hf (q :: hs) (List.cons_ne_nil _ _)
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hp := h p List.mem_cons_self
      show (GTermPattern.func f [p, acSpine f (q :: hs)]).passes P = true
      simp [GTermPattern.passes_func, hf, hp, hrest]

/-- Binding variables to `f`-spines of nonempty hands of patterns that pass a test keeps it. -/
private theorem foldl_spines_passes {f : Sig.FunSym} (hf : P.app f 2 = true) :
    ∀ (vs : List (TermMetaId × List Sig.GTermPattern)) (σ : Bindings Sig),
      (∀ v ∈ vs, v.2 ≠ [] ∧ ∀ x ∈ v.2, x.passes P = true) → σ.Passes P →
      (vs.foldl (fun σ (v, h) => (v, acSpine f h) :: σ) σ).Passes P
  | [], σ, _, hσ => hσ
  | (v, h) :: vs, σ, hvs, hσ => by
      simp only [List.foldl_cons]
      have hv := hvs (v, h) List.mem_cons_self
      exact foldl_spines_passes hf vs _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (List.forall_mem_cons.mpr ⟨acSpine_passes hf h hv.1 hv.2, hσ⟩)

/-- **Matching the elements of an AC pattern against those of the subject binds what the matcher
binds, and spines of subject elements**, which pass every test the subject passes that admits the
symbol with two arguments. -/
private theorem matchElems_passes {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym} (hf : P.app f 2 = true)
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, r.passes P = true → s.passes P = true → σ.Passes P →
      ∀ σ' ∈ m r s σ, σ'.Passes P)
    {ps ss : List Sig.GTermPattern} {σ : Bindings Sig} {capped : Bool}
    (hps : ∀ p ∈ ps, p.passes P = true)
    (hss : ∀ s ∈ ss, s.passes P = true) (hσ : σ.Passes P) :
    ∀ σ' ∈ matchElems vars eq f m ps ss σ capped, σ'.Passes P := by
  intro σ' hσ'
  simp only [matchElems, List.mem_flatMap] at hσ'
  obtain ⟨⟨σ₁, rest⟩, hd, hσ'⟩ := hσ'
  obtain ⟨hσ₁, hrest⟩ := matchDistinct_passes hm _ ss σ
    (fun p hp => hps p (List.mem_filter.mp hp).1) hss hσ _ hd
  dsimp only at hσ₁ hrest hσ'
  split at hσ'
  · cases hσ'
  · rename_i rest' hre
    have hrest' : ∀ x ∈ rest', x.passes P = true :=
      fun x hx => hrest x (mem_of_removeEach _ _ _ hre x hx)
    split at hσ'
    · cases hσ'
    split at hσ'
    · split at hσ'
      · rw [List.mem_singleton.mp hσ']; exact hσ₁
      · cases hσ'
    split at hσ'
    · cases hσ'
    obtain ⟨hands, hh, rfl⟩ := List.mem_map.mp hσ'
    refine foldl_spines_passes hf _ σ₁ (fun v hv => ⟨?_, fun x hx => hrest' x ?_⟩) hσ₁
    · have hne := List.all_eq_true.mp (List.mem_filter.mp hh).2 v.2 (List.of_mem_zip hv).2
      simpa using hne
    · exact mem_of_mem_deals hh v.2 (List.of_mem_zip hv).2 x hx

/-- **A match modulo AC of a pattern against a subject that pass a test binds patterns that pass
it**, from bindings that do, where the test admits each AC symbol it admits at all with two
arguments: a variable is bound to a part of the subject, or to an `f`-spine of elements of the
subject's `f`-spine at an AC symbol `f` of the pattern (`matchModAC_kept`, for any such test). -/
private theorem matchModAC_passes {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool}
    (hac : ∀ f k, acs.contains f = true → P.app f k = true → P.app f 2 = true) :
    ∀ (fuel : Nat) (p s : Sig.GTermPattern) (σ : Bindings Sig),
      p.passes P = true → s.passes P = true → σ.Passes P →
      ∀ σ' ∈ matchModAC acs vars eq capped fuel p s σ, σ'.Passes P
  | 0, _, _, _, _, _, _, σ', h => by simp [matchModAC] at h
  | _ + 1, .metaVar v, s, σ, _, hs, hσ, σ', h => by
      simp only [matchModAC] at h
      repeat' split at h
      all_goals first
        | (rw [List.mem_singleton.mp h]; exact hσ)
        | (rw [List.mem_singleton.mp h]; exact List.forall_mem_cons.mpr ⟨hs, hσ⟩)
        | cases h
  | _ + 1, .fresh _, _, σ, _, _, hσ, σ', h | _ + 1, .const _, _, σ, _, _, hσ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · rw [List.mem_singleton.mp h]; exact hσ
      · cases h
  | fuel + 1, .func f ps, .func g ss, σ, hp, hs, hσ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · cases h
      have hps := GTermPattern.args_passes hp
      have hss := GTermPattern.args_passes hs
      split at h
      · rename_i hfac
        have hf : P.app f 2 = true := by
          simp only [GTermPattern.passes_func, Bool.and_eq_true] at hp
          exact hac f _ hfac hp.1
        refine matchElems_passes hf
          (fun r s σ hr hs hσ => matchModAC_passes hac fuel r s σ hr hs hσ)
          (acElemsN_passes _ _ hp) (acElemsN_passes _ _ hs) hσ σ' h
      split at h
      · cases h
      refine foldl_flatMap_passes (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
      exact matchModAC_passes hac fuel x.1 x.2 σ (hps _ (List.of_mem_zip hx).1)
        (hss _ (List.of_mem_zip hx).2) hσ
  | _ + 1, .func _ _, .metaVar _, _, _, _, _, _, h | _ + 1, .func _ _, .fresh _, _, _, _, _, _, h
  | _ + 1, .func _ _, .const _, _, _, _, _, _, h => by simp [matchModAC] at h

/-- The carrier's AC symbols have two arguments: a test that applies no destructor and every
symbol at its arity admits an AC symbol it admits at all with two arguments. -/
private theorem acSymbols_app_two (T : GTheory Sig) :
    ∀ f k, (acSymbols T).contains f = true →
      (ShapeTest.noDestructor.inf ShapeTest.wellFormed : ShapeTest Sig).app f k = true →
      (ShapeTest.noDestructor.inf ShapeTest.wellFormed : ShapeTest Sig).app f 2 = true := by
  intro f k hc hk
  have hm : f ∈ acSymbols T := by simpa using hc
  simp only [acSymbols, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
  simp only [ShapeTest.inf_app, ShapeTest.noDestructor_app, ShapeTest.wellFormed_app,
    Bool.and_eq_true, beq_iff_eq] at hk ⊢
  exact ⟨hk.1, hm.2.1.1.symm⟩

/-! ## What a syntactic match binds -/

mutual

/-- **A syntactic match binds exactly the variables bound before and the pattern's.** -/
private theorem matchTermPat_isSome_iff : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → ∀ m,
      (σ'.lookup m).isSome = true ↔ (σ.lookup m).isSome = true ∨ m ∈ s.metas
  | .metaVar p, q, σ, σ', h, m => by
      simp only [matchTermPat] at h
      unfold Bindings.bind at h
      split at h
      · rename_i old hl
        split at h
        · cases h
          constructor
          · exact .inl
          · rintro (h | h)
            · exact h
            · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h
              subst h; simp [hl]
        · cases h
      · cases h
        by_cases hpm : p = m
        · subst hpm; simp
        · simp [Bindings.lookup_cons, hpm, Ne.symm hpm]
  | .fresh t, .fresh t', σ, σ', h, m => by
      simp only [matchTermPat] at h
      by_cases htt : t = t' <;> simp [htt] at h
      subst h; simp
  | .const t, .const t', σ, σ', h, m => by
      simp only [matchTermPat] at h
      by_cases htt : t = t' <;> simp [htt] at h
      subst h; simp
  | .func f xs, .func g ys, σ, σ', h, m => by
      simp only [matchTermPat] at h
      by_cases hfg : f = g <;> simp only [hfg, ite_true, ite_false] at h
      · rw [matchTermPatList_isSome_iff h m, GTermPattern.metas_func]
      · simp at h
  | .fresh _, .metaVar _, _, _, h, _ | .fresh _, .const _, _, _, h, _
  | .fresh _, .func _ _, _, _, h, _ | .const _, .metaVar _, _, _, h, _
  | .const _, .fresh _, _, _, h, _ | .const _, .func _ _, _, _, h, _
  | .func _ _, .metaVar _, _, _, h, _ | .func _ _, .fresh _, _, _, h, _
  | .func _ _, .const _, _, _, h, _ => by simp [matchTermPat] at h

/-- `matchTermPat_isSome_iff`, argument by argument. -/
private theorem matchTermPatList_isSome_iff :
    ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → ∀ m,
      (σ'.lookup m).isSome = true ↔ (σ.lookup m).isSome = true ∨ m ∈ xs.flatMap (·.metas)
  | [], [], σ, σ', h, m => by
      simp only [matchTermPatList, Option.some.injEq] at h
      subst h; simp
  | x :: xs, y :: ys, σ, σ', h, m => by
      simp only [matchTermPatList, Option.bind_eq_some_iff] at h
      obtain ⟨σ₁, h1, h2⟩ := h
      rw [matchTermPatList_isSome_iff h2 m, matchTermPat_isSome_iff h1 m, List.flatMap_cons,
        List.mem_append]
      tauto
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [matchTermPatList] at h

end

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Patterns under a substitution -/

section Subst

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {tv : Sig.TermValuation}

/-- **The substitute of a variable of a pattern is part of the substituted pattern**, so the
matcher may bind it where it may bind the substituted pattern. -/
private theorem Bindable.of_subst {τ : TermMetaId → Sig.GTermPattern} {m : TermMetaId} :
    ∀ p : Sig.GTermPattern, m ∈ p.metas → Bindable registry X tv (p.subst τ) →
      Bindable registry X tv (τ m) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro hm h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      simpa using h
  | fresh _ | const _ => intro hm; simp at hm
  | func f args ih =>
      intro hm h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      rw [GTermPattern.subst_func] at h
      exact ih a ha hma (h.args _ (List.mem_map.mpr ⟨a, ha, rfl⟩))

end Subst

/-- **A substitution that keeps the variables `vars` and puts in patterns without them keeps them
at argument-wise positions.** -/
private theorem varsArgwise_subst {arg : Sig.FunSym → Bool} {vars : List TermMetaId}
    {τ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, varsArgwise arg vars p = true →
      (∀ m ∈ p.metas, m ∈ vars → τ m = .metaVar m) →
      (∀ m ∈ p.metas, m ∉ vars → ∀ v ∈ (τ m).metas, v ∉ vars) →
      varsArgwise arg vars (p.subst τ) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _ hin hout
      by_cases hm : m ∈ vars
      · rw [GTermPattern.subst_metaVar, hin m (by simp) hm]; rfl
      · rw [GTermPattern.subst_metaVar]
        exact varsArgwise_of_metas _ (hout m (by simp) hm)
  | fresh _ | const _ => intro _ _ _; rfl
  | func f ps ih =>
      intro h hin hout
      rw [varsArgwise_func] at h
      rw [GTermPattern.subst_func, varsArgwise_func]
      have hmem : ∀ q ∈ ps, ∀ m ∈ q.metas, m ∈ (GTermPattern.func f ps).metas := fun q hq m hm => by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hm⟩
      refine ⟨fun hf q hq => ?_, fun hf v hv => ?_⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact ih q₀ hq₀ (h.1 hf q₀ hq₀) (fun m hm => hin m (hmem q₀ hq₀ m hm))
          fun m hm => hout m (hmem q₀ hq₀ m hm)
      · have hv' : v ∈ ((GTermPattern.func f ps).subst τ).metas := by
          rw [GTermPattern.subst_func]; exact hv
        obtain ⟨m, hm, hvm⟩ := exists_of_mem_metas_subst τ _ hv'
        by_cases hmv : m ∈ vars
        · exact absurd hmv (h.2 hf m hm)
        · exact hout m hm hmv v hvm

/-! ## The equation guards' matcher and the scope's run in lockstep -/

/-- Where the bindings bind exactly the binders `B` of `xs`, a side of an equation guard has a
binder they leave unbound exactly where it has one outside `B`. -/
private theorem unfixedIn_eq_of_dom {xs : List TermMetaId} {σ : Bindings Sig} {B : List TermMetaId}
    (hdom : ∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B) (p : Sig.GTermPattern) :
    unfixedIn xs σ p = p.metas.any fun y => xs.contains y && !B.contains y := by
  unfold unfixedIn
  congr 1
  funext y
  by_cases hy : y ∈ xs
  · have h := hdom y hy
    have hc : xs.contains y = true := List.contains_iff_mem.mpr hy
    rw [hc, Bool.true_and, Bool.true_and]
    cases h1 : (σ.lookup y).isSome <;> cases h2 : B.contains y <;>
      simp_all [Option.isNone_iff_eq_none]
  · have hc : xs.contains y = false := by simpa using hy
    rw [hc, Bool.false_and, Bool.false_and]

/-- The binders the bindings leave unbound are those outside `B`. -/
private theorem unboundIn_eq_of_dom {xs : List TermMetaId} {σ : Bindings Sig} {B : List TermMetaId}
    (hdom : ∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B) :
    unboundIn xs σ = xs.filter fun x => !B.contains x := by
  unfold unboundIn
  refine List.filter_congr fun x hx => ?_
  have h := hdom x hx
  cases h1 : (σ.lookup x).isSome <;> cases h2 : B.contains x <;>
    simp_all [Option.isNone_iff_eq_none]

/-- Where the slot bindings bind exactly the slot binders `S` of `is`, a slot is fixed for the
matcher exactly where it is fixed for the scope's run. -/
private theorem fixed_eq_of_slots {is : List TimeMetaId} {ρ : List (TimeMetaId × TimeMetaId)}
    {S : List TimeMetaId} (hslots : ∀ i ∈ is, ρ.any (·.1 == i) = true ↔ i ∈ S) (k : TimeMetaId) :
    (!is.contains k || ρ.any (·.1 == k)) = (!is.contains k || S.contains k) := by
  by_cases hk : k ∈ is
  · have h := hslots k hk
    have hc : is.contains k = true := List.contains_iff_mem.mpr hk
    rw [hc]
    cases h1 : ρ.any (·.1 == k) <;> cases h2 : S.contains k <;>
      simp_all
  · have hc : is.contains k = false := by simpa using hk
    rw [hc]
    rfl

/-- **The matcher reads an equation guard exactly where the scope's run does**, from bindings
that bind the binders and slot binders the run has bound. -/
private theorem matchEqGuard_isNone_eq {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {arg : Sig.FunSym → Bool} {B : List TermMetaId}
    {S : List TimeMetaId} (hdom : ∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B)
    (hslots : ∀ i ∈ is, ρ.any (·.1 == i) = true ↔ i ∈ S) (e : FormulaAtom Sig) :
    (matchEqGuard T acs modE defs n xs is capped σ ρ e).isNone =
      (eqArgwise? arg xs is B S e).isNone := by
  cases e with
  | mEq s t =>
      have hs := unfixedIn_eq_of_dom hdom s
      have ht := unfixedIn_eq_of_dom hdom t
      unfold unfixedIn at hs ht
      simp only [matchEqGuard, eqArgwise?, hs, ht]
      split
      · simp
      · split <;> simp
  | tEq i j =>
      simp only [matchEqGuard, eqArgwise?, fixed_eq_of_slots hslots i, fixed_eq_of_slots hslots j]
      split
      · simp
      · split
        · simp
        · split <;> simp
  | action _ _ | tLt _ _ => simp [matchEqGuard, eqArgwise?]

/-- **A guard the scope's run reads lies within the binders and slot binders bound after it.** -/
private theorem eqWithin_of_eqArgwise {arg : Sig.FunSym → Bool} {xs : List TermMetaId}
    {is : List TimeMetaId} {B B' : List TermMetaId} {S S' : List TimeMetaId} {ok : Bool}
    {e : FormulaAtom Sig} (h : eqArgwise? arg xs is B S e = some (ok, B', S')) :
    EqWithin xs is (· ∈ B') (· ∈ S') e := by
  cases e with
  | mEq s t =>
      have hin : ∀ p : Sig.GTermPattern,
          (p.metas.any fun y => xs.contains y && !B.contains y) = false →
          ∀ y ∈ p.metas, y ∈ xs → y ∈ B := by
        intro p hp y hy hyx
        have := List.any_eq_false.mp hp y hy
        exact (by simpa using this : y ∈ xs → y ∈ B) hyx
      refine ⟨fun y hy hyx => ?_, fun i hi => by simp [eqSlots] at hi⟩
      simp only [eqArgwise?] at h
      simp only [eqTermMetas, List.mem_append] at hy
      cases hs : (s.metas.any fun y => xs.contains y && !B.contains y) <;>
        cases ht : (t.metas.any fun y => xs.contains y && !B.contains y) <;>
        simp only [hs, ht, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
          reduceCtorEq] at h
      · obtain ⟨-, rfl, -⟩ := h
        rcases hy with hy | hy
        · exact hin s hs y hy hyx
        · exact hin t ht y hy hyx
      · obtain ⟨-, rfl, -⟩ := h
        rcases hy with hy | hy
        · exact List.mem_append_left _ (hin s hs y hy hyx)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hy, by simpa using hyx⟩)
      · obtain ⟨-, rfl, -⟩ := h
        rcases hy with hy | hy
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hy, by simpa using hyx⟩)
        · exact List.mem_append_left _ (hin t ht y hy hyx)
  | tEq i j =>
      refine ⟨fun y hy => by simp [eqTermMetas] at hy, fun k hk hkis => ?_⟩
      have hfix : ∀ k, (!is.contains k || S.contains k) = true → k ∈ is → k ∈ S := by
        intro k hk hkis
        exact (by simpa using hk : k ∉ is ∨ k ∈ S).resolve_left (not_not.mpr hkis)
      simp only [eqSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
      simp only [eqArgwise?] at h
      split at h
      · rename_i hij
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        simp only [Bool.and_eq_true] at hij
        rcases hk with rfl | rfl
        · exact hfix _ hij.1 hkis
        · exact hfix _ hij.2 hkis
      · split at h
        · rename_i hi
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl⟩ := h
          rcases hk with rfl | rfl
          · exact List.mem_cons_of_mem _ (hfix _ hi hkis)
          · exact List.mem_cons_self
        · split at h
          · rename_i hj
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl⟩ := h
            rcases hk with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hfix _ hj hkis)
          · cases h
  | action _ _ | tLt _ _ =>
      exact ⟨fun y hy => by simp [eqTermMetas] at hy, fun i hi => by simp [eqSlots] at hi⟩

/-! ## One equation guard -/

/-- The matcher modulo the theory at an equation guard one side `pat` of which has a binder still
unbound and the other side `fixed` none: the syntactic matches of `pat` against `fixed` after the
bindings, as it stands and after the definitions, then the matches modulo AC of the normal forms
that equal none of them modulo the theory. -/
private theorem matchEqGuard_mEq_modE {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {pat fixed : Sig.GTermPattern} {e : FormulaAtom Sig}
    (he : e = .mEq pat fixed ∨ e = .mEq fixed pat)
    (hpat : unfixedIn xs σ pat = true) (hfixed : unfixedIn xs σ fixed = false) :
    matchEqGuard T acs true defs n xs is capped σ ρ e = some ((
      ((matchTermPat pat (fixed.subst σ.toSubst) σ).toList ++
        (matchTermPat pat (resolveN defs n (fixed.subst σ.toSubst)) σ).toList).eraseDups ++
      (matchModAC acs.get (unboundIn xs σ) (fun p q => decide (p = q) || openEq T p q) capped
          (patSize (normPat T (resolveN defs n (pat.subst σ.toSubst))))
          (normPat T (resolveN defs n (pat.subst σ.toSubst)))
          (normPat T (resolveN defs n (fixed.subst σ.toSubst))) σ).filter fun σ' =>
        !(((matchTermPat pat (fixed.subst σ.toSubst) σ).toList ++
          (matchTermPat pat (resolveN defs n (fixed.subst σ.toSubst)) σ).toList).eraseDups.any
            (sameBindingsModE T defs n · σ'))).map (·, ρ)) := by
  simp only [unfixedIn] at hpat hfixed
  rcases he with rfl | rfl
  · simp only [matchEqGuard, hpat, hfixed, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rfl
  · simp only [matchEqGuard, hpat, hfixed, Bool.not_true, Bool.not_false, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The test of no destructor and every symbol at its arity. -/
private theorem passes_noDestructor_wellFormed (p : Sig.GTermPattern) :
    p.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) =
      (p.constructorOnly && p.wellFormed) := by
  rw [GTermPattern.passes_inf, GTermPattern.passes_noDestructor,
    GTermPattern.passes_wellFormed]

/-- **The matcher modulo the theory extends bindings at their values modulo the normalizer to
the side `pat` of an equation guard that holds, whose other side `fixed` has its binders bound**,
where the binders of `pat` still unbound sit at argument-wise positions of it, binding exactly the
variables of `pat`.  Where `pat` matches `fixed` after the bindings syntactically, the matcher
binds each new variable to the part of it at the variable's position, whose value the normal form
fixes (`normTerm_var_eq_of_argwisePath`).  Otherwise the matcher modulo AC finds the instance of
the normal form of `pat` at patterns of the variables' values
(`exists_pattern_of_subterm_normTerm`),
normalized, which is the normal form of `fixed` (`normPat_subst_instVars`,
`openEq_of_evalT_openNames`): `matchModAC_complete`.  The definitions leave both sides alone: a
binder is no variable of a definition, and a pattern the matcher may bind is resolved. -/
private theorem mem_matchEqGuard_side {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {tv : Sig.TermValuation} (hfaith : OpenNamesFaithful registry X)
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    {acs : Thunk (List Sig.FunSym)} (hacs : acs.get = acSymbols registry.theory)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    (hfixB : ∀ x ∈ xs, defsSubst defs x = .metaVar x)
    (hfixR : ∀ r, Bindable registry X tv r → ∀ m ∈ r.metas, defsSubst defs m = .metaVar m)
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {pat fixed : Sig.GTermPattern} {e : FormulaAtom Sig}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : e = .mEq pat fixed ∨ e = .mEq fixed pat)
    (hpat : unfixedIn xs σ pat = true) (hfixed : unfixedIn xs σ fixed = false)
    (hm : matchEqGuard registry.theory acs true defs n xs is capped σ ρ e = some bs)
    (hpw : PatWithin (openBase registry X) (usedNames registry X) pat)
    (hpc : pat.constructorOnly = true) (hpf : pat.wellFormed = true)
    (hfw : PatWithin (openBase registry X) (usedNames registry X) fixed)
    (hfc : fixed.constructorOnly = true) (hff : fixed.wellFormed = true)
    (hval : registry.theory.normTerm (pat.eval θ) = registry.theory.normTerm (fixed.eval θ))
    (hfree : ∀ y ∈ pat.metas ++ fixed.metas, y ∉ xs → (σ.lookup y).isSome = true)
    (hU : varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) pat = true)
    (hσ : BindsAtN registry X tv xs θ σ) :
    ∃ σ', (σ', ρ) ∈ bs ∧ BindsAtN registry X tv xs θ σ' ∧ Bindings.Sub σ σ' ∧
      ∀ y, (σ'.lookup y).isSome = true ↔ (σ.lookup y).isSome = true ∨ y ∈ pat.metas := by
  rw [matchEqGuard_mEq_modE he hpat hfixed, Option.some.injEq] at hm
  subst hm
  simp only [unfixedIn] at hfixed
  have hσP : σ.Passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) := fun b hb => by
    rw [passes_noDestructor_wellFormed, (hσ.entries b hb).1, (hσ.entries b hb).2]; rfl
  have hbound : ∀ y, (σ.lookup y).isSome = true → ∃ r, σ.lookup y = some r ∧ σ.toSubst y = r :=
    fun y hy => by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hy
      exact ⟨r, hr, by simp [Bindings.toSubst, hr]⟩
  have hfixedB : ∀ y ∈ fixed.metas, (σ.lookup y).isSome = true := by
    intro y hy
    by_cases hyx : y ∈ xs
    · have h := List.any_eq_false.mp hfixed y hy
      simp only [List.contains_iff_mem.mpr hyx, Bool.true_and, Option.isNone_iff_eq_none] at h
      exact Option.isSome_iff_ne_none.mpr h
    · exact hfree y (List.mem_append_right _ hy) hyx
  have hside : ∀ y ∈ pat.metas, (∃ r, σ.lookup y = some r ∧ σ.toSubst y = r) ∨
      (y ∈ unboundIn xs σ ∧ σ.toSubst y = .metaVar y) := by
    intro y hy
    cases hl : σ.lookup y with
    | some r => exact .inl ⟨r, rfl, by simp [Bindings.toSubst, hl]⟩
    | none =>
        have hyx : y ∈ xs := by
          by_contra hyx
          have := hfree y (List.mem_append_left _ hy) hyx
          simp [hl] at this
        exact .inr ⟨List.mem_filter.mpr ⟨hyx, by simp [hl]⟩, by simp [Bindings.toSubst, hl]⟩
  -- the fixed side after the bindings
  obtain ⟨q, hq⟩ : ∃ q, fixed.subst σ.toSubst = q := ⟨_, rfl⟩
  have hqB : Bindable registry X tv q := hq ▸ Bindable.subst fixed hfw hfc hff fun m hm => by
    obtain ⟨r, hr, he⟩ := hbound m (hfixedB m hm)
    rw [he]
    exact (hσ.lookup m r hr).1
  have hqx : ∀ v ∈ q.metas, v ∉ xs := by
    intro v hv
    rw [← hq] at hv
    obtain ⟨m, hm, hvm⟩ := exists_of_mem_metas_subst _ fixed hv
    obtain ⟨r, hr, he⟩ := hbound m (hfixedB m hm)
    rw [he] at hvm
    exact (hσ.lookup m r hr).2.1 v hvm
  have hqres : resolveN defs n q = q := resolveN_of_fixed (GTermPattern.subst_eq_self_of q (hfixR q hqB)) n
  have hqv : registry.theory.normTerm (q.eval (openNames registry X)) =
      registry.theory.normTerm (pat.eval θ) := by
    rw [hval, ← hq, GTermPattern.eval_subst]
    refine normTerm_eval_congr _ fixed fun m hm => ?_
    obtain ⟨r, hr, he⟩ := hbound m (hfixedB m hm)
    rw [he, (hσ.lookup m r hr).2.2, hθ]
  have hqP : q.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) = true := by
    rw [passes_noDestructor_wellFormed, hqB.ctor, hqB.wf]; rfl
  rw [hq, hqres]
  cases hsyn : matchTermPat pat q σ with
  | some σ₀ =>
      -- the syntactic match: the new bindings are parts of the fixed side
      have hsub := GTermPattern.matchTermPat_sub hsyn
      have hinst : pat.subst σ₀.toSubst = q :=
        GTermPattern.matchTermPat_subst hsyn σ₀ (Bindings.Sub.refl _)
      have hiff := matchTermPat_isSome_iff hsyn
      refine ⟨σ₀, List.mem_map.mpr ⟨σ₀, List.mem_append_left _
        (List.mem_eraseDups.mpr (by simp)), rfl⟩, ⟨fun m p hp => ?_, fun b hb => ?_⟩, hsub, hiff⟩
      · cases hl : σ.lookup m with
        | some p' =>
            rw [hsub m p' hl, Option.some.injEq] at hp
            subst hp
            exact hσ.lookup m p' hl
        | none =>
            have hmp : m ∈ pat.metas :=
              ((hiff m).mp (by simp [hp])).resolve_left (by simp [hl])
            rcases hside m hmp with ⟨r, hr, -⟩ | ⟨hmU, -⟩
            · rw [hl] at hr; cases hr
            have hts : σ₀.toSubst m = p := by simp [Bindings.toSubst, hp]
            have hpB : Bindable registry X tv p := by
              have := Bindable.of_subst (τ := σ₀.toSubst) pat hmp (by rw [hinst]; exact hqB)
              rwa [hts] at this
            refine ⟨hpB, fun v hv => hqx v ?_, ?_⟩
            · rw [← hinst]
              exact Spec.GTermPattern.mem_metas_subst_of_mem _ pat hmp (by rw [hts]; exact hv)
            · have h := normTerm_var_eq_of_argwisePath (T := registry.theory)
                (ν₁ := fun v => (σ₀.toSubst v).eval (openNames registry X)) (ν₂ := θ) pat
                (argwisePath?_of_varsArgwise hmU pat hmp hU)
                (by rw [← GTermPattern.eval_subst, hinst, hqv])
              rw [hθ] at h
              simpa only [hts] using h
      · have h := matchTermPat_passes hsyn hqP hσP b hb
        rw [passes_noDestructor_wellFormed, Bool.and_eq_true] at h
        exact h
  | none =>
      -- the match modulo the theory
      obtain ⟨R, hR⟩ : ∃ R, pat.subst σ.toSubst = R := ⟨_, rfl⟩
      rw [hR]
      have hRmeta : ∀ v ∈ R.metas, (v ∈ unboundIn xs σ → v ∈ pat.metas) ∧
          (v ∉ unboundIn xs σ → ∃ r, Bindable registry X tv r ∧ v ∈ r.metas) := by
        intro v hv
        rw [← hR] at hv
        obtain ⟨m, hm, hvm⟩ := exists_of_mem_metas_subst _ pat hv
        rcases hside m hm with ⟨r, hr, he⟩ | ⟨hmU, he⟩
        · rw [he] at hvm
          have hvx := (hσ.lookup m r hr).2.1 v hvm
          exact ⟨fun hvU => absurd (List.mem_filter.mp hvU).1 hvx,
            fun _ => ⟨r, (hσ.lookup m r hr).1, hvm⟩⟩
        · rw [he] at hvm
          simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hvm
          subst hvm
          exact ⟨fun _ => hm, fun h => absurd hmU h⟩
      have hRres : resolveN defs n R = R := resolveN_of_fixed (GTermPattern.subst_eq_self_of R fun v hv => by
        by_cases hvU : v ∈ unboundIn xs σ
        · exact hfixB v (List.mem_filter.mp hvU).1
        · obtain ⟨r, hr, hvr⟩ := (hRmeta v hv).2 hvU
          exact hfixR r hr v hvr) n
      rw [hRres]
      have hRP : R.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) = true := by
        rw [← hR]
        exact GTermPattern.passes_subst hσP.toSubst pat
          (by rw [passes_noDestructor_wellFormed, hpc, hpf]; rfl)
      have hRc : R.constructorOnly = true ∧ R.wellFormed = true := by
        rw [passes_noDestructor_wellFormed, Bool.and_eq_true] at hRP
        exact hRP
      have hRw : PatWithin (openBase registry X) (usedNames registry X) R := by
        rw [← hR]
        refine patWithin_subst (fun m => ?_) pat hpw
        cases hl : σ.lookup m with
        | some r =>
            rw [show σ.toSubst m = r by simp [Bindings.toSubst, hl]]
            exact (hσ.lookup m r hl).1.within
        | none =>
            rw [show σ.toSubst m = .metaVar m by simp [Bindings.toSubst, hl]]
            exact ⟨Nat.zero_le _, by simp [patConsts]⟩
      have hRU : varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) R = true := by
        rw [← hR]
        refine varsArgwise_subst pat hU (fun m hm hmU => ?_) fun m hm hmU v hv hvU => ?_
        · rcases hside m hm with ⟨r, hr, -⟩ | ⟨-, he⟩
          · simp [unboundIn, hr] at hmU
          · exact he
        · rcases hside m hm with ⟨r, hr, he⟩ | ⟨hmU', -⟩
          · rw [he] at hv
            exact (hσ.lookup m r hr).2.1 v hv (List.mem_filter.mp hvU).1
          · exact hmU hmU'
      obtain ⟨hPc, hPf, hPm, -⟩ := normPat_bindable hK hL hRc.1 hRc.2
      have hPU := varsArgwise_normPat hK hRc.1 hRU
      -- patterns of the values of the binders `pat` binds
      have hex : ∀ x, ∃ qx : Sig.GTermPattern, x ∈ unboundIn xs σ → x ∈ pat.metas →
          qx.eval (openNames registry X) = θ x ∧ Bindable registry X tv qx ∧
            ∀ v ∈ qx.metas, v ∉ xs := by
        intro x
        by_cases hx : x ∈ unboundIn xs σ ∧ x ∈ pat.metas
        · have hsubt : (θ x).IsSubterm
              (registry.theory.normTerm (q.eval (openNames registry X))) := by
            have := isSubterm_normTerm_of_argwisePath (ν := θ) pat
              (argwisePath?_of_varsArgwise hx.1 pat hx.2 hU)
            rwa [hθ, ← hqv] at this
          obtain ⟨qx, hqxv, hqxw, hqxc, hqxf, hqxm⟩ :=
            exists_pattern_of_subterm_normTerm hK hL hqB.within hqB.ctor hqB.wf hsubt
          exact ⟨qx, fun _ _ => ⟨hqxv, ⟨hqxw, hqxc, hqxf, fun m hm => hqB.named m (hqxm m hm)⟩,
            fun v hv => hqx v (hqxm v hv)⟩⟩
        · exact ⟨.metaVar x, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
      obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : TermMetaId → Sig.GTermPattern, ∀ x, x ∈ unboundIn xs σ →
          x ∈ pat.metas → (τ₀ x).eval (openNames registry X) = θ x ∧
            Bindable registry X tv (τ₀ x) ∧ ∀ v ∈ (τ₀ x).metas, v ∉ xs :=
        ⟨fun x => Classical.choose (hex x), fun x => Classical.choose_spec (hex x)⟩
      -- the instance of `pat` at them has the value of `fixed` modulo the theory
      have hI : ∀ v ∈ R.metas, Bindable registry X tv (instVars (unboundIn xs σ) τ₀ v) := by
        intro v hv
        by_cases hvU : v ∈ unboundIn xs σ
        · rw [show instVars (unboundIn xs σ) τ₀ v = τ₀ v by simp [instVars, hvU]]
          exact (hτ₀ v hvU ((hRmeta v hv).1 hvU)).2.1
        · rw [show instVars (unboundIn xs σ) τ₀ v = .metaVar v by simp [instVars, hvU]]
          obtain ⟨r, hr, hvr⟩ := (hRmeta v hv).2 hvU
          exact ⟨⟨Nat.zero_le _, by simp [patConsts]⟩, rfl, rfl, fun m hm => by
            simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
            subst hm
            exact hr.named _ hvr⟩
      have hZB : Bindable registry X tv (R.subst (instVars (unboundIn xs σ) τ₀)) :=
        Bindable.subst R hRw hRc.1 hRc.2 hI
      have hZv : registry.theory.normTerm
          ((R.subst (instVars (unboundIn xs σ) τ₀)).eval (openNames registry X)) =
            registry.theory.normTerm (pat.eval θ) := by
        rw [GTermPattern.eval_subst, ← hR, GTermPattern.eval_subst]
        refine normTerm_eval_congr _ pat fun m hm => ?_
        rcases hside m hm with ⟨r, hr, he⟩ | ⟨hmU, he⟩
        · rw [he, GTermPattern.eval_congr r (tv₂ := openNames registry X) fun v hv => by
            have hvU : v ∉ unboundIn xs σ := fun hvU =>
              (hσ.lookup m r hr).2.1 v hv (List.mem_filter.mp hvU).1
            simp [instVars, hvU], (hσ.lookup m r hr).2.2, hθ]
        · rw [he]
          simp only [GTermPattern.eval_metaVar, instVars,
            List.contains_iff_mem.mpr hmU, ↓reduceIte]
          rw [(hτ₀ m hmU hm).1]
      have hopen : openEq registry.theory (R.subst (instVars (unboundIn xs σ) τ₀)) q = true :=
        openEq_of_evalT_openNames hgen hfaith hZB.ctor hqB.ctor hZB.within hqB.within
          (by simp only [GTermPattern.evalT]; rw [hZv, hqv])
      have hQ : normPat registry.theory q = (normPat registry.theory R).subst
          (instVars (unboundIn xs σ) fun v => normPat registry.theory (τ₀ v)) := by
        rw [← normPat_subst_instVars _ (normPat_idem _ R) hPU, normPat_subst_normPat]
        exact (normPat_eq_of_openEq hopen).symm
      obtain ⟨σ', hσ', hext⟩ := matchModAC_complete (acs := acSymbols registry.theory)
        (vars := unboundIn xs σ) (eq := fun p q => decide (p = q) || openEq registry.theory p q)
        (capped := capped) (τ := fun v => normPat registry.theory (τ₀ v)) (by simp)
        (patSize (normPat registry.theory R)) (normPat registry.theory R) σ (Nat.le_refl _)
        (acBinary_of_wellFormed _ hPf) (varsCongruent_of_varsArgwise _ hPU)
        (agrees_unboundIn xs _ σ)
      rw [← hQ] at hσ'
      obtain ⟨hqnc, hqnf, -, -⟩ := normPat_bindable hK hL hqB.ctor hqB.wf
      refine ⟨σ', List.mem_map.mpr ⟨σ', List.mem_append_right _
        (List.mem_filter.mpr ⟨by rw [hacs]; exact hσ', by simp⟩), rfl⟩,
        ⟨fun v p hp => ?_, fun b hb => ?_⟩, fun v p hp => by rw [hext v, hp]; rfl, fun y => ?_⟩
      · rw [hext v] at hp
        cases hl : σ.lookup v with
        | some p' =>
            rw [hl] at hp
            cases hp
            exact hσ.lookup v _ hl
        | none =>
            rw [hl, Option.none_or] at hp
            split at hp
            · rename_i hS
              cases hp
              simp only [Bool.and_eq_true, List.contains_iff_mem] at hS
              obtain ⟨hv1, hv2, hv3⟩ := hτ₀ v hS.1 ((hRmeta v (hPm v hS.2)).1 hS.1)
              obtain ⟨c, f, mm, w⟩ := normPat_bindable hK hL hv2.ctor hv2.wf
              refine ⟨⟨w _ _ hv2.within, c, f, fun m hm => hv2.named m (mm m hm)⟩,
                fun u hu => hv3 u (mm u hu), ?_⟩
              rw [normTerm_eval_normPat, hv1, hθ]
            · cases hp
      · have h := matchModAC_passes (acSymbols_app_two registry.theory) _ _ _ σ
          (by rw [passes_noDestructor_wellFormed, hPc, hPf]; rfl)
          (by rw [passes_noDestructor_wellFormed, hqnc, hqnf]; rfl) hσP σ' hσ' b hb
        rw [passes_noDestructor_wellFormed, Bool.and_eq_true] at h
        exact h
      · rw [hext y]
        cases hl : σ.lookup y with
        | some r => simp
        | none =>
            simp only [Option.none_or, Option.isSome_none, Bool.false_eq_true, false_or]
            constructor
            · intro h
              split at h
              · rename_i hS
                simp only [Bool.and_eq_true, List.contains_iff_mem] at hS
                exact (hRmeta y (hPm y hS.2)).1 hS.1
              · cases h
            · intro hy
              rcases hside y hy with ⟨r, hr, -⟩ | ⟨hyU, he⟩
              · rw [hl] at hr; cases hr
              have hyR : y ∈ R.metas := by
                rw [← hR]
                exact Spec.GTermPattern.mem_metas_subst_of_mem _ pat hy (by rw [he]; simp)
              have hyP := mem_metas_normPat_of_varsArgwise hK hRc.1 hRU y hyU hyR
              simp [hyU, hyP]


/-- **The matcher modulo the theory extends bindings at their values modulo the normalizer to an
equation guard that holds, in lockstep with the scope's run**: from bindings that bind the binders
`B` and the slot binders `S` the run has bound, where the run reads the guard and finds the
binders it binds at argument-wise positions, one of the extensions binds exactly the binders and
slot binders the run has bound after it (`mem_matchEqGuard_side`; at `#i = #j` as
`mem_matchEqGuard_of_eval`). -/
private theorem mem_matchEqGuardN {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {tv : Sig.TermValuation} (hfaith : OpenNamesFaithful registry X)
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    {acs : Thunk (List Sig.FunSym)} (hacs : acs.get = acSymbols registry.theory)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    (hfixB : ∀ x ∈ xs, defsSubst defs x = .metaVar x)
    (hfixR : ∀ r, Bindable registry X tv r → ∀ m ∈ r.metas, defsSubst defs m = .metaVar m)
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} {e : FormulaAtom Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {B B' : List TermMetaId} {S S' : List TimeMetaId}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (hsides : ∀ p ∈ eqSides e,
      PatWithin (openBase registry X) (usedNames registry X) p ∧ p.constructorOnly = true ∧
        p.wellFormed = true)
    (hhold : e.evalT registry.theory dt θ (overT is w iv))
    (hfree : ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true)
    (hσ : BindsAtN registry X tv xs θ σ) (hρ : ∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1)
    (hdom : ∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B)
    (hslots : ∀ i ∈ is, ρ.any (·.1 == i) = true ↔ i ∈ S)
    (harg : eqArgwise? (argwiseGate registry.theory) xs is B S e = some (true, B', S'))
    (hm : matchEqGuard registry.theory acs true defs n xs is capped σ ρ e = some bs) :
    ∃ b ∈ bs, BindsAtN registry X tv xs θ b.1 ∧ (∀ c ∈ b.2, c.1 ∈ is ∧ iv c.2 = w c.1) ∧
      Bindings.Sub σ b.1 ∧ (∀ c ∈ ρ, c ∈ b.2) ∧
      (∀ x ∈ xs, (b.1.lookup x).isSome = true ↔ x ∈ B') ∧
      ∀ i ∈ is, b.2.any (·.1 == i) = true ↔ i ∈ S' := by
  cases e with
  | mEq s t =>
      obtain ⟨hsw, hsc, hsf⟩ := hsides s (by simp [eqSides])
      obtain ⟨htw, htc, htf⟩ := hsides t (by simp [eqSides])
      have hst : registry.theory.normTerm (s.eval θ) = registry.theory.normTerm (t.eval θ) :=
        hhold
      have hus := unfixedIn_eq_of_dom hdom s
      have hut := unfixedIn_eq_of_dom hdom t
      simp only [eqArgwise?, ← hus, ← hut] at harg
      -- the domain after reading a side `pat`
      have hnew : ∀ (pat : Sig.GTermPattern) (σ' : Bindings Sig),
          (∀ y, (σ'.lookup y).isSome = true ↔ (σ.lookup y).isSome = true ∨ y ∈ pat.metas) →
          ∀ x ∈ xs, (σ'.lookup x).isSome = true ↔ x ∈ B ++ pat.metas.filter xs.contains := by
        intro pat σ' h x hx
        rw [h x, hdom x hx, List.mem_append, List.mem_filter, List.contains_iff_mem.mpr hx]
        simp
      cases hsu : unfixedIn xs σ s <;> cases htu : unfixedIn xs σ t <;>
        simp only [hsu, htu, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
          reduceCtorEq, true_and] at harg
      · -- both sides bound: the matcher leaves the guard to the checker
        obtain ⟨rfl, rfl⟩ := harg
        rw [matchEqGuard_mEq_bound hsu htu, Option.some.injEq] at hm
        subst hm
        exact ⟨(σ, ρ), List.mem_singleton_self _, hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
          hdom, hslots⟩
      · -- `t` has a binder still unbound
        obtain ⟨hU, rfl, rfl⟩ := harg
        rw [← unboundIn_eq_of_dom hdom] at hU
        obtain ⟨σ', hmem, hσ', hsub, hiff⟩ := mem_matchEqGuard_side hfaith hgen hK hL hacs hfixB
          hfixR hθ (.inr rfl) htu hsu hm htw htc htf hsw hsc hsf hst.symm
          (fun y hy hyx => hfree y (by
            simp only [eqTermMetas, List.mem_append] at hy ⊢; exact hy.symm) hyx) hU hσ
        exact ⟨(σ', ρ), hmem, hσ', hρ, hsub, fun c hc => hc, hnew t σ' hiff, hslots⟩
      · -- `s` has a binder still unbound
        obtain ⟨hU, rfl, rfl⟩ := harg
        rw [← unboundIn_eq_of_dom hdom] at hU
        obtain ⟨σ', hmem, hσ', hsub, hiff⟩ := mem_matchEqGuard_side hfaith hgen hK hL hacs hfixB
          hfixR hθ (.inl rfl) hsu htu hm hsw hsc hsf htw htc htf hst
          (fun y hy hyx => hfree y (by simpa only [eqTermMetas] using hy) hyx) hU hσ
        exact ⟨(σ', ρ), hmem, hσ', hρ, hsub, fun c hc => hc, hnew s σ' hiff, hslots⟩
  | tEq i j =>
      have heq : overT is w iv i = overT is w iv j := hhold
      simp only [eqArgwise?, ← fixed_eq_of_slots hslots i, ← fixed_eq_of_slots hslots j] at harg
      rw [matchEqGuard_tEq] at hm
      have hfix : ∀ k, (!is.contains k || ρ.any (·.1 == k)) = false → k ∈ is := by
        intro k hk
        simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hk
        exact List.contains_iff_mem.mp hk.1
      have hcons : ∀ (k : TimeMetaId) (sl : TimeMetaId), ∀ i' ∈ is,
          ((k, sl) :: ρ).any (·.1 == i') = true ↔ i' ∈ k :: S := by
        intro k sl i' hi'
        simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq, hslots i' hi', List.mem_cons]
        exact or_congr_left eq_comm
      cases hi : (!is.contains i || ρ.any (·.1 == i)) <;>
        cases hj : (!is.contains j || ρ.any (·.1 == j)) <;>
        simp only [hi, hj, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, true_and] at hm harg
      · -- `j` fixed: the matcher binds `i` to its slot
        obtain ⟨rfl, rfl⟩ := harg
        subst hm
        have hiis := hfix i hi
        refine ⟨(σ, (i, lookupSlot ρ j) :: ρ), List.mem_singleton_self _, hσ, fun c hc => ?_,
          Bindings.Sub.refl σ, fun c hc => List.mem_cons_of_mem _ hc, hdom, hcons i _⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨hiis, ?_⟩
          rw [iv_lookupSlot hρ hj, ← heq]
          simp [overT, hiis]
        · exact hρ c hc
      · -- `i` fixed: the matcher binds `j` to its slot
        obtain ⟨rfl, rfl⟩ := harg
        subst hm
        have hjis := hfix j hj
        refine ⟨(σ, (j, lookupSlot ρ i) :: ρ), List.mem_singleton_self _, hσ, fun c hc => ?_,
          Bindings.Sub.refl σ, fun c hc => List.mem_cons_of_mem _ hc, hdom, hcons j _⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨hjis, ?_⟩
          rw [iv_lookupSlot hρ hi, heq]
          simp [overT, hjis]
        · exact hρ c hc
      · -- both slots fixed
        obtain ⟨rfl, rfl⟩ := harg
        subst hm
        exact ⟨(σ, ρ), List.mem_singleton_self _, hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
          hdom, hslots⟩
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at hm
      simp only [eqArgwise?, Option.some.injEq, Prod.mk.injEq, true_and] at harg
      obtain ⟨rfl, rfl⟩ := harg
      subst hm
      exact ⟨(σ, ρ), List.mem_singleton_self _, hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
        hdom, hslots⟩

/-! ## The passes -/

/-- **A pass of the matcher modulo the theory over equation guards that hold, in lockstep with
the scope's pass** (`matchEqGuardsPass`, `eqsArgwisePass`): from bindings at their values modulo
the normalizer that bind the binders and slot binders the scope's run has bound, the pass extends
them to bindings at their values that bind those the scope's pass has bound after it, and leaves
the guards the scope's pass leaves; every guard it reads lies within the bindings at its end. -/
private theorem mem_matchEqGuardsPassN {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {tv : Sig.TermValuation} (hfaith : OpenNamesFaithful registry X)
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    {acs : Thunk (List Sig.FunSym)} (hacs : acs.get = acSymbols registry.theory)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    (hfixB : ∀ x ∈ xs, defsSubst defs x = .metaVar x)
    (hfixR : ∀ r, Bindable registry X tv r → ∀ m ∈ r.metas, defsSubst defs m = .metaVar m)
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
      (B : List TermMetaId) (S : List TimeMetaId),
      (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).1 = true →
      (∀ e ∈ es, ∀ p ∈ eqSides e,
        PatWithin (openBase registry X) (usedNames registry X) p ∧
          p.constructorOnly = true ∧ p.wellFormed = true) →
      (∀ e ∈ es, e.evalT registry.theory dt θ (overT is w iv)) →
      (∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true) →
      BindsAtN registry X tv xs θ σ → (∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1) →
      (∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B) →
      (∀ i ∈ is, ρ.any (·.1 == i) = true ↔ i ∈ S) →
      ∃ r ∈ matchEqGuardsPass registry.theory acs true defs n xs is capped es σ ρ,
        r.1 = (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).2.1 ∧
        BindsAtN registry X tv xs θ r.2.1 ∧ (∀ c ∈ r.2.2, c.1 ∈ is ∧ iv c.2 = w c.1) ∧
        Bindings.Sub σ r.2.1 ∧ (∀ c ∈ ρ, c ∈ r.2.2) ∧
        (∀ e ∈ es, e ∈ r.1 ∨ EqWithin xs is (fun y => (r.2.1.lookup y).isSome = true)
          (fun i => r.2.2.any (·.1 == i) = true) e) ∧
        (∀ x ∈ xs, (r.2.1.lookup x).isSome = true ↔
          x ∈ (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).2.2.1) ∧
        ∀ i ∈ is, r.2.2.any (·.1 == i) = true ↔
          i ∈ (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).2.2.2
  | [], σ, ρ, B, S, _, _, _, _, hσ, hρ, hd, hs =>
      ⟨([], σ, ρ), by simp [matchEqGuardsPass], by simp [eqsArgwisePass], hσ, hρ,
        Bindings.Sub.refl σ, fun c hc => hc, by simp, by simpa [eqsArgwisePass] using hd,
        by simpa [eqsArgwisePass] using hs⟩
  | e :: es, σ, ρ, B, S, hok, hsides, hhold, hfree, hσ, hρ, hd, hs => by
      have hsides' := fun e' he' => hsides e' (List.mem_cons_of_mem e he')
      have hhold' := fun e' he' => hhold e' (List.mem_cons_of_mem e he')
      have hnone := matchEqGuard_isNone_eq (T := registry.theory) (acs := acs) (modE := true)
        (defs := defs) (n := n) (capped := capped) (arg := argwiseGate registry.theory) hd hs e
      cases hm : matchEqGuard registry.theory acs true defs n xs is capped σ ρ e with
      | none =>
          -- the guard waits, for the scope's pass too
          rw [hm] at hnone
          have ha : eqArgwise? (argwiseGate registry.theory) xs is B S e = none := by
            cases h : eqArgwise? (argwiseGate registry.theory) xs is B S e
            · rfl
            · rw [h] at hnone; simp at hnone
          have hok' : (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).1 = true := by
            simpa [eqsArgwisePass, ha] using hok
          obtain ⟨r, hr, h0, h1, h2, h3, h4, h5, h6, h7⟩ := mem_matchEqGuardsPassN hfaith hgen hK
            hL hacs hfixB hfixR hθ es σ ρ B S hok' hsides' hhold'
            (fun e' he' => hfree e' (List.mem_cons_of_mem e he')) hσ hρ hd hs
          refine ⟨(e :: r.1, r.2), ?_, ?_, h1, h2, h3, h4, fun e' he' => ?_, ?_, ?_⟩
          · simp only [matchEqGuardsPass, hm]
            exact List.mem_map.mpr ⟨r, hr, rfl⟩
          · simp [eqsArgwisePass, ha, h0]
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact .inl List.mem_cons_self
            · rcases h5 e' he' with h | h
              · exact .inl (List.mem_cons_of_mem _ h)
              · exact .inr h
          · simpa [eqsArgwisePass, ha] using h6
          · simpa [eqsArgwisePass, ha] using h7
      | some bs =>
          -- both passes read the guard
          rw [hm] at hnone
          obtain ⟨⟨ok, B', S'⟩, ha⟩ :
              ∃ v, eqArgwise? (argwiseGate registry.theory) xs is B S e = some v := by
            cases h : eqArgwise? (argwiseGate registry.theory) xs is B S e
            · rw [h] at hnone; simp at hnone
            · exact ⟨_, rfl⟩
          have hok2 : ok = true ∧
              (eqsArgwisePass (argwiseGate registry.theory) xs is es B' S').1 = true := by
            simpa [eqsArgwisePass, ha] using hok
          obtain ⟨rfl, hok'⟩ := hok2
          obtain ⟨b, hb, hb1, hb2, hb3, hb4, hbd, hbs⟩ := mem_matchEqGuardN hfaith hgen hK hL hacs
            hfixB hfixR hθ (hsides e List.mem_cons_self) (hhold e List.mem_cons_self)
            (hfree e List.mem_cons_self) hσ hρ hd hs ha hm
          obtain ⟨r, hr, h0, h1, h2, h3, h4, h5, h6, h7⟩ := mem_matchEqGuardsPassN hfaith hgen hK
            hL hacs hfixB hfixR hθ es b.1 b.2 B' S' hok' hsides' hhold'
            (fun e' he' y hy hyx => hb3.isSome (hfree e' (List.mem_cons_of_mem e he') y hy hyx))
            hb1 hb2 hbd hbs
          refine ⟨r, ?_, ?_, h1, h2, hb3.trans h3, fun c hc => h4 c (hb4 c hc),
            fun e' he' => ?_, ?_, ?_⟩
          · simp only [matchEqGuardsPass, hm]
            exact List.mem_flatMap.mpr ⟨b, hb, hr⟩
          · simp [eqsArgwisePass, ha, h0]
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact .inr ((eqWithin_of_eqArgwise ha).mono
                (fun y hy hyB => h3.isSome ((hbd y hy).mpr hyB))
                fun i hi hiS => any_fst_of_sub h4 ((hbs i hi).mpr hiS))
            · exact h5 e' he'
          · simpa [eqsArgwisePass, ha] using h6
          · simpa [eqsArgwisePass, ha] using h7

/-- **The matcher's passes modulo the theory, in lockstep with the scope's passes, extend
bindings at their values modulo the normalizer to equation guards that hold and that bind their
binders from the bound ones (`EqsBind`), and they bind every binder and slot binder of the
guards** (`mem_matchEqGuardsFrom_of_bind`, with the scope's passes asking that each guard read
bind its binders at argument-wise positions). -/
private theorem mem_matchEqGuardsFromN {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {tv : Sig.TermValuation} (hfaith : OpenNamesFaithful registry X)
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    {acs : Thunk (List Sig.FunSym)} (hacs : acs.get = acSymbols registry.theory)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    (hfixB : ∀ x ∈ xs, defsSubst defs x = .metaVar x)
    (hfixR : ∀ r, Bindable registry X tv r → ∀ m ∈ r.metas, defsSubst defs m = .metaVar m)
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (B : List TermMetaId) (S : List TimeMetaId),
      es.length < fuel →
      eqsArgwise (argwiseGate registry.theory) xs is fuel es B S = true →
      EqsBind xs is (fun y => (σ.lookup y).isSome = true) (fun i => ρ.any (·.1 == i) = true) es →
      (∀ e ∈ es, ∀ p ∈ eqSides e,
        PatWithin (openBase registry X) (usedNames registry X) p ∧
          p.constructorOnly = true ∧ p.wellFormed = true) →
      (∀ e ∈ es, e.evalT registry.theory dt θ (overT is w iv)) →
      (∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true) →
      BindsAtN registry X tv xs θ σ → (∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1) →
      (∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B) →
      (∀ i ∈ is, ρ.any (·.1 == i) = true ↔ i ∈ S) →
      ∃ σ' ρ', (σ', ρ') ∈ matchEqGuardsFrom registry.theory acs true defs n xs is capped fuel es
          σ ρ ∧
        BindsAtN registry X tv xs θ σ' ∧ (∀ c ∈ ρ', c.1 ∈ is ∧ iv c.2 = w c.1) ∧
        Bindings.Sub σ σ' ∧ (∀ c ∈ ρ, c ∈ ρ') ∧
        ∀ e ∈ es, EqWithin xs is (fun y => (σ'.lookup y).isSome = true)
          (fun i => ρ'.any (·.1 == i) = true) e
  | 0, _, _, _, _, _, hlt, _, _, _, _, _, _, _, _, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, es, σ, ρ, B, S, hlt, harg, hbind, hsides, hhold, hfree, hσ, hρ, hd, hs => by
      simp only [eqsArgwise, Bool.and_eq_true] at harg
      obtain ⟨hok, hrest⟩ := harg
      obtain ⟨r, hr, h0, h1, h2, h3, h4, h5, h6, h7⟩ := mem_matchEqGuardsPassN hfaith hgen hK hL
        hacs hfixB hfixR hθ es σ ρ B S hok hsides hhold hfree hσ hρ hd hs
      have hsl : r.1.Sublist es := matchEqGuardsPass_sublist hr
      by_cases hemp : r.1 = []
      · -- the pass reads every guard
        refine ⟨r.2.1, r.2.2, ?_, h1, h2, h3, h4, fun e he => ?_⟩
        · simp only [matchEqGuardsFrom]
          exact List.mem_flatMap.mpr ⟨r, hr, by simp [hemp]⟩
        · rcases h5 e he with h | h
          · rw [hemp] at h
            cases h
          · exact h
      · by_cases hlen : r.1.length < es.length
        · -- the pass reads some guards; the next passes read the others
          have hbind' : EqsBind xs is (fun y => (r.2.1.lookup y).isSome = true)
              (fun i => r.2.2.any (·.1 == i) = true) r.1 := by
            intro M S hM hS hcl e he
            refine hbind M S (fun y hy hb => hM y hy (h3.isSome hb))
              (fun i hi hb => hS i hi (any_fst_of_sub h4 hb)) (fun e' he' => ?_) e
              (hsl.subset he)
            rcases h5 e' he' with h | h
            · exact hcl e' h
            · exact .inl (h.mono hM hS)
          have harg' : eqsArgwise (argwiseGate registry.theory) xs is fuel r.1
              (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).2.2.1
              (eqsArgwisePass (argwiseGate registry.theory) xs is es B S).2.2.2 = true := by
            rw [← h0] at hrest
            have hne : r.1.isEmpty = false := by simpa using hemp
            simpa [hne, hlen] using hrest
          obtain ⟨σ', ρ', hm, k1, k2, k3, k4, k5⟩ := mem_matchEqGuardsFromN hfaith hgen hK hL
            hacs hfixB hfixR hθ fuel r.1 r.2.1 r.2.2 _ _ (by omega) harg' hbind'
            (fun e he => hsides e (hsl.subset he)) (fun e he => hhold e (hsl.subset he))
            (fun e he y hy hyx => h3.isSome (hfree e (hsl.subset he) y hy hyx)) h1 h2 h6 h7
          refine ⟨σ', ρ', ?_, k1, k2, h3.trans k3, fun c hc => k4 c (h4 c hc), fun e he => ?_⟩
          · simp only [matchEqGuardsFrom]
            refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
            have hne : r.1.isEmpty = false := by simpa using hemp
            simp only [hne, hlen, Bool.false_eq_true, ↓reduceIte]
            exact hm
          · rcases h5 e he with h | h
            · exact k5 e h
            · exact h.mono (fun y _ hy => k3.isSome hy) (fun i _ hi => any_fst_of_sub k4 hi)
        · -- the pass reads no guard: they would wait on the bindings, which they bind
          exfalso
          have heq : r.1.length = es.length :=
            Nat.le_antisymm hsl.length_le (Nat.le_of_not_lt hlen)
          have hw := matchEqGuardsPass_waits es σ ρ r hr heq
          have hin := hbind _ _ (fun y _ h => h) (fun i _ h => h) fun e he => .inr (hw e he)
          obtain ⟨e, he⟩ : ∃ e, e ∈ es := by
            cases es with
            | nil => exact absurd (List.sublist_nil.mp hsl) hemp
            | cons e _ => exact ⟨e, List.mem_cons_self⟩
          exact (hw e he).not_within (hin e he)

/-! ## The equation guards of a guarded universal -/

/-- **The matcher modulo the theory extends a match of the action guards of a universal whose
equation guards bind its binders (`GuardedBinds`, as those of every universal `guardedOf` reads as
guarded do) to its equation guards, whatever their order, binding every binder
and slot binder at its value modulo the normalizer**, where the equation guards hold, from
bindings at their values modulo the normalizer that bind the action guards' binders and the
guards' free variables, and from slot bindings at the binders' time points that bind the action
guards' slots, the bindings binding exactly the binders `B` and the slot binders `S` after which
the scope's passes over the equation guards bind every binder at argument-wise positions
(`eqsArgwise`): the matcher's passes run in lockstep with the scope's, so that a guard read with
a side that has a binder still unbound has those binders at argument-wise positions of that side.
No binder is a variable of the leaf's definitions (`BindersApart`), and a pattern the matcher may
bind is left alone by them, its variables having their names under the construction's valuation
(`Bindable.valuation_eq`); so the matcher reads both sides as they stand. -/
theorem mem_matchEqGuards_of_guardedOfN {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {tv : Sig.TermValuation}
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    {θ : Sig.TermValuation} (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {dt : GDetailedTrace Sig} {iv : TimeValuation} {w : TimeMetaId → Nat}
    {g : Guarded Sig} (hb : GuardedBinds g) (hapart : BindersApart g.xs (readCtx X))
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)} {B : List TermMetaId}
    {S : List TimeMetaId}
    (hsides : ∀ e ∈ g.eqs, ∀ p ∈ eqSides e,
      PatWithin (openBase registry X) (usedNames registry X) p ∧ p.constructorOnly = true ∧
        p.wellFormed = true)
    (hhold : ∀ e ∈ g.eqs, e.evalT registry.theory dt θ (overT g.is w iv))
    (hfree : ∀ e ∈ g.eqs, ∀ y ∈ eqTermMetas e, y ∉ g.xs → (σ.lookup y).isSome = true)
    (hbm : ∀ y ∈ g.guards.flatMap (·.1.metas), y ∈ g.xs → (σ.lookup y).isSome = true)
    (hbt : ∀ i ∈ g.guards.map (·.2), i ∈ g.is → ρ.any (·.1 == i) = true)
    (hdom : ∀ x ∈ g.xs, (σ.lookup x).isSome = true ↔ x ∈ B)
    (hslots : ∀ i ∈ g.is, ρ.any (·.1 == i) = true ↔ i ∈ S)
    (hargw : eqsArgwise (argwiseGate registry.theory) g.xs g.is (g.eqs.length + 1) g.eqs B S =
      true)
    (hσ : BindsAtN registry X tv g.xs θ σ) (hρ : ∀ c ∈ ρ, c.1 ∈ g.is ∧ iv c.2 = w c.1) :
    ∃ σ' ρ', (σ', ρ') ∈ matchEqGuards registry.theory (Thunk.mk fun _ => acSymbols registry.theory)
        true (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) g.xs g.is true g.eqs σ ρ ∧
      BindsAtN registry X tv g.xs θ σ' ∧ (∀ c ∈ ρ', c.1 ∈ g.is ∧ iv c.2 = w c.1) ∧
      Bindings.Sub σ σ' ∧ (∀ x ∈ g.xs, (σ'.lookup x).isSome = true) ∧
      ∀ i ∈ g.is, ρ'.any (·.1 == i) = true := by
  have hdefsW : ∀ d ∈ ctxDefs registry.theory (readCtx X),
      PatWithin (openBase registry X) (usedNames registry X) d.2 :=
    patWithin_ctxDefs registry.theory fun a b hab =>
      ⟨patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs]),
        patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs])⟩
  have hvarW : ∀ m : TermMetaId, PatWithin (openBase registry X) (usedNames registry X)
      (GTermPattern.metaVar m : Sig.GTermPattern) := fun _ => ⟨Nat.zero_le _, by simp [patConsts]⟩
  -- a pattern the matcher may bind is left alone by the leaf's definitions
  have hfixR : ∀ r, Bindable registry X tv r → ∀ m ∈ r.metas,
      defsSubst (ctxDefs registry.theory (readCtx X)) m = .metaVar m := by
    intro r hr m hm
    have hv := Bindable.valuation_eq htv hr m hm
    have he := eval_valuation_leaf registry X (.metaVar m)
    have hres : resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) (.metaVar m) = .metaVar m :=
      eq_of_eval_openNames hfaith _ _ (patWithin_resolveN hdefsW _ _ (hvarW m)) (hvarW m)
        (by rw [← he]; simpa using hv)
    have hfx := resolveN_fixed (ctxDefs_acyclic registry.theory (readCtx X)) (.metaVar m)
    rw [hres] at hfx
    simpa using hfx
  -- and so is a binder
  have hfixB : ∀ x ∈ g.xs, defsSubst (ctxDefs registry.theory (readCtx X)) x = .metaVar x := by
    intro x hx
    unfold defsSubst
    split
    · rename_i d hf
      exfalso
      have hd := List.mem_of_find?_eq_some hf
      have hdx : d.1 = x := by simpa using List.find?_some hf
      have hmeta : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ readCtx X →
          ∀ m ∈ a.metas ++ b.metas, m ∉ g.xs := fun a b hab m hm =>
        hapart _ hab m (by
          simpa [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
            TraceFormula.termMetas] using hm)
      have := (ctxDefs_both_of registry.theory (fun q => ∀ m ∈ q.metas, m ∉ g.xs)
        (fun f as h a ha m hm => h m (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
        (fun a b hab => ⟨fun m hm => hmeta a b hab m (List.mem_append_left _ hm),
          fun m hm => hmeta a b hab m (List.mem_append_right _ hm)⟩) d hd).2
      exact this x (by simp [hdx]) hx
    · rfl
  obtain ⟨σ', ρ', hm, h1, h2, h3, h4, h5⟩ := mem_matchEqGuardsFromN hfaith hgen hK hL
    (acs := Thunk.mk fun _ => acSymbols registry.theory) rfl hfixB hfixR (capped := true) hθ
    (g.eqs.length + 1) g.eqs σ ρ B S (Nat.lt_succ_self _) hargw
    (hb.eqsBind.mono (fun y hyx hy => hbm y hy hyx) fun i hi hb => hbt i hb hi)
    hsides hhold hfree hσ hρ hdom hslots
  refine ⟨σ', ρ', hm, h1, h2, h3, fun x hx => ?_, fun i hi => ?_⟩
  · rcases hb.binders x hx with h | h
    · exact h3.isSome (hbm x h hx)
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp h
      exact (h5 e he).terms x hxe hx
  · rcases hb.slots i hi with h | h
    · exact any_fst_of_sub h4 (hbt i h hi)
    · obtain ⟨e, he, hie⟩ := List.mem_flatMap.mp h
      exact (h5 e he).slots i hie hi

end Tamalean.Metatheory.Refutation.SolvedForm
