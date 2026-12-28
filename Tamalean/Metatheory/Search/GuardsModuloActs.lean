module

public import Tamalean.Metatheory.Search.GuardsModuloDefs
import Tamalean.Metatheory.Proof.Matching.MatchDom
import Tamalean.Metatheory.Search.MatchModuloComplete

/-!
# The saturation's matches of the action guards over normal forms

Over a carrier that is not structural the saturation matches a guard of a guarded universal
syntactically against the resolved observation where that succeeds, and else modulo the theory
against the observation's normal form (`SatRun`).  This file proves that the run of the action
guards' matcher exists at the values of the binders at which the leaf observes every guard's
action, where every guard binds the binders it is the first to mention at argument-wise positions
(`actsArgwise`, the scope of the completeness statements), and that the run binds each binder to
a pattern whose value has, after the normalizer, the binder's value (`BindsAtN`):

* **A syntactic match** (`satStep_syn`) makes the guard the resolved observation, so a binder at an
  argument-wise position of the guard is bound to a part of the observation with its value modulo
  the theory (`normTerm_var_eq_of_argwisePath`).
* **A match modulo the theory** (`satStep_mod`) finds, for each binder, a pattern within the leaf's
  names of the binder's value, a part of the observation's normal form
  (`exists_pattern_of_subterm_normTerm`); the guard's normal form at these patterns is the
  observation's normal form (`normPat_eq_of_openEq`), so the matcher finds them
  (`matchActModE_complete`).
* **The run** (`satRun_of_observedN`) takes each guard in turn (`satStep`), as the syntactic proof
  does (`realRun_of_observed`), and binds the binders the symbolic run of the scope says it binds.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Lists, actions and shapes -/

/-- Two lists with one image under two maps pair their elements with one image. -/
private theorem pairs_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g →
      l₁.length = l₂.length ∧ ∀ p ∈ l₁.zip l₂, f p.1 = g p.2
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hl, hp⟩ := pairs_of_map_eq h.2
      refine ⟨by simp [hl], fun p hp' => ?_⟩
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact h.1
      · exact hp p hp'

/-- Two lists of one length whose elements pair with one image have one image. -/
private theorem map_eq_map_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ p ∈ l₁.zip l₂, f p.1 = g p.2) → l₁.map f = l₂.map g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, hl, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h (a, b) List.mem_cons_self,
        map_eq_map_of_zip (by simpa using hl) fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- An element of the first of two lists of one length has a partner in the second. -/
private theorem exists_mem_zip {α β : Type} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → ∀ a ∈ l₁, ∃ b, (a, b) ∈ l₁.zip l₂
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l₁, b :: l₂, hl, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self⟩
      · obtain ⟨c, hc⟩ := exists_mem_zip (by simpa using hl) x hx
        exact ⟨c, List.mem_cons_of_mem _ hc⟩

/-- The arguments the scope reads of an action are its arguments. -/
private theorem termArgs_eq_actionArgs : ∀ A : GActionPattern Sig, A.termArgs = actionArgs A
  | .Fresh _ | .K _ | .KU _ | .ProtoAction _ _ => rfl

/-- The arguments of an action's normal form are its arguments' normal forms. -/
private theorem actionArgs_normActPat (T : GTheory Sig) :
    ∀ A : GActionPattern Sig, actionArgs (normActPat T A) = (actionArgs A).map (normPat T)
  | .Fresh _ | .K _ | .KU _ | .ProtoAction _ _ => rfl

/-- **Two actions of one normal value have one head, and arguments of one normal value.** -/
private theorem evalT_args {T : GTheory Sig} {G A : GActionPattern Sig} {θ ν : Sig.TermValuation}
    (h : G.evalT T θ = A.evalT T ν) :
    G.sameHead A = true ∧ (actionArgs G).map (fun p => T.normTerm (p.eval θ)) =
      (actionArgs A).map (fun p => T.normTerm (p.eval ν)) := by
  simp only [GActionPattern.evalT, T.normAction_eq] at h
  cases G <;> cases A <;>
    simp_all [GAction.eval, GAction.mapTerms, GActionPattern.sameHead, actionArgs,
      List.map_map, Function.comp_def]

/-- **The guard's normal form under a substitution is the observation's normal form** where their
heads agree and so do their arguments. -/
private theorem subst_normActPat_eq {T : GTheory Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {s ι : TermMetaId → Sig.GTermPattern} {G A : GActionPattern Sig}
    (hh : G.sameHead A = true)
    (h : (actionArgs G).map (fun g => (normPat T (resolveN defs n (g.subst s))).subst ι) =
      (actionArgs A).map fun a => normPat T (resolveN defs n (resolveN defs n a))) :
    (normActPat T (resolveAct defs n (G.subst s))).subst ι =
      normActPat T (resolveAct defs n (resolveAct defs n A)) := by
  cases G <;> cases A <;>
    simp_all [GActionPattern.sameHead, actionArgs, normActPat, resolveAct,
      GAction.subst, List.map_map, Function.comp_def]

/-- **No destructor, and every symbol at its arity**: the shape of the patterns the saturation
binds. -/
private abbrev ShapeTest.ctorWF : ShapeTest Sig := ShapeTest.noDestructor.inf ShapeTest.wellFormed

private theorem passes_ctorWF (p : Sig.GTermPattern) :
    p.passes ShapeTest.ctorWF = true ↔ p.constructorOnly = true ∧ p.wellFormed = true := by
  rw [GTermPattern.passes_inf, GTermPattern.passes_noDestructor, GTermPattern.passes_wellFormed,
    Bool.and_eq_true]

private theorem act_passes_ctorWF (A : GActionPattern Sig) :
    A.passes ShapeTest.ctorWF = true ↔ A.constructorOnly = true ∧ A.wellFormed = true := by
  rw [GActionPattern.passes_inf, GActionPattern.passes_noDestructor,
    GActionPattern.passes_wellFormed, Bool.and_eq_true]

/-- The normal form of an action without destructors and well formed is so. -/
private theorem normActPat_ctorWF {T : GTheory Sig} (hK : T.NamesKept) (hL : T.ConstructionLaws)
    {A : GActionPattern Sig} (h : A.passes ShapeTest.ctorWF = true) :
    (normActPat T A).passes ShapeTest.ctorWF = true := by
  have one : ∀ p : Sig.GTermPattern, p.passes ShapeTest.ctorWF = true →
      (normPat T p).passes ShapeTest.ctorWF = true := fun p hp => by
    rw [passes_ctorWF] at hp ⊢
    obtain ⟨hc, hw, -⟩ := normPat_bindable hK hL hp.1 hp.2
    exact ⟨hc, hw⟩
  cases A with
  | Fresh t | K t | KU t => exact one t h
  | ProtoAction a args =>
      simp only [normActPat, GActionPattern.passes_ProtoAction, List.length_map,
        Bool.and_eq_true, List.all_eq_true, List.mem_map] at h ⊢
      exact ⟨h.1, by rintro _ ⟨p, hp, rfl⟩; exact one p (h.2 p hp)⟩

/-- **A substitution keeps a test where what it puts in for the pattern's variables passes it.** -/
private theorem passes_subst_of {P : ShapeTest Sig} {τ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, p.passes P = true → (∀ m ∈ p.metas, (τ m).passes P = true) →
      (p.subst τ).passes P = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact h m (by simp)
  | fresh _ | const _ => intro h _; exact h
  | func f args ih =>
      intro hp h
      simp only [GTermPattern.subst_func, GTermPattern.passes_func, List.length_map,
        Bool.and_eq_true, List.all_eq_true, List.mem_map] at hp ⊢
      refine ⟨hp.1, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact ih a ha (hp.2 a ha) fun m hm => h m (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)

/-- **A substitution keeps the variables of `vars` at argument-wise positions** where it leaves
each of them alone and puts none of them in for another variable. -/
private theorem varsArgwise_subst {arg : Sig.FunSym → Bool} {vars : List TermMetaId}
    {τ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern,
      (∀ m ∈ p.metas, (m ∈ vars → τ m = .metaVar m) ∧ (m ∉ vars → ∀ v ∈ (τ m).metas, v ∉ vars)) →
      varsArgwise arg vars p = true → varsArgwise arg vars (p.subst τ) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h _
      by_cases hm : m ∈ vars
      · rw [GTermPattern.subst_metaVar, (h m (by simp)).1 hm]; rfl
      · rw [GTermPattern.subst_metaVar]
        exact varsArgwise_of_metas _ ((h m (by simp)).2 hm)
  | fresh _ | const _ => intro _ h; exact h
  | func f ps ih =>
      intro h hp
      rw [varsArgwise_func] at hp
      rw [GTermPattern.subst_func, varsArgwise_func]
      refine ⟨fun hf q hq => ?_, fun hf v hv => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact ih a ha (fun m hm => h m (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
          (hp.1 hf a ha)
      · rw [← GTermPattern.subst_func] at hv
        obtain ⟨m, hm, hvm⟩ := exists_of_mem_metas_subst τ _ hv
        exact (h m hm).2 (hp.2 hf m hm) v hvm

/-! ## The syntactic matcher binds parts of the subject -/

section Syntactic

variable {Q : Sig.GTermPattern → Prop}

/-- Binding a variable binds it to the pattern given, or keeps what the bindings bind. -/
private theorem bind_lookup_or {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (h : σ.bind p q = some σ') : ∀ m r, σ'.lookup m = some r → σ.lookup m = some r ∨ r = q := by
  intro m r hr
  unfold Bindings.bind at h
  split at h
  · split at h
    · cases h; exact .inl hr
    · cases h
  · cases h
    rw [Bindings.lookup_cons] at hr
    split at hr
    · cases hr; exact .inr rfl
    · exact .inl hr

mutual

/-- **A syntactic match binds a variable to what the bindings bind it to, or to a part of the
subject**: to a pattern with every property `Q` the subject has and its arguments keep. -/
private theorem matchTermPat_lookup (hQ : ∀ f as, Q (.func f as) → ∀ a ∈ as, Q a) :
    ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig}, matchTermPat s q σ = some σ' → Q q →
      ∀ m r, σ'.lookup m = some r → σ.lookup m = some r ∨ Q r
  | .metaVar p, q, σ, σ', h, hq, m, r, hr => by
      simp only [matchTermPat] at h
      exact (bind_lookup_or h m r hr).imp_right fun e => by rw [e]; exact hq
  | .fresh _, .fresh _, σ, σ', h, _, m, r, hr | .const _, .const _, σ, σ', h, _, m, r, hr => by
      simp only [matchTermPat] at h
      split at h
      · cases h; exact .inl hr
      · cases h
  | .func f xs, .func g ys, σ, σ', h, hq, m, r, hr => by
      simp only [matchTermPat] at h
      split at h
      · exact matchTermPatList_lookup hQ h (hQ g ys hq) m r hr
      · cases h
  | .fresh _, .metaVar _, _, _, h, _, _, _, _ | .fresh _, .const _, _, _, h, _, _, _, _
  | .fresh _, .func _ _, _, _, h, _, _, _, _ | .const _, .metaVar _, _, _, h, _, _, _, _
  | .const _, .fresh _, _, _, h, _, _, _, _ | .const _, .func _ _, _, _, h, _, _, _, _
  | .func _ _, .metaVar _, _, _, h, _, _, _, _ | .func _ _, .fresh _, _, _, h, _, _, _, _
  | .func _ _, .const _, _, _, h, _, _, _, _ => by
      simp [matchTermPat] at h

/-- `matchTermPat_lookup`, argument by argument. -/
private theorem matchTermPatList_lookup (hQ : ∀ f as, Q (.func f as) → ∀ a ∈ as, Q a) :
    ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig}, matchTermPatList xs ys σ = some σ' →
      (∀ y ∈ ys, Q y) → ∀ m r, σ'.lookup m = some r → σ.lookup m = some r ∨ Q r
  | [], [], σ, σ', h, _, m, r, hr => by
      simp only [matchTermPatList, Option.some.injEq] at h; subst h; exact .inl hr
  | x :: xs, y :: ys, σ, σ', h, hy, m, r, hr => by
      simp only [matchTermPatList] at h
      obtain ⟨σ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      rcases matchTermPatList_lookup hQ h₂ (fun z hz => hy z (List.mem_cons_of_mem _ hz)) m r hr
        with h' | h'
      · exact matchTermPat_lookup hQ h₁ (hy y List.mem_cons_self) m r h'
      · exact .inr h'
  | [], _ :: _, _, _, h, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _ => by
      simp [matchTermPatList] at h

end

/-- `matchTermPat_lookup` for an action. -/
private theorem matchActionPat_lookup (hQ : ∀ f as, Q (.func f as) → ∀ a ∈ as, Q a)
    {G A : GActionPattern Sig} {σ σ' : Bindings Sig} (h : matchActionPat G A σ = some σ')
    (hA : ∀ a ∈ actionArgs A, Q a) :
    ∀ m r, σ'.lookup m = some r → σ.lookup m = some r ∨ Q r := by
  cases G <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact matchTermPat_lookup hQ h (hA _ (by simp [actionArgs]))
      | (split at h
         · exact matchTermPatList_lookup hQ h fun a ha => hA a (by simpa [actionArgs] using ha)
         · cases h)
      | cases h

/-- **A syntactic match of an action from any bindings makes the guard the subject**, argument by
argument, and keeps every binding. -/
private theorem matchActionPat_subst_args {G A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat G A σ = some σ') :
    (actionArgs G).map (·.subst σ'.toSubst) = actionArgs A ∧ Bindings.Sub σ σ' := by
  cases G <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact ⟨by simp [actionArgs, GTermPattern.matchTermPat_subst h σ' (Bindings.Sub.refl _)],
          GTermPattern.matchTermPat_sub h⟩
      | (split at h
         · exact ⟨GTermPattern.matchTermPatList_subst h σ' (Bindings.Sub.refl _),
             GTermPattern.matchTermPatList_sub h⟩
         · cases h)
      | cases h

/-- **A syntactic match of an action binds only the guard's variables**, beyond the bindings. -/
private theorem matchActionPat_dom' {G A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat G A σ = some σ') :
    ∀ m, (σ'.lookup m).isSome = true → (σ.lookup m).isSome = true ∨ m ∈ G.metas := by
  intro m hm
  cases G <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | simpa [GAction.metas] using GTermPattern.matchTermPat_dom h m hm
      | (split at h
         · simpa [GAction.metas] using GTermPattern.matchTermPatList_dom h m hm
         · cases h)
      | cases h

end Syntactic

/-! ## The matcher modulo the theory binds patterns of the subject's shape -/

section Shapes

variable {P : ShapeTest Sig}

/-- Binding variables to `f`-spines of nonempty hands of patterns that pass a test keeps it,
where such spines pass it. -/
private theorem foldl_spines_passes {f : Sig.FunSym}
    (hsp : ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes P = true) →
      (acSpine f hs).passes P = true) :
    ∀ (vs : List (TermMetaId × List Sig.GTermPattern)) (σ : Bindings Sig),
      (∀ v ∈ vs, v.2 ≠ [] ∧ ∀ x ∈ v.2, x.passes P = true) → σ.Passes P →
      (vs.foldl (fun σ (v, h) => (v, acSpine f h) :: σ) σ).Passes P
  | [], σ, _, hσ => hσ
  | (v, h) :: vs, σ, hvs, hσ => by
      simp only [List.foldl_cons]
      have hv := hvs (v, h) List.mem_cons_self
      exact foldl_spines_passes hsp vs _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (Bindings.Passes.cons hσ (hsp h hv.1 hv.2))

/-- `matchElems_kept`, for any test that `f`-spines of nonempty hands keep. -/
private theorem matchElems_passes {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym}
    (hsp : ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes P = true) →
      (acSpine f hs).passes P = true)
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, r.passes P = true → s.passes P = true → σ.Passes P →
      ∀ σ' ∈ m r s σ, σ'.Passes P)
    {ps ss : List Sig.GTermPattern} {σ : Bindings Sig} {capped : Bool}
    (hps : ∀ p ∈ ps, p.passes P = true) (hss : ∀ s ∈ ss, s.passes P = true) (hσ : σ.Passes P) :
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
    refine foldl_spines_passes hsp _ σ₁ (fun v hv => ⟨?_, fun x hx => hrest' x ?_⟩) hσ₁
    · have hne := List.all_eq_true.mp (List.mem_filter.mp hh).2 v.2 (List.of_mem_zip hv).2
      simpa using hne
    · exact mem_of_mem_deals hh v.2 (List.of_mem_zip hv).2 x hx

/-- **A match modulo AC binds patterns that pass a test** that the pattern, the subject and the
bindings pass, where the `f`-spines of nonempty hands of patterns that pass it pass it at every
symbol `f` of `acs` the pattern applies: `matchModAC_kept`, for any such test. -/
private theorem matchModAC_passes {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool}
    (hsp : ∀ f ps, acs.contains f = true → (GTermPattern.func f ps).passes P = true →
      ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes P = true) →
        (acSpine f hs).passes P = true) :
    ∀ (fuel : Nat) (p s : Sig.GTermPattern) (σ : Bindings Sig),
      p.passes P = true → s.passes P = true → σ.Passes P →
      ∀ σ' ∈ matchModAC acs vars eq capped fuel p s σ, σ'.Passes P
  | 0, _, _, _, _, _, _, σ', h => by simp [matchModAC] at h
  | _ + 1, .metaVar v, s, σ, _, hs, hσ, σ', h => by
      simp only [matchModAC] at h
      repeat' split at h
      all_goals first
        | (rw [List.mem_singleton.mp h]; exact hσ)
        | (rw [List.mem_singleton.mp h]; exact Bindings.Passes.cons hσ hs)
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
      · rename_i hac
        exact matchElems_passes (hsp f ps hac hp)
          (fun r s σ hr hs hσ => matchModAC_passes hsp fuel r s σ hr hs hσ)
          (acElemsN_passes _ _ hp) (acElemsN_passes _ _ hs) hσ σ' h
      split at h
      · cases h
      refine foldl_flatMap_passes (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
      exact matchModAC_passes hsp fuel x.1 x.2 σ (hps _ (List.of_mem_zip hx).1)
        (hss _ (List.of_mem_zip hx).2) hσ
  | _ + 1, .func _ _, .metaVar _, _, _, _, _, _, h | _ + 1, .func _ _, .fresh _, _, _, _, _, _, h
  | _ + 1, .func _ _, .const _, _, _, _, _, _, h => by simp [matchModAC] at h

/-- **A guard matched modulo the theory binds patterns that pass a test** that the guard's
normal form, the observation and the bindings pass (`matchModAC_passes`). -/
private theorem matchActModE_passes {T : GTheory Sig} {acs : List Sig.FunSym}
    (hsp : ∀ f ps, acs.contains f = true → (GTermPattern.func f ps).passes P = true →
      ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes P = true) →
        (acSpine f hs).passes P = true)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {G An : GActionPattern Sig} {σ : Bindings Sig} {capped : Bool}
    (hN : (normActPat T (resolveAct defs n (G.subst σ.toSubst))).passes P = true)
    (hAn : An.passes P = true) (hσ : σ.Passes P) :
    ∀ σ' ∈ matchActModE T acs defs n xs G An σ capped, σ'.Passes P := by
  intro σ' h
  unfold matchActModE at h
  dsimp only at h
  generalize normActPat T (resolveAct defs n (G.subst σ.toSubst)) = A at h hN
  cases A <;> cases An
  all_goals try first
    | (simp at h; done)
    | (exact matchModAC_passes hsp _ _ _ σ hN hAn hσ σ' h)
  simp only at h
  split at h
  · cases h
  simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at hN hAn
  refine foldl_flatMap_passes (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
  exact matchModAC_passes hsp _ x.1 x.2 σ (hN.2 _ (List.of_mem_zip hx).1)
    (hAn.2 _ (List.of_mem_zip hx).2) hσ

/-- **The `f`-spine of nonempty hands of patterns without destructors and well formed is so**,
at an AC symbol of the carrier, which is binary, applied without destructor. -/
private theorem acSpine_ctorWF {T : GTheory Sig} {f : Sig.FunSym}
    (hac : (acSymbols T).contains f = true)
    (hf : Sig.isDestructor f = false) :
    ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes ShapeTest.ctorWF = true) →
      (acSpine f hs).passes ShapeTest.ctorWF = true
  | [], h, _ => absurd rfl h
  | [p], _, h => h p List.mem_cons_self
  | p :: q :: hs, _, h => by
      have hrest := acSpine_ctorWF hac hf (q :: hs) (by simp)
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hp := h p List.mem_cons_self
      have har : Sig.funArity f = 2 := by
        have hm : f ∈ acSymbols T := by simpa using hac
        simp only [acSymbols, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
        exact hm.2.1.1
      show (GTermPattern.func f [p, acSpine f (q :: hs)]).passes ShapeTest.ctorWF = true
      simp [GTermPattern.passes_func, hf, hp, hrest, har]

/-- The hypothesis of `matchModAC_passes` for patterns without destructors and well formed, at the
carrier's AC symbols. -/
private theorem acSpines_ctorWF (T : GTheory Sig) :
    ∀ f (ps : List Sig.GTermPattern), (acSymbols T).contains f = true →
      (GTermPattern.func f ps).passes ShapeTest.ctorWF = true →
      ∀ hs : List Sig.GTermPattern, hs ≠ [] → (∀ x ∈ hs, x.passes ShapeTest.ctorWF = true) →
        (acSpine f hs).passes ShapeTest.ctorWF = true := by
  intro f ps hac hp
  have hf : Sig.isDestructor f = false := by
    simp only [GTermPattern.passes_func, ShapeTest.inf_app, ShapeTest.noDestructor_app,
      Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact hp.1.1
  exact acSpine_ctorWF hac hf

end Shapes

/-! ## The leaf's definitions and observations mention no binder -/

section Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {tv : Sig.TermValuation}
  {xs : List TermMetaId}

/-- **The leaf's definitions mention no binder**, neither as the variable they define nor in the
pattern they define it as. -/
private theorem defs_apart (hapart : BindersApart xs (readCtx X)) (T : GTheory Sig) :
    ∀ d ∈ ctxDefs T (readCtx X), d.1 ∉ xs ∧ ∀ m ∈ d.2.metas, m ∉ xs := by
  intro d hd
  have := ctxDefs_both_of T (ctx := readCtx X) (fun q => ∀ m ∈ q.metas, m ∉ xs)
    (fun f as h a ha m hm => h m (by
      simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
    (fun a b hab => ⟨fun m hm => hapart _ hab m (by
        simp [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm]), fun m hm => hapart _ hab m (by
        simp [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm])⟩) d hd
  exact ⟨fun h => this.2 d.1 (by simp) h, this.1⟩

/-- **The leaf's definitions leave a binder alone.** -/
private theorem resolveN_binder (hapart : BindersApart xs (readCtx X)) (T : GTheory Sig)
    {x : TermMetaId}
    (hx : x ∈ xs) (k : Nat) :
    resolveN (ctxDefs T (readCtx X)) k (.metaVar x) = .metaVar x := by
  refine resolveN_of_fixed ?_ k
  have hd : hasDef (ctxDefs T (readCtx X)) x = false := by
    simp only [hasDef, List.any_eq_false, beq_iff_eq]
    intro d hd hdx
    exact (defs_apart hapart T d hd).1 (hdx ▸ hx)
  simp [defsSubst_of_hasDef_eq_false hd]

/-- What the leaf's definitions resolve a pattern without a binder to has none. -/
private theorem resolveN_apart (hapart : BindersApart xs (readCtx X)) (T : GTheory Sig) (k : Nat)
    {p : Sig.GTermPattern} (hp : ∀ m ∈ p.metas, m ∉ xs) :
    ∀ m ∈ (resolveN (ctxDefs T (readCtx X)) k p).metas, m ∉ xs := by
  intro m hm
  rcases mem_metas_resolveN k p hm with h | ⟨d, hd, h⟩
  · exact hp m h
  · exact (defs_apart hapart T d hd).2 m h

/-- A binder of a pattern stays in what the leaf's definitions resolve it to. -/
private theorem mem_metas_resolveN_binder (hapart : BindersApart xs (readCtx X)) (T : GTheory Sig)
    {x : TermMetaId} (hx : x ∈ xs) (k : Nat) {p : Sig.GTermPattern} (hp : x ∈ p.metas) :
    x ∈ (resolveN (ctxDefs T (readCtx X)) k p).metas := by
  rw [resolveN_eq_subst]
  exact Spec.GTermPattern.mem_metas_subst_of_mem _ p hp (by rw [resolveN_binder hapart T hx]; simp)

/-- The leaf's definitions are within the construction's base and names. -/
private theorem defs_within (T : GTheory Sig) :
    ∀ d ∈ ctxDefs T (readCtx X), PatWithin (openBase registry X) (usedNames registry X) d.2 :=
  patWithin_ctxDefs T fun a b hab =>
    ⟨patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs]),
      patWithin_of_mem_readCtx registry hab (by simp [constraintArgs, formulaArgs])⟩

/-- The leaf's definitions apply no destructor and are well formed. -/
private theorem defs_ctorWF (hsh : Passes ShapeTest.scope X) (T : GTheory Sig) :
    DefsPasses ShapeTest.ctorWF (ctxDefs T (readCtx X)) := fun d hd => by
  have hdO : Passes ShapeTest.scope (readCtx X) := hsh.expand
  rw [GTermPattern.passes_inf, ctxDefs_passes T hdO.noDestructor d hd,
    ctxDefs_passes T hdO.wellFormedTest d hd]
  rfl

/-- **An observation of the leaf** applies no destructor, is well formed, within the
construction's base and names, and its variables are the leaf's and no binder. -/
private theorem obs_facts (hsh : Passes ShapeTest.scope X) (hapart : BindersApart xs (readCtx X))
    {A : GActionPattern Sig} {s : TimeMetaId} (hA : (A, s) ∈ observedList (readCtx X)) :
    A.passes ShapeTest.ctorWF = true ∧
      (∀ a ∈ actionArgs A, PatWithin (openBase registry X) (usedNames registry X) a) ∧
      ∀ m ∈ A.metas, m ∈ X.flatMap Constraint.termMetas ∧ m ∉ xs := by
  have hAc := mem_of_observedList hA
  have hdO : Passes ShapeTest.scope (readCtx X) := hsh.expand
  refine ⟨(act_passes_ctorWF A).mpr ⟨Constraint.constructorOnly_of_scope (hdO _ hAc),
    hdO.wellFormed _ hAc⟩, fun a ha => patWithin_of_mem_readCtx registry hAc
      (by simpa [constraintArgs, formulaArgs] using ha), fun m hm => ⟨?_, ?_⟩⟩
  · exact meta_mem_of_formula_mem_readCtx hAc (by
      simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm)
  · exact hapart _ hAc m (by
      simpa [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.termMetas] using hm)

/-- **What the leaf's definitions resolve a pattern of the leaf to is one the matcher may bind**
(`Bindable`). -/
private theorem bindable_resolveN (hsh : Passes ShapeTest.scope X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    {p : Sig.GTermPattern} (hpw : PatWithin (openBase registry X) (usedNames registry X) p)
    (hc : p.constructorOnly = true) (hf : p.wellFormed = true)
    (hm : ∀ m ∈ p.metas, m ∈ X.flatMap Constraint.termMetas) :
    Bindable registry X tv (resolveN (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) p) := by
  have hdO : Passes ShapeTest.scope (readCtx X) := hsh.expand
  have hdefsX : ∀ d ∈ ctxDefs registry.theory (readCtx X), ∀ m ∈ d.2.metas,
      m ∈ X.flatMap Constraint.termMetas := by
    refine ctxDefs_of registry.theory
      (fun q => ∀ m ∈ q.metas, m ∈ X.flatMap Constraint.termMetas)
      (fun f as h a ha m hm => h m (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
      fun a b hab => ⟨fun m hm => meta_mem_of_formula_mem_readCtx hab (by
        simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm]), fun m hm => meta_mem_of_formula_mem_readCtx hab (by
        simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm])⟩
  refine ⟨patWithin_resolveN (defs_within registry.theory) _ p hpw,
    hdO.resolveN_constructorOnly registry.theory _ hc,
    hdO.resolveN_wellFormed registry.theory _ hf, fun m hm' => ?_⟩
  have hmX : m ∈ X.flatMap Constraint.termMetas := by
    rcases mem_metas_resolveN _ p hm' with hm' | ⟨d, hd, hm'⟩
    · exact hm m hm'
    · exact hdefsX d hd m hm'
  have hfix : defsSubst (ctxDefs registry.theory (readCtx X)) m = .metaVar m :=
    GTermPattern.metaVar_of_subst_eq_self _ (resolveN_fixed (ctxDefs_acyclic _ _) p) m hm'
  rw [htv m hmX]
  simp only [valuation]
  rw [← ctxDefs_readCtx, resolveN_of_fixed (q := .metaVar m) (by simpa using hfix)]
  rfl

/-- **A pattern of the leaf, after its definitions, has under the construction's names its value
under `tv`.** -/
private theorem eval_resolveN_leaf
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    {p : Sig.GTermPattern} (hm : ∀ m ∈ p.metas, m ∈ X.flatMap Constraint.termMetas) :
    (resolveN (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) p).eval (openNames registry X) =
      p.eval tv := by
  rw [← eval_valuation_leaf registry X p]
  exact (GTermPattern.eval_congr p fun m h => htv m (hm m h)).symm

/-- The construction's valuation of a variable is what the leaf's definitions resolve it to. -/
private theorem valuation_eq_eval_resolveN (m : TermMetaId) :
    valuation registry X m =
      (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) (.metaVar m)).eval
          (openNames registry X) := by
  simpa using eval_valuation_leaf registry X (.metaVar m)

end Leaf

/-! ## One action guard -/

section Step

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {tv : Sig.TermValuation}
  {xs : List TermMetaId} {θ : Sig.TermValuation}

/-- **The bindings' substitution leaves the unbound binders alone and puts none in.** -/
private theorem toSubst_unbound {σ : Bindings Sig} (hσ : BindsAtN registry X tv xs θ σ)
    (m : TermMetaId) :
    (m ∈ unboundIn xs σ → σ.toSubst m = .metaVar m) ∧
      (m ∉ unboundIn xs σ → ∀ v ∈ (σ.toSubst m).metas, v ∉ unboundIn xs σ) := by
  refine ⟨fun hm => ?_, fun hm v hv => ?_⟩
  · have : σ.lookup m = none := by simpa [unboundIn] using (List.mem_filter.mp hm).2
    simp [Bindings.toSubst, this]
  · cases hl : σ.lookup m with
    | none =>
        simp only [Bindings.toSubst, hl, Option.getD_none, GTermPattern.metas_metaVar,
          List.mem_singleton] at hv
        subst hv; exact hm
    | some p =>
        simp only [Bindings.toSubst, hl, Option.getD_some] at hv
        exact fun hvU => (hσ.lookup m p hl).2.1 v hv (List.mem_filter.mp hvU).1

/-- **The leaf's definitions leave the unbound binders alone and put none in.** -/
private theorem resolveN_unbound (hapart : BindersApart xs (readCtx X)) (T : GTheory Sig)
    {σ : Bindings Sig} (k : Nat) (m : TermMetaId) :
    (m ∈ unboundIn xs σ → resolveN (ctxDefs T (readCtx X)) k (.metaVar m) = .metaVar m) ∧
      (m ∉ unboundIn xs σ →
        ∀ v ∈ (resolveN (ctxDefs T (readCtx X)) k (.metaVar m)).metas, v ∉ unboundIn xs σ) := by
  refine ⟨fun hm => resolveN_binder hapart T (List.mem_filter.mp hm).1 k, fun hm v hv => ?_⟩
  rcases mem_metas_resolveN k _ hv with h | ⟨d, hd, h⟩
  · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h; subst h; exact hm
  · exact fun hvU => (defs_apart hapart T d hd).2 v h (List.mem_filter.mp hvU).1

/-- **A guard argument under the bindings, after the leaf's definitions**, applies no destructor,
is well formed, within the construction's base and names, keeps the unbound binders at
argument-wise positions, and has exactly the guard argument's unbound binders. -/
private theorem resolved_guard (hsh : Passes ShapeTest.scope X)
    (hapart : BindersApart xs (readCtx X)) {σ : Bindings Sig}
    (hσ : BindsAtN registry X tv xs θ σ) {g : Sig.GTermPattern}
    (hg : g.passes ShapeTest.ctorWF = true)
    (hgw : PatWithin (openBase registry X) (usedNames registry X) g)
    (hga : varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) g = true) (k : Nat) :
    (resolveN (ctxDefs registry.theory (readCtx X)) k (g.subst σ.toSubst)).passes
        ShapeTest.ctorWF = true ∧
      PatWithin (openBase registry X) (usedNames registry X)
        (resolveN (ctxDefs registry.theory (readCtx X)) k (g.subst σ.toSubst)) ∧
      varsArgwise (argwiseGate registry.theory) (unboundIn xs σ)
        (resolveN (ctxDefs registry.theory (readCtx X)) k (g.subst σ.toSubst)) = true ∧
      ∀ x ∈ unboundIn xs σ,
        x ∈ (resolveN (ctxDefs registry.theory (readCtx X)) k (g.subst σ.toSubst)).metas ↔
          x ∈ g.metas := by
  have hσP : σ.Passes ShapeTest.ctorWF := fun b hb => (passes_ctorWF _).mpr (hσ.entries b hb)
  refine ⟨(defs_ctorWF hsh _).resolveN k _ (GTermPattern.passes_subst hσP.toSubst g hg),
    patWithin_resolveN (defs_within _) k _ (patWithin_subst (fun m => ?_) g hgw), ?_,
    fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold Bindings.toSubst
    cases hl : σ.lookup m with
    | none => exact ⟨Nat.zero_le _, by simp [patConsts]⟩
    | some p => exact (hσ.lookup m p hl).1.within
  · rw [resolveN_eq_subst]
    exact varsArgwise_subst _ (fun m _ => resolveN_unbound hapart _ k m)
      (varsArgwise_subst g (fun m _ => toSubst_unbound hσ m) hga)
  · rcases mem_metas_resolveN k _ h with h | ⟨d, hd, h⟩
    · obtain ⟨m, hm, hxm⟩ := exists_of_mem_metas_subst _ g h
      by_cases hmU : m ∈ unboundIn xs σ
      · rw [(toSubst_unbound hσ m).1 hmU] at hxm
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hxm
        subst hxm; exact hm
      · exact absurd hx ((toSubst_unbound hσ m).2 hmU x hxm)
    · exact absurd (List.mem_filter.mp hx).1 ((defs_apart hapart _ d hd).2 x h)
  · exact mem_metas_resolveN_binder hapart _ (List.mem_filter.mp hx).1 k
      (Spec.GTermPattern.mem_metas_subst_of_mem _ g h (by rw [(toSubst_unbound hσ x).1 hx]; simp))

/-- **The instance of a resolved guard argument at patterns of the unbound binders' values has the
argument's value modulo the theory**: a bound variable is bound to a pattern of its value, whose
variables the leaf's definitions leave at their names (`Bindable.valuation_eq`). -/
private theorem normTerm_eval_instance (htv : ∀ m ∈ X.flatMap Constraint.termMetas,
      tv m = valuation registry X m)
    (hapart : BindersApart xs (readCtx X)) (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {σ : Bindings Sig} (hσ : BindsAtN registry X tv xs θ σ) {τ₀ : TermMetaId → Sig.GTermPattern}
    {g : Sig.GTermPattern} (hgm : ∀ m ∈ g.metas, m ∈ xs ∨ (σ.lookup m).isSome = true)
    (hτ : ∀ x ∈ unboundIn xs σ, x ∈ g.metas →
      registry.theory.normTerm ((τ₀ x).eval (openNames registry X)) = θ x) :
    registry.theory.normTerm
      (((resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) (g.subst σ.toSubst)).subst
        (instVars (unboundIn xs σ) τ₀)).eval (openNames registry X)) =
      registry.theory.normTerm (g.eval θ) := by
  rw [GTermPattern.eval_subst, resolveN_eq_subst, GTermPattern.eval_subst,
    GTermPattern.eval_subst]
  refine normTerm_eval_congr _ g fun m hm => ?_
  cases hl : σ.lookup m with
  | some p =>
      have hp := hσ.lookup m p hl
      simp only [Bindings.toSubst, hl, Option.getD_some]
      rw [GTermPattern.eval_congr p (tv₂ := openNames registry X) fun m' hm' => ?_, hp.2.2, hθ]
      have hm'x := hp.2.1 m' hm'
      rw [GTermPattern.eval_congr _ (tv₂ := openNames registry X) fun v hv => ?_]
      · rw [← valuation_eq_eval_resolveN]
        exact hp.1.valuation_eq htv m' hm'
      · have hvx := resolveN_apart hapart _ _ (p := .metaVar m') (by simpa using hm'x) v hv
        simp [instVars, unboundIn, hvx]
  | none =>
      have hmx := (hgm m hm).resolve_right (by simp [hl])
      have hmU : m ∈ unboundIn xs σ := List.mem_filter.mpr ⟨hmx, by simp [hl]⟩
      simp only [Bindings.toSubst, hl, Option.getD_none, GTermPattern.eval_metaVar]
      rw [resolveN_binder hapart _ hmx, GTermPattern.eval_metaVar]
      have hc : (unboundIn xs σ).contains m = true := List.contains_iff_mem.mpr hmU
      simp only [instVars, hc, ite_true]
      rw [hτ m hmU hm, hθ]

/-- **The normal form of a guard argument at the normal forms of patterns of the unbound binders'
values is the normal form of the observation's argument**: the instance has the argument's value
modulo the theory (`normTerm_eval_instance`), so it is the observation's argument modulo the
theory (`openEq_of_evalT_openNames`), and the normal form of the instance is the instance of the
normal form at the binders' normal forms, the binders sitting at argument-wise positions
(`normPat_subst_instVars`). -/
private theorem normPat_instance_eq (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hsh : Passes ShapeTest.scope X)
    (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hapart : BindersApart xs (readCtx X)) (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {σ : Bindings Sig} (hσ : BindsAtN registry X tv xs θ σ) {τ₀ : TermMetaId → Sig.GTermPattern}
    {g a : Sig.GTermPattern} (hg : g.passes ShapeTest.ctorWF = true)
    (hgw : PatWithin (openBase registry X) (usedNames registry X) g)
    (hgm : ∀ m ∈ g.metas, m ∈ xs ∨ (σ.lookup m).isSome = true)
    (hga : varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) g = true)
    (hac : a.constructorOnly = true)
    (haw : PatWithin (openBase registry X) (usedNames registry X) a)
    (ham : ∀ m ∈ a.metas, m ∈ X.flatMap Constraint.termMetas)
    (hval : registry.theory.normTerm (g.eval θ) = registry.theory.normTerm (a.eval tv))
    (hτ : ∀ x ∈ unboundIn xs σ, x ∈ g.metas →
      PatWithin (openBase registry X) (usedNames registry X) (τ₀ x) ∧
        (τ₀ x).constructorOnly = true ∧
        registry.theory.normTerm ((τ₀ x).eval (openNames registry X)) = θ x) :
    (normPat registry.theory (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) (g.subst σ.toSubst))).subst
      (instVars (unboundIn xs σ) fun v => normPat registry.theory (τ₀ v)) =
      normPat registry.theory (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1)
        (resolveN (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) a)) := by
  have hdO : Passes ShapeTest.scope (readCtx X) := hsh.expand
  obtain ⟨hRP, hRw, hRa, hRm⟩ := resolved_guard hsh hapart hσ hg hgw hga
    ((ctxDefs registry.theory (readCtx X)).length + 1)
  have hRc := ((passes_ctorWF _).mp hRP).1
  have hι : ∀ m ∈ (resolveN (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) (g.subst σ.toSubst)).metas,
      PatWithin (openBase registry X) (usedNames registry X) (instVars (unboundIn xs σ) τ₀ m) ∧
        (instVars (unboundIn xs σ) τ₀ m).constructorOnly = true := by
    intro m hm
    unfold instVars
    split
    · rename_i hmU
      have hmU' : m ∈ unboundIn xs σ := by simpa using hmU
      obtain ⟨h1, h2, -⟩ := hτ m hmU' ((hRm m hmU').mp hm)
      exact ⟨h1, h2⟩
    · exact ⟨⟨Nat.zero_le _, by simp [patConsts]⟩, rfl⟩
  have hQc := passes_subst_of (P := (ShapeTest.noDestructor : ShapeTest Sig)) _
    (by rw [GTermPattern.passes_noDestructor]; exact hRc)
    fun m hm => by rw [GTermPattern.passes_noDestructor]; exact (hι m hm).2
  rw [GTermPattern.passes_noDestructor] at hQc
  have hQw := patWithin_subst_of _ hRw fun m hm => (hι m hm).1
  have hopen := openEq_of_evalT_openNames hgen hfaith hQc
    (hdO.resolveN_constructorOnly registry.theory _ hac) hQw
    (patWithin_resolveN (defs_within _) _ a haw) (by
      unfold GTermPattern.evalT
      rw [normTerm_eval_instance htv hapart hθ hσ hgm fun x hx hxg => (hτ x hx hxg).2.2,
        eval_resolveN_leaf htv ham, hval])
  rw [← normPat_subst_instVars _ (normPat_idem _ _) (varsArgwise_normPat hK hRc hRa),
    normPat_subst_normPat, normPat_eq_of_openEq hopen, resolveN_resolveN (ctxDefs_acyclic _ _)]

/-- **The arguments of an observation of the leaf, after its definitions**, are patterns the
matcher may bind, mention no binder, and have under the construction's names their values
under `tv`. -/
private theorem obs_args (hsh : Passes ShapeTest.scope X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hapart : BindersApart xs (readCtx X)) {A : GActionPattern Sig} {s : TimeMetaId}
    (hA : (A, s) ∈ observedList (readCtx X)) :
    ∀ a ∈ actionArgs A, a.constructorOnly = true ∧
      PatWithin (openBase registry X) (usedNames registry X) a ∧
      (∀ m ∈ a.metas, m ∈ X.flatMap Constraint.termMetas) ∧
      Bindable registry X tv (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) a) ∧
      (∀ m ∈ (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) a).metas, m ∉ xs) ∧
      (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) a).eval (openNames registry X) =
        a.eval tv := by
  obtain ⟨hAP, hAw, hAm⟩ := obs_facts (registry := registry) hsh hapart hA
  obtain ⟨hAc, hAwf⟩ := (act_passes_ctorWF A).mp hAP
  intro a ha
  have hm : ∀ m ∈ a.metas, m ∈ X.flatMap Constraint.termMetas ∧ m ∉ xs := fun m hm =>
    hAm m (by rw [GActionPattern.metas_eq_actionArgs]; exact List.mem_flatMap.mpr ⟨a, ha, hm⟩)
  exact ⟨actionArgs_constructorOnly hAc a ha, hAw a ha, fun m h => (hm m h).1,
    bindable_resolveN hsh htv (hAw a ha) (actionArgs_constructorOnly hAc a ha)
      (actionArgs_wellFormed hAwf a ha) fun m h => (hm m h).1,
    resolveN_apart hapart _ _ fun m h => (hm m h).2, eval_resolveN_leaf htv fun m h => (hm m h).1⟩

/-- **A variable of an action is a variable of one of its arguments, which has a partner among
the arguments of an action with as many.** -/
private theorem exists_arg_of_mem_metas {G A : GActionPattern Sig}
    (hlen : (actionArgs G).length = (actionArgs A).length) {m : TermMetaId} (hm : m ∈ G.metas) :
    ∃ g a, (g, a) ∈ (actionArgs G).zip (actionArgs A) ∧ m ∈ g.metas := by
  rw [GActionPattern.metas_eq_actionArgs] at hm
  obtain ⟨g, hg, hmg⟩ := List.mem_flatMap.mp hm
  obtain ⟨a, hga⟩ := exists_mem_zip hlen g hg
  exact ⟨g, a, hga, hmg⟩

/-- **The syntactic step**: where the guard matches the resolved observation syntactically, the
match binds each unbound binder of the guard to a part of the observation of the binder's value
modulo the theory (`normTerm_var_eq_of_argwisePath`), and binds exactly the guard's unbound
binders. -/
private theorem satStep_syn (hsh : Passes ShapeTest.scope X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hapart : BindersApart xs (readCtx X)) (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {G A : GActionPattern Sig} {s : TimeMetaId} {σ σ' : Bindings Sig}
    (hGm : ∀ m ∈ G.metas, m ∈ xs ∨ (σ.lookup m).isSome = true)
    (hGa : ∀ q ∈ actionArgs G,
      varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) q = true)
    (hA : (A, s) ∈ observedList (readCtx X))
    (hAv : A.evalT registry.theory tv = G.evalT registry.theory θ)
    (hσ : BindsAtN registry X tv xs θ σ)
    (hm : matchActionPat G (resolveAct (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) A) σ = some σ') :
    BindsAtN registry X tv xs θ σ' ∧ Bindings.Sub σ σ' ∧
      (∀ x ∈ xs, (σ'.lookup x).isSome = true ↔ ((σ.lookup x).isSome = true ∨ x ∈ G.metas)) ∧
      ∀ m ∈ G.metas, (σ'.lookup m).isSome = true := by
  obtain ⟨hAP, -, -⟩ := obs_facts (registry := registry) hsh hapart hA
  have hres := obs_args hsh htv hapart hA
  obtain ⟨-, hmap⟩ := evalT_args hAv.symm
  obtain ⟨hlen, hpair⟩ := pairs_of_map_eq hmap
  obtain ⟨hsubst, hsub⟩ := matchActionPat_subst_args hm
  rw [actionArgs_resolveAct] at hsubst
  obtain ⟨-, hspair⟩ := pairs_of_map_eq hsubst
  have hlook := matchActionPat_lookup
    (Q := fun r => Bindable registry X tv r ∧ ∀ v ∈ r.metas, v ∉ xs)
    (fun f as h a ha => ⟨h.1.args a ha, fun v hv => h.2 v (by
      simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hv⟩)⟩) hm (by
      rw [actionArgs_resolveAct]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ⟨(hres a₀ ha₀).2.2.2.1, (hres a₀ ha₀).2.2.2.2.1⟩)
  have hall : ∀ m ∈ G.metas, (σ'.lookup m).isSome = true := by
    intro m hmG
    rcases hGm m hmG with hx | hb
    · cases hn : σ'.lookup m with
      | some _ => rfl
      | none =>
          exfalso
          obtain ⟨g, a, hga, hmg⟩ := exists_arg_of_mem_metas hlen hmG
          have h := Spec.GTermPattern.mem_metas_subst_of_mem (x := m) σ'.toSubst g hmg
            (by simp [Bindings.toSubst, hn])
          have hs := hspair _ hga
          dsimp only at hs
          rw [hs] at h
          exact (hres a (List.of_mem_zip hga).2).2.2.2.2.1 m h hx
    · exact hsub.isSome hb
  refine ⟨⟨fun m r hr => ?_, ?_⟩, hsub, fun x _ => ⟨fun h => ?_, fun h => ?_⟩, hall⟩
  · cases hl : σ.lookup m with
    | some r₀ =>
        rw [hsub m r₀ hl] at hr
        obtain rfl := Option.some.inj hr
        exact hσ.lookup m _ hl
    | none =>
        rcases hlook m r hr with h | ⟨hrB, hrx⟩
        · rw [hl] at h; cases h
        · refine ⟨hrB, hrx, ?_⟩
          have hmG : m ∈ G.metas := (matchActionPat_dom' hm m (by rw [hr]; rfl)).resolve_left
            (by rw [hl]; simp)
          have hmx : m ∈ xs := (hGm m hmG).resolve_right (by rw [hl]; simp)
          have hmU : m ∈ unboundIn xs σ := List.mem_filter.mpr ⟨hmx, by simp [hl]⟩
          obtain ⟨g, a, hga, hmg⟩ := exists_arg_of_mem_metas hlen hmG
          have hpath := argwisePath?_of_varsArgwise hmU g hmg (hGa g (List.of_mem_zip hga).1)
          have hs := hspair _ hga
          have hv := hpair _ hga
          dsimp only at hs hv
          have heq : registry.theory.normTerm
              (g.eval fun v => (σ'.toSubst v).eval (openNames registry X)) =
              registry.theory.normTerm (g.eval θ) := by
            rw [← GTermPattern.eval_subst, hs, (hres a (List.of_mem_zip hga).2).2.2.2.2.2, hv]
          have := normTerm_var_eq_of_argwisePath g hpath heq
          simp only [Bindings.toSubst, hr, Option.getD_some] at this
          rw [this, hθ]
  · have hσP : σ.Passes ShapeTest.ctorWF := fun b hb => (passes_ctorWF _).mpr (hσ.entries b hb)
    have := matchActionPat_passes hm
      (resolveAct_passes (defs_ctorWF hsh _) ((ctxDefs registry.theory (readCtx X)).length + 1) hAP)
      hσP
    exact fun b hb => (passes_ctorWF _).mp (this b hb)
  · by_cases hb : (σ.lookup x).isSome = true
    · exact .inl hb
    · exact .inr ((matchActionPat_dom' hm x h).resolve_left hb)
  · rcases h with h | h
    · exact hsub.isSome h
    · exact hall x h

/-- **The step modulo the theory**: for each unbound binder of the guard, a pattern within the
leaf's names of the binder's value, a part of the observation's normal form
(`exists_pattern_of_subterm_normTerm`); the guard's normal form at the normal forms of these
patterns is the observation's normal form (`normPat_instance_eq`), so the matcher modulo the
theory binds the binders to them (`matchActModE_complete`), and binds exactly the guard's unbound
binders. -/
private theorem satStep_mod (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsh : Passes ShapeTest.scope X) (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hapart : BindersApart xs (readCtx X)) (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {G A : GActionPattern Sig} {s : TimeMetaId} {σ : Bindings Sig} {capped : Bool}
    (hGP : G.passes ShapeTest.ctorWF = true)
    (hGin : ∀ q ∈ actionArgs G, PatWithin (openBase registry X) (usedNames registry X) q)
    (hGm : ∀ m ∈ G.metas, m ∈ xs ∨ (σ.lookup m).isSome = true)
    (hGa : ∀ q ∈ actionArgs G,
      varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) q = true)
    (hA : (A, s) ∈ observedList (readCtx X))
    (hAv : A.evalT registry.theory tv = G.evalT registry.theory θ)
    (hσ : BindsAtN registry X tv xs θ σ) :
    ∃ σ' ∈ matchActModE registry.theory (acSymbols registry.theory)
        (ctxDefs registry.theory (readCtx X)) ((ctxDefs registry.theory (readCtx X)).length + 1)
        xs G (normActPat registry.theory (resolveAct (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1)
          (resolveAct (ctxDefs registry.theory (readCtx X))
            ((ctxDefs registry.theory (readCtx X)).length + 1) A))) σ capped,
      BindsAtN registry X tv xs θ σ' ∧ Bindings.Sub σ σ' ∧
      (∀ x ∈ xs, (σ'.lookup x).isSome = true ↔ ((σ.lookup x).isSome = true ∨ x ∈ G.metas)) ∧
      ∀ m ∈ G.metas, (σ'.lookup m).isSome = true := by
  classical
  obtain ⟨hAP, -, -⟩ := obs_facts (registry := registry) hsh hapart hA
  have hres := obs_args hsh htv hapart hA
  obtain ⟨hhead, hmap⟩ := evalT_args hAv.symm
  obtain ⟨hlen, hpair⟩ := pairs_of_map_eq hmap
  obtain ⟨hGc, hGw⟩ := (act_passes_ctorWF G).mp hGP
  have hσP : σ.Passes ShapeTest.ctorWF := fun b hb => (passes_ctorWF _).mpr (hσ.entries b hb)
  have hgP : ∀ g ∈ actionArgs G, g.passes ShapeTest.ctorWF = true := fun g hg =>
    (passes_ctorWF g).mpr ⟨actionArgs_constructorOnly hGc g hg, actionArgs_wellFormed hGw g hg⟩
  have hmemG : ∀ g ∈ actionArgs G, ∀ m ∈ g.metas, m ∈ G.metas := fun g hg m hm => by
    rw [GActionPattern.metas_eq_actionArgs]; exact List.mem_flatMap.mpr ⟨g, hg, hm⟩
  -- a pattern of each unbound binder's value, within the leaf's names
  let Good : TermMetaId → Sig.GTermPattern → Prop := fun x q =>
    q.eval (openNames registry X) = θ x ∧
      PatWithin (openBase registry X) (usedNames registry X) q ∧ q.constructorOnly = true ∧
      q.wellFormed = true ∧ ∀ m ∈ q.metas, m ∉ xs ∧ tv m = openNames registry X m
  have hex : ∀ x ∈ unboundIn xs σ, x ∈ G.metas → ∃ q, Good x q := by
    intro x hx hxG
    obtain ⟨g, a, hga, hxg⟩ := exists_arg_of_mem_metas hlen hxG
    have hpath := argwisePath?_of_varsArgwise hx g hxg (hGa g (List.of_mem_zip hga).1)
    have hsub := isSubterm_normTerm_of_argwisePath (ν := θ) g hpath
    have hv := hpair _ hga
    dsimp only at hv
    obtain ⟨-, -, -, hB, hBx, hBv⟩ := hres a (List.of_mem_zip hga).2
    rw [hθ, hv, ← hBv] at hsub
    obtain ⟨q, hq, hqw, hqc, hqf, hqm⟩ :=
      exists_pattern_of_subterm_normTerm hK hL hB.within hB.ctor hB.wf hsub
    exact ⟨q, hq, hqw, hqc, hqf, fun m hm => ⟨hBx m (hqm m hm), hB.named m (hqm m hm)⟩⟩
  let τ₀ : TermMetaId → Sig.GTermPattern := fun x =>
    if h : ∃ q, Good x q then h.choose else .metaVar x
  have hτ₀ : ∀ x ∈ unboundIn xs σ, x ∈ G.metas → Good x (τ₀ x) := by
    intro x hx hxG
    have h := hex x hx hxG
    simp only [τ₀, h, ↓reduceDIte]
    exact h.choose_spec
  -- the guard's normal form at the patterns is the observation's
  have hPAn : (normActPat registry.theory (resolveAct (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) (G.subst σ.toSubst))).subst
        (instVars (unboundIn xs σ) fun v => normPat registry.theory (τ₀ v)) =
      normActPat registry.theory (resolveAct (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1)
        (resolveAct (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) A)) := by
    refine subst_normActPat_eq hhead (map_eq_map_of_zip hlen fun p hp => ?_)
    have hg := (List.of_mem_zip hp).1
    obtain ⟨hac, haw, ham, -⟩ := hres _ (List.of_mem_zip hp).2
    have hv := hpair _ hp
    exact normPat_instance_eq hgen hK hsh hfaith htv hapart hθ hσ (hgP _ hg) (hGin _ hg)
      (fun m hm => hGm m (hmemG _ hg m hm)) (hGa _ hg) hac haw ham hv fun x hx hxg => by
        obtain ⟨h1, h2, h3, -, -⟩ := hτ₀ x hx (hmemG _ hg x hxg)
        exact ⟨h2, h3, by rw [h1, hθ]⟩
  have hPargs : actionArgs (normActPat registry.theory (resolveAct
      (ctxDefs registry.theory (readCtx X)) ((ctxDefs registry.theory (readCtx X)).length + 1)
      (G.subst σ.toSubst))) = (actionArgs G).map fun g => normPat registry.theory
        (resolveN (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) (g.subst σ.toSubst)) := by
    rw [actionArgs_normActPat, actionArgs_resolveAct, actionArgs_subst, List.map_map,
      List.map_map]
    rfl
  have hR := fun g (hg : g ∈ actionArgs G) => resolved_guard hsh hapart hσ (hgP g hg) (hGin g hg)
    (hGa g hg) ((ctxDefs registry.theory (readCtx X)).length + 1)
  obtain ⟨σ', hmem, hext⟩ := matchActModE_complete (acs := acSymbols registry.theory)
    (xs := xs) (G := G) (σ := σ) (capped := capped)
    (τ := fun v => normPat registry.theory (τ₀ v)) rfl
    (by
      rw [termArgs_eq_actionArgs, hPargs]
      intro p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      have hc := (passes_ctorWF _).mp (hR g hg).1
      exact acBinary_of_wellFormed _ (normPat_bindable hK hL hc.1 hc.2).2.1)
    (by
      rw [termArgs_eq_actionArgs, hPargs]
      intro p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      exact varsCongruent_of_varsArgwise _
        (varsArgwise_normPat hK ((passes_ctorWF _).mp (hR g hg).1).1 (hR g hg).2.2.1))
  have hN := normActPat_ctorWF hK hL (resolveAct_passes (defs_ctorWF hsh registry.theory)
    ((ctxDefs registry.theory (readCtx X)).length + 1)
    (GActionPattern.passes_subst hσP.toSubst G hGP))
  rw [hPAn] at hmem
  refine ⟨σ', hmem, ?_⟩
  unfold ExtendsAt at hext
  have hPm : ∀ x ∈ unboundIn xs σ, x ∈ (normActPat registry.theory (resolveAct
      (ctxDefs registry.theory (readCtx X)) ((ctxDefs registry.theory (readCtx X)).length + 1)
      (G.subst σ.toSubst))).metas ↔ x ∈ G.metas := by
    intro x hx
    rw [GActionPattern.metas_eq_actionArgs, hPargs]
    constructor
    · intro h
      obtain ⟨_, hp, hxp⟩ := List.mem_flatMap.mp h
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      have hc := (passes_ctorWF _).mp (hR g hg).1
      exact hmemG g hg x (((hR g hg).2.2.2 x hx).mp
        ((normPat_bindable hK hL hc.1 hc.2).2.2.1 x hxp))
    · intro h
      obtain ⟨g, a, hga, hxg⟩ := exists_arg_of_mem_metas hlen h
      have hg := (List.of_mem_zip hga).1
      exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hg,
        mem_metas_normPat_of_varsArgwise hK ((passes_ctorWF _).mp (hR g hg).1).1
          (hR g hg).2.2.1 x hx (((hR g hg).2.2.2 x hx).mpr hxg)⟩
  have hsub : Bindings.Sub σ σ' := fun v r h => by rw [hext v, h]; rfl
  have hiff : ∀ x ∈ xs,
      (σ'.lookup x).isSome = true ↔ ((σ.lookup x).isSome = true ∨ x ∈ G.metas) := by
    intro x hx
    rw [hext x]
    cases hl : σ.lookup x with
    | some r => simp
    | none =>
        have hxU : x ∈ unboundIn xs σ := List.mem_filter.mpr ⟨hx, by simp [hl]⟩
        rw [← hPm x hxU]
        by_cases h : x ∈ (normActPat registry.theory (resolveAct
          (ctxDefs registry.theory (readCtx X)) ((ctxDefs registry.theory (readCtx X)).length + 1)
          (G.subst σ.toSubst))).metas <;> simp [hxU, h]
  refine ⟨⟨fun m r hr => ?_, ?_⟩, hsub, hiff, fun m hm => ?_⟩
  · rw [hext m] at hr
    cases hl : σ.lookup m with
    | some r₀ =>
        rw [hl] at hr
        simp only [Option.some_or, Option.some.injEq] at hr
        subst hr
        exact hσ.lookup m r₀ hl
    | none =>
        rw [hl] at hr
        simp only [Option.none_or] at hr
        split at hr
        · rename_i hS
          cases hr
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hS
          obtain ⟨hmU, hmP⟩ := hS
          obtain ⟨h1, h2, h3, h4, h5⟩ := hτ₀ m hmU ((hPm m hmU).mp hmP)
          obtain ⟨hc', hw', hm', hW'⟩ := normPat_bindable hK hL h3 h4
          refine ⟨⟨hW' _ _ h2, hc', hw', fun v hv => (h5 v (hm' v hv)).2⟩,
            fun v hv => (h5 v (hm' v hv)).1, ?_⟩
          rw [normTerm_eval_normPat, h1, hθ]
        · cases hr
  · have hAn := normActPat_ctorWF hK hL (resolveAct_passes (defs_ctorWF hsh registry.theory)
      ((ctxDefs registry.theory (readCtx X)).length + 1)
      (resolveAct_passes (defs_ctorWF hsh registry.theory)
        ((ctxDefs registry.theory (readCtx X)).length + 1) hAP))
    have := matchActModE_passes (acSpines_ctorWF registry.theory) hN hAn hσP σ' hmem
    exact fun b hb => (passes_ctorWF _).mp (this b hb)
  · rcases hGm m hm with hx | hb
    · exact (hiff m hx).mpr (.inr hm)
    · exact hsub.isSome hb

/-- **One action guard, matched as the saturation reads a solved leaf**: where the leaf observes an
action of the guard's value modulo the theory, and the guard's unbound binders sit at
argument-wise positions of it, the guard matches the resolved observation syntactically
(`satStep_syn`), or else modulo the theory against its normal form (`satStep_mod`); either way
from bindings at their values modulo the theory to such bindings, which bind exactly the guard's
binders besides. -/
theorem satStep {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {tv : Sig.TermValuation}
    {xs : List TermMetaId} {θ : Sig.TermValuation}
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsh : Passes ShapeTest.scope X) (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    (hapart : BindersApart xs (readCtx X)) (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {G A : GActionPattern Sig} {s : TimeMetaId} {σ : Bindings Sig} {capped : Bool}
    (hGc : G.constructorOnly = true) (hGw : G.wellFormed = true)
    (hGin : ∀ q ∈ actionArgs G, PatWithin (openBase registry X) (usedNames registry X) q)
    (hGm : ∀ m ∈ G.metas, m ∈ xs ∨ (σ.lookup m).isSome = true)
    (hGa : ∀ q ∈ actionArgs G,
      varsArgwise (argwiseGate registry.theory) (unboundIn xs σ) q = true)
    (hA : (A, s) ∈ observedList (readCtx X))
    (hAv : A.evalT registry.theory tv = G.evalT registry.theory θ)
    (hσ : BindsAtN registry X tv xs θ σ) :
    ∃ σ', (matchActionPat G (resolveAct (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) A) σ = some σ' ∨
      (matchActionPat G (resolveAct (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) A) σ = none ∧
        σ' ∈ matchActModE registry.theory (acSymbols registry.theory)
          (ctxDefs registry.theory (readCtx X)) ((ctxDefs registry.theory (readCtx X)).length + 1)
          xs G (normActPat registry.theory (resolveAct (ctxDefs registry.theory (readCtx X))
            ((ctxDefs registry.theory (readCtx X)).length + 1)
            (resolveAct (ctxDefs registry.theory (readCtx X))
              ((ctxDefs registry.theory (readCtx X)).length + 1) A))) σ capped)) ∧
      BindsAtN registry X tv xs θ σ' ∧ Bindings.Sub σ σ' ∧
      (∀ x ∈ xs, (σ'.lookup x).isSome = true ↔ ((σ.lookup x).isSome = true ∨ x ∈ G.metas)) ∧
      ∀ m ∈ G.metas, (σ'.lookup m).isSome = true := by
  cases hm : matchActionPat G (resolveAct (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1) A) σ with
  | some σ' => exact ⟨σ', .inl rfl, satStep_syn hsh htv hapart hθ hGm hGa hA hAv hσ hm⟩
  | none =>
      obtain ⟨σ', hmem, h⟩ := satStep_mod (capped := capped) hgen hK hL hsh hfaith htv hapart hθ
        ((act_passes_ctorWF G).mpr ⟨hGc, hGw⟩) hGin hGm hGa hA hAv hσ
      exact ⟨σ', .inr ⟨rfl, hmem⟩, h⟩

end Step

/-! ## The action guards -/

/-- **The run of the action guards' matcher as the saturation reads a solved leaf, over normal
forms**: where, for each action guard `G @ #i` of `gs`, the leaf observes, at the slot `slot`
gives `#i`, an action of the value of `G` under `θ` modulo the theory, and the guards bind their
binders at argument-wise positions (`actsArgwise`, from the binders `B` the bindings bind), the
run exists (`SatRun`): each guard matched syntactically where that succeeds, else modulo the
theory (`satStep`), at the slot of `#i` the bindings have, which is `slot`'s.  The run keeps the
bindings at their values modulo the theory, binds every variable of the guards, exactly the
binders the symbolic run says, and every guard's slot. -/
theorem satRun_of_observedN {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {tv : Sig.TermValuation}
    (hs : registry.theory.constructorStructural = false)
    (hgen : Normalization.Generic registry.theory.normTerm)
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    (hsh : Passes ShapeTest.scope X) (hfaith : OpenNamesFaithful registry X)
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry X m)
    {xs : List TermMetaId} (hapart : BindersApart xs (readCtx X))
    {θ : Sig.TermValuation} (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {capped : Bool} {slot : TimeMetaId → TimeMetaId} :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (B : List TermMetaId),
      (∀ p ∈ gs, p.1.constructorOnly = true ∧ p.1.wellFormed = true ∧
        (∀ q ∈ actionArgs p.1, PatWithin (openBase registry X) (usedNames registry X) q) ∧
        ∀ m ∈ p.1.metas, m ∈ xs ∨ (σ.lookup m).isSome = true) →
      (actsArgwise (argwiseGate registry.theory) xs gs B).1 = true →
      (∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B) →
      (∀ p ∈ gs, ∃ A, (A, slot p.2) ∈ observedList (readCtx X) ∧
        A.evalT registry.theory tv = p.1.evalT registry.theory θ) →
      BindsAtN registry X tv xs θ σ → (∀ b ∈ ρ, b.2 = slot b.1) →
      ∃ σf ρf, SatRun registry.theory (readCtx X) (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) xs capped gs σ ρ σf ρf ∧
        BindsAtN registry X tv xs θ σf ∧ Bindings.Sub σ σf ∧
        (∀ x ∈ xs, (σf.lookup x).isSome = true ↔
          x ∈ (actsArgwise (argwiseGate registry.theory) xs gs B).2) ∧
        (∀ p ∈ gs, ∀ m ∈ p.1.metas, (σf.lookup m).isSome = true) ∧
        (∀ b ∈ ρf, b ∈ ρ ∨ ∃ p ∈ gs, b = (p.2, slot p.2)) ∧
        (∀ p ∈ gs, ρf.any (·.1 == p.2) = true) ∧ ∀ b ∈ ρ, b ∈ ρf
  | [], σ, ρ, B, _, _, hB, _, hσ, _ =>
      ⟨σ, ρ, .nil, hσ, Bindings.Sub.refl σ, hB, by simp, fun b hb => .inl hb, by simp,
        fun _ h => h⟩
  | (G, i) :: gs, σ, ρ, B, hG, hact, hB, hobs, hσ, hρ => by
      have h2 : (actsArgwise (argwiseGate registry.theory) xs ((G, i) :: gs) B).2 =
          (actsArgwise (argwiseGate registry.theory) xs gs
            (B ++ G.metas.filter xs.contains)).2 := rfl
      simp only [actsArgwise, Bool.and_eq_true, List.all_eq_true] at hact
      have hU : (xs.filter fun x => !B.contains x) = unboundIn xs σ := by
        unfold unboundIn
        refine List.filter_congr fun x hx => ?_
        have h := hB x hx
        cases hl : σ.lookup x with
        | none =>
            have : x ∉ B := fun hm => by simpa [hl] using h.mpr hm
            simp [this]
        | some r =>
            have : x ∈ B := h.mp (by simp [hl])
            simp [this]
      obtain ⟨A, hA, hAv⟩ := hobs _ List.mem_cons_self
      obtain ⟨hGc, hGw, hGin, hGm⟩ := hG _ List.mem_cons_self
      obtain ⟨σ₁, hstep, hσ₁, hs₁, hiff₁, hall₁⟩ := satStep (capped := capped) hgen hK hL hsh
        hfaith htv hapart hθ hGc hGw hGin hGm
        (fun q hq => by rw [← hU]; exact hact.1 q (by rwa [termArgs_eq_actionArgs])) hA hAv hσ
      have hhead := (evalT_args hAv.symm).1
      have hslot' : ∀ b ∈ (if ρ.any (·.1 == i) then ρ else (i, slot i) :: ρ),
          b.2 = slot b.1 := by
        intro b hb
        split at hb
        · exact hρ b hb
        · rcases List.mem_cons.mp hb with rfl | hb
          · rfl
          · exact hρ b hb
      have hsup : ∀ b ∈ ρ, b ∈ (if ρ.any (·.1 == i) then ρ else (i, slot i) :: ρ) := by
        intro b hb
        split
        · exact hb
        · exact List.mem_cons_of_mem _ hb
      have hhas : (if ρ.any (·.1 == i) then ρ else (i, slot i) :: ρ).any (·.1 == i) = true := by
        split
        · assumption
        · simp
      obtain ⟨σf, ρf, hrun, hσf, hsf, hBf, hbf, hρf, hanyf, hsubf⟩ :=
        satRun_of_observedN hs hgen hK hL hsh hfaith htv hapart hθ gs σ₁ _
          (B ++ G.metas.filter xs.contains)
          (fun p hp => by
            obtain ⟨h1, h2, h3, h4⟩ := hG p (List.mem_cons_of_mem _ hp)
            exact ⟨h1, h2, h3, fun m hm => (h4 m hm).imp_right hs₁.isSome⟩)
          hact.2
          (fun x hx => by rw [hiff₁ x hx, hB x hx]; simp [hx])
          (fun p hp => hobs p (List.mem_cons_of_mem _ hp)) hσ₁ hslot'
      have hρc : (ρ.all fun b => b.1 != i || b.2 == slot i) = true := by
        refine List.all_eq_true.mpr fun b hb => ?_
        by_cases hbi : b.1 = i
        · simp [hbi, hρ b hb]
        · simp [hbi]
      refine ⟨σf, ρf, ?_, hσf, hs₁.trans hsf, by rw [h2]; exact hBf, ?_, ?_, ?_,
        fun b hb => hsubf b (hsup b hb)⟩
      · rcases hstep with hm | ⟨hnone, hmem⟩
        · exact .syn (.inr ⟨A, by rw [readCtx_readCtx]; exact hA, rfl⟩)
            (by rw [sameHead_resolveAct]; exact hhead) hρc hm hrun
        · exact .mod hA hs hhead hρc hnone hmem hrun
      · intro p hp m hm
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hsf.isSome (hall₁ m hm)
        · exact hbf p hp m hm
      · intro b hb
        rcases hρf b hb with hb | ⟨p, hp, rfl⟩
        · split at hb
          · exact .inl hb
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact .inr ⟨(G, i), List.mem_cons_self, rfl⟩
            · exact .inl hb
        · exact .inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨b, hb, hbi⟩ := List.any_eq_true.mp hhas
          exact List.any_eq_true.mpr ⟨b, hsubf b hb, hbi⟩
        · exact hanyf p hp

end Tamalean.Metatheory.Refutation.SolvedForm
