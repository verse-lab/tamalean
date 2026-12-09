module

public import Tamalean.Core.Search.SearchNamesFrom
public import Tamalean.Core.Search.Invariant.SplitRecordsFresh
public import Tamalean.Core.Search.Invariant.GuardsArgwise
import Tamalean.Core.Search.SearchMetas
import Tamalean.Core.Search.GuardsModuloEqs
import Tamalean.Core.Search.GuardsApart
import Tamalean.Core.Search.ArgwiseMatch
import Tamalean.Core.Search.MatchModuloShapes
import Tamalean.Core.Search.SearchInstances
import Tamalean.Core.Search.SearchConcrete
import Tamalean.Core.Search.GuardsMatch
import Tamalean.Core.Search.CaseNamesSteps
import Tamalean.Core.Search.VariableCarry
import Tamalean.Core.Search.Resolution
import Tamalean.Core.Search.MatchedForm
import Tamalean.Core.Search.UniversalsHold
public import Tamalean.Core.Search.MatchModuloComplete

/-!
# The saturation's instances bind every binder

The saturation instantiates a guarded universal at the bindings of a match of its guards
(`saturationMove?`): it matches the action guards one at a time against the observations of the
context (`findGuardMatch`), then reads the equation guards in passes (`matchEqGuards`), and takes
the bindings of the binders (`bindingsBack`).  Every binder of a universal `guardedOf` reads as
guarded is in a guard (`GuardedBinds.binders`), and a match binds every variable of the guards it
reads, so the instance binds every binder (`namesMetas_of_saturationMove?`).

* **A syntactic match** binds exactly the variables of the guard (`matchTermPat_isSome_iff`).
* **A match modulo the theory**, over a carrier that is not structural, matches the guard's normal
  form after the bindings and the context's definitions (`matchActModE`, `matchEqGuard`), and binds
  exactly the binders still unbound that the normal form keeps (`matchModAC_bindsOver`).  The
  binders are renamed apart from every variable of the context (`Guarded.apart`), so a binding's
  pattern, a part of an observation or of its normal form, names none of them
  (`SearchMetas.lean`), and the normal form keeps a binder exactly where the guard has it at an
  argument-wise position (`mem_metas_normPat_of_varsArgwise`).
* **The scope's run** says where each binder sits (`Guarded.argwiseB`): in the guard that binds it,
  in the order the saturation reads the guards, at argument-wise positions.  The matcher runs in
  lockstep with it: from bindings that bind exactly the binders the run has bound, it reads the
  same guards with the same sides, and binds exactly the binders the run binds after them.  That is
  an invariant of every context the checker reaches (`Invariant.guardsArgwise`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-! ## The variables a match binds -/

/-- **From `σ` to `σ'`, a match binds the variables of `vars` that `M` admits, and no other**: it
keeps every binding, binds each such variable, and binds nothing outside them. -/
def BindsOver (vars : List TermMetaId) (M : TermMetaId → Prop) (σ σ' : Bindings Sig) : Prop :=
  (∀ m, (σ.lookup m).isSome = true → (σ'.lookup m).isSome = true) ∧
  (∀ m, (σ'.lookup m).isSome = true → (σ.lookup m).isSome = true ∨ (m ∈ vars ∧ M m)) ∧
  (∀ v ∈ vars, M v → (σ'.lookup v).isSome = true)

namespace BindsOver

variable {vars : List TermMetaId} {M M' : TermMetaId → Prop} {σ σ₁ σ₂ : Bindings Sig}

theorem trans (h₁ : BindsOver vars M σ σ₁) (h₂ : BindsOver vars M' σ₁ σ₂) :
    BindsOver vars (fun m => M m ∨ M' m) σ σ₂ := by
  refine ⟨fun m h => h₂.1 m (h₁.1 m h), fun m h => ?_, fun v hv hm => ?_⟩
  · rcases h₂.2.1 m h with h | ⟨hv, hm⟩
    · rcases h₁.2.1 m h with h | ⟨hv, hm⟩
      · exact .inl h
      · exact .inr ⟨hv, .inl hm⟩
    · exact .inr ⟨hv, .inr hm⟩
  · rcases hm with hm | hm
    · exact h₂.1 v (h₁.2.2 v hv hm)
    · exact h₂.2.2 v hv hm

theorem congr (h : BindsOver vars M σ σ₁) (hM : ∀ m, M m ↔ M' m) : BindsOver vars M' σ σ₁ :=
  ⟨h.1, fun m hm => (h.2.1 m hm).imp_right fun hv => ⟨hv.1, (hM m).mp hv.2⟩,
    fun v hv hm => h.2.2 v hv ((hM v).mpr hm)⟩

/-- The bindings themselves, where they bind every variable of `vars` that `M` admits. -/
theorem self (h : ∀ v ∈ vars, M v → (σ.lookup v).isSome = true) : BindsOver vars M σ σ :=
  ⟨fun _ h => h, fun _ h => .inl h, h⟩

theorem nil : BindsOver vars (fun _ => False) σ σ :=
  self fun _ _ h => h.elim

/-- One more binding of a variable of `vars`. -/
theorem cons {v : TermMetaId} (hv : v ∈ vars) (s : Sig.GTermPattern) :
    BindsOver vars (· = v) σ ((v, s) :: σ) := by
  refine ⟨fun m h => ?_, fun m h => ?_, fun w _ hw => ?_⟩
  · rw [Bindings.lookup_cons]; split
    · rfl
    · exact h
  · rw [Bindings.lookup_cons] at h
    split at h
    · rename_i hvm; exact .inr ⟨hvm ▸ hv, hvm.symm⟩
    · exact .inl h
  · subst hw; simp

end BindsOver

/-- Binding variables to the spines of hands binds just those variables. -/
theorem lookup_foldl_spines_isSome {f : Sig.FunSym} :
    ∀ (L : List (TermMetaId × List Sig.GTermPattern)) (σ : Bindings Sig) (m : TermMetaId),
      ((L.foldl (fun σ (v, h) => (v, acSpine f h) :: σ) σ).lookup m).isSome = true ↔
        (σ.lookup m).isSome = true ∨ m ∈ L.map Prod.fst
  | [], σ, m => by simp
  | (v, h) :: L, σ, m => by
      rw [List.foldl_cons, lookup_foldl_spines_isSome L _ m, Bindings.lookup_cons]
      by_cases hvm : v = m
      · subst hvm; simp
      · simp [hvm, Ne.symm hvm]

/-- Every deal into `k` hands has `k` hands. -/
theorem length_of_mem_deals {α : Type} {k : Nat} {l : List α} {hands : List (List α)}
    (h : hands ∈ deals k l) : hands.length = k := by
  have key : ∀ (l : List α) (hands : List (List α)),
      hands ∈ l.foldr (fun a hands => hands.flatMap fun h =>
        (List.range k).map fun j => h.modify j (a :: ·)) [List.replicate k []] →
      hands.length = k := by
    intro l
    induction l with
    | nil =>
        intro hands hh
        simp only [List.foldr_nil, List.mem_singleton] at hh
        subst hh
        simp
    | cons a l ih =>
        intro hands hh
        simp only [List.foldr_cons, List.mem_flatMap, List.mem_map] at hh
        obtain ⟨h₀, hh₀, j, -, rfl⟩ := hh
        rw [List.length_modify]
        exact ih h₀ hh₀
  exact key l hands (List.mem_filter.mp h).1

/-- **Matching pattern elements against distinct subject elements binds the variables of `vars`
of the pattern elements**, where the matcher does at each. -/
theorem matchDistinct_bindsOver {vars : List TermMetaId}
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, ∀ σ' ∈ m r s σ, BindsOver vars (· ∈ r.metas) σ σ') :
    ∀ (rs ss : List Sig.GTermPattern) (σ : Bindings Sig),
      ∀ x ∈ matchDistinct m rs ss σ, BindsOver vars (fun y => ∃ r ∈ rs, y ∈ r.metas) σ x.1
  | [], ss, σ, x, hx => by
      simp only [matchDistinct, List.mem_singleton] at hx
      subst hx
      exact BindsOver.nil.congr (by simp)
  | r :: rs, ss, σ, x, hx => by
      simp only [matchDistinct, List.mem_flatMap] at hx
      obtain ⟨⟨s, k⟩, -, σ', hσ', hx⟩ := hx
      exact ((hm r s σ σ' hσ').trans (matchDistinct_bindsOver hm rs _ σ' x hx)).congr
        (by simp)

/-- **Folding matchers over argument pairs binds the variables of `vars` each matcher binds.** -/
theorem foldl_bindsOver {α : Type} {vars : List TermMetaId} {xs : List α}
    {g : α → Bindings Sig → List (Bindings Sig)} {M : α → TermMetaId → Prop}
    (hg : ∀ x ∈ xs, ∀ σ, ∀ σ' ∈ g x σ, BindsOver vars (M x) σ σ') :
    ∀ σs : List (Bindings Sig), ∀ σ' ∈ xs.foldl (fun σs x => σs.flatMap (g x)) σs,
      ∃ σ ∈ σs, BindsOver vars (fun y => ∃ x ∈ xs, M x y) σ σ' := by
  induction xs with
  | nil =>
      intro σs σ' hσ'
      exact ⟨σ', hσ', BindsOver.nil.congr (by simp)⟩
  | cons x xs ih =>
      intro σs σ' hσ'
      simp only [List.foldl_cons] at hσ'
      obtain ⟨σ₁, hσ₁, h⟩ := ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) _ σ' hσ'
      obtain ⟨σ₀, hσ₀, hσ₁⟩ := List.mem_flatMap.mp hσ₁
      exact ⟨σ₀, hσ₀, ((hg x List.mem_cons_self σ₀ σ₁ hσ₁).trans h).congr (by simp)⟩

/-- The first patterns of the pairs of two lists of one length are the first list's. -/
theorem exists_mem_zip_fst {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length)
    {P : α → Prop} : (∃ x ∈ l₁.zip l₂, P x.1) ↔ ∃ a ∈ l₁, P a := by
  constructor
  · rintro ⟨x, hx, hP⟩
    exact ⟨x.1, (List.of_mem_zip hx).1, hP⟩
  · rintro ⟨a, ha, hP⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi2 : i < l₂.length := hl ▸ hi
    exact ⟨(l₁.zip l₂)[i]'(by simp [hi, hi2]), List.getElem_mem _, by simpa [hi, hi2] using hP⟩

/-- The variables of the elements of an `f`-spine are the pattern's. -/
theorem exists_mem_acElemsN_metas {f : Sig.FunSym} :
    ∀ (fuel : Nat) (p : Sig.GTermPattern) (y : TermMetaId),
      (∃ e ∈ acElemsN f fuel p, y ∈ e.metas) ↔ y ∈ p.metas := by
  intro fuel
  induction fuel with
  | zero => intro p y; simp [acElemsN]
  | succ fuel ih =>
      intro p y
      match p with
      | .func g [a, b] =>
          simp only [acElemsN]
          split
          · rw [show (∃ e ∈ acElemsN f fuel a ++ acElemsN f fuel b, y ∈ e.metas) ↔
                (∃ e ∈ acElemsN f fuel a, y ∈ e.metas) ∨ (∃ e ∈ acElemsN f fuel b, y ∈ e.metas) from
                by simp only [List.mem_append, or_and_right, exists_or], ih a y, ih b y]
            simp [GTermPattern.metas_func]
          · simp
      | .metaVar _ | .fresh _ | .const _ | .func _ [] | .func _ [_] | .func _ (_ :: _ :: _ :: _) =>
          simp [acElemsN]

/-- **Matching the elements of an AC pattern binds the variables of `vars` of the elements**, where
the matcher does at each: the elements that are no unbound variable of `vars` are matched, and the
variables left unbound each take a hand of the subject elements left. -/
theorem matchElems_bindsOver {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym}
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, ∀ σ' ∈ m r s σ, BindsOver vars (· ∈ r.metas) σ σ')
    {ps ss : List Sig.GTermPattern} {σ : Bindings Sig} {capped : Bool} :
    ∀ σ' ∈ matchElems vars eq f m ps ss σ capped,
      BindsOver vars (fun y => ∃ p ∈ ps, y ∈ p.metas) σ σ' := by
  intro σ' hσ'
  simp only [matchElems, List.mem_flatMap] at hσ'
  obtain ⟨⟨σ₁, rest⟩, hd, hσ'⟩ := hσ'
  have h₁ := matchDistinct_bindsOver hm _ ss σ _ hd
  dsimp only at h₁ hσ'
  -- the bare variables: the elements that are variables of `vars`
  have hbare : ∀ v, v ∈ ps.filterMap (fun p => match p with
      | .metaVar v => if vars.contains v then some v else none
      | _ => none) ↔ v ∈ vars ∧ (GTermPattern.metaVar v : Sig.GTermPattern) ∈ ps := by
    intro v
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨p, hp, hpv⟩
      split at hpv
      · split at hpv
        · cases hpv; exact ⟨List.contains_iff_mem.mp ‹_›, hp⟩
        · cases hpv
      · cases hpv
    · rintro ⟨hv, hp⟩
      exact ⟨_, hp, by simp [hv]⟩
  -- what the result binds beyond the matched elements' bindings
  suffices key : (∀ m, (σ₁.lookup m).isSome = true → (σ'.lookup m).isSome = true) ∧
      (∀ m, (σ'.lookup m).isSome = true → (σ₁.lookup m).isSome = true ∨
        m ∈ ps.filterMap (fun p => match p with
          | .metaVar v => if vars.contains v then some v else none
          | _ => none)) ∧
      (∀ v ∈ ps.filterMap (fun p => match p with
          | .metaVar v => if vars.contains v then some v else none
          | _ => none), (σ'.lookup v).isSome = true) by
    obtain ⟨k₁, k₂, k₃⟩ := key
    refine ⟨fun y hy => k₁ y (h₁.1 y hy), fun y hy => ?_, fun v hv hvp => ?_⟩
    · rcases k₂ y hy with hy | hy
      · rcases h₁.2.1 y hy with hy | ⟨hv, r, hr, hyr⟩
        · exact .inl hy
        · exact .inr ⟨hv, r, (List.mem_filter.mp hr).1, hyr⟩
      · obtain ⟨hv, hp⟩ := (hbare y).mp hy
        exact .inr ⟨hv, _, hp, by simp⟩
    · obtain ⟨p, hp, hvp⟩ := hvp
      by_cases hpv : ∃ w, p = .metaVar w ∧ vars.contains w = true
      · obtain ⟨w, rfl, hw⟩ := hpv
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hvp
        subst hvp
        exact k₃ _ ((hbare _).mpr ⟨hv, hp⟩)
      · refine k₁ v (h₁.2.2 v hv ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, hvp⟩)
        cases p with
        | metaVar w =>
            have : vars.contains w = false := by
              cases h : vars.contains w
              · rfl
              · exact absurd ⟨w, rfl, h⟩ hpv
            simpa using this
        | _ => rfl
  split at hσ'
  · cases hσ'
  · split at hσ'
    · cases hσ'
    split at hσ'
    · rename_i hopen
      split at hσ'
      · rw [List.mem_singleton.mp hσ']
        refine ⟨fun _ h => h, fun _ h => .inl h, fun v hv => ?_⟩
        by_contra hnb
        have : v ∈ (ps.filterMap (fun p => match p with
            | .metaVar v => if vars.contains v then some v else none
            | _ => none)).filter fun v => (σ₁.lookup v).isNone :=
          List.mem_filter.mpr ⟨hv, by simpa using hnb⟩
        exact List.eq_nil_iff_forall_not_mem.mp (List.isEmpty_iff.mp hopen) v this
      · cases hσ'
    split at hσ'
    · cases hσ'
    obtain ⟨hands, hh, rfl⟩ := List.mem_map.mp hσ'
    have hlen := length_of_mem_deals hh
    refine ⟨fun y hy => (lookup_foldl_spines_isSome _ _ y).mpr (.inl hy), fun y hy => ?_,
      fun v hv => ?_⟩
    · rcases (lookup_foldl_spines_isSome _ _ y).mp hy with hy | hy
      · exact .inl hy
      · rw [List.map_fst_zip (by omega)] at hy
        exact .inr (List.mem_filter.mp hy).1
    · refine (lookup_foldl_spines_isSome _ _ v).mpr ?_
      by_cases hb : (σ₁.lookup v).isSome = true
      · exact .inl hb
      · refine .inr ?_
        rw [List.map_fst_zip (by omega)]
        exact List.mem_filter.mpr ⟨hv, by simpa using hb⟩

/-- **A match modulo AC binds exactly the variables of `vars` of the pattern**, beyond the
bindings it extends: a variable of `vars` is bound where the pattern has it, and no other
variable is. -/
theorem matchModAC_bindsOver {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool} :
    ∀ (fuel : Nat) (p s : Sig.GTermPattern) (σ : Bindings Sig),
      ∀ σ' ∈ matchModAC acs vars eq capped fuel p s σ, BindsOver vars (· ∈ p.metas) σ σ'
  | 0, _, _, _, σ', h => by simp [matchModAC] at h
  | _ + 1, .metaVar v, s, σ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · rename_i hv
        split at h
        · rename_i t ht
          split at h
          · rw [List.mem_singleton.mp h]
            refine BindsOver.self fun w _ hw => ?_
            simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hw
            subst hw; simp [ht]
          · cases h
        · rw [List.mem_singleton.mp h]
          exact (BindsOver.cons (List.contains_iff_mem.mp hv) s).congr (by simp)
      · split at h
        · rename_i hv _
          rw [List.mem_singleton.mp h]
          refine BindsOver.self fun w hw hwm => ?_
          simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hwm
          subst hwm
          exact absurd (List.contains_iff_mem.mpr hw) (by simpa using hv)
        · cases h
  | _ + 1, .fresh _, _, σ, σ', h | _ + 1, .const _, _, σ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · rw [List.mem_singleton.mp h]; exact BindsOver.self (by simp)
      · cases h
  | fuel + 1, .func f ps, .func g ss, σ, σ', h => by
      simp only [matchModAC] at h
      split at h
      · cases h
      split at h
      · exact (matchElems_bindsOver (fun r s σ σ' h => matchModAC_bindsOver fuel r s σ σ' h)
          σ' h).congr fun y => exists_mem_acElemsN_metas _ _ y
      split at h
      · cases h
      rename_i hlen
      obtain ⟨σ₀, hσ₀, hb⟩ := foldl_bindsOver (M := fun x y => y ∈ x.1.metas)
        (fun x _ σ σ' h => matchModAC_bindsOver fuel x.1 x.2 σ σ' h) [σ] σ' h
      rw [List.mem_singleton.mp hσ₀] at hb
      refine hb.congr fun y => ?_
      refine (exists_mem_zip_fst (P := fun a : Sig.GTermPattern => y ∈ a.metas)
        (by simpa using hlen)).trans ?_
      simp [GTermPattern.metas_func]
  | _ + 1, .func _ _, .metaVar _, _, _, h | _ + 1, .func _ _, .fresh _, _, _, h
  | _ + 1, .func _ _, .const _, _, _, h => by simp [matchModAC] at h

/-- **A guard matched modulo the theory binds exactly the binders still unbound that its normal
form has**, after the bindings and the definitions (`matchActModE`). -/
theorem matchActModE_bindsOver {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {G An : GActionPattern Sig} {σ : Bindings Sig} {capped : Bool} :
    ∀ σ' ∈ matchActModE T acs defs n xs G An σ capped,
      BindsOver (unboundIn xs σ)
        (· ∈ (normActPat T (resolveAct defs n (G.subst σ.toSubst))).metas) σ σ' := by
  intro σ' h
  unfold matchActModE at h
  dsimp only at h
  generalize normActPat T (resolveAct defs n (G.subst σ.toSubst)) = A at h ⊢
  cases A <;> cases An
  all_goals try (simp at h; done)
  all_goals try (exact (matchModAC_bindsOver _ _ _ σ σ' h).congr (by simp [GActionPattern.metas]))
  simp only at h
  split at h
  · cases h
  rename_i hne
  obtain ⟨σ₀, hσ₀, hb⟩ := foldl_bindsOver (M := fun x y => y ∈ x.1.metas)
    (fun x _ σ σ' h => matchModAC_bindsOver _ x.1 x.2 σ σ' h) [σ] σ' h
  rw [List.mem_singleton.mp hσ₀] at hb
  refine hb.congr fun y => ?_
  have hlen : _ := (by simpa using hne : _ ∧ _).2
  refine (exists_mem_zip_fst (P := fun a : Sig.GTermPattern => y ∈ a.metas)
    (by simpa using hlen)).trans ?_
  simp [GActionPattern.metas_ProtoAction]

/-- **A syntactic match of an action binds exactly the variables of the guard**, beyond the
bindings. -/
theorem matchActionPat_isSome_iff {G A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat G A σ = some σ') (m : TermMetaId) :
    (σ'.lookup m).isSome = true ↔ (σ.lookup m).isSome = true ∨ m ∈ G.metas := by
  cases G <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | simpa [GActionPattern.metas] using matchTermPat_isSome_iff h m
      | (split at h
         · simpa [GActionPattern.metas] using matchTermPatList_isSome_iff h m
         · cases h)
      | cases h

/-! ## A side's normal form after the bindings and the definitions -/

/-- **A variable of a side's normal form after the bindings and the definitions is one of the
side's, or one `S` admits**, where the bindings' patterns and the definitions have their variables
in `S`, over a carrier whose normal forms invent no name (`Carries.mem_metas`). -/
theorem mem_metas_normPat_resolve {T : GTheory Sig} (hK : T.NamesKept)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {σ : Bindings Sig}
    {S : TermMetaId → Prop} (hσ : BindMetasIn S σ) (hdefs : ∀ d ∈ defs, MetasIn S d.2)
    {p : Sig.GTermPattern} (hco : (resolveN defs n (p.subst σ.toSubst)).constructorOnly = true)
    {m : TermMetaId} (hm : m ∈ (normPat T (resolveN defs n (p.subst σ.toSubst))).metas) :
    m ∈ p.metas ∨ S m := by
  rcases SolvedForm.mem_metas_resolveN n _ (Carries.mem_metas hK hco hm) with h | ⟨d, hd, h⟩
  · obtain ⟨m₀, hm₀, hmm⟩ := exists_of_mem_metas_subst _ p h
    unfold Bindings.toSubst at hmm
    cases hv : σ.lookup m₀ with
    | none =>
        rw [hv] at hmm
        simp only [Option.getD_none, GTermPattern.metas_metaVar, List.mem_singleton] at hmm
        exact .inl (hmm ▸ hm₀)
    | some v =>
        rw [hv] at hmm
        exact .inr (hσ.lookup hv m hmm)
  · exact .inr (hdefs d hd m h)

/-- **The definitions keep the variables of `vars` at argument-wise positions**, where they
define none of them and none occurs in a definition. -/
theorem varsArgwise_resolveN {arg : Sig.FunSym → Bool} {vars : List TermMetaId}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hk : ∀ d ∈ defs, d.1 ∉ vars)
    (hv : ∀ d ∈ defs, ∀ v ∈ d.2.metas, v ∉ vars) :
    ∀ (n : Nat) (p : Sig.GTermPattern), varsArgwise arg vars p = true →
      varsArgwise arg vars (resolveN defs n p) = true
  | 0, _, h => h
  | n + 1, p, h => by
      simp only [resolveN]
      split
      · exact h
      · refine varsArgwise_resolveN hk hv n _ ?_
        have hfix : ∀ x ∈ vars, defsSubst defs x = .metaVar x := fun x hx => by
          unfold defsSubst
          rw [List.find?_eq_none.mpr fun d hd hdx => hk d hd (by rw [beq_iff_eq.mp hdx]; exact hx)]
        rw [varsArgwise_subst arg hfix (fun v hv => hv) p ?_]
        · exact h
        · intro y _ hyv x hx hxy
          unfold defsSubst at hxy
          split at hxy
          · rename_i d hd
            exact hv d (List.mem_of_find?_eq_some hd) x hxy hx
          · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hxy
            exact hyv (hxy ▸ hx)

/-- **A variable still unbound that the side has at argument-wise positions stays in the side's
normal form after the bindings and the definitions**, where no binding's pattern and no definition
mentions such a variable, and none is defined (`mem_metas_normPat_of_varsArgwise`). -/
theorem mem_metas_normPat_resolve_of_argwise {T : GTheory Sig} (hK : T.NamesKept)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {σ : Bindings Sig}
    {vars : List TermMetaId} (hσ : ∀ b ∈ σ, ∀ v ∈ b.2.metas, v ∉ vars)
    (hun : ∀ v ∈ vars, σ.lookup v = none) (hk : ∀ d ∈ defs, d.1 ∉ vars)
    (hv : ∀ d ∈ defs, ∀ v ∈ d.2.metas, v ∉ vars) {p : Sig.GTermPattern}
    (harg : varsArgwise (argwiseGate T) vars p = true)
    (hco : (resolveN defs n (p.subst σ.toSubst)).constructorOnly = true)
    {x : TermMetaId} (hx : x ∈ vars) (hxp : x ∈ p.metas) :
    x ∈ (normPat T (resolveN defs n (p.subst σ.toSubst))).metas := by
  have hfix : ∀ y ∈ vars, σ.toSubst y = .metaVar y := fun y hy => by
    simp [Bindings.toSubst, hun y hy]
  have hsub : varsArgwise (argwiseGate T) vars (p.subst σ.toSubst) = true := by
    rw [varsArgwise_subst (argwiseGate T) hfix (fun v hv => hv) p ?_]
    · exact harg
    · intro y _ hyv z hz hzy
      unfold Bindings.toSubst at hzy
      cases hl : σ.lookup y with
      | none =>
          rw [hl] at hzy
          simp only [Option.getD_none, GTermPattern.metas_metaVar, List.mem_singleton] at hzy
          exact hyv (hzy ▸ hz)
      | some w =>
          rw [hl] at hzy
          exact hσ _ (Bindings.mem_of_lookup hl) z hzy hz
  refine mem_metas_normPat_of_varsArgwise hK hco (varsArgwise_resolveN hk hv n _ hsub) x hx ?_
  refine mem_metas_resolveN_of_undefined n _ ?_ fun d hd hdx => hk d hd (hdx ▸ hx)
  exact mem_metas_subst_of_mem _ p hxp (by rw [hfix x hx]; simp)

/-! ## The equation guards, in lockstep with the scope's run -/

/-- The bindings bind exactly the binders `B` of `xs`. -/
abbrev DomIs (xs : List TermMetaId) (σ : Bindings Sig) (B : List TermMetaId) : Prop :=
  ∀ x ∈ xs, (σ.lookup x).isSome = true ↔ x ∈ B

/-- The slot bindings bind exactly the slot binders `S` of `is`. -/
abbrev SlotsIs (is : List TimeMetaId) (ρ : List (TimeMetaId × TimeMetaId))
    (S : List TimeMetaId) : Prop :=
  ∀ i ∈ is, ρ.any (·.1 == i) = true ↔ i ∈ S

/-- **What the matcher reads of the carrier and the definitions**: normal forms invent no name,
the shape law, and definitions that pass the shape tests and have their variables in `S`. -/
structure MatchFacts (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (S : TermMetaId → Prop) : Prop where
  namesKept : T.NamesKept
  shapeLaw : T.ShapeLaw
  defsKept : DefsPasses ShapeTest.kept defs
  defsIn : ∀ d ∈ defs, MetasIn S d.2

/-- **The binders `xs` are apart from the definitions and from `S`**: no definition defines one,
and `S` admits none. -/
structure BindersOff (xs : List TermMetaId) (defs : List (TermMetaId × Sig.GTermPattern))
    (S : TermMetaId → Prop) : Prop where
  defs : ∀ d ∈ defs, d.1 ∉ xs
  vars : ∀ m, S m → m ∉ xs

/-- **One side of an equation guard, read in lockstep with the scope's run**: from bindings that
bind exactly the binders `B`, a match of the side `pat`, syntactic or, where the carrier is matched
modulo the theory, of its normal form, binds exactly `B` and the binders of `pat`, where those
still unbound sit at argument-wise positions of `pat`. -/
theorem side_lockstep {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {capped : Bool} {S : TermMetaId → Prop} {modE : Bool} (hF : MatchFacts T defs S)
    (hA : modE = true → BindersOff xs defs S) {σ : Bindings Sig}
    (hσK : σ.Passes ShapeTest.kept) (hσ : BindMetasIn S σ) {B : List TermMetaId}
    (hdom : DomIs xs σ B) {pat : Sig.GTermPattern} (hpK : pat.passes ShapeTest.kept = true)
    (hok : varsArgwise (argwiseGate T) (xs.filter fun x => !B.contains x) pat = true)
    {σ₁ : Bindings Sig}
    (h : (∃ q, matchTermPat pat q σ = some σ₁) ∨
      (modE = true ∧ ∃ eq fuel s, σ₁ ∈ matchModAC acs (unboundIn xs σ) eq capped fuel
        (normPat T (resolveN defs n (pat.subst σ.toSubst))) s σ)) :
    DomIs xs σ₁ (B ++ pat.metas.filter xs.contains) ∧
      ∀ m, (σ.lookup m).isSome = true → (σ₁.lookup m).isSome = true := by
  rcases h with ⟨q, hq⟩ | ⟨hmod, eq, fuel, s, hs⟩
  · refine ⟨fun x hx => ?_, fun m hm => (matchTermPat_isSome_iff hq m).mpr (.inl hm)⟩
    rw [matchTermPat_isSome_iff hq x, hdom x hx, List.mem_append, List.mem_filter]
    simp [hx]
  · have hB := matchModAC_bindsOver _ _ _ σ σ₁ hs
    have hoff := hA hmod
    have hco : (resolveN defs n (pat.subst σ.toSubst)).constructorOnly = true := by
      have := hF.defsKept.resolveN n _ (GTermPattern.passes_subst hσK.toSubst _ hpK)
      rw [GTermPattern.passes_kept, Bool.and_eq_true] at this
      exact this.1
    refine ⟨fun x hx => ⟨fun hb => ?_, fun hb => ?_⟩, hB.1⟩
    · rcases hB.2.1 x hb with hb | ⟨-, hxn⟩
      · exact List.mem_append_left _ ((hdom x hx).mp hb)
      · rcases mem_metas_normPat_resolve hF.namesKept hσ hF.defsIn hco hxn with hxp | hS
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hxp, List.contains_iff_mem.mpr hx⟩)
        · exact absurd hx (hoff.vars x hS)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hB.1 x ((hdom x hx).mpr hb)
      · have hxp := (List.mem_filter.mp hb).1
        by_cases hbound : (σ.lookup x).isSome = true
        · exact hB.1 x hbound
        · have hxu : x ∈ unboundIn xs σ := List.mem_filter.mpr ⟨hx, by simpa using hbound⟩
          refine hB.2.2 x hxu (mem_metas_normPat_resolve_of_argwise hF.namesKept
            (fun b hb v hv hvu => hoff.vars v (hσ b hb v hv) (List.mem_filter.mp hvu).1)
            (fun v hv => by simpa using (List.mem_filter.mp hv).2)
            (fun d hd hdu => hoff.defs d hd (List.mem_filter.mp hdu).1)
            (fun d hd v hv hvu => hoff.vars v (hF.defsIn d hd v hv) (List.mem_filter.mp hvu).1)
            ?_ hco hxu hxp)
          have hu := unboundIn_eq_of_dom hdom
          simp only [unboundIn] at hu
          rw [hu]
          exact hok

/-- **The matcher at an equation guard, in lockstep with the scope's run**: from bindings that
bind exactly the binders `B` and the slot binders `Sl` the run has bound, where the run reads the
guard and finds its new binders at argument-wise positions, every extension binds exactly the
binders and slot binders the run has bound after it. -/
theorem matchEqGuard_lockstep {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {S : TermMetaId → Prop} (hF : MatchFacts T defs S)
    (hA : modE = true → BindersOff xs defs S) {e : FormulaAtom Sig}
    (heK : e.toTrace.passes ShapeTest.kept = true) {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (hσK : σ.Passes ShapeTest.kept) (hσ : BindMetasIn S σ)
    {B B' : List TermMetaId} {Sl Sl' : List TimeMetaId} (hdom : DomIs xs σ B)
    (hslots : SlotsIs is ρ Sl)
    (harg : eqArgwise? (argwiseGate T) xs is B Sl e = some (true, B', Sl'))
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (hm : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, DomIs xs b.1 B' ∧ SlotsIs is b.2 Sl' ∧
      ∀ m, (σ.lookup m).isSome = true → (b.1.lookup m).isSome = true := by
  cases e with
  | mEq s t =>
      have hu : ∀ p : Sig.GTermPattern, (p.metas.any fun y => xs.contains y && !B.contains y) =
          (p.metas.any fun y => xs.contains y && (σ.lookup y).isNone) := fun p => by
        have := unfixedIn_eq_of_dom hdom p
        unfold unfixedIn at this
        exact this.symm
      simp only [FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at heK
      simp only [eqArgwise?, hu] at harg
      simp only [matchEqGuard] at hm
      split at hm
      · rename_i h₁
        cases hm
        rw [ite_eq_left h₁] at harg
        cases harg
        intro b hb
        rw [List.mem_singleton.mp hb]
        exact ⟨hdom, hslots, fun _ h => h⟩
      · rename_i h₁
        rw [ite_eq_right h₁] at harg
        split at hm
        · cases hm
        · rename_i h₂
          rw [ite_eq_right h₂] at harg
          cases hm
          -- the side the matcher binds, which the run reads
          have hfacts : ∃ pat fixed, (if (s.metas.any fun y => xs.contains y &&
                (σ.lookup y).isNone) = true then (s, t) else (t, s)) = (pat, fixed) ∧
              pat = (if (s.metas.any fun y => xs.contains y &&
                (σ.lookup y).isNone) = true then s else t) ∧
              pat.passes ShapeTest.kept = true := by
            by_cases hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true
            · exact ⟨s, t, by rw [ite_eq_left hs], by rw [ite_eq_left hs], heK.1⟩
            · exact ⟨t, s, by rw [ite_eq_right hs], by rw [ite_eq_right hs], heK.2⟩
          obtain ⟨pat, fixed, hpf, hpat, hpK⟩ := hfacts
          rw [← hpat] at harg
          simp only [Option.some.injEq, Prod.mk.injEq] at harg
          obtain ⟨hok, rfl, rfl⟩ := harg
          intro b hb
          obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.mp hb
          rw [hpf] at hσ₁
          dsimp only at hσ₁
          refine ⟨?_, hslots, ?_⟩ <;>
          · have key := side_lockstep (acs := acs.get) (capped := capped) hF hA hσK hσ hdom hpK hok
              (σ₁ := σ₁) (by
                rcases List.mem_append.mp hσ₁ with hσ₁ | hσ₁
                · simp only [List.mem_eraseDups, List.mem_append, Option.mem_toList] at hσ₁
                  exact .inl (hσ₁.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩))
                · split at hσ₁
                  · cases hσ₁
                  · rename_i hmod
                    exact .inr ⟨by simpa using hmod, _, _, _, (List.mem_filter.mp hσ₁).1⟩)
            first | exact key.1 | exact key.2
  | tEq i j =>
      simp only [eqArgwise?, ← fixed_eq_of_slots hslots] at harg
      simp only [matchEqGuard] at hm
      have hslot : ∀ j' k, SlotsIs is ((j', k) :: ρ) (j' :: Sl) := fun j' k i' hi' => by
        rw [List.any_cons, Bool.or_eq_true, hslots i' hi', List.mem_cons, beq_iff_eq]
        exact or_congr_left eq_comm
      split at hm
      · rename_i h₁
        rw [ite_eq_left h₁] at harg
        cases hm; cases harg
        intro b hb
        rw [List.mem_singleton.mp hb]
        exact ⟨hdom, hslots, fun _ h => h⟩
      · rename_i h₁
        rw [ite_eq_right h₁] at harg
        split at hm
        · rename_i h₂
          rw [ite_eq_left h₂] at harg
          cases hm; cases harg
          intro b hb
          rw [List.mem_singleton.mp hb]
          exact ⟨hdom, hslot _ _, fun _ h => h⟩
        · rename_i h₂
          rw [ite_eq_right h₂] at harg
          split at hm
          · rename_i h₃
            rw [ite_eq_left h₃] at harg
            cases hm; cases harg
            intro b hb
            rw [List.mem_singleton.mp hb]
            exact ⟨hdom, hslot _ _, fun _ h => h⟩
          · cases hm
  | action _ _ | tLt _ _ =>
      simp only [eqArgwise?, Option.some.injEq, Prod.mk.injEq] at harg
      obtain ⟨-, rfl, rfl⟩ := harg
      simp only [matchEqGuard, Option.some.injEq] at hm
      subst hm
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨hdom, hslots, fun _ h => h⟩

/-- **What the matcher's passes keep and bind, in lockstep with the scope's run**: from bindings
that bind exactly the binders `B` and the slot binders `Sl` the run has bound, where the run's pass
finds every binder it reads at argument-wise positions, every pass leaves the guards the run's pass
leaves, binds exactly the binders and slot binders the run has bound after it, keeps the bindings'
patterns in `S` and their shape, and binds every binder of every guard it reads. -/
theorem matchEqGuardsPass_lockstep {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {S : TermMetaId → Prop} (hF : MatchFacts T defs S)
    (hA : modE = true → BindersOff xs defs S) :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
      (B : List TermMetaId) (Sl : List TimeMetaId),
      (∀ e ∈ es, e.toTrace.passes ShapeTest.kept = true ∧
        ∀ m ∈ e.toTrace.termMetas, m ∈ xs ∨ S m) →
      σ.Passes ShapeTest.kept → BindMetasIn S σ → DomIs xs σ B → SlotsIs is ρ Sl →
      (eqsArgwisePass (argwiseGate T) xs is es B Sl).1 = true →
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ,
        r.1 = (eqsArgwisePass (argwiseGate T) xs is es B Sl).2.1 ∧
        DomIs xs r.2.1 (eqsArgwisePass (argwiseGate T) xs is es B Sl).2.2.1 ∧
        SlotsIs is r.2.2 (eqsArgwisePass (argwiseGate T) xs is es B Sl).2.2.2 ∧
        r.2.1.Passes ShapeTest.kept ∧ BindMetasIn S r.2.1 ∧
        (∀ m, (σ.lookup m).isSome = true → (r.2.1.lookup m).isSome = true) ∧
        ∀ e ∈ es, e ∈ r.1 ∨ ∀ y ∈ eqTermMetas e, y ∈ xs → (r.2.1.lookup y).isSome = true
  | [], σ, ρ, B, Sl, _, hσK, hσ, hdom, hslots, _, r, hr => by
      simp only [matchEqGuardsPass, List.mem_singleton] at hr
      subst hr
      exact ⟨rfl, hdom, hslots, hσK, hσ, fun _ h => h, nofun⟩
  | e :: es, σ, ρ, B, Sl, hes, hσK, hσ, hdom, hslots, hrun, r, hr => by
      have hes' : ∀ e ∈ es, e.toTrace.passes ShapeTest.kept = true ∧
          ∀ m ∈ e.toTrace.termMetas, m ∈ xs ∨ S m :=
        fun e' he' => hes e' (List.mem_cons_of_mem _ he')
      have hlock := matchEqGuard_isNone_eq (T := T) (acs := acs) (modE := modE) (defs := defs)
        (n := n) (capped := capped) (arg := argwiseGate T) hdom hslots e
      cases hw : eqArgwise? (argwiseGate T) xs is B Sl e with
      | none =>
          have hm : matchEqGuard T acs modE defs n xs is capped σ ρ e = none := by
            rw [hw] at hlock; simpa using hlock
          simp only [eqsArgwisePass, hw] at hrun ⊢
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            matchEqGuardsPass_lockstep hF hA es σ ρ B Sl hes' hσK hσ hdom hslots hrun r' hr'
          refine ⟨by rw [h1], h2, h3, h4, h5, h6, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact .inl List.mem_cons_self
          · exact (h7 e' he').imp_left (List.mem_cons_of_mem _)
      | some w =>
          obtain ⟨ok, B', Sl'⟩ := w
          simp only [eqsArgwisePass, hw, Bool.and_eq_true] at hrun ⊢
          obtain ⟨rfl, hrun⟩ := hrun
          cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
          | none => rw [hw, hm] at hlock; simp at hlock
          | some bs =>
              simp only [matchEqGuardsPass, hm] at hr
              obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
              have he := hes e List.mem_cons_self
              obtain ⟨hbd, hbs, hbm⟩ :=
                matchEqGuard_lockstep hF hA he.1 hσK hσ hdom hslots hw hm b hb
              have hbK := SearchNames.matchEqGuard_kept hF.shapeLaw hF.defsKept he.1 hσK hm b hb
              have hbS :=
                matchEqGuard_metas hF.namesKept hF.defsKept hF.defsIn he.1 he.2 hσK hσ hm b hb
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
                matchEqGuardsPass_lockstep hF hA es b.1 b.2 B' Sl' hes' hbK hbS hbd hbs hrun r hr
              refine ⟨h1, h2, h3, h4, h5, fun m hm => h6 m (hbm m hm), fun e' he' => ?_⟩
              rcases List.mem_cons.mp he' with rfl | he'
              · refine .inr fun y hy hyx => h6 y ((hbd y hyx).mpr ?_)
                exact (eqWithin_of_eqArgwise hw).terms y hy hyx
              · exact h7 e' he'

/-- **The matcher's passes to a fixpoint bind every binder of every equation guard**, in lockstep
with the scope's passes (`eqsArgwise`), from bindings that bind exactly the binders and slot
binders the run has bound; and they keep the bindings' patterns in `S` and their shape. -/
theorem matchEqGuardsFrom_lockstep {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {S : TermMetaId → Prop} (hF : MatchFacts T defs S)
    (hA : modE = true → BindersOff xs defs S) :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (B : List TermMetaId) (Sl : List TimeMetaId),
      (∀ e ∈ es, e.toTrace.passes ShapeTest.kept = true ∧
        ∀ m ∈ e.toTrace.termMetas, m ∈ xs ∨ S m) →
      σ.Passes ShapeTest.kept → BindMetasIn S σ → DomIs xs σ B → SlotsIs is ρ Sl →
      eqsArgwise (argwiseGate T) xs is fuel es B Sl = true →
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ,
        (∀ m, (σ.lookup m).isSome = true → (r.1.lookup m).isSome = true) ∧
        ∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∈ xs → (r.1.lookup y).isSome = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, r, hr => by simp [matchEqGuardsFrom] at hr
  | fuel + 1, es, σ, ρ, B, Sl, hes, hσK, hσ, hdom, hslots, hrun, r, hr => by
      simp only [matchEqGuardsFrom] at hr
      simp only [eqsArgwise, Bool.and_eq_true] at hrun
      obtain ⟨hpass, hrest⟩ := hrun
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        matchEqGuardsPass_lockstep hF hA es σ ρ B Sl hes hσK hσ hdom hslots hpass p hp
      split at hr
      · rename_i hnil
        rw [List.mem_singleton.mp hr]
        refine ⟨h6, fun e he y hy hyx => ?_⟩
        rcases h7 e he with h | h
        · rw [List.isEmpty_iff.mp hnil] at h; cases h
        · exact h y hy hyx
      · rename_i hnil
        split at hr
        · rename_i hlt
          have hsub := matchEqGuardsPass_sublist hp
          have hrest' : eqsArgwise (argwiseGate T) xs is fuel p.1
              (eqsArgwisePass (argwiseGate T) xs is es B Sl).2.2.1
              (eqsArgwisePass (argwiseGate T) xs is es B Sl).2.2.2 = true := by
            rw [h1] at hnil hlt
            simp only [hnil, hlt, Bool.false_or, Bool.not_true, decide_true] at hrest
            rw [h1]
            exact hrest
          obtain ⟨k1, k2⟩ := matchEqGuardsFrom_lockstep hF hA fuel p.1 p.2.1 p.2.2 _ _
            (fun e he => hes e (hsub.subset he)) h4 h5 h2 h3 hrest' r hr
          refine ⟨fun m hm => k1 m (h6 m hm), fun e he y hy hyx => ?_⟩
          rcases h7 e he with h | h
          · exact k2 e h y hy hyx
          · exact k1 y (h y hy hyx)
        · cases hr

/-! ## The action guards, in lockstep with the scope's run -/

/-- The arguments of an action's normal form are the normal forms of its arguments. -/
theorem actionArgs_normActPat (T : GTheory Sig) :
    ∀ A : GActionPattern Sig, actionArgs (normActPat T A) = (actionArgs A).map (normPat T)
  | .Fresh _ | .K _ | .KU _ | .ProtoAction _ _ => rfl

/-- The terms of an action are its arguments. -/
theorem termArgs_eq_actionArgs : ∀ A : GActionPattern Sig, A.termArgs = actionArgs A
  | .Fresh _ | .K _ | .KU _ | .ProtoAction _ _ => rfl

/-- The arguments of an action that passes a test pass it. -/
theorem actionArgs_passes {P : ShapeTest Sig} :
    ∀ {A : GActionPattern Sig}, A.passes P = true → ∀ t ∈ actionArgs A, t.passes P = true
  | .Fresh _, h, t, ht | .K _, h, t, ht | .KU _, h, t, ht => by
      simp only [actionArgs, List.mem_singleton] at ht; subst ht; simpa using h
  | .ProtoAction _ _, h, t, ht => by
      simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 t ht

/-- **The variables of a guard's normal form after the bindings and the definitions**, argument
by argument. -/
theorem mem_metas_normActPat_iff {T : GTheory Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {σ : Bindings Sig} {G : GActionPattern Sig} {m : TermMetaId} :
    m ∈ (normActPat T (resolveAct defs n (G.subst σ.toSubst))).metas ↔
      ∃ t ∈ actionArgs G, m ∈ (normPat T (resolveN defs n (t.subst σ.toSubst))).metas := by
  rw [GActionPattern.metas_eq_actionArgs, actionArgs_normActPat, actionArgs_resolveAct,
    actionArgs_subst]
  simp [List.mem_flatMap]

/-- **One action guard, read in lockstep with the scope's run**: from bindings that bind exactly
the binders `B`, a syntactic match of the guard, or, where the carrier is matched modulo the
theory, a match of its normal form, binds exactly `B` and the binders of the guard, where those
still unbound sit at argument-wise positions of its terms. -/
theorem act_lockstep {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {capped : Bool} {S : TermMetaId → Prop} (hF : MatchFacts T defs S) {σ : Bindings Sig}
    (hσK : σ.Passes ShapeTest.kept) (hσ : BindMetasIn S σ) {B : List TermMetaId}
    (hdom : DomIs xs σ B) {G : GActionPattern Sig} (hGK : G.passes ShapeTest.kept = true)
    (hok : G.termArgs.all (varsArgwise (argwiseGate T) (xs.filter fun x => !B.contains x)) = true)
    {σ₁ : Bindings Sig}
    (h : (∃ A, matchActionPat G A σ = some σ₁) ∨
      (BindersOff xs defs S ∧ ∃ An, σ₁ ∈ matchActModE T acs defs n xs G An σ capped)) :
    DomIs xs σ₁ (B ++ G.metas.filter xs.contains) := by
  rcases h with ⟨A, hA⟩ | ⟨hoff, An, hAn⟩
  · intro x hx
    rw [matchActionPat_isSome_iff hA x, hdom x hx, List.mem_append, List.mem_filter]
    simp [hx]
  · have hB := matchActModE_bindsOver σ₁ hAn
    have hco : ∀ t ∈ actionArgs G, (resolveN defs n (t.subst σ.toSubst)).constructorOnly = true :=
      fun t ht => by
        have := hF.defsKept.resolveN n _
          (GTermPattern.passes_subst hσK.toSubst _ (actionArgs_passes hGK t ht))
        rw [GTermPattern.passes_kept, Bool.and_eq_true] at this
        exact this.1
    rw [termArgs_eq_actionArgs, List.all_eq_true] at hok
    intro x hx
    constructor
    · intro hb
      rcases hB.2.1 x hb with hb | ⟨-, hxn⟩
      · exact List.mem_append_left _ ((hdom x hx).mp hb)
      · obtain ⟨t, ht, hxt⟩ := mem_metas_normActPat_iff.mp hxn
        rcases mem_metas_normPat_resolve hF.namesKept hσ hF.defsIn (hco t ht) hxt with hxp | hS
        · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, List.contains_iff_mem.mpr hx⟩)
          rw [GActionPattern.metas_eq_actionArgs]
          exact List.mem_flatMap.mpr ⟨t, ht, hxp⟩
        · exact absurd hx (hoff.vars x hS)
    · intro hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hB.1 x ((hdom x hx).mpr hb)
      · have hxp := (List.mem_filter.mp hb).1
        rw [GActionPattern.metas_eq_actionArgs] at hxp
        obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hxp
        by_cases hbound : (σ.lookup x).isSome = true
        · exact hB.1 x hbound
        · have hxu : x ∈ unboundIn xs σ := List.mem_filter.mpr ⟨hx, by simpa using hbound⟩
          refine hB.2.2 x hxu (mem_metas_normActPat_iff.mpr ⟨t, ht, ?_⟩)
          refine mem_metas_normPat_resolve_of_argwise hF.namesKept
            (fun b hb v hv hvu => hoff.vars v (hσ b hb v hv) (List.mem_filter.mp hvu).1)
            (fun v hv => by simpa using (List.mem_filter.mp hv).2)
            (fun d hd hdu => hoff.defs d hd (List.mem_filter.mp hdu).1)
            (fun d hd v hv hvu => hoff.vars v (hF.defsIn d hd v hv) (List.mem_filter.mp hvu).1)
            ?_ (hco t ht) hxu hxt
          have hu := unboundIn_eq_of_dom hdom
          simp only [unboundIn] at hu
          rw [hu]
          exact hok t ht

/-- The binders the scope's run of the action guards has bound after them: those it had, and the
binders of the guards. -/
theorem mem_actsArgwise_snd {arg : Sig.FunSym → Bool} {xs : List TermMetaId} :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (B : List TermMetaId) (x : TermMetaId),
      x ∈ (actsArgwise arg xs gs B).2 ↔ x ∈ B ∨ ∃ G ∈ gs, x ∈ G.1.metas ∧ x ∈ xs
  | [], B, x => by simp [actsArgwise]
  | (G, i) :: gs, B, x => by
      simp only [actsArgwise]
      rw [mem_actsArgwise_snd gs]
      simp only [List.mem_append, List.mem_filter, List.contains_iff_mem, List.mem_cons,
        or_and_right, exists_or, exists_eq_left]
      tauto

/-- **The matching of the action guards, in lockstep with the scope's run**: from bindings that
bind exactly the binders `B` the run has bound, where the run finds every binder at argument-wise
positions of the guard that binds it, a match binds exactly the binders the run has bound after
the guards, keeps the bindings' patterns in `S` and their shape, and binds the slots of the
guards. -/
theorem findGuardMatch_lockstep {α : Type} {T : GTheory Sig} {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {capped : Bool} {S : TermMetaId → Prop} (hF : MatchFacts T defs S)
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α} {a : α}
    (hobs : ∀ o ∈ obs, ActMetasIn S o.1 ∧ o.1.passes ShapeTest.kept = true ∧
      ∀ An ∈ o.2.2, ActMetasIn S An.get ∧ An.get.passes ShapeTest.kept = true ∧
        BindersOff xs defs S) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (B : List TermMetaId),
      (∀ G ∈ gs, G.1.passes ShapeTest.kept = true) → σ.Passes ShapeTest.kept →
      BindMetasIn S σ → DomIs xs σ B → (actsArgwise (argwiseGate T) xs gs B).1 = true →
      findGuardMatch obs (fun G An σ => matchActModE T acs defs n xs G An σ capped) same p gs σ ρ =
        some a →
      ∃ σ' ρ', p σ' ρ' = some a ∧ σ'.Passes ShapeTest.kept ∧ BindMetasIn S σ' ∧
        DomIs xs σ' (actsArgwise (argwiseGate T) xs gs B).2 ∧
        ∀ i, ρ'.any (·.1 == i) = true ↔ ρ.any (·.1 == i) = true ∨ i ∈ gs.map (·.2)
  | [], σ, ρ, B, _, hσK, hσ, hdom, _, h =>
      ⟨σ, ρ, by simpa [findGuardMatch] using h, hσK, hσ, hdom, by simp⟩
  | (G, i) :: gs, σ, ρ, B, hgs, hσK, hσ, hdom, hrun, h => by
      have hG : G.passes ShapeTest.kept = true := hgs _ List.mem_cons_self
      have hgs' : ∀ G ∈ gs, G.1.passes ShapeTest.kept = true :=
        fun G hG => hgs G (List.mem_cons_of_mem _ hG)
      simp only [actsArgwise, Bool.and_eq_true] at hrun
      obtain ⟨hok, hrun⟩ := hrun
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hAS, hAK, hAn⟩ := hobs _ hmem
      dsimp only at hAS hAK hAn h
      -- the slots after the guard
      have hρ₁ : ∀ i', (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ).any (·.1 == i') = true ↔
          ρ.any (·.1 == i') = true ∨ i' = i := by
        intro i'
        split
        · rename_i hi
          constructor
          · exact .inl
          · rintro (h | rfl)
            · exact h
            · exact hi
        · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq]
          constructor
          · rintro (rfl | h)
            · exact .inr rfl
            · exact .inl h
          · rintro (h | rfl)
            · exact .inr h
            · exact .inl rfl
      have finish : ∀ σ₁, σ₁.Passes ShapeTest.kept → BindMetasIn S σ₁ →
          DomIs xs σ₁ (B ++ G.metas.filter xs.contains) →
          findGuardMatch obs (fun G An σ => matchActModE T acs defs n xs G An σ capped) same p gs
            σ₁ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) = some a →
          ∃ σ' ρ', p σ' ρ' = some a ∧ σ'.Passes ShapeTest.kept ∧ BindMetasIn S σ' ∧
            DomIs xs σ' (actsArgwise (argwiseGate T) xs ((G, i) :: gs) B).2 ∧
            ∀ i', ρ'.any (·.1 == i') = true ↔ ρ.any (·.1 == i') = true ∨
              i' ∈ ((G, i) :: gs).map (·.2) := by
        intro σ₁ hK₁ hS₁ hdom₁ h₁
        obtain ⟨σ', ρ', hp, hK', hS', hdom', hρ'⟩ :=
          findGuardMatch_lockstep hF hobs gs σ₁ _ _ hgs' hK₁ hS₁ hdom₁ hrun h₁
        refine ⟨σ', ρ', hp, hK', hS', hdom', fun i' => ?_⟩
        rw [hρ', hρ₁, List.map_cons, List.mem_cons]
        tauto
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ₁, hσ₁, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact finish σ₁ (matchActionPat_passes hσ₁ hAK hσK) (matchActionPat_metas hσ₁ hAS hσ)
            (act_lockstep (acs := acs) (n := n) (capped := capped) hF hσK hσ hdom hG hok
              (.inl ⟨A, hσ₁⟩)) hσ'
        · obtain ⟨An', rfl, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ₁, hσ₁, h⟩ := List.exists_of_findSome?_eq_some h
          obtain ⟨hAnS, hAnK, hoff⟩ := hAn An' rfl
          have hσ₁' := (List.mem_filter.mp hσ₁).1
          exact finish σ₁ (matchActModE_kept hF.shapeLaw hF.defsKept hG hAnK hσK σ₁ hσ₁')
            (matchActModE_metas hAnS hσ σ₁ hσ₁')
            (act_lockstep hF hσK hσ hdom hG hok (.inr ⟨hoff, _, hσ₁'⟩)) h

/-! ## The instance -/

/-- **The instance the saturation proposes binds every binder of its universal**, over a carrier
whose normal forms invent no name and that has the shape law, on a context that passes the scope's
tests, from a supply that bounds it, where every guarded universal of the context binds its binders
at argument-wise positions (`GuardsArgwiseIn`).  The universal is matched with its binders renamed
apart from the context's variables where the carrier is not structural (`Guarded.toMatch`), which
the scope's run reads as it reads the universal (`argwiseB_apart`).  The guards' free variables are
bound to their values under the definitions, which bind no binder; the action guards are matched
in lockstep with the run (`findGuardMatch_lockstep`), and the equation guards in passes in lockstep
with the run's passes (`matchEqGuardsFrom_lockstep`), so every binder of every guard is bound.
Every binder is in a guard (`GuardedBinds.binders`), and the bindings renamed back bind the
universal's binders (`lookup_bindingsBack`). -/
theorem namesMetas_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (hb : next.Bounds ctx)
    (hA : GuardsArgwiseIn registry.theory ctx) (S' : TermMetaId → Bool)
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.namesMetas S' = true := by
  have hrc : Passes ShapeTest.kept (readCtx ctx) := hd.expand.kept
  have hdefs := ctxDefs_passes registry.theory hrc
  have hdefsM : ∀ d ∈ ctxDefs registry.theory (readCtx ctx), MetasIn (CtxFree ctx) d.2 :=
    fun d hd m hm => CtxFree.of_expand (metasIn_ctxDefs _ _ d hd m hm)
  have hF : MatchFacts registry.theory (ctxDefs registry.theory (readCtx ctx)) (CtxFree ctx) :=
    ⟨hK, hlaw, hdefs, hdefsM⟩
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨φ, g⟩, hcl, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨φ', hφ', hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
  obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hφmem := SearchNames.formula_mem_of_mem_formulaList hφ'
  have hφ : φ'.passes ShapeTest.kept = true := hrc _ hφmem
  have hφfree : ∀ m ∈ φ'.freeTermMetas, CtxFree ctx m :=
    fun m hm => CtxFree.of_expand ⟨_, hφmem, hm⟩
  generalize hk : apartBase next φ' = k at h
  have hkφ : ∀ m ∈ φ'.termMetas, m.val < k := fun m hm => by
    rw [← hk]
    exact Nat.lt_of_lt_of_le (metaCeil_gt hm) (Nat.le_max_right _ _)
  have hnk : next.term ≤ k := by rw [← hk]; exact Nat.le_max_left _ _
  have hbelow := below_of_guardedOf hg' hkφ
  have hfreeM := toMatch_metas_free hg' (!registry.theory.constructorStructural) hkφ
  obtain ⟨hguards, heqs⟩ := SearchNames.toMatch_passes (SearchNames.guardedOf_passes hg' hφ)
    (!registry.theory.constructorStructural) k
  -- the universal as the saturation matches it
  have hga : ∀ b, registry.theory.constructorStructural = b →
      g'.toMatch (!registry.theory.constructorStructural) k = if b then g' else g'.apart k := by
    rintro b rfl
    cases registry.theory.constructorStructural <;> rfl
  have hgb : GuardedBinds (g'.toMatch (!registry.theory.constructorStructural) k) := by
    rw [hga _ rfl]
    split
    · exact GuardedBinds.of_guardedOf hg'
    · exact GuardedBinds.apart hg' hbelow
  have hargw : (g'.toMatch (!registry.theory.constructorStructural) k).argwiseB
      (argwiseGate registry.theory) = true := by
    have h0 := argwiseB_of_guardsArgwiseIn hA hφmem hg'
    rw [hga _ rfl]
    split
    · exact h0
    · rw [argwiseB_apart hbelow]; exact h0
  have hoff : (!registry.theory.constructorStructural) = true →
      BindersOff (g'.toMatch (!registry.theory.constructorStructural) k).xs
        (ctxDefs registry.theory (readCtx ctx)) (CtxFree ctx) := by
    intro hm
    have hga' : g'.toMatch (!registry.theory.constructorStructural) k = g'.apart k := by
      rw [hga _ rfl]; simp only [Bool.not_eq_true'] at hm; simp [hm]
    rw [hga']
    refine ⟨fun d hd hdx => ?_, fun m hm' hmx => ?_⟩
    · have h1 := le_of_mem_apart_xs hdx
      have h2 : d.1.val < ctxTermCeil ctx := metaCeil_gt (ctxDefs_key_mem _ ctx d hd)
      have := hb.1
      omega
    · have h1 := le_of_mem_apart_xs hmx
      have h2 := CtxFree.lt_of_bounds hb hm'
      omega
  generalize hgaD : g'.toMatch (!registry.theory.constructorStructural) k = ga at h hfreeM
  rw [hgaD] at hguards heqs hgb hargw hoff
  simp only [Guarded.argwiseB, Bool.and_eq_true] at hargw
  obtain ⟨hacts, heqsA⟩ := hargw
  dsimp only at h
  -- the bindings of the guards' free variables, to their values under the definitions
  have hσ₀K : Bindings.Passes ShapeTest.kept
      ((((ga.guards.flatMap (fun (G, _) => G.metas) ++ ga.eqs.flatMap (·.toTrace.termMetas)).filter
        fun y => !ga.xs.contains y).eraseDups).map fun y =>
          (y, resolveN (ctxDefs registry.theory (readCtx ctx))
            ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar y))) := by
    intro b hb
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
    exact hdefs.resolveN _ _ rfl
  have hσ₀S : BindMetasIn (CtxFree ctx)
      ((((ga.guards.flatMap (fun (G, _) => G.metas) ++ ga.eqs.flatMap (·.toTrace.termMetas)).filter
        fun y => !ga.xs.contains y).eraseDups).map fun y =>
          (y, resolveN (ctxDefs registry.theory (readCtx ctx))
            ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar y))) := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have hy' := List.mem_filter.mp (List.mem_eraseDups.mp hy)
    have hyx : y ∉ ga.xs := by simpa using hy'.2
    have hyF := (hfreeM y hy'.1).resolve_left hyx
    exact MetasIn.resolveN hdefsM _ (fun m hm => by
      simp only [GTermPattern.metas, List.mem_singleton] at hm
      exact hm ▸ hφfree y hyF)
  have hσ₀D : DomIs ga.xs
      ((((ga.guards.flatMap (fun (G, _) => G.metas) ++ ga.eqs.flatMap (·.toTrace.termMetas)).filter
        fun y => !ga.xs.contains y).eraseDups).map fun y =>
          (y, resolveN (ctxDefs registry.theory (readCtx ctx))
            ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar y))) [] := by
    intro x hx
    simp only [List.not_mem_nil, iff_false, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]
    cases hl : Bindings.lookup ((((ga.guards.flatMap (fun (G, _) => G.metas) ++
        ga.eqs.flatMap (·.toTrace.termMetas)).filter fun y => !ga.xs.contains y).eraseDups).map
        fun y => (y, resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar y))) x with
    | none => rfl
    | some q =>
        obtain ⟨y, hy, hyb⟩ := List.mem_map.mp (Bindings.mem_of_lookup hl)
        simp only [Prod.mk.injEq] at hyb
        have := (List.mem_filter.mp (List.mem_eraseDups.mp hy)).2
        rw [hyb.1] at this
        exact absurd hx (by simpa using this)
  -- the action guards
  obtain ⟨σ', ρ', hp, hσ'K, hσ'S, hdom', hρ'⟩ := findGuardMatch_lockstep hF (fun o ho => by
      obtain ⟨⟨A₀, s, e⟩, ho', rfl⟩ := List.mem_map.mp ho
      have hA₀M : ActMetasIn (CtxFree ctx) A₀ :=
        reuseObs_metas (rc := readCtx ctx) (o := (A₀, s, e))
          (fun A s hA m hm => CtxFree.of_expand (CtxFree.of_expand
            (actMetasIn_of_observed hA m hm))) hdefsM (List.mem_filter.mp ho').1
      have hA₀K : A₀.passes ShapeTest.kept = true :=
        SearchNames.reuseObs_passes (rc := readCtx ctx) (o := (A₀, s, e)) hrc.expand hdefs
          (List.mem_filter.mp ho').1
      refine ⟨hA₀M, hA₀K, fun An hAn => ?_⟩
      dsimp only at hAn
      split at hAn
      · rename_i hme
        rw [Option.mem_def, Option.some.injEq] at hAn
        subst hAn
        have hRK := resolveAct_passes hdefs ((ctxDefs registry.theory (readCtx ctx)).length + 1)
          hA₀K
        refine ⟨ActMetasIn.normActPat hK ?_ (hA₀M.resolveAct hdefsM _),
          normActPat_kept hlaw hRK, hoff (Bool.and_eq_true _ _ ▸ hme).1⟩
        rw [GActionPattern.passes_inf] at hRK
        exact (Bool.and_eq_true _ _ ▸ hRK).1
      · cases hAn)
    _ _ [] [] hguards hσ₀K hσ₀S hσ₀D hacts h
  obtain ⟨⟨σ'', ρ''⟩, hm, hr⟩ := List.exists_of_findSome?_eq_some hp
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at hr
  obtain ⟨-, -, -, -, hr⟩ := hr
  cases hr
  -- the equation guards
  obtain ⟨-, hall⟩ := matchEqGuardsFrom_lockstep hF hoff _ ga.eqs σ' ρ' _ (ga.guards.map (·.2))
    (fun a ha => ⟨heqs a ha,
      fun m hm => (hfreeM m (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩))).imp id
        (hφfree m)⟩)
    hσ'K hσ'S hdom' (fun i _ => by simpa using hρ' i) heqsA (σ'', ρ'') hm
  have hmono : ∀ m, (σ'.lookup m).isSome = true → (σ''.lookup m).isSome = true :=
    (matchEqGuardsFrom_lockstep hF hoff _ ga.eqs σ' ρ' _ (ga.guards.map (·.2))
      (fun a ha => ⟨heqs a ha,
        fun m hm => (hfreeM m (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩))).imp id
          (hφfree m)⟩)
      hσ'K hσ'S hdom' (fun i _ => by simpa using hρ' i) heqsA (σ'', ρ'') hm).1
  -- every binder of the matched universal is bound
  have hbound : ∀ x ∈ ga.xs, (σ''.lookup x).isSome = true := by
    intro x hx
    rcases hgb.binders x hx with hxg | hxe
    · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp hxg
      exact hmono x ((hdom' x hx).mpr ((mem_actsArgwise_snd _ _ x).mpr (.inr ⟨q, hq, hxq, hx⟩)))
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp hxe
      exact hall e he x hxe hx
  -- the bindings renamed back bind the universal's binders
  simp only [Reduction.namesMetas, List.all_eq_true]
  intro x hx
  rw [← (guardedOf_spec hg').1] at hx
  subst hgaD
  rw [hga _ rfl] at hbound ⊢
  cases hs : registry.theory.constructorStructural
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hbound ⊢
    have hxk : (⟨x.val + k⟩ : TermMetaId) ∈ (g'.apart k).xs := by
      simp only [Guarded.apart, List.mem_map]
      exact ⟨x, hx, rfl⟩
    rw [lookup_bindingsBack (fun y hy => le_of_mem_apart_xs hy) hxk]
    exact hbound _ hxk
  · simp only [hs, ↓reduceIte, Bool.not_true] at hbound ⊢
    show (Bindings.lookup (σ''.filter fun b => g'.xs.contains b.1) x).isSome = true
    rw [lookup_filter_of_mem hx]
    exact hbound x hx

/-- **The saturation's instances bind every binder** at every leaf the search reaches, over a
carrier whose normal forms invent no name and that has the shape law, where every leaf the search
reaches passes the scope's tests and binds the binders of its universals at argument-wise
positions (`namesMetas_of_saturationMove?`, from the leaf's supply, which bounds it,
`SearchReachable.bounds`). -/
theorem saturationBinds_of {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hscope : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      Passes ShapeTest.scope l.ctx)
    (hargw : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      GuardsArgwiseIn registry.theory l.ctx) :
    SaturationBinds registry D ctx₀ :=
  fun hl hs => namesMetas_of_saturationMove? hK hlaw (hscope hl) hl.bounds (hargw hl) _ hs

/-- **Every recorded split holds at every leaf the search reaches**, over a carrier whose normal
forms invent no name and that has the shape law, where every leaf the search reaches passes the
scope's tests and binds the binders of its universals at argument-wise positions, and the data's
graph sources bring in no name below the supply that the using context lacks (`GraphCasesFrom`):
the saturation's instances bind every binder (`saturationBinds_of`). -/
theorem SearchReachable.splitsHeld_of_argwise {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    (hs : SearchNamesUnprimed registry D ctx₀) (hg : GraphCasesFrom registry D)
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hscope : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      Passes ShapeTest.scope l.ctx)
    (hargw : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      GuardsArgwiseIn registry.theory l.ctx)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit :=
  hl.splitsHeld_of_binds ht hs hg hK hlaw (saturationBinds_of hK hlaw hscope hargw) hscope

end Tamalean.Core.Refutation.Search
