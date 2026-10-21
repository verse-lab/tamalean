import Tamalean.Core.Search.UniversalsHold
import Tamalean.Core.Search.Invariant.NamesOnly
import Tamalean.Core.Search.Invariant.GuardSim
import Tamalean.Core.Search.Resolution

/-!
# The saturation reads a match at the values of a universal's guards

A guarded universal of a solved leaf holds on the built trace where the saturation reads a match
at every value of its binders at which its guards hold (`MatchRead`, `UniversalsHold.lean`).  A
match the saturation reads is a run of a syntactic matcher: each action guard against an
observation of the leaf, after its definitions (`findGuardMatch`, `matchActionPat`), then the
equation guards, in passes until it has read each of them (`matchEqGuards`).  This file proves
that the matcher finds the match at the binders' values, where the leaf observes each action
guard's action at a slot of the guard's time point (`matchRead_of_guardsLeft`).  What is left of
`MatchRead` is then stated by `GuardsLeft`.

* **Values to patterns.**  The construction's names for the variables a leaf leaves open are
  faithful (`OpenNamesFaithful`): two variables get two names, none of which a pattern of the leaf
  or of the rules writes.  So two patterns that write names only as concrete terms, within the
  construction's base and names, are one where the names give them one value
  (`eq_of_eval_openNames`).  A pattern that writes a compound term as one concrete term,
  `.concrete (h('a'))` for `h(.concrete 'a')`, would have the value of another pattern; no leaf the
  search reaches writes one (`Search.Reached.namesOnly`).
* **The matcher at a value.**  A pattern whose value under the guards' valuation is the value of a
  pattern the matcher may bind (`Bindable`) matches it syntactically, from bindings whose patterns
  have their variables' values (`BindsAt`), and binds each of its variables to a part of it with
  the variable's value (`matchTermPat_of_eval`): a variable already bound is bound to the one
  pattern with that value.
* **The action guards.**  An observation of the leaf, after its definitions, has the value of the
  guard's action at the binders' values (`GuardsObservedAt`), so the run of the guards' matcher
  through these observations exists (`realRun_of_observed`), from the guards' free variables bound
  to what the definitions resolve them to (`guardFree`).
* **The equation guards.**  At an equation guard one side of which has its binders bound, the
  matcher matches the other side against the bound side's value, or binds a slot to the bound
  slot's (`mem_matchEqGuard_of_eval`); it leaves a guard both of whose sides have a binder still
  unbound to a later pass.  A pass that reads none of the guards left finds each of them waiting
  on the binders bound so far (`matchEqGuardsPass_waits`).  `Search.guardedOf` reads a universal
  as guarded only where its equation guards bind its binders from its action guards' binders, in
  some order (`eqsBind_of_guardedOf`).  Guards that bind their binders so cannot all wait on the
  binders bound so far, so the passes read every guard (`mem_matchEqGuards_of_bind`).  Every
  binder of a guarded universal is in an action guard or an equation guard
  (`binders_of_guardedOf`), so the match binds them all (`mem_matchEqGuards_of_guardedOf`).

The order of the equation guards does not matter: in `∀x y z #i. ¬B(x) @ #i ∨ y ≠ z ∨ y ≠ x ∨
z ≠ x ∨ …`, the first pass leaves `y = z`, whose sides have binders that no guard before it binds,
and binds `y` and `z` by the next two guards; the second pass reads `y = z`
(`SolvedGuardOrder` in `Tamalean/Test/Search/SolvedFormulas.lean`).
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The construction's names tell patterns apart -/

section Names

variable {registry : GRuleRegistry Sig} {ctx : Ctx Sig}

/-- **The construction's name of a variable is no name a pattern within its base and the names
used writes**: it is a primed public name, which no pattern of the leaf or of the rules writes, or a
fresh name from the base up, above every fresh name they write. -/
theorem openNames_ne_of_within (hfaith : OpenNamesFaithful registry ctx) {t : Sig.GTerm}
    (hw : PatWithin (openBase registry ctx) (usedNames registry ctx) t.toPattern)
    (m : TermMetaId) : openNames registry ctx m ≠ t := by
  intro h
  rcases openNames_cases registry ctx m with ⟨c, hc⟩ | hc
  · rw [hc] at h
    subst h
    exact hfaith.2 m c hc (hw.2 c (by simp [patConsts]))
  · rw [hc] at h
    subst h
    have := hw.1
    simp only [GTerm.toPattern_fresh, GTermPattern.freshCeil] at this
    omega

/-- The construction's name of a variable is no application. -/
theorem openNames_ne_func (m : TermMetaId) (f : Sig.FunSym) (args : List Sig.GTerm) :
    openNames registry ctx m ≠ .func f args := by
  intro h
  rcases openNames_cases registry ctx m with ⟨c, hc⟩ | hc <;> rw [hc] at h <;> cases h

/-- **Two patterns that write names only, within the construction's base and the names used, are
one where the construction's names give them one value**, those names being faithful: a
variable's name is no other variable's (`OpenNamesFaithful`), and no name a pattern writes
(`openNames_ne_of_within`); a name is no application; and two applications are of one symbol,
with arguments of one value each. -/
theorem eq_of_eval_openNames (hfaith : OpenNamesFaithful registry ctx) :
    ∀ p q : Sig.GTermPattern, p.namesOnly = true → q.namesOnly = true →
      PatWithin (openBase registry ctx) (usedNames registry ctx) p →
      PatWithin (openBase registry ctx) (usedNames registry ctx) q →
      p.eval (openNames registry ctx) = q.eval (openNames registry ctx) → p = q := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro q _ _ _ hqw h
      cases q with
      | metaVar m' => rw [hfaith.1 m m' h]
      | fresh n => exact absurd h (openNames_ne_of_within hfaith (t := .fresh n) hqw m)
      | const c => exact absurd h (openNames_ne_of_within hfaith (t := .const c) hqw m)
      | func g bs =>
          simp only [GTermPattern.eval_metaVar, GTermPattern.eval_func] at h
          exact absurd h (openNames_ne_func m g _)
  | fresh n =>
      intro q _ _ hpw _ h
      cases q with
      | metaVar m' =>
          exact absurd h.symm (openNames_ne_of_within hfaith (t := .fresh n) hpw m')
      | fresh n' => simp only [GTermPattern.eval_fresh, GTerm.fresh.injEq] at h; rw [h]
      | const _ | func _ _ => simp at h
  | const c =>
      intro q _ _ hpw _ h
      cases q with
      | metaVar m' =>
          exact absurd h.symm (openNames_ne_of_within hfaith (t := .const c) hpw m')
      | const c' => simp only [GTermPattern.eval_const, GTerm.const.injEq] at h; rw [h]
      | fresh _ | func _ _ => simp at h
  | func f args ih =>
      intro q hp hq hpw hqw h
      cases q with
      | metaVar m' =>
          simp only [GTermPattern.eval_metaVar, GTermPattern.eval_func] at h
          exact absurd h.symm (openNames_ne_func m' f _)
      | fresh _ | const _ => simp at h
      | func g bs =>
          simp only [GTermPattern.eval_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          have hpa := GTermPattern.args_namesOnly hp
          have hqa := GTermPattern.args_namesOnly hq
          have hpw' := (patWithin_func f args).mp hpw
          have hqw' := (patWithin_func f bs).mp hqw
          congr 1
          -- the arguments, pairwise
          have key : ∀ xs ys : List Sig.GTermPattern, (∀ x ∈ xs, x ∈ args) → (∀ y ∈ ys, y ∈ bs) →
              xs.map (·.eval (openNames registry ctx)) = ys.map (·.eval (openNames registry ctx)) →
              xs = ys := by
            intro xs
            induction xs with
            | nil =>
                intro ys _ _ hm
                cases ys with
                | nil => rfl
                | cons _ _ => simp at hm
            | cons x xs ihx =>
                intro ys hxs hys hm
                cases ys with
                | nil => simp at hm
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at hm
                    have hx := hxs x List.mem_cons_self
                    have hy := hys y List.mem_cons_self
                    rw [ih x hx y (hpa x hx) (hqa y hy) (hpw' x hx) (hqw' y hy) hm.1,
                      ihx ys (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
                        (fun b hb => hys b (List.mem_cons_of_mem _ hb)) hm.2]
          exact key args bs (fun _ h => h) (fun _ h => h) hmap

end Names

/-! ## A pattern without destructors under a normalized valuation -/

section Normal

variable {T : GTheory Sig}

/-- **A pattern without destructors under a valuation of normal forms is a normal form**, over a
structural carrier: the carrier normalizes an application of a constructor argument by
argument. -/
theorem normTerm_eval_of_constructorOnly (hT : T.constructorStructural = true)
    {θ : Sig.TermValuation} (hθ : ∀ m, T.normTerm (θ m) = θ m) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → T.normTerm (p.eval θ) = p.eval θ := by
  have hs := T.constructorStructural_sound hT
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | fresh n => intro _; exact T.atomsFixed.1 n
  | const c => intro _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.eval_func, hs.2.2 f (by simpa using h.1), List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

/-- An action without destructors under a valuation of normal forms is its own normal form. -/
theorem evalT_eq_eval_of_constructorOnly (hT : T.constructorStructural = true)
    {θ : Sig.TermValuation} (hθ : ∀ m, T.normTerm (θ m) = θ m) :
    ∀ A : GActionPattern Sig, A.constructorOnly = true → A.evalT T θ = A.eval θ := by
  intro A hA
  unfold GActionPattern.evalT
  rw [T.normAction_eq]
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GActionPattern.eval, GAction.mapTerms,
        normTerm_eval_of_constructorOnly hT hθ t hA]
  | ProtoAction a args =>
      simp only [GActionPattern.eval, GAction.mapTerms, List.map_map]
      congr 1
      conv => rhs; rw [← List.map_id (args.map (·.eval θ))]
      rw [List.map_map]
      exact List.map_congr_left fun p hp =>
        normTerm_eval_of_constructorOnly hT hθ p (List.all_eq_true.mp hA p hp)

/-- **The guards' valuation**: the binders `xs` at their values `v`, the other variables at their
values under `tv`, each normalized, as a guard of a universal reads them (`GuardsHoldAt`). -/
abbrev guardVal (T : GTheory Sig) (xs : List TermMetaId) (tv : Sig.TermValuation)
    (v : TermMetaId → Sig.GTerm) : Sig.TermValuation :=
  overM xs (fun x => T.normTerm (v x)) fun y => T.normTerm (tv y)

/-- The guards' valuation gives normal forms. -/
theorem normTerm_guardVal (xs : List TermMetaId) (tv : Sig.TermValuation)
    (v : TermMetaId → Sig.GTerm) (m : TermMetaId) :
    T.normTerm (guardVal T xs tv v m) = guardVal T xs tv v m := by
  simp only [guardVal, overM]
  split <;> exact T.normTerm_idempotent _

end Normal

/-! ## The patterns the matcher binds -/

section Bindable

variable {registry : GRuleRegistry Sig} {own : Ctx Sig} {tv : Sig.TermValuation}

/-- **A pattern the matcher may bind at the leaf `own`**, under the realization's valuation `tv`:
it writes names only as concrete terms, it is within the construction's base and the names used,
it applies no destructor, and `tv` gives each of its variables the construction's name. -/
structure Bindable (registry : GRuleRegistry Sig) (own : Ctx Sig) (tv : Sig.TermValuation)
    (r : Sig.GTermPattern) : Prop where
  names : r.namesOnly = true
  within : PatWithin (openBase registry own) (usedNames registry own) r
  ctor : r.constructorOnly = true
  named : ∀ m ∈ r.metas, tv m = openNames registry own m

/-- The arguments of an application the matcher may bind are patterns it may bind. -/
theorem Bindable.args {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (h : Bindable registry own tv (.func f as)) : ∀ a ∈ as, Bindable registry own tv a :=
  fun a ha =>
    ⟨GTermPattern.args_namesOnly h.names a ha, (patWithin_func f as).mp h.within a ha,
      args_constructorOnly h.ctor a ha,
      fun m hm => h.named m (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)⟩

/-- A pattern the matcher may bind has the value under `tv` that the construction's names give
it. -/
theorem Bindable.eval_eq {r : Sig.GTermPattern} (h : Bindable registry own tv r) :
    r.eval tv = r.eval (openNames registry own) :=
  GTermPattern.eval_congr r h.named

/-- **A substitution of patterns the matcher may bind for the variables of a pattern without
destructors that writes names only, within the base and the names used, gives a pattern it may
bind.** -/
theorem Bindable.subst {θ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, p.namesOnly = true →
      PatWithin (openBase registry own) (usedNames registry own) p → p.constructorOnly = true →
      (∀ m ∈ p.metas, Bindable registry own tv (θ m)) → Bindable registry own tv (p.subst θ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ _ _ h; exact h m (by simp)
  | fresh _ | const _ => intro hn hw hc _; exact ⟨hn, hw, hc, by simp⟩
  | func f args ih =>
      intro hn hw hc h
      have hargs : ∀ a ∈ args, Bindable registry own tv (a.subst θ) := fun a ha =>
        ih a ha (GTermPattern.args_namesOnly hn a ha) ((patWithin_func f args).mp hw a ha)
          (args_constructorOnly hc a ha) fun m hm => h m (by
            simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)
      rw [GTermPattern.subst_func]
      refine ⟨?_, (patWithin_func f _).mpr fun b hb => ?_, ?_, fun m hm => ?_⟩
      · simp only [GTermPattern.namesOnly_func, List.all_eq_true, List.mem_map]
        rintro _ ⟨a, ha, rfl⟩
        exact (hargs a ha).names
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact (hargs a ha).within
      · rw [GTermPattern.constructorOnly_func] at hc ⊢
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map] at hc ⊢
        refine ⟨hc.1, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact (hargs a ha).ctor
      · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at hm
        obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
        exact (hargs a ha).named m hm

/-- **The bindings bind each variable to a pattern the matcher may bind, with the variable's value
under `θ`**: the value the construction's names give the pattern. -/
def BindsAt (registry : GRuleRegistry Sig) (own : Ctx Sig) (tv : Sig.TermValuation)
    (θ : Sig.TermValuation) (σ : Bindings Sig) : Prop :=
  ∀ b ∈ σ, Bindable registry own tv b.2 ∧ b.2.eval (openNames registry own) = θ b.1

/-- A variable bound is bound in bindings that keep every binding. -/
theorem _root_.Tamalean.Core.Bindings.Sub.isSome {σ σ' : Bindings Sig} (h : Bindings.Sub σ σ')
    {m : TermMetaId} (hm : (σ.lookup m).isSome = true) : (σ'.lookup m).isSome = true := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hm
  rw [h m r hr]
  rfl

/-- What the bindings bind a variable to is one of their bindings. -/
theorem _root_.Tamalean.Core.Bindings.mem_of_lookup {σ : Bindings Sig} {m : TermMetaId}
    {r : Sig.GTermPattern} (h : σ.lookup m = some r) : (m, r) ∈ σ := by
  unfold Bindings.lookup at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm : e.1 = m := by simpa using List.find?_some he
  have := List.mem_of_find?_eq_some he
  rw [← hm]
  exact this

/-- **Binding a variable to a pattern with its value keeps the bindings at their values**, and
keeps every binding: where the variable is bound already, it is bound to that pattern
(`eq_of_eval_openNames`). -/
theorem bind_bindsAt {σ : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hfaith : OpenNamesFaithful registry own) {θ : Sig.TermValuation}
    (hσ : BindsAt registry own tv θ σ) (hq : Bindable registry own tv q)
    (hv : q.eval (openNames registry own) = θ p) :
    ∃ σ', σ.bind p q = some σ' ∧ BindsAt registry own tv θ σ' ∧ Bindings.Sub σ σ' ∧
      σ'.lookup p = some q := by
  cases hl : σ.lookup p with
  | some old =>
      obtain ⟨hold, hov⟩ := hσ _ (Bindings.mem_of_lookup hl)
      have heq : old = q := eq_of_eval_openNames hfaith old q hold.names hq.names hold.within
        hq.within (by rw [hov, hv])
      subst heq
      exact ⟨σ, by simp [Bindings.bind, hl], hσ, Bindings.Sub.refl σ, hl⟩
  | none =>
      refine ⟨(p, q) :: σ, by simp [Bindings.bind, hl], ?_, fun m r hr => ?_, by simp⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨hq, hv⟩
        · exact hσ b hb
      · rw [Bindings.lookup_cons]
        have : p ≠ m := by
          rintro rfl
          rw [hl] at hr
          cases hr
        simp [this, hr]

end Bindable

/-! ## The matcher at a value -/

section Match

variable {registry : GRuleRegistry Sig} {own : Ctx Sig} {tv : Sig.TermValuation}

/-- **The matcher matches a pattern against a pattern of its value**: a pattern `G` that writes
names only, within the construction's base and names, whose value under `θ` is the value the
construction's names give a pattern `a` the matcher may bind, matches `a` syntactically, from
bindings at their values (`BindsAt`), and binds every variable of `G` to a part of `a` with the
variable's value.  A variable bound already is bound to the one pattern with its value
(`eq_of_eval_openNames`), a name of `G` faces that name in `a`, and an application one of its
symbol. -/
theorem matchTermPat_of_eval (hfaith : OpenNamesFaithful registry own) {θ : Sig.TermValuation} :
    ∀ (G a : Sig.GTermPattern) (σ : Bindings Sig), G.namesOnly = true →
      PatWithin (openBase registry own) (usedNames registry own) G →
      Bindable registry own tv a → BindsAt registry own tv θ σ →
      G.eval θ = a.eval (openNames registry own) →
      ∃ σ', matchTermPat G a σ = some σ' ∧ BindsAt registry own tv θ σ' ∧ Bindings.Sub σ σ' ∧
        ∀ m ∈ G.metas, (σ'.lookup m).isSome = true := by
  intro G
  induction G using GTermPattern.inductionOn with
  | metaVar p =>
      intro a σ _ _ ha hσ h
      obtain ⟨σ', hb, hσ', hsub, hl⟩ := bind_bindsAt hfaith hσ ha (by simpa using h.symm)
      refine ⟨σ', by simpa only [matchTermPat] using hb, hσ', hsub, ?_⟩
      intro m hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      rw [hl]
      rfl
  | fresh n =>
      intro a σ hG hGw ha hσ h
      have he : GTermPattern.fresh n = a :=
        eq_of_eval_openNames hfaith _ a hG ha.names hGw ha.within (by simpa using h)
      subst he
      exact ⟨σ, by simp [matchTermPat], hσ, Bindings.Sub.refl σ, by simp⟩
  | const c =>
      intro a σ hG hGw ha hσ h
      have he : GTermPattern.const c = a :=
        eq_of_eval_openNames hfaith _ a hG ha.names hGw ha.within (by simpa using h)
      subst he
      exact ⟨σ, by simp [matchTermPat], hσ, Bindings.Sub.refl σ, by simp⟩
  | func f gs ih =>
      intro a σ hG hGw ha hσ h
      cases a with
      | metaVar m =>
          simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar] at h
          exact absurd h.symm (openNames_ne_func m f _)
      | fresh _ | const _ => simp at h
      | func f' as =>
          simp only [GTermPattern.eval_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          have hGa := GTermPattern.args_namesOnly hG
          have hGw' := (patWithin_func f gs).mp hGw
          have key : ∀ (xs ys : List Sig.GTermPattern) (σ : Bindings Sig), (∀ x ∈ xs, x ∈ gs) →
              (∀ y ∈ ys, Bindable registry own tv y) → BindsAt registry own tv θ σ →
              xs.map (·.eval θ) = ys.map (·.eval (openNames registry own)) →
              ∃ σ', matchTermPatList xs ys σ = some σ' ∧ BindsAt registry own tv θ σ' ∧
                Bindings.Sub σ σ' ∧ ∀ x ∈ xs, ∀ m ∈ x.metas, (σ'.lookup m).isSome = true := by
            intro xs
            induction xs with
            | nil =>
                intro ys σ _ _ hσ hm
                cases ys with
                | nil => exact ⟨σ, by simp [matchTermPatList], hσ, Bindings.Sub.refl σ, by simp⟩
                | cons _ _ => simp at hm
            | cons x xs ihx =>
                intro ys σ hxs hys hσ hm
                cases ys with
                | nil => simp at hm
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at hm
                    have hx := hxs x List.mem_cons_self
                    obtain ⟨σ₁, h₁, hσ₁, hs₁, hb₁⟩ := ih x hx y σ (hGa x hx) (hGw' x hx)
                      (hys y List.mem_cons_self) hσ hm.1
                    obtain ⟨σ₂, h₂, hσ₂, hs₂, hb₂⟩ := ihx ys σ₁
                      (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
                      (fun b hb => hys b (List.mem_cons_of_mem _ hb)) hσ₁ hm.2
                    refine ⟨σ₂, by simp [matchTermPatList, h₁, h₂], hσ₂, hs₁.trans hs₂, ?_⟩
                    intro x' hx' m hm'
                    rcases List.mem_cons.mp hx' with rfl | hx'
                    · exact hs₂.isSome (hb₁ m hm')
                    · exact hb₂ x' hx' m hm'
          obtain ⟨σ', hm, hσ', hsub, hb⟩ := key gs as σ (fun _ h => h) ha.args hσ hmap
          refine ⟨σ', by simp [matchTermPat, hm], hσ', hsub, ?_⟩
          intro m hm'
          simp only [GTermPattern.metas_func, List.mem_flatMap] at hm'
          obtain ⟨x, hx, hm'⟩ := hm'
          exact hb x hx m hm'

/-- `matchTermPat_of_eval`, argument by argument. -/
theorem matchTermPatList_of_eval (hfaith : OpenNamesFaithful registry own)
    {θ : Sig.TermValuation} :
    ∀ (xs ys : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ x ∈ xs, x.namesOnly = true ∧
        PatWithin (openBase registry own) (usedNames registry own) x) →
      (∀ y ∈ ys, Bindable registry own tv y) → BindsAt registry own tv θ σ →
      xs.map (·.eval θ) = ys.map (·.eval (openNames registry own)) →
      ∃ σ', matchTermPatList xs ys σ = some σ' ∧ BindsAt registry own tv θ σ' ∧
        Bindings.Sub σ σ' ∧ ∀ x ∈ xs, ∀ m ∈ x.metas, (σ'.lookup m).isSome = true
  | [], [], σ, _, _, hσ, _ =>
      ⟨σ, by simp [matchTermPatList], hσ, Bindings.Sub.refl σ, by simp⟩
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | x :: xs, y :: ys, σ, hx, hy, hσ, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨σ₁, h₁, hσ₁, hs₁, hb₁⟩ := matchTermPat_of_eval hfaith x y σ
        (hx x List.mem_cons_self).1 (hx x List.mem_cons_self).2 (hy y List.mem_cons_self) hσ h.1
      obtain ⟨σ₂, h₂, hσ₂, hs₂, hb₂⟩ := matchTermPatList_of_eval hfaith xs ys σ₁
        (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun b hb => hy b (List.mem_cons_of_mem _ hb)) hσ₁ h.2
      refine ⟨σ₂, by simp [matchTermPatList, h₁, h₂], hσ₂, hs₁.trans hs₂, ?_⟩
      intro x' hx' m hm
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hs₂.isSome (hb₁ m hm)
      · exact hb₂ x' hx' m hm

/-- Two actions of one value have one head. -/
theorem sameHead_of_eval_eq {G A : GActionPattern Sig} {θ ν : Sig.TermValuation}
    (h : G.eval θ = A.eval ν) : G.sameHead A = true := by
  cases G <;> cases A <;> simp_all [GActionPattern.eval, GActionPattern.sameHead]

/-- **The matcher matches an action guard against an action of its value**
(`matchTermPat_of_eval`, argument by argument). -/
theorem matchActionPat_of_eval (hfaith : OpenNamesFaithful registry own)
    {θ : Sig.TermValuation} (G A : GActionPattern Sig) (σ : Bindings Sig)
    (hG : G.namesOnly = true)
    (hGw : ∀ p ∈ actionArgs G, PatWithin (openBase registry own) (usedNames registry own) p)
    (hA : ∀ a ∈ actionArgs A, Bindable registry own tv a) (hσ : BindsAt registry own tv θ σ)
    (h : G.eval θ = A.eval (openNames registry own)) :
    ∃ σ', matchActionPat G A σ = some σ' ∧ BindsAt registry own tv θ σ' ∧ Bindings.Sub σ σ' ∧
      ∀ m ∈ G.metas, (σ'.lookup m).isSome = true := by
  cases G with
  | Fresh t =>
      cases A with
      | Fresh u =>
          simp only [GActionPattern.eval, GAction.Fresh.injEq] at h
          simpa [matchActionPat] using matchTermPat_of_eval hfaith t u σ hG
            (hGw t (by simp [actionArgs])) (hA u (by simp [actionArgs])) hσ h
      | _ => simp [GActionPattern.eval] at h
  | K t =>
      cases A with
      | K u =>
          simp only [GActionPattern.eval, GAction.K.injEq] at h
          simpa [matchActionPat] using matchTermPat_of_eval hfaith t u σ hG
            (hGw t (by simp [actionArgs])) (hA u (by simp [actionArgs])) hσ h
      | _ => simp [GActionPattern.eval] at h
  | KU t =>
      cases A with
      | KU u =>
          simp only [GActionPattern.eval, GAction.KU.injEq] at h
          simpa [matchActionPat] using matchTermPat_of_eval hfaith t u σ hG
            (hGw t (by simp [actionArgs])) (hA u (by simp [actionArgs])) hσ h
      | _ => simp [GActionPattern.eval] at h
  | ProtoAction s gs =>
      cases A with
      | ProtoAction s' as =>
          simp only [GActionPattern.eval, GAction.ProtoAction.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          simp only [GActionPattern.namesOnly_ProtoAction] at hG
          obtain ⟨σ', hm, hσ', hsub, hb⟩ := matchTermPatList_of_eval hfaith gs as σ
            (fun x hx => ⟨List.all_eq_true.mp hG x hx, hGw x (by simpa [actionArgs] using hx)⟩)
            (fun y hy => hA y (by simpa [actionArgs] using hy)) hσ hmap
          refine ⟨σ', by simp [matchActionPat, hm], hσ', hsub, ?_⟩
          intro m hm'
          simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap] at hm'
          obtain ⟨x, hx, hm'⟩ := hm'
          exact hb x hx m hm'
      | _ => simp [GActionPattern.eval] at h

/-! ## The action guards -/

/-- **The run of the guards' matcher through observations of the guards' values**: where, for each
action guard `G @ #i` of `gs`, the leaf observes an action `A` at the slot `slot` gives `#i`, whose
resolution after the leaf's definitions has the value of `G` under `θ`, the guards' matcher runs
through these observations (`RealRun`): it matches `G` against the resolved `A`
(`matchActionPat_of_eval`), at the slot of `#i` the bindings have, which is `slot`'s.  The run
binds every variable of the guards, at its value, and every guard's slot. -/
theorem realRun_of_observed (hfaith : OpenNamesFaithful registry own) {θ : Sig.TermValuation}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {slot : TimeMetaId → TimeMetaId} :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      (∀ p ∈ gs, p.1.namesOnly = true ∧
        ∀ q ∈ actionArgs p.1, PatWithin (openBase registry own) (usedNames registry own) q) →
      (∀ p ∈ gs, ∃ A, (A, slot p.2) ∈ observedList (readCtx own) ∧
        (∀ a ∈ actionArgs (resolveAct defs n A), Bindable registry own tv a) ∧
        p.1.eval θ = (resolveAct defs n A).eval (openNames registry own)) →
      BindsAt registry own tv θ σ → (∀ b ∈ ρ, b.2 = slot b.1) →
      ∃ σf ρf, RealRun (ObsReal own defs n) gs σ ρ σf ρf ∧ BindsAt registry own tv θ σf ∧
        Bindings.Sub σ σf ∧ (∀ p ∈ gs, ∀ m ∈ p.1.metas, (σf.lookup m).isSome = true) ∧
        (∀ b ∈ ρf, b ∈ ρ ∨ ∃ p ∈ gs, b = (p.2, slot p.2)) ∧
        (∀ p ∈ gs, ρf.any (·.1 == p.2) = true) ∧ ∀ b ∈ ρ, b ∈ ρf
  | [], σ, ρ, _, _, hσ, _ =>
      ⟨σ, ρ, .nil, hσ, Bindings.Sub.refl σ, by simp, fun b hb => .inl hb, by simp,
        fun _ h => h⟩
  | (G, i) :: gs, σ, ρ, hG, hobs, hσ, hρ => by
      obtain ⟨A, hA, hargs, hval⟩ := hobs _ List.mem_cons_self
      obtain ⟨hGn, hGw⟩ := hG _ List.mem_cons_self
      obtain ⟨σ₁, hm, hσ₁, hs₁, hb₁⟩ := matchActionPat_of_eval hfaith G (resolveAct defs n A) σ
        hGn hGw hargs hσ hval
      have hslot' : ∀ b ∈ (if ρ.any (·.1 == i) then ρ else (i, slot i) :: ρ), b.2 = slot b.1 := by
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
      obtain ⟨σf, ρf, hrun, hσf, hsf, hbf, hρf, hanyf, hsubf⟩ := realRun_of_observed hfaith gs σ₁
        _ (fun p hp => hG p (List.mem_cons_of_mem _ hp))
        (fun p hp => hobs p (List.mem_cons_of_mem _ hp)) hσ₁ hslot'
      refine ⟨σf, ρf, .cons (.inr ⟨A, hA, rfl⟩) (sameHead_of_eval_eq hval) ?_ hm hrun, hσf,
        hs₁.trans hsf, ?_, ?_, ?_, fun b hb => hsubf b (hsup b hb)⟩
      · refine List.all_eq_true.mpr fun b hb => ?_
        by_cases hbi : b.1 = i
        · simp [hbi, hρ b hb]
        · simp [hbi]
      · intro p hp m hm
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hsf.isSome (hb₁ m hm)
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

end Match

/-! ## The equation guards -/

/-- The sides of an equation guard between messages. -/
def eqSides : FormulaAtom Sig → List Sig.GTermPattern
  | .mEq s t => [s, t]
  | _ => []

/-- The variables of the sides of an equation guard between messages. -/
def eqTermMetas : FormulaAtom Sig → List TermMetaId
  | .mEq s t => s.metas ++ t.metas
  | _ => []

/-- The slots of an equation guard between time points. -/
def eqSlots : FormulaAtom Sig → List TimeMetaId
  | .tEq i j => [i, j]
  | _ => []

/-- **The binders `M` and the slots `S` contain every binder and every slot binder of the
equation guard `e`**, the binders being `xs` and the slot binders `is`. -/
structure EqWithin (xs : List TermMetaId) (is : List TimeMetaId) (M : TermMetaId → Prop)
    (S : TimeMetaId → Prop) (e : FormulaAtom Sig) : Prop where
  terms : ∀ y ∈ eqTermMetas e, y ∈ xs → M y
  slots : ∀ i ∈ eqSlots e, i ∈ is → S i

/-- **The equation guard `e` waits on the binders `M` and the slots `S`**: each of its two sides
has a binder outside `M`, or is a slot binder outside `S`.  The matcher cannot read such a guard
from bindings that bind just those (`matchEqGuard`). -/
def EqWaits (xs : List TermMetaId) (is : List TimeMetaId) (M : TermMetaId → Prop)
    (S : TimeMetaId → Prop) : FormulaAtom Sig → Prop
  | .mEq s t => (∃ y ∈ s.metas, y ∈ xs ∧ ¬ M y) ∧ ∃ y ∈ t.metas, y ∈ xs ∧ ¬ M y
  | .tEq i j => (i ∈ is ∧ ¬ S i) ∧ j ∈ is ∧ ¬ S j
  | _ => False

/-- **The equation guards `es` bind their binders from the binders `B` and the slots `BT`, in some
order**: every set of binders `M` and of slots `S` that contains `B` and `BT`, and that each guard
lies within or waits on, contains the binders and slots of every guard.  Where a pass of the
matcher reads none of the guards left, they wait on the binders bound so far
(`matchEqGuardsPass_waits`), so no pass stops the matcher where the guards bind their binders
(`mem_matchEqGuards_of_bind`).  The equation guards of every universal `guardedOf` reads as guarded
bind its binders from its action guards' binders (`eqsBind_of_guardedOf`). -/
def EqsBind (xs : List TermMetaId) (is : List TimeMetaId) (B : TermMetaId → Prop)
    (BT : TimeMetaId → Prop) (es : List (FormulaAtom Sig)) : Prop :=
  ∀ (M : TermMetaId → Prop) (S : TimeMetaId → Prop), (∀ y ∈ xs, B y → M y) →
    (∀ i ∈ is, BT i → S i) → (∀ e ∈ es, EqWithin xs is M S e ∨ EqWaits xs is M S e) →
    ∀ e ∈ es, EqWithin xs is M S e

/-- A guard within binders and slots is within more of them. -/
theorem EqWithin.mono {xs : List TermMetaId} {is : List TimeMetaId} {M M' : TermMetaId → Prop}
    {S S' : TimeMetaId → Prop} {e : FormulaAtom Sig} (h : EqWithin xs is M S e)
    (hM : ∀ y ∈ xs, M y → M' y) (hS : ∀ i ∈ is, S i → S' i) : EqWithin xs is M' S' e :=
  ⟨fun y hy hyx => hM y hyx (h.terms y hy hyx), fun i hi his => hS i his (h.slots i hi his)⟩

/-- A guard that waits on binders and slots does not lie within them. -/
theorem EqWaits.not_within {xs : List TermMetaId} {is : List TimeMetaId} {M : TermMetaId → Prop}
    {S : TimeMetaId → Prop} {e : FormulaAtom Sig} (hw : EqWaits xs is M S e)
    (hi : EqWithin xs is M S e) : False := by
  cases e with
  | mEq s t =>
      obtain ⟨⟨y, hy, hyx, hyM⟩, -⟩ := hw
      exact hyM (hi.terms y (by simp [eqTermMetas, hy]) hyx)
  | tEq i j =>
      obtain ⟨⟨hi', hiS⟩, -⟩ := hw
      exact hiS (hi.slots i (by simp [eqSlots]) hi')
  | action _ _ | tLt _ _ => exact hw

/-- Guards that bind their binders from some binders and slots bind them from more of them. -/
theorem EqsBind.mono {xs : List TermMetaId} {is : List TimeMetaId} {B B' : TermMetaId → Prop}
    {BT BT' : TimeMetaId → Prop} {es : List (FormulaAtom Sig)} (h : EqsBind xs is B BT es)
    (hB : ∀ y ∈ xs, B y → B' y) (hBT : ∀ i ∈ is, BT i → BT' i) : EqsBind xs is B' BT' es :=
  fun M S hM hS hcl => h M S (fun y hy hb => hM y hy (hB y hy hb))
    (fun i hi hb => hS i hi (hBT i hi hb)) hcl

section Eqs

variable {registry : GRuleRegistry Sig} {own : Ctx Sig} {tv : Sig.TermValuation}

/-- **The slot the bindings give a fixed slot has the slot's time point**: a binder the bindings
bind is at a slot of the binder's value, and a slot no binder names is itself. -/
theorem iv_lookupSlot {is : List TimeMetaId} {ρ : List (TimeMetaId × TimeMetaId)}
    {iv : TimeValuation} {w : TimeMetaId → Nat} (hρ : ∀ b ∈ ρ, b.1 ∈ is ∧ iv b.2 = w b.1)
    {k : TimeMetaId} (hk : (!is.contains k || ρ.any (·.1 == k)) = true) :
    iv (lookupSlot ρ k) = overT is w iv k := by
  unfold lookupSlot
  cases hf : ρ.find? (fun p => p.1 == k) with
  | some b =>
      have hb := List.mem_of_find?_eq_some hf
      have hbk : b.1 = k := by simpa using List.find?_some hf
      obtain ⟨hbi, hbv⟩ := hρ b hb
      rw [← hbk]
      simp [overT, hbi, hbv]
  | none =>
      have hnone := List.find?_eq_none.mp hf
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hk
      rcases hk with hk | hk
      · have hki : k ∉ is := by simpa using hk
        simp [overT, hki]
      · obtain ⟨b, hb, hbk⟩ := List.any_eq_true.mp hk
        exact absurd hbk (hnone b hb)

/-- The matcher at an equation guard both sides of which have their binders bound: it leaves
the guard to the checker. -/
theorem matchEqGuard_mEq_bound {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false) :
    matchEqGuard T acs modE defs n xs is capped σ ρ (.mEq s t) = some [(σ, ρ)] := by
  simp only [matchEqGuard, hs, ht, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- The matcher at an equation guard whose left side has its binders bound and whose right side
has one still unbound: it matches the right side against the left side's value. -/
theorem matchEqGuard_mEq_right {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true) :
    matchEqGuard T acs false defs n xs is capped σ ρ (.mEq s t) =
      some ((((matchTermPat t (s.subst σ.toSubst) σ).toList ++
        (matchTermPat t (resolveN defs n (s.subst σ.toSubst)) σ).toList).eraseDups).map
          (·, ρ)) := by
  simp only [matchEqGuard, hs, ht, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- The matcher at an equation guard whose right side has its binders bound and whose left side
has one still unbound: it matches the left side against the right side's value. -/
theorem matchEqGuard_mEq_left {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false) :
    matchEqGuard T acs false defs n xs is capped σ ρ (.mEq s t) =
      some ((((matchTermPat s (t.subst σ.toSubst) σ).toList ++
        (matchTermPat s (resolveN defs n (t.subst σ.toSubst)) σ).toList).eraseDups).map
          (·, ρ)) := by
  simp only [matchEqGuard, hs, ht, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- The matcher at an equation guard each side of which has a binder still unbound: it does not
read the guard yet. -/
theorem matchEqGuard_mEq_unbound {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true) :
    matchEqGuard T acs modE defs n xs is capped σ ρ (.mEq s t) = none := by
  simp only [matchEqGuard, hs, ht, Bool.not_true, Bool.and_self, Bool.false_eq_true,
    ↓reduceIte]

/-- The matcher at an equation guard between time points. -/
theorem matchEqGuard_tEq {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {i j : TimeMetaId} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} :
    matchEqGuard T acs modE defs n xs is capped σ ρ (.tEq i j) =
      if (!is.contains i || ρ.any (·.1 == i)) && (!is.contains j || ρ.any (·.1 == j)) then
        some [(σ, ρ)]
      else if (!is.contains i || ρ.any (·.1 == i)) then some [(σ, (j, lookupSlot ρ i) :: ρ)]
      else if (!is.contains j || ρ.any (·.1 == j)) then some [(σ, (i, lookupSlot ρ j) :: ρ)]
      else none := by
  rw [matchEqGuard]

/-- **The matcher reads every equation guard that does not wait on the binders and slots bound so
far** (`EqWaits`): it returns `none` only where both sides of `s = t` have a binder still unbound,
or where neither slot of `#i = #j` is fixed. -/
theorem waits_of_matchEqGuard_eq_none {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {e : FormulaAtom Sig}
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = none) :
    EqWaits xs is (fun y => (σ.lookup y).isSome = true) (fun i => ρ.any (·.1 == i) = true) e := by
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
      · split at h
        · rename_i hboth
          simp only [Bool.and_eq_true] at hboth
          obtain ⟨y, hy, hyb⟩ := List.any_eq_true.mp hboth.1
          obtain ⟨z, hz, hzb⟩ := List.any_eq_true.mp hboth.2
          simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isNone_iff_eq_none] at hyb hzb
          exact ⟨⟨y, hy, hyb.1, by simp [hyb.2]⟩, z, hz, hzb.1, by simp [hzb.2]⟩
        · cases h
  | tEq i j =>
      rw [matchEqGuard_tEq] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i hi hj
            simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or] at hi hj
            exact ⟨⟨by simpa using hi.1, by simpa using hi.2⟩, by simpa using hj.1,
              by simpa using hj.2⟩
  | action _ _ | tLt _ _ => simp [matchEqGuard] at h

/-- **The matcher extends bindings at their values to an equation guard that holds, binding every
binder and slot binder of the guard**, where it reads the guard: at `s = t` one side of which has
its binders bound, it matches the other side, if it has a binder still unbound, against the bound
side's value (`matchTermPat_of_eval`), the two sides having one value; at `#i = #j` one slot of
which is fixed, it binds the other to the slot of the fixed one, which has its time point. -/
theorem mem_matchEqGuard_of_eval (hT : registry.theory.constructorStructural = true)
    (hfaith : OpenNamesFaithful registry own) {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} {e : FormulaAtom Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (hsides : ∀ p ∈ eqSides e, p.namesOnly = true ∧
      PatWithin (openBase registry own) (usedNames registry own) p ∧ p.constructorOnly = true)
    (hhold : e.evalT registry.theory dt θ (overT is w iv))
    (hfree : ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true)
    (hσ : BindsAt registry own tv θ σ) (hρ : ∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1)
    (hm : matchEqGuard registry.theory acs false defs n xs is capped σ ρ e = some bs) :
    ∃ b ∈ bs, BindsAt registry own tv θ b.1 ∧ (∀ c ∈ b.2, c.1 ∈ is ∧ iv c.2 = w c.1) ∧
      Bindings.Sub σ b.1 ∧ (∀ c ∈ ρ, c ∈ b.2) ∧
      EqWithin xs is (fun y => (b.1.lookup y).isSome = true)
        (fun i => b.2.any (·.1 == i) = true) e := by
  cases e with
  | mEq s t =>
      obtain ⟨hsn, hsw, hsc⟩ := hsides s (by simp [eqSides])
      obtain ⟨htn, htw, htc⟩ := hsides t (by simp [eqSides])
      -- the guard holds: its sides have one value
      have hst : s.eval θ = t.eval θ := by
        have h := hhold
        simp only [FormulaAtom.evalT, GTheory.TermEq] at h
        rwa [normTerm_eval_of_constructorOnly hT hθ s hsc,
          normTerm_eval_of_constructorOnly hT hθ t htc] at h
      -- every variable of a side without a binder still unbound is bound
      have hall : ∀ p : Sig.GTermPattern, p = s ∨ p = t →
          (p.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false →
          ∀ y ∈ p.metas, (σ.lookup y).isSome = true := by
        intro p hp hu y hy
        by_cases hyx : y ∈ xs
        · have := List.any_eq_false.mp hu y hy
          simp only [List.contains_iff_mem.mpr hyx, Bool.true_and,
            Option.isNone_iff_eq_none] at this
          exact Option.isSome_iff_ne_none.mpr this
        · exact hfree y (by rcases hp with rfl | rfl <;> simp [eqTermMetas, hy]) hyx
      -- a side without a binder still unbound, after the bindings
      have hfixed : ∀ p : Sig.GTermPattern, p = s ∨ p = t →
          (p.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false →
          p.namesOnly = true → PatWithin (openBase registry own) (usedNames registry own) p →
          p.constructorOnly = true →
          Bindable registry own tv (p.subst σ.toSubst) ∧
            (p.subst σ.toSubst).eval (openNames registry own) = p.eval θ := by
        intro p hp hu hpn hpw hpc
        have hlk : ∀ m ∈ p.metas, ∃ r, σ.lookup m = some r ∧ σ.toSubst m = r := fun m hm => by
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hall p hp hu m hm)
          exact ⟨r, hr, by simp [Bindings.toSubst, hr]⟩
        refine ⟨Bindable.subst p hpn hpw hpc fun m hm => ?_, ?_⟩
        · obtain ⟨r, hr, he⟩ := hlk m hm
          rw [he]
          exact (hσ _ (Bindings.mem_of_lookup hr)).1
        · rw [GTermPattern.eval_subst]
          refine GTermPattern.eval_congr p fun m hm => ?_
          obtain ⟨r, hr, he⟩ := hlk m hm
          rw [he]
          exact (hσ _ (Bindings.mem_of_lookup hr)).2
      -- the guard's slots: it has none
      have hnoslot : ∀ (S : TimeMetaId → Prop),
          ∀ i ∈ eqSlots (FormulaAtom.mEq s t : FormulaAtom Sig), i ∈ is → S i :=
        fun _ i hi => by simp [eqSlots] at hi
      cases hsu : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) <;>
        cases htu : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone)
      · -- both sides bound: the matcher leaves the guard to the checker
        rw [matchEqGuard_mEq_bound hsu htu, Option.some.injEq] at hm
        subst hm
        refine ⟨(σ, ρ), List.mem_singleton_self _, hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
          fun y hy _ => ?_, hnoslot _⟩
        simp only [eqTermMetas, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hall s (.inl rfl) hsu y hy
        · exact hall t (.inr rfl) htu y hy
      · -- `t` has a binder still unbound: the matcher matches it against the value of `s`
        rw [matchEqGuard_mEq_right hsu htu, Option.some.injEq] at hm
        subst hm
        obtain ⟨hq, hqv⟩ := hfixed s (.inl rfl) hsu hsn hsw hsc
        obtain ⟨σ₁, h₁, hσ₁, hs₁, hb₁⟩ := matchTermPat_of_eval hfaith t (s.subst σ.toSubst) σ htn
          htw hq hσ (by rw [hqv, hst])
        refine ⟨(σ₁, ρ), List.mem_map.mpr ⟨σ₁, by simp [h₁], rfl⟩, hσ₁, hρ, hs₁, fun c hc => hc,
          fun y hy _ => ?_, hnoslot _⟩
        simp only [eqTermMetas, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hs₁.isSome (hall s (.inl rfl) hsu y hy)
        · exact hb₁ y hy
      · -- `s` has a binder still unbound: the matcher matches it against the value of `t`
        rw [matchEqGuard_mEq_left hsu htu, Option.some.injEq] at hm
        subst hm
        obtain ⟨hq, hqv⟩ := hfixed t (.inr rfl) htu htn htw htc
        obtain ⟨σ₁, h₁, hσ₁, hs₁, hb₁⟩ := matchTermPat_of_eval hfaith s (t.subst σ.toSubst) σ hsn
          hsw hq hσ (by rw [hqv, hst])
        refine ⟨(σ₁, ρ), List.mem_map.mpr ⟨σ₁, by simp [h₁], rfl⟩, hσ₁, hρ, hs₁, fun c hc => hc,
          fun y hy _ => ?_, hnoslot _⟩
        simp only [eqTermMetas, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hb₁ y hy
        · exact hs₁.isSome (hall t (.inr rfl) htu y hy)
      · -- both sides have a binder still unbound: the matcher does not read the guard
        rw [matchEqGuard_mEq_unbound hsu htu] at hm
        cases hm
  | tEq i j =>
      have heq : overT is w iv i = overT is w iv j := hhold
      -- the guard's variables: it has none
      have hnoterm : ∀ (M : TermMetaId → Prop),
          ∀ y ∈ eqTermMetas (FormulaAtom.tEq i j : FormulaAtom Sig), y ∈ xs → M y :=
        fun _ y hy => by simp [eqTermMetas] at hy
      -- a fixed slot is bound, where it is a slot binder
      have hfix : ∀ (ρ' : List (TimeMetaId × TimeMetaId)) (k : TimeMetaId),
          (!is.contains k || ρ'.any (·.1 == k)) = true → k ∈ is → ρ'.any (·.1 == k) = true := by
        intro ρ' k hk hkis
        rw [List.contains_iff_mem.mpr hkis, Bool.not_true, Bool.false_or] at hk
        exact hk
      rw [matchEqGuard_tEq] at hm
      split at hm
      · -- both slots fixed: the matcher leaves the guard to the checker
        rename_i hij
        rw [Option.some.injEq] at hm
        subst hm
        simp only [Bool.and_eq_true] at hij
        refine ⟨(σ, ρ), List.mem_singleton_self _, hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
          hnoterm _, fun k hk hkis => ?_⟩
        simp only [eqSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact hfix ρ k hij.1 hkis
        · exact hfix ρ k hij.2 hkis
      · split at hm
        · -- `i` fixed: the matcher binds `j` to its slot
          rename_i hij hi
          rw [Option.some.injEq] at hm
          subst hm
          have hj : (!is.contains j || ρ.any (·.1 == j)) = false := by
            rw [hi, Bool.true_and, Bool.not_eq_true] at hij
            exact hij
          have hjis : j ∈ is := by
            simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hj
            exact List.contains_iff_mem.mp hj.1
          refine ⟨(σ, (j, lookupSlot ρ i) :: ρ), List.mem_singleton_self _, hσ, ?_,
            Bindings.Sub.refl σ, fun c hc => List.mem_cons_of_mem _ hc, hnoterm _,
            fun k hk hkis => ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · refine ⟨hjis, ?_⟩
              rw [iv_lookupSlot hρ hi, heq]
              simp [overT, hjis]
            · exact hρ c hc
          · simp only [eqSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl
            · exact List.any_eq_true.mpr (by
                obtain ⟨c, hc, hck⟩ := List.any_eq_true.mp (hfix ρ k hi hkis)
                exact ⟨c, List.mem_cons_of_mem _ hc, hck⟩)
            · simp
        · split at hm
          · -- `j` fixed: the matcher binds `i` to its slot
            rename_i hij hi hj
            rw [Option.some.injEq] at hm
            subst hm
            have hiis : i ∈ is := by
              simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
                Bool.not_false] at hi
              exact List.contains_iff_mem.mp hi.1
            refine ⟨(σ, (i, lookupSlot ρ j) :: ρ), List.mem_singleton_self _, hσ, ?_,
              Bindings.Sub.refl σ, fun c hc => List.mem_cons_of_mem _ hc, hnoterm _,
              fun k hk hkis => ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · refine ⟨hiis, ?_⟩
                rw [iv_lookupSlot hρ hj, ← heq]
                simp [overT, hiis]
              · exact hρ c hc
            · simp only [eqSlots, List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl
              · simp
              · exact List.any_eq_true.mpr (by
                  obtain ⟨c, hc, hck⟩ := List.any_eq_true.mp (hfix ρ k hj hkis)
                  exact ⟨c, List.mem_cons_of_mem _ hc, hck⟩)
          · -- neither slot fixed: the matcher does not read the guard
            cases hm
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at hm
      subst hm
      exact ⟨(σ, ρ), List.mem_singleton_self _, hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
        fun y hy => by simp [eqTermMetas] at hy, fun i hi => by simp [eqSlots] at hi⟩

/-- A slot binder bound by slot bindings is bound by slot bindings that keep them. -/
theorem any_fst_of_sub {ρ ρ' : List (TimeMetaId × TimeMetaId)} (h : ∀ c ∈ ρ, c ∈ ρ')
    {i : TimeMetaId} (hi : ρ.any (·.1 == i) = true) : ρ'.any (·.1 == i) = true := by
  obtain ⟨c, hc, hci⟩ := List.any_eq_true.mp hi
  exact List.any_eq_true.mpr ⟨c, h c hc, hci⟩

/-- **A pass of the matcher over equation guards that hold, from bindings at their values**
(`matchEqGuardsPass`): the pass extends the bindings to bindings at their values.  Every guard the
pass reads has its binders and slot binders bound at the end, and the pass leaves the other
guards to a later pass. -/
theorem mem_matchEqGuardsPass_of_eval (hT : registry.theory.constructorStructural = true)
    (hfaith : OpenNamesFaithful registry own) {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      (∀ e ∈ es, ∀ p ∈ eqSides e, p.namesOnly = true ∧
        PatWithin (openBase registry own) (usedNames registry own) p ∧
          p.constructorOnly = true) →
      (∀ e ∈ es, e.evalT registry.theory dt θ (overT is w iv)) →
      (∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true) →
      BindsAt registry own tv θ σ → (∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1) →
      ∃ r ∈ matchEqGuardsPass registry.theory acs false defs n xs is capped es σ ρ,
        BindsAt registry own tv θ r.2.1 ∧ (∀ c ∈ r.2.2, c.1 ∈ is ∧ iv c.2 = w c.1) ∧
        Bindings.Sub σ r.2.1 ∧ (∀ c ∈ ρ, c ∈ r.2.2) ∧
        ∀ e ∈ es, e ∈ r.1 ∨ EqWithin xs is (fun y => (r.2.1.lookup y).isSome = true)
          (fun i => r.2.2.any (·.1 == i) = true) e
  | [], σ, ρ, _, _, _, hσ, hρ =>
      ⟨([], σ, ρ), by simp [matchEqGuardsPass], hσ, hρ, Bindings.Sub.refl σ, fun c hc => hc,
        by simp⟩
  | e :: es, σ, ρ, hsides, hhold, hfree, hσ, hρ => by
      have hsides' := fun e' he' => hsides e' (List.mem_cons_of_mem e he')
      have hhold' := fun e' he' => hhold e' (List.mem_cons_of_mem e he')
      cases hm : matchEqGuard registry.theory acs false defs n xs is capped σ ρ e with
      | none =>
          -- the guard waits: the pass leaves it
          obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := mem_matchEqGuardsPass_of_eval (acs := acs)
            (defs := defs) (n := n) (capped := capped) hT hfaith hθ es σ ρ hsides' hhold'
            (fun e' he' => hfree e' (List.mem_cons_of_mem e he')) hσ hρ
          refine ⟨(e :: r.1, r.2), ?_, h1, h2, h3, h4, fun e' he' => ?_⟩
          · simp only [matchEqGuardsPass, hm]
            exact List.mem_map.mpr ⟨r, hr, rfl⟩
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact .inl List.mem_cons_self
            · rcases h5 e' he' with h | h
              · exact .inl (List.mem_cons_of_mem _ h)
              · exact .inr h
      | some bs =>
          -- the pass reads the guard, and goes on from the extension at the guard's values
          obtain ⟨b, hb, hb1, hb2, hb3, hb4, hb5⟩ := mem_matchEqGuard_of_eval hT hfaith hθ
            (hsides e List.mem_cons_self) (hhold e List.mem_cons_self)
            (hfree e List.mem_cons_self) hσ hρ hm
          obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := mem_matchEqGuardsPass_of_eval (acs := acs)
            (defs := defs) (n := n) (capped := capped) hT hfaith hθ es b.1 b.2 hsides' hhold'
            (fun e' he' y hy hyx => hb3.isSome (hfree e' (List.mem_cons_of_mem e he') y hy hyx))
            hb1 hb2
          refine ⟨r, ?_, h1, h2, hb3.trans h3, fun c hc => h4 c (hb4 c hc), fun e' he' => ?_⟩
          · simp only [matchEqGuardsPass, hm]
            exact List.mem_flatMap.mpr ⟨b, hb, hr⟩
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact .inr (hb5.mono (fun y _ hy => h3.isSome hy)
                (fun i _ hi => any_fst_of_sub h4 hi))
            · exact h5 e' he'

/-- The guards a pass of the matcher leaves are among the ones it reads
(`QuietWalk.matchEqGuardsPass_inv`). -/
theorem matchEqGuardsPass_sublist {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {es : List (FormulaAtom Sig)} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    {r : List (FormulaAtom Sig) × Bindings Sig × List (TimeMetaId × TimeMetaId)}
    (hr : r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ) : r.1.Sublist es :=
  (QuietWalk.matchEqGuardsPass_inv (E := fun _ => True) (I := fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => trivial) es σ ρ (fun _ _ => trivial) trivial r hr).2

/-- **A pass of the matcher that leaves every equation guard finds each of them waiting** on the
binders and slots it was given (`EqWaits`): the pass leaves a guard only where the matcher cannot
read it (`waits_of_matchEqGuard_eq_none`), and a pass that reads one leaves fewer. -/
theorem matchEqGuardsPass_waits {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ, r.1.length = es.length →
        ∀ e ∈ es, EqWaits xs is (fun y => (σ.lookup y).isSome = true)
          (fun i => ρ.any (·.1 == i) = true) e
  | [], _, _, _, _, _, _, he => by simp at he
  | e :: es, σ, ρ, r, hr, hlen, e', he' => by
      cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          rcases List.mem_cons.mp he' with rfl | he'
          · exact waits_of_matchEqGuard_eq_none hm
          · exact matchEqGuardsPass_waits es σ ρ r' hr' (by simpa using hlen) e' he'
      | some bs =>
          exfalso
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨b, -, hr⟩ := List.mem_flatMap.mp hr
          have := (matchEqGuardsPass_sublist hr).length_le
          simp only [List.length_cons] at hlen
          omega

/-- **The matcher's passes extend bindings at their values to equation guards that hold and that
bind their binders from the bound ones (`EqsBind`), and they bind every binder and slot binder of
the guards**, within `fuel` passes, where `fuel` exceeds the number of guards.  Each pass reads
the guards it can (`mem_matchEqGuardsPass_of_eval`).  The guards a pass leaves bind their binders
from the bindings the pass ends with, since every guard the pass reads lies within these
bindings.  A pass that reads none of the guards left would find each of them waiting on the
bindings (`matchEqGuardsPass_waits`).  Their binders would then lie within the bindings, and a
guard that waits on the bindings does not lie within them. -/
theorem mem_matchEqGuardsFrom_of_bind (hT : registry.theory.constructorStructural = true)
    (hfaith : OpenNamesFaithful registry own) {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), es.length < fuel →
      EqsBind xs is (fun y => (σ.lookup y).isSome = true) (fun i => ρ.any (·.1 == i) = true) es →
      (∀ e ∈ es, ∀ p ∈ eqSides e, p.namesOnly = true ∧
        PatWithin (openBase registry own) (usedNames registry own) p ∧
          p.constructorOnly = true) →
      (∀ e ∈ es, e.evalT registry.theory dt θ (overT is w iv)) →
      (∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true) →
      BindsAt registry own tv θ σ → (∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1) →
      ∃ σ' ρ', (σ', ρ') ∈ matchEqGuardsFrom registry.theory acs false defs n xs is capped fuel es
          σ ρ ∧
        BindsAt registry own tv θ σ' ∧ (∀ c ∈ ρ', c.1 ∈ is ∧ iv c.2 = w c.1) ∧
        Bindings.Sub σ σ' ∧ (∀ c ∈ ρ, c ∈ ρ') ∧
        ∀ e ∈ es, EqWithin xs is (fun y => (σ'.lookup y).isSome = true)
          (fun i => ρ'.any (·.1 == i) = true) e
  | 0, _, _, _, hlt, _, _, _, _, _, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, es, σ, ρ, hlt, hbind, hsides, hhold, hfree, hσ, hρ => by
      obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := mem_matchEqGuardsPass_of_eval (acs := acs)
        (defs := defs) (n := n) (capped := capped) hT hfaith hθ es σ ρ hsides hhold hfree hσ hρ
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
              (fun i hi hb => hS i hi (any_fst_of_sub h4 hb)) (fun e' he' => ?_) e (hsl.subset he)
            rcases h5 e' he' with h | h
            · exact hcl e' h
            · exact .inl (h.mono hM hS)
          obtain ⟨σ', ρ', hm, k1, k2, k3, k4, k5⟩ := mem_matchEqGuardsFrom_of_bind (acs := acs)
            (defs := defs) (n := n) (capped := capped) hT hfaith hθ fuel r.1 r.2.1 r.2.2
            (by omega) hbind' (fun e he => hsides e (hsl.subset he))
            (fun e he => hhold e (hsl.subset he))
            (fun e he y hy hyx => h3.isSome (hfree e (hsl.subset he) y hy hyx)) h1 h2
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
          have heq : r.1.length = es.length := Nat.le_antisymm hsl.length_le (Nat.le_of_not_lt hlen)
          have hw := matchEqGuardsPass_waits es σ ρ r hr heq
          have hin := hbind _ _ (fun y _ h => h) (fun i _ h => h) fun e he => .inr (hw e he)
          obtain ⟨e, he⟩ : ∃ e, e ∈ es := by
            cases es with
            | nil => exact absurd (List.sublist_nil.mp hsl) hemp
            | cons e _ => exact ⟨e, List.mem_cons_self⟩
          exact (hw e he).not_within (hin e he)

/-- **The matcher extends bindings at their values to equation guards that hold and that bind
their binders from the bound ones (`EqsBind`), whatever the order of the guards, and it binds
every binder and slot binder of the guards** (`matchEqGuards`, `mem_matchEqGuardsFrom_of_bind`). -/
theorem mem_matchEqGuards_of_bind (hT : registry.theory.constructorStructural = true)
    (hfaith : OpenNamesFaithful registry own) {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
    (ρ : List (TimeMetaId × TimeMetaId))
    (hbind : EqsBind xs is (fun y => (σ.lookup y).isSome = true)
      (fun i => ρ.any (·.1 == i) = true) es)
    (hsides : ∀ e ∈ es, ∀ p ∈ eqSides e, p.namesOnly = true ∧
      PatWithin (openBase registry own) (usedNames registry own) p ∧ p.constructorOnly = true)
    (hhold : ∀ e ∈ es, e.evalT registry.theory dt θ (overT is w iv))
    (hfree : ∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true)
    (hσ : BindsAt registry own tv θ σ) (hρ : ∀ c ∈ ρ, c.1 ∈ is ∧ iv c.2 = w c.1) :
    ∃ σ' ρ', (σ', ρ') ∈ matchEqGuards registry.theory acs false defs n xs is capped es σ ρ ∧
      BindsAt registry own tv θ σ' ∧ (∀ c ∈ ρ', c.1 ∈ is ∧ iv c.2 = w c.1) ∧
      Bindings.Sub σ σ' ∧ (∀ c ∈ ρ, c ∈ ρ') ∧
      ∀ e ∈ es, EqWithin xs is (fun y => (σ'.lookup y).isSome = true)
        (fun i => ρ'.any (·.1 == i) = true) e :=
  mem_matchEqGuardsFrom_of_bind (acs := acs) (defs := defs) (n := n) (capped := capped) hT hfaith
    hθ (es.length + 1) es σ ρ (Nat.lt_succ_self _) hbind hsides hhold hfree hσ hρ

end Eqs

/-! ## Every binder of a guarded universal is in a guard -/

section Binders

/-- A variable `remainingUnguarded` drops is in one of the pairs it reads. -/
theorem mem_pairs_of_remainingUnguarded {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (ug : List α) (ps : List (List α × List α)) {x : α}, x ∈ ug →
      x ∉ remainingUnguarded ug ps → ∃ st ∈ ps, x ∈ st.1 ∨ x ∈ st.2
  | _, [], _, hx, hn => absurd hx hn
  | ug, st :: ps, x, hx, hn => by
      rw [remainingUnguarded_cons] at hn
      by_cases hs : x ∈ ruStep ug st
      · obtain ⟨st', hst', h⟩ := mem_pairs_of_remainingUnguarded _ ps hs hn
        exact ⟨st', List.mem_cons_of_mem _ hst', h⟩
      · refine ⟨st, List.mem_cons_self, ?_⟩
        simp only [ruStep] at hs
        split at hs
        · have h := fun h' => hs (List.mem_filter.mpr ⟨hx, h'⟩)
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
          exact .inr (by simpa using h)
        · split at hs
          · have h := fun h' => hs (List.mem_filter.mpr ⟨hx, h'⟩)
            simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
            exact .inl (by simpa using h)
          · exact absurd hx hs

/-- A binder one pass over equation guards drops is in one of them. -/
theorem mem_eqs_of_unguardedAfterEqs {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {es : List (FormulaAtom Sig)} :
    (∀ x ∈ ugM, x ∉ (unguardedAfterEqs ugM ugT es).1 → x ∈ es.flatMap eqTermMetas) ∧
      ∀ i ∈ ugT, i ∉ (unguardedAfterEqs ugM ugT es).2 → i ∈ es.flatMap eqSlots := by
  rw [unguardedAfterEqs_eq']
  refine ⟨fun x hx hn => ?_, fun i hi hn => ?_⟩
  · obtain ⟨st, hst, hxst⟩ := mem_pairs_of_remainingUnguarded ugM _ hx hn
    obtain ⟨e, he, hest⟩ := List.mem_filterMap.mp hst
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    cases e with
    | mEq s t =>
        simp only [Option.some.injEq] at hest
        subst hest
        simp only [eqTermMetas, List.mem_append]
        exact hxst
    | _ => cases hest
  · obtain ⟨st, hst, hist⟩ := mem_pairs_of_remainingUnguarded ugT _ hi hn
    obtain ⟨e, he, hest⟩ := List.mem_filterMap.mp hst
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    cases e with
    | tEq a b =>
        simp only [Option.some.injEq] at hest
        subst hest
        simp only [List.mem_singleton] at hist
        rcases hist with rfl | rfl <;> simp [eqSlots]
    | _ => cases hest

/-- **A binder the pass of `bindingEqs` drops is in an equation guard it keeps.** -/
theorem mem_bindingEqs_of_dropped :
    ∀ (es : List (FormulaAtom Sig)) (ugM : List TermMetaId) (ugT : List TimeMetaId),
      (∀ x ∈ ugM, x ∉ (bindingEqs ugM ugT es).2.1 →
        x ∈ (bindingEqs ugM ugT es).1.flatMap eqTermMetas) ∧
      ∀ i ∈ ugT, i ∉ (bindingEqs ugM ugT es).2.2 →
        i ∈ (bindingEqs ugM ugT es).1.flatMap eqSlots
  | [], _, _ => ⟨fun _ hx hn => absurd hx hn, fun _ hi hn => absurd hi hn⟩
  | e :: es, ugM, ugT => by
      obtain ⟨hdM, hdT⟩ := mem_eqs_of_unguardedAfterEqs (ugM := ugM) (ugT := ugT) (es := [e])
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hdM hdT
      simp only [bindingEqs]
      split
      · obtain ⟨ihM, ihT⟩ := mem_bindingEqs_of_dropped es (unguardedAfterEqs ugM ugT [e]).1
          (unguardedAfterEqs ugM ugT [e]).2
        refine ⟨fun x hx hn => ?_, fun i hi hn => ?_⟩
        · simp only [List.flatMap_cons, List.mem_append]
          by_cases hx' : x ∈ (unguardedAfterEqs ugM ugT [e]).1
          · exact .inr (ihM x hx' hn)
          · exact .inl (hdM x hx hx')
        · simp only [List.flatMap_cons, List.mem_append]
          by_cases hi' : i ∈ (unguardedAfterEqs ugM ugT [e]).2
          · exact .inr (ihT i hi' hn)
          · exact .inl (hdT i hi hi')
      · exact mem_bindingEqs_of_dropped es ugM ugT

/-- **A binder the two passes of `guardedOf` drop is in an equation guard they keep**: in an
equation of the antecedent, or in one the pass over the rest keeps (`bindingEqs`). -/
theorem mem_eqs_of_passes {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {ante rest : List (FormulaAtom Sig)} :
    (∀ x ∈ ugM, (bindingEqs (unguardedAfterEqs ugM ugT ante).1 (unguardedAfterEqs ugM ugT ante).2
        rest).2.1 = [] → x ∈ (ante ++ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
          (unguardedAfterEqs ugM ugT ante).2 rest).1).flatMap eqTermMetas) ∧
      ∀ i ∈ ugT, (bindingEqs (unguardedAfterEqs ugM ugT ante).1
        (unguardedAfterEqs ugM ugT ante).2 rest).2.2 = [] →
        i ∈ (ante ++ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
          (unguardedAfterEqs ugM ugT ante).2 rest).1).flatMap eqSlots := by
  obtain ⟨hdM, hdT⟩ := mem_eqs_of_unguardedAfterEqs (ugM := ugM) (ugT := ugT) (es := ante)
  obtain ⟨hbM, hbT⟩ := mem_bindingEqs_of_dropped rest (unguardedAfterEqs ugM ugT ante).1
    (unguardedAfterEqs ugM ugT ante).2
  refine ⟨fun x hx hM => ?_, fun i hi hT => ?_⟩
  · rw [List.flatMap_append, List.mem_append]
    by_cases hx' : x ∈ (unguardedAfterEqs ugM ugT ante).1
    · exact .inr (hbM x hx' (by rw [hM]; exact List.not_mem_nil))
    · exact .inl (hdM x hx hx')
  · rw [List.flatMap_append, List.mem_append]
    by_cases hi' : i ∈ (unguardedAfterEqs ugM ugT ante).2
    · exact .inr (hbT i hi' (by rw [hT]; exact List.not_mem_nil))
    · exact .inl (hdT i hi hi')

/-- **Every binder of a guarded universal is in one of its guards**, and every action guard is at a
bound slot: `guardedOf` reads a universal as guarded only where each binder is in an action guard,
or the passes over its equations drop it, in an equation guard they keep. -/
theorem binders_of_guardedOf {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    (∀ x ∈ g.xs, x ∈ g.guards.flatMap (·.1.metas) ∨ x ∈ g.eqs.flatMap eqTermMetas) ∧
    (∀ i ∈ g.is, i ∈ g.guards.map (·.2) ∨ i ∈ g.eqs.flatMap eqSlots) ∧
    ∀ p ∈ g.guards, p.2 ∈ g.is := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, hemp, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
  obtain ⟨hM, hT⟩ := hemp
  refine ⟨fun x hx => ?_, fun i hi => ?_, fun p hp => ?_⟩
  · by_cases hxg : x ∈ (List.filterMap (fun d => match d with
        | .atom false (.action G i) => if is.contains i then some (G, i) else none
        | _ => none) body.disjuncts).flatMap (·.1.metas)
    · exact .inl hxg
    · right
      refine mem_eqs_of_passes.1 x (List.mem_filter.mpr ⟨hx, ?_⟩) hM
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      refine List.any_eq_false.mpr fun ⟨G, j⟩ hp hpx => hxg (List.mem_flatMap.mpr ⟨(G, j), hp, ?_⟩)
      simpa using hpx
  · by_cases hig : i ∈ (List.filterMap (fun d => match d with
        | .atom false (.action G i) => if is.contains i then some (G, i) else none
        | _ => none) body.disjuncts).map (·.2)
    · exact .inl hig
    · right
      refine mem_eqs_of_passes.2 i (List.mem_filter.mpr ⟨hi, ?_⟩) hT
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      refine List.any_eq_false.mpr fun ⟨G, j⟩ hp hpj => hig (List.mem_map.mpr ⟨(G, j), hp, ?_⟩)
      simpa using hpj
  · obtain ⟨d, -, hdp⟩ := List.mem_filterMap.mp hp
    split at hdp
    · split at hdp
      · cases hdp
        simpa using ‹is.contains _ = true›
      · cases hdp
    · cases hdp

/-- **A binder `remainingUnguarded` guards lies in every set `P` that contains the binders guarded
before it, and that each pair it reads lies within or waits on**: a side of a pair that has no
unguarded variable lies in `P`, so the pair lies within `P`, and the binders of its other side,
which it guards, lie in `P` too. -/
theorem remainingUnguarded_closed {α : Type} [BEq α] [LawfulBEq α] {U : List α}
    {P : α → Prop} :
    ∀ (ug : List α) (ps : List (List α × List α)), (∀ y ∈ U, y ∉ ug → P y) →
      (∀ p ∈ ps, (∀ y ∈ p.1 ++ p.2, y ∈ U → P y) ∨
        ((∃ y ∈ p.1, y ∈ U ∧ ¬ P y) ∧ ∃ y ∈ p.2, y ∈ U ∧ ¬ P y)) →
      ∀ y ∈ U, y ∉ remainingUnguarded ug ps → P y
  | _, [], hug, _ => hug
  | ug, st :: ps, hug, hps => by
      rw [remainingUnguarded_cons]
      refine remainingUnguarded_closed (ruStep ug st) ps ?_
        fun p hp => hps p (List.mem_cons_of_mem _ hp)
      -- a side with no unguarded variable lies in `P`
      have hside : ∀ vs : List α, (!vs.any ug.contains) = true → ∀ y ∈ vs, y ∈ U → P y := by
        intro vs hvs y hy hyU
        refine hug y hyU fun hyug => ?_
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at hvs
        exact hvs y hy (List.contains_iff_mem.mpr hyug)
      -- so the pair lies within `P`
      have hwithin : (∀ y ∈ st.1, y ∈ U → P y) ∨ (∀ y ∈ st.2, y ∈ U → P y) →
          ∀ y ∈ st.1 ++ st.2, y ∈ U → P y := by
        intro hs
        rcases hps st List.mem_cons_self with h | ⟨⟨y, hy, hyU, hyP⟩, z, hz, hzU, hzP⟩
        · exact h
        · rcases hs with hs | hs
          · exact absurd (hs y hy hyU) hyP
          · exact absurd (hs z hz hzU) hzP
      intro y hyU hy
      simp only [ruStep] at hy
      split at hy
      · rename_i hc
        by_cases hyug : y ∈ ug
        · have hyt : y ∈ st.2 := by
            by_contra hyt
            exact hy (List.mem_filter.mpr ⟨hyug, by simpa using hyt⟩)
          exact hwithin (.inl (hside _ hc)) y (List.mem_append_right _ hyt) hyU
        · exact hug y hyU hyug
      · split at hy
        · rename_i hc
          by_cases hyug : y ∈ ug
          · have hys : y ∈ st.1 := by
              by_contra hys
              exact hy (List.mem_filter.mpr ⟨hyug, by simpa using hys⟩)
            exact hwithin (.inr (hside _ hc)) y (List.mem_append_left _ hys) hyU
          · exact hug y hyU hyug
        · exact hug y hyU hy

/-- The pairs of variables of the equation guards between messages lie within or wait on the
binders where the guards do. -/
theorem mPairs_closed {xs : List TermMetaId} {is : List TimeMetaId} {M : TermMetaId → Prop}
    {S : TimeMetaId → Prop} {es : List (FormulaAtom Sig)}
    (hcl : ∀ e ∈ es, EqWithin xs is M S e ∨ EqWaits xs is M S e) :
    ∀ p ∈ mPairs es, (∀ y ∈ p.1 ++ p.2, y ∈ xs → M y) ∨
      ((∃ y ∈ p.1, y ∈ xs ∧ ¬ M y) ∧ ∃ y ∈ p.2, y ∈ xs ∧ ¬ M y) := by
  intro p hp
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
  cases e with
  | mEq s t =>
      simp only [Option.some.injEq] at hep
      subst hep
      rcases hcl _ he with h | h
      · exact .inl h.terms
      · exact .inr h
  | tEq _ _ | action _ _ | tLt _ _ => cases hep

/-- The pairs of slots of the equation guards between time points lie within or wait on the slot
binders where the guards do. -/
theorem tPairs_closed {xs : List TermMetaId} {is : List TimeMetaId} {M : TermMetaId → Prop}
    {S : TimeMetaId → Prop} {es : List (FormulaAtom Sig)}
    (hcl : ∀ e ∈ es, EqWithin xs is M S e ∨ EqWaits xs is M S e) :
    ∀ p ∈ tPairs es, (∀ i ∈ p.1 ++ p.2, i ∈ is → S i) ∨
      ((∃ i ∈ p.1, i ∈ is ∧ ¬ S i) ∧ ∃ i ∈ p.2, i ∈ is ∧ ¬ S i) := by
  intro p hp
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
  cases e with
  | tEq i j =>
      simp only [Option.some.injEq] at hep
      subst hep
      rcases hcl _ he with h | ⟨⟨hi, hiS⟩, hj, hjS⟩
      · exact .inl fun k hk hkis => h.slots k (by simpa [eqSlots] using hk) hkis
      · exact .inr ⟨⟨i, by simp, hi, hiS⟩, j, by simp, hj, hjS⟩
  | mEq _ _ | action _ _ | tLt _ _ => cases hep

/-- **A binder the pass of `bindingEqs` guards lies in every set that contains the binders guarded
before it, and that each equation guard it keeps lies within or waits on**
(`remainingUnguarded_closed`, at each guard it keeps). -/
theorem bindingEqs_closed {xs : List TermMetaId} {is : List TimeMetaId} {M : TermMetaId → Prop}
    {S : TimeMetaId → Prop} :
    ∀ (es : List (FormulaAtom Sig)) (ugM : List TermMetaId) (ugT : List TimeMetaId),
      (∀ y ∈ xs, y ∉ ugM → M y) → (∀ i ∈ is, i ∉ ugT → S i) →
      (∀ e ∈ (bindingEqs ugM ugT es).1, EqWithin xs is M S e ∨ EqWaits xs is M S e) →
      (∀ y ∈ xs, y ∉ (bindingEqs ugM ugT es).2.1 → M y) ∧
        ∀ i ∈ is, i ∉ (bindingEqs ugM ugT es).2.2 → S i
  | [], _, _, hM, hS, _ => ⟨hM, hS⟩
  | e :: es, ugM, ugT, hM, hS, hcl => by
      simp only [bindingEqs] at hcl ⊢
      split
      · rename_i hprog
        simp only [hprog, ↓reduceIte] at hcl
        have he : ∀ e' ∈ [e], EqWithin xs is M S e' ∨ EqWaits xs is M S e' := by
          intro e' he'
          rw [List.mem_singleton.mp he']
          exact hcl e List.mem_cons_self
        refine bindingEqs_closed es _ _ ?_ ?_ fun e' he' => hcl e' (List.mem_cons_of_mem _ he')
        · rw [unguardedAfterEqs_eq']
          exact remainingUnguarded_closed ugM _ hM (mPairs_closed he)
        · rw [unguardedAfterEqs_eq']
          exact remainingUnguarded_closed ugT _ hS (tPairs_closed he)
      · rename_i hprog
        simp only [hprog] at hcl
        exact bindingEqs_closed es ugM ugT hM hS hcl

/-- **A binder the two passes of `guardedOf` guard lies in every set that contains the binders
guarded before them, and that each equation guard they keep lies within or waits on**: the pass
over the antecedent's equations (`remainingUnguarded_closed`), then the pass over the others
(`bindingEqs_closed`). -/
theorem closed_of_passes {xs : List TermMetaId} {is : List TimeMetaId} {M : TermMetaId → Prop}
    {S : TimeMetaId → Prop} {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {ante rest : List (FormulaAtom Sig)} (hM : ∀ y ∈ xs, y ∉ ugM → M y)
    (hS : ∀ i ∈ is, i ∉ ugT → S i)
    (hcl : ∀ e ∈ ante ++ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
      (unguardedAfterEqs ugM ugT ante).2 rest).1, EqWithin xs is M S e ∨ EqWaits xs is M S e) :
    (∀ y ∈ xs, y ∉ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
        (unguardedAfterEqs ugM ugT ante).2 rest).2.1 → M y) ∧
      ∀ i ∈ is, i ∉ (bindingEqs (unguardedAfterEqs ugM ugT ante).1
        (unguardedAfterEqs ugM ugT ante).2 rest).2.2 → S i := by
  have hante : ∀ e ∈ ante, EqWithin xs is M S e ∨ EqWaits xs is M S e :=
    fun e he => hcl e (List.mem_append_left _ he)
  refine bindingEqs_closed rest _ _ ?_ ?_ fun e he => hcl e (List.mem_append_right _ he)
  · rw [unguardedAfterEqs_eq']
    exact remainingUnguarded_closed ugM _ hM (mPairs_closed hante)
  · rw [unguardedAfterEqs_eq']
    exact remainingUnguarded_closed ugT _ hS (tPairs_closed hante)

/-- **The equation guards of a universal `guardedOf` reads as guarded bind its binders from the
binders of its action guards, whatever their order** (`EqsBind`): `guardedOf` reads it as guarded
only where its passes over the equations leave no binder unguarded, and a binder they guard lies
in every set that contains the binders and slots of the action guards, and that each equation
guard lies within or waits on (`closed_of_passes`); so every binder lies in such a set. -/
theorem eqsBind_of_guardedOf {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    EqsBind g.xs g.is (· ∈ g.guards.flatMap (·.1.metas)) (· ∈ g.guards.map (·.2)) g.eqs := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, hemp, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
  obtain ⟨hM₀, hT₀⟩ := hemp
  intro M S hBM hBS hcl e _
  have key := closed_of_passes (M := M) (S := S) (fun y hyx hy => hBM y hyx (by
      -- a binder no action guard has is unguarded before the passes
      by_contra hyg
      refine hy (List.mem_filter.mpr ⟨hyx, ?_⟩)
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      refine List.any_eq_false.mpr fun ⟨G, j⟩ hGj hyG =>
        hyg (List.mem_flatMap.mpr ⟨(G, j), hGj, ?_⟩)
      simpa using hyG))
    (fun i hi hni => hBS i hi (by
      -- a slot binder no action guard is at is unguarded before the passes
      by_contra hig
      refine hni (List.mem_filter.mpr ⟨hi, ?_⟩)
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
      refine List.any_eq_false.mpr fun ⟨G, j⟩ hGj hji =>
        hig (List.mem_map.mpr ⟨(G, j), hGj, ?_⟩)
      simpa using hji)) hcl
  rw [hM₀, hT₀] at key
  exact ⟨fun y _ hyx => key.1 y hyx List.not_mem_nil, fun i _ hi => key.2 i hi List.not_mem_nil⟩

end Binders

/-! ## The equation guards of a guarded universal -/

section GuardedEqs

variable {registry : GRuleRegistry Sig} {own : Ctx Sig} {tv : Sig.TermValuation}

/-- **The matcher extends a match of the action guards of a universal that `guardedOf` reads as
guarded to its equation guards, whatever their order, binding every binder and slot binder at its
value**, where the equation guards hold, from bindings at their values that bind the action
guards' binders and the guards' free variables, and from slot bindings at the binders' time points
that bind the action guards' slots: the equation guards bind the binders from the binders of the
action guards (`eqsBind_of_guardedOf`), so the matcher reads each of them
(`mem_matchEqGuards_of_bind`), and every binder is in an action guard or an equation guard
(`binders_of_guardedOf`). -/
theorem mem_matchEqGuards_of_guardedOf (hT : registry.theory.constructorStructural = true)
    (hfaith : OpenNamesFaithful registry own) {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {capped : Bool}
    {θ : Sig.TermValuation} (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m)
    {dt : GDetailedTrace Sig} {iv : TimeValuation} {w : TimeMetaId → Nat} {φ : NNFFormula Sig}
    {g : Guarded Sig} (hg : guardedOf φ = some g) {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (hsides : ∀ e ∈ g.eqs, ∀ p ∈ eqSides e, p.namesOnly = true ∧
      PatWithin (openBase registry own) (usedNames registry own) p ∧ p.constructorOnly = true)
    (hhold : ∀ e ∈ g.eqs, e.evalT registry.theory dt θ (overT g.is w iv))
    (hfree : ∀ e ∈ g.eqs, ∀ y ∈ eqTermMetas e, y ∉ g.xs → (σ.lookup y).isSome = true)
    (hbm : ∀ y ∈ g.guards.flatMap (·.1.metas), y ∈ g.xs → (σ.lookup y).isSome = true)
    (hbt : ∀ i ∈ g.guards.map (·.2), i ∈ g.is → ρ.any (·.1 == i) = true)
    (hσ : BindsAt registry own tv θ σ) (hρ : ∀ c ∈ ρ, c.1 ∈ g.is ∧ iv c.2 = w c.1) :
    ∃ σ' ρ', (σ', ρ') ∈ matchEqGuards registry.theory acs false defs n g.xs g.is capped g.eqs
        σ ρ ∧
      BindsAt registry own tv θ σ' ∧ (∀ c ∈ ρ', c.1 ∈ g.is ∧ iv c.2 = w c.1) ∧
      Bindings.Sub σ σ' ∧ (∀ x ∈ g.xs, (σ'.lookup x).isSome = true) ∧
      ∀ i ∈ g.is, ρ'.any (·.1 == i) = true := by
  obtain ⟨σ', ρ', hm, h1, h2, h3, h4, h5⟩ := mem_matchEqGuards_of_bind (acs := acs)
    (defs := defs) (n := n) (capped := capped) hT hfaith hθ g.eqs σ ρ
    ((eqsBind_of_guardedOf hg).mono (fun y hyx hy => hbm y hy hyx) fun i hi hb => hbt i hb hi)
    hsides hhold hfree hσ hρ
  obtain ⟨hbM, hbT, -⟩ := binders_of_guardedOf hg
  refine ⟨σ', ρ', hm, h1, h2, h3, fun x hx => ?_, fun i hi => ?_⟩
  · rcases hbM x hx with h | h
    · exact h3.isSome (hbm x h hx)
    · obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp h
      exact (h5 e he).terms x hxe hx
  · rcases hbT i hi with h | h
    · exact any_fst_of_sub h4 (hbt i h hi)
    · obtain ⟨e, he, hie⟩ := List.mem_flatMap.mp h
      exact (h5 e he).slots i hie hi

end GuardedEqs

/-! ## The patterns of a leaf -/

section Patterns

/-- Peeling a formula's universals keeps its term patterns. -/
theorem formulaArgs_peelAllAux :
    ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId),
      formulaArgs (φ.peelAllAux xs is).2.2 = formulaArgs φ := by
  intro φ
  induction φ with
  | allM s x b ih =>
      intro xs is
      cases s with
      | msg => exact ih _ _
      | fresh | pub => rfl
  | allT i b ih => intro xs is; exact ih _ _
  | _ => intro xs is; rfl

/-- The term patterns of a disjunct are the formula's. -/
theorem formulaArgs_of_mem_disjuncts :
    ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts → ∀ p ∈ formulaArgs d, p ∈ formulaArgs φ
  | .or a b, d, hd, p, hp => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [formulaArgs, List.mem_append]
      rcases hd with hd | hd
      · exact .inl (formulaArgs_of_mem_disjuncts hd p hp)
      · exact .inr (formulaArgs_of_mem_disjuncts hd p hp)
  | .tt, d, hd, p, hp | .ff, d, hd, p, hp | .atom _ _, d, hd, p, hp | .and _ _, d, hd, p, hp
  | .allM _ _ _, d, hd, p, hp | .exM _ _ _, d, hd, p, hp | .allT _ _, d, hd, p, hp
  | .exT _ _, d, hd, p, hp => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd
      exact hp

/-- Peeling a formula's universals keeps its variables. -/
theorem termMetas_peelAllAux :
    ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId),
      ∀ m ∈ (φ.peelAllAux xs is).2.2.termMetas, m ∈ φ.termMetas := by
  intro φ
  induction φ with
  | allM s x b ih =>
      intro xs is
      cases s with
      | msg => exact ih _ _
      | fresh | pub => exact fun _ h => h
  | allT i b ih => intro xs is; exact ih _ _
  | _ => intro xs is m h; exact h

/-- The variables of a disjunct are the formula's. -/
theorem termMetas_of_mem_disjuncts :
    ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts → ∀ m ∈ d.termMetas, m ∈ φ.termMetas
  | .or a b, d, hd, m, hm => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append]
      rcases hd with hd | hd
      · exact .inl (termMetas_of_mem_disjuncts hd m hm)
      · exact .inr (termMetas_of_mem_disjuncts hd m hm)
  | .tt, d, hd, m, hm | .ff, d, hd, m, hm | .atom _ _, d, hd, m, hm | .and _ _, d, hd, m, hm
  | .allM _ _ _, d, hd, m, hm | .exM _ _ _, d, hd, m, hm | .allT _ _, d, hd, m, hm
  | .exT _ _, d, hd, m, hm => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd
      exact hm

/-- The arguments of an action after the definitions are the action's after them. -/
theorem actionArgs_resolveAct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    ∀ A : GActionPattern Sig,
      actionArgs (resolveAct defs n A) = (actionArgs A).map (resolveN defs n)
  | .Fresh _ | .K _ | .KU _ | .ProtoAction _ _ => rfl

/-- The variables of an action are its arguments'. -/
theorem GActionPattern.metas_eq_actionArgs :
    ∀ A : GActionPattern Sig, A.metas = (actionArgs A).flatMap GTermPattern.metas
  | .Fresh _ | .K _ | .KU _ => by simp [actionArgs]
  | .ProtoAction _ _ => rfl

/-- An argument of an action without destructors has none. -/
theorem actionArgs_constructorOnly {A : GActionPattern Sig} (h : A.constructorOnly = true) :
    ∀ p ∈ actionArgs A, p.constructorOnly = true := by
  cases A <;> simp_all [actionArgs]

/-- An argument of an action that writes names only writes names only. -/
theorem actionArgs_namesOnly' {A : GActionPattern Sig} (h : A.namesOnly = true) :
    ∀ p ∈ actionArgs A, p.namesOnly = true := by
  cases A <;> simp_all [actionArgs]

/-- An observation of a context is an observed action of it. -/
theorem mem_of_observedList {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (h : (A, s) ∈ observedList ctx) : Constraint.formula (.atom true (.action A s)) ∈ ctx := by
  obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp h
  split at hcs
  · cases hcs
    exact hc
  · cases hcs

/-- The bindings of the variables `xs` bind a variable of `xs` as the bindings do. -/
theorem lookup_filter_of_mem {xs : List TermMetaId} {x : TermMetaId} (hx : x ∈ xs) :
    ∀ σ : Bindings Sig, Bindings.lookup (σ.filter fun b => xs.contains b.1) x = σ.lookup x
  | [] => rfl
  | (k, v) :: σ => by
      rw [List.filter_cons]
      by_cases hk : xs.contains k = true
      · simp only [hk, ↓reduceIte, Bindings.lookup_cons, lookup_filter_of_mem hx σ]
      · have : k ≠ x := fun h => hk (by subst h; exact List.contains_iff_mem.mpr hx)
        simp only [hk, Bool.false_eq_true, ↓reduceIte, lookup_filter_of_mem hx σ,
          Bindings.lookup_cons, this]

/-- A list of variables bound each to a pattern of its own binds each of them so. -/
theorem lookup_map_pair (f : TermMetaId → Sig.GTermPattern) {y : TermMetaId} :
    ∀ L : List TermMetaId, y ∈ L →
      Bindings.lookup (L.map fun y => (y, f y)) y = some (f y)
  | [], h => absurd h List.not_mem_nil
  | z :: L, h => by
      rw [List.map_cons, Bindings.lookup_cons]
      by_cases hz : z = y
      · subst hz
        simp
      · simp only [hz, ↓reduceIte]
        exact lookup_map_pair f L ((List.mem_cons.mp h).resolve_left (Ne.symm hz))

/-- **A pattern a substitution leaves alone has each variable left alone.** -/
theorem metaVar_of_subst_eq_self {θ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, p.subst θ = p → ∀ m ∈ p.metas, θ m = .metaVar m := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h m' hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      simpa using h
  | fresh _ | const _ => intro _ m hm; simp at hm
  | func f args ih =>
      intro h m hm
      simp only [GTermPattern.subst_func, GTermPattern.func.injEq, true_and] at h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hm⟩ := hm
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have h2 := congrArg (fun l => l[k]?) h
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
        Option.some.injEq] at h2
      exact ih _ ha h2 m hm

/-- A variable of what the definitions resolve a pattern to is the pattern's, or a definition's. -/
theorem mem_metas_resolveN {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ (k : Nat) (p : Sig.GTermPattern) {m : TermMetaId}, m ∈ (resolveN defs k p).metas →
      m ∈ p.metas ∨ ∃ d ∈ defs, m ∈ d.2.metas
  | 0, _, _, h => .inl h
  | k + 1, p, m, h => by
      simp only [resolveN] at h
      split at h
      · exact .inl h
      · rcases mem_metas_resolveN k _ h with h | h
        · obtain ⟨m', hm', hm⟩ := exists_of_mem_metas_subst (defsSubst defs) p h
          unfold defsSubst at hm
          split at hm
          · rename_i d hd
            exact .inr ⟨d, List.mem_of_find?_eq_some hd, hm⟩
          · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
            subst hm
            exact .inl hm'
        · exact .inr h

/-- A definition read off an equation is one of its sides. -/
theorem orientWith_side {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (h : orientWith defs e = some d) : d.2 = e.1 ∨ d.2 = e.2 := by
  obtain ⟨l, r⟩ := e
  unfold orientWith at h
  split at h
  · rename_i heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    split_ifs at h <;> cases h <;> simp
  · rename_i heq
    cases h
    simp only [Prod.mk.injEq] at heq
    exact .inr heq.2.symm
  · rename_i heq
    cases h
    simp only [Prod.mk.injEq] at heq
    exact .inl heq.1.symm
  · cases h

/-- The parts an equation is split into along argument-wise heads keep a property of patterns that
their arguments keep. -/
theorem alignArgwise_of (P : Sig.GTermPattern → Prop)
    (hP : ∀ f as, P (.func f as) → ∀ a ∈ as, P a) (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), P l → P r →
      ∀ e ∈ alignArgwise argwise n l r, P e.1 ∧ P e.2
  | 0, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_singleton] at he
      subst he
      exact ⟨hl, hr⟩
  | n + 1, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hl, hr⟩
      · split at he
        · rename_i f as g bs
          split at he
          · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
            have hpa := List.of_mem_zip hp
            exact alignArgwise_of P hP argwise n p.1 p.2 (hP f as hl _ hpa.1)
              (hP g bs hr _ hpa.2) e he
          · simp at he
        · simp at he

/-- **The definitions of a context keep a property of the sides of its equations** that their
arguments keep: a definition is a part of an equation (`orientWith_side`). -/
theorem ctxDefs_of (T : GTheory Sig) {ctx : Ctx Sig} (P : Sig.GTermPattern → Prop)
    (hP : ∀ f as, P (.func f as) → ∀ a ∈ as, P a)
    (h : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx → P a ∧ P b) :
    ∀ d ∈ ctxDefs T ctx, P d.2 := by
  have hpairs : ∀ e ∈ (ctxEqPairs T ctx).reverse, P e.1 ∧ P e.2 := by
    intro e he
    rw [List.mem_reverse] at he
    unfold ctxEqPairs at he
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    split at he
    · rename_i a b
      obtain ⟨ha, hb⟩ := h a b hc
      exact alignArgwise_of P hP T.argwise _ a b ha hb e he
    · simp at he
  unfold ctxDefs
  generalize (ctxEqPairs T ctx).reverse = es at hpairs
  suffices ∀ (es : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (∀ e ∈ es, P e.1 ∧ P e.2) → (∀ d ∈ defs, P d.2) →
      ∀ d ∈ es.foldl addDef defs, P d.2 from this es [] hpairs (by simp)
  intro es
  induction es with
  | nil => intro defs _ hd; exact hd
  | cons e es ih =>
      intro defs hes hd
      refine ih _ (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro d hdm
      unfold addDef at hdm
      split at hdm
      · exact hd d hdm
      · rename_i d' hor
        split_ifs at hdm
        · exact hd d hdm
        · rcases List.mem_cons.mp hdm with rfl | hdm
          · rcases orientWith_side hor with h1 | h1
            · rw [h1]; exact (hes e List.mem_cons_self).1
            · rw [h1]; exact (hes e List.mem_cons_self).2
          · exact hd d hdm

end Patterns

/-- A variable of an equation guard between messages is a variable of the guard. -/
theorem mem_toTrace_termMetas_of_eqTermMetas {e : FormulaAtom Sig} {y : TermMetaId}
    (h : y ∈ eqTermMetas e) : y ∈ e.toTrace.termMetas := by
  cases e with
  | mEq s t => simpa [eqTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas] using h
  | _ => simp [eqTermMetas] at h

/-- **The saturation binds a free variable of a guard to what the definitions resolve it to**
(`guardFree`). -/
theorem lookup_guardFree {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {g : Guarded Sig} {y : TermMetaId}
    (hy : y ∈ g.guards.flatMap (fun p => p.1.metas) ++ g.eqs.flatMap (·.toTrace.termMetas))
    (hyx : y ∉ g.xs) : (guardFree defs n g).lookup y = some (resolveN defs n (.metaVar y)) := by
  unfold guardFree
  exact lookup_map_pair _ _ (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hy, by simpa using hyx⟩))

/-! ## What is left, and the match -/

section Read

variable {registry : GRuleRegistry Sig}

/-- **The leaf observes the action of each action guard of `g` at the values `v`, `w` of its
binders**: at the slot `slot` gives the guard's binder, of the binder's time point, the leaf
observes an action whose value under `tv` is the guard's action under the guards' valuation. -/
def GuardsObservedAt (T : GTheory Sig) (own : Ctx Sig) (g : Guarded Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat)
    (slot : TimeMetaId → TimeMetaId) : Prop :=
  ∀ p ∈ g.guards, iv (slot p.2) = w p.2 ∧ ∃ A, (A, slot p.2) ∈ observedList own ∧
    A.evalT T tv = p.1.evalT T (guardVal T g.xs tv v)

/-- **A match the saturation reads at the values `v`, `w` of the binders of `g`**, in the context
`own`: a run of the guards' matcher through the context's observations (`RealRun`), from the
guards' free variables bound to their values (`guardFree`), extended to the equation guards
(`matchEqGuards`), at bindings that apply no destructor and have the values `v` at the message
binders and `w` at the time binders.  The part of `MatchRead` that does not read the checker. -/
def MatchAt (registry : GRuleRegistry Sig) (own : Ctx Sig) (g : Guarded Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (v : TermMetaId → Sig.GTerm)
    (w : TimeMetaId → Nat) (σ₁ σ : Bindings Sig) (ρ₁ ρ : List (TimeMetaId × TimeMetaId)) : Prop :=
  RealRun (ObsReal own (ctxDefs registry.theory own) ((ctxDefs registry.theory own).length + 1))
      g.guards (guardFree (ctxDefs registry.theory own)
        ((ctxDefs registry.theory own).length + 1) g) [] σ₁ ρ₁ ∧
    (σ, ρ) ∈ matchEqGuards registry.theory (Thunk.mk fun _ => acSymbols registry.theory) false
      (ctxDefs registry.theory own) ((ctxDefs registry.theory own).length + 1) g.xs g.is true
      g.eqs σ₁ ρ₁ ∧
    (σ.filter fun b => g.xs.contains b.1).all (·.2.constructorOnly) = true ∧
    (∀ x ∈ g.xs, registry.theory.normTerm
      ((instSubst g.xs (σ.filter fun b => g.xs.contains b.1) x).eval tv) =
        registry.theory.normTerm (v x)) ∧
    ∀ i ∈ g.is, iv (instSlots g.is ρ i) = w i

/-- **The checker reads the instance of the guarded universal `φ` at the bindings `σ`, `ρ`**, as
the saturation's test of a useful instance reads it: it accepts the instance (`instantiateE`), no
action guard is left in the residual, and it refutes each equation guard (`refutedIn`).  The part
of `MatchRead` that reads the checker. -/
def InstanceRead (registry : GRuleRegistry Sig) (own : Ctx Sig) (φ : NNFFormula Sig)
    (g : Guarded Sig) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) : Prop :=
  ∃ ψ, instantiateE registry (ctxDefs registry.theory own)
      ((ctxDefs registry.theory own).length + 1) own φ (σ.filter fun b => g.xs.contains b.1) ρ =
        some ψ ∧
    (g.guards.all fun (G, i) => !ψ.disjuncts.contains (.atom false
      (.action (G.subst (instSubst g.xs (σ.filter fun b => g.xs.contains b.1)))
        (instSlots g.is ρ i)))) = true ∧
    (g.eqs.all fun a => refutedIn registry (ctxDefs registry.theory own)
      ((ctxDefs registry.theory own).length + 1) own ((NNFFormula.atom false a).subst
        (instSubst g.xs (σ.filter fun b => g.xs.contains b.1)) (instSlots g.is ρ))) = true

/-- A match the saturation reads at which the checker reads the instance is one `MatchRead` asks
for. -/
theorem matchRead_of_matchAt {own : Ctx Sig} {φ : NNFFormula Sig} {g : Guarded Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {v : TermMetaId → Sig.GTerm}
    {w : TimeMetaId → Nat} {σ₁ σ : Bindings Sig} {ρ₁ ρ : List (TimeMetaId × TimeMetaId)}
    (hm : MatchAt registry own g tv iv v w σ₁ σ ρ₁ ρ) (hi : InstanceRead registry own φ g σ ρ) :
    MatchRead registry own φ g tv iv v w := by
  obtain ⟨hrun, hmem, hco, hagM, hagT⟩ := hm
  obtain ⟨ψ, hinst, hgu, heqs⟩ := hi
  exact ⟨σ₁, σ, ρ₁, ρ, ψ, hrun, hmem, hco, hinst, hgu, heqs, hagM, hagT⟩

/-- **What is left of the saturation's reading of a match** of the guarded universal `φ` (its
guards `g`) at the values `v`, `w` of its binders, in the context `own`:
* the leaf observes the action of each action guard, at a slot of the guard's time point, one slot
  for each binder (`GuardsObservedAt`);
* the checker reads the instance at every match the saturation reads at those slots
  (`InstanceRead`): it captures no variable, and the checker refutes each guard.
The match itself is proved (`matchRead_of_guardsLeft`), whatever the order of the equation
guards. -/
def GuardsLeft (registry : GRuleRegistry Sig) (own : Ctx Sig) (φ : NNFFormula Sig)
    (g : Guarded Sig) (tv : Sig.TermValuation) (iv : TimeValuation) (v : TermMetaId → Sig.GTerm)
    (w : TimeMetaId → Nat) : Prop :=
  ∃ slot : TimeMetaId → TimeMetaId,
    GuardsObservedAt registry.theory own g tv iv v w slot ∧
    ∀ σ₁ σ ρ₁ ρ, MatchAt registry own g tv iv v w σ₁ σ ρ₁ ρ → (∀ b ∈ ρ₁, b.2 = slot b.1) →
      InstanceRead registry own φ g σ ρ

/-- **The saturation reads a match of a guarded universal of a leaf at the values of its binders at
which its guards hold** (`MatchRead`), where what is left of it holds (`GuardsLeft`), at a leaf
that writes names only as concrete terms and applies no destructor, where the construction's
names are faithful, over a structural carrier, under a valuation `tv` that gives each variable of
the leaf the construction's value.
* The guards' free variables are bound to what the leaf's definitions resolve them to
  (`guardFree`), patterns the matcher may bind, with their values.
* Each action guard has the value of an observation of the leaf, after the definitions, at the
  slot of its binder (`GuardsObservedAt`), so the guards' matcher runs through these observations
  (`realRun_of_observed`).
* The matcher extends the run to the equation guards, whatever their order, and binds every
  binder, at its value (`mem_matchEqGuards_of_guardedOf`); and the checker reads the instance
  there (`GuardsLeft`). -/
theorem matchRead_of_guardsLeft {X : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {dt : GDetailedTrace Sig} {φ : NNFFormula Sig} {g : Guarded Sig}
    {v : TermMetaId → Sig.GTerm} {w : TimeMetaId → Nat}
    (hT : registry.theory.constructorStructural = true) (hnames : NamesOnly X)
    (hnd : NoDestructor X) (hfaith : OpenNamesFaithful registry (readCtx X))
    (htv : ∀ m ∈ X.flatMap Constraint.termMetas, tv m = valuation registry (readCtx X) m)
    (hφ : Constraint.formula φ ∈ readCtx X) (hg : guardedOf φ = some g)
    (hhold : GuardsHoldAt registry.theory dt g tv iv v w)
    (hleft : GuardsLeft registry (readCtx X) φ g tv iv v w) :
    MatchRead registry (readCtx X) φ g tv iv v w := by
  obtain ⟨slot, hobs, hread⟩ := hleft
  -- the leaf as the check reads it
  have hnO : NamesOnly (readCtx X) := hnames.expand
  have hdO : NoDestructor (readCtx X) := hnd.expand
  have hown : readCtx (readCtx X) = readCtx X := readCtx_readCtx X
  have hw : ∀ c ∈ readCtx X, ∀ p ∈ constraintArgs c,
      PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) p :=
    fun c hc p hp => patWithin_of_constraintArgs registry hc hp
  have hdefsW : ∀ d ∈ ctxDefs registry.theory (readCtx X),
      PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) d.2 :=
    patWithin_ctxDefs registry.theory fun a b hab =>
      ⟨hw _ hab a (by simp [constraintArgs, formulaArgs]),
        hw _ hab b (by simp [constraintArgs, formulaArgs])⟩
  -- the variables of the leaf's definitions are the leaf's
  have hdefsX : ∀ d ∈ ctxDefs registry.theory (readCtx X), ∀ m ∈ d.2.metas,
      m ∈ X.flatMap Constraint.termMetas := by
    refine ctxDefs_of registry.theory (fun q => ∀ m ∈ q.metas, m ∈ X.flatMap Constraint.termMetas)
      (fun f as h a ha m hm => h m (by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩))
      fun a b hab => ⟨fun m hm => meta_mem_of_formula_mem_readCtx hab (by
        simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm]), fun m hm => meta_mem_of_formula_mem_readCtx hab (by
        simp [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas, hm])⟩
  -- what the leaf's definitions resolve a pattern of the leaf to is one the matcher may bind
  have hres : ∀ p : Sig.GTermPattern, p.namesOnly = true →
      PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) p →
      p.constructorOnly = true → (∀ m ∈ p.metas, m ∈ X.flatMap Constraint.termMetas) →
      Bindable registry (readCtx X) tv (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) p) := by
    intro p hn hpw hc hm
    refine ⟨(ctxDefs_namesOnly registry.theory hnO).resolveN _ p hn,
      patWithin_resolveN hdefsW _ p hpw, hdO.resolveN registry.theory _ hc, fun m hm' => ?_⟩
    have hmX : m ∈ X.flatMap Constraint.termMetas := by
      rcases mem_metas_resolveN _ p hm' with hm' | ⟨d, hd, hm'⟩
      · exact hm m hm'
      · exact hdefsX d hd m hm'
    have hfix : defsSubst (ctxDefs registry.theory (readCtx X)) m = .metaVar m :=
      metaVar_of_subst_eq_self _ (resolveN_fixed (ctxDefs_acyclic _ _) p) m hm'
    rw [htv m hmX]
    simp only [valuation]
    rw [resolveN_of_fixed (q := .metaVar m) (by simpa using hfix)]
    rfl
  -- the guards' valuation
  have hθ := normTerm_guardVal (T := registry.theory) g.xs tv v
  -- the guards and the equation guards of `φ`
  obtain ⟨-, -, -, hgd, hge⟩ := guardedOf_spec hg
  obtain ⟨-, -, hgs⟩ := binders_of_guardedOf hg
  have hdis : ∀ d ∈ φ.peelAll.2.2.disjuncts, d.namesOnly = true ∧ d.constructorOnly = true ∧
      (∀ p ∈ formulaArgs d, PatWithin (openBase registry (readCtx X))
        (usedNames registry (readCtx X)) p) ∧
      ∀ m ∈ d.termMetas, m ∈ X.flatMap Constraint.termMetas := by
    intro d hd
    have hφn : φ.namesOnly = true := hnO _ hφ
    have hφc : φ.constructorOnly = true := hdO _ hφ
    refine ⟨namesOnly_of_mem_disjuncts _ (namesOnly_peelAllAux φ [] [] hφn) d hd,
      constructorOnly_of_mem_disjuncts _ (constructorOnly_peelAllAux φ [] [] hφc) d hd,
      fun p hp => hw _ hφ p ?_, fun m hm => meta_mem_of_formula_mem_readCtx hφ ?_⟩
    · have := formulaArgs_of_mem_disjuncts hd p hp
      rwa [NNFFormula.peelAll, formulaArgs_peelAllAux] at this
    · exact termMetas_peelAllAux φ [] [] m (termMetas_of_mem_disjuncts hd m hm)
  have hguard : ∀ p ∈ g.guards, p.1.namesOnly = true ∧ p.1.constructorOnly = true ∧
      (∀ q ∈ actionArgs p.1, PatWithin (openBase registry (readCtx X))
        (usedNames registry (readCtx X)) q) ∧ ∀ m ∈ p.1.metas, m ∈ X.flatMap Constraint.termMetas :=
    fun p hp => by
      obtain ⟨hn, hc, hpw, hm⟩ := hdis _ (hgd p hp)
      exact ⟨hn, hc, fun q hq => hpw q hq, fun m hm' => hm m (by
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas] using hm')⟩
  have heqg : ∀ e ∈ g.eqs, (∀ q ∈ eqSides e, q.namesOnly = true ∧
      PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) q ∧
        q.constructorOnly = true) ∧ ∀ m ∈ e.toTrace.termMetas, m ∈ X.flatMap Constraint.termMetas :=
    fun e he => by
      obtain ⟨hn, hc, hpw, hm⟩ := hdis _ (hge e he)
      refine ⟨fun q hq => ?_, fun m hm' => hm m (by
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using hm')⟩
      cases e with
      | mEq s t =>
          simp only [NNFFormula.namesOnly, NNFFormula.constructorOnly, FormulaAtom.toTrace,
            NNFFormula.allConcrete, TraceFormula.allConcrete, TraceFormula.constructorOnly,
            Bool.and_eq_true] at hn hc
          simp only [eqSides, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨hn.1, hpw _ (by simp [formulaArgs]), hc.1⟩
          · exact ⟨hn.2, hpw _ (by simp [formulaArgs]), hc.2⟩
      | _ => simp [eqSides] at hq
  -- the guards' free variables, bound to what the definitions resolve them to
  have hGF : BindsAt registry (readCtx X) tv (guardVal registry.theory g.xs tv v)
      (guardFree (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) g) := by
    intro b hb
    simp only [guardFree, List.mem_map] at hb
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨hyin, hyx⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hy)
    have hyX : y ∈ X.flatMap Constraint.termMetas := by
      rcases List.mem_append.mp hyin with hyin | hyin
      · obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp hyin
        exact (hguard p hp).2.2.2 y hyp
      · obtain ⟨e, he, hye⟩ := List.mem_flatMap.mp hyin
        exact (heqg e he).2 y hye
    refine ⟨hres (.metaVar y) rfl ⟨Nat.zero_le _, by simp [patConsts]⟩ rfl (by simpa using hyX),
      ?_⟩
    have hyx' : y ∉ g.xs := by simpa using hyx
    simp only [guardVal, overM, hyx', ↓reduceIte]
    rw [htv y hyX, normTerm_eq_of_constructorOnly hT _ (valuation_constructorOnly hdO y)]
    rfl
  -- the observations of the action guards, after the definitions, have the guards' values
  have hobs' : ∀ p ∈ g.guards, ∃ A, (A, slot p.2) ∈ observedList (readCtx (readCtx X)) ∧
      (∀ a ∈ actionArgs (resolveAct (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) A), Bindable registry (readCtx X) tv a) ∧
      p.1.eval (guardVal registry.theory g.xs tv v) =
        (resolveAct (ctxDefs registry.theory (readCtx X))
          ((ctxDefs registry.theory (readCtx X)).length + 1) A).eval
            (openNames registry (readCtx X)) := by
    intro p hp
    obtain ⟨-, A, hA, hAv⟩ := hobs p hp
    have hAc := mem_of_observedList hA
    have hAn : A.namesOnly = true := hnO _ hAc
    have hAd : A.constructorOnly = true := hdO _ hAc
    have hAX : ∀ m ∈ A.metas, m ∈ X.flatMap Constraint.termMetas := fun m hm =>
      meta_mem_of_formula_mem_readCtx hAc (by
        simpa [Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.termMetas] using hm)
    refine ⟨A, by rw [hown]; exact hA, ?_, ?_⟩
    · rw [actionArgs_resolveAct]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact hres a₀ (actionArgs_namesOnly' hAn a₀ ha₀)
        (hw _ hAc a₀ (by simpa [constraintArgs, formulaArgs] using ha₀))
        (actionArgs_constructorOnly hAd a₀ ha₀) fun m hm => hAX m (by
          rw [GActionPattern.metas_eq_actionArgs]
          exact List.mem_flatMap.mpr ⟨a₀, ha₀, hm⟩)
    · have hvn : ∀ m, registry.theory.normTerm (valuation registry (readCtx X) m) =
          valuation registry (readCtx X) m := fun m =>
        normTerm_eq_of_constructorOnly hT _ (valuation_constructorOnly hdO m)
      rw [← evalT_eq_eval_of_constructorOnly hT hθ p.1 (hguard p hp).2.1, ← hAv,
        GActionPattern.evalT_congr registry.theory A (fun m hm => htv m (hAX m hm)),
        evalT_eq_eval_of_constructorOnly hT hvn A hAd]
      exact act_eval_valuation registry (readCtx X) A
  -- the run of the action guards
  obtain ⟨σ₁, ρ₁, hrun, hσ₁, hs₁, hb₁, hρ₁, hany₁, -⟩ := realRun_of_observed (tv := tv) hfaith
    g.guards _ [] (fun p hp => ⟨(hguard p hp).1, (hguard p hp).2.2.1⟩) hobs' hGF (by simp)
  have hslot : ∀ b ∈ ρ₁, b.2 = slot b.1 := fun b hb => by
    rcases hρ₁ b hb with hb | ⟨p, -, rfl⟩
    · cases hb
    · rfl
  have hρ₁' : ∀ b ∈ ρ₁, b.1 ∈ g.is ∧ iv b.2 = w b.1 := fun b hb => by
    rcases hρ₁ b hb with hb | ⟨p, hp, rfl⟩
    · cases hb
    · exact ⟨hgs p hp, (hobs p hp).1⟩
  -- the equation guards, whatever their order: every binder is bound, at its value
  obtain ⟨σ, ρ, hmem, hσ, hρ, -, hallM, hallT⟩ := mem_matchEqGuards_of_guardedOf
    (own := readCtx X) (tv := tv) (acs := Thunk.mk fun _ => acSymbols registry.theory)
    (defs := ctxDefs registry.theory (readCtx X))
    (n := (ctxDefs registry.theory (readCtx X)).length + 1) (capped := true) hT hfaith hθ hg
    (fun e he => (heqg e he).1) hhold.2
    (fun e he y hy hyx => hs₁.isSome (by
      rw [lookup_guardFree (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨e, he, mem_toTrace_termMetas_of_eqTermMetas hy⟩)) hyx]
      rfl))
    (fun y hy _ => by
      obtain ⟨p, hp, hyp⟩ := List.mem_flatMap.mp hy
      exact hb₁ p hp y hyp)
    (fun i hi _ => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact hany₁ p hp) hσ₁ hρ₁'
  have hMA : MatchAt registry (readCtx X) g tv iv v w σ₁ σ ρ₁ ρ := by
    refine ⟨hrun, hmem, ?_, fun x hx => ?_, fun i hi => ?_⟩
    · exact List.all_eq_true.mpr fun b hb => (hσ b (List.mem_of_mem_filter hb)).1.ctor
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hallM x hx)
      have hsub : instSubst g.xs (σ.filter fun b => g.xs.contains b.1) x = r := by
        simp only [instSubst, hx, ↓reduceIte, Bindings.toSubst]
        rw [lookup_filter_of_mem hx, hr]
        rfl
      obtain ⟨hrB, hrv⟩ := hσ _ (Bindings.mem_of_lookup hr)
      rw [hsub, hrB.eval_eq, hrv]
      simp [guardVal, overM, hx, registry.theory.normTerm_idempotent]
    · have hk : (!g.is.contains i || ρ.any (·.1 == i)) = true := by simp [hallT i hi]
      rw [show instSlots g.is ρ i = lookupSlot ρ i by simp [instSlots, hi], iv_lookupSlot hρ hk]
      simp [overT, hi]
  exact matchRead_of_matchAt hMA (hread σ₁ σ ρ₁ ρ hMA hslot)

end Read

end Tamalean.Core.Refutation.SolvedForm
