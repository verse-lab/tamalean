import Tamalean.Core.Search.UniversalsHold
import Tamalean.Core.Search.Invariant.NamesOnly
import Tamalean.Core.Search.Invariant.GuardSim
import Tamalean.Core.Search.Resolution

/-!
# The saturation reads a match at the values of a universal's guards

A guarded universal of a solved leaf holds on the built trace where the saturation reads a match
at every value of its binders at which its guards hold (`MatchRead`, `UniversalsHold.lean`).  A
match the saturation reads is a run of a syntactic matcher: each action guard against an
observation of the leaf, after its definitions (`findGuardMatch`, `matchActionPat`), then each
equation guard in turn (`matchEqGuards`).  This file proves that the matcher finds the match at
the binders' values, where the leaf observes each action guard's action at a slot of the guard's
time point, and the equation guards bind the binders in their order (`matchRead_of_guardsLeft`).
What is left of `MatchRead` is then stated by `GuardsLeft`.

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
* **The equation guards.**  Where each equation guard has a side whose binders are bound when the
  matcher reads it (`Guarded.eqsOrdered`), the matcher matches the other side against the bound
  side's value, or binds a slot to the bound slot's (`mem_matchEqGuards_of_ordered`).  Every
  binder of a guarded universal is in an action guard or an equation guard
  (`binders_of_guardedOf`), so the match binds them all.

`Search.guardedOf` reads a universal as guarded where one pass over its equations fixes every
binder, and that pass skips an equation neither side of which is fixed yet; the matcher returns no
match there.  So `Guarded.eqsOrdered` fails, and `MatchRead` with it, for the universal
`∀x y z #i. ¬B(x) @ #i ∨ y ≠ z ∨ y ≠ x ∨ z ≠ x ∨ …`, whose first equation relates two binders no
guard before it binds (`SolvedGuardOrder` in `Tamalean/Test/Search/SolvedFormulas.lean`).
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
    (hw : PatWithin (openBase registry ctx) (usedNames registry ctx) (.concrete t))
    (m : TermMetaId) : openNames registry ctx m ≠ t := by
  intro h
  rcases openNames_cases registry ctx m with ⟨c, hc⟩ | hc
  · rw [hc] at h
    subst h
    exact hfaith.2 m c hc (hw.2 c (by simp [patConsts, termConsts]))
  · rw [hc] at h
    subst h
    have := hw.1
    simp only [GTermPattern.freshCeil, GTerm.freshCeil] at this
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
      | concrete t => exact absurd h (openNames_ne_of_within hfaith hqw m)
      | func g bs =>
          simp only [GTermPattern.eval_metaVar, GTermPattern.eval_func] at h
          exact absurd h (openNames_ne_func m g _)
  | concrete t =>
      intro q hp _ hpw _ h
      cases q with
      | metaVar m' => exact absurd h.symm (openNames_ne_of_within hfaith hpw m')
      | concrete t' =>
          simp only [GTermPattern.eval_concrete] at h
          rw [h]
      | func g bs =>
          simp only [GTermPattern.eval_concrete, GTermPattern.eval_func] at h
          subst h
          simp [GTerm.isName] at hp
  | func f args ih =>
      intro q hp hq hpw hqw h
      cases q with
      | metaVar m' =>
          simp only [GTermPattern.eval_metaVar, GTermPattern.eval_func] at h
          exact absurd h.symm (openNames_ne_func m' f _)
      | concrete t' =>
          simp only [GTermPattern.eval_concrete, GTermPattern.eval_func] at h
          subst h
          simp [GTerm.isName] at hq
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
  | concrete t => intro h; exact normTerm_eq_of_constructorOnly hT t h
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
  | concrete t => intro hn hw hc _; exact ⟨hn, hw, hc, by simp⟩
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
  | concrete t =>
      intro a σ hG hGw ha hσ h
      have he : GTermPattern.concrete t = a :=
        eq_of_eval_openNames hfaith _ a hG ha.names hGw ha.within (by simpa using h)
      subst he
      exact ⟨σ, by simp [matchTermPat], hσ, Bindings.Sub.refl σ, by simp⟩
  | func f gs ih =>
      intro a σ hG hGw ha hσ h
      cases a with
      | metaVar m =>
          simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar] at h
          exact absurd h.symm (openNames_ne_func m f _)
      | concrete t =>
          simp only [GTermPattern.eval_func, GTermPattern.eval_concrete] at h
          subst h
          have := ha.names
          simp [GTerm.isName] at this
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

/-- Every binder of the pattern, among `xs`, is among `bm`. -/
def sideBound (xs bm : List TermMetaId) (p : Sig.GTermPattern) : Bool :=
  p.metas.all fun y => !xs.contains y || bm.contains y

/-- The slot is among `bt`, where it is one of the binders `is`. -/
def slotBound (is bt : List TimeMetaId) (i : TimeMetaId) : Bool :=
  !is.contains i || bt.contains i

/-- **Each equation guard of `es` has a side whose binders are bound when the matcher reads it**:
among the binders `bm` and `bt` bound before `es`, or among those of the equation guards of `es`
before it. -/
def eqsOrderedFrom (xs : List TermMetaId) (is : List TimeMetaId) :
    List TermMetaId → List TimeMetaId → List (FormulaAtom Sig) → Bool
  | _, _, [] => true
  | bm, bt, .mEq s t :: es =>
      (sideBound xs bm s || sideBound xs bm t) &&
        eqsOrderedFrom xs is (bm ++ s.metas ++ t.metas) bt es
  | bm, bt, .tEq i j :: es =>
      (slotBound is bt i || slotBound is bt j) && eqsOrderedFrom xs is bm (bt ++ [i, j]) es
  | bm, bt, .action _ _ :: es | bm, bt, .tLt _ _ :: es => eqsOrderedFrom xs is bm bt es

/-- **The equation guards of a guarded universal bind its binders in their order**: each has a side
whose binders the action guards bind, or the equation guards before it.  The saturation's matcher
reads the equation guards in that order (`matchEqGuards`) and returns no match at one both of
whose sides have a binder still unbound.  `guardedOf` reads a universal as guarded where one pass
over its equations fixes every binder; the pass skips such an equation, and the equations after
it can fix its binders.  So a guarded universal can fail this: `∀x y z #i. ¬B(x) @ #i ∨ y ≠ z ∨
y ≠ x ∨ z ≠ x ∨ …` does, whose first equation relates two binders no guard before it binds
(`SolvedGuardOrder` in `Tamalean/Test/Search/SolvedFormulas.lean`). -/
def _root_.Tamalean.Core.Refutation.Search.Guarded.eqsOrdered (g : Guarded Sig) : Bool :=
  eqsOrderedFrom g.xs g.is (g.guards.flatMap (·.1.metas)) (g.guards.map (·.2)) g.eqs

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
theorem matchEqGuards_mEq_bound {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {es : List (FormulaAtom Sig)}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false) :
    matchEqGuards T acs modE defs n xs is capped (.mEq s t :: es) σ ρ =
      matchEqGuards T acs modE defs n xs is capped es σ ρ := by
  simp only [matchEqGuards, hs, ht, Bool.not_false, Bool.and_self, ↓reduceIte]

/-- The matcher at an equation guard whose left side has its binders bound and whose right side
has one still unbound: it matches the right side against the left side's value. -/
theorem matchEqGuards_mEq_right {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {es : List (FormulaAtom Sig)}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true) :
    matchEqGuards T acs false defs n xs is capped (.mEq s t :: es) σ ρ =
      (((matchTermPat t (s.subst σ.toSubst) σ).toList ++
        (matchTermPat t (resolveN defs n (s.subst σ.toSubst)) σ).toList).eraseDups).flatMap
          fun σ' => matchEqGuards T acs false defs n xs is capped es σ' ρ := by
  simp only [matchEqGuards, hs, ht, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- The matcher at an equation guard whose right side has its binders bound and whose left side
has one still unbound: it matches the left side against the right side's value. -/
theorem matchEqGuards_mEq_left {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {s t : Sig.GTermPattern} {es : List (FormulaAtom Sig)}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hs : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = true)
    (ht : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false) :
    matchEqGuards T acs false defs n xs is capped (.mEq s t :: es) σ ρ =
      (((matchTermPat s (t.subst σ.toSubst) σ).toList ++
        (matchTermPat s (resolveN defs n (t.subst σ.toSubst)) σ).toList).eraseDups).flatMap
          fun σ' => matchEqGuards T acs false defs n xs is capped es σ' ρ := by
  simp only [matchEqGuards, hs, ht, Bool.not_false, Bool.not_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.append_nil]

/-- The matcher at an equation guard between time points. -/
theorem matchEqGuards_tEq {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {i j : TimeMetaId} {es : List (FormulaAtom Sig)}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)} :
    matchEqGuards T acs modE defs n xs is capped (.tEq i j :: es) σ ρ =
      if (!is.contains i || ρ.any (·.1 == i)) && (!is.contains j || ρ.any (·.1 == j)) then
        matchEqGuards T acs modE defs n xs is capped es σ ρ
      else if (!is.contains i || ρ.any (·.1 == i)) then
        matchEqGuards T acs modE defs n xs is capped es σ ((j, lookupSlot ρ i) :: ρ)
      else if (!is.contains j || ρ.any (·.1 == j)) then
        matchEqGuards T acs modE defs n xs is capped es σ ((i, lookupSlot ρ j) :: ρ)
      else [] := by
  rw [matchEqGuards]

/-- **The matcher extends a match to the equation guards that bind their binders in order**
(`eqsOrderedFrom`): at an equation guard `s = t` one side of which has its binders bound, it
matches the other side, if it has a binder still unbound, against the bound side's value
(`matchTermPat_of_eval`): the guard holds, so the two sides have one value; at `#i = #j` one slot
of which is fixed, it binds the other to the slot of the fixed one, which has its time point.  It
binds every binder of the guards, at its value. -/
theorem mem_matchEqGuards_of_ordered (hT : registry.theory.constructorStructural = true)
    (hfaith : OpenNamesFaithful registry own) {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {θ : Sig.TermValuation}
    (hθ : ∀ m, registry.theory.normTerm (θ m) = θ m) {dt : GDetailedTrace Sig}
    {iv : TimeValuation} {w : TimeMetaId → Nat} :
    ∀ (es : List (FormulaAtom Sig)) (bm : List TermMetaId) (bt : List TimeMetaId)
      (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      eqsOrderedFrom xs is bm bt es = true →
      (∀ e ∈ es, ∀ p ∈ eqSides e, p.namesOnly = true ∧
        PatWithin (openBase registry own) (usedNames registry own) p ∧
          p.constructorOnly = true) →
      (∀ e ∈ es, e.evalT registry.theory dt θ (overT is w iv)) →
      (∀ e ∈ es, ∀ y ∈ eqTermMetas e, y ∉ xs → (σ.lookup y).isSome = true) →
      (∀ y ∈ bm, y ∈ xs → (σ.lookup y).isSome = true) →
      (∀ i ∈ bt, i ∈ is → ρ.any (·.1 == i) = true) →
      BindsAt registry own tv θ σ → (∀ b ∈ ρ, b.1 ∈ is ∧ iv b.2 = w b.1) →
      ∃ σ' ρ', (σ', ρ') ∈ matchEqGuards registry.theory acs false defs n xs is capped es σ ρ ∧
        BindsAt registry own tv θ σ' ∧ (∀ b ∈ ρ', b.1 ∈ is ∧ iv b.2 = w b.1) ∧
        (∀ y ∈ bm ++ es.flatMap eqTermMetas, y ∈ xs → (σ'.lookup y).isSome = true) ∧
        ∀ i ∈ bt ++ es.flatMap eqSlots, i ∈ is → ρ'.any (·.1 == i) = true
  | [], bm, bt, σ, ρ, _, _, _, _, hbm, hbt, hσ, hρ =>
      ⟨σ, ρ, by simp [matchEqGuards], hσ, hρ, by simpa using hbm, by simpa using hbt⟩
  | .mEq s t :: es, bm, bt, σ, ρ, hord, hsides, hhold, hfree, hbm, hbt, hσ, hρ => by
      simp only [eqsOrderedFrom, Bool.and_eq_true, Bool.or_eq_true] at hord
      obtain ⟨hside, hord⟩ := hord
      obtain ⟨hsn, hsw, hsc⟩ := hsides _ List.mem_cons_self s (by simp [eqSides])
      obtain ⟨htn, htw, htc⟩ := hsides _ List.mem_cons_self t (by simp [eqSides])
      have hes := fun e he => hsides e (List.mem_cons_of_mem _ he)
      have hhold' := fun e he => hhold e (List.mem_cons_of_mem _ he)
      have hfree' := fun e he => hfree e (List.mem_cons_of_mem _ he)
      -- the guard holds: its sides have one value
      have hst : s.eval θ = t.eval θ := by
        have h := hhold _ List.mem_cons_self
        simp only [FormulaAtom.evalT, GTheory.TermEq] at h
        rwa [normTerm_eval_of_constructorOnly hT hθ s hsc,
          normTerm_eval_of_constructorOnly hT hθ t htc] at h
      -- a side whose binders are bound has none still unbound
      have hcov : ∀ p : Sig.GTermPattern, sideBound xs bm p = true →
          (p.metas.any fun y => xs.contains y && (σ.lookup y).isNone) = false := by
        intro p hp
        refine List.any_eq_false.mpr fun y hy => ?_
        have h := List.all_eq_true.mp hp y hy
        cases hx : xs.contains y
        · simp
        · have hyx : y ∈ xs := List.contains_iff_mem.mp hx
          have hyb : y ∈ bm := by simpa [hyx] using h
          have := hbm y hyb hyx
          simp [Option.isSome_iff_ne_none.mp this]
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
        · exact hfree _ List.mem_cons_self y (by
            rcases hp with rfl | rfl <;> simp [eqTermMetas, hy]) hyx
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
      -- the binders bound after the guard
      have hnext : ∀ σ₁ : Bindings Sig, Bindings.Sub σ σ₁ →
          (∀ y ∈ s.metas ++ t.metas, (σ₁.lookup y).isSome = true) →
          ∀ y ∈ bm ++ s.metas ++ t.metas, y ∈ xs → (σ₁.lookup y).isSome = true := by
        intro σ₁ hs₁ hst₁ y hy hyx
        rw [List.append_assoc, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hs₁.isSome (hbm y hy hyx)
        · exact hst₁ y hy
      have hrest : ∀ (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId)),
          (∀ y ∈ bm ++ s.metas ++ t.metas ++ es.flatMap eqTermMetas, y ∈ xs →
            (σ'.lookup y).isSome = true) →
          (∀ i ∈ bt ++ es.flatMap eqSlots, i ∈ is → ρ'.any (·.1 == i) = true) →
          (∀ y ∈ bm ++ (FormulaAtom.mEq s t :: es).flatMap eqTermMetas, y ∈ xs →
            (σ'.lookup y).isSome = true) ∧
          ∀ i ∈ bt ++ (FormulaAtom.mEq s t :: es).flatMap eqSlots, i ∈ is →
            ρ'.any (·.1 == i) = true := fun σ' ρ' h3 h4 =>
        ⟨fun y hy hyx => h3 y (by simpa [eqTermMetas, List.append_assoc] using hy) hyx,
          fun i hi his => h4 i (by simpa [eqSlots] using hi) his⟩
      cases hsu : (s.metas.any fun y => xs.contains y && (σ.lookup y).isNone) <;>
        cases htu : (t.metas.any fun y => xs.contains y && (σ.lookup y).isNone)
      · -- both sides bound: the matcher leaves the guard to the checker
        obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es
          (bm ++ s.metas ++ t.metas) bt σ ρ hord hes hhold' hfree'
          (hnext σ (Bindings.Sub.refl σ) fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact hall s (.inl rfl) hsu y hy
            · exact hall t (.inr rfl) htu y hy) hbt hσ hρ
        obtain ⟨h3', h4'⟩ := hrest σ' ρ' h3 h4
        exact ⟨σ', ρ', by rw [matchEqGuards_mEq_bound hsu htu]; exact hm, h1, h2, h3', h4'⟩
      · -- `t` has a binder still unbound: the matcher matches it against the value of `s`
        obtain ⟨hq, hqv⟩ := hfixed s (.inl rfl) hsu hsn hsw hsc
        obtain ⟨σ₁, h₁, hσ₁, hs₁, hb₁⟩ := matchTermPat_of_eval hfaith t (s.subst σ.toSubst) σ htn
          htw hq hσ (by rw [hqv, hst])
        obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es
          (bm ++ s.metas ++ t.metas) bt σ₁ ρ hord hes hhold'
          (fun e he y hy hyx => hs₁.isSome (hfree' e he y hy hyx))
          (hnext σ₁ hs₁ fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact hs₁.isSome (hall s (.inl rfl) hsu y hy)
            · exact hb₁ y hy) hbt hσ₁ hρ
        obtain ⟨h3', h4'⟩ := hrest σ' ρ' h3 h4
        refine ⟨σ', ρ', ?_, h1, h2, h3', h4'⟩
        rw [matchEqGuards_mEq_right hsu htu]
        exact List.mem_flatMap.mpr ⟨σ₁, by simp [h₁], hm⟩
      · -- `s` has a binder still unbound: the matcher matches it against the value of `t`
        obtain ⟨hq, hqv⟩ := hfixed t (.inr rfl) htu htn htw htc
        obtain ⟨σ₁, h₁, hσ₁, hs₁, hb₁⟩ := matchTermPat_of_eval hfaith s (t.subst σ.toSubst) σ hsn
          hsw hq hσ (by rw [hqv, hst])
        obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es
          (bm ++ s.metas ++ t.metas) bt σ₁ ρ hord hes hhold'
          (fun e he y hy hyx => hs₁.isSome (hfree' e he y hy hyx))
          (hnext σ₁ hs₁ fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact hb₁ y hy
            · exact hs₁.isSome (hall t (.inr rfl) htu y hy)) hbt hσ₁ hρ
        obtain ⟨h3', h4'⟩ := hrest σ' ρ' h3 h4
        refine ⟨σ', ρ', ?_, h1, h2, h3', h4'⟩
        rw [matchEqGuards_mEq_left hsu htu]
        exact List.mem_flatMap.mpr ⟨σ₁, by simp [h₁], hm⟩
      · -- both sides have a binder still unbound: the order excludes it
        exfalso
        rcases hside with h | h
        · rw [hcov s h] at hsu
          cases hsu
        · rw [hcov t h] at htu
          cases htu
  | .tEq i j :: es, bm, bt, σ, ρ, hord, hsides, hhold, hfree, hbm, hbt, hσ, hρ => by
      simp only [eqsOrderedFrom, Bool.and_eq_true, Bool.or_eq_true] at hord
      obtain ⟨hside, hord⟩ := hord
      have heq : overT is w iv i = overT is w iv j := hhold _ List.mem_cons_self
      have hes := fun e he => hsides e (List.mem_cons_of_mem _ he)
      have hhold' := fun e he => hhold e (List.mem_cons_of_mem _ he)
      have hfree' := fun e he => hfree e (List.mem_cons_of_mem _ he)
      -- a slot `bt` has, or that no binder names, is fixed
      have hfix : ∀ k, slotBound is bt k = true → (!is.contains k || ρ.any (·.1 == k)) = true := by
        intro k hk
        simp only [slotBound, Bool.or_eq_true] at hk ⊢
        rcases hk with hk | hk
        · exact .inl hk
        · cases hki : is.contains k
          · exact .inl rfl
          · exact .inr (hbt k (List.contains_iff_mem.mp hk) (List.contains_iff_mem.mp hki))
      -- a slot fixed stays fixed with one more binding
      have hmono : ∀ (b : TimeMetaId × TimeMetaId) (k : TimeMetaId),
          (!is.contains k || ρ.any (·.1 == k)) = true →
          (!is.contains k || (b :: ρ).any (·.1 == k)) = true := by
        intro b k hk
        simp only [List.any_cons, Bool.or_eq_true] at hk ⊢
        rcases hk with hk | hk
        · exact .inl hk
        · exact .inr (.inr hk)
      -- the slots bound after the guard
      have hbt' : ∀ ρ' : List (TimeMetaId × TimeMetaId), (∀ b ∈ ρ, b ∈ ρ') →
          (!is.contains i || ρ'.any (·.1 == i)) = true →
          (!is.contains j || ρ'.any (·.1 == j)) = true →
          ∀ k ∈ bt ++ [i, j], k ∈ is → ρ'.any (·.1 == k) = true := by
        intro ρ' hsub hi' hj' k hk hkis
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with hk | rfl | rfl
        · obtain ⟨b, hb, hbk⟩ := List.any_eq_true.mp (hbt k hk hkis)
          exact List.any_eq_true.mpr ⟨b, hsub b hb, hbk⟩
        · simpa [hkis] using hi'
        · simpa [hkis] using hj'
      have hrest : ∀ (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId)),
          (∀ y ∈ bm ++ es.flatMap eqTermMetas, y ∈ xs → (σ'.lookup y).isSome = true) →
          (∀ k ∈ bt ++ [i, j] ++ es.flatMap eqSlots, k ∈ is → ρ'.any (·.1 == k) = true) →
          (∀ y ∈ bm ++ (FormulaAtom.tEq i j :: es).flatMap eqTermMetas, y ∈ xs →
            (σ'.lookup y).isSome = true) ∧
          ∀ k ∈ bt ++ (FormulaAtom.tEq i j :: es).flatMap eqSlots, k ∈ is →
            ρ'.any (·.1 == k) = true := fun σ' ρ' h3 h4 =>
        ⟨fun y hy hyx => h3 y (by simpa [eqTermMetas] using hy) hyx,
          fun k hk hkis => h4 k (by simpa [eqSlots, List.append_assoc] using hk) hkis⟩
      cases hi : (!is.contains i || ρ.any (·.1 == i)) <;>
        cases hj : (!is.contains j || ρ.any (·.1 == j))
      · -- neither slot fixed: the order excludes it
        exfalso
        rcases hside with h | h
        · rw [hfix i h] at hi
          cases hi
        · rw [hfix j h] at hj
          cases hj
      · -- `j` fixed: the matcher binds `i` to its slot
        have hiis : i ∈ is := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hi
          exact List.contains_iff_mem.mp hi.1
        have hρ' : ∀ b ∈ (i, lookupSlot ρ j) :: ρ, b.1 ∈ is ∧ iv b.2 = w b.1 := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · refine ⟨hiis, ?_⟩
            rw [iv_lookupSlot hρ hj, ← heq]
            simp [overT, hiis]
          · exact hρ b hb
        obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es bm
          (bt ++ [i, j]) σ _ hord hes hhold' hfree' hbm
          (hbt' _ (fun b hb => List.mem_cons_of_mem _ hb) (by simp) (hmono _ j hj)) hσ hρ'
        obtain ⟨h3', h4'⟩ := hrest σ' ρ' h3 h4
        exact ⟨σ', ρ', by rw [matchEqGuards_tEq, hi, hj]; simpa using hm, h1, h2, h3', h4'⟩
      · -- `i` fixed: the matcher binds `j` to its slot
        have hjis : j ∈ is := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hj
          exact List.contains_iff_mem.mp hj.1
        have hρ' : ∀ b ∈ (j, lookupSlot ρ i) :: ρ, b.1 ∈ is ∧ iv b.2 = w b.1 := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · refine ⟨hjis, ?_⟩
            rw [iv_lookupSlot hρ hi, heq]
            simp [overT, hjis]
          · exact hρ b hb
        obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es bm
          (bt ++ [i, j]) σ _ hord hes hhold' hfree' hbm
          (hbt' _ (fun b hb => List.mem_cons_of_mem _ hb) (hmono _ i hi) (by simp)) hσ hρ'
        obtain ⟨h3', h4'⟩ := hrest σ' ρ' h3 h4
        exact ⟨σ', ρ', by rw [matchEqGuards_tEq, hi, hj]; simpa using hm, h1, h2, h3', h4'⟩
      · -- both slots fixed: the matcher leaves the guard to the checker
        obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es bm
          (bt ++ [i, j]) σ ρ hord hes hhold' hfree' hbm (hbt' ρ (fun b hb => hb) hi hj) hσ hρ
        obtain ⟨h3', h4'⟩ := hrest σ' ρ' h3 h4
        exact ⟨σ', ρ', by rw [matchEqGuards_tEq, hi, hj]; simpa using hm, h1, h2, h3', h4'⟩
  | .action A k :: es, bm, bt, σ, ρ, hord, hsides, hhold, hfree, hbm, hbt, hσ, hρ
  | .tLt k k' :: es, bm, bt, σ, ρ, hord, hsides, hhold, hfree, hbm, hbt, hσ, hρ => by
      obtain ⟨σ', ρ', hm, h1, h2, h3, h4⟩ := mem_matchEqGuards_of_ordered (acs := acs)
          (defs := defs) (n := n) (capped := capped) hT hfaith hθ es bm bt σ ρ
        (by simpa [eqsOrderedFrom] using hord) (fun e he => hsides e (List.mem_cons_of_mem _ he))
        (fun e he => hhold e (List.mem_cons_of_mem _ he))
        (fun e he => hfree e (List.mem_cons_of_mem _ he)) hbm hbt hσ hρ
      exact ⟨σ', ρ', by simpa [matchEqGuards] using hm, h1, h2,
        by simpa [eqTermMetas] using h3, by simpa [eqSlots] using h4⟩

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

end Binders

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
  | concrete t => intro _ m hm; simp at hm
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
* its equation guards bind its binders in their order (`Guarded.eqsOrdered`), which a guarded
  universal can fail;
* the leaf observes the action of each action guard, at a slot of the guard's time point, one slot
  for each binder (`GuardsObservedAt`);
* the checker reads the instance at every match the saturation reads at those slots
  (`InstanceRead`): it captures no variable, and the checker refutes each guard.
The match itself is proved (`matchRead_of_guardsLeft`). -/
def GuardsLeft (registry : GRuleRegistry Sig) (own : Ctx Sig) (φ : NNFFormula Sig)
    (g : Guarded Sig) (tv : Sig.TermValuation) (iv : TimeValuation) (v : TermMetaId → Sig.GTerm)
    (w : TimeMetaId → Nat) : Prop :=
  g.eqsOrdered = true ∧ ∃ slot : TimeMetaId → TimeMetaId,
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
* The equation guards bind the binders in their order (`Guarded.eqsOrdered`), so the matcher
  extends the run to them (`mem_matchEqGuards_of_ordered`).
* Every binder is in a guard (`binders_of_guardedOf`), so the match binds each, at its value; and
  the checker reads the instance there (`GuardsLeft`). -/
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
  obtain ⟨hord, slot, hobs, hread⟩ := hleft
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
  obtain ⟨hbM, hbT, hgs⟩ := binders_of_guardedOf hg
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
  -- the equation guards
  have hord' : eqsOrderedFrom g.xs g.is (g.guards.flatMap fun p => p.1.metas)
      (g.guards.map fun p => p.2) g.eqs = true := hord
  obtain ⟨σ, ρ, hmem, hσ, hρ, hbmF, hbtF⟩ := mem_matchEqGuards_of_ordered (own := readCtx X)
    (tv := tv) (acs := Thunk.mk fun _ => acSymbols registry.theory)
    (defs := ctxDefs registry.theory (readCtx X))
    (n := (ctxDefs registry.theory (readCtx X)).length + 1) (capped := true) (xs := g.xs)
    (is := g.is) hT hfaith hθ g.eqs _ _ σ₁ ρ₁ hord' (fun e he => (heqg e he).1)
    hhold.2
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
  -- every binder is bound, at its value
  have hallM : ∀ x ∈ g.xs, (σ.lookup x).isSome = true := fun x hx =>
    hbmF x (by
      rcases hbM x hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h) hx
  have hallT : ∀ i ∈ g.is, ρ.any (·.1 == i) = true := fun i hi =>
    hbtF i (by
      rcases hbT i hi with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ h) hi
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
