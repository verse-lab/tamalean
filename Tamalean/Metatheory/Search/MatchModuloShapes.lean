module

public import Tamalean.Metatheory.Theory.ShapeLaw
public import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Engine.Search.MatchModulo
import Tamalean.Metatheory.Search.Invariant.GuardedUniversals

/-!
# What the normalizer and the matcher modulo the theory compute keeps two shape tests

The search computes some data with the normalizer: the normal form of a pattern (`normPat`), and
the matchers of a guard modulo the theory (`matchActModE`, `matchModAC`), which match a guard's
normal form against an observation's.  Where the carrier has the shape law (`GTheory.ShapeLaw`),
each keeps the two tests the law keeps (`ShapeTest.kept`): no destructor, and no public name with
a prime.

* The normal form of a pattern that passes them passes them (`normPat_kept`): its metavariables are
  encoded as fresh names, which pass both tests, and the law applies to the encoding.
* A match modulo AC binds parts of the subject, or `f`-spines of elements of its `f`-spine at a
  symbol `f` of the pattern (`matchModAC_kept`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The two tests the shape law keeps** (`GTheory.ShapeLaw`): no destructor, and no public name
with a prime. -/
abbrev ShapeTest.kept : ShapeTest Sig := ShapeTest.noDestructor.inf (.concrete GTerm.unprimed)

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A pattern passes the two tests exactly where it applies no destructor and has no public name
with a prime. -/
theorem GTermPattern.passes_kept (p : Sig.GTermPattern) :
    p.passes ShapeTest.kept = (p.constructorOnly && p.passes (.concrete GTerm.unprimed)) := by
  rw [GTermPattern.passes_inf, GTermPattern.passes_noDestructor]

end Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normal forms -/

/-- The encoding of a pattern without a destructor has none. -/
theorem encode_constructorOnly :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → p.encode.constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.encode_func, GTerm.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

/-- The encoding of a pattern without a public name with a prime has none: it puts fresh atoms in
for its atoms. -/
theorem encode_unprimed :
    ∀ p : Sig.GTermPattern, p.passes (.concrete GTerm.unprimed) = true →
      p.encode.unprimed = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ => intro _; rfl
  | const _ => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.passes_func, ShapeTest.concrete_app, Bool.true_and,
        List.all_eq_true] at h
      rw [GTermPattern.encode_func, GTerm.unprimed_func, List.all_eq_true]
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h a₀ ha₀)

/-- **Reading a term without a destructor and a public name with a prime back as a pattern gives
one that passes the two tests**: a fresh atom becomes a name or a metavariable. -/
theorem decode_kept :
    ∀ t : Sig.GTerm, t.constructorOnly = true → t.unprimed = true →
      (GTermPattern.decode t).passes ShapeTest.kept = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh k =>
      intro _ _
      simp only [GTermPattern.decode]
      cases OpenAtom.ofNat k <;> rfl
  | const c => intro _ h; simpa [GTermPattern.decode] using h
  | func f args ih =>
      intro hco hun
      simp only [GTerm.constructorOnly_func, GTerm.unprimed_func, Bool.and_eq_true,
        List.all_eq_true] at hco hun
      rw [GTermPattern.decode_func]
      simp only [GTermPattern.passes_func, ShapeTest.inf_app, ShapeTest.noDestructor_app,
        ShapeTest.concrete_app, hco.1, Bool.and_true, Bool.true_and, List.all_map,
        List.all_eq_true, Function.comp_apply]
      exact fun a ha => ih a ha (hco.2 a ha) (hun a ha)

/-- **The normal form of a pattern that passes the two tests passes them**, over a carrier with the
shape law. -/
theorem normPat_kept {T : GTheory Sig} (hlaw : T.ShapeLaw) {p : Sig.GTermPattern}
    (hp : p.passes ShapeTest.kept = true) : (normPat T p).passes ShapeTest.kept = true := by
  rw [GTermPattern.passes_kept, Bool.and_eq_true] at hp
  obtain ⟨hco, hun⟩ := hlaw.norm _ (encode_constructorOnly p hp.1) (encode_unprimed p hp.2)
  exact decode_kept _ hco hun

/-- The normal form of an action that passes the two tests passes them, argument by argument. -/
theorem normActPat_kept {T : GTheory Sig} (hlaw : T.ShapeLaw)
    {A : GActionPattern Sig} (hA : A.passes ShapeTest.kept = true) :
    (normActPat T A).passes ShapeTest.kept = true := by
  cases A with
  | Fresh t | K t | KU t => exact normPat_kept hlaw hA
  | ProtoAction a args =>
      simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at hA
      simp only [normActPat, GActionPattern.passes_ProtoAction, List.length_map, hA.1,
        Bool.true_and, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      exact fun t ht => normPat_kept hlaw (hA.2 t ht)

/-! ## Matching modulo AC -/

variable {P : ShapeTest Sig}

/-- The resolution of an action that passes a test passes it, under definitions that pass it. -/
theorem resolveAct_passes {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : DefsPasses P defs) (n : Nat) {A : GActionPattern Sig}
    (hA : A.passes P = true) : (resolveAct defs n A).passes P = true := by
  cases A with
  | Fresh a | K a | KU a => exact hdefs.resolveN n a hA
  | ProtoAction x as =>
      simp only [resolveAct, GActionPattern.passes_ProtoAction, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map] at hA ⊢
      refine ⟨hA.1, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact hdefs.resolveN n a (hA.2 a ha)

/-- The elements of an `f`-spine of a pattern that passes a test pass it: they are subterms. -/
theorem acElemsN_passes {f : Sig.FunSym} :
    ∀ (fuel : Nat) (p : Sig.GTermPattern), p.passes P = true →
      ∀ x ∈ acElemsN f fuel p, x.passes P = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro p hp x hx
      simp only [acElemsN, List.mem_singleton] at hx
      exact hx ▸ hp
  | succ fuel ih =>
      intro p hp x hx
      match p, hp, hx with
      | .func g [a, b], hp, hx =>
          simp only [acElemsN] at hx
          have hab := GTermPattern.args_passes hp
          split at hx
          · rcases List.mem_append.mp hx with hx | hx
            · exact ih a (hab a (by simp)) x hx
            · exact ih b (hab b (by simp)) x hx
          · rw [List.mem_singleton.mp hx]; exact hp
      | .metaVar _, hp, hx | .fresh _, hp, hx | .const _, hp, hx
      | .func _ [], hp, hx | .func _ [_], hp, hx | .func _ (_ :: _ :: _ :: _), hp, hx =>
          simp only [acElemsN, List.mem_singleton] at hx
          exact hx ▸ hp

/-- An `f`-spine of patterns that pass the two tests passes them, where `f` is no destructor. -/
theorem acSpine_kept {f : Sig.FunSym} (hf : Sig.isDestructor f = false) :
    ∀ hs : List Sig.GTermPattern, (∀ x ∈ hs, x.passes ShapeTest.kept = true) →
      (acSpine f hs).passes ShapeTest.kept = true
  | [], _ => by simp [acSpine, hf]
  | [p], h => h p List.mem_cons_self
  | p :: q :: hs, h => by
      have hrest := acSpine_kept hf (q :: hs) fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hp := h p List.mem_cons_self
      show (GTermPattern.func f [p, acSpine f (q :: hs)]).passes ShapeTest.kept = true
      simp [GTermPattern.passes_func, hf, hp, hrest]

/-- Bindings that pass a test, extended by one binding to a pattern that passes it, pass it. -/
theorem Bindings.Passes.cons {σ : Bindings Sig} (hσ : σ.Passes P) {v : TermMetaId}
    {s : Sig.GTermPattern} (hs : s.passes P = true) : Bindings.Passes P ((v, s) :: σ) :=
  List.forall_mem_cons.mpr ⟨hs, hσ⟩

/-- **Matching pattern elements against distinct subject elements binds what the matcher binds**,
and leaves subject elements over. -/
theorem matchDistinct_passes
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, r.passes P = true → s.passes P = true → σ.Passes P →
      ∀ σ' ∈ m r s σ, σ'.Passes P) :
    ∀ (rs ss : List Sig.GTermPattern) (σ : Bindings Sig), (∀ r ∈ rs, r.passes P = true) →
      (∀ s ∈ ss, s.passes P = true) → σ.Passes P →
      ∀ x ∈ matchDistinct m rs ss σ, x.1.Passes P ∧ ∀ s ∈ x.2, s.passes P = true
  | [], ss, σ, _, hss, hσ, x, hx => by
      simp only [matchDistinct, List.mem_singleton] at hx
      subst hx
      exact ⟨hσ, hss⟩
  | r :: rs, ss, σ, hrs, hss, hσ, x, hx => by
      simp only [matchDistinct, List.mem_flatMap] at hx
      obtain ⟨⟨s, k⟩, hsk, σ', hσ', hx⟩ := hx
      have hs : s ∈ ss := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hsk)
      exact matchDistinct_passes hm rs (ss.eraseIdx k) σ'
        (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
        (fun s' hs' => hss s' (List.mem_of_mem_eraseIdx hs'))
        (hm r s σ (hrs r List.mem_cons_self) (hss s hs) hσ σ' hσ') x hx

/-- What `removeEach` leaves is part of the list. -/
theorem mem_of_removeEach {α : Type} {eq : α → α → Bool} :
    ∀ (es l l' : List α), removeEach eq es l = some l' → ∀ x ∈ l', x ∈ l
  | [], l, l', h, x, hx => by simp only [removeEach, Option.some.injEq] at h; exact h ▸ hx
  | e :: es, l, l', h, x, hx => by
      simp only [removeEach] at h
      split at h
      · exact List.mem_of_mem_eraseIdx (mem_of_removeEach es _ l' h x hx)
      · cases h

/-- An element of a list modified at one place is an element of the list, or the image of one. -/
theorem mem_of_mem_modify {α : Type} {l : List α} {i : Nat} {f : α → α} {x : α}
    (h : x ∈ l.modify i f) : x ∈ l ∨ ∃ y ∈ l, x = f y := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_modify]
  split
  · exact .inr ⟨_, List.getElem_mem _, rfl⟩
  · exact .inl (List.getElem_mem _)

/-- Every hand of a deal of a list holds elements of the list. -/
theorem mem_of_mem_deals {α : Type} {k : Nat} {l : List α} {hands : List (List α)}
    (h : hands ∈ deals k l) : ∀ hd ∈ hands, ∀ x ∈ hd, x ∈ l := by
  have key : ∀ (l : List α) (hands : List (List α)),
      hands ∈ l.foldr (fun a hands => hands.flatMap fun h =>
        (List.range k).map fun j => h.modify j (a :: ·)) [List.replicate k []] →
      ∀ hd ∈ hands, ∀ x ∈ hd, x ∈ l := by
    intro l
    induction l with
    | nil =>
        intro hands hh hd hhd x hx
        simp only [List.foldr_nil, List.mem_singleton] at hh
        subst hh
        rw [(List.mem_replicate.mp hhd).2] at hx
        cases hx
    | cons a l ih =>
        intro hands hh hd hhd x hx
        simp only [List.foldr_cons, List.mem_flatMap, List.mem_map] at hh
        obtain ⟨h₀, hh₀, j, -, rfl⟩ := hh
        rcases mem_of_mem_modify hhd with hhd | ⟨y, hy, rfl⟩
        · exact List.mem_cons_of_mem _ (ih h₀ hh₀ hd hhd x hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h₀ hh₀ y hy x hx)
  exact key l hands (List.mem_filter.mp h).1

/-- Folding the matchers of argument pairs over bindings that pass a test gives bindings that pass
it, where each matcher keeps the test. -/
theorem foldl_flatMap_passes {α : Type} {xs : List α}
    {g : α → Bindings Sig → List (Bindings Sig)}
    (hg : ∀ x ∈ xs, ∀ σ : Bindings Sig, σ.Passes P → ∀ σ' ∈ g x σ, σ'.Passes P) :
    ∀ σs : List (Bindings Sig), (∀ σ ∈ σs, σ.Passes P) →
      ∀ σ' ∈ xs.foldl (fun σs x => σs.flatMap (g x)) σs, σ'.Passes P := by
  induction xs with
  | nil => intro σs h σ' hσ'; exact h σ' hσ'
  | cons x xs ih =>
      intro σs h σ' hσ'
      simp only [List.foldl_cons] at hσ'
      refine ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) _ (fun σ hσ => ?_) σ' hσ'
      obtain ⟨σ₀, hσ₀, hσ⟩ := List.mem_flatMap.mp hσ
      exact hg x List.mem_cons_self σ₀ (h σ₀ hσ₀) σ hσ

/-- Binding variables to `f`-spines of hands of patterns that pass the two tests keeps them. -/
theorem foldl_spines_kept {f : Sig.FunSym} (hf : Sig.isDestructor f = false) :
    ∀ (vs : List (TermMetaId × List Sig.GTermPattern)) (σ : Bindings Sig),
      (∀ v ∈ vs, ∀ x ∈ v.2, x.passes ShapeTest.kept = true) → σ.Passes ShapeTest.kept →
      (vs.foldl (fun σ (v, h) => (v, acSpine f h) :: σ) σ).Passes ShapeTest.kept
  | [], σ, _, hσ => hσ
  | (v, h) :: vs, σ, hvs, hσ => by
      simp only [List.foldl_cons]
      exact foldl_spines_kept hf vs _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        (Bindings.Passes.cons hσ (acSpine_kept hf h (hvs (v, h) List.mem_cons_self)))

/-- **Matching the elements of an AC pattern against those of the subject binds what the matcher
binds, and spines of subject elements.** -/
theorem matchElems_kept {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {f : Sig.FunSym} (hf : Sig.isDestructor f = false)
    {m : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → List (Bindings Sig)}
    (hm : ∀ r s σ, r.passes ShapeTest.kept = true → s.passes ShapeTest.kept = true →
      σ.Passes ShapeTest.kept → ∀ σ' ∈ m r s σ, σ'.Passes ShapeTest.kept)
    {ps ss : List Sig.GTermPattern} {σ : Bindings Sig} {capped : Bool}
    (hps : ∀ p ∈ ps, p.passes ShapeTest.kept = true)
    (hss : ∀ s ∈ ss, s.passes ShapeTest.kept = true) (hσ : σ.Passes ShapeTest.kept) :
    ∀ σ' ∈ matchElems vars eq f m ps ss σ capped, σ'.Passes ShapeTest.kept := by
  intro σ' hσ'
  simp only [matchElems, List.mem_flatMap] at hσ'
  obtain ⟨⟨σ₁, rest⟩, hd, hσ'⟩ := hσ'
  obtain ⟨hσ₁, hrest⟩ := matchDistinct_passes hm _ ss σ
    (fun p hp => hps p (List.mem_filter.mp hp).1) hss hσ _ hd
  dsimp only at hσ₁ hrest hσ'
  split at hσ'
  · cases hσ'
  · rename_i rest' hre
    have hrest' : ∀ x ∈ rest', x.passes ShapeTest.kept = true :=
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
    refine foldl_spines_kept hf _ σ₁ (fun v hv x hx => hrest' x ?_) hσ₁
    exact mem_of_mem_deals hh v.2 (List.of_mem_zip hv).2 x hx

/-- **A match modulo AC of a pattern against a subject that pass the two tests binds patterns that
pass them**, from bindings that do: a variable is bound to a part of the subject, or to an
`f`-spine of elements of the subject's `f`-spine at the symbol `f` of the pattern. -/
theorem matchModAC_kept {acs : List Sig.FunSym} {vars : List TermMetaId}
    {eq : Sig.GTermPattern → Sig.GTermPattern → Bool} {capped : Bool} :
    ∀ (fuel : Nat) (p s : Sig.GTermPattern) (σ : Bindings Sig),
      p.passes ShapeTest.kept = true → s.passes ShapeTest.kept = true →
      σ.Passes ShapeTest.kept →
      ∀ σ' ∈ matchModAC acs vars eq capped fuel p s σ, σ'.Passes ShapeTest.kept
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
      · have hf : Sig.isDestructor f = false := by
          simp only [GTermPattern.passes_func, ShapeTest.inf_app, ShapeTest.noDestructor_app,
            ShapeTest.concrete_app, Bool.and_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true] at hp
          exact hp.1
        refine matchElems_kept hf (fun r s σ hr hs hσ => matchModAC_kept fuel r s σ hr hs hσ)
          (acElemsN_passes _ _ hp) (acElemsN_passes _ _ hs) hσ σ' h
      split at h
      · cases h
      refine foldl_flatMap_passes (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
      exact matchModAC_kept fuel x.1 x.2 σ (hps _ (List.of_mem_zip hx).1)
        (hss _ (List.of_mem_zip hx).2) hσ
  | _ + 1, .func _ _, .metaVar _, _, _, _, _, _, h | _ + 1, .func _ _, .fresh _, _, _, _, _, _, h
  | _ + 1, .func _ _, .const _, _, _, _, _, _, h => by simp [matchModAC] at h

/-- **A guard matched modulo the theory binds patterns that pass the two tests**, over a carrier
with the shape law, for a guard, an observation, bindings and definitions that pass them: the
guard is normalized after the bindings and the definitions (`normActPat_kept`), and matched modulo
AC (`matchModAC_kept`). -/
theorem matchActModE_kept {T : GTheory Sig} (hlaw : T.ShapeLaw) {acs : List Sig.FunSym}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hdefs : DefsPasses ShapeTest.kept defs)
    {n : Nat} {xs : List TermMetaId} {G An : GActionPattern Sig} {σ : Bindings Sig}
    {capped : Bool} (hG : G.passes ShapeTest.kept = true) (hAn : An.passes ShapeTest.kept = true)
    (hσ : σ.Passes ShapeTest.kept) :
    ∀ σ' ∈ matchActModE T acs defs n xs G An σ capped, σ'.Passes ShapeTest.kept := by
  intro σ' h
  have hN := normActPat_kept hlaw (A := resolveAct defs n (G.subst σ.toSubst))
    (resolveAct_passes hdefs n (GActionPattern.passes_subst hσ.toSubst G hG))
  unfold matchActModE at h
  dsimp only at h
  generalize normActPat T (resolveAct defs n (G.subst σ.toSubst)) = A at h hN
  cases A <;> cases An
  all_goals try first
    | (simp at h; done)
    | (exact matchModAC_kept _ _ _ σ hN hAn hσ σ' h)
  simp only at h
  split at h
  · cases h
  simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at hN hAn
  refine foldl_flatMap_passes (fun x hx σ hσ => ?_) [σ] (by simpa using hσ) σ' h
  exact matchModAC_kept _ x.1 x.2 σ (hN.2 _ (List.of_mem_zip hx).1)
    (hAn.2 _ (List.of_mem_zip hx).2) hσ

end Tamalean.Metatheory.Refutation.Search
