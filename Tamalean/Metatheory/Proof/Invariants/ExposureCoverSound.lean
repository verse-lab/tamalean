module

public import Tamalean.Engine.Proof.Invariants.ExposureCover
import Tamalean.Metatheory.Proof.Sources.AtomicSourcesSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
public import Tamalean.Metatheory.Normalized.Semantics
public import Mathlib.Data.List.GetD

/-!
# Where a value can reach the attacker: the proofs

That the sites of a pattern are complete (`sites_sound`), that exposure passes up strict sites
(through argument-wise heads, and through a union), and the backward analysis behind the sources
(`exposure_origin`), once for every target: a fresh name or a term headed by a protocol symbol.
What a target adds is that its values are what it says (`Target.Valued`) and that the fresh names
other than its own expose nothing on a trace (`FreshOthersHidden`): for a name by fresh-name
uniqueness (`freshOthersHidden_name`), for a head because a fresh name is no application
(`freshOthersHidden_head`).  The code they are about is in `ExposureCover.lean`, and the graph
sources' certificates are in `ExposureGraphSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Exposure of ground terms -/

theorem exposesArgs_iff (opn : OpenTable Sig) (V : Sig.GTerm) (f : Sig.FunSym) (k : Nat) :
    ∀ (args : List Sig.GTerm) (i : Nat), exposesArgs opn V f k i args = true ↔
      ∃ j a, args[j]? = some a ∧ opn f (i + j) k = true ∧ exposes opn V a = true
  | [], i => by simp [exposesArgs]
  | a :: as, i => by
      rw [exposesArgs, Bool.or_eq_true, Bool.and_eq_true, exposesArgs_iff opn V f k as (i + 1)]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨j, b, hb, h1, h2⟩)
        · exact ⟨0, a, rfl, by simpa using h1, h2⟩
        · exact ⟨j + 1, b, by simpa using hb,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, b, hb, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
            subst hb
            exact .inl ⟨by simpa using h1, h2⟩
        | succ j =>
            simp only [List.getElem?_cons_succ] at hb
            exact .inr ⟨j, b, hb, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem exposes_func_iff {opn : OpenTable Sig} {V : Sig.GTerm} {f : Sig.FunSym}
    {args : List Sig.GTerm} :
    exposes opn V (.func f args) = true ↔ GTerm.func f args = V ∨
      ∃ j a, args[j]? = some a ∧ opn f j args.length = true ∧ exposes opn V a = true := by
  rw [exposes, Bool.or_eq_true, decide_eq_true_eq, exposesArgs_iff]
  simp

/-- At a name an application exposes through its arguments only. -/
theorem exposes_fresh_func_iff {opn : OpenTable Sig} {n : Nat} {f : Sig.FunSym}
    {args : List Sig.GTerm} :
    exposes opn (.fresh n) (.func f args) = true ↔
      ∃ j a, args[j]? = some a ∧ opn f j args.length = true ∧ exposes opn (.fresh n) a = true := by
  rw [exposes_func_iff]
  simp

/-- A value exposes itself. -/
theorem exposes_self (opn : OpenTable Sig) (V : Sig.GTerm) : exposes opn V V = true := by
  cases V with
  | metaVar e => exact e.elim
  | fresh _ | const _ => simp [exposes]
  | func _ _ => exact exposes_func_iff.mpr (.inl rfl)

/-- A fresh or a public name exposes only itself. -/
theorem eq_of_exposes_atom {opn : OpenTable Sig} {V u : Sig.GTerm} (hu : u.IsFresh ∨ u.IsConst)
    (h : exposes opn V u = true) : u = V := by
  cases u with
  | metaVar e => exact e.elim
  | fresh _ | const _ => simpa [exposes] using h
  | func _ _ => rcases hu with hu | hu <;> simp [GTerm.IsFresh, GTerm.IsConst] at hu

/-- **A carrier has the law of `ArgwiseExposure` at its argument-wise heads**, for every table:
there the normal form of an application is the application of the normalized arguments. -/
theorem argwiseExposure_argwise (T : GTheory Sig) (opn : OpenTable Sig) :
    ArgwiseExposure T T.argwise opn := by
  intro f hf n args
  rw [T.argwise_sound f hf]

/-! ## The values of a target -/

end Tamalean.Metatheory.Exposure

namespace Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What a target's values are**: a fresh name for a name, an application of the symbol for a
head. -/
def Target.Valued : Target Sig → Sig.GTerm → Prop
  | .name _, V => ∃ n, V = .fresh n
  | .head f, V => ∃ us, V = .func f us

/-- A target's value is no public name. -/
theorem Target.Valued.ne_of_isConst {tgt : Target Sig} {V : Sig.GTerm} (h : tgt.Valued V)
    {u : Sig.GTerm} (hu : u.IsConst) : u ≠ V := by
  intro he
  subst he
  cases tgt with
  | name _ => obtain ⟨n, rfl⟩ := h; simp [GTerm.IsConst] at hu
  | head _ => obtain ⟨us, rfl⟩ := h; simp [GTerm.IsConst] at hu

/-- An application that is a target's value is one of the target's head. -/
theorem Target.Valued.head {tgt : Target Sig} {V : Sig.GTerm} (h : tgt.Valued V) {f us}
    (hV : V = .func f us) : tgt.head? = some f := by
  cases tgt with
  | name _ => obtain ⟨n, rfl⟩ := h; cases hV
  | head g => obtain ⟨us', rfl⟩ := h; cases hV; rfl

end Tamalean.Engine.Exposure

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The law at names -/

/-- **The name laws give the law at every name.** -/
theorem law_fresh {T : GTheory Sig} {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} (hlaw : ExposureLaw T opn) (hargw : ArgwiseExposure T argw opn)
    (hunion : UnionExposure T opn unions) (n : Nat) : Law T argw opn unions (.fresh n) where
  exposure f ts h := by
    right
    cases hf : argw f with
    | true =>
        rw [hargw f hf, exposes_fresh_func_iff] at h
        obtain ⟨j, a, ha, hopn, hexp⟩ := h
        simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
        obtain ⟨t, ht, rfl⟩ := ha
        exact ⟨j, t, ht, by simpa using hopn, hexp⟩
    | false =>
        obtain ⟨t, ht, hexp⟩ := hlaw n f ts h
        obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
        exact ⟨j, t, hj, by simp, hexp⟩
  argwise f hf ts j t ht hopn hexp := by
    rw [hargw f hf, exposes_fresh_func_iff]
    exact ⟨j, T.normTerm t, by simp [List.getElem?_map, ht], by simpa using hopn, hexp⟩
  union u hu x y h := hunion u hu n x y h

/-- **The collapse law gives the collapse law at every name.** -/
theorem collapseAt_fresh {T : GTheory Sig} {collapse : Sig.FunSym → Bool}
    (h : CollapseLaw T collapse) (n : Nat) : CollapseAt T collapse (.fresh n) := by
  intro f hf args hv
  exact absurd (by rw [hv]; trivial) (h f hf args)

/-! ## Sites of a pattern -/

theorem mem_sitesArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {f : Sig.FunSym}
    {strict : Bool} {k : Nat} {m : TermMetaId} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      m ∈ sitesArgs argw opn f strict k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (!strict || opn f (i + j) k) = true ∧ m ∈ sites argw opn p
  | [], i => by simp [sitesArgs]
  | p :: ps, i => by
      rw [sitesArgs, List.mem_append, mem_sitesArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q, hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q, by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q, hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (!strict || opn f i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q, hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem mem_headSitesArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {hd g : Sig.FunSym}
    {strict : Bool} {k : Nat} {q : Sig.GTermPattern} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      q ∈ headSitesArgs argw opn hd g strict k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (!strict || opn g (i + j) k) = true ∧
          q ∈ headSites argw opn hd p
  | [], i => by simp [headSitesArgs]
  | p :: ps, i => by
      rw [headSitesArgs, List.mem_append, mem_headSitesArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q', hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q', by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q', hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (!strict || opn g i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q', hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

/-- The metavariables of an application site are the pattern's. -/
theorem metas_subset_of_mem_headSites {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {hd : Sig.FunSym} {q : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, q ∈ headSites argw opn hd p → ∀ x ∈ q.metas, x ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro h; simp [headSites] at h
  | func g ps ih =>
      intro h x hx
      rw [headSites, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [List.mem_singleton] at h
          subst h
          exact hx
        · simp at h
      · obtain ⟨j, p, hp, -, hq⟩ := (mem_headSitesArgs ps 0).mp h
        have hpmem := List.mem_of_getElem? hp
        simp only [GTerm.metas, GTermPattern.metasList_eq, List.mem_flatMap]
        exact ⟨p, hpmem, ih p hpmem hq x hx⟩

theorem mem_appSites {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {tgt : Target Sig}
    {p q : Sig.GTermPattern} :
    q ∈ appSites argw opn tgt p ↔ ∃ hd, tgt.head? = some hd ∧ q ∈ headSites argw opn hd p := by
  unfold appSites
  cases tgt.head? <;> simp

theorem mem_strictArgs {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {f : Sig.FunSym} {all : Bool} {k : Nat} {m : TermMetaId} :
    ∀ (ps : List Sig.GTermPattern) (i : Nat),
      m ∈ strictArgs argw opn unions f all k i ps ↔
        ∃ j p, ps[j]? = some p ∧ (all || opn f (i + j) k) = true ∧
          m ∈ strictSites argw opn unions p
  | [], i => by simp [strictArgs]
  | p :: ps, i => by
      rw [strictArgs, List.mem_append, mem_strictArgs ps (i + 1)]
      constructor
      · rintro (h | ⟨j, q, hq, h1, h2⟩)
        · split at h
          · rename_i hc; exact ⟨0, p, rfl, by simpa using hc, h⟩
          · simp at h
        · exact ⟨j + 1, q, by simpa using hq,
            by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h1, h2⟩
      · rintro ⟨j, q, hq, h1, h2⟩
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            left
            simp only [show (all || opn f i k) = true by simpa using h1, ↓reduceIte]
            exact h2
        | succ j =>
            simp only [List.getElem?_cons_succ] at hq
            exact .inr ⟨j, q, hq, by rw [Nat.add_right_comm, Nat.add_assoc]; exact h1, h2⟩

theorem concretesConstList_iff {ps : List Sig.GTermPattern} :
    concretesConstList ps = true ↔ ∀ p ∈ ps, concretesConst p = true := by
  induction ps with
  | nil => simp [concretesConstList]
  | cons p ps ih => simp [concretesConstList, ih]

/-- **Sites are complete.**  If the normalized value of `p` exposes a target's value `V`, so does
the normalized value of a metavariable site, or the normalized value of an application site is
`V`. -/
theorem sites_sound (T : GTheory Sig) (opn : OpenTable Sig) {argw : Sig.FunSym → Bool}
    {unions : List Sig.FunSym} {V : Sig.GTerm} (hlaw : Law T argw opn unions V)
    (hconst : ConstsFixed T) {tgt : Target Sig} (hV : tgt.Valued V) (ρ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, concretesConst p = true →
      exposes opn V (T.normTerm (p.eval ρ)) = true →
        (∃ m ∈ sites argw opn p, exposes opn V (T.normTerm (ρ m)) = true) ∨
          ∃ q ∈ appSites argw opn tgt p, T.normTerm (q.eval ρ) = V := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact .inl ⟨m, by simp [sites], h⟩
  | const c =>
      intro _ h
      rw [GTermPattern.eval_const, hconst] at h
      exact absurd (eq_of_exposes_atom (u := .const c) (.inr trivial) h)
        (hV.ne_of_isConst (u := .const c) trivial)
  | fresh _ => intro hc; simp [concretesConst] at hc
  | func g ps ih =>
      intro hc h
      have hcs : ∀ q ∈ ps, concretesConst q = true := by
        rw [concretesConst] at hc
        exact concretesConstList_iff.mp hc
      rw [GTermPattern.eval_func] at h
      rcases hlaw.exposure g _ h with ⟨us, hVg, heq⟩ | ⟨j, t, ht, hopn, hexp⟩
      · right
        obtain ⟨hd, hhd, rfl⟩ : ∃ hd, tgt.head? = some hd ∧ g = hd :=
          ⟨g, hV.head hVg, rfl⟩
        refine ⟨.func g ps, mem_appSites.mpr ⟨g, hhd, by simp [headSites]⟩, ?_⟩
        rw [GTermPattern.eval_func]
        exact heq
      · simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
        obtain ⟨q, hq, rfl⟩ := ht
        have hqmem := List.mem_of_getElem? hq
        have hopn' : (!argw g || opn g (0 + j) ps.length) = true := by simpa using hopn
        rcases ih q hqmem (hcs q hqmem) hexp with ⟨m, hm, hme⟩ | ⟨q', hq', heq⟩
        · exact .inl ⟨m, by rw [sites, mem_sitesArgs]; exact ⟨j, q, hq, hopn', hm⟩, hme⟩
        · obtain ⟨hd, hhd, hq'⟩ := mem_appSites.mp hq'
          refine .inr ⟨q', mem_appSites.mpr ⟨hd, hhd, ?_⟩, heq⟩
          rw [headSites]
          exact List.mem_append_right _ ((mem_headSitesArgs ps 0).mpr ⟨j, q, hq, hopn', hq'⟩)

/-- A carrier without union symbols has the converse law trivially. -/
theorem unionExposure_nil (T : GTheory Sig) (opn : OpenTable Sig) : UnionExposure T opn [] := by
  intro u hu
  simp at hu

/-- **Strict sites pass exposure up.**  A strict site's exposure is the pattern's: through a
head read as argument-wise (`Law.argwise`), through a union (`Law.union`). -/
theorem strictSites_sound (T : GTheory Sig) (opn : OpenTable Sig) {argw : Sig.FunSym → Bool}
    {unions : List Sig.FunSym} {V : Sig.GTerm} (hlaw : Law T argw opn unions V)
    (ρ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, ∀ m ∈ strictSites argw opn unions p,
      exposes opn V (T.normTerm (ρ m)) = true →
        exposes opn V (T.normTerm (p.eval ρ)) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro m hm h; simp [strictSites] at hm; subst hm; exact h
  | fresh _ | const _ => intro m hm; simp [strictSites] at hm
  | func f ps ih =>
      intro m hm h
      rw [strictSites] at hm
      split at hm
      · rename_i hf
        rw [mem_strictArgs] at hm
        obtain ⟨j, q, hq, hopn, hmq⟩ := hm
        have hqmem := List.mem_of_getElem? hq
        have hexp := ih q hqmem m hmq h
        rw [GTermPattern.eval_func]
        exact hlaw.argwise f hf _ j (q.eval ρ) (by simp [List.getElem?_map, hq])
          (by simpa using hopn) hexp
      · split at hm
        · -- a union of two parts: the part's exposure is the union's
          rename_i hu
          simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hu
          obtain ⟨hmem, hlen⟩ := hu
          match ps, hlen with
          | [a, b], _ =>
              rw [mem_strictArgs] at hm
              obtain ⟨j, q, hq, -, hmq⟩ := hm
              have hqmem := List.mem_of_getElem? hq
              have hexp := ih q hqmem m hmq h
              rw [GTermPattern.eval_func]
              refine hlaw.union f hmem (a.eval ρ) (b.eval ρ) ?_
              rcases List.mem_cons.mp hqmem with rfl | hqb
              · exact .inl hexp
              · rw [List.mem_singleton] at hqb
                subst hqb
                exact .inr hexp
        · simp at hm

/-! ## The facts the analysis follows -/

/-- A ground fact the analysis follows exposes `V` in one of its followed terms. -/
def Focused (opn : OpenTable Sig) (P : List (Sig.FactSym × Nat)) (V : Sig.GTerm) (f : GFact Sig) :
    Prop :=
  ∃ u ∈ focusTerms P f, exposes opn V u = true

private theorem mem_selected {α β : Type} [DecidableEq β] {l : List α} {s : β}
    {P : List (β × Nat)} {u : α} :
    u ∈ (l.zipIdx).filterMap (fun (a, j) => if (s, j) ∈ P then some a else none) ↔
      ∃ j, l[j]? = some u ∧ (s, j) ∈ P := by
  simp only [List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨a, j, hmem, h⟩
    split at h
    · rename_i hP
      cases h
      exact ⟨j, by simpa using List.mem_zipIdx_iff_getElem?.mp hmem, hP⟩
    · simp at h
  · rintro ⟨j, hj, hP⟩
    exact ⟨u, j, List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj), by simp [hP]⟩

theorem mem_focusTerms_evalT (T : GTheory Sig) (P : List (Sig.FactSym × Nat))
    (F : GFactPattern Sig) (ρ : Sig.TermValuation) {u : Sig.GTerm} :
    u ∈ focusTerms P (F.evalT T ρ) ↔ ∃ q ∈ focusArgs P F, u = T.normTerm (q.eval ρ) := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq]
  cases F with
  | In t | Out t | KD t | KU t | K t =>
      simp [focusTerms, focusArgs, GFact.eval, GFact.mapTerms]
  | Fr t => simp [focusTerms, focusArgs, GFact.eval, GFact.mapTerms]
  | ProtoFact s args =>
      simp only [GFact.eval, GFact.mapTerms, focusTerms, focusArgs, List.map_map,
        mem_selected, List.getElem?_map, Option.map_eq_some_iff, Function.comp_apply]
      constructor
      · rintro ⟨j, ⟨q, hq, rfl⟩, hP⟩
        exact ⟨q, ⟨j, hq, hP⟩, rfl⟩
      · rintro ⟨q, ⟨j, hq, hP⟩, rfl⟩
        exact ⟨j, ⟨q, hq, rfl⟩, hP⟩

/-! ## The backward analysis -/

end Tamalean.Metatheory.Exposure

namespace Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What a site says of a step's valuation: a metavariable site's value exposes `V`; an
application site's value is `V`. -/
def Site.Holds (T : GTheory Sig) (opn : OpenTable Sig) (V : Sig.GTerm) (ρ : Sig.TermValuation) :
    Site Sig → Prop
  | .mvar m => exposes opn V (T.normTerm (ρ m)) = true
  | .out q | .ku q => T.normTerm (q.eval ρ) = V

end Tamalean.Engine.Exposure

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A step the backward analysis stops at: an instance of a site of the analysis. -/
def TerminalStep (T : GTheory Sig) (argw : Sig.FunSym → Bool) (opn : OpenTable Sig)
    (unions : List Sig.FunSym) (P : List (Sig.FactSym × Nat)) (tgt : Target Sig)
    (rules : List (GLawfulProtocolRule Sig)) (V : Sig.GTerm) (step : GStep Sig) : Prop :=
  ∃ site ∈ terminalSites argw opn unions P tgt rules, step.lawfulRule = site.1 ∧
    site.2.Holds T opn V step.valuation

/-- **The fresh names other than the target's expose nothing** on the trace `dt`
(`Target.freshOther`): what the analysis takes of a target beyond its law. -/
def FreshOthersHidden (T : GTheory Sig) (opn : OpenTable Sig) (tgt : Target Sig) (V : Sig.GTerm)
    (dt : GDetailedTrace Sig) : Prop :=
  ∀ p (hp : p < dt.length) m, tgt.freshOther (dt[p]'hp).lawfulRule m = true →
    exposes opn V (T.normTerm ((dt[p]'hp).valuation m)) = false

/-- **One backward step.**  A step of the registry concluding a followed fact that exposes a
target's value is terminal, or had a followed premise that exposes it. -/
theorem step_covers (registry : GRuleRegistry Sig) [RegistryCarrier registry] (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} {V : Sig.GTerm}
    (hlaw : Law registry.theory argw opn unions V) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) {tgt : Target Sig} (hV : tgt.Valued V)
    (hcheck : coverCheck argw opn unions P tgt registry.rules = true)
    (step : GStep Sig) (hrule : step.lawfulRule ∈ registry.rules)
    (hside : step.sideConditionsHold) (hthy : step.theory = registry.theory)
    (hhide : ∀ m, tgt.freshOther step.lawfulRule m = true →
      exposes opn V (registry.theory.normTerm (step.valuation m)) = false)
    {f : GFact Sig} (hf : f ∈ step.conclusion) (hfocus : Focused opn P V f) :
    TerminalStep registry.theory argw opn unions P tgt registry.rules V step
      ∨ ∃ g ∈ step.premise, Focused opn P V g := by
  set T := registry.theory
  set R := step.lawfulRule
  set ρ := step.valuation
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  obtain ⟨u, hu, hexp⟩ := hfocus
  rw [hthy] at hu
  obtain ⟨q, hq, rfl⟩ := (mem_focusTerms_evalT T P F ρ).mp hu
  have hR := List.all_eq_true.mp hcheck R hrule
  have hRF := List.all_eq_true.mp hR F hF
  have hRq := List.all_eq_true.mp hRF q hq
  simp only [Bool.and_eq_true, List.all_eq_true] at hRq
  obtain ⟨⟨hcc, hsites⟩, hheads⟩ := hRq
  rcases sites_sound T opn hlaw hconst hV ρ q hcc hexp with ⟨m, hm, hme⟩ | ⟨q', hq', heq⟩
  · have hkind := hsites m hm
    cases hk : classify argw opn unions P tgt R m with
    | pub =>
        exfalso
        simp only [classify] at hk
        split_ifs at hk with hc
        have := hside _ hc
        rw [hthy] at this
        simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at this
        exact hV.ne_of_isConst this (eq_of_exposes_atom (.inr this) hme)
    | backEdge =>
        right
        simp only [classify] at hk
        split_ifs at hk with hc hb
        simp only [List.any_eq_true, decide_eq_true_eq] at hb
        obtain ⟨G, hG, q', hq', hmq'⟩ := hb
        refine ⟨G.evalT step.theory ρ, GStep.mem_premise.mpr ⟨G, hG, rfl⟩, ?_⟩
        refine ⟨T.normTerm (q'.eval ρ), ?_, strictSites_sound T opn hlaw ρ q' m hmq' hme⟩
        rw [hthy]
        exact (mem_focusTerms_evalT T P G ρ).mpr ⟨q', hq', rfl⟩
    | freshOther =>
        exfalso
        simp only [classify] at hk
        split_ifs at hk with hc hb hfr
        rw [hhide m hfr] at hme
        cases hme
    | terminal =>
        left
        rw [hk] at hkind
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hkind
        obtain ⟨hout, -⟩ := hkind
        cases F with
        | Out q0 =>
            simp only [focusArgs, List.mem_singleton] at hq
            subst hq
            refine ⟨(R, .mvar m), ?_, rfl, hme⟩
            simp only [terminalSites, List.mem_flatMap]
            refine ⟨R, hrule, .Out q, hF, List.mem_append_left _ ?_⟩
            exact List.mem_filterMap.mpr ⟨m, hm, by simp [hk]⟩
        | In _ | Fr _ | KD _ | KU _ | K _ | ProtoFact _ _ => simp [isOut] at hout
  · left
    have hne : (appSites argw opn tgt q).isEmpty = false := by
      cases h : appSites argw opn tgt q with
      | nil => rw [h] at hq'; cases hq'
      | cons _ _ => rfl
    rw [hne] at hheads
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at hheads
    cases F with
    | Out q0 =>
        simp only [focusArgs, List.mem_singleton] at hq
        subst hq
        refine ⟨(R, .out q'), ?_, rfl, heq⟩
        simp only [terminalSites, List.mem_flatMap]
        exact ⟨R, hrule, .Out q, hF, List.mem_append_right _ (List.mem_map.mpr ⟨q', hq', rfl⟩)⟩
    | KU q0 =>
        simp only [focusArgs, List.mem_singleton] at hq
        subst hq
        refine ⟨(R, .ku q'), ?_, rfl, heq⟩
        simp only [terminalSites, List.mem_flatMap]
        exact ⟨R, hrule, .KU q, hF, List.mem_map.mpr ⟨q', hq', rfl⟩⟩
    | In _ | Fr _ | KD _ | K _ | ProtoFact _ _ => simp [isOut, isKU] at hheads

/-- **The backward analysis**, by strong induction on the trace position: a reachable followed
fact that exposes a target's value has a terminal step strictly before, and, unless that step
concluded the fact itself, at least two positions before. -/
theorem exposure_origin (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} {V : Sig.GTerm}
    (hlaw : Law registry.theory argw opn unions V) (hconst : ConstsFixed registry.theory)
    (P : List (Sig.FactSym × Nat)) {tgt : Target Sig} (hV : tgt.Valued V)
    (hcheck : coverCheck argw opn unions P tgt registry.rules = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hhide : FreshOthersHidden registry.theory opn tgt V dt) :
    ∀ (i : Nat) {s : GState Sig},
      GSteps registry initialState (dt.take i) s →
      ∀ {f : GFact Sig}, f ∈ s → Focused opn P V f →
        ∃ p, ∃ hp : p < dt.length, p < i ∧
          TerminalStep registry.theory argw opn unions P tgt registry.rules V (dt[p]'hp) ∧
            (p + 1 < i ∨ f ∈ (dt[p]'hp).conclusion) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hpre f hf hfocus
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
    have hthy := registry.step_theory htr hp
    rcases step_covers registry opn hlaw hconst P hV hcheck (dt[p]'hp) hrule hside hthy
        (hhide p hp) hconcl hfocus with hterminal | hfollow
    · exact ⟨p, hp, hpi, hterminal, .inr hconcl⟩
    · obtain ⟨g, hgPremise, hgFocus⟩ := hfollow
      obtain ⟨final, hsteps⟩ := htr
      obtain ⟨sBefore, sAfter, hbefore, htransition⟩ := hsteps.decompose hp
      have hgBefore : g ∈ sBefore := htransition.premise_avail g hgPremise
      obtain ⟨q, hq, hqp, hterminal, -⟩ := ih p hpi hbefore hgBefore hgFocus
      exact ⟨q, hq, Nat.lt_trans hqp hpi, hterminal, .inl (by omega)⟩

/-! ## The fresh names other than the target's -/

private theorem evalT_Fr (T : GTheory Sig) (k : Sig.GTermPattern) (tv : Sig.TermValuation) :
    (GFactPattern.Fr k).evalT T tv = GFact.Fr (T.normTerm (k.eval tv)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.mapTerms, GFact.eval]

/-- The value of a metavariable of an `Fr` premise of a step of a valid trace is a fresh name. -/
theorem isFresh_of_Fr_premise (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hpayload : registry.freshPayloadCheck = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {p : Nat} (hp : p < dt.length) {m : TermMetaId}
    (hm : GFactPattern.Fr (.metaVar m) ∈ (dt[p]'hp).lawfulRule.rule.premises) :
    GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈ (dt[p]'hp).premise ∧
      (registry.theory.normTerm ((dt[p]'hp).valuation m)).IsFresh := by
  have hthy := registry.step_theory htr hp
  have hprem : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
      (dt[p]'hp).premise := by
    have := GStep.mem_premise.mpr ⟨_, hm, rfl⟩
    rw [hthy, evalT_Fr] at this
    simpa using this
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨sBefore, _, hbefore, htrans⟩ := hsteps.decompose hp
  exact ⟨hprem, reachable_Fr_isFresh registry hpayload hbefore (htrans.premise_avail _ hprem)⟩

/-- **At a name an honest rule consumed, the other rules' fresh names expose nothing**: a step of
another rule that took the name in an `Fr` premise would consume it twice
(`fresh_consumed_unique`). -/
theorem freshOthersHidden_name (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (opn : OpenTable Sig)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {Rs : GLawfulProtocolRule Sig} {j n : Nat} (hj : j < dt.length)
    (hrule : (dt[j]'hj).lawfulRule = Rs) (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise) :
    FreshOthersHidden registry.theory opn (.name Rs) (.fresh n) dt := by
  intro p hp m hm
  simp only [Target.freshOther, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hm
  obtain ⟨hmFr, hne⟩ := hm
  cases hme : exposes opn (.fresh n) (registry.theory.normTerm ((dt[p]'hp).valuation m)) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨hprem, hfresh⟩ := isFresh_of_Fr_premise registry hpayload htr hp hmFr
      rw [eq_of_exposes_atom (.inl hfresh) hme] at hprem
      have hps := fresh_consumed_unique hwf htr hfu hp hj
        (Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩)
        (Multiset.mem_filter.mpr ⟨hfr, by simp [GFact.isPersistent]⟩)
      subst hps
      exact hne hrule

/-- **At an application, no fresh name exposes anything**: a metavariable a rule sorts fresh, or
takes in an `Fr` premise, has a fresh name as its value. -/
theorem freshOthersHidden_head (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (opn : OpenTable Sig)
    (hpayload : registry.freshPayloadCheck = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (f : Sig.FunSym) (us : List Sig.GTerm) :
    FreshOthersHidden registry.theory opn (.head f) (.func f us) dt := by
  intro p hp m hm
  have hfresh : (registry.theory.normTerm ((dt[p]'hp).valuation m)).IsFresh := by
    simp only [Target.freshOther, Bool.or_eq_true, decide_eq_true_eq] at hm
    rcases hm with hc | hFr
    · have hside : (dt[p]'hp).sideConditionsHold := by
        obtain ⟨_, hsteps⟩ := htr
        obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hp
        cases htrans
        assumption
      have := hside _ hc
      rw [registry.step_theory htr hp] at this
      simpa [GTermCondition.evalT, GTermPattern.eval_metaVar] using this
    · exact (isFresh_of_Fr_premise registry hpayload htr hp hFr).2
  cases hme : exposes opn (.func f us) (registry.theory.normTerm ((dt[p]'hp).valuation m)) with
  | false => rfl
  | true =>
      have := eq_of_exposes_atom (.inl hfresh) hme
      rw [this] at hfresh
      simp [GTerm.IsFresh] at hfresh

/-! ## The rule of the node the context records at a slot -/

theorem ruleAtSlot?_mem {ctx : Ctx Sig} {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (h : Exposure.ruleAtSlot? ctx slot = some R) : ∃ n, Constraint.node slot n ∈ ctx ∧ n.rule = R := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, hcR⟩ := hmem
  cases c with
  | node s n =>
      simp only at hcR
      split at hcR
      · rename_i hs
        cases hcR
        rw [hs] at hc
        exact ⟨n, hc, rfl⟩
      · simp at hcR
  | formula _ | termCondition _
  | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ => simp at hcR

/-! ## The checks of a table -/

end Tamalean.Metatheory.Exposure

namespace Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section TableChecks
variable {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {unions : List Sig.FunSym}
  {rules : List (GLawfulProtocolRule Sig)}

/-- **A table checked with the positions computed is valid**: each entry at its target's clean
positions. -/
theorem TableValid.of_entryValid {table : List (ExposureEntry Sig)}
    (h : table.all (entryValid argw opn unions rules) = true) :
    TableValid argw opn unions rules table :=
  fun e he => ⟨_, List.all_eq_true.mp h e he⟩

/-- **A table checked with the positions given is valid**: each entry at its list of `Ps`. -/
theorem TableValid.of_tableValidAt {table : List (ExposureEntry Sig)}
    {Ps : List (List (Sig.FactSym × Nat))}
    (h : tableValidAt argw opn unions rules table Ps = true) :
    TableValid argw opn unions rules table := by
  induction table generalizing Ps with
  | nil => intro _ he; cases he
  | cons e es ih =>
      cases Ps with
      | nil => simp [tableValidAt] at h
      | cons P Ps =>
          simp only [tableValidAt, Bool.and_eq_true] at h
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact ⟨P, h.1⟩
          · exact ih h.2 e' he'

end TableChecks
end Tamalean.Engine.Exposure

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## A name with no terminal site

When the analysis for the names a rule consumes finds no terminal site at all, it proves more
than a source: such a name is never exposed in any fact the analysis follows, in any reachable
state.  In particular the attacker never knows (`KU` or `KD`) a term exposing it.  This is the
knowledge invariant a hand proof of key secrecy would establish by induction over the
attacker's rules; here it is read off a table entry with no sites. -/

/-- **No terminal site, no exposure.**  If the cover check for the names `Rs` consumes passes and
finds no terminal site, a name consumed by an `Rs` step is exposed in no followed fact of any
reachable state. -/
theorem exposure_secret (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {P : List (Sig.FactSym × Nat)} {Rs : GLawfulProtocolRule Sig}
    (hcheck : coverCheck argw opn unions P (.name Rs) registry.rules = true)
    (hnone : terminalSites argw opn unions P (.name Rs) registry.rules = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = Rs)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {f : GFact Sig} (hf : f ∈ s) : ¬ Focused opn P (.fresh n) f := by
  intro hfocus
  obtain ⟨p, hp, -, ⟨site, hsite, -⟩, -⟩ :=
    exposure_origin registry opn (law_fresh hlaw hargw hunion n) hconst P (tgt := .name Rs)
      ⟨n, rfl⟩ hcheck htr
      (freshOthersHidden_name registry opn hpayload hwf htr hfu hj hrule hfr) i hpre hf hfocus
  rw [hnone] at hsite
  cases hsite

/-- **A table entry of a name with no sites is a secrecy invariant**: the attacker never knows,
by construction or deconstruction, a term exposing a name that the entry's rule consumed. -/
theorem entry_secret (registry : GRuleRegistry Sig) [RegistryCarrier registry] (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)} (htable : TableValid argw opn unions registry.rules table)
    {e : ExposureEntry Sig} (he : e ∈ table) (hnone : e.sites = [])
    {Rs : GLawfulProtocolRule Sig} (htgt : e.target = .name Rs)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {j n : Nat} (hj : j < dt.length) (hrule : (dt[j]'hj).lawfulRule = Rs)
    (hfr : GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise)
    (i : Nat) {s : GState Sig} (hpre : GSteps registry initialState (dt.take i) s)
    {t : Sig.GTerm} (ht : exposes opn (.fresh n) t = true) :
    GFact.KU t ∉ s ∧ GFact.KD t ∉ s := by
  obtain ⟨P, hvalid⟩ := htable e he
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [hnone, htgt] at hsites
  rw [htgt] at hcheck
  have key := fun {f : GFact Sig} (hf : f ∈ s) =>
    exposure_secret registry opn hlaw hargw hunion hconst hpayload hwf hcheck hsites.symm htr hfu
      hj hrule hfr i hpre hf
  exact ⟨fun hK => key hK ⟨t, by simp [focusTerms], ht⟩,
    fun hK => key hK ⟨t, by simp [focusTerms], ht⟩⟩

end Tamalean.Metatheory.Exposure
