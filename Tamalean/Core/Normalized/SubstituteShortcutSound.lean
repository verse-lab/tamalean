module

public import Tamalean.Engine.Proof.Checker.Substitute
public import Tamalean.Core.Normalized.NodeNormalSound
import Tamalean.Core.Theory.FreshSubstSound
import Tamalean.Core.Theory.FreshSubtermSound
import Tamalean.Core.Theory.NamesKept
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Checker.InstantiateSound

/-!
# A term in normal form keeps it under a substitution below argument-wise symbols

Where every occurrence of `?x` in a term lies below symbols at which the carrier normalizes
argument-wise only (`GTermPattern.belowArgwise`), and `t` is its own open normal form, the open
normal form of the term with `t` for `?x` is the open normal form of the term with `t` for `?x`
(`normPat_subst_of_belowArgwise`): the encoding of an atom does not depend on the term, so the
encoding of the substituted term is the encoding with `t`'s put in for the atom of `?x`; the
normalizer applies an argument-wise symbol to its arguments' normal forms; and over a carrier that
invents no fresh atom (`NormFreshSubterm`) the normal form of an argument without the atom has
none, so putting `t` in afterwards changes it no more than before.

So a term the engine reads as itself (`normNodeTerm`) is read as itself with `t` for `?x`
(`normNodeTerm_subst_of_belowArgwise`): a normal form it takes stays its own; and one it declines
stays declined, since a destructor or a symbol at another arity stays where it was, the normal
form names no metavariable and no fresh name the term does not, and a public name only where `t`
names it, which the term then names too (`Constraint.keepsNormal`).
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The atom of `?x` replaced by `v`, every other atom kept. -/
@[expose] def atomSubst (a : Nat) (v : Sig.GTerm) : Nat → Sig.GTerm :=
  fun b => if b = a then v else .fresh b

/-- A term without the atom `a` keeps it out under `atomSubst a v`. -/
theorem substFresh_atomSubst_of_not_sub {a : Nat} {v : Sig.GTerm} :
    ∀ u : Sig.GTerm, ¬ (GTerm.fresh a).IsSubterm u → u.substFresh (atomSubst a v) = u := by
  intro u
  induction u using GTerm.inductionOn with
  | fresh b =>
      intro h
      have hb : b ≠ a := fun hb => h (hb ▸ .refl _)
      simp [atomSubst, hb]
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTerm.substFresh_func]
      congr 1
      exact (List.map_congr_left fun q hq => ih q hq fun hs => h (.func hq hs)).trans
        (List.map_id _)

/-- A fresh atom inside a fresh atom is that atom. -/
theorem eq_of_fresh_sub_fresh {a b : Nat} (h : (GTerm.fresh a : Sig.GTerm).IsSubterm (.fresh b)) :
    a = b := by
  generalize hu : (GTerm.fresh b : Sig.GTerm) = u at h
  cases h with
  | refl => injection hu with h; exact h.symm
  | func => cases hu

/-- A fresh atom is no part of a public name. -/
theorem not_fresh_sub_const {a : Nat} {c : String} :
    ¬ (GTerm.fresh a : Sig.GTerm).IsSubterm (.const c) := by
  intro h
  generalize hu : (GTerm.const c : Sig.GTerm) = u at h
  cases h with
  | refl => cases hu
  | func => cases hu

/-- An encoding mentions the atom of `?m` only where the pattern mentions `?m`. -/
theorem mem_metas_of_sub_encode {m : TermMetaId} :
    ∀ p : Sig.GTermPattern, (GTerm.fresh (OpenAtom.metaVar m.val).toNat).IsSubterm p.encode →
      m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar n =>
      intro h
      simp only [GTermPattern.encode] at h
      have := OpenAtom.toNat_injective (eq_of_fresh_sub_fresh h)
      simp only [OpenAtom.metaVar.injEq] at this
      simp only [GTermPattern.metas_metaVar, List.mem_singleton]
      cases m; cases n; simp_all
  | fresh k =>
      intro h
      simp only [GTermPattern.encode] at h
      exact absurd (OpenAtom.toNat_injective (eq_of_fresh_sub_fresh h)) (by simp)
  | const c => intro h; exact absurd h not_fresh_sub_const
  | func f args ih =>
      intro h
      rw [GTermPattern.encode_func] at h
      cases h with
      | func ha hs =>
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          simp only [GTermPattern.metas_func, List.mem_flatMap]
          exact ⟨q, hq, ih q hq hs⟩

/-- A pattern without `?x` is kept by the substitution of `?x`. -/
theorem subst_substAt_of_not_mem {x : TermMetaId} {t : Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, x ∉ p.metas → p.subst (substAt x t) = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      have hm : m ≠ x := fun hm => h (by simp [hm])
      simp [substAt, hm]
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func]
      congr 1
      refine (List.map_congr_left fun q hq => ih q hq fun hx => h ?_).trans (List.map_id _)
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨q, hq, hx⟩

theorem belowArgwiseList_eq (arg : Sig.FunSym → Bool) (x : TermMetaId) :
    ∀ ps : List Sig.GTermPattern,
      GTermPattern.belowArgwiseList arg x ps = ps.all (·.belowArgwise arg x)
  | [] => rfl
  | p :: ps => by
      rw [GTermPattern.belowArgwiseList, belowArgwiseList_eq arg x ps, List.all_cons]

/-- An application that mentions `?x` below argument-wise symbols only is at one, and so is
every argument. -/
theorem belowArgwise_func {arg : Sig.FunSym → Bool} {x : TermMetaId} {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (h : (GTermPattern.func f args).belowArgwise arg x = true)
    (hx : x ∈ (GTermPattern.func f args).metas) :
    arg f = true ∧ ∀ q ∈ args, q.belowArgwise arg x = true := by
  have hx' : (GTermPattern.metasList args).contains x = true :=
    List.contains_iff_mem.mpr hx
  simp only [GTermPattern.belowArgwise, hx', Bool.not_true, Bool.false_or, Bool.and_eq_true,
    belowArgwiseList_eq, List.all_eq_true] at h
  exact h

/-- **The normal form of the encoding with `t` for `?x`**, where `?x` lies below argument-wise
symbols only and `t`'s encoding is a normal form, over a carrier that invents no fresh atom: the
normal form of the encoding with `t`'s encoding put in for the atom of `?x`. -/
theorem normTerm_encode_subst_of_belowArgwise {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm) {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : T.normTerm t.encode = t.encode) :
    ∀ p : Sig.GTermPattern, p.belowArgwise T.argwise x = true →
      T.normTerm (p.subst (substAt x t)).encode =
        (T.normTerm p.encode).substFresh (atomSubst (OpenAtom.metaVar x.val).toNat t.encode) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _
      by_cases hm : m = x
      · subst hm
        simp only [GTermPattern.subst_metaVar, substAt, ↓reduceIte, ht, GTermPattern.encode,
          T.atomsFixed.1, GTerm.substFresh_fresh, atomSubst]
      · have hne : (OpenAtom.metaVar m.val).toNat ≠ (OpenAtom.metaVar x.val).toNat := fun h => hm (by
          have := OpenAtom.toNat_injective h
          simp only [OpenAtom.metaVar.injEq] at this
          cases m; cases x; simp_all)
        simp only [GTermPattern.subst_metaVar, substAt, hm, ↓reduceIte, GTermPattern.encode,
          T.atomsFixed.1, GTerm.substFresh_fresh, atomSubst, hne]
  | fresh k =>
      intro _
      have hne : (OpenAtom.name k).toNat ≠ (OpenAtom.metaVar x.val).toNat := fun h => by
        simpa using OpenAtom.toNat_injective h
      show T.normTerm (GTerm.fresh (OpenAtom.name k).toNat) =
        (T.normTerm (GTerm.fresh (OpenAtom.name k).toNat)).substFresh _
      rw [T.atomsFixed.1, GTerm.substFresh_fresh]
      simp only [atomSubst, hne, ↓reduceIte]
  | const c =>
      intro _
      show T.normTerm (GTerm.const c) = (T.normTerm (GTerm.const c)).substFresh _
      simp only [T.atomsFixed.2, GTerm.substFresh_const]
  | func f args ih =>
      intro hb
      by_cases hx : x ∈ (GTermPattern.func f args).metas
      · obtain ⟨hf, hargs⟩ := belowArgwise_func hb hx
        rw [GTermPattern.subst_func, GTermPattern.encode_func, T.argwise_sound f hf,
          GTermPattern.encode_func, T.argwise_sound f hf, GTerm.substFresh_func]
        simp only [List.map_map]
        congr 1
        refine List.map_congr_left fun q hq => ?_
        simp only [Function.comp_apply]
        exact ih q hq (hargs q hq)
      · rw [subst_substAt_of_not_mem _ hx, substFresh_atomSubst_of_not_sub]
        intro hs
        exact hx (mem_metas_of_sub_encode _
          (hfresh.subterm_of_norm T.atomsFixed.1 T.atomsFixed.2 _ hs))

/-- **Reading back a term with `t`'s encoding for the atom of `?x`** is reading it back with `t`
for `?x`. -/
theorem decode_substFresh_atomSubst {x : TermMetaId} {t : Sig.GTermPattern} :
    ∀ w : Sig.GTerm, GTermPattern.decode (w.substFresh
        (atomSubst (OpenAtom.metaVar x.val).toNat t.encode)) =
      (GTermPattern.decode w).subst (substAt x t) := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      by_cases hb : b = (OpenAtom.metaVar x.val).toNat
      · subst hb
        simp [atomSubst, GTermPattern.decode, GTermPattern.decodeAtom, substAt]
      · simp only [GTerm.substFresh_fresh, atomSubst, hb, ↓reduceIte, GTermPattern.decode]
        cases ho : OpenAtom.ofNat b with
        | name k => rfl
        | metaVar n =>
            have hn : (⟨n⟩ : TermMetaId) ≠ x := fun hn => hb (by
              rw [← OpenAtom.toNat_ofNat b, ho, ← hn])
            simp [GTermPattern.decodeAtom, substAt, hn]
  | const c => rfl
  | func f args ih =>
      rw [GTerm.substFresh_func, GTermPattern.decode_func, GTermPattern.decode_func,
        GTermPattern.subst_func, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => ih a ha

/-- **The open normal form of a term with `t` for `?x`**, where `?x` lies below argument-wise
symbols only and `t` is its own open normal form, over a carrier that invents no fresh atom: the
open normal form of the term with `t` for `?x`. -/
theorem normPat_subst_of_belowArgwise {T : GTheory Sig} (hfresh : NormFreshSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t)
    {p : Sig.GTermPattern} (hp : p.belowArgwise T.argwise x = true) :
    Search.normPat T (p.subst (substAt x t)) = (Search.normPat T p).subst (substAt x t) := by
  have ht' : T.normTerm t.encode = t.encode := by
    have := congrArg GTermPattern.encode ht
    rwa [Search.normPat, GTermPattern.encode_decode] at this
  unfold Search.normPat
  rw [normTerm_encode_subst_of_belowArgwise hfresh ht' p hp, decode_substFresh_atomSubst]

/-! ## What the normal form names -/

/-- A metavariable of a term read back is an atom of the term. -/
theorem sub_of_mem_metas_decode {m : TermMetaId} :
    ∀ w : Sig.GTerm, m ∈ (GTermPattern.decode w).metas →
      (GTerm.fresh (OpenAtom.metaVar m.val).toNat).IsSubterm w := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      intro h
      simp only [GTermPattern.decode] at h
      cases ho : OpenAtom.ofNat b with
      | name k => simp [ho, GTermPattern.decodeAtom] at h
      | metaVar n =>
          simp only [ho, GTermPattern.decodeAtom, GTermPattern.metas_metaVar,
            List.mem_singleton] at h
          subst h
          rw [← ho, OpenAtom.toNat_ofNat]
          exact .refl _
  | const c => intro h; simp [GTermPattern.decode] at h
  | func f args ih =>
      intro h
      rw [GTermPattern.decode_func] at h
      simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := h
      exact .func ha (ih a ha hm)

/-- A fresh name of a term read back is an atom of the term. -/
theorem sub_of_fresh_mem_leaves_decode {k : Nat} :
    ∀ w : Sig.GTerm, GTerm.fresh k ∈ (GTermPattern.decode w).leaves →
      (GTerm.fresh (OpenAtom.name k).toNat).IsSubterm w := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      intro h
      simp only [GTermPattern.decode] at h
      cases ho : OpenAtom.ofNat b with
      | name j =>
          simp only [ho, GTermPattern.decodeAtom, GTermPattern.leaves, List.mem_singleton,
            GTerm.fresh.injEq] at h
          subst h
          rw [← ho, OpenAtom.toNat_ofNat]
          exact .refl _
      | metaVar n => simp [ho, GTermPattern.decodeAtom, GTermPattern.leaves] at h
  | const c => intro h; simp [GTermPattern.decode, GTermPattern.leaves] at h
  | func f args ih =>
      intro h
      rw [GTermPattern.decode_func, GTermPattern.leaves_func] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := h
      exact .func ha (ih a ha hm)

/-- An encoding mentions the atom of `~k` only where the pattern names `~k`. -/
theorem fresh_mem_leaves_of_sub_encode {k : Nat} :
    ∀ p : Sig.GTermPattern, (GTerm.fresh (OpenAtom.name k).toNat).IsSubterm p.encode →
      GTerm.fresh k ∈ p.leaves := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar n =>
      intro h
      simp only [GTermPattern.encode] at h
      exact absurd (OpenAtom.toNat_injective (eq_of_fresh_sub_fresh h)) (by simp)
  | fresh j =>
      intro h
      simp only [GTermPattern.encode] at h
      have := OpenAtom.toNat_injective (eq_of_fresh_sub_fresh h)
      simp only [OpenAtom.name.injEq] at this
      subst this
      simp [GTermPattern.leaves]
  | const c => intro h; exact absurd h not_fresh_sub_const
  | func f args ih =>
      intro h
      rw [GTermPattern.encode_func] at h
      cases h with
      | func ha hs =>
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          rw [GTermPattern.leaves_func]
          exact List.mem_flatMap.mpr ⟨q, hq, ih q hq hs⟩

/-- **Over a carrier that invents no fresh atom, the open normal form names no metavariable the
term does not.** -/
theorem mem_metas_normPat {T : GTheory Sig} (hfresh : NormFreshSubterm T.normTerm)
    {p : Sig.GTermPattern} {m : TermMetaId} (h : m ∈ (Search.normPat T p).metas) :
    m ∈ p.metas :=
  mem_metas_of_sub_encode p
    (hfresh.subterm_of_norm T.atomsFixed.1 T.atomsFixed.2 _ (sub_of_mem_metas_decode _ h))

/-- **And no fresh name the term does not.** -/
theorem fresh_mem_leaves_normPat {T : GTheory Sig} (hfresh : NormFreshSubterm T.normTerm)
    {p : Sig.GTermPattern} {k : Nat} (h : GTerm.fresh k ∈ (Search.normPat T p).leaves) :
    GTerm.fresh k ∈ p.leaves :=
  fresh_mem_leaves_of_sub_encode p
    (hfresh.subterm_of_norm T.atomsFixed.1 T.atomsFixed.2 _ (sub_of_fresh_mem_leaves_decode _ h))

/-! ## What a substitution keeps -/

/-- A pattern whose instance passes a test passes it: the substitution puts patterns in for
metavariables only, which pass every test. -/
theorem passes_of_passes_subst {P : ShapeTest Sig} {σ : TermMetaId → Sig.GTermPattern} :
    ∀ q : Sig.GTermPattern, (q.subst σ).passes P = true → q.passes P = true := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func, GTermPattern.passes_func, List.length_map, Bool.and_eq_true,
        List.all_eq_true] at h
      rw [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨h.1, fun a ha => ih a ha (h.2 _ (List.mem_map_of_mem ha))⟩

/-- A substitution keeps every name. -/
theorem mem_leaves_subst {σ : TermMetaId → Sig.GTermPattern} {l : Sig.GTerm} :
    ∀ q : Sig.GTermPattern, l ∈ q.leaves → l ∈ (q.subst σ).leaves := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ => intro h; simp [GTermPattern.leaves] at h
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.leaves_func] at h
      rw [GTermPattern.subst_func, GTermPattern.leaves_func]
      obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp h
      exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem ha, ih a ha hl⟩

/-- The names of a pattern with `t` for `?x` are the pattern's and `t`'s. -/
theorem mem_leaves_subst_substAt {x : TermMetaId} {t : Sig.GTermPattern} {l : Sig.GTerm} :
    ∀ p : Sig.GTermPattern, l ∈ (p.subst (substAt x t)).leaves → l ∈ p.leaves ∨ l ∈ t.leaves := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      simp only [GTermPattern.subst_metaVar, substAt] at h
      split at h
      · exact .inr h
      · simp [GTermPattern.leaves] at h
  | fresh _ | const _ => intro h; exact .inl h
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func, GTermPattern.leaves_func] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hl⟩ := by simpa only [List.mem_flatMap, List.mem_map] using h
      rcases ih a ha hl with h' | h'
      · exact .inl (by rw [GTermPattern.leaves_func]; exact List.mem_flatMap.mpr ⟨a, ha, h'⟩)
      · exact .inr h'

/-- A public name of a term read back is a public name of the term. -/
theorem sub_of_const_mem_leaves_decode {c : String} :
    ∀ w : Sig.GTerm, GTerm.const c ∈ (GTermPattern.decode w).leaves →
      (GTerm.const c : Sig.GTerm).IsSubterm w := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      intro h
      simp only [GTermPattern.decode] at h
      cases ho : OpenAtom.ofNat b with
      | name j => simp [ho, GTermPattern.decodeAtom, GTermPattern.leaves] at h
      | metaVar n => simp [ho, GTermPattern.decodeAtom, GTermPattern.leaves] at h
  | const c' =>
      intro h
      simp only [GTermPattern.decode, GTermPattern.leaves, List.mem_singleton,
        GTerm.const.injEq] at h
      subst h; exact .refl _
  | func f args ih =>
      intro h
      rw [GTermPattern.decode_func, GTermPattern.leaves_func] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := h
      exact .func ha (ih a ha hm)

/-- An encoding has a public name only where the pattern names it. -/
theorem const_mem_leaves_of_sub_encode {c : String} :
    ∀ p : Sig.GTermPattern, (GTerm.const c : Sig.GTerm).IsSubterm p.encode →
      GTerm.const c ∈ p.leaves := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; cases h
  | fresh k => intro h; cases h
  | const c' =>
      intro h
      cases h
      simp [GTermPattern.leaves]
  | func f args ih =>
      intro h
      rw [GTermPattern.encode_func] at h
      cases h with
      | func ha hs =>
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          rw [GTermPattern.leaves_func]
          exact List.mem_flatMap.mpr ⟨q, hq, ih q hq hs⟩

/-- **Over a carrier that invents no public name, the open normal form names no public name the
term does not.** -/
theorem const_mem_leaves_normPat {T : GTheory Sig} (hconst : NormConstSubterm T.normTerm)
    {p : Sig.GTermPattern} {c : String} (h : GTerm.const c ∈ (Search.normPat T p).leaves) :
    GTerm.const c ∈ p.leaves :=
  const_mem_leaves_of_sub_encode p
    (hconst.subterm_of_norm T.atomsFixed.1 T.atomsFixed.2 _ (sub_of_const_mem_leaves_decode _ h))

/-- A name of a pattern is no application. -/
theorem not_func_mem_leaves {f : Sig.FunSym} {args : List Sig.GTerm} :
    ∀ q : Sig.GTermPattern, GTerm.func f args ∉ q.leaves := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => simp [GTermPattern.leaves]
  | func g qs ih =>
      rw [GTermPattern.leaves_func]
      intro h
      obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp h
      exact ih a ha hl

/-- **Over a carrier that invents no name, a term's open normal form is declined only for a
destructor or a symbol at another arity**: it names no metavariable and no name the term does
not. -/
theorem normAccepts_iff_passes {T : GTheory Sig}
    (hnames : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm) (p : Sig.GTermPattern) :
    normAccepts (Search.normPat T p) p =
      (Search.normPat T p).passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) := by
  have hm : (Search.normPat T p).metas.all p.metas.contains = true := by
    simp only [List.all_eq_true, List.contains_iff_mem]
    exact fun m hm => mem_metas_normPat hnames.1 hm
  have hl : (Search.normPat T p).leaves.all p.leaves.contains = true := by
    simp only [List.all_eq_true, List.contains_iff_mem]
    intro l hl
    cases l with
    | fresh k => exact fresh_mem_leaves_normPat hnames.1 hl
    | const c => exact const_mem_leaves_normPat hnames.2 hl
    | func f args => exact absurd hl (not_func_mem_leaves _)
  simp only [normAccepts, hm, hl, Bool.and_true]

/-- **An argument of a term that is its own open normal form is its own open normal form**: a
subterm of a normal form is one (`GTheory.subtermNormal`). -/
theorem normPat_of_mem_args {T : GTheory Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : Search.normPat T (.func f args) = .func f args) {a : Sig.GTermPattern} (ha : a ∈ args) :
    Search.normPat T a = a := by
  have hn : T.normTerm (GTermPattern.func f args).encode = (GTermPattern.func f args).encode := by
    have := congrArg GTermPattern.encode h
    unfold Search.normPat at this
    rwa [GTermPattern.encode_decode] at this
  have hs : (a.encode).IsSubterm (GTermPattern.func f args).encode := by
    rw [GTermPattern.encode_func]
    exact .func (List.mem_map_of_mem ha) (.refl _)
  unfold Search.normPat
  rw [T.subtermNormal _ _ hn hs, GTermPattern.decode_encode]

/-- **A term that is its own open normal form is read as itself.** -/
theorem normBelow_of_normPat {T : GTheory Sig} :
    ∀ p : Sig.GTermPattern, Search.normPat T p = p → normBelow T p = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro h
      rw [normBelow_eq, h]
      split
      · rfl
      · simp only [belowArgs]
        congr 1
        exact (List.map_congr_left fun a ha => ih a ha (normPat_of_mem_args h ha)).trans
          (List.map_id _)
  | metaVar _ | fresh _ | const _ =>
      intro h
      rw [normBelow_eq, h]
      split <;> rfl

/-- **A term the engine reads as itself is read as itself with `t` for `?x`**, where `?x` lies
below argument-wise symbols only and `t` is its own open normal form, over a carrier that invents
no name.  By induction on the term: where its open normal form is taken, it is the term, so the
substituted term is its own open normal form (`normPat_subst_of_belowArgwise`) and its arguments
are; where it is declined, it is declined for a destructor or a symbol at another arity
(`normAccepts_iff_passes`), which the substituted normal form keeps, and the arguments are read
as themselves. -/
theorem normBelow_subst_of_belowArgwise {T : GTheory Sig}
    (hnames : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t) :
    ∀ p : Sig.GTermPattern, normBelow T p = p → p.belowArgwise T.argwise x = true →
      normBelow T (p.subst (substAt x t)) = p.subst (substAt x t) := by
  have htb : normBelow T t = t := normBelow_of_normPat t ht
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro hp _
      simp only [GTermPattern.subst_metaVar, substAt]
      split
      · exact htb
      · exact hp
  | fresh _ | const _ => intro hp _; exact hp
  | func f args ih =>
      intro hp hb
      by_cases hx : x ∈ (GTermPattern.func f args).metas
      swap
      · rw [subst_substAt_of_not_mem _ hx]; exact hp
      have hb' := belowArgwise_func hb hx
      have hq := normPat_subst_of_belowArgwise hnames.1 ht hb
      cases hacc : normAccepts (Search.normPat T (.func f args)) (.func f args)
      · -- declined: for its shape, which the substituted normal form keeps
        rw [normBelow_of_not_accepts hacc] at hp
        have hargs : ∀ a ∈ args, normBelow T a = a := by
          intro a ha
          simp only [belowArgs, GTermPattern.func.injEq, true_and] at hp
          have := congrArg (fun l => l[args.idxOf a]?) hp
          simp only [List.getElem?_map] at this
          rw [List.getElem?_idxOf ha] at this
          simpa using this
        have hdecl : normAccepts (Search.normPat T ((GTermPattern.func f args).subst (substAt x t)))
            ((GTermPattern.func f args).subst (substAt x t)) = false := by
          rw [normAccepts_iff_passes hnames, hq]
          rw [normAccepts_iff_passes hnames] at hacc
          rw [Bool.eq_false_iff]
          intro h'
          rw [passes_of_passes_subst _ h'] at hacc
          cases hacc
        rw [normBelow_of_not_accepts hdecl, GTermPattern.subst_func]
        simp only [belowArgs, GTermPattern.func.injEq, true_and]
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        simp only [Function.comp_apply]
        exact ih a ha (hargs a ha) (hb'.2 a ha)
      · -- taken: the term is its own open normal form, and so is the substituted term
        rw [normBelow_of_accepts hacc] at hp
        rw [hp] at hq
        exact normBelow_of_normPat _ hq

/-- **A term the engine reads as itself is read as itself with `t` for `?x`** (`normNodeTerm`),
where `?x` lies below argument-wise symbols only and `t` is its own open normal form, over a
carrier that invents no name. -/
theorem normNodeTerm_subst_of_belowArgwise {T : GTheory Sig}
    (hnames : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t)
    {p : Sig.GTermPattern} (hp : normNodeTerm T p = p) (hb : p.belowArgwise T.argwise x = true) :
    normNodeTerm T (p.subst (substAt x t)) = p.subst (substAt x t) := by
  unfold normNodeTerm at hp ⊢
  split
  · rfl
  rename_i hs
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp
  exact normBelow_subst_of_belowArgwise hnames ht p hp hb

/-! ## A constraint in normal form, under the substitution -/

/-- Terms whose applications are all at argument-wise symbols are read as they stand. -/
theorem map_normNodeTerm_of_evalNormalList {T : GTheory Sig} :
    ∀ {qs : List Sig.GTermPattern}, evalNormalList T qs = true → qs.map (normNodeTerm T) = qs
  | [], _ => rfl
  | q :: qs, h => by
      simp only [evalNormalList, Bool.and_eq_true] at h
      simp only [List.map_cons, normNodeTerm_of_evalNormal T h.1,
        map_normNodeTerm_of_evalNormalList h.2]

/-- What `Constraint.keepsNormal` asks of a term. -/
@[expose] def KeepsTerm (T : GTheory Sig) (x : TermMetaId) (p : Sig.GTermPattern) : Prop :=
  x ∈ p.metas → p.belowArgwise T.argwise x = true

/-- A substitution that is the identity, or `t` for `?x`. -/
@[expose] def IdOrSubst (x : TermMetaId) (t : Sig.GTermPattern)
    (σ : TermMetaId → Sig.GTermPattern) : Prop :=
  σ = (fun m => .metaVar m) ∨ σ = substAt x t

theorem subst_metaVar_self' (p : Sig.GTermPattern) : p.subst (fun m => .metaVar m) = p :=
  GTermPattern.subst_metaVar_self p

/-- **A term the engine reads as itself is read as itself under the identity or `t` for `?x`**,
where `KeepsTerm` holds of it. -/
theorem normNodeTerm_subst_idOrSubst {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t)
    {σ : TermMetaId → Sig.GTermPattern} (hσ : IdOrSubst x t σ) {p : Sig.GTermPattern}
    (hp : normNodeTerm T p = p) (hk : KeepsTerm T x p) :
    normNodeTerm T (p.subst σ) = p.subst σ := by
  rcases hσ with rfl | rfl
  · rw [subst_metaVar_self']; exact hp
  · by_cases hx : x ∈ p.metas
    · exact normNodeTerm_subst_of_belowArgwise hfresh ht hp (hk hx)
    · rw [subst_substAt_of_not_mem p hx]; exact hp

/-- A variable a substitution keeps is one of the substituted pattern where it is one of the
pattern. -/
theorem mem_metas_subst_of_keep {σ : TermMetaId → Sig.GTermPattern} {b : TermMetaId}
    (hb : σ b = .metaVar b) : ∀ p : Sig.GTermPattern, b ∈ p.metas → b ∈ (p.subst σ).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h
      subst h
      simp [hb]
  | fresh _ | const _ => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at h
      obtain ⟨q, hq, hm⟩ := h
      rw [GTermPattern.subst_func]
      simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨q, hq, rfl⟩, ih q hq hm⟩

theorem idOrSubst_shadowT {x : TermMetaId} {t : Sig.GTermPattern}
    {σ : TermMetaId → Sig.GTermPattern} (hσ : IdOrSubst x t σ) (y : TermMetaId) :
    IdOrSubst x t (shadowT σ y) := by
  rcases hσ with rfl | rfl
  · left; funext m; unfold shadowT; split <;> simp_all
  · by_cases hy : y = x
    · left; funext m; unfold shadowT substAt; split <;> simp_all
    · right; funext m; unfold shadowT substAt; split
      · rename_i hm; subst hm; simp [hy]
      · rfl

/-- What a keeping list of terms asks of each. -/
theorem keepsTerm_of_all {T : GTheory Sig} {x : TermMetaId} {ps : List Sig.GTermPattern}
    (h : ps.all (fun p => !p.metas.contains x || p.belowArgwise T.argwise x) = true) :
    ∀ p ∈ ps, KeepsTerm T x p := by
  intro p hp hx
  have := List.all_eq_true.mp h p hp
  simpa only [List.contains_iff_mem.mpr hx, Bool.not_true, Bool.false_or] using this

/-- An action read as itself has each term read as itself. -/
theorem normNode_eq_self_terms {T : GTheory Sig} {A : GActionPattern Sig}
    (h : A.normNode T = A) :
    ∀ p, (p ∈ match A with | .Fresh t | .K t | .KU t => [t] | .ProtoAction _ args => args) →
      normNodeTerm T p = p := by
  intro p hp
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GActionPattern.normNode, GActionPattern.Fresh.injEq, GActionPattern.K.injEq,
        GActionPattern.KU.injEq] at h
      simp only [List.mem_singleton] at hp
      subst hp; exact h
  | ProtoAction a args =>
      simp only [GActionPattern.normNode, GActionPattern.ProtoAction.injEq, true_and] at h
      have := congrArg (fun l => l[args.idxOf p]?) h
      simp only [List.getElem?_map] at this
      rw [List.getElem?_idxOf hp] at this
      simpa using this

/-- A list a map fixes has each element fixed. -/
theorem fixed_of_map_eq_self {α : Type _} {g : α → α} :
    ∀ {l : List α}, l.map g = l → ∀ a ∈ l, g a = a
  | [], _, _, h => by cases h
  | b :: bs, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact fixed_of_map_eq_self h.2 a ha

/-- The arguments of a term read as itself are read as themselves. -/
theorem normBelow_args {T : GTheory Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : normBelow T (.func f args) = .func f args) : ∀ a ∈ args, normBelow T a = a := by
  intro a ha
  cases hacc : normAccepts (Search.normPat T (.func f args)) (.func f args)
  · rw [normBelow_of_not_accepts hacc] at h
    simp only [belowArgs, GTermPattern.func.injEq, true_and] at h
    exact fixed_of_map_eq_self h a ha
  · rw [normBelow_of_accepts hacc] at h
    exact normBelow_of_normPat a (normPat_of_mem_args h ha)

theorem normNodeTerm_args {T : GTheory Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : normNodeTerm T (.func f args) = .func f args) : ∀ a ∈ args, normNodeTerm T a = a := by
  intro a ha
  unfold normNodeTerm at h ⊢
  split
  · rfl
  · rename_i hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    exact normBelow_args h a ha

theorem normNodeTerm_of_normPat {T : GTheory Sig} {p : Sig.GTermPattern}
    (h : Search.normPat T p = p) : normNodeTerm T p = p := by
  unfold normNodeTerm
  split
  · rfl
  · exact normBelow_of_normPat p h

/-- **A term that is its own open normal form is so read, whatever variables are bound.** -/
theorem normFree_of_normPat {T : GTheory Sig} (bound : List TermMetaId) :
    ∀ p : Sig.GTermPattern, Search.normPat T p = p → p.normFree T bound = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro h
      cases hb : (GTermPattern.func f args).metas.any bound.contains
      · rw [GTermPattern.normFree_of_free T hb]; exact normNodeTerm_of_normPat h
      · rw [GTermPattern.normFree_func_of_bound T hb]
        congr 1
        exact (List.map_congr_left fun a ha => ih a ha (normPat_of_mem_args h ha)).trans
          (List.map_id _)
  | metaVar m =>
      intro h
      cases hb : (GTermPattern.metaVar m : Sig.GTermPattern).metas.any bound.contains
      · rw [GTermPattern.normFree_of_free T hb]; exact normNodeTerm_of_normPat h
      · exact GTermPattern.normFree_metaVar_of_bound T hb
  | fresh _ | const _ =>
      intro h
      rw [GTermPattern.normFree_of_free T (by simp)]; exact normNodeTerm_of_normPat h

/-- **A term whose applications are all at argument-wise symbols is so read.** -/
theorem normFree_of_evalNormal {T : GTheory Sig} (bound : List TermMetaId) {p : Sig.GTermPattern}
    (h : evalNormal T p = true) : p.normFree T bound = p := by
  apply normFree_of_normPat bound p
  unfold Search.normPat
  rw [normTerm_encode_of_evalNormal T p h, GTermPattern.decode_encode]

/-- **A term so read keeps it under the identity or `t` for `?x`**, the variables bound in scope
kept by the substitution, where `KeepsTerm` holds of it. -/
theorem normFree_subst_idOrSubst {T : GTheory Sig}
    (hnames : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t)
    {σ : TermMetaId → Sig.GTermPattern} (hσ : IdOrSubst x t σ) {bound : List TermMetaId}
    (hb : ∀ b ∈ bound, σ b = .metaVar b) :
    ∀ p : Sig.GTermPattern, p.normFree T bound = p → KeepsTerm T x p →
      (p.subst σ).normFree T bound = p.subst σ := by
  rcases hσ with rfl | rfl
  · intro p hp _; rw [subst_metaVar_self']; exact hp
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro hp _
      simp only [GTermPattern.subst_metaVar, substAt]
      split
      · exact normFree_of_normPat bound t ht
      · exact hp
  | fresh _ | const _ => intro hp _; exact hp
  | func f args ih =>
      intro hp hk
      by_cases hx : x ∈ (GTermPattern.func f args).metas
      swap
      · rw [subst_substAt_of_not_mem _ hx]; exact hp
      have hb' := belowArgwise_func (hk hx) hx
      have hka : ∀ a ∈ args, KeepsTerm T x a := fun a ha _ => hb'.2 a ha
      have hsub : ∀ b ∈ bound, ∀ q : Sig.GTermPattern, b ∈ q.metas →
          b ∈ (q.subst (substAt x t)).metas := fun b hbb q hq =>
        mem_metas_subst_of_keep (hb b hbb) q hq
      cases hpb : (GTermPattern.func f args).metas.any bound.contains
      · -- no bound variable: the term is read in normal form
        rw [GTermPattern.normFree_of_free T hpb] at hp
        have hfree : ∀ a ∈ args, a.metas.any bound.contains = false := by
          intro a ha
          rw [Bool.eq_false_iff]
          intro h
          obtain ⟨b, hb1, hb2⟩ := List.any_eq_true.mp h
          rw [Bool.eq_false_iff] at hpb
          apply hpb
          exact List.any_eq_true.mpr ⟨b, by
            simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hb1⟩, hb2⟩
        cases hsb : ((GTermPattern.func f args).subst (substAt x t)).metas.any bound.contains
        · rw [GTermPattern.normFree_of_free T hsb]
          exact normNodeTerm_subst_of_belowArgwise hnames ht hp (hk hx)
        · rw [GTermPattern.subst_func] at hsb ⊢
          rw [GTermPattern.normFree_func_of_bound T hsb]
          congr 1
          rw [List.map_map]
          refine List.map_congr_left fun a ha => ?_
          simp only [Function.comp_apply]
          refine ih a ha ?_ (hka a ha)
          rw [GTermPattern.normFree_of_free T (hfree a ha)]
          exact normNodeTerm_args hp a ha
      · -- a bound variable: the head stays, the arguments read so
        rw [GTermPattern.normFree_func_of_bound T hpb] at hp
        simp only [GTermPattern.func.injEq, true_and] at hp
        have hsb : ((GTermPattern.func f args).subst (substAt x t)).metas.any bound.contains
            = true := by
          obtain ⟨b, hb1, hb2⟩ := List.any_eq_true.mp hpb
          exact List.any_eq_true.mpr
            ⟨b, hsub b (List.contains_iff_mem.mp hb2) _ hb1, hb2⟩
        rw [GTermPattern.subst_func] at hsb ⊢
        rw [GTermPattern.normFree_func_of_bound T hsb]
        congr 1
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        simp only [Function.comp_apply]
        exact ih a ha (fixed_of_map_eq_self hp a ha) (hka a ha)

/-- **An atom in normal form keeps it under the identity or `t` for `?x`**, the variables bound
in scope kept. -/
theorem _root_.Tamalean.Core.FormulaAtom.toNormal_subst_idOrSubst {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : Search.normPat T t = t) (bound : List TermMetaId) {σ : TermMetaId → Sig.GTermPattern}
    (ρ : TimeMetaId → TimeMetaId) (hσ : IdOrSubst x t σ) (hb : ∀ b ∈ bound, σ b = .metaVar b)
    (a : FormulaAtom Sig) {pol : Bool}
    (hk : ∀ p ∈ (NNFFormula.atom pol a).terms, KeepsTerm T x p)
    (ha : a.toNormal T bound = a) :
    (a.subst σ ρ).toNormal T bound = a.subst σ ρ := by
  have key := normFree_subst_idOrSubst hfresh ht hσ hb
  cases a with
  | action A i =>
      simp only [FormulaAtom.toNormal, FormulaAtom.action.injEq, and_true] at ha
      simp only [FormulaAtom.subst, FormulaAtom.toNormal, FormulaAtom.action.injEq, and_true]
      cases A with
      | Fresh q | K q | KU q =>
          simp only [GActionPattern.normFree, GActionPattern.Fresh.injEq, GActionPattern.K.injEq,
            GActionPattern.KU.injEq] at ha
          simp only [GActionPattern.subst, GActionPattern.normFree]
          rw [key q ha (hk q (by simp [NNFFormula.terms]))]
      | ProtoAction s args =>
          simp only [GActionPattern.normFree, GActionPattern.ProtoAction.injEq, true_and] at ha
          simp only [GActionPattern.subst, GActionPattern.normFree, List.map_map]
          congr 1
          refine (List.map_congr_left fun q hq => ?_).trans rfl
          simp only [Function.comp_apply]
          exact key q (fixed_of_map_eq_self ha q hq) (hk q (by simpa [NNFFormula.terms] using hq))
  | mEq l r =>
      simp only [FormulaAtom.toNormal, FormulaAtom.mEq.injEq] at ha
      simp only [FormulaAtom.subst, FormulaAtom.toNormal,
        key l ha.1 (hk l (by simp [NNFFormula.terms])),
        key r ha.2 (hk r (by simp [NNFFormula.terms]))]
  | tLt i j | tEq i j => rfl

/-- **A formula in normal form keeps it under the identity or `t` for `?x`**, the variables bound
in scope kept, under every binder. -/
theorem _root_.Tamalean.Core.NNFFormula.toNormal_subst_idOrSubst {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : Search.normPat T t = t) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (σ : TermMetaId → Sig.GTermPattern)
      (ρ : TimeMetaId → TimeMetaId), IdOrSubst x t σ → (∀ b ∈ bound, σ b = .metaVar b) →
      (∀ p ∈ φ.terms, KeepsTerm T x p) → φ.toNormal T bound = φ →
      (φ.subst σ ρ).toNormal T bound = φ.subst σ ρ
  | .tt, _, _, _, _, _, _, _ => rfl
  | .ff, _, _, _, _, _, _, _ => rfl
  | .atom b a, bound, σ, ρ, hσ, hb, hk, h => by
      simp only [NNFFormula.toNormal, NNFFormula.atom.injEq, true_and] at h
      simp only [NNFFormula.subst, NNFFormula.toNormal]
      rw [FormulaAtom.toNormal_subst_idOrSubst hfresh ht bound ρ hσ hb a hk h]
  | .and l r, bound, σ, ρ, hσ, hb, hk, h | .or l r, bound, σ, ρ, hσ, hb, hk, h => by
      simp only [NNFFormula.toNormal, NNFFormula.and.injEq, NNFFormula.or.injEq] at h
      simp only [NNFFormula.subst, NNFFormula.toNormal,
        l.toNormal_subst_idOrSubst hfresh ht bound σ ρ hσ hb
          (fun p hp => hk p (List.mem_append_left _ hp)) h.1,
        r.toNormal_subst_idOrSubst hfresh ht bound σ ρ hσ hb
          (fun p hp => hk p (List.mem_append_right _ hp)) h.2]
  | .allM k y body, bound, σ, ρ, hσ, hb, hk, h | .exM k y body, bound, σ, ρ, hσ, hb, hk, h => by
      simp only [NNFFormula.toNormal, NNFFormula.allM.injEq, NNFFormula.exM.injEq, true_and] at h
      have hb' : ∀ b ∈ y :: bound, shadowT σ y b = .metaVar b := by
        intro b hb''
        unfold shadowT
        split
        · rename_i h'; rw [h']
        · rcases List.mem_cons.mp hb'' with h' | h'
          · contradiction
          · exact hb b h'
      simp only [NNFFormula.subst, NNFFormula.toNormal,
        body.toNormal_subst_idOrSubst hfresh ht (y :: bound) _ ρ (idOrSubst_shadowT hσ y) hb'
          hk h]
  | .allT i body, bound, σ, ρ, hσ, hb, hk, h | .exT i body, bound, σ, ρ, hσ, hb, hk, h => by
      simp only [NNFFormula.toNormal, NNFFormula.allT.injEq, NNFFormula.exT.injEq, true_and] at h
      simp only [NNFFormula.subst, NNFFormula.toNormal,
        body.toNormal_subst_idOrSubst hfresh ht bound σ _ hσ hb hk h]

theorem evalNormalList_mem {T : GTheory Sig} :
    ∀ {qs : List Sig.GTermPattern}, evalNormalList T qs = true → ∀ q ∈ qs, evalNormal T q = true
  | [], _, _, h => by cases h
  | a :: as, h, q, hq => by
      simp only [evalNormalList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.1
      · exact evalNormalList_mem h.2 q hq

/-- A formula whose terms are all at argument-wise symbols is its own normal form. -/
theorem _root_.Tamalean.Core.NNFFormula.toNormal_of_argwiseOnly {T : GTheory Sig} :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), φ.argwiseOnly T = true →
      φ.toNormal T bound = φ
  | .tt, _, _ | .ff, _, _ => rfl
  | .atom b a, bound, h => by
      cases a with
      | action A i =>
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal]
          cases A with
          | Fresh q | K q | KU q =>
              simp only [NNFFormula.argwiseOnly, GActionPattern.argwiseOnly] at h
              simp only [GActionPattern.normFree, normFree_of_evalNormal bound h]
          | ProtoAction s args =>
              simp only [NNFFormula.argwiseOnly, GActionPattern.argwiseOnly] at h
              simp only [GActionPattern.normFree,
                List.map_congr_left fun q hq => normFree_of_evalNormal bound
                  (evalNormalList_mem h q hq), List.map_id']
      | mEq l r =>
          simp only [NNFFormula.argwiseOnly, Bool.and_eq_true] at h
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal, normFree_of_evalNormal bound h.1,
            normFree_of_evalNormal bound h.2]
      | tLt i j | tEq i j => rfl
  | .and l r, bound, h | .or l r, bound, h => by
      simp only [NNFFormula.argwiseOnly, Bool.and_eq_true] at h
      simp only [NNFFormula.toNormal, l.toNormal_of_argwiseOnly bound h.1,
        r.toNormal_of_argwiseOnly bound h.2]
  | .allM k y f, bound, h | .exM k y f, bound, h => by
      simp only [NNFFormula.toNormal, f.toNormal_of_argwiseOnly (y :: bound) h]
  | .allT i f, bound, h | .exT i f, bound, h => by
      simp only [NNFFormula.toNormal, f.toNormal_of_argwiseOnly bound h]

/-- **A constraint in normal form keeps it under the substitution of `t` for `?x`**, where it
stays normal without being renormalized (`Constraint.keepsNormal`), `t` is its own open normal
form and the carrier invents no fresh atom: the checker may then write it as the substitution
gives it (`Constraint.substituteNormal`). -/
theorem Constraint.toNormal_substitute_of_keepsNormal {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm ∧ NormConstSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : Search.normPat T t = t) {c : Constraint Sig} (hc : c.toNormal T = c)
    (hk : c.keepsNormal T x = true) :
    (c.substitute T x t).toNormal T = c.substitute T x t := by
  by_cases hs : T.constructorStructural = true
  · exact Constraint.toNormal_of_structural hs _
  have hs' : T.constructorStructural = false := by simpa using hs
  have hkt := keepsTerm_of_all hk
  cases c with
  | formula φ =>
      have hφ : φ.toNormal T [] = φ := by
        unfold Constraint.toNormal at hc
        by_cases ha : (Constraint.formula φ).argwiseOnly T = true
        · exact φ.toNormal_of_argwiseOnly [] ha
        · simp only [hs', ha, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            Constraint.formula.injEq] at hc
          exact hc
      simp only [Constraint.substitute, substFormula]
      split
      · exact hc
      split
      · unfold Constraint.toNormal
        split
        · rfl
        · simp only [Constraint.formula.injEq]
          exact φ.toNormal_subst_idOrSubst hfresh ht [] (substAt x t) id (.inr rfl)
            (fun _ h => by cases h) hkt hφ
      · exact hc
  | termCondition d =>
      have hp : normNodeTerm T (condPattern d) = condPattern d := by
        unfold Constraint.toNormal at hc
        by_cases ha : (Constraint.termCondition d).argwiseOnly T = true
        · cases d <;> exact normNodeTerm_of_evalNormal T ha
        · simp only [hs', ha, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            Constraint.termCondition.injEq] at hc
          cases d <;> simp_all [GTermCondition.toNormal, condPattern]
      have hk' := hkt (condPattern d) (by simp [Constraint.normTerms])
      unfold Constraint.toNormal
      split
      · rfl
      · simp only [Constraint.substitute, Constraint.termCondition.injEq]
        cases d <;> simp only [condPattern] at hp hk' <;>
          simp only [GTermCondition.subst, GTermCondition.toNormal] <;>
          rw [normNodeTerm_subst_idOrSubst hfresh ht (.inr rfl) hp hk']
  | node s n =>
      have hinst : ∀ q ∈ n.inst, normNodeTerm T q = q := by
        unfold Constraint.toNormal at hc
        by_cases ha : (Constraint.node s n).argwiseOnly T = true
        · simp only [Constraint.argwiseOnly] at ha
          have key : ∀ qs : List Sig.GTermPattern, evalNormalList T qs = true →
              ∀ q ∈ qs, normNodeTerm T q = q := by
            intro qs
            induction qs with
            | nil => intro _ q hq; cases hq
            | cons a as ih =>
                intro hqs q hq
                simp only [evalNormalList, Bool.and_eq_true] at hqs
                rcases List.mem_cons.mp hq with rfl | hq
                · exact normNodeTerm_of_evalNormal T hqs.1
                · exact ih hqs.2 q hq
          exact key _ ha
        · simp only [hs', ha, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            Constraint.node.injEq, true_and] at hc
          intro q hq
          have := congrArg (fun m => m.inst[n.inst.idxOf q]?) hc
          simp only [Node.toNormal, List.getElem?_map] at this
          rw [List.getElem?_idxOf hq] at this
          simpa using this
      unfold Constraint.toNormal
      split
      · rfl
      · simp only [Constraint.substitute, Constraint.node.injEq, true_and, Node.toNormal,
          Node.subst, List.map_map]
        congr 1
        refine (List.map_congr_left fun q hq => ?_).trans rfl
        simp only [Function.comp_apply]
        exact normNodeTerm_subst_idOrSubst hfresh ht (.inr rfl) (hinst q hq)
          (hkt q (by simpa [Constraint.normTerms] using hq))
  | edge _ _ _ _ | chain _ _ _ _ | last _ => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split <;> (unfold Constraint.toNormal; split <;> rfl)

end Tamalean.Core.Refutation.Checker



