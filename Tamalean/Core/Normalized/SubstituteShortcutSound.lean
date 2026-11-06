module

public import Tamalean.Engine.Proof.Checker.Substitute
public import Tamalean.Core.Normalized.NodeNormalSound
import Tamalean.Core.Theory.FreshSubstSound
import Tamalean.Core.Theory.FreshSubtermSound
import Tamalean.Core.Normalized.ConstraintNormalSound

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
    ∀ p : Sig.GTermPattern, (GTerm.fresh (Atom.metaVar m.val).toNat).IsSubterm p.encode →
      m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar n =>
      intro h
      simp only [GTermPattern.encode] at h
      have := Atom.toNat_injective (eq_of_fresh_sub_fresh h)
      simp only [Atom.metaVar.injEq] at this
      simp only [GTermPattern.metas_metaVar, List.mem_singleton]
      cases m; cases n; simp_all
  | fresh k =>
      intro h
      simp only [GTermPattern.encode] at h
      exact absurd (Atom.toNat_injective (eq_of_fresh_sub_fresh h)) (by simp)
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
        (T.normTerm p.encode).substFresh (atomSubst (Atom.metaVar x.val).toNat t.encode) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _
      by_cases hm : m = x
      · subst hm
        simp only [GTermPattern.subst_metaVar, substAt, ↓reduceIte, ht, GTermPattern.encode,
          T.atomsFixed.1, GTerm.substFresh_fresh, atomSubst]
      · have hne : (Atom.metaVar m.val).toNat ≠ (Atom.metaVar x.val).toNat := fun h => hm (by
          have := Atom.toNat_injective h
          simp only [Atom.metaVar.injEq] at this
          cases m; cases x; simp_all)
        simp only [GTermPattern.subst_metaVar, substAt, hm, ↓reduceIte, GTermPattern.encode,
          T.atomsFixed.1, GTerm.substFresh_fresh, atomSubst, hne]
  | fresh k =>
      intro _
      have hne : (Atom.name k).toNat ≠ (Atom.metaVar x.val).toNat := fun h => by
        simpa using Atom.toNat_injective h
      show T.normTerm (GTerm.fresh (Atom.name k).toNat) =
        (T.normTerm (GTerm.fresh (Atom.name k).toNat)).substFresh _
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
        (atomSubst (Atom.metaVar x.val).toNat t.encode)) =
      (GTermPattern.decode w).subst (substAt x t) := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      by_cases hb : b = (Atom.metaVar x.val).toNat
      · subst hb
        simp [atomSubst, GTermPattern.decode, GTermPattern.decodeAtom, substAt]
      · simp only [GTerm.substFresh_fresh, atomSubst, hb, ↓reduceIte, GTermPattern.decode]
        cases ho : Atom.ofNat b with
        | name k => rfl
        | metaVar n =>
            have hn : (⟨n⟩ : TermMetaId) ≠ x := fun hn => hb (by
              rw [← Atom.toNat_ofNat b, ho, ← hn])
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
      (GTerm.fresh (Atom.metaVar m.val).toNat).IsSubterm w := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      intro h
      simp only [GTermPattern.decode] at h
      cases ho : Atom.ofNat b with
      | name k => simp [ho, GTermPattern.decodeAtom] at h
      | metaVar n =>
          simp only [ho, GTermPattern.decodeAtom, GTermPattern.metas_metaVar,
            List.mem_singleton] at h
          subst h
          rw [← ho, Atom.toNat_ofNat]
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
      (GTerm.fresh (Atom.name k).toNat).IsSubterm w := by
  intro w
  induction w using GTerm.inductionOn with
  | fresh b =>
      intro h
      simp only [GTermPattern.decode] at h
      cases ho : Atom.ofNat b with
      | name j =>
          simp only [ho, GTermPattern.decodeAtom, GTermPattern.leaves, List.mem_singleton,
            GTerm.fresh.injEq] at h
          subst h
          rw [← ho, Atom.toNat_ofNat]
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
    ∀ p : Sig.GTermPattern, (GTerm.fresh (Atom.name k).toNat).IsSubterm p.encode →
      GTerm.fresh k ∈ p.leaves := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar n =>
      intro h
      simp only [GTermPattern.encode] at h
      exact absurd (Atom.toNat_injective (eq_of_fresh_sub_fresh h)) (by simp)
  | fresh j =>
      intro h
      simp only [GTermPattern.encode] at h
      have := Atom.toNat_injective (eq_of_fresh_sub_fresh h)
      simp only [Atom.name.injEq] at this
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

theorem mem_consts {p : Sig.GTermPattern} {c : String} :
    c ∈ p.consts ↔ GTerm.const c ∈ p.leaves := by
  unfold GTermPattern.consts
  constructor
  · intro h
    obtain ⟨l, hl, hc⟩ := List.mem_filterMap.mp h
    cases l <;> simp_all
  · intro h
    exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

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

/-! ## The reading of a term, under the substitution -/

/-- **A term the engine reads as itself is read as itself with `t` for `?x`**, where `?x` lies
below argument-wise symbols only, `t` is its own open normal form and names only public names
the term names, over a carrier that invents no fresh atom.  A normal form taken stays the term's;
one declined stays declined: a destructor or a symbol at another arity stays, the normal form names
no metavariable and no fresh name the term does not, and a public name only where `t` does not
give it. -/
theorem normNodeTerm_subst_of_belowArgwise {T : GTheory Sig} (hfresh : NormFreshSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t)
    {p : Sig.GTermPattern} (hp : normNodeTerm T p = p) (hb : p.belowArgwise T.argwise x = true)
    (hc : t.consts.all p.consts.contains = true) :
    normNodeTerm T (p.subst (substAt x t)) = p.subst (substAt x t) := by
  unfold normNodeTerm at hp ⊢
  split
  · rfl
  rename_i hs
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hp
  dsimp only at hp ⊢
  rw [normPat_subst_of_belowArgwise hfresh ht hb]
  generalize hq : Search.normPat T p = q at hp
  split
  · rename_i hacc
    -- the substituted normal form is taken: so is the normal form for the term, which is the term
    have hacc' : (q.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) &&
        q.metas.all p.metas.contains && q.leaves.all p.leaves.contains) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hacc ⊢
      refine ⟨⟨passes_of_passes_subst q hacc.1.1, fun m hm => ?_⟩, fun l hl => ?_⟩
      · exact mem_metas_normPat hfresh (hq ▸ hm)
      · cases l with
        | fresh k => exact fresh_mem_leaves_normPat hfresh (hq ▸ hl)
        | const c =>
            rcases mem_leaves_subst_substAt p (hacc.2 _ (mem_leaves_subst q hl)) with h' | h'
            · exact h'
            · simp only [List.all_eq_true, List.contains_iff_mem] at hc
              exact mem_consts.mp (hc c (mem_consts.mpr h'))
        | func f args => exact absurd hl (not_func_mem_leaves q)
    simp only [hacc', ↓reduceIte] at hp
    rw [hp]
  · rfl

/-! ## A constraint in normal form, under the substitution -/

/-- A term whose applications are all at argument-wise symbols is its own open normal form. -/
theorem normTerm_encode_of_evalNormal {T : GTheory Sig} :
    ∀ p : Sig.GTermPattern, evalNormal T p = true → T.normTerm p.encode = p.encode := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ => intro _; exact T.atomsFixed.1 _
  | const c => intro _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro h
      have h' : T.argwise f = true ∧ evalNormalList T args = true := by
        simpa [evalNormal] using h
      have hl : ∀ q ∈ args, evalNormal T q = true := by
        have key : ∀ qs : List Sig.GTermPattern, evalNormalList T qs = true →
            ∀ q ∈ qs, evalNormal T q = true := by
          intro qs
          induction qs with
          | nil => intro _ q hq; cases hq
          | cons a as iha =>
              intro hqs q hq
              simp only [evalNormalList, Bool.and_eq_true] at hqs
              rcases List.mem_cons.mp hq with rfl | hq
              · exact hqs.1
              · exact iha hqs.2 q hq
        exact key args h'.2
      rw [GTermPattern.encode_func, T.argwise_sound f h'.1, List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      simp only [Function.comp_apply]
      exact ih q hq (hl q hq)

/-- **A term whose applications are all at argument-wise symbols is read as it stands.** -/
theorem normNodeTerm_of_evalNormal {T : GTheory Sig} {p : Sig.GTermPattern}
    (h : evalNormal T p = true) : normNodeTerm T p = p := by
  have hq : Search.normPat T p = p := by
    unfold Search.normPat
    rw [normTerm_encode_of_evalNormal p h, GTermPattern.decode_encode]
  unfold normNodeTerm
  split
  · rfl
  · simp only [hq, ite_self]

/-- Terms whose applications are all at argument-wise symbols are read as they stand. -/
theorem map_normNodeTerm_of_evalNormalList {T : GTheory Sig} :
    ∀ {qs : List Sig.GTermPattern}, evalNormalList T qs = true → qs.map (normNodeTerm T) = qs
  | [], _ => rfl
  | q :: qs, h => by
      simp only [evalNormalList, Bool.and_eq_true] at h
      simp only [List.map_cons, normNodeTerm_of_evalNormal h.1,
        map_normNodeTerm_of_evalNormalList h.2]

/-- What `Constraint.keepsNormal` asks of a term. -/
@[expose] def KeepsTerm (T : GTheory Sig) (x : TermMetaId) (t p : Sig.GTermPattern) : Prop :=
  x ∈ p.metas → p.belowArgwise T.argwise x = true ∧ t.consts.all p.consts.contains = true

/-- A substitution that is the identity, or `t` for `?x`. -/
@[expose] def IdOrSubst (x : TermMetaId) (t : Sig.GTermPattern)
    (σ : TermMetaId → Sig.GTermPattern) : Prop :=
  σ = (fun m => .metaVar m) ∨ σ = substAt x t

theorem subst_metaVar_self : ∀ p : Sig.GTermPattern, p.subst (fun m => .metaVar m) = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => rfl
  | func f args ih =>
      rw [GTermPattern.subst_func]
      congr 1
      exact (List.map_congr_left fun q hq => ih q hq).trans (List.map_id _)

/-- **A term the engine reads as itself is read as itself under the identity or `t` for `?x`**,
where `KeepsTerm` holds of it. -/
theorem normNodeTerm_subst_idOrSubst {T : GTheory Sig} (hfresh : NormFreshSubterm T.normTerm)
    {x : TermMetaId} {t : Sig.GTermPattern} (ht : Search.normPat T t = t)
    {σ : TermMetaId → Sig.GTermPattern} (hσ : IdOrSubst x t σ) {p : Sig.GTermPattern}
    (hp : normNodeTerm T p = p) (hk : KeepsTerm T x t p) :
    normNodeTerm T (p.subst σ) = p.subst σ := by
  rcases hσ with rfl | rfl
  · rw [subst_metaVar_self]; exact hp
  · by_cases hx : x ∈ p.metas
    · exact normNodeTerm_subst_of_belowArgwise hfresh ht hp (hk hx).1 (hk hx).2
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
theorem keepsTerm_of_all {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {ps : List Sig.GTermPattern}
    (h : ps.all (fun p => !p.metas.contains x ||
      (p.belowArgwise T.argwise x && t.consts.all p.consts.contains)) = true) :
    ∀ p ∈ ps, KeepsTerm T x t p := by
  intro p hp hx
  have := List.all_eq_true.mp h p hp
  simp only [List.contains_iff_mem.mpr hx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this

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

/-- **An atom in normal form keeps it under the identity or `t` for `?x`**, the variables bound
in scope kept. -/
theorem _root_.Tamalean.Core.FormulaAtom.toNormal_subst_idOrSubst {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm) {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : Search.normPat T t = t) (bound : List TermMetaId) {σ : TermMetaId → Sig.GTermPattern}
    (ρ : TimeMetaId → TimeMetaId) (hσ : IdOrSubst x t σ) (hb : ∀ b ∈ bound, σ b = .metaVar b)
    (a : FormulaAtom Sig) {pol : Bool}
    (hk : ∀ p ∈ (NNFFormula.atom pol a).terms, KeepsTerm T x t p)
    (ha : a.toNormal T bound = a) :
    (a.subst σ ρ).toNormal T bound = a.subst σ ρ := by
  have hkeep : ∀ p : Sig.GTermPattern, (p.metas.any bound.contains) = true →
      ((p.subst σ).metas.any bound.contains) = true := by
    intro p hp
    obtain ⟨b, hbp, hbb⟩ := List.any_eq_true.mp hp
    exact List.any_eq_true.mpr ⟨b, mem_metas_subst_of_keep (hb b (List.contains_iff_mem.mp hbb))
      p hbp, hbb⟩
  cases a with
  | action A i =>
      simp only [FormulaAtom.subst, FormulaAtom.toNormal]
      split
      · rfl
      · rename_i hnb
        congr 1
        simp only [FormulaAtom.toNormal] at ha
        split at ha
        · rename_i hAb
          exfalso; apply hnb
          cases A <;> simp only [GActionPattern.subst, GActionPattern.metas] at hAb ⊢
          all_goals first
            | exact hkeep _ hAb
            | (obtain ⟨b, hbp, hbb⟩ := List.any_eq_true.mp hAb
               simp only [List.mem_flatMap] at hbp
               obtain ⟨q, hq, hbq⟩ := hbp
               exact List.any_eq_true.mpr ⟨b, List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hq,
                 mem_metas_subst_of_keep (hb b (List.contains_iff_mem.mp hbb)) q hbq⟩, hbb⟩)
        · simp only [FormulaAtom.action.injEq, and_true] at ha
          have hterms := normNode_eq_self_terms ha
          cases A with
          | Fresh q | K q | KU q =>
              simp only [GActionPattern.subst, GActionPattern.normNode]
              congr 1
              exact normNodeTerm_subst_idOrSubst hfresh ht hσ (hterms q (by simp))
                (hk q (by simp [NNFFormula.terms]))
          | ProtoAction s args =>
              simp only [GActionPattern.subst, GActionPattern.normNode, List.map_map]
              congr 1
              refine (List.map_congr_left fun q hq => ?_).trans rfl
              simp only [Function.comp_apply]
              exact normNodeTerm_subst_idOrSubst hfresh ht hσ (hterms q hq)
                (hk q (by simpa [NNFFormula.terms] using hq))
  | mEq l r =>
      simp only [FormulaAtom.subst, FormulaAtom.toNormal]
      split
      · rfl
      · rename_i hnb
        simp only [FormulaAtom.toNormal] at ha
        split at ha
        · rename_i hlr
          exfalso; apply hnb
          simp only [Bool.or_eq_true] at hlr ⊢
          exact hlr.imp (hkeep l) (hkeep r)
        · simp only [FormulaAtom.mEq.injEq] at ha
          rw [normNodeTerm_subst_idOrSubst hfresh ht hσ ha.1 (hk l (by simp [NNFFormula.terms])),
            normNodeTerm_subst_idOrSubst hfresh ht hσ ha.2 (hk r (by simp [NNFFormula.terms]))]
  | tLt i j | tEq i j => rfl

/-- **A formula in normal form keeps it under the identity or `t` for `?x`**, the variables bound
in scope kept, under every binder. -/
theorem _root_.Tamalean.Core.NNFFormula.toNormal_subst_idOrSubst {T : GTheory Sig}
    (hfresh : NormFreshSubterm T.normTerm) {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : Search.normPat T t = t) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (σ : TermMetaId → Sig.GTermPattern)
      (ρ : TimeMetaId → TimeMetaId), IdOrSubst x t σ → (∀ b ∈ bound, σ b = .metaVar b) →
      (∀ p ∈ φ.terms, KeepsTerm T x t p) → φ.toNormal T bound = φ →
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

/-- A formula whose terms are all at argument-wise symbols is its own normal form. -/
theorem _root_.Tamalean.Core.NNFFormula.toNormal_of_argwiseOnly {T : GTheory Sig} :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), φ.argwiseOnly T = true →
      φ.toNormal T bound = φ
  | .tt, _, _ | .ff, _, _ => rfl
  | .atom b a, bound, h => by
      cases a with
      | action A i =>
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal]
          split
          · rfl
          · cases A <;> simp only [NNFFormula.argwiseOnly, GActionPattern.argwiseOnly] at h <;>
              simp only [GActionPattern.normNode]
            all_goals first
              | rw [normNodeTerm_of_evalNormal h]
              | rw [map_normNodeTerm_of_evalNormalList h]
      | mEq l r =>
          simp only [NNFFormula.argwiseOnly, Bool.and_eq_true] at h
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal, normNodeTerm_of_evalNormal h.1,
            normNodeTerm_of_evalNormal h.2, ite_self]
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
    (hfresh : NormFreshSubterm T.normTerm) {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : Search.normPat T t = t) {c : Constraint Sig} (hc : c.toNormal T = c)
    (hk : c.keepsNormal T x t = true) :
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
        · cases d <;> exact normNodeTerm_of_evalNormal ha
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
                · exact normNodeTerm_of_evalNormal hqs.1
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
  | edge _ _ _ _ | chain _ _ _ _ => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split <;> (unfold Constraint.toNormal; split <;> rfl)

end Tamalean.Core.Refutation.Checker



