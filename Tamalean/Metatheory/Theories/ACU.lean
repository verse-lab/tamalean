module

public import Tamalean.Engine.Theory.XorNormalize
public import Tamalean.Metatheory.Theory.ACNormalizeSpec
import Tamalean.Metatheory.ModuloE.EquationsSound
import Tamalean.Metatheory.Theory.BagCountSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# AC with a unit: the structural layer shared by xor and the DH monoid

An associative-commutative symbol `op` with a unit `u` (a **0-ary function symbol**,
`.func u []`, not a `.const`) has a canonical representation as a sorted list of
*atoms*: `xflat op u` flattens the `op`-spine on both sides and drops `u`, and
`encode op u` rebuilds a left comb (`u` for the empty list).  Two theories are built on
it:

* xor (`Xor.xorTop`): unit `zero`, plus nilpotence (`cancelPairs`);
* the DH monoid (`DHMonoid.mulN`): unit `one`, no cancellation.

This module is the part of their specifications that does not depend on which.

* §1 — atoms and the `xflat`/`encode` algebra: `xflat_encode` (flattening undoes
  encoding), the ACU induction principle `atomInduction`, and `encode_eq_fresh`;
* §2 — the equational steps, for **any** theory `E` that contains AC for `op` and the
  unit law `op(x, u) = x` (`HasACU`): every term equals the encoding of its atom list
  (`eq_encode_xflat`), and permuting the atoms is derivable (`eq_encode_perm`);
* §3 — the bridge to the AC engine: a term canonical in the sense of any predicate `C`
  with sorted atom lists and `encode ∘ xflat = id` is `AC.Canon` for `acSpec₁ op`
  (`canon_ac`).  That is how an instance discharges `RTheory.acNormal`.

`xflat` and `encode` themselves are xor's generic helpers
(`Engine/Theory/XorNormalize.lean`); nothing
here mentions nilpotence, `one`, or `exp`.
-/

namespace Tamalean.Metatheory.Theories.ACU
open Tamalean.Engine.Theories

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)

variable {TSig : GTermSignature}

/-! ## §1  Atoms, `xflat`, `encode` -/

section Structure

variable (op u : TSig.FunSym)

/-- An **atom** of the AC symbol `op` with unit `u`: neither a binary `op` application
nor the unit itself. -/
def IsAtom (t : GTerm TSig) : Prop := ¬ Spine.IsApp op t ∧ t ≠ .func u []

variable {op u}

theorem xflat_app (a b : GTerm TSig) :
    xflat op u (.func op [a, b]) = xflat op u a ++ xflat op u b := by
  simp [xflat]

theorem xflat_unit : xflat op u (.func u [] : GTerm TSig) = [] := by
  simp [xflat]

theorem encode_nil : encode op u ([] : List (GTerm TSig)) = .func u [] := rfl

theorem encode_cons (c : GTerm TSig) (cs : List (GTerm TSig)) :
    encode op u (c :: cs) = Spine.rebuild op c cs := rfl

/-- A function application that is neither `op(_,_)` nor the unit is an atom. -/
theorem isAtom_func {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ (f = op ∧ args.length = 2)) (h₂ : ¬ (f = u ∧ args = [])) :
    IsAtom op u (.func f args) := by
  refine ⟨Spine.not_expApp_func op f args h₁, ?_⟩
  intro h
  simp only [GTerm.func.injEq] at h
  exact h₂ h

theorem isAtom_fresh (n : Nat) : IsAtom op u (GTerm.fresh (TSig := TSig) (V := Empty) n) :=
  ⟨Spine.not_expApp_fresh n, by simp⟩

theorem isAtom_const (s : String) : IsAtom op u (GTerm.const (TSig := TSig) (V := Empty) s) :=
  ⟨Spine.not_expApp_const s, by simp⟩

/-- An atom is its own atom list. -/
theorem xflat_atom {t : GTerm TSig} (h : IsAtom op u t) : xflat op u t = [t] := by
  match t with
  | .fresh _ => rfl
  | .const _ => rfl
  | .func f [] =>
      have hf : f ≠ u := fun hf => h.2 (by rw [hf])
      simp [xflat, hf]
  | .func _ [_] => rfl
  | .func f [a, b] =>
      have hf : f ≠ op := fun hf => h.1 ⟨a, b, by rw [hf]⟩
      simp [xflat, hf]
  | .func _ (_ :: _ :: _ :: _) => rfl

/-- **The ACU induction principle**: a term is a binary `op` application, the unit, or
an atom (and then, if an application, its arguments are covered). -/
theorem atomInduction {motive : GTerm TSig → Prop}
    (fresh : ∀ n, motive (.fresh n)) (const : ∀ s, motive (.const s))
    (app : ∀ a b, motive a → motive b → motive (.func op [a, b]))
    (unit : motive (.func u []))
    (other : ∀ f args, (∀ a ∈ args, motive a) → IsAtom op u (.func f args) →
      motive (.func f args)) :
    ∀ t, motive t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => exact fresh n
  | const s => exact const s
  | func f args ih =>
      by_cases h₁ : f = op ∧ args.length = 2
      · obtain ⟨hfx, hl⟩ := h₁
        subst f
        match args, hl, ih with
        | [a, b], _, ih => exact app a b (ih a (by simp)) (ih b (by simp))
      · by_cases h₂ : f = u ∧ args = []
        · obtain ⟨rfl, rfl⟩ := h₂
          exact unit
        · exact other f args ih (isAtom_func h₁ h₂)

/-- Every element of an atom list is an atom. -/
theorem isAtom_of_mem_xflat : ∀ {t v : GTerm TSig}, v ∈ xflat op u t → IsAtom op u v := by
  intro t
  induction t using atomInduction (op := op) (u := u) with
  | fresh n => intro v hv; rw [xflat_atom (isAtom_fresh n)] at hv
               rw [List.mem_singleton.mp hv]; exact isAtom_fresh n
  | const s => intro v hv; rw [xflat_atom (isAtom_const s)] at hv
               rw [List.mem_singleton.mp hv]; exact isAtom_const s
  | app a b iha ihb =>
      intro v hv
      rw [xflat_app] at hv
      rcases List.mem_append.mp hv with h | h
      · exact iha h
      · exact ihb h
  | unit => intro v hv; rw [xflat_unit] at hv; simp at hv
  | other f args _ hat =>
      intro v hv; rw [xflat_atom hat] at hv
      rw [List.mem_singleton.mp hv]; exact hat

/-- Every element of an atom list is a subterm. -/
theorem isSubterm_of_mem_xflat :
    ∀ {t v : GTerm TSig}, v ∈ xflat op u t → GTerm.IsSubterm v t := by
  intro t
  induction t using atomInduction (op := op) (u := u) with
  | fresh n => intro v hv; rw [xflat_atom (isAtom_fresh n)] at hv
               rw [List.mem_singleton.mp hv]; exact .refl _
  | const s => intro v hv; rw [xflat_atom (isAtom_const s)] at hv
               rw [List.mem_singleton.mp hv]; exact .refl _
  | app a b iha ihb =>
      intro v hv
      rw [xflat_app] at hv
      rcases List.mem_append.mp hv with h | h
      · exact .func (by simp) (iha h)
      · exact .func (by simp) (ihb h)
  | unit => intro v hv; rw [xflat_unit] at hv; simp at hv
  | other f args _ hat =>
      intro v hv; rw [xflat_atom hat] at hv
      rw [List.mem_singleton.mp hv]; exact .refl _

/-- **Flattening undoes encoding**, on a list of atoms. -/
theorem xflat_encode : ∀ {l : List (GTerm TSig)}, (∀ v ∈ l, IsAtom op u v) →
    xflat op u (encode op u l) = l
  | [], _ => xflat_unit
  | c :: cs, h => by
      have hc : IsAtom op u c := h c (by simp)
      have key : ∀ m : List (GTerm TSig), (∀ v ∈ m, IsAtom op u v) →
          xflat op u (Spine.rebuild op c m) = c :: m := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _; exact xflat_atom hc
        | snoc m a ih =>
            intro hm
            rw [Spine.rebuild_append_one, xflat_app, ih (fun v hv => hm v (by simp [hv])),
              xflat_atom (hm a (by simp))]
            simp
      exact key cs (fun v hv => h v (by simp [hv]))

/-- The atoms of a sorted union of atom lists are that union: `xflat` reads back what
`encode ∘ insertAll` wrote, for *any* two terms (atom lists only ever hold atoms). -/
theorem xflat_encode_insertAll (a b : GTerm TSig) :
    xflat op u (encode op u (insertAll (xflat op u a ++ xflat op u b) [])) =
      insertAll (xflat op u a ++ xflat op u b) [] := by
  refine xflat_encode (fun v hv => ?_)
  rcases mem_insertAll.mp hv with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact isAtom_of_mem_xflat h'
    · exact isAtom_of_mem_xflat h'
  · simp at h

/-- An encoding that is a fresh name is a singleton. -/
theorem encode_eq_fresh {l : List (GTerm TSig)} {n : Nat}
    (h : encode op u l = .fresh n) : l = [.fresh n] := by
  match l with
  | [] => simp [encode, Xor.zeroT] at h
  | c :: cs =>
      rcases List.eq_nil_or_concat cs with hcs | ⟨m, a, hcs⟩
      · subst hcs; simp only [encode, Spine.rebuild_nil] at h; rw [h]
      · subst hcs; simp [encode, Spine.rebuild_append_one] at h

/-- An encoding headed by neither the operator nor the unit is one of its elements —
`encode_eq_fresh` with "fresh atom" replaced by "alien-headed term". -/
theorem encode_eq_alien {l : List (GTerm TSig)} {g : TSig.FunSym} {bs : List (GTerm TSig)}
    (hg : g ≠ op) (hu : g ≠ u) (h : encode op u l = .func g bs) : GTerm.func g bs ∈ l := by
  match l with
  | [] =>
      simp only [encode, Xor.zeroT] at h
      injection h with h1
      exact (hu h1.symm).elim
  | c :: cs =>
      rcases List.eq_nil_or_concat cs with hcs | ⟨m, a, hcs⟩
      · subst hcs; simp only [encode, Spine.rebuild_nil] at h; rw [← h]; simp
      · subst hcs
        simp only [encode, List.concat_eq_append, Spine.rebuild_append_one] at h
        injection h with h1
        exact (hg h1.symm).elim

end Structure

/-! ## §2  The equational steps, in any theory containing AC and the unit law -/

section Equational

/-- The unit law `op(x, u) = x`, as a pattern pair. -/
def unitEq (op u : TSig.FunSym) : GTermPattern TSig × GTermPattern TSig :=
  ((.func op [.metaVar ⟨0⟩, .func u []] : GTermPattern TSig), (.metaVar ⟨0⟩ : GTermPattern TSig))

/-- `E` contains AC for `op` (as the one-declaration spec `acSpec₁ op` states it) and the
unit law for `u`.  Everything §2 proves holds in every such theory. -/
structure HasACU (E : Equations TSig) (op u : TSig.FunSym) : Prop where
  ac : (AC.acSpec₁ op).equations ⊆ E
  unit : unitEq op u ∈ E

variable {E : Equations TSig} {op u : TSig.FunSym}

private theorem hdm (op : TSig.FunSym) :
    (⟨op⟩ : AC.SpineDecl TSig) ∈ (AC.acSpec₁ op).decls := by
  simp [AC.acSpec₁]

/-- Congruence at a binary head. -/
theorem congr2 (f : TSig.FunSym) {a a' b b' : GTerm TSig} (ha : EquationalEq E a a')
    (hb : EquationalEq E b b') : EquationalEq E (.func f [a, b]) (.func f [a', b']) :=
  .congr (.cons ha (.cons hb .nil))

theorem eq_comm (h : HasACU E op u) (a b : GTerm TSig) :
    EquationalEq E (.func op [a, b]) (.func op [b, a]) :=
  EquationalEq.mono h.ac (AC.eq_comm (AC.acSpec₁ op) (hdm op) a b)

theorem eq_assoc (h : HasACU E op u) (a b c : GTerm TSig) :
    EquationalEq E (.func op [a, .func op [b, c]]) (.func op [.func op [a, b], c]) :=
  EquationalEq.mono h.ac (AC.eq_assoc (AC.acSpec₁ op) (hdm op) a b c)

/-- `(a ∘ b) ∘ (c ∘ d) = (a ∘ c) ∘ (b ∘ d)`. -/
theorem eq_middle_four (h : HasACU E op u) (a b c d : GTerm TSig) :
    EquationalEq E (.func op [.func op [a, b], .func op [c, d]])
      (.func op [.func op [a, c], .func op [b, d]]) := by
  refine (eq_assoc h a b _).symm.trans ?_
  refine (congr2 op (.refl a) ?_).trans (eq_assoc h a c _)
  refine (eq_assoc h b c d).trans ?_
  refine (congr2 op (eq_comm h b c) (.refl d)).trans ?_
  exact (eq_assoc h c b d).symm

theorem eq_unit (h : HasACU E op u) (a : GTerm TSig) :
    EquationalEq E (.func op [a, .func u []]) a := by
  have h' := EquationalEq.equation h.unit (fun _ => a)
  simpa [unitEq] using h'

theorem eq_unit_left (h : HasACU E op u) (a : GTerm TSig) :
    EquationalEq E (.func op [.func u [], a]) a :=
  (eq_comm h _ _).trans (eq_unit h a)

/-- Consing onto an encoding is one `op` application. -/
theorem eq_encode_cons (h : HasACU E op u) (x : GTerm TSig) (l : List (GTerm TSig)) :
    EquationalEq E (encode op u (x :: l)) (.func op [x, encode op u l]) := by
  match l with
  | [] => exact (eq_unit h x).symm
  | c :: cs =>
      exact (EquationalEq.mono h.ac
        (AC.eq_flatten_right (AC.acSpec₁ op) (hdm op) x c cs)).symm

/-- Two encodings, combined, encode the concatenation. -/
theorem eq_encode_append (h : HasACU E op u) (l m : List (GTerm TSig)) :
    EquationalEq E (.func op [encode op u l, encode op u m]) (encode op u (l ++ m)) := by
  induction l with
  | nil => exact eq_unit_left h _
  | cons c cs ih =>
      refine (congr2 op (eq_encode_cons h c cs) (.refl _)).trans ?_
      refine (eq_assoc h c _ _).symm.trans ?_
      refine (congr2 op (.refl c) ih).trans ?_
      rw [List.cons_append]
      exact (eq_encode_cons h c (cs ++ m)).symm

/-- **Flattening is derivable**: every term equals the encoding of its atom list. -/
theorem eq_encode_xflat (h : HasACU E op u) :
    ∀ t : GTerm TSig, EquationalEq E t (encode op u (xflat op u t)) := by
  intro t
  induction t using atomInduction (op := op) (u := u) with
  | fresh n => rw [xflat_atom (isAtom_fresh n)]; exact .refl _
  | const s => rw [xflat_atom (isAtom_const s)]; exact .refl _
  | unit => rw [xflat_unit]; exact .refl _
  | other f args _ hat => rw [xflat_atom hat]; exact .refl _
  | app a b iha ihb =>
      rw [xflat_app]
      exact (congr2 op iha ihb).trans (eq_encode_append h _ _)

/-- Permuting the atoms is derivable (AC). -/
theorem eq_encode_perm (h : HasACU E op u) {l m : List (GTerm TSig)} (hp : l.Perm m) :
    EquationalEq E (encode op u l) (encode op u m) := by
  match l, m, hp with
  | [], [], _ => exact .refl _
  | [], _ :: _, hp => exact absurd hp.length_eq (by simp)
  | _ :: _, [], hp => exact absurd hp.length_eq (by simp)
  | c :: cs, d :: ds, hp =>
      exact EquationalEq.mono h.ac (AC.eq_comb_perm (AC.acSpec₁ op) (hdm op) hp)

/-- **The pure ACU step**: an `op` node equals the encoding of the sorted union of its
arguments' atom lists. -/
theorem eq_encode_insertAll (h : HasACU E op u) (a b : GTerm TSig) :
    EquationalEq E (.func op [a, b])
      (encode op u (insertAll (xflat op u a ++ xflat op u b) [])) := by
  refine (eq_encode_xflat h _).trans ?_
  rw [xflat_app]
  exact eq_encode_perm h (perm_insertAll_nil _).symm

end Equational

/-! ## §3  ACU-canonical terms are AC-canonical -/

section ACBridge

variable {op u : TSig.FunSym}

private theorem declFor_op (op : TSig.FunSym) :
    (AC.acSpec₁ op).declFor op = some (⟨op⟩ : AC.SpineDecl TSig) := by
  rw [AC.declFor_acSpec₁]; simp

/-- **Only AC reaches the solver.**  Let `C` be a theory's canonical-term predicate,
closed under taking arguments, whose terms have sorted atom lists and are the encodings
of their atom lists.  Then every `C`-term — and every atom of it — is canonical for the
AC engine at `acSpec₁ op`. -/
theorem canon_ac {C : GTerm TSig → Prop}
    (hargs : ∀ f args, C (.func f args) → ∀ a ∈ args, C a)
    (hsorted : ∀ t, C t → Sorted (xflat op u t))
    (hencode : ∀ t, C t → encode op u (xflat op u t) = t) :
    ∀ t : GTerm TSig, C t →
      AC.Canon (AC.acSpec₁ op) t ∧ ∀ v ∈ xflat op u t, AC.Canon (AC.acSpec₁ op) v := by
  intro t
  induction t using atomInduction (op := op) (u := u) with
  | fresh n => intro _; rw [xflat_atom (isAtom_fresh n)]; simp [AC.Canon]
  | const s => intro _; rw [xflat_atom (isAtom_const s)]; simp [AC.Canon]
  | unit =>
      intro _
      rw [xflat_unit]
      refine ⟨?_, by simp⟩
      rw [AC.canon_func]
      exact ⟨by simp, AC.acTop_len _ _ _ (by simp)⟩
  | other f args ih hat =>
      intro h
      rw [xflat_atom hat]
      have hc : AC.Canon (AC.acSpec₁ op) (.func f args) := by
        rw [AC.canon_func]
        refine ⟨fun a ha => (ih a ha (hargs f args h a ha)).1, AC.acTop_id _ _ _ ?_⟩
        by_cases hl : args.length = 2
        · left
          rw [AC.declFor_acSpec₁]
          have : op ≠ f := fun hxf => hat.1 (by
            match args, hl with
            | [a, b], _ => exact ⟨a, b, by rw [hxf]⟩)
          simp [this]
        · exact Or.inr hl
      exact ⟨hc, by simpa using hc⟩
  | app a b iha ihb =>
      intro h
      have hA := hsorted _ h
      have hE := hencode _ h
      have ha := iha (hargs _ _ h a (by simp))
      have hb := ihb (hargs _ _ h b (by simp))
      have hmem : ∀ v ∈ xflat op u (.func op [a, b]), AC.Canon (AC.acSpec₁ op) v := by
        rw [xflat_app]
        intro v hv
        rcases List.mem_append.mp hv with h' | h'
        · exact ha.2 v h'
        · exact hb.2 v h'
      have hat : ∀ v ∈ xflat op u (.func op [a, b]), ¬ Spine.IsApp op v :=
        fun v hv => (isAtom_of_mem_xflat hv).1
      refine ⟨?_, hmem⟩
      rw [← hE]
      match hL : xflat op u (.func op [a, b]), hA, hmem, hat with
      | [], _, _, _ =>
          exfalso
          rw [hL] at hE
          simp [encode, Xor.zeroT] at hE
      | c :: cs, hA, hmem, hat =>
          show AC.Canon _ (Spine.rebuild op c cs)
          exact AC.canon_rebuild_ac (AC.acSpec₁ op) (declFor_op op)
            (hmem c (by simp)) (hat c (by simp)) cs
            (fun v hv => ⟨hmem v (by simp [hv]), hat v (by simp [hv])⟩) hA

end ACBridge

end Tamalean.Metatheory.Theories.ACU
