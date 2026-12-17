module

public import Tamalean.Metatheory.Theories.ACU
import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Engine.Theory.RTheory
import Tamalean.Metatheory.Theory.BagCountSound
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# xor, against the specification

`xorTop_cert : NormalizerCert (xorEqs xr zr) (xorTop xr zr)` — and with it the three extra
obligations of an `RTheory`: the weak freshness law (`xorTop_fresh_occurs`), AC-normal
output (`xorTop_acNormal`), and sound clash gates (`xorGatedShape`).  `rtheory xr zr`
packages them, with the group of xor (`xorGroup`: `⊕`, every element its own inverse, `zero`)
and its law (`xorGroup_law`), by which the plan checker solves an equation between sums for a
metavariable (`Reduction.solveFor`).

* **`output_normal`** — the canonical terms (`Canon`: every node a fixed point of `xorTop`)
  are exactly those whose `xr`-atom lists are sorted, duplicate-free, `zero`-free, and
  made of canonical non-`xr` atoms (`canon_xflat`, `canon_encode`).
* **`equations_agree`** — on canonical arguments `xorTop` is a function of the parity vector
  of the combined atom list (`xorTop_congr`, via `Sorted.parity_eq`), and every xor
  equation preserves parity vectors (`count_xflat_xorTop`).
* **`stays_equal`** — `t ≈ encode (xflat t)` (flattening, by the AC steps of
  `ACNormalizeSpec` §B′ lifted with `EquationalEq.mono`), `encode` is invariant under
  permutation (`AC.eq_comb_perm`) and under deleting an equal pair
  (`encode (x :: x :: l) ≈ encode l`, nilpotence and unit).

The parts that do not mention nilpotence — the atom/`xflat`/`encode` algebra of §1, the
AC-and-unit steps of §5, `encode_eq_fresh` and `canon_ac` of §7 — are xor's instance of
the shared AC-with-unit layer `Tamalean.Metatheory.Theories.ACU` (also used by the DH monoid); the
statements stay here in xor's vocabulary, the proofs are there.
-/

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Spec.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-! ## §1  Atoms, `xflat`, `encode` -/

/-- An xor **atom**: neither a binary `xr` application nor `zero`. -/
def IsAtom (t : GTerm TSig) : Prop := ¬ Spine.IsApp xr t ∧ t ≠ zeroT zr

variable {xr zr}

theorem xflat_xr (a b : GTerm TSig) :
    xflat xr zr (.func xr [a, b]) = xflat xr zr a ++ xflat xr zr b :=
  ACU.xflat_app a b

theorem xflat_zero : xflat xr zr (zeroT zr : GTerm TSig) = [] :=
  ACU.xflat_unit

/-- A function application that is neither `xr(_,_)` nor `zero` is an atom. -/
theorem isAtom_func {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ (f = xr ∧ args.length = 2)) (h₂ : ¬ (f = zr ∧ args = [])) :
    IsAtom xr zr (.func f args) :=
  ACU.isAtom_func h₁ h₂

theorem isAtom_fresh (n : Nat) : IsAtom xr zr (GTerm.fresh (TSig := TSig) (V := Empty) n) :=
  ACU.isAtom_fresh n

theorem isAtom_const (s : String) : IsAtom xr zr (GTerm.const (TSig := TSig) (V := Empty) s) :=
  ACU.isAtom_const s

/-- An atom is its own atom list. -/
theorem xflat_atom {t : GTerm TSig} (h : IsAtom xr zr t) : xflat xr zr t = [t] :=
  ACU.xflat_atom h

/-- **The xor induction principle**: a term is a binary `xr` application, `zero`, or an
atom (and then, if an application, its arguments are covered). -/
theorem xinduction {motive : GTerm TSig → Prop}
    (fresh : ∀ n, motive (.fresh n)) (const : ∀ s, motive (.const s))
    (app : ∀ a b, motive a → motive b → motive (.func xr [a, b]))
    (zero : motive (zeroT zr))
    (other : ∀ f args, (∀ a ∈ args, motive a) → IsAtom xr zr (.func f args) →
      motive (.func f args)) :
    ∀ t, motive t :=
  ACU.atomInduction (op := xr) (u := zr) fresh const app zero other

/-- Every element of an atom list is an atom. -/
theorem isAtom_of_mem_xflat : ∀ {t u : GTerm TSig}, u ∈ xflat xr zr t → IsAtom xr zr u :=
  fun h => ACU.isAtom_of_mem_xflat h

/-- Every element of an atom list is a subterm. -/
theorem isSubterm_of_mem_xflat :
    ∀ {t u : GTerm TSig}, u ∈ xflat xr zr t → GTerm.IsSubterm u t :=
  fun h => ACU.isSubterm_of_mem_xflat h

/-- **Flattening undoes encoding**, on a list of atoms. -/
theorem xflat_encode : ∀ {l : List (GTerm TSig)}, (∀ u ∈ l, IsAtom xr zr u) →
    xflat xr zr (encode xr zr l) = l :=
  fun h => ACU.xflat_encode h

/-! ## §2  The shape of `xorTop` -/

theorem xorTop_xr (a b : GTerm TSig) :
    xorTop xr zr xr [a, b] = encode xr zr (parity (xflat xr zr a ++ xflat xr zr b)) := by
  simp [xorTop]

/-- Away from a binary `xr` node, `xorTop` is `GTerm.func`. -/
theorem xorTop_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = xr ∧ args.length = 2)) : xorTop xr zr f args = .func f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
      have hf : f ≠ xr := fun hf => h ⟨hf, rfl⟩
      simp [xorTop, hf]
  | _ :: _ :: _ :: _ => rfl

theorem norm_xr (s t : GTerm TSig) :
    norm (xorTop xr zr) (.func xr [s, t]) =
      xorTop xr zr xr [norm (xorTop xr zr) s, norm (xorTop xr zr) t] := by
  simp only [norm_func, List.map_cons, List.map_nil]

theorem norm_zero : norm (xorTop xr zr) (zeroT zr : GTerm TSig) = zeroT zr := by
  simp only [zeroT, norm_func, List.map_nil]; rfl

/-! ## §3  Canonical terms -/

mutual

/-- `t` is built entirely out of `xorTop`-fixed applications. -/
def Canon (xr zr : TSig.FunSym) : GTerm TSig → Prop
  | .fresh _ => True
  | .const _ => True
  | .func f args => CanonList xr zr args ∧ xorTop xr zr f args = .func f args

/-- `Canon` on every element of a list. -/
def CanonList (xr zr : TSig.FunSym) : List (GTerm TSig) → Prop
  | [] => True
  | t :: ts => Canon xr zr t ∧ CanonList xr zr ts

end

theorem canonList_iff (l : List (GTerm TSig)) :
    CanonList xr zr l ↔ ∀ a ∈ l, Canon xr zr a := by
  induction l with
  | nil => simp [CanonList]
  | cons t ts ih => simp [CanonList, ih]

theorem canon_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    Canon xr zr (.func f args) ↔
      ((∀ a ∈ args, Canon xr zr a) ∧ xorTop xr zr f args = .func f args) := by
  show (CanonList xr zr args ∧ _) ↔ _
  rw [canonList_iff]

/-- Canonical terms are fixed points of the normalizer. -/
theorem canon_norm_eq : ∀ t : GTerm TSig, Canon xr zr t → norm (xorTop xr zr) t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [canon_func] at h
      rw [norm_func]
      have hmap : args.map (norm (xorTop xr zr)) = args := by
        have hc := List.map_congr_left (l := args) (f := norm (xorTop xr zr)) (g := id)
          (fun a ha => ih a ha (h.1 a ha))
        simpa using hc
      rw [hmap]
      exact h.2

/-- A canonical atom list: sorted, duplicate-free, canonical atoms. -/
def CanonAtoms (xr zr : TSig.FunSym) (l : List (GTerm TSig)) : Prop :=
  Sorted l ∧ l.Nodup ∧ ∀ u ∈ l, Canon xr zr u ∧ IsAtom xr zr u

/-- The parity normal form of a list of canonical atoms is a canonical atom list. -/
theorem canonAtoms_parity {l : List (GTerm TSig)} (h : ∀ u ∈ l, Canon xr zr u ∧ IsAtom xr zr u) :
    CanonAtoms xr zr (parity l) :=
  ⟨parity_sorted l, parity_nodup l, fun u hu => h u (mem_of_mem_parity hu)⟩

/-- **The xor invariant**: a canonical term's atom list is canonical. -/
theorem canon_xflat : ∀ t : GTerm TSig, Canon xr zr t → CanonAtoms xr zr (xflat xr zr t) := by
  intro t
  induction t using xinduction (xr := xr) (zr := zr) with
  | fresh n => intro h; rw [xflat_atom (isAtom_fresh n)]
               exact ⟨by simp [Sorted], by simp, by simpa using ⟨h, isAtom_fresh n⟩⟩
  | const s => intro h; rw [xflat_atom (isAtom_const s)]
               exact ⟨by simp [Sorted], by simp, by simpa using ⟨h, isAtom_const s⟩⟩
  | zero => intro _; rw [xflat_zero]; exact ⟨sorted_nil, List.nodup_nil, by simp⟩
  | other f args _ hat =>
      intro h; rw [xflat_atom hat]
      exact ⟨by simp [Sorted], by simp, by simpa using ⟨h, hat⟩⟩
  | app a b iha ihb =>
      intro h
      rw [canon_func] at h
      have ha := iha (h.1 a (by simp))
      have hb := ihb (h.1 b (by simp))
      have hmem : ∀ u ∈ xflat xr zr a ++ xflat xr zr b, Canon xr zr u ∧ IsAtom xr zr u := by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact ha.2.2 u h'
        · exact hb.2.2 u h'
      have hL := canonAtoms_parity hmem
      have heq : GTerm.func xr [a, b] = encode xr zr (parity (xflat xr zr a ++ xflat xr zr b)) := by
        rw [← xorTop_xr]; exact h.2.symm
      rw [heq, xflat_encode (fun u hu => (hL.2.2 u hu).2)]
      exact hL

/-- A canonical term is the encoding of its own atom list. -/
theorem encode_xflat : ∀ t : GTerm TSig, Canon xr zr t → encode xr zr (xflat xr zr t) = t := by
  intro t
  induction t using xinduction (xr := xr) (zr := zr) with
  | fresh n => intro _; rw [xflat_atom (isAtom_fresh n)]; rfl
  | const s => intro _; rw [xflat_atom (isAtom_const s)]; rfl
  | zero => intro _; rw [xflat_zero]; rfl
  | other f args _ hat => intro _; rw [xflat_atom hat]; rfl
  | app a b _ _ =>
      intro h
      rw [canon_func] at h
      have heq : GTerm.func xr [a, b] = encode xr zr (parity (xflat xr zr a ++ xflat xr zr b)) := by
        rw [← xorTop_xr]; exact h.2.symm
      have hmem : ∀ u ∈ parity (xflat xr zr a ++ xflat xr zr b), IsAtom xr zr u :=
        fun u hu => isAtom_of_mem_xflat (t := .func xr [a, b])
          (by rw [xflat_xr]; exact mem_of_mem_parity hu)
      rw [heq, xflat_encode hmem]

/-- **The fixed-point criterion**: the encoding of a canonical atom list is canonical. -/
theorem canon_encode : ∀ {l : List (GTerm TSig)}, CanonAtoms xr zr l →
    Canon xr zr (encode xr zr l)
  | [], _ => by
      show Canon xr zr (.func zr [])
      rw [canon_func]
      exact ⟨by simp, rfl⟩
  | c :: cs, h => by
      have key : ∀ m : List (GTerm TSig), CanonAtoms xr zr (c :: m) →
          Canon xr zr (Spine.rebuild xr c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro hm; exact (hm.2.2 c (by simp)).1
        | snoc m a ih =>
            intro hm
            have hs := (sorted_append_one (l := c :: m) (a := a)).mp hm.1
            have hsub : (c :: m).Sublist (c :: (m ++ [a])) := by
              exact (List.sublist_append_left m [a]).cons_cons c
            have hR : CanonAtoms xr zr (c :: m) :=
              ⟨hs.1, hm.2.1.sublist hsub, fun u hu => hm.2.2 u (hsub.subset hu)⟩
            have hca := hm.2.2 a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with h' | h'
              · rw [h']; exact ih hR
              · rw [List.mem_singleton.mp h']; exact hca.1
            · rw [xorTop_xr]
              have hx : xflat xr zr (Spine.rebuild xr c m) = c :: m :=
                xflat_encode (l := c :: m) (fun u hu => (hR.2.2 u hu).2)
              rw [hx, xflat_atom hca.2, List.cons_append,
                parity_of_sorted_nodup hm.1 hm.2.1, ← Spine.rebuild_append_one]
              rfl
      exact key cs h

/-- `xorTop` on canonical arguments is canonical. -/
theorem canon_xorTop (f : TSig.FunSym) (args : List (GTerm TSig))
    (hc : ∀ a ∈ args, Canon xr zr a) : Canon xr zr (xorTop xr zr f args) := by
  by_cases h : f = xr ∧ args.length = 2
  · obtain ⟨hfx, hl⟩ := h
    subst f
    match args, hl, hc with
    | [a, b], _, hc =>
        rw [xorTop_xr]
        refine canon_encode (canonAtoms_parity ?_)
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact (canon_xflat a (hc a (by simp))).2.2 u h'
        · exact (canon_xflat b (hc b (by simp))).2.2 u h'
  · rw [xorTop_id f args h, canon_func]
    exact ⟨hc, xorTop_id f args h⟩

/-- Every normal form is canonical. -/
theorem canon_norm (t : GTerm TSig) : Canon xr zr (norm (xorTop xr zr) t) := by
  induction t using GTerm.inductionOn with
  | fresh n => exact trivial
  | const s => exact trivial
  | func f args ih =>
      rw [norm_func]
      refine canon_xorTop f _ ?_
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

theorem canon_of_isNormalized {t : GTerm TSig} (h : IsNormalized (xorTop xr zr) t) :
    Canon xr zr t :=
  h ▸ canon_norm t

/-- A subterm of a canonical term is canonical. -/
theorem canon_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t) (ht : Canon xr zr t) :
    Canon xr zr u := by
  induction hsub with
  | refl => exact ht
  | func ha _ ih => exact ih (((canon_func _ _).mp ht).1 _ ha)

/-- **The subterm law of xor**: a subterm of a normal form is a normal form. -/
theorem xorTop_subtermNormal : SubtermNormal (norm (xorTop xr zr)) :=
  fun _ _ ht hsub => canon_norm_eq _ (canon_of_subterm hsub (canon_of_isNormalized ht))

/-- **`NormalizerCert.output_normal`**. -/
theorem xorTop_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (xorTop xr zr) a) →
      IsNormalized (xorTop xr zr) (xorTop xr zr f args) := by
  intro f args h
  exact canon_norm_eq _ (canon_xorTop f args (fun a ha => canon_of_isNormalized (h a ha)))

/-! ## §4  `NormalizerCert.equations_agree`: parity vectors -/

/-- On canonical arguments, the atom list of `xorTop`'s value has the parity counts of
the two argument atom lists. -/
theorem count_xflat_xorTop {b e : GTerm TSig} (hb : Canon xr zr b) (he : Canon xr zr e)
    (x : GTerm TSig) :
    List.count x (xflat xr zr (xorTop xr zr xr [b, e])) =
      (List.count x (xflat xr zr b) + List.count x (xflat xr zr e)) % 2 := by
  have hmem : ∀ u ∈ xflat xr zr b ++ xflat xr zr e, Canon xr zr u ∧ IsAtom xr zr u := by
    intro u hu
    rcases List.mem_append.mp hu with h' | h'
    · exact (canon_xflat b hb).2.2 u h'
    · exact (canon_xflat e he).2.2 u h'
  rw [xorTop_xr, xflat_encode (fun u hu => ((canonAtoms_parity hmem).2.2 u hu).2),
    count_parity, List.count_append]

/-- `xorTop` depends on its arguments only through the parity vector of their
combined atom list. -/
theorem xorTop_congr {b e b' e' : GTerm TSig}
    (h : ∀ x, (List.count x (xflat xr zr b) + List.count x (xflat xr zr e)) % 2 =
      (List.count x (xflat xr zr b') + List.count x (xflat xr zr e')) % 2) :
    xorTop xr zr xr [b, e] = xorTop xr zr xr [b', e'] := by
  rw [xorTop_xr, xorTop_xr, parity_eq (l₁ := xflat xr zr b ++ xflat xr zr e)]
  intro x
  rw [List.count_append, List.count_append]
  exact h x

private theorem acSpec₁_equations (f : TSig.FunSym) :
    Theories.AC.equations f =
      Spine.swapEq f ++
        [((GTermPattern.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (GTermPattern.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := rfl

/-- **`NormalizerCert.equations_agree`**. -/
theorem xorTop_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ xorEqs xr zr →
      ∀ tv, norm (xorTop xr zr) (lhs.eval tv) = norm (xorTop xr zr) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hc : ∀ i, Canon xr zr (norm (xorTop xr zr) (tv i)) := fun i => canon_norm _
  rw [xorEqs, acSpec₁_equations, xorRules] at hmem
  simp only [Spine.swapEq, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- the reordering equation
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func]
    apply xorTop_congr
    intro x
    rw [count_xflat_xorTop (hc _) (hc _), count_xflat_xorTop (hc _) (hc _)]
    omega
  · -- commutativity
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func]
    apply xorTop_congr
    intro x
    omega
  · -- unit
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func]
    have hz : xorTop xr zr zr [] = zeroT zr := rfl
    rw [hz, xorTop_xr, xflat_zero, List.append_nil,
      parity_of_sorted_nodup (canon_xflat _ (hc _)).1 (canon_xflat _ (hc _)).2.1,
      encode_xflat _ (hc _)]
  · -- nilpotence
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func]
    have hz : xorTop xr zr zr [] = zeroT zr := rfl
    rw [hz, xorTop_xr]
    have hp : parity (xflat xr zr (norm (xorTop xr zr) (tv ⟨0⟩)) ++
        xflat xr zr (norm (xorTop xr zr) (tv ⟨0⟩))) = parity [] := by
      apply parity_eq
      intro x
      rw [List.count_append]
      simp only [List.count_nil]
      omega
    rw [hp]
    rfl

/-! ## §5  `NormalizerCert.stays_equal`: the equational steps -/

section Steps

/-- xor's theory contains AC for `xr` and `zr` as its unit: the shared ACU steps apply. -/
theorem xorEqs_hasACU : ACU.HasACU (xorEqs xr zr) xr zr where
  ac := List.subset_append_left _ _
  unit := List.mem_append_right _ (by simp [ACU.unitEq])

theorem eq_comm' (a b : GTerm TSig) :
    EquationalEq (xorEqs xr zr) (.func xr [a, b]) (.func xr [b, a]) :=
  ACU.eq_comm xorEqs_hasACU a b

theorem eq_assoc' (a b c : GTerm TSig) :
    EquationalEq (xorEqs xr zr) (.func xr [a, .func xr [b, c]]) (.func xr [.func xr [a, b], c]) :=
  ACU.eq_assoc xorEqs_hasACU a b c

theorem eq_unit (a : GTerm TSig) : EquationalEq (xorEqs xr zr) (.func xr [a, zeroT zr]) a :=
  ACU.eq_unit xorEqs_hasACU a

theorem eq_unit_left (a : GTerm TSig) : EquationalEq (xorEqs xr zr) (.func xr [zeroT zr, a]) a :=
  ACU.eq_unit_left xorEqs_hasACU a

theorem eq_nil (a : GTerm TSig) : EquationalEq (xorEqs xr zr) (.func xr [a, a]) (zeroT zr) := by
  have h := EquationalEq.equation (E := xorEqs xr zr)
    (lhs := (.func xr [.metaVar ⟨0⟩, .metaVar ⟨0⟩] : GTermPattern TSig))
    (rhs := .func zr []) (by simp [xorEqs, xorRules]) (fun _ => a)
  simpa [zeroT] using h

private theorem congr2 {a a' b b' : GTerm TSig} (ha : EquationalEq (xorEqs xr zr) a a')
    (hb : EquationalEq (xorEqs xr zr) b b') : EquationalEq (xorEqs xr zr) (.func xr [a, b]) (.func xr [a', b']) :=
  ACU.congr2 xr ha hb

/-- Consing onto an encoding is one `xr` application. -/
theorem eq_encode_cons (x : GTerm TSig) (l : List (GTerm TSig)) :
    EquationalEq (xorEqs xr zr) (encode xr zr (x :: l)) (.func xr [x, encode xr zr l]) :=
  ACU.eq_encode_cons xorEqs_hasACU x l

/-- Two encodings, combined, encode the concatenation. -/
theorem eq_encode_append (l m : List (GTerm TSig)) :
    EquationalEq (xorEqs xr zr) (.func xr [encode xr zr l, encode xr zr m]) (encode xr zr (l ++ m)) :=
  ACU.eq_encode_append xorEqs_hasACU l m

/-- **Flattening is derivable**: every term equals the encoding of its atom list. -/
theorem eq_encode_xflat : ∀ t : GTerm TSig, EquationalEq (xorEqs xr zr) t (encode xr zr (xflat xr zr t)) :=
  ACU.eq_encode_xflat xorEqs_hasACU

/-- Permuting the atoms is derivable (AC). -/
theorem eq_encode_perm {l m : List (GTerm TSig)} (h : l.Perm m) :
    EquationalEq (xorEqs xr zr) (encode xr zr l) (encode xr zr m) :=
  ACU.eq_encode_perm xorEqs_hasACU h

/-- Deleting an equal pair is derivable (nilpotence, unit). -/
theorem eq_encode_cancel2 (x : GTerm TSig) (l : List (GTerm TSig)) :
    EquationalEq (xorEqs xr zr) (encode xr zr (x :: x :: l)) (encode xr zr l) := by
  refine (eq_encode_cons x (x :: l)).trans ?_
  refine (congr2 (.refl x) (eq_encode_cons x l)).trans ?_
  refine (eq_assoc' x x _).trans ?_
  refine (congr2 (eq_nil x) (.refl _)).trans ?_
  exact eq_unit_left _

theorem eq_encode_cancelPairs :
    ∀ l : List (GTerm TSig), EquationalEq (xorEqs xr zr) (encode xr zr l) (encode xr zr (cancelPairs l)) := by
  intro l
  induction l using cancelPairs_induction with
  | nil => exact .refl _
  | single x => exact .refl _
  | step x y rest ih₁ ih₂ =>
      rw [cancelPairs_cons_cons]
      split
      · rename_i hxy
        subst hxy
        exact (eq_encode_cancel2 x rest).trans ih₁
      · exact (eq_encode_cons x (y :: rest)).trans
          ((congr2 (.refl x) ih₂).trans (eq_encode_cons x _).symm)

theorem eq_encode_parity (l : List (GTerm TSig)) :
    EquationalEq (xorEqs xr zr) (encode xr zr l) (encode xr zr (parity l)) :=
  (eq_encode_perm (perm_insertAll_nil l).symm).trans (eq_encode_cancelPairs _)

end Steps

/-- **`NormalizerCert.stays_equal`**. -/
theorem xorTop_stays_equal :
    ∀ f args, EquationalEq (xorEqs xr zr) (.func f args) (xorTop xr zr f args) := by
  intro f args
  by_cases h : f = xr ∧ args.length = 2
  · obtain ⟨hfx, hl⟩ := h
    subst f
    match args, hl with
    | [a, b], _ =>
        rw [xorTop_xr]
        refine (eq_encode_xflat _).trans ?_
        rw [xflat_xr]
        exact eq_encode_parity _
  · rw [xorTop_id f args h]; exact .refl _

/-! ## §6  The obligation, discharged -/

/-- **`xorTop` is a good normalizing constructor for the xor theory.** -/
theorem xorTop_cert : NormalizerCert (xorEqs xr zr) (xorTop xr zr) where
  equations_agree := xorTop_equations_agree
  stays_equal := xorTop_stays_equal
  output_normal := xorTop_output_normal

theorem xorNorm_isNormalizingFor : IsNormalizingFor (xorEqs xr zr) (xorNorm xr zr) :=
  isNormalizingFor xorTop_cert

theorem xorNorm_idempotent (t : GTerm TSig) : xorNorm xr zr (xorNorm xr zr t) = xorNorm xr zr t :=
  norm_idempotent xorTop_cert.toSoundNormalizer t

/-! ## §7  The `RTheory` obligations -/

/-- An encoding that is a fresh name is a singleton. -/
theorem encode_eq_fresh {l : List (GTerm TSig)} {n : Nat}
    (h : encode xr zr l = .fresh n) : l = [.fresh n] :=
  ACU.encode_eq_fresh h

/-- **The weak freshness law**: `xorTop` may expose a fresh atom of an argument, never
invent one. -/
theorem xorTop_fresh {f : TSig.FunSym} {args : List (GTerm TSig)} {n : Nat}
    (h : xorTop xr zr f args = .fresh n) : ∃ a ∈ args, (GTerm.fresh n).IsSubterm a := by
  by_cases hf : f = xr ∧ args.length = 2
  · obtain ⟨hfx, hl⟩ := hf
    subst f
    match args, hl with
    | [a, b], _ =>
        rw [xorTop_xr] at h
        have hl := encode_eq_fresh h
        have hm : GTerm.fresh n ∈ xflat xr zr a ++ xflat xr zr b :=
          mem_of_mem_parity (by rw [hl]; simp)
        rcases List.mem_append.mp hm with h' | h'
        · exact ⟨a, by simp, isSubterm_of_mem_xflat h'⟩
        · exact ⟨b, by simp, isSubterm_of_mem_xflat h'⟩
  · rw [xorTop_id f args hf] at h; cases h

theorem xorTop_fresh_occurs : NormFreshOccurs (norm (xorTop xr zr)) := by
  intro f args n h
  rw [norm_func] at h
  obtain ⟨a', ha', hsub⟩ := xorTop_fresh h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, hsub⟩

/-- xor-canonical terms (and their atoms) are AC-canonical. -/
theorem canon_ac : ∀ t : GTerm TSig, Canon xr zr t →
    AC.Canon (AC.acSpec₁ xr) t ∧ ∀ u ∈ xflat xr zr t, AC.Canon (AC.acSpec₁ xr) u :=
  ACU.canon_ac (fun f args h => ((canon_func f args).mp h).1)
    (fun t h => (canon_xflat t h).1) encode_xflat

/-- **Only AC reaches the solver**: xor normal forms are AC-normal. -/
theorem xorTop_acNormal (t : GTerm TSig) :
    norm (AC.acTop (AC.acSpec₁ xr)) (norm (xorTop xr zr) t) = norm (xorTop xr zr) t :=
  AC.canon_norm_eq _ _ (canon_ac _ (canon_norm t)).1

/-- xor's clash gates: argument-wise away from `xr` and `zr`, shape-preserving away
from `xr`. -/
theorem xorGatedShape :
    GTermPattern.GatedShape (norm (xorTop xr zr))
      (fun f => !decide (f = xr) && !decide (f = zr)) (fun f => !decide (f = xr)) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    have hf' : f ≠ xr := by simpa using hf
    rw [norm_func, xorTop_id f _ (fun h => hf' h.1)]
    simp [Spine.topShape]
  argwise f hf args := by
    have hf' : f ≠ xr := by simp at hf; exact hf.1
    rw [norm_func, xorTop_id f _ (fun h => hf' h.1)]
  opaque_shape f hf := by simp at hf ⊢; exact hf.1

/-! ### The group of xor -/

variable (xr zr) in
/-- **The group of xor**: `⊕`, with the unit `zero`; every element is its own inverse. -/
def xorGroup : SymbolGroup TSig := ⟨xr, none, zr⟩

/-- **The law of the group of xor**: the normal forms of `a ⊕ a` and `zero`, of `(a ⊕ b) ⊕ b`
and `a`, of `zero ⊕ a` and `a`, of `a ⊕ b` and `b ⊕ a`, and of `(a ⊕ b) ⊕ c` and `a ⊕ (b ⊕ c)`
agree, by the equations (nilpotence, associativity, the unit, commutativity). -/
theorem xorGroup_law : (xorGroup xr zr).Law (norm (xorTop xr zr)) where
  inv_right a := (xorNorm_isNormalizingFor _ _).mp (eq_nil a)
  cancel a b := (xorNorm_isNormalizingFor _ _).mp
    (((eq_assoc' a b b).symm.trans (congr2 (.refl a) (eq_nil b))).trans (eq_unit a))
  unit_left a := (xorNorm_isNormalizingFor _ _).mp (eq_unit_left a)
  comm a b := (xorNorm_isNormalizingFor _ _).mp (eq_comm' a b)
  assoc a b c := (xorNorm_isNormalizingFor _ _).mp (eq_assoc' a b c).symm

/-! ### The degree law of the group of xor

The number of a sum's summands of a kind, modulo 2 (`SymbolGroup.degree` of the group of xor), is
`List.countP` on its summand list (`degree_eq_countP`), and multiplicities that add up modulo 2
give numbers that do (`countP_mod_two_of_count`): so a normalizer under which the multiplicities
of a sum's summands are those of its parts', added modulo 2, has the degree law
(`degreeLaw_of_count`), xor's own first (`xorGroup_degreeLaw`). -/

/-- The degree of a term in the group of xor, of the summands of a kind, is their number. -/
theorem degree_eq_countP (q : GTerm TSig → Bool) :
    ∀ t : GTerm TSig, (SymbolGroup.mk xr none zr).degree q t = (xflat xr zr t).countP q
  | .func f [a, b] => by
      have ha := degree_eq_countP q a
      have hb := degree_eq_countP q b
      by_cases hf : f = xr
      · simp [SymbolGroup.degree, xflat, hf, ha, hb, List.countP_append]
      · cases hq : q (.func f [a, b]) <;> simp [SymbolGroup.degree, xflat, hf, hq]
  | .func f [a] => by cases hq : q (.func f [a]) <;> simp [SymbolGroup.degree, xflat, hq]
  | .func f [] => by
      by_cases hf : f = zr
      · simp [SymbolGroup.degree, xflat, hf]
      · cases hq : q (.func f []) <;> simp [SymbolGroup.degree, xflat, hf, hq]
  | .func f (a :: b :: c :: d) => by
      cases hq : q (.func f (a :: b :: c :: d)) <;> simp [SymbolGroup.degree, xflat, hq]
  | .fresh k => by cases hq : q (.fresh k) <;> simp [SymbolGroup.degree, xflat, hq]
  | .const c => by cases hq : q (.const c) <;> simp [SymbolGroup.degree, xflat, hq]

theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ S : List α, (S.map fun u => f u + g u).sum = (S.map f).sum + (S.map g).sum
  | [] => rfl
  | y :: S => by
      simp only [List.map_cons, List.sum_cons, sum_map_add f g S]
      omega

/-- A list counts each of its elements in a list without repetitions that holds them all. -/
theorem length_eq_sum_count {α : Type} [DecidableEq α] {S : List α} (hS : S.Nodup) :
    ∀ {M : List α}, (∀ x ∈ M, x ∈ S) → M.length = (S.map (M.count ·)).sum
  | [], _ => by
      induction S with
      | nil => rfl
      | cons _ S ih => simp [ih (List.nodup_cons.mp hS).2]
  | x :: M, hM => by
      have ih := length_eq_sum_count hS (M := M) fun y hy => hM y (List.mem_cons_of_mem _ hy)
      have hind : ∀ S : List α, (S.map fun u => if x = u then 1 else 0).sum = S.count x := by
        intro S
        induction S with
        | nil => rfl
        | cons y S ihS =>
            simp only [List.map_cons, List.sum_cons, List.count_cons, ihS, beq_iff_eq]
            by_cases h : x = y
            · subst h; simp; omega
            · simp [h, Ne.symm h]
      have hsplit : (S.map ((x :: M).count ·)).sum =
          (S.map (M.count ·)).sum + (S.map fun u => if x = u then 1 else 0).sum := by
        rw [← sum_map_add]
        congr 1
        refine List.map_congr_left fun u _ => ?_
        rw [List.count_cons]
        by_cases h : x = u <;> simp [h]
      rw [hsplit, hind, List.count_eq_one_of_mem hS (hM x List.mem_cons_self), ← ih,
        List.length_cons]

/-- Multiplicities that add modulo 2 give lengths that do. -/
theorem length_mod_two_of_count {α : Type} [DecidableEq α] {L A B : List α}
    (h : ∀ u, L.count u = (A.count u + B.count u) % 2) :
    L.length % 2 = (A.length + B.length) % 2 := by
  have hS : (L ++ A ++ B).dedup.Nodup := List.nodup_dedup _
  have hin : ∀ M : List α, (∀ x ∈ M, x ∈ L ++ A ++ B) → ∀ x ∈ M, x ∈ (L ++ A ++ B).dedup :=
    fun _ hM x hx => List.mem_dedup.mpr (hM x hx)
  rw [length_eq_sum_count hS (hin L fun x hx => by simp [hx]),
    length_eq_sum_count hS (hin A fun x hx => by simp [hx]),
    length_eq_sum_count hS (hin B fun x hx => by simp [hx])]
  simp only [h]
  generalize (L ++ A ++ B).dedup = S
  induction S with
  | nil => rfl
  | cons y S ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- …and so do the numbers of the elements of a kind. -/
theorem countP_mod_two_of_count {α : Type} [DecidableEq α] (q : α → Bool) {L A B : List α}
    (h : ∀ u, L.count u = (A.count u + B.count u) % 2) :
    L.countP q % 2 = (A.countP q + B.countP q) % 2 := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
  refine length_mod_two_of_count fun u => ?_
  cases hu : q u
  · have h0 : ∀ M : List α, (M.filter q).count u = 0 := fun M =>
      List.count_eq_zero.mpr (by simp [hu])
    simp [h0]
  · rw [List.count_filter hu, List.count_filter hu, List.count_filter hu, h u]

/-- **The degree law of the group of xor**, for a normalizer under which the multiplicity of a
summand in a sum is the sum of its multiplicities in the parts, modulo 2, and that fixes `zero`. -/
theorem degreeLaw_of_count {nrm : GTerm TSig → GTerm TSig}
    (hcount : ∀ a b u, (xflat xr zr (nrm (.func xr [a, b]))).count u =
      ((xflat xr zr (nrm a)).count u + (xflat xr zr (nrm b)).count u) % 2)
    (hzero : nrm (.func zr []) = .func zr []) :
    (SymbolGroup.mk xr none zr).DegreeLaw nrm where
  mul q a b := by
    show (SymbolGroup.mk xr none zr).degree q (nrm (.func xr [a, b])) % 2 = (_ + _) % 2
    rw [degree_eq_countP, degree_eq_countP, degree_eq_countP]
    have := countP_mod_two_of_count q (hcount a b)
    omega
  inv _ _ := by
    show _ % 2 = _ % 2
    simp only [SymbolGroup.invT]
    omega
  unit q := by
    show (SymbolGroup.mk xr none zr).degree q (nrm (.func zr [])) % 2 = 0
    rw [hzero]
    simp [SymbolGroup.degree]

/-- **The degree law of the group of xor**, for xor's normalizer: a sum's summands are its parts',
those they have in common cancelled (`count_xflat_xorTop`). -/
theorem xorGroup_degreeLaw : (xorGroup xr zr).DegreeLaw (norm (xorTop xr zr)) :=
  degreeLaw_of_count (fun a b u => by
      rw [norm_func]
      exact count_xflat_xorTop (canon_norm a) (canon_norm b) u)
    (by rw [norm_func]; simp [xorTop])

variable (xr zr) in
/-- **xor as a rewrite theory modulo AC.**  It records the group of xor (`RTheory.groups`,
`xorGroup`), with its law. -/
def rtheory : RTheory TSig where
  ac := AC.acSpec₁ xr
  rules := xorRules xr zr
  top := xorTop xr zr
  cert := xorTop_cert
  rules_freshFree := rfl
  fresh_occurs := xorTop_fresh_occurs
  acNormal := xorTop_acNormal
  subtermNormal := xorTop_subtermNormal
  isOpaque := opaqueGate xr zr
  shapeSafe := shapeGate xr
  gated := xorGatedShape
  acInTheory d hd := by
    obtain rfl : d = ⟨xr⟩ := List.mem_singleton.mp hd
    simp [opaqueGate]
  groups := [xorGroup xr zr]
  groups_sound _ h := by
    rw [List.mem_singleton] at h
    subst h
    exact ⟨xorGroup_law, xorGroup_degreeLaw, by simp [SymbolGroup.inTheory, xorGroup]⟩

theorem rtheory_rNorm (xr zr : TSig.FunSym) : (rtheory xr zr).rNorm = xorNorm (TSig := TSig) xr zr := rfl

end Tamalean.Metatheory.Theories.Xor
