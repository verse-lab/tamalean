module

public import Tamalean.Engine.Theory.DHMonoidNormalize
import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Metatheory.Theories.ACU
import Tamalean.Metatheory.Theory.BagCountSound

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The DH monoid, against the specification

`top_cert : NormalizerCert (eqs S) (top S)` — faithfulness included, from the
distinctness of the four symbols alone — and with it the three extra obligations of an
`RTheory`: the weak freshness law (`top_fresh_occurs`), AC-normal output
(`top_acNormal`), and sound clash gates (`gatedShape`).  `rtheory S` packages them.

* **Canonical forms** (`Canon`: every node a fixed point of `top`) are, besides
  names and constants: `mult`-combs of at least two sorted atoms, each canonical, not a
  `mult` application and not `one` (`canon_mult`); and `exp(b, e)` with `b` canonical,
  not an `exp` application, not `DH-neutral`, and `e` canonical, not `one`
  (`canon_exp`).
* **`output_normal`** — `top` maps canonical arguments to canonical terms (`canon_top`).
* **`equations_agree`** — the AC equations and `mult(x, one) = x` because `mulN` is a
  function of the multiset of atoms (`mulN_congr`: `insertAll_canon`), hence
  associative and commutative, with `one` as unit on canonical terms; the two `exp`
  unit/absorption rules by computation; the tower rule
  `exp(exp(x, y), z) = exp(x, mult(y, z))` by the case split of `expTop_tower`
  (`y = one`; `z = one`; `x = DH-neutral`; `x = exp(x', e')`; otherwise), which uses
  only that the exponent product is associative with `one` as a two-sided unit.
* **`stays_equal`** — each `top` step is a chain of instances of the equations: the
  ACU steps of `ACU` §2 for `mulN`, one rule instance per `expTop` branch.

The exponent layer (§3) is proved generically in the product `mul`, so the group theory
can reuse it with its own product.
-/

namespace Tamalean.Metatheory.Theories.DHMonoid
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHMonoid

open Tamalean.Metatheory.Theories
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
variable {TSig : GTermSignature}

/-! ## §0  Distinctness -/

end Tamalean.Metatheory.Theories.DHMonoid

namespace Tamalean.Engine.Theories.DHMonoid
open Tamalean.Metatheory.Theories
open Tamalean.Metatheory.Theories
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
variable {TSig : GTermSignature}

namespace Symbols

variable (S : Symbols TSig)

private theorem distinct' : S.exp ≠ S.mult ∧ S.exp ≠ S.one ∧ S.exp ≠ S.neutral ∧
    S.mult ≠ S.one ∧ S.mult ≠ S.neutral ∧ S.one ≠ S.neutral := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩

theorem exp_ne_mult : S.exp ≠ S.mult := S.distinct'.1
theorem exp_ne_one : S.exp ≠ S.one := S.distinct'.2.1
theorem exp_ne_neutral : S.exp ≠ S.neutral := S.distinct'.2.2.1
theorem mult_ne_one : S.mult ≠ S.one := S.distinct'.2.2.2.1
theorem mult_ne_neutral : S.mult ≠ S.neutral := S.distinct'.2.2.2.2.1
theorem one_ne_neutral : S.one ≠ S.neutral := S.distinct'.2.2.2.2.2

end Symbols

end Tamalean.Engine.Theories.DHMonoid

namespace Tamalean.Metatheory.Theories.DHMonoid
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHMonoid

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
variable {TSig : GTermSignature}

/-! ## §1  The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_mult (a b : GTerm TSig) : top S S.mult [a, b] = mulN S.mult S.one a b := by
  simp [top]

@[simp] theorem top_exp (a b : GTerm TSig) :
    top S S.exp [a, b] = expTop S.exp S.one S.neutral (mulN S.mult S.one) a b := by
  simp [top, S.exp_ne_mult]

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- Away from a binary `mult` or `exp` node, `top` is `GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ ((f = S.mult ∨ f = S.exp) ∧ args.length = 2)) : top S f args = .func f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
      have hm : f ≠ S.mult := fun hf => h ⟨Or.inl hf, rfl⟩
      have he : f ≠ S.exp := fun hf => h ⟨Or.inr hf, rfl⟩
      simp [top, hm, he]
  | _ :: _ :: _ :: _ => rfl

end Shape

/-! ## §2  The exponent product `mulN`

Everything here holds for arbitrary symbols `mult`, `one`: `mulN` is a function of the
*multiset* of its arguments' atoms. -/

section Mul

variable {mult one : TSig.FunSym}

/-- The atoms of a product are the sorted union of the factors' atoms — for any two
terms. -/
theorem xflat_mulN (a b : GTerm TSig) :
    xflat mult one (mulN mult one a b) = insertAll (xflat mult one a ++ xflat mult one b) [] :=
  ACU.xflat_encode_insertAll a b

theorem encode_xflat_mulN (a b : GTerm TSig) :
    encode mult one (xflat mult one (mulN mult one a b)) = mulN mult one a b := by
  rw [xflat_mulN]; rfl

/-- `mulN` depends on its arguments only through the multiset of their atoms. -/
theorem mulN_congr {a b a' b' : GTerm TSig}
    (h : (xflat mult one a ++ xflat mult one b).Perm (xflat mult one a' ++ xflat mult one b')) :
    mulN mult one a b = mulN mult one a' b' := by
  unfold mulN; rw [insertAll_canon h]

theorem mulN_comm (a b : GTerm TSig) : mulN mult one a b = mulN mult one b a :=
  mulN_congr List.perm_append_comm

theorem mulN_assoc (a b c : GTerm TSig) :
    mulN mult one (mulN mult one a b) c = mulN mult one a (mulN mult one b c) := by
  apply mulN_congr
  rw [xflat_mulN, xflat_mulN]
  refine ((perm_insertAll_nil _).append_right _).trans ?_
  rw [List.append_assoc]
  exact (perm_insertAll_nil _).symm.append_left _

/-- `one` is a left unit, on a term with a sorted atom list that it encodes. -/
theorem mulN_one_left {a : GTerm TSig} (hs : Sorted (xflat mult one a))
    (he : encode mult one (xflat mult one a) = a) : mulN mult one (.func one []) a = a := by
  unfold mulN
  rw [ACU.xflat_unit, List.nil_append, insertAll_of_sorted hs, he]

theorem mulN_one_right {a : GTerm TSig} (hs : Sorted (xflat mult one a))
    (he : encode mult one (xflat mult one a) = a) : mulN mult one a (.func one []) = a := by
  rw [mulN_comm]; exact mulN_one_left hs he

/-- A product that is a fresh name exposes a fresh atom of a factor. -/
theorem mulN_fresh {a b : GTerm TSig} {n : Nat} (h : mulN mult one a b = .fresh n) :
    (GTerm.fresh n).IsSubterm a ∨ (GTerm.fresh n).IsSubterm b := by
  have hl := ACU.encode_eq_fresh h
  have hm : GTerm.fresh n ∈ xflat mult one a ++ xflat mult one b := by
    have h' : GTerm.fresh n ∈ insertAll (xflat mult one a ++ xflat mult one b) [] := by
      rw [hl]; simp
    rcases mem_insertAll.mp h' with h'' | h''
    · exact h''
    · simp at h''
  rcases List.mem_append.mp hm with h' | h'
  · exact Or.inl (ACU.isSubterm_of_mem_xflat h')
  · exact Or.inr (ACU.isSubterm_of_mem_xflat h')

end Mul

/-! ## §3  The exponent layer, generic in the exponent product

Nothing in this section depends on `mul` beyond the hypotheses stated: the group theory
reuses it with a product that can return `one`. -/

section ExpLayer

variable {exp one neutral : TSig.FunSym} {mul : GTerm TSig → GTerm TSig → GTerm TSig}

theorem expTop_one (b : GTerm TSig) : expTop exp one neutral mul b (.func one []) = b := by
  simp [expTop]

theorem expTop_neutral {e : GTerm TSig} (he : e ≠ .func one []) :
    expTop exp one neutral mul (.func neutral []) e = .func neutral [] := by
  simp [expTop, he]

theorem expTop_exp {b' e' e : GTerm TSig} (he : e ≠ .func one []) :
    expTop exp one neutral mul (.func exp [b', e']) e =
      if mul e' e = .func one [] then b' else .func exp [b', mul e' e] := by
  simp [expTop, he]

theorem expTop_other {b e : GTerm TSig} (he : e ≠ .func one []) (hb : b ≠ .func neutral [])
    (hna : ¬ Spine.IsApp exp b) : expTop exp one neutral mul b e = .func exp [b, e] := by
  unfold expTop
  rw [ite_eq_right he, ite_eq_right hb]
  match b, hna with
  | .fresh _, _ => rfl
  | .const _, _ => rfl
  | .func _ [], _ => rfl
  | .func _ [_], _ => rfl
  | .func g [b', e'], hna =>
      have hg : g ≠ exp := fun hg => hna ⟨b', e', by rw [hg]⟩
      simp [hg]
  | .func _ (_ :: _ :: _ :: _), _ => rfl

/-- **The tower rule, on normal forms.**  `exp(exp(X, Y), Z)` and `exp(X, Y·Z)` normalize
alike, by cases: `Y = one`; `Z = one`; `X = DH-neutral`; `X = exp(X', E')`; otherwise.
The product need only be associative, with `one` as a two-sided unit, on the terms `P`
singles out; `X`, if an `exp` node, must have a `P`, non-`one` exponent over a base that
is neither `DH-neutral` nor an `exp` node (what canonical forms guarantee). -/
theorem expTop_tower (P : GTerm TSig → Prop)
    (hl : ∀ a, P a → mul (.func one []) a = a) (hr : ∀ a, P a → mul a (.func one []) = a)
    (hassoc : ∀ a b c, P a → P b → P c → mul (mul a b) c = mul a (mul b c))
    {X Y Z : GTerm TSig} (hY : P Y) (hZ : P Z)
    (hX : ∀ X' E', X = .func exp [X', E'] →
      P E' ∧ E' ≠ .func one [] ∧ X' ≠ .func neutral [] ∧ ¬ Spine.IsApp exp X') :
    expTop exp one neutral mul (expTop exp one neutral mul X Y) Z =
      expTop exp one neutral mul X (mul Y Z) := by
  -- `Y = one`
  by_cases hY1 : Y = .func one []
  · subst hY1; rw [expTop_one, hl Z hZ]
  -- `Z = one`
  by_cases hZ1 : Z = .func one []
  · subst hZ1; rw [expTop_one, hr Y hY]
  -- `X = DH-neutral`
  by_cases hXn : X = .func neutral []
  · subst hXn
    rw [expTop_neutral hY1, expTop_neutral hZ1]
    by_cases hm : mul Y Z = .func one []
    · rw [hm, expTop_one]
    · rw [expTop_neutral hm]
  -- `X = exp(X', E')`
  by_cases hXa : Spine.IsApp exp X
  · obtain ⟨X', E', rfl⟩ := hXa
    obtain ⟨hE, hE1, hX'n, hX'a⟩ := hX X' E' rfl
    rw [expTop_exp hY1]
    by_cases hm1 : mul E' Y = .func one []
    · -- `E'·Y = one`: dead in a monoid, live in a group
      rw [ite_eq_left hm1, expTop_other hZ1 hX'n hX'a]
      have hZE : mul E' (mul Y Z) = Z := by
        rw [← hassoc E' Y Z hE hY hZ, hm1, hl Z hZ]
      by_cases hm : mul Y Z = .func one []
      · rw [hm, expTop_one]
        have hEZ : E' = Z :=
          calc E' = mul E' (.func one []) := (hr E' hE).symm
            _ = mul E' (mul Y Z) := by rw [hm]
            _ = Z := hZE
        rw [hEZ]
      · rw [expTop_exp hm, hZE, ite_eq_right hZ1]
    · rw [ite_eq_right hm1, expTop_exp hZ1, hassoc E' Y Z hE hY hZ]
      by_cases hm : mul Y Z = .func one []
      · rw [hm, expTop_one, hr E' hE, ite_eq_right hE1]
      · rw [expTop_exp hm]
  -- otherwise: `X` is a plain base
  · rw [expTop_other hY1 hXn hXa, expTop_exp hZ1]
    by_cases hm : mul Y Z = .func one []
    · rw [ite_eq_left hm, hm, expTop_one]
    · rw [ite_eq_right hm, expTop_other hm hXn hXa]

/-- **The exponent layer stays in the class**: each branch is one instance of a rule
(the tower rule followed by the product's own step, then the unit rule if the product is
`one`). -/
theorem expTop_stays_equal {E : Equations TSig} {mult : TSig.FunSym}
    (h1 : ∀ x, EquationalEq E (.func exp [x, .func one []]) x)
    (h2 : ∀ x, EquationalEq E (.func exp [.func neutral [], x]) (.func neutral []))
    (h3 : ∀ x y z, EquationalEq E (.func exp [.func exp [x, y], z])
      (.func exp [x, .func mult [y, z]]))
    (hmul : ∀ a b, EquationalEq E (.func mult [a, b]) (mul a b))
    (b e : GTerm TSig) :
    EquationalEq E (.func exp [b, e]) (expTop exp one neutral mul b e) := by
  by_cases he : e = .func one []
  · subst he; rw [expTop_one]; exact h1 b
  by_cases hb : b = .func neutral []
  · subst hb; rw [expTop_neutral he]; exact h2 e
  by_cases hna : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [expTop_exp he]
    have step : EquationalEq E (.func exp [.func exp [b', e'], e]) (.func exp [b', mul e' e]) :=
      (h3 b' e' e).trans (ACU.congr2 exp (.refl b') (hmul e' e))
    split
    · rename_i hm
      rw [hm] at step
      exact step.trans (h1 b')
    · exact step
  · rw [expTop_other he hb hna]; exact .refl _

/-- The exponent layer never invents a fresh name: a fresh result is a subterm of the
base. -/
theorem expTop_fresh {b e : GTerm TSig} {n : Nat}
    (h : expTop exp one neutral mul b e = .fresh n) : (GTerm.fresh n).IsSubterm b := by
  by_cases he : e = .func one []
  · subst he; rw [expTop_one] at h; rw [h]; exact .refl _
  by_cases hb : b = .func neutral []
  · subst hb; rw [expTop_neutral he] at h; cases h
  by_cases hna : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [expTop_exp he] at h
    split at h
    · subst h
      exact .func (by simp) (.refl _)
    · cases h
  · rw [expTop_other he hb hna] at h; cases h

end ExpLayer

/-! ## §4  Canonical terms -/

mutual

/-- `t` is built entirely out of `top`-fixed applications. -/
@[expose] def Canon (S : Symbols TSig) : GTerm TSig → Prop
  | .fresh _ => True
  | .const _ => True
  | .func f args => CanonList S args ∧ top S f args = .func f args

/-- `Canon` on every element of a list. -/
def CanonList (S : Symbols TSig) : List (GTerm TSig) → Prop
  | [] => True
  | t :: ts => Canon S t ∧ CanonList S ts

end

section Canonical

variable (S : Symbols TSig)

theorem canonList_iff (l : List (GTerm TSig)) :
    CanonList S l ↔ ∀ a ∈ l, Canon S a := by
  induction l with
  | nil => simp [CanonList]
  | cons t ts ih => simp [CanonList, ih]

theorem canon_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    Canon S (.func f args) ↔ ((∀ a ∈ args, Canon S a) ∧ top S f args = .func f args) := by
  show (CanonList S args ∧ _) ↔ _
  rw [canonList_iff]

/-- Canonical terms are fixed points of the normalizer. -/
theorem canon_norm_eq : ∀ t : GTerm TSig, Canon S t → norm (top S) t = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func f args ih =>
      intro h
      rw [canon_func] at h
      rw [norm_func]
      have hmap : args.map (norm (top S)) = args := by
        have hc := List.map_congr_left (l := args) (f := norm (top S)) (g := id)
          (fun a ha => ih a ha (h.1 a ha))
        simpa using hc
      rw [hmap]
      exact h.2

theorem canon_one : Canon S (.func S.one []) := by
  rw [canon_func]; exact ⟨by simp, rfl⟩

theorem canon_neutral : Canon S (.func S.neutral []) := by
  rw [canon_func]; exact ⟨by simp, rfl⟩

/-- A canonical `mult` node is the product of its two arguments. -/
private theorem mult_eq_mulN {a b : GTerm TSig} (h : Canon S (.func S.mult [a, b])) :
    GTerm.func S.mult [a, b] = mulN S.mult S.one a b := by
  rw [← top_mult S a b]; exact ((canon_func S _ _).mp h).2.symm

/-- **The product invariant**: a canonical term's atom list is sorted and made of
canonical atoms. -/
theorem canon_xflat : ∀ t : GTerm TSig, Canon S t →
    Sorted (xflat S.mult S.one t) ∧ ∀ v ∈ xflat S.mult S.one t, Canon S v := by
  intro t
  induction t using ACU.atomInduction (op := S.mult) (u := S.one) with
  | fresh n => intro h; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]
               exact ⟨by simp [Sorted], by simpa using h⟩
  | const s => intro h; rw [ACU.xflat_atom (ACU.isAtom_const s)]
               exact ⟨by simp [Sorted], by simpa using h⟩
  | unit => intro _; rw [ACU.xflat_unit]; exact ⟨sorted_nil, by simp⟩
  | other f args _ hat =>
      intro h; rw [ACU.xflat_atom hat]
      exact ⟨by simp [Sorted], by simpa using h⟩
  | app a b iha ihb =>
      intro h
      have hargs := ((canon_func S _ _).mp h).1
      have ha := iha (hargs a (by simp))
      have hb := ihb (hargs b (by simp))
      rw [mult_eq_mulN S h, xflat_mulN]
      refine ⟨insertAll_sorted _ sorted_nil, ?_⟩
      intro v hv
      rcases mem_insertAll.mp hv with h' | h'
      · rcases List.mem_append.mp h' with h'' | h''
        · exact ha.2 v h''
        · exact hb.2 v h''
      · simp at h'

/-- A canonical term is the encoding of its own atom list. -/
theorem encode_xflat : ∀ t : GTerm TSig, Canon S t →
    encode S.mult S.one (xflat S.mult S.one t) = t := by
  intro t
  induction t using ACU.atomInduction (op := S.mult) (u := S.one) with
  | fresh n => intro _; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]; rfl
  | const s => intro _; rw [ACU.xflat_atom (ACU.isAtom_const s)]; rfl
  | unit => intro _; rw [ACU.xflat_unit]; rfl
  | other f args _ hat => intro _; rw [ACU.xflat_atom hat]; rfl
  | app a b _ _ =>
      intro h
      rw [mult_eq_mulN S h, encode_xflat_mulN]

/-- **The fixed-point criterion for products**: the encoding of a sorted list of
canonical atoms is canonical. -/
theorem canon_encode : ∀ {l : List (GTerm TSig)}, Sorted l →
    (∀ v ∈ l, Canon S v ∧ ACU.IsAtom S.mult S.one v) → Canon S (encode S.mult S.one l)
  | [], _, _ => canon_one S
  | c :: cs, hs, hl => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon S v ∧ ACU.IsAtom S.mult S.one v) →
          Canon S (Spine.rebuild S.mult c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hsub : (c :: m).Sublist (c :: (m ++ [a])) :=
              (List.sublist_append_left m [a]).cons_cons c
            have hm' : ∀ v ∈ c :: m, Canon S v ∧ ACU.IsAtom S.mult S.one v :=
              fun v hv => hm v (hsub.subset hv)
            have hR : Canon S (Spine.rebuild S.mult c m) := ih hs'.1 hm'
            have hca := hm a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with h' | h'
              · rw [h']; exact hR
              · rw [List.mem_singleton.mp h']; exact hca.1
            · rw [top_mult]
              unfold mulN
              have hx : xflat S.mult S.one (Spine.rebuild S.mult c m) = c :: m :=
                ACU.xflat_encode (l := c :: m) (fun v hv => (hm' v hv).2)
              rw [hx, ACU.xflat_atom hca.2, List.cons_append, insertAll_of_sorted hs,
                ← Spine.rebuild_append_one]
              rfl
      exact key cs hs hl

/-- Products of canonical terms are canonical. -/
theorem canon_mulN {a b : GTerm TSig} (ha : Canon S a) (hb : Canon S b) :
    Canon S (mulN S.mult S.one a b) := by
  refine canon_encode S (insertAll_sorted _ sorted_nil) ?_
  intro v hv
  have hv' : v ∈ xflat S.mult S.one a ++ xflat S.mult S.one b := by
    rcases mem_insertAll.mp hv with h | h
    · exact h
    · simp at h
  rcases List.mem_append.mp hv' with h | h
  · exact ⟨(canon_xflat S a ha).2 v h, ACU.isAtom_of_mem_xflat h⟩
  · exact ⟨(canon_xflat S b hb).2 v h, ACU.isAtom_of_mem_xflat h⟩

/-- **Canonical products** are exactly the left combs of at least two sorted canonical
atoms (neither `mult` applications nor `one`). -/
theorem canon_mult {a b : GTerm TSig} :
    Canon S (.func S.mult [a, b]) ↔
      ∃ c x cs, GTerm.func S.mult [a, b] = Spine.rebuild S.mult c (x :: cs) ∧
        Sorted (c :: x :: cs) ∧ ∀ v ∈ c :: x :: cs, Canon S v ∧ ACU.IsAtom S.mult S.one v := by
  constructor
  · intro h
    have hx := canon_xflat S _ h
    have he := encode_xflat S _ h
    have hat : ∀ v ∈ xflat S.mult S.one (.func S.mult [a, b]), ACU.IsAtom S.mult S.one v :=
      fun v hv => ACU.isAtom_of_mem_xflat hv
    match xflat S.mult S.one (.func S.mult [a, b]), hx, he, hat with
    | [], _, he, _ => exact absurd he (by simp [encode, Xor.zeroT])
    | [c], _, he, hat => exact ((hat c (by simp)).1 ⟨a, b, he⟩).elim
    | c :: x :: cs, hx, he, hat =>
        exact ⟨c, x, cs, he.symm, hx.1, fun v hv => ⟨hx.2 v hv, hat v hv⟩⟩
  · rintro ⟨c, x, cs, heq, hs, hl⟩
    rw [heq]
    exact canon_encode S (l := c :: x :: cs) hs hl

private theorem sizeOf_lt_of_mem {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
    (h : a ∈ args) : sizeOf a < sizeOf (GTerm.func f args) := by
  have := List.sizeOf_lt_of_mem h
  simp only [GTerm.func.sizeOf_spec]
  omega

private theorem ne_func_left (f : TSig.FunSym) (t r : GTerm TSig) : t ≠ .func f [t, r] := by
  intro h
  have h1 := sizeOf_lt_of_mem (f := f) (a := t) (args := [t, r]) (by simp)
  rw [← h] at h1
  exact Nat.lt_irrefl _ h1

/-- **The exponentiation invariant**: a canonical `exp` node has a canonical base that is
neither `DH-neutral` nor an `exp` node, and a canonical exponent that is not `one`. -/
theorem canon_exp {b e : GTerm TSig} :
    Canon S (.func S.exp [b, e]) ↔
      Canon S b ∧ Canon S e ∧ e ≠ .func S.one [] ∧ b ≠ .func S.neutral [] ∧
        ¬ Spine.IsApp S.exp b := by
  rw [canon_func, top_exp]
  constructor
  · rintro ⟨hargs, hfix⟩
    have hb := hargs b (by simp)
    have he := hargs e (by simp)
    have he1 : e ≠ .func S.one [] := by
      intro he1
      rw [he1, expTop_one] at hfix
      exact ne_func_left S.exp b _ hfix
    have hbn : b ≠ .func S.neutral [] := by
      intro hbn
      rw [hbn, expTop_neutral he1] at hfix
      simp at hfix
    have hba : ¬ Spine.IsApp S.exp b := by
      rintro ⟨b', e', rfl⟩
      rw [expTop_exp he1] at hfix
      split at hfix
      · -- `b' = exp(exp(b', e'), e)`: too big
        have h1 := sizeOf_lt_of_mem (f := S.exp) (a := b') (args := [b', e']) (by simp)
        have h2 := sizeOf_lt_of_mem (f := S.exp) (a := .func S.exp [b', e'])
          (args := [.func S.exp [b', e'], e]) (by simp)
        rw [← hfix] at h2
        omega
      · simp only [GTerm.func.injEq, List.cons.injEq] at hfix
        exact ne_func_left S.exp b' e' hfix.2.1
    exact ⟨hb, he, he1, hbn, hba⟩
  · rintro ⟨hb, he, he1, hbn, hba⟩
    refine ⟨?_, expTop_other he1 hbn hba⟩
    intro a ha
    rcases List.mem_cons.mp ha with h' | h'
    · rw [h']; exact hb
    · rw [List.mem_singleton.mp h']; exact he

/-- The exponent layer maps canonical arguments to canonical terms. -/
theorem canon_expTop {b e : GTerm TSig} (hb : Canon S b) (he : Canon S e) :
    Canon S (expTop S.exp S.one S.neutral (mulN S.mult S.one) b e) := by
  by_cases he1 : e = .func S.one []
  · rw [he1, expTop_one]; exact hb
  by_cases hbn : b = .func S.neutral []
  · rw [hbn, expTop_neutral he1]; exact canon_neutral S
  by_cases hba : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', _, hb'n, hb'a⟩ := (canon_exp S).mp hb
    rw [expTop_exp he1]
    split
    · exact hb'
    · rename_i hm
      exact (canon_exp S).mpr ⟨hb', canon_mulN S he' he, hm, hb'n, hb'a⟩
  · rw [expTop_other he1 hbn hba]
    exact (canon_exp S).mpr ⟨hb, he, he1, hbn, hba⟩

/-- `top` maps canonical arguments to canonical terms. -/
theorem canon_top (f : TSig.FunSym) (args : List (GTerm TSig))
    (hc : ∀ a ∈ args, Canon S a) : Canon S (top S f args) := by
  by_cases h : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl, hc with
    | [a, b], _, hc =>
        have ha := hc a (by simp)
        have hb := hc b (by simp)
        rcases hf with rfl | rfl
        · rw [top_mult]; exact canon_mulN S ha hb
        · rw [top_exp]; exact canon_expTop S ha hb
  · rw [top_id S f args h, canon_func]
    exact ⟨hc, top_id S f args h⟩

/-- Every normal form is canonical. -/
theorem canon_norm (t : GTerm TSig) : Canon S (norm (top S) t) := by
  induction t using GTerm.inductionOn with
  | fresh n => exact trivial
  | const s => exact trivial
  | func f args ih =>
      rw [norm_func]
      refine canon_top S f _ ?_
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

theorem canon_of_isNormalized {t : GTerm TSig} (h : IsNormalized (top S) t) : Canon S t :=
  h ▸ canon_norm S t

/-- A subterm of a canonical term is canonical. -/
theorem canon_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t) (ht : Canon S t) :
    Canon S u := by
  induction hsub with
  | refl => exact ht
  | func ha _ ih => exact ih (((canon_func S _ _).mp ht).1 _ ha)

/-- **The subterm law**: a subterm of a normal form is a normal form. -/
theorem top_subtermNormal : SubtermNormal (norm (top S)) :=
  fun _ _ ht hsub => canon_norm_eq S _ (canon_of_subterm S hsub (canon_of_isNormalized S ht))

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) := by
  intro f args h
  exact canon_norm_eq S _ (canon_top S f args (fun a ha => canon_of_isNormalized S (h a ha)))

/-- `one` is a two-sided unit of `mulN` on canonical terms. -/
theorem mulN_one_left_of_canon {a : GTerm TSig} (ha : Canon S a) :
    mulN S.mult S.one (.func S.one []) a = a :=
  mulN_one_left (canon_xflat S a ha).1 (encode_xflat S a ha)

theorem mulN_one_right_of_canon {a : GTerm TSig} (ha : Canon S a) :
    mulN S.mult S.one a (.func S.one []) = a :=
  mulN_one_right (canon_xflat S a ha).1 (encode_xflat S a ha)

end Canonical

/-! ## §5  `NormalizerCert.equations_agree` -/

section Agree

variable (S : Symbols TSig)

private theorem acSpec₁_equations (f : TSig.FunSym) :
    Theories.AC.equations f =
      Spine.swapEq f ++
        [((GTermPattern.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (GTermPattern.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := rfl

/-- **The tower rule on normal forms**, the monoid instance of `expTop_tower`. -/
theorem expTop_tower_canon {X Y Z : GTerm TSig} (hX : Canon S X) (hY : Canon S Y)
    (hZ : Canon S Z) :
    expTop S.exp S.one S.neutral (mulN S.mult S.one)
        (expTop S.exp S.one S.neutral (mulN S.mult S.one) X Y) Z =
      expTop S.exp S.one S.neutral (mulN S.mult S.one) X (mulN S.mult S.one Y Z) := by
  refine expTop_tower (Canon S) (fun a ha => mulN_one_left_of_canon S ha)
    (fun a ha => mulN_one_right_of_canon S ha) (fun a b c _ _ _ => mulN_assoc a b c) hY hZ ?_
  intro X' E' hXe
  subst hXe
  obtain ⟨_, hE, hE1, hX'n, hX'a⟩ := (canon_exp S).mp hX
  exact ⟨hE, hE1, hX'n, hX'a⟩

/-- **`NormalizerCert.equations_agree`**. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ eqs S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hc : ∀ i, Canon S (norm (top S) (tv i)) := fun i => canon_norm S _
  rw [eqs, acSpec₁_equations, eqsWithoutAC] at hmem
  simp only [Spine.swapEq, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- the AC reordering equation `mult(mult(x, y), z) = mult(mult(x, z), y)`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_mult]
    rw [mulN_assoc, mulN_assoc, mulN_comm (norm (top S) (tv ⟨1⟩))]
  · -- commutativity
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_mult]
    exact mulN_comm _ _
  · -- `exp(x, one) = x`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_exp, top_nil]
    exact expTop_one _
  · -- `exp(DH-neutral, x) = DH-neutral`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_exp, top_nil]
    by_cases h : norm (top S) (tv ⟨0⟩) = .func S.one []
    · rw [h, expTop_one]
    · exact expTop_neutral h
  · -- `exp(exp(x, y), z) = exp(x, mult(y, z))`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_exp, top_mult]
    exact expTop_tower_canon S (hc _) (hc _) (hc _)
  · -- `mult(x, one) = x`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_mult, top_nil]
    exact mulN_one_right_of_canon S (hc _)

end Agree

/-! ## §6  `NormalizerCert.stays_equal` -/

section Steps

variable (S : Symbols TSig)

/-- The DH monoid theory contains AC for `mult` and `one` as its unit. -/
theorem hasACU : ACU.HasACU (eqs S) S.mult S.one where
  ac := List.subset_append_left _ _
  unit := List.mem_append_right _ (by simp [eqsWithoutAC, ACU.unitEq])

theorem eq_exp_one (x : GTerm TSig) : EquationalEq (eqs S) (.func S.exp [x, .func S.one []]) x := by
  have h := EquationalEq.equation (E := eqs S)
    (lhs := (.func S.exp [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig))
    (rhs := .metaVar ⟨0⟩) (List.mem_append_right _ (by simp [eqsWithoutAC])) (fun _ => x)
  simpa using h

theorem eq_exp_neutral (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.exp [.func S.neutral [], x]) (.func S.neutral []) := by
  have h := EquationalEq.equation (E := eqs S)
    (lhs := (.func S.exp [.func S.neutral [], .metaVar ⟨0⟩] : GTermPattern TSig))
    (rhs := .func S.neutral []) (List.mem_append_right _ (by simp [eqsWithoutAC])) (fun _ => x)
  simpa using h

theorem eq_exp_exp (x y z : GTerm TSig) :
    EquationalEq (eqs S) (.func S.exp [.func S.exp [x, y], z])
      (.func S.exp [x, .func S.mult [y, z]]) := by
  have h := EquationalEq.equation (E := eqs S)
    (lhs := (.func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] :
      GTermPattern TSig))
    (rhs := .func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (List.mem_append_right _ (by simp [eqsWithoutAC]))
    (fun id => if id.val = 0 then x else if id.val = 1 then y else z)
  simpa using h

/-- A `mult` node equals the product `mulN` computes. -/
theorem eq_mulN (a b : GTerm TSig) :
    EquationalEq (eqs S) (.func S.mult [a, b]) (mulN S.mult S.one a b) :=
  ACU.eq_encode_insertAll (hasACU S) a b

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal : ∀ f args, EquationalEq (eqs S) (.func f args) (top S f args) := by
  intro f args
  by_cases h : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl
        · rw [top_mult]; exact eq_mulN S a b
        · rw [top_exp]
          exact expTop_stays_equal (eq_exp_one S) (eq_exp_neutral S) (eq_exp_exp S)
            (eq_mulN S) a b
  · rw [top_id S f args h]; exact .refl _

end Steps

/-! ## §7  The obligation, discharged -/

section Cert

variable (S : Symbols TSig)

/-- **`top` is a certified normalizing constructor for the DH monoid**: sound *and*
faithful, from the distinctness of the four symbols alone. -/
theorem top_cert : NormalizerCert (eqs S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal S

theorem dhmNorm_isNormalizingFor : IsNormalizingFor (eqs S) (dhmNorm S) :=
  isNormalizingFor (top_cert S)

theorem dhmNorm_idempotent (t : GTerm TSig) : dhmNorm S (dhmNorm S t) = dhmNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

end Cert

/-! ## §8  The `RTheory` obligations -/

section RTheoryObligations

variable (S : Symbols TSig)

/-- `top` may expose a fresh atom of an argument, never invent one. -/
theorem top_fresh {f : TSig.FunSym} {args : List (GTerm TSig)} {n : Nat}
    (h : top S f args = .fresh n) : ∃ a ∈ args, (GTerm.fresh n).IsSubterm a := by
  by_cases hf : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := hf
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl
        · rw [top_mult] at h
          rcases mulN_fresh h with h' | h'
          · exact ⟨a, by simp, h'⟩
          · exact ⟨b, by simp, h'⟩
        · rw [top_exp] at h
          exact ⟨a, by simp, expTop_fresh h⟩
  · rw [top_id S f args hf] at h; cases h

/-- **The weak freshness law.**  (The strong one fails: `exp(~n, one)` normalizes to
`~n`.) -/
theorem top_fresh_occurs : NormFreshOccurs (norm (top S)) := by
  intro f args n h
  rw [norm_func] at h
  obtain ⟨a', ha', hsub⟩ := top_fresh S h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, hsub⟩

/-- DH-monoid-canonical terms are AC-canonical for `mult`. -/
theorem canon_ac (t : GTerm TSig) (h : Canon S t) : AC.Canon (AC.acSpec₁ S.mult) t :=
  (ACU.canon_ac (C := Canon S) (fun f args hc => ((canon_func S f args).mp hc).1)
    (fun t ht => (canon_xflat S t ht).1) (encode_xflat S) t h).1

/-- **Only AC reaches the solver**: DH monoid normal forms are AC-normal. -/
theorem top_acNormal (t : GTerm TSig) :
    norm (AC.acTop (AC.acSpec₁ S.mult)) (norm (top S) t) = norm (top S) t :=
  AC.canon_norm_eq _ _ (canon_ac S _ (canon_norm S t))

/-- `top_acNormal`, in the AC engine's vocabulary: normal forms are fixed by
`AC.acNorm (AC.acSpec₁ mult)`. -/
theorem dhmNorm_ac (t : GTerm TSig) :
    AC.acNorm (AC.acSpec₁ S.mult) (dhmNorm S t) = dhmNorm S t :=
  top_acNormal S t

private theorem top_id_of_ne {f : TSig.FunSym} (he : f ≠ S.exp) (hm : f ≠ S.mult)
    (args : List (GTerm TSig)) : top S f args = .func f args :=
  top_id S f args (fun h => h.1.elim hm he)

/-- The DH monoid's clash gates are sound. -/
theorem gatedShape : GTermPattern.GatedShape (norm (top S)) (opaqueGate S) (shapeGate S) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    have hf' : f ≠ S.exp ∧ f ≠ S.mult := by simpa [shapeGate] using hf
    rw [norm_func, top_id_of_ne S hf'.1 hf'.2]
    simp [Spine.topShape]
  argwise f hf args := by
    have hf' : f ≠ S.exp ∧ f ≠ S.mult := by
      simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not] at hf
      exact ⟨hf.1.1.1, hf.1.1.2⟩
    rw [norm_func, top_id_of_ne S hf'.1 hf'.2]
  opaque_shape f hf := by
    simp only [opaqueGate, shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hf ⊢
    exact hf.1.1

/-- **The DH monoid as a rewrite theory modulo AC.** -/
@[expose] def rtheory (S : Symbols TSig) : RTheory TSig where
  ac := AC.acSpec₁ S.mult
  rules := eqsWithoutAC S
  top := top S
  cert := top_cert S
  rules_freshFree := rfl
  fresh_occurs := top_fresh_occurs S
  acNormal := top_acNormal S
  subtermNormal := top_subtermNormal S
  isOpaque := opaqueGate S
  shapeSafe := shapeGate S
  gated := gatedShape S
  acInTheory d hd := by
    obtain rfl : d = ⟨S.mult⟩ := List.mem_singleton.mp hd
    simp [opaqueGate]

theorem rtheory_rNorm : (rtheory S).rNorm = dhmNorm S := rfl

theorem rtheory_equations : (rtheory S).equations = eqs S := rfl

end RTheoryObligations

end Tamalean.Metatheory.Theories.DHMonoid
