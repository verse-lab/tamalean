module

public import Tamalean.Metatheory.Theories.ACU
public import Tamalean.Engine.Theory.Groups
public import Tamalean.Metatheory.Theory.Canon
public import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.BagCountSound
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# xor's normal forms: atoms, canonical terms, parity counts

The algebra of the engine's normalizing constructor `xorTop`, on its own: atoms (`xflat`,
`encode`), the canonical terms (`Canon`: sorted, duplicate-free, `zero`-free atom lists of
canonical non-`xr` atoms), the parity counts of a sum's atoms (`count_xflat_xorTop`), and the degree
law of a group whose every element is its own inverse (`degreeLaw_of_count`).  The atom algebra
is xor's instance of the shared AC-with-unit layer `Tamalean.Metatheory.Theories.ACU`.  A table's
cancelling entry normalizes by `xorTop` (`SymbolNormalizer.top_cancel`).
-/

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Engine.Theories.Xor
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

/-! ## §4  Parity counts -/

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

variable (xr zr)

/-- xor's own `Canon` is the generic one at `xorTop`. -/
theorem canon_iff : ∀ t : GTerm TSig, Canon xr zr t ↔ Normalization.Canon (xorTop xr zr) t
  | .fresh _ => Iff.rfl
  | .const _ => Iff.rfl
  | .func f args => by
      rw [Normalization.canon_func]
      simp only [Canon]
      constructor
      · rintro ⟨hl, hfix⟩
        exact ⟨fun a ha => (canon_iff a).mp (canonList_mem hl a ha), hfix⟩
      · rintro ⟨hl, hfix⟩
        exact ⟨canonList_of_forall fun a ha => (canon_iff a).mpr (hl a ha), hfix⟩
where
  canonList_mem : ∀ {l : List (GTerm TSig)}, CanonList xr zr l → ∀ a ∈ l, Canon xr zr a
    | [], _, a, ha => by simp at ha
    | _ :: _, ⟨h1, h2⟩, a, ha => by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact h1
        · exact canonList_mem h2 a ha
  canonList_of_forall : ∀ {l : List (GTerm TSig)}, (∀ a ∈ l, Canon xr zr a) → CanonList xr zr l
    | [], _ => trivial
    | _ :: _, h => ⟨h _ (by simp), canonList_of_forall fun a ha => h a (by simp [ha])⟩

variable {xr zr}

/-! ### The degree law of the group of xor

The number of a sum's summands of a kind, modulo 2 (`SymbolGroup.degree` of the group of xor), is
`List.countP` on its summand list (`degree_eq_countP`), and multiplicities that add up modulo 2
give numbers that do (`countP_mod_two_of_count`): so a normalizer under which the multiplicities
of a sum's summands are those of its parts', added modulo 2, has the degree law
(`degreeLaw_of_count`), which xor's leaf facts read. -/

/-- The degree of a term in the group of xor, of the summands of a kind, is their number. -/
theorem degree_eq_countP (q : GTerm TSig → Bool) :
    ∀ t : GTerm TSig, (SymbolGroup.mk xr none zr []).degree q t = (xflat xr zr t).countP q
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
    (SymbolGroup.mk xr none zr []).DegreeLaw nrm where
  mul q a b := by
    show (SymbolGroup.mk xr none zr []).degree q (nrm (.func xr [a, b])) % 2 = (_ + _) % 2
    rw [degree_eq_countP, degree_eq_countP, degree_eq_countP]
    have := countP_mod_two_of_count q (hcount a b)
    omega
  inv _ _ := by
    show _ % 2 = _ % 2
    simp only [SymbolGroup.invT]
    omega
  unit q := by
    show (SymbolGroup.mk xr none zr []).degree q (nrm (.func zr [])) % 2 = 0
    rw [hzero]
    simp [SymbolGroup.degree]

end Tamalean.Metatheory.Theories.Xor
