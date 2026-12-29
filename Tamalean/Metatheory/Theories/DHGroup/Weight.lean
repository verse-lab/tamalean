module

public import Tamalean.Engine.Theory.DHGroupNormalize
public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
public import Tamalean.Metatheory.Theory.Weight
import Tamalean.Metatheory.Theories.DHGroup.Signed
import Tamalean.Metatheory.Theories.DHGroup.Factors
import Tamalean.Metatheory.Theory.SortedInsertSound
import Tamalean.Metatheory.Theory.BagCountSound

/-!
# Diffie–Hellman's normalizing constructor makes no application heavier

For every weight of terms (`Normalization.TermWeight`: an application weighs two, one per
argument, and its arguments' weights), the constructor `DHGroup.top` gives no result heavier than
the application it normalizes (`top_noHeavier`), so the carrier's normalization makes no term
heavier (`NoHeavier.norm_le`), and no pattern larger under any instance of its metavariables.

* **A product or an inverse** is the Lankford normal form of its signed bag (`gNF`).  Cancelling
  and sorting keep at most the bag's atoms; the form combs them with one `mult` fewer than atoms
  and at most one `inv`, which the bag's term has at least: one `mult` fewer than its leaves, and
  an `inv` wherever the bag has a denominator (`weight_gflat`, `weight_gNF_gflat`).
* **An exponentiation** is its base, `DH-neutral`, or one exponentiation of the product of the
  exponents of a tower of two (`weight_expTop`): `exp(exp(b, x), y)` weighs as `exp(b, x·y)`
  before the product is normalized.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (encode)

variable {TSig : GTermSignature} [Destructors TSig] {w : GTerm TSig → Nat}

/-! ## The weight of a comb -/

/-- A comb weighs its atoms, and four per `mult`. -/
theorem weight_rebuild (hw : TermWeight w) (f : TSig.FunSym) :
    ∀ (cs : List (GTerm TSig)) (c : GTerm TSig),
      w (Spine.rebuild f c cs) = w c + (cs.map w).sum + 4 * cs.length
  | [], c => by simp [Spine.rebuild]
  | e :: es, c => by
      have : Spine.rebuild f c (e :: es) = Spine.rebuild f (.func f [c, e]) es := rfl
      rw [this, weight_rebuild hw f es, hw]
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega

/-- **The comb of a nonempty list weighs its atoms, and four per `mult`.** -/
theorem weight_encode (hw : TermWeight w) (mult one : TSig.FunSym) :
    ∀ {l : List (GTerm TSig)}, l ≠ [] →
      w (encode mult one l) + 4 = (l.map w).sum + 4 * l.length
  | [], h => absurd rfl h
  | c :: cs, _ => by
      show w (Spine.rebuild mult c cs) + 4 = _
      rw [weight_rebuild hw]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- The empty comb is `one`. -/
theorem weight_encode_nil (hw : TermWeight w) (mult one : TSig.FunSym) :
    w (encode mult one ([] : List (GTerm TSig))) = 2 := by
  show w (.func one []) = 2
  rw [hw]
  rfl

/-! ## The weight of a Lankford normal form -/

section Lankford

variable (mult inv one : TSig.FunSym)

/-- **A Lankford normal form without a denominator** weighs its numerator's atoms, and four per
`mult`. -/
theorem weight_genc_nil (hw : TermWeight w) {P : List (GTerm TSig)} (hP : P ≠ []) :
    w (genc mult inv one P []) + 4 = (P.map w).sum + 4 * P.length :=
  weight_encode hw mult one hP

/-- **A Lankford normal form with a denominator** weighs its atoms, four per `mult` and three for
the one `inv`: the comb of the numerator with the inverse of the denominator's comb inserted. -/
theorem weight_genc_cons (hw : TermWeight w) (P : List (GTerm TSig)) (q : GTerm TSig)
    (qs : List (GTerm TSig)) :
    w (genc mult inv one P (q :: qs)) + 1 =
      (P.map w).sum + ((q :: qs).map w).sum + 4 * (P.length + (q :: qs).length) := by
  have hperm := perm_sortedInsert (.func inv [encode mult one (q :: qs)]) P
  have hne : sortedInsert (.func inv [encode mult one (q :: qs)]) P ≠ [] :=
    fun h => by simpa [h] using hperm.length_eq
  have he := weight_encode hw mult one hne
  have hs := List.Perm.sum_nat (hperm.map w)
  have hl := hperm.length_eq
  have hq := weight_encode hw mult one (l := q :: qs) (List.cons_ne_nil _ _)
  have hinv : w (.func inv [encode mult one (q :: qs)]) = 3 + w (encode mult one (q :: qs)) := by
    rw [hw]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  show w (encode mult one (sortedInsert _ P)) + 1 = _
  simp only [List.map_cons, List.sum_cons, List.length_cons] at hs hl hq ⊢
  omega

/-! ## Cancelling and sorting keep at most the atoms -/

/-- Cancelling keeps at most the atoms' weight. -/
theorem weight_cancelCommon : ∀ P Q : List (GTerm TSig),
    ((cancelCommon P Q).1.map w).sum + ((cancelCommon P Q).2.map w).sum ≤
      (P.map w).sum + (Q.map w).sum
  | [], Q => by simp [cancelCommon]
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · have ih := weight_cancelCommon ps (Q.erase p)
        have hs := List.Perm.sum_nat ((List.perm_cons_erase hp).map w)
        simp only [cancelCommon, hp, ↓reduceIte, List.map_cons, List.sum_cons] at hs ⊢
        omega
      · have ih := weight_cancelCommon ps Q
        simp only [cancelCommon, hp, ↓reduceIte, List.map_cons, List.sum_cons]
        omega

/-- Cancelling against no denominator keeps the numerator. -/
theorem cancelCommon_nil_right : ∀ P : List (GTerm TSig), cancelCommon P [] = (P, [])
  | [] => rfl
  | p :: ps => by simp [cancelCommon, cancelCommon_nil_right ps]

/-- **The canonical pair of a signed bag** has at most its atoms, and a denominator only where
the bag has one. -/
theorem nfPair_bounds (X : SBag TSig) :
    ((nfPair X).1.map w).sum + ((nfPair X).2.map w).sum ≤ (X.1.map w).sum + (X.2.map w).sum ∧
      (nfPair X).1.length + (nfPair X).2.length ≤ X.1.length + X.2.length ∧
      (X.2 = [] → (nfPair X).2 = []) := by
  refine ⟨?_, length_nfPair X, fun h => ?_⟩
  · have h₁ := List.Perm.sum_nat ((perm_insertAll_nil (cancelCommon X.1 X.2).1).map w)
    have h₂ := List.Perm.sum_nat ((perm_insertAll_nil (cancelCommon X.1 X.2).2).map w)
    have h₃ := weight_cancelCommon (w := w) X.1 X.2
    simp only [nfPair]
    omega
  · simp [nfPair, h, cancelCommon_nil_right, insertAll]

/-! ## A term weighs at least its signed bag's atoms -/

/-- **A term weighs at least its signed bag's atoms**, four per `mult` of a comb of them, and three
for an `inv` where the bag has a denominator: its `mult`s are one fewer than its leaves, and an
`inv` swaps the bag's two sides. -/
theorem weight_gflat (hw : TermWeight w) : ∀ t : GTerm TSig,
    ((gflat mult inv one t).1.map w).sum + ((gflat mult inv one t).2.map w).sum +
      4 * ((gflat mult inv one t).1.length + (gflat mult inv one t).2.length) +
      3 * min 1 (gflat mult inv one t).2.length ≤ w t + 4 := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      rw [gflat_mult, hw]
      simp only [gadd_fst, gadd_snd, List.map_append, List.sum_append, List.length_append,
        List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at iha ihb ⊢
      omega
  | neg a iha =>
      rw [gflat_inv, hw]
      simp only [Prod.fst_swap, Prod.snd_swap, List.length_cons, List.length_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] at iha ⊢
      omega
  | unit => simp [gflat_one]
  | atom t ht =>
      rw [gflat_atom ht]
      simp

/-- **The normal form of an application's signed bag is no heavier than the application.** -/
theorem weight_gNF_gflat (hw : TermWeight w) (f : TSig.FunSym) (args : List (GTerm TSig)) :
    w (gNF mult inv one (gflat mult inv one (.func f args))) ≤ w (.func f args) := by
  have hE := hw.two_le f args
  have hA := weight_gflat mult inv one hw (.func f args)
  generalize gflat mult inv one (.func f args) = X at hA
  obtain ⟨hL, hn, hQ⟩ := nfPair_bounds (w := w) X
  rw [gNF_def]
  generalize hP' : (nfPair X).1 = P' at hL hn
  generalize hQ' : (nfPair X).2 = Q' at hL hn hQ
  cases Q' with
  | cons q qs =>
      have hX : X.2 ≠ [] := fun h => by simpa using hQ h
      have h1 : min 1 X.2.length = 1 := by
        cases hX2 : X.2 with
        | nil => exact absurd hX2 hX
        | cons _ _ => simp
      have := weight_genc_cons mult inv one hw P' q qs
      omega
  | nil =>
      cases P' with
      | nil =>
          show w (encode mult one (gList mult inv one [] [])) ≤ _
          simp only [gList]
          rw [weight_encode_nil hw]
          exact hE
      | cons c cs =>
          have := weight_genc_nil mult inv one hw (P := c :: cs) (List.cons_ne_nil _ _)
          simp only [List.map_nil, List.sum_nil, List.length_nil] at hL hn
          omega

/-- **A group product is no heavier than the product it normalizes.** -/
theorem weight_gmul (hw : TermWeight w) (a b : GTerm TSig) :
    w (gmul mult inv one a b) ≤ w (.func mult [a, b]) := by
  have := weight_gNF_gflat mult inv one hw mult [a, b]
  rwa [gflat_mult] at this

/-- **A group inverse is no heavier than the inverse it normalizes.** -/
theorem weight_ginv (hw : TermWeight w) (a : GTerm TSig) :
    w (ginv mult inv one a) ≤ w (.func inv [a]) := by
  have := weight_gNF_gflat mult inv one hw inv [a]
  rwa [gflat_inv] at this

end Lankford

/-! ## Exponentiation, and the constructor -/

/-- **An exponentiation's normal form is no heavier than the exponentiation**: its base,
`DH-neutral`, or one exponentiation of a product no heavier than the two exponents'. -/
theorem weight_expTop (S : Symbols TSig) (hw : TermWeight w) (b e : GTerm TSig) :
    w (DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e) ≤
      w (.func S.exp [b, e]) := by
  have hexp : ∀ x y : GTerm TSig, w (.func S.exp [x, y]) = 4 + w x + w y := fun x y => by
    rw [hw]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  unfold DHMonoid.expTop
  by_cases he : e = .func S.one []
  · simp only [he, ↓reduceIte]
    rw [hexp]
    omega
  simp only [he, ↓reduceIte]
  by_cases hn : b = .func S.neutral []
  · simp only [hn, ↓reduceIte]
    rw [hw, hexp]
    simp only [List.length_nil, List.map_nil, List.sum_nil]
    omega
  simp only [hn, ↓reduceIte]
  cases b with
  | metaVar e => exact e.elim
  | fresh _ => exact Nat.le_refl _
  | const _ => exact Nat.le_refl _
  | func g args =>
      match args with
      | [] => exact Nat.le_refl _
      | [_] => exact Nat.le_refl _
      | _ :: _ :: _ :: _ => exact Nat.le_refl _
      | [b', e'] =>
          by_cases hg : g = S.exp
          · subst hg
            have hm := weight_gmul S.mult S.inv S.one hw e' e
            have hmult : w (.func S.mult [e', e]) = 4 + w e' + w e := by
              rw [hw]
              simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil]
              omega
            simp only [↓reduceIte]
            split
            · rw [hexp, hexp]
              omega
            · rw [hexp, hexp, hexp]
              omega
          · simp only [hg, ↓reduceIte]
            exact Nat.le_refl _

/-- **Diffie–Hellman's normalizing constructor makes no application heavier.** -/
theorem top_noHeavier (S : Symbols TSig) : NoHeavier (top S) := by
  intro w hw f args
  match args with
  | [] => exact Nat.le_refl _
  | [a] =>
      show w (if f = S.inv then ginv S.mult S.inv S.one a else .func f [a]) ≤ _
      split
      · rename_i h
        subst h
        exact weight_ginv S.mult S.inv S.one hw a
      · exact Nat.le_refl _
  | [a, b] =>
      show w (if f = S.mult then gmul S.mult S.inv S.one a b
        else if f = S.exp then DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) a b
        else .func f [a, b]) ≤ _
      split
      · rename_i h
        subst h
        exact weight_gmul S.mult S.inv S.one hw a b
      · split
        · rename_i _ h
          subst h
          exact weight_expTop S hw a b
        · exact Nat.le_refl _
  | _ :: _ :: _ :: _ => exact Nat.le_refl _

/-- **The rewrite theory of the Diffie–Hellman group makes no application heavier.** -/
theorem rtheory_noHeavier (S : Symbols TSig) : NoHeavier (rtheory S).top :=
  rtheory_top S ▸ top_noHeavier S

end Tamalean.Metatheory.Theories.DHGroup
