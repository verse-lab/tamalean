module

public import Tamalean.Metatheory.Theories.DHGroup.Signed
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Tamalean.Metatheory.Theory.VariantsSound
public import Tamalean.Engine.Theory.RTheory
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.TermOrderSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The DH group, against the specification

`top_cert : NormalizerCert (eqs S) (top S)` — faithfulness included, over the whole
equation list (AC for `mult` and Tamarin's thirteen rules), from the distinctness of the
five symbols alone — and with it the three extra obligations of an `RTheory`: the weak
freshness law (`top_fresh_occurs`), AC-normal output (`top_acNormal`), and sound clash
gates (`gatedShape`).  `rtheory S` packages them.

* **Canonical forms** (`Canon`: every node a fixed point of `top`).  A canonical term is
  the Lankford normal form of its own signed bag, and that bag is reduced (sorted, no
  atom on both sides) and made of canonical group atoms (`canon_gflat`).  Conversely the
  Lankford normal form of every reduced bag of canonical atoms is canonical
  (`canon_genc`, by induction along the comb: each partial comb is itself the normal
  form of a reduced bag, so `gmul` fixes it).  A canonical `exp` node is
  `exp(b, e)` with `b` canonical, not an `exp` node, not `DH-neutral`, and `e`
  canonical, not `one` (`canon_exp`).
* **Canonical extensionality** (`canon_ext_coef`): two canonical terms with the same
  integer coefficient for every atom are equal — immediate from the above, because a
  reduced bag is determined by its coefficients (`Reduced.ext`).
* **`equations_agree`** — every group equation (the two AC equations and rules 4–13)
  by `canon_ext_coef`: both sides are canonical, and their coefficients agree by linear
  arithmetic (`coef_gmul`, `coef_ginv`, `coef_one`; closed by `omega`).  The three `exp`
  rules through the DH monoid's generic exponent layer: `expTop_tower` needs the group
  product to be associative (on all terms, `gmul_assoc`) with `one` as a two-sided unit
  on canonical terms — its `m = one` branch is live here.
* **`stays_equal`** — `Signed` §5 for the group layer (`eq_gmul`, `eq_ginv`, from the
  four group laws `HasGroup` that rules 4, 5, 8, 13 supply, plus AC and rule 9), one
  rule instance per `expTop` branch for the exponent layer.
* **`output_normal`** — `top` maps canonical arguments to canonical terms (`canon_top`).
-/

namespace Tamalean.Spec.Theories.DHGroup

open Tamalean.Metatheory.Theories Tamalean.Engine.Theories Tamalean.Metatheory.Theories.DHGroup
  Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)
variable {TSig : GTermSignature}

/-! ## §0  Distinctness -/

namespace Symbols

variable (S : Symbols TSig)

private theorem distinct' : S.exp ≠ S.mult ∧ S.exp ≠ S.inv ∧ S.exp ≠ S.one ∧
    S.exp ≠ S.neutral ∧ S.mult ≠ S.inv ∧ S.mult ≠ S.one ∧ S.mult ≠ S.neutral ∧
    S.inv ≠ S.one ∧ S.inv ≠ S.neutral ∧ S.one ≠ S.neutral := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem exp_ne_mult : S.exp ≠ S.mult := S.distinct'.1
theorem exp_ne_inv : S.exp ≠ S.inv := S.distinct'.2.1
theorem exp_ne_one : S.exp ≠ S.one := S.distinct'.2.2.1
theorem exp_ne_neutral : S.exp ≠ S.neutral := S.distinct'.2.2.2.1
theorem mult_ne_inv : S.mult ≠ S.inv := S.distinct'.2.2.2.2.1
theorem mult_ne_one : S.mult ≠ S.one := S.distinct'.2.2.2.2.2.1
theorem mult_ne_neutral : S.mult ≠ S.neutral := S.distinct'.2.2.2.2.2.2.1
theorem inv_ne_one : S.inv ≠ S.one := S.distinct'.2.2.2.2.2.2.2.1
theorem inv_ne_neutral : S.inv ≠ S.neutral := S.distinct'.2.2.2.2.2.2.2.2.1
theorem one_ne_neutral : S.one ≠ S.neutral := S.distinct'.2.2.2.2.2.2.2.2.2

end Symbols

end Tamalean.Spec.Theories.DHGroup

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)
variable {TSig : GTermSignature}

/-! ## §1  The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_mult (a b : GTerm TSig) :
    top S S.mult [a, b] = gmul S.mult S.inv S.one a b := by
  simp [top]

@[simp] theorem top_exp (a b : GTerm TSig) :
    top S S.exp [a, b] = expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) a b := by
  simp [top, S.exp_ne_mult]

@[simp] theorem top_inv (a : GTerm TSig) : top S S.inv [a] = ginv S.mult S.inv S.one a := by
  simp [top]

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- Away from a binary `mult` or `exp` node and a unary `inv` node, `top` is
`GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h₁ : ¬ ((f = S.mult ∨ f = S.exp) ∧ args.length = 2)) (h₂ : ¬ (f = S.inv ∧ args.length = 1)) :
    top S f args = .func f args := by
  match args with
  | [] => rfl
  | [a] =>
      have hi : f ≠ S.inv := fun hf => h₂ ⟨hf, rfl⟩
      simp [top, hi]
  | [a, b] =>
      have hm : f ≠ S.mult := fun hf => h₁ ⟨Or.inl hf, rfl⟩
      have he : f ≠ S.exp := fun hf => h₁ ⟨Or.inr hf, rfl⟩
      simp [top, hm, he]
  | _ :: _ :: _ :: _ => rfl

end Shape

/-! ## §2  Canonical terms -/

mutual

/-- `t` is built entirely out of `top`-fixed applications. -/
def Canon (S : Symbols TSig) : GTerm TSig → Prop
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

/-- A signed bag of canonical group atoms. -/
@[no_expose] def CanonBag (X : SBag TSig) : Prop :=
  ∀ v, InBag v X → Canon S v ∧ IsGAtom S.mult S.inv S.one v

variable {S}

theorem CanonBag.atoms {X : SBag TSig} (h : CanonBag S X) :
    ∀ v, InBag v X → IsGAtom S.mult S.inv S.one v :=
  fun v hv => (h v hv).2

theorem CanonBag.left {X : SBag TSig} (h : CanonBag S X) :
    ∀ v ∈ X.1, Canon S v ∧ IsGAtom S.mult S.inv S.one v :=
  fun v hv => h v (Or.inl hv)

theorem CanonBag.right {X : SBag TSig} (h : CanonBag S X) :
    ∀ v ∈ X.2, Canon S v ∧ IsGAtom S.mult S.inv S.one v :=
  fun v hv => h v (Or.inr hv)

theorem CanonBag.nfPair {X : SBag TSig} (h : CanonBag S X) : CanonBag S (nfPair X) :=
  fun v hv => h v (mem_nfPair hv)

theorem CanonBag.gadd {X Y : SBag TSig} (hX : CanonBag S X) (hY : CanonBag S Y) :
    CanonBag S (gadd X Y) := by
  intro v hv
  rcases inBag_gadd hv with h | h
  · exact hX v h
  · exact hY v h

theorem CanonBag.swap {X : SBag TSig} (hX : CanonBag S X) : CanonBag S X.swap :=
  fun v hv => hX v (Or.symm hv)

variable (S)

/-- **The comb criterion**: the comb of a sorted list of canonical group atoms is
canonical. -/
theorem canon_encode : ∀ {P : List (GTerm TSig)}, Sorted P →
    (∀ v ∈ P, Canon S v ∧ IsGAtom S.mult S.inv S.one v) → Canon S (encode S.mult S.one P)
  | [], _, _ => canon_one S
  | c :: cs, hs, hl => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon S v ∧ IsGAtom S.mult S.inv S.one v) →
          Canon S (Spine.rebuild S.mult c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hsub : (c :: m).Sublist (c :: (m ++ [a])) :=
              (List.sublist_append_left m [a]).cons_cons c
            have hm' : ∀ v ∈ c :: m, Canon S v ∧ IsGAtom S.mult S.inv S.one v :=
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
              calc gmul S.mult S.inv S.one (Spine.rebuild S.mult c m) a
                  = gNF S.mult S.inv S.one ((c :: m) ++ [a], []) := by
                    rw [gmul, show Spine.rebuild S.mult c m =
                        genc S.mult S.inv S.one (c :: m) [] from rfl,
                      gflat_genc (fun v hv => (hm' v hv).2) (by simp), gflat_atom hca.2]
                    simp [DHGroup.gadd]
                _ = genc S.mult S.inv S.one ((c :: m) ++ [a]) [] :=
                    gNF_of_reduced (reduced_of_sorted_nil (by rw [List.cons_append]; exact hs))
                _ = GTerm.func S.mult [Spine.rebuild S.mult c m, a] := by
                    rw [genc_def, gList_nil]
                    exact encode_append_one (by simp) a
      exact key cs hs hl

/-- The inverse element `inv(comb Q)` of a nonempty sorted list of canonical atoms is
canonical, and its signed bag is `([], Q)`. -/
theorem canon_invComb {q : GTerm TSig} {qs : List (GTerm TSig)} (hs : Sorted (q :: qs))
    (hl : ∀ v ∈ q :: qs, Canon S v ∧ IsGAtom S.mult S.inv S.one v) :
    Canon S (.func S.inv [encode S.mult S.one (q :: qs)]) ∧
      gflat S.mult S.inv S.one (.func S.inv [encode S.mult S.one (q :: qs)]) = ([], q :: qs) := by
  have hg : gflat S.mult S.inv S.one (.func S.inv [encode S.mult S.one (q :: qs)]) =
      ([], q :: qs) := by
    rw [gflat_inv, gflat_encode_atoms (fun v hv => (hl v hv).2)]; rfl
  refine ⟨?_, hg⟩
  rw [canon_func]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact canon_encode S hs hl
  · rw [top_inv, ginv, gflat_encode_atoms (fun v hv => (hl v hv).2)]
    have hr : Reduced (([], q :: qs) : SBag TSig) :=
      { sorted₁ := sorted_nil, sorted₂ := hs, disjoint := fun _ => Or.inl rfl }
    show gNF S.mult S.inv S.one ([], q :: qs) = _
    rw [gNF_of_reduced hr]
    rfl

/-- **The Lankford criterion**: the Lankford normal form of a reduced bag of canonical
group atoms is canonical.  Induction along the numerator comb: every partial comb is
itself the normal form of a reduced bag, so `gmul` fixes each `mult` node. -/
theorem canon_genc {P Q : List (GTerm TSig)} (hr : Reduced (P, Q)) (hc : CanonBag S (P, Q)) :
    Canon S (genc S.mult S.inv S.one P Q) := by
  match Q, hr, hc with
  | [], hr, hc => exact canon_encode S hr.sorted₁ hc.left
  | q :: qs, hr, hc =>
      obtain ⟨hi, hgi⟩ := canon_invComb S hr.sorted₂ hc.right
      have key : ∀ P : List (GTerm TSig), Reduced (P, q :: qs) → CanonBag S (P, q :: qs) →
          Canon S (genc S.mult S.inv S.one P (q :: qs)) := by
        intro P
        induction P using Spine.snocRec with
        | nil => intro _ _; exact hi
        | snoc m a ih =>
            intro hr hc
            have hs := (sorted_append_one (l := m) (a := a)).mp hr.sorted₁
            have hr' : Reduced ((m, q :: qs) : SBag TSig) :=
              { sorted₁ := hs.1, sorted₂ := hr.sorted₂,
                disjoint := fun x => by
                  have := hr.disjoint x
                  simp only [List.count_append] at this
                  simp only
                  omega }
            have hc' : CanonBag S ((m, q :: qs) : SBag TSig) := by
              intro v hv
              rcases hv with hv | hv
              · exact hc v (Or.inl (List.mem_append_left _ hv))
              · exact hc v (Or.inr hv)
            have hca : Canon S a ∧ IsGAtom S.mult S.inv S.one a := hc a (Or.inl (by simp))
            have hPat : ∀ v ∈ m ++ [a], IsGAtom S.mult S.inv S.one v :=
              fun v hv => (hc v (Or.inl hv)).2
            have hQat : ∀ v ∈ q :: qs, IsGAtom S.mult S.inv S.one v :=
              fun v hv => (hc v (Or.inr hv)).2
            -- the product of the numerator bag `(m ++ [a], Q)` is this very normal form
            have hprod : gNF S.mult S.inv S.one (m ++ [a], q :: qs) =
                genc S.mult S.inv S.one (m ++ [a]) (q :: qs) := gNF_of_reduced hr
            rw [genc_def, gList_cons]
            by_cases hle : TermOrder.le (.func S.inv [encode S.mult S.one (q :: qs)]) a = true
            · -- the inverse element sorts before `a`: the last node multiplies by `a`
              rw [sortedInsert_append_of_le hle, encode_append_one (sortedInsert_ne_nil _ _),
                canon_func]
              have hIH := ih hr' hc'
              rw [genc_def, gList_cons] at hIH
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with h' | h'
                · rw [h']; exact hIH
                · rw [List.mem_singleton.mp h']; exact hca.1
              · rw [top_mult, ← gList_cons, ← genc_def, gmul,
                  gflat_genc (fun v hv => hPat v (List.mem_append_left _ hv)) hQat,
                  gflat_atom hca.2]
                have hadd : DHGroup.gadd ((m, q :: qs) : SBag TSig) ([a], []) =
                    (m ++ [a], q :: qs) := by simp [DHGroup.gadd]
                rw [hadd, hprod, genc_def, gList_cons, sortedInsert_append_of_le hle,
                  encode_append_one (sortedInsert_ne_nil _ _)]
                rfl
            · -- the inverse element sorts last: the last node multiplies by it
              have hgt : ∀ y ∈ m ++ [a],
                  TermOrder.le (.func S.inv [encode S.mult S.one (q :: qs)]) y = false := by
                intro y hy
                by_contra hy'
                have hy'' : TermOrder.le (.func S.inv [encode S.mult S.one (q :: qs)]) y = true := by
                  simpa using hy'
                have hya : TermOrder.le y a = true := by
                  rcases List.mem_append.mp hy with h' | h'
                  · exact hs.2 y h'
                  · rw [List.mem_singleton.mp h']; exact TermOrder.le_refl a
                exact hle (TermOrder.le_trans hy'' hya)
              rw [sortedInsert_of_forall_not_le hgt, encode_append_one (by simp), canon_func]
              have hN : Canon S (encode S.mult S.one (m ++ [a])) :=
                canon_encode S hr.sorted₁ (fun v hv => hc v (Or.inl hv))
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with h' | h'
                · rw [h']; exact hN
                · rw [List.mem_singleton.mp h']; exact hi
              · rw [top_mult, gmul, gflat_encode_atoms hPat, hgi]
                have hadd : DHGroup.gadd ((m ++ [a], []) : SBag TSig) ([], q :: qs) =
                    (m ++ [a], q :: qs) := by simp [DHGroup.gadd]
                rw [hadd, hprod, genc_def, gList_cons, sortedInsert_of_forall_not_le hgt,
                  encode_append_one (by simp)]
      exact key P hr hc

/-- The normal form of a bag of canonical atoms is canonical. -/
theorem canon_gNF {X : SBag TSig} (hX : CanonBag S X) : Canon S (gNF S.mult S.inv S.one X) := by
  rw [gNF_def]
  exact canon_genc S (reduced_nfPair X) hX.nfPair

/-- **The group invariant**: a canonical term's signed bag holds canonical group atoms,
is reduced, and encodes the term. -/
theorem canon_gflat : ∀ t : GTerm TSig, Canon S t →
    CanonBag S (gflat S.mult S.inv S.one t) ∧ Reduced (gflat S.mult S.inv S.one t) ∧
      genc S.mult S.inv S.one (gflat S.mult S.inv S.one t).1
        (gflat S.mult S.inv S.one t).2 = t := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro h
      have hargs := ((canon_func S _ _).mp h).1
      have hfix : gmul S.mult S.inv S.one a b = .func S.mult [a, b] := by
        rw [← top_mult S a b]; exact ((canon_func S _ _).mp h).2
      have ha := iha (hargs a (by simp))
      have hb := ihb (hargs b (by simp))
      have e : gflat S.mult S.inv S.one (.func S.mult [a, b]) =
          nfPair (DHGroup.gadd (gflat S.mult S.inv S.one a) (gflat S.mult S.inv S.one b)) := by
        conv_lhs => rw [← hfix]
        exact gflat_gNF (atoms_gadd_gflat a b)
      rw [e]
      exact ⟨(ha.1.gadd hb.1).nfPair, reduced_nfPair _, hfix⟩
  | neg a iha =>
      intro h
      have hargs := ((canon_func S _ _).mp h).1
      have hfix : ginv S.mult S.inv S.one a = .func S.inv [a] := by
        rw [← top_inv S a]; exact ((canon_func S _ _).mp h).2
      have ha := iha (hargs a (by simp))
      have e : gflat S.mult S.inv S.one (.func S.inv [a]) =
          nfPair (gflat S.mult S.inv S.one a).swap := by
        conv_lhs => rw [← hfix]
        exact gflat_gNF (atoms_swap_gflat a)
      rw [e]
      exact ⟨ha.1.swap.nfPair, reduced_nfPair _, hfix⟩
  | unit =>
      intro _
      rw [gflat_one]
      exact ⟨fun v hv => by simp [InBag] at hv,
        { sorted₁ := sorted_nil, sorted₂ := sorted_nil, disjoint := fun _ => Or.inl rfl }, rfl⟩
  | atom t ht =>
      intro h
      rw [gflat_atom ht]
      refine ⟨?_, ?_, rfl⟩
      · intro v hv
        rcases hv with hv | hv
        · rw [List.mem_singleton.mp hv]; exact ⟨h, ht⟩
        · simp at hv
      · exact { sorted₁ := by simp [Sorted], sorted₂ := sorted_nil,
                disjoint := fun _ => Or.inr rfl }

/-- A canonical term is the normal form of its own signed bag. -/
theorem gNF_gflat_of_canon {t : GTerm TSig} (h : Canon S t) :
    gNF S.mult S.inv S.one (gflat S.mult S.inv S.one t) = t := by
  rw [gNF_of_reduced (canon_gflat S t h).2.1]
  exact (canon_gflat S t h).2.2

/-- **Canonical extensionality**: two canonical terms with the same integer coefficient
for every atom are equal. -/
theorem canon_ext_coef {s t : GTerm TSig} (hs : Canon S s) (ht : Canon S t)
    (h : ∀ x, coef S.mult S.inv S.one x s = coef S.mult S.inv S.one x t) : s = t := by
  obtain ⟨_, hrs, hes⟩ := canon_gflat S s hs
  obtain ⟨_, hrt, het⟩ := canon_gflat S t ht
  rw [← hes, ← het, hrs.ext hrt h]

/-- Products of canonical terms are canonical. -/
theorem canon_gmul {a b : GTerm TSig} (ha : Canon S a) (hb : Canon S b) :
    Canon S (gmul S.mult S.inv S.one a b) :=
  canon_gNF S ((canon_gflat S a ha).1.gadd (canon_gflat S b hb).1)

/-- Inverses of canonical terms are canonical. -/
theorem canon_ginv {a : GTerm TSig} (ha : Canon S a) : Canon S (ginv S.mult S.inv S.one a) :=
  canon_gNF S (canon_gflat S a ha).1.swap

/-- `one` is a two-sided unit of `gmul` on canonical terms. -/
theorem gmul_one_left_of_canon {a : GTerm TSig} (ha : Canon S a) :
    gmul S.mult S.inv S.one (.func S.one []) a = a := by
  rw [gmul_one_left, gNF_gflat_of_canon S ha]

theorem gmul_one_right_of_canon {a : GTerm TSig} (ha : Canon S a) :
    gmul S.mult S.inv S.one a (.func S.one []) = a := by
  rw [gmul_one_right, gNF_gflat_of_canon S ha]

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
      · have h1 := sizeOf_lt_of_mem (f := S.exp) (a := b') (args := [b', e']) (by simp)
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
    Canon S (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e) := by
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
      exact (canon_exp S).mpr ⟨hb', canon_gmul S he' he, hm, hb'n, hb'a⟩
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
        · rw [top_mult]; exact canon_gmul S ha hb
        · rw [top_exp]; exact canon_expTop S ha hb
  · by_cases h' : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h'
      match args, hl, hc with
      | [a], _, hc => rw [top_inv]; exact canon_ginv S (hc a (by simp))
    · rw [top_id S f args h h', canon_func]
      exact ⟨hc, top_id S f args h h'⟩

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

end Canonical

/-! ## §3  `NormalizerCert.equations_agree` -/

section Agree

variable (S : Symbols TSig)

private theorem acSpec₁_equations (f : TSig.FunSym) :
    Theories.AC.equations f =
      Spine.swapEq f ++
        [((GTermPattern.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
          (GTermPattern.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := rfl

/-- **The tower rule on normal forms**, the group instance of the monoid's generic
`expTop_tower`: the product is associative on all terms and has `one` as a two-sided
unit on canonical ones. -/
theorem expTop_tower_canon {X Y Z : GTerm TSig} (hX : Canon S X) (hY : Canon S Y)
    (hZ : Canon S Z) :
    expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one)
        (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) X Y) Z =
      expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) X
        (gmul S.mult S.inv S.one Y Z) := by
  refine DHMonoid.expTop_tower (Canon S) (fun a ha => gmul_one_left_of_canon S ha)
    (fun a ha => gmul_one_right_of_canon S ha) (fun a b c _ _ _ => gmul_assoc a b c) hY hZ ?_
  intro X' E' hXe
  subst hXe
  obtain ⟨_, hE, hE1, hX'n, hX'a⟩ := (canon_exp S).mp hX
  exact ⟨hE, hE1, hX'n, hX'a⟩

/-- **`NormalizerCert.equations_agree`**: every one of the fifteen equations. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ EquationalTheory.equations S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hc : ∀ i, Canon S (norm (top S) (tv i)) := fun i => canon_norm S _
  change (lhs, rhs) ∈ Tamalean.Spec.Theories.AC.equations S.mult ++ eqsWithoutAC S at hmem
  rw [acSpec₁_equations, eqsWithoutAC] at hmem
  simp only [Spine.swapEq, List.cons_append, List.nil_append, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hgrp
  · -- the AC reordering equation `mult(mult(x, y), z) = mult(mult(x, z), y)`
    refine canon_ext_coef S (canon_norm S _) (canon_norm S _) (fun x => ?_)
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_mult, coef_gmul]
    omega
  · -- commutativity
    refine canon_ext_coef S (canon_norm S _) (canon_norm S _) (fun x => ?_)
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_mult, coef_gmul]
    omega
  · -- 1. `exp(x, one) = x`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_exp, top_nil]
    exact expTop_one _
  · -- 2. `exp(DH-neutral, x) = DH-neutral`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_exp, top_nil]
    by_cases h : norm (top S) (tv ⟨0⟩) = .func S.one []
    · rw [h, expTop_one]
    · exact expTop_neutral h
  · -- 3. `exp(exp(x, y), z) = exp(x, mult(y, z))`
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_exp, top_mult]
    exact expTop_tower_canon S (hc _) (hc _) (hc _)
  · -- 4.–13. the ten group rules: both sides canonical, with equal coefficients
    rcases hgrp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · refine canon_ext_coef S (canon_norm S _) (canon_norm S _) (fun x => ?_)
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
        List.map_nil, norm_func, top_mult, top_inv, top_nil, coef_gmul, coef_ginv, coef_one]
      omega

end Agree

/-! ## §4  `NormalizerCert.stays_equal` -/

section Steps

variable (S : Symbols TSig)

private theorem eq_rule {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ eqsWithoutAC S)
    (tv : TermValuation TSig) :
    EquationalEq (EquationalTheory.equations S) (lhs.eval tv) (rhs.eval tv) :=
  .equation (List.mem_append_right _ h) tv

/-- The DH group theory contains AC for `mult`, the unit law, and the four group laws
the group layer uses (rules 8, 4, 13, 5). -/
theorem hasGroup : HasGroup (EquationalTheory.equations S) S.mult S.inv S.one where
  acu := { ac := List.subset_append_left _ _,
           unit := List.mem_append_right _ (by simp [eqsWithoutAC, ACU.unitEq]) }
  inv_right x := by
    simpa using eq_rule S
      (lhs := .func S.mult [.metaVar ⟨0⟩, .func S.inv [.metaVar ⟨0⟩]])
      (rhs := .func S.one []) (by simp [eqsWithoutAC]) (fun _ => x)
  inv_inv x := by
    simpa using eq_rule S (lhs := .func S.inv [.func S.inv [.metaVar ⟨0⟩]])
      (rhs := .metaVar ⟨0⟩) (by simp [eqsWithoutAC]) (fun _ => x)
  inv_mult x y := by
    simpa using eq_rule S
      (lhs := .func S.mult [.func S.inv [.metaVar ⟨0⟩], .func S.inv [.metaVar ⟨1⟩]])
      (rhs := .func S.inv [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]) (by simp [eqsWithoutAC])
      (fun id => if id.val = 0 then x else y)
  inv_one := by
    simpa using eq_rule S (lhs := .func S.inv [.func S.one []]) (rhs := .func S.one [])
      (by simp [eqsWithoutAC]) (fun _ => .func S.one [])

theorem eq_exp_one (x : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [x, .func S.one []]) x := by
  simpa using eq_rule S (lhs := .func S.exp [.metaVar ⟨0⟩, .func S.one []])
    (rhs := .metaVar ⟨0⟩) (by simp [eqsWithoutAC]) (fun _ => x)

theorem eq_exp_neutral (x : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [.func S.neutral [], x])
      (.func S.neutral []) := by
  simpa using eq_rule S (lhs := .func S.exp [.func S.neutral [], .metaVar ⟨0⟩])
    (rhs := .func S.neutral []) (by simp [eqsWithoutAC]) (fun _ => x)

theorem eq_exp_exp (x y z : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.exp [.func S.exp [x, y], z])
      (.func S.exp [x, .func S.mult [y, z]]) := by
  simpa using eq_rule S
    (lhs := .func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (rhs := .func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (by simp [eqsWithoutAC]) (fun id => if id.val = 0 then x else if id.val = 1 then y else z)

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal : ∀ f args, EquationalEq (EquationalTheory.equations S) (.func f args)
    (top S f args) := by
  intro f args
  by_cases h : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl
        · rw [top_mult]; exact eq_gmul (hasGroup S) a b
        · rw [top_exp]
          exact DHMonoid.expTop_stays_equal (eq_exp_one S) (eq_exp_neutral S) (eq_exp_exp S)
            (eq_gmul (hasGroup S)) a b
  · by_cases h' : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h'
      match args, hl with
      | [a], _ => rw [top_inv]; exact eq_ginv (hasGroup S) a
    · rw [top_id S f args h h']; exact .refl _

end Steps

/-! ## §5  The obligation, discharged -/

section Cert

variable (S : Symbols TSig)

/-- **`top` is a certified normalizing constructor for the DH group**: sound *and*
faithful to AC and all thirteen rules, from the distinctness of the five symbols
alone. -/
theorem top_cert : NormalizerCert (EquationalTheory.equations S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal S

theorem dhgNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (dhgNorm S) :=
  isNormalizingFor (top_cert S)

theorem dhgNorm_idempotent (t : GTerm TSig) : dhgNorm S (dhgNorm S t) = dhgNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

end Cert

/-! ## §6  The `RTheory` obligations -/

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
        · rw [top_mult, gmul] at h
          have hm := gNF_eq_fresh h
          rcases List.mem_append.mp hm with h' | h'
          · exact ⟨a, by simp, (gflat_atoms a _ (Or.inl h')).2⟩
          · exact ⟨b, by simp, (gflat_atoms b _ (Or.inl h')).2⟩
        · rw [top_exp] at h
          exact ⟨a, by simp, DHMonoid.expTop_fresh h⟩
  · by_cases hf' : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := hf'
      match args, hl with
      | [a], _ =>
          rw [top_inv, ginv] at h
          exact ⟨a, by simp, (gflat_atoms a _ (Or.inr (gNF_eq_fresh h))).2⟩
    · rw [top_id S f args hf hf'] at h; cases h

/-- **The weak freshness law.**  (The strong one fails: `exp(~n, one)` normalizes to
`~n`, and so does `mult(~n, mult(~m, inv(~m)))`.) -/
theorem top_fresh_occurs : NormFreshOccurs (norm (top S)) := by
  intro f args n h
  rw [norm_func] at h
  obtain ⟨a', ha', hsub⟩ := top_fresh S h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  exact ⟨a, ha, hsub⟩

/-- DH-group-canonical terms are AC-canonical for `mult`: a canonical term is the comb
of the sorted list `gList` of its `mult`-atoms. -/
theorem canon_ac (t : GTerm TSig) (h : Canon S t) : AC.Canon (AC.acSpec₁ S.mult) t := by
  refine (ACU.canon_ac (op := S.mult) (u := S.one) (C := Canon S)
    (fun f args hc => ((canon_func S f args).mp hc).1) ?_ ?_ t h).1
  · intro t ht
    obtain ⟨hcb, hr, he⟩ := canon_gflat S t ht
    rw [← he, xflat_genc (fun v hv => (hcb.left v hv).2)]
    exact gList_sorted hr.sorted₁ _
  · intro t ht
    obtain ⟨hcb, _, he⟩ := canon_gflat S t ht
    rw [← he, xflat_genc (fun v hv => (hcb.left v hv).2)]
    rfl

/-- **Only AC reaches the solver**: DH group normal forms are AC-normal. -/
theorem top_acNormal (t : GTerm TSig) :
    norm (AC.acTop (AC.acSpec₁ S.mult)) (norm (top S) t) = norm (top S) t :=
  AC.canon_norm_eq _ _ (canon_ac S _ (canon_norm S t))

/-- `top_acNormal`, in the AC engine's vocabulary. -/
theorem dhgNorm_ac (t : GTerm TSig) :
    AC.acNorm (AC.acSpec₁ S.mult) (dhgNorm S t) = dhgNorm S t :=
  top_acNormal S t

private theorem top_id_of_ne {f : TSig.FunSym} (he : f ≠ S.exp) (hm : f ≠ S.mult)
    (hi : f ≠ S.inv) (args : List (GTerm TSig)) : top S f args = .func f args :=
  top_id S f args (fun h => h.1.elim hm he) (fun h => hi h.1)

/-- The DH group's clash gates are sound. -/
theorem gatedShape : GTermPattern.GatedShape (norm (top S)) (opaqueGate S) (shapeGate S) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    have hf' : f ≠ S.exp ∧ f ≠ S.mult ∧ f ≠ S.inv := by
      simp only [shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not] at hf
      exact ⟨hf.1.1, hf.1.2, hf.2⟩
    rw [norm_func, top_id_of_ne S hf'.1 hf'.2.1 hf'.2.2]
    simp [Spine.topShape]
  argwise f hf args := by
    have hf' : f ≠ S.exp ∧ f ≠ S.mult ∧ f ≠ S.inv := by
      simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not] at hf
      exact ⟨hf.1.1.1.1, hf.1.1.1.2, hf.1.1.2⟩
    rw [norm_func, top_id_of_ne S hf'.1 hf'.2.1 hf'.2.2]
  opaque_shape f hf := by
    simp only [opaqueGate, shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hf ⊢
    exact ⟨⟨hf.1.1.1.1, hf.1.1.1.2⟩, hf.1.1.2⟩

/-- `norm (top S)` at a binary `exp` node of two normal forms is the exponent layer. -/
private theorem norm_exp_of_normal {b e : GTerm TSig} (hb : norm (top S) b = b)
    (he : norm (top S) e = e) :
    norm (top S) (.func S.exp [b, e]) =
      expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e := by
  rw [norm_func]; simp [hb, he]

/-! ### The variants of exponentiation -/

section Variants

/-- The pattern `?i` of a variant. -/
abbrev mv (i : Nat) : GTermPattern TSig := .metaVar ⟨i⟩

/-- The exponent is `one`: `exp(?0, one)` is `?0`. -/
def variantUnitExponent : Variant TSig :=
  { args := [mv 0, .func S.one []], result := mv 0 }

/-- The base is `DH-neutral`, and so is the result. -/
def variantNeutralBase : Variant TSig :=
  { args := [.func S.neutral [], mv 1], result := .func S.neutral [] }

/-- The base is the irreducible `exp(?0, ?1)`, and `?1·?2` is `one`: the tower collapses to
`?0`. -/
def variantCollapse : Variant TSig :=
  { args := [.func S.exp [mv 0, mv 1], mv 2]
    eqs := [(.func S.mult [mv 1, mv 2], .func S.one [])]
    normal := [.func S.exp [mv 0, mv 1]]
    result := mv 0 }

/-- The base is the irreducible `exp(?0, ?1)`, and with `?3 = ?1·?2` the result is the
irreducible `exp(?0, ?3)`. -/
def variantTower : Variant TSig :=
  { args := [.func S.exp [mv 0, mv 1], mv 2]
    eqs := [(mv 3, .func S.mult [mv 1, mv 2])]
    normal := [.func S.exp [mv 0, mv 1], .func S.exp [mv 0, mv 3]]
    result := .func S.exp [mv 0, mv 3] }

/-- `exp(?0, ?1)` is irreducible. -/
def variantIrreducible : Variant TSig :=
  { args := [mv 0, mv 1]
    normal := [.func S.exp [mv 0, mv 1]]
    result := .func S.exp [mv 0, mv 1] }

/-- **The variants of exponentiation**: Tamarin's variants of `exp` with its normal-form
condition N1, in five cases (the exponent is `one`; the base is `DH-neutral`; the base is an
irreducible exponentiation and the tower collapses, or does not; `exp(b, e)` is irreducible).
Their law is the exponent layer read case by case (`top_expVariants`). -/
def expVariants : SymbolVariants TSig where
  sym := S.exp
  arity := 2
  cases := [variantUnitExponent S, variantNeutralBase S, variantCollapse S, variantTower S,
    variantIrreducible S]

/-- **The law of the variants of exponentiation**, in every closed set of normal forms: the five
cases of the exponent layer at two normal forms (`canon_expTop`), with the values of the
metavariables subterms of the arguments or the normal form of a product of two of them. -/
theorem top_expVariants :
    (expVariants S).CoverIn (norm (top S)) (fun f => !opaqueGate S f) := by
  intro P hP args hl hargs
  match args, hl with
  | [b, e], _ =>
  have hPb := hargs b (by simp)
  have hPe := hargs e (by simp)
  have hb := hP.normal b hPb
  have he := hP.normal e hPe
  have hcb : Canon S b := hb ▸ canon_norm S b
  have hce : Canon S e := he ▸ canon_norm S e
  have hexp := norm_exp_of_normal S hb he
  by_cases he1 : e = .func S.one []
  · -- the exponent is `one`
    subst he1
    refine ⟨variantUnitExponent S, by simp [expVariants], fun _ => b, fun _ _ => hPb, ?_⟩
    refine ⟨by simp [variantUnitExponent, hb, he], by simp [variantUnitExponent],
      by simp [variantUnitExponent], ?_⟩
    simp only [expVariants, variantUnitExponent, mv, GTermPattern.eval_metaVar]
    rw [hexp, expTop_one, hb]
  by_cases hbn : b = .func S.neutral []
  · -- the base is `DH-neutral`
    subst hbn
    refine ⟨variantNeutralBase S, by simp [expVariants], fun _ => e, fun _ _ => hPe, ?_⟩
    refine ⟨by simp [variantNeutralBase, hb, he], by simp [variantNeutralBase],
      by simp [variantNeutralBase], ?_⟩
    simp only [expVariants, variantNeutralBase, GTermPattern.eval_func, List.map_nil]
    rw [hexp, expTop_neutral he1, hb]
  by_cases hba : Spine.IsApp S.exp b
  · -- the base is an exponentiation
    obtain ⟨b', e', rfl⟩ := hba
    obtain ⟨hb', he', _, hb'n, hb'a⟩ := (canon_exp S).mp hcb
    have hnb' := canon_norm_eq S b' hb'
    have hPb' : P b' := hP.sub _ _ hPb (.func (by simp) (.refl _))
    have hPe' : P e' := hP.sub _ _ hPb (.func (by simp) (.refl _))
    have hmul : norm (top S) (.func S.mult [e', e]) = gmul S.mult S.inv S.one e' e := by
      rw [norm_func]; simp [canon_norm_eq S e' he', he]
    have hcm := canon_gmul S he' hce
    by_cases hm : gmul S.mult S.inv S.one e' e = .func S.one []
    · -- the tower collapses
      refine ⟨variantCollapse S, by simp [expVariants], fun m => [b', e', e].getD m.val b',
        fun m _ => ?_, ?_⟩
      · rcases m with ⟨_ | _ | _ | i⟩ <;> simp [hPb', hPe', hPe]
      refine ⟨by simp [variantCollapse, hb, he], ?_, by simp [variantCollapse, hb], ?_⟩
      · simp only [variantCollapse, List.mem_singleton, forall_eq, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hmul, hm, canon_norm_eq S _ (canon_one S)]
      · simp only [expVariants, variantCollapse, mv, GTermPattern.eval_metaVar,
          List.getD_cons_zero]
        rw [hexp, expTop_exp he1]
        simp only [hm, ↓reduceIte, hnb']
    · -- the tower is the irreducible `exp(b', e'·e)`
      have hPF : P (gmul S.mult S.inv S.one e' e) :=
        hmul ▸ hP.app S.mult [e', e] (by simp [opaqueGate]) (by simp [hPe', hPe])
      refine ⟨variantTower S, by simp [expVariants],
        fun m => [b', e', e, gmul S.mult S.inv S.one e' e].getD m.val b', fun m _ => ?_, ?_⟩
      · rcases m with ⟨_ | _ | _ | _ | i⟩ <;> simp [hPb', hPe', hPe, hPF]
      refine ⟨by simp [variantTower, hb, he], ?_, ?_, ?_⟩
      · simp only [variantTower, List.mem_singleton, forall_eq, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hmul, canon_norm_eq S _ hcm]
      · simp only [variantTower, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨hb, canon_norm_eq S _ ((canon_exp S).mpr ⟨hb', hcm, hm, hb'n, hb'a⟩)⟩
      · simp only [expVariants, variantTower, mv, GTermPattern.eval_func,
          GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        rw [hexp, expTop_exp he1]
        simp only [hm, ↓reduceIte]
        rw [canon_norm_eq S _ ((canon_exp S).mpr ⟨hb', hcm, hm, hb'n, hb'a⟩)]
  · -- `exp(b, e)` is irreducible
    have hirr : norm (top S) (.func S.exp [b, e]) = .func S.exp [b, e] := by
      rw [hexp, expTop_other he1 hbn hba]
    refine ⟨variantIrreducible S, by simp [expVariants], fun m => [b, e].getD m.val b,
      fun m _ => ?_, ?_⟩
    · rcases m with ⟨_ | _ | i⟩ <;> simp [hPb, hPe]
    refine ⟨by simp [variantIrreducible, hb, he], by simp [variantIrreducible], ?_, ?_⟩
    · simp only [variantIrreducible, List.mem_singleton, forall_eq, mv, GTermPattern.eval_func,
        GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact hirr
    · simp only [expVariants, variantIrreducible, mv, GTermPattern.eval_func,
        GTermPattern.eval_metaVar, List.map_cons, List.map_nil]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- The normal forms of the DH group are closed under subterms and normalized applications. -/
theorem normalClosed (inTh : TSig.FunSym → Bool) :
    NormalClosed (norm (top S)) inTh (fun t => norm (top S) t = t) where
  normal _ h := h
  sub t u ht hu := canon_norm_eq S u (canon_of_subterm S hu (ht ▸ canon_norm S t))
  app _ _ _ _ := canon_norm_eq S _ (canon_norm S _)

/-- A term is no argument's argument of an application. -/
private theorem ne_func_left_left (f g : TSig.FunSym) (a b c : GTerm TSig) :
    a ≠ .func f [.func g [a, b], c] := by
  intro h
  have := congrArg sizeOf h
  simp only [GTerm.func.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at this
  omega

/-- **The rewriting law of the variants of exponentiation**: an exponentiation whose exponent is
`one`, whose base is `DH-neutral`, or whose base is an exponentiation is rewritten, to its base,
to `DH-neutral`, or down the tower (`expTop_one`, `expTop_neutral`, `expTop_exp`), and none of
them is the application.  The last case reads that the base is an exponentiation in normal form,
the normal-form condition on the base pattern `exp(?0, ?1)`. -/
theorem expVariants_rewrites : (expVariants S).Rewrites (norm (top S)) := by
  have hidem : ∀ t, norm (top S) (norm (top S) t) = norm (top S) t :=
    fun t => canon_norm_eq S _ (canon_norm S t)
  have hnil : ∀ f, norm (top S) (.func f []) = .func f [] := fun f => by rw [norm_func]; rfl
  -- the base is an exponentiation in normal form: down the tower
  have htower : ∀ c : Variant TSig, c.args = [.func S.exp [mv 0, mv 1], mv 2] →
      .func S.exp [mv 0, mv 1] ∈ c.normal → ∀ σ : TermValuation TSig,
      (∀ p ∈ c.args, p ∈ c.normal → Variant.RootNormal (norm (top S)) σ p) →
      norm (top S) (.func S.exp (c.args.map fun p => norm (top S) (p.eval σ))) ≠
        .func S.exp (c.args.map fun p => norm (top S) (p.eval σ)) := by
    intro c hargs hn σ hroot
    have hr := hroot _ (by simp [hargs]) hn
    simp only [Variant.RootNormal, mv, GTermPattern.eval_func, GTermPattern.eval_metaVar,
      List.map_cons, List.map_nil] at hr
    simp only [hargs, mv, List.map_cons, List.map_nil, GTermPattern.eval_metaVar,
      GTermPattern.eval_func, hr]
    generalize norm (top S) (σ ⟨0⟩) = b' at hr ⊢
    generalize norm (top S) (σ ⟨1⟩) = e' at hr ⊢
    have hB : norm (top S) (.func S.exp [b', e']) = .func S.exp [b', e'] := by
      rw [← hr, hidem]
    rw [norm_exp_of_normal S hB (hidem _)]
    by_cases he : norm (top S) (σ ⟨2⟩) = .func S.one []
    · rw [he, expTop_one]
      exact ne_func_left _ _ _
    · rw [expTop_exp he]
      split
      · exact ne_func_left_left _ _ _ _ _
      · intro h
        simp only [GTerm.func.injEq, List.cons.injEq, true_and] at h
        exact ne_func_left _ _ _ h.1
  intro c hc hk σ hroot
  simp only [expVariants, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · -- the exponent is `one`: the base
    simp only [expVariants, variantUnitExponent, mv, List.map_cons, List.map_nil,
      GTermPattern.eval_metaVar, GTermPattern.eval_func, hnil]
    rw [norm_exp_of_normal S (hidem _) (hnil _), expTop_one]
    exact ne_func_left _ _ _
  · -- the base is `DH-neutral`: `DH-neutral`
    simp only [expVariants, variantNeutralBase, mv, List.map_cons, List.map_nil,
      GTermPattern.eval_metaVar, GTermPattern.eval_func, hnil]
    rw [norm_exp_of_normal S (hnil _) (hidem _)]
    by_cases he : norm (top S) (σ ⟨1⟩) = .func S.one []
    · rw [he, expTop_one]
      exact fun h => by simp at h
    · rw [expTop_neutral he]
      exact fun h => by simp at h
  · -- the tower collapses
    exact htower _ rfl (by simp [variantCollapse]) σ hroot
  · -- the tower stays
    exact htower _ rfl (by simp [variantTower]) σ hroot
  · -- `exp(?0, ?1)` keeps the application
    simp [Variant.keepsApplication, variantIrreducible, expVariants] at hk

end Variants

/-! ### The group of exponents -/

/-- **The group of exponents**: `mult`, with `inv` and `one`. -/
def expGroup : SymbolGroup TSig := ⟨S.mult, some S.inv, S.one⟩

/-- `norm (top S)` at a product is the group's normal form of the normalized factors. -/
theorem norm_mult (a b : GTerm TSig) : norm (top S) (.func S.mult [a, b]) =
    gmul S.mult S.inv S.one (norm (top S) a) (norm (top S) b) := by
  rw [norm_func]
  exact top_mult S _ _

/-- …at an inverse, the group's inverse of the normalized argument… -/
theorem norm_inv (a : GTerm TSig) : norm (top S) (.func S.inv [a]) =
    ginv S.mult S.inv S.one (norm (top S) a) := by
  rw [norm_func]
  exact top_inv S _

/-- …and it fixes `one`. -/
theorem norm_one : norm (top S) (.func S.one []) = .func S.one [] := by
  rw [norm_func]
  rfl

/-- **The law of the group of exponents**: the normal forms of `a·a⁻¹` and `one`, of `(a·b⁻¹)·b`
and `a`, of `one·a` and `a`, of `a·b` and `b·a`, and of `(a·b)·c` and `a·(b·c)` agree, by their
coefficients (`canon_ext_coef`). -/
theorem expGroup_law : (expGroup S).Law (norm (top S)) := by
  have hm := norm_mult S
  have hi := norm_inv S
  have ho := norm_one S
  refine ⟨fun a => ?_, fun a b => ?_, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, SymbolGroup.unitT, expGroup, hm, hi, ho]
    exact canon_ext_coef S (canon_gmul S (canon_norm S a) (canon_ginv S (canon_norm S a)))
      (canon_one S) fun x => by simp only [coef_gmul, coef_ginv, coef_one]; omega
  · simp only [SymbolGroup.mulT, SymbolGroup.invT, expGroup, hm, hi]
    refine canon_ext_coef S (canon_gmul S (canon_gmul S (canon_norm S a)
      (canon_ginv S (canon_norm S b))) (canon_norm S b)) (canon_norm S a) fun x => ?_
    simp only [coef_gmul, coef_ginv]
    omega
  · simp only [SymbolGroup.mulT, SymbolGroup.unitT, expGroup, hm, ho]
    exact gmul_one_left_of_canon S (canon_norm S a)
  · simp only [SymbolGroup.mulT, expGroup, hm]
    exact canon_ext_coef S (canon_gmul S (canon_norm S a) (canon_norm S b))
      (canon_gmul S (canon_norm S b) (canon_norm S a)) fun x => by
        simp only [coef_gmul]; omega
  · simp only [SymbolGroup.mulT, expGroup, hm]
    exact canon_ext_coef S (canon_gmul S (canon_gmul S (canon_norm S a) (canon_norm S b))
      (canon_norm S c)) (canon_gmul S (canon_norm S a) (canon_gmul S (canon_norm S b)
      (canon_norm S c))) fun x => by
        simp only [coef_gmul]; omega

/-- **The degree law of the group of exponents**: a product's degree is the sum of its factors',
an inverse's the negation, `one`'s `0` (`degreeLaw_of_ops`). -/
theorem expGroup_degreeLaw : (expGroup S).DegreeLaw (norm (top S)) :=
  degreeLaw_of_ops (norm_mult S) (norm_inv S) (norm_one S)

/-- **The group of exponents is torsion-free**: the coefficients of `aⁿ⁺¹` are `n + 1` times
those of `a` (`coef_gmul`), so where they are all `0`, those of `a` are, and `a` is `one`
(`canon_ext_coef`). -/
theorem expGroup_torsionFree : (expGroup S).TorsionFree (norm (top S)) := by
  have hm : ∀ a b : GTerm TSig, norm (top S) (.func S.mult [a, b]) =
      gmul S.mult S.inv S.one (norm (top S) a) (norm (top S) b) := by
    intro a b
    rw [norm_func]
    exact top_mult S _ _
  have ho : norm (top S) (.func S.one []) = .func S.one [] := by
    rw [norm_func]
    rfl
  -- the coefficients of a power, and that it is canonical
  have hpow : ∀ (a : GTerm TSig) (n : Nat), Canon S (norm (top S) ((expGroup S).powT a n)) ∧
      ∀ x, coef S.mult S.inv S.one x (norm (top S) ((expGroup S).powT a n)) =
        n * coef S.mult S.inv S.one x (norm (top S) a) := by
    intro a n
    induction n with
    | zero =>
        simp only [SymbolGroup.powT, SymbolGroup.unitT, expGroup, ho]
        exact ⟨canon_one S, fun x => by simp [coef_one]⟩
    | succ n ih =>
        simp only [SymbolGroup.powT, SymbolGroup.mulT, expGroup, hm] at ih ⊢
        refine ⟨canon_gmul S (canon_norm S a) ih.1, fun x => ?_⟩
        rw [coef_gmul, ih.2 x]
        push_cast
        rw [Int.add_mul, Int.one_mul, Int.add_comm]
  intro n a h
  simp only [SymbolGroup.unitT, expGroup, ho] at h ⊢
  refine canon_ext_coef S (canon_norm S a) (canon_one S) fun x => ?_
  have := (hpow a (n + 1)).2 x
  simp only [expGroup] at this
  rw [h, coef_one] at this
  rw [coef_one]
  have hn : ((n + 1 : Nat) : Int) ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp this.symm).resolve_left hn

/-- **`exp` is a tower head**: over an atom `a`, `a^e` is `a` (where `e` is `one`) or `a^e`, and
`(a^w)^e` is `a^w`, `a` or `a^(w*e)`, whatever `w` and `e`: never a signature, a pair or another
name. -/
theorem top_towerTop : GTermPattern.TowerTop (top S) S.exp := by
  intro a ha w e
  simp only [top_exp, DHMonoid.expTop, GTermPattern.InTower]
  refine ⟨?_, ?_⟩
  · split
    · exact .inl rfl
    · split
      · rename_i h; subst h; cases ha
      · cases a with
        | func _ _ => cases ha
        | _ => exact .inr ⟨e, rfl⟩
  · by_cases he : e = .func S.one []
    · simp only [he, ↓reduceIte]; exact .inr ⟨w, rfl⟩
    · simp only [he, ↓reduceIte, GTerm.func.injEq, List.cons_ne_nil, and_false]
      split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩

/-- **The DH group as a rewrite theory modulo AC.**  It records the variants of exponentiation
(`RTheory.variants`, `expVariants`), with their covering and rewriting laws, and the group of
exponents (`RTheory.groups`, `expGroup`), with its law and its degree law, and its tower head
`exp` (`top_towerTop`). -/
def rtheory (S : Symbols TSig) : RTheory TSig where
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
  towerHead := towerGate S
  towerHead_sound f h := by
    obtain rfl : f = S.exp := by simpa [towerGate] using h
    exact ⟨by simp [opaqueGate], top_towerTop S⟩
  variants := [expVariants S]
  variants_sound _ h := by
    rw [List.mem_singleton] at h
    subst h
    exact ⟨SymbolVariants.CoverIn.cover (top_expVariants S) (normalClosed S _), top_expVariants S,
      by simp [SymbolVariants.inTheory, expVariants, variantUnitExponent, variantNeutralBase,
        variantCollapse, variantTower, variantIrreducible, Variant.patterns, mv, patInTheory,
        patInTheoryList, opaqueGate], expVariants_rewrites S⟩
  groups := [expGroup S]
  groups_sound _ h := by
    rw [List.mem_singleton] at h
    subst h
    exact ⟨expGroup_law S, expGroup_degreeLaw S,
      by simp [SymbolGroup.inTheory, expGroup, opaqueGate]⟩
  torsionFree := torsionFreeGate
  torsionFree_sound _ h _ := by
    rw [List.mem_singleton] at h
    subst h
    exact expGroup_torsionFree S

theorem rtheory_rNorm : (rtheory S).rNorm = dhgNorm S := rfl

theorem rtheory_equations : (rtheory S).equations = EquationalTheory.equations S := rfl

end RTheoryObligations

end Tamalean.Metatheory.Theories.DHGroup
