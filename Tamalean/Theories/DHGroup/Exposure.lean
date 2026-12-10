module

public import Tamalean.Theories.DHGroup.Atoms
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Proof.Invariants.TheoryExposureSound
import Tamalean.Theories.DHMonoid.NormalizeSpec

/-!
# Diffie–Hellman never brings an exponent to the base

The exposure analysis reads, per symbol and argument position, whether a fresh name below that
position can reach the attacker (`Exposure.OpenTable`).  The law it needs of a theory is per
position (`Exposure.TopPositionExposure`): where the theory's normalizer step at one of its symbols
exposes a name through the open positions, an argument at an open position of the symbol exposes
it.  This file proves it for Tamarin's Diffie–Hellman theory for every table that opens the base
of `exp`, both arguments of `mult` and the argument of `inv` (`GroupOpen`), whether it opens the
exponent of `exp` or not (`top_positionExposure`).  So the exponent may be closed
(`expOpen`): `'g'^~x` does not expose `~x`.

Why the exponent may be closed:

* `exp(b, e)` normalizes to `b` (`e = one`), to `DH-neutral`, to the base `b'` of `b = exp(b', e')`
  when the exponents cancel, or to an `exp` node over `b` or `b'` and an exponent.  The result's
  exponent sits at the closed position again, and its base is `b` or the base of `b`.  No
  equation moves an exponent to a base: `(g^a)^b = g^(a*b)`.
* `mult` and `inv` must stay open: `inv(inv(~x)) = ~x` and `~x * y * inv(y) = ~x` make an argument
  the result.  Their normal forms are combs over the elements of the arguments' signed bags
  (`atoms_genc`'s shape), and an element of a bag is reached in its argument through `mult` and
  `inv` only.

The layer-atom law (`top_layerAtomsClosed`) is the same argument with every position of the layer
open; this file reads it on exposure instead of on atoms, so that the exponent can be closed.
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted Tamalean.Core.Spine
open Tamalean.Core.Exposure
open Tamalean.Theories.Xor (encode)

variable {Sig : GProtocolSignature} (S : Symbols Sig.toGTermSignature)

/-- **The positions of the group that must be open**: the base of `exp`, both arguments of
`mult`, the argument of `inv`.  The exponent of `exp` may be open or closed. -/
structure GroupOpen (opn : OpenTable Sig) : Prop where
  mult0 : opn S.mult 0 2 = true
  mult1 : opn S.mult 1 2 = true
  inv0 : opn S.inv 0 1 = true
  exp0 : opn S.exp 0 2 = true

variable {S} {opn : OpenTable Sig} (h : GroupOpen S opn) (n : Nat)

/-! ## Exposure through one application -/

/-- An application exposes a name only through one of its arguments. -/
theorem exposes_mem {f : Sig.FunSym} {args : List Sig.GTerm}
    (he : exposes opn n (.func f args) = true) : ∃ a ∈ args, exposes opn n a = true := by
  obtain ⟨j, a, ha, -, hexp⟩ := exposes_func_iff.mp he
  exact ⟨a, List.mem_of_getElem? ha, hexp⟩

/-- An argument at an open position exposes its name in the application. -/
theorem exposes_at {f : Sig.FunSym} {args : List Sig.GTerm} {j : Nat} {a : Sig.GTerm}
    (ha : args[j]? = some a) (ho : opn f j args.length = true) (he : exposes opn n a = true) :
    exposes opn n (.func f args) = true :=
  exposes_func_iff.mpr ⟨j, a, ha, ho, he⟩

/-- A nullary application exposes nothing. -/
theorem exposes_nullary (f : Sig.FunSym) : exposes opn n (.func f [] : Sig.GTerm) = false := by
  simp [exposes, exposesArgs]

include h in
/-- A product exposes what one of its factors exposes, and only that. -/
theorem exposes_mult_iff {a b : Sig.GTerm} :
    exposes opn n (.func S.mult [a, b]) = true ↔
      exposes opn n a = true ∨ exposes opn n b = true := by
  constructor
  · intro he
    obtain ⟨c, hc, hce⟩ := exposes_mem n he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl hce
    · exact .inr hce
  · rintro (ha | hb)
    · exact exposes_at n (j := 0) rfl h.mult0 ha
    · exact exposes_at n (j := 1) rfl h.mult1 hb

/-! ## The group layer -/

/-- A `mult`-comb exposes only what its base or an element exposes. -/
theorem exposes_rebuild : ∀ (es : List Sig.GTerm) (base : Sig.GTerm),
    exposes opn n (rebuild S.mult base es) = true →
      exposes opn n base = true ∨ ∃ e ∈ es, exposes opn n e = true
  | [], base, he => .inl (by simpa [rebuild] using he)
  | e :: es, base, he => by
      rw [rebuild_cons] at he
      rcases exposes_rebuild es _ he with he' | ⟨e', he', hu⟩
      · obtain ⟨c, hc, hce⟩ := exposes_mem n he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact .inl hce
        · exact .inr ⟨c, by simp, hce⟩
      · exact .inr ⟨e', by simp [he'], hu⟩

/-- An encoding exposes only what an element exposes. -/
theorem exposes_encode (l : List Sig.GTerm) (he : exposes opn n (encode S.mult S.one l) = true) :
    ∃ e ∈ l, exposes opn n e = true := by
  match l with
  | [] =>
      simp only [encode, Xor.zeroT] at he
      rw [exposes_nullary] at he
      cases he
  | c :: cs =>
      simp only [encode] at he
      rcases exposes_rebuild n cs c he with he' | ⟨e, hmem, hu⟩
      · exact ⟨c, by simp, he'⟩
      · exact ⟨e, by simp [hmem], hu⟩

/-- **A Lankford normal form exposes only what an element of its bag exposes**: through the
numerator comb, and through `inv` of the denominator comb. -/
theorem exposes_genc (P Q : List Sig.GTerm)
    (he : exposes opn n (genc S.mult S.inv S.one P Q) = true) :
    ∃ v, InBag v (P, Q) ∧ exposes opn n v = true := by
  rw [genc_def] at he
  obtain ⟨e, hmem, hu⟩ := exposes_encode n _ he
  match Q, hmem with
  | [], hmem => exact ⟨e, Or.inl (by simpa using hmem), hu⟩
  | q :: qs, hmem =>
      rw [gList_cons] at hmem
      rcases sortedInsert_mem hmem with rfl | hmem'
      · obtain ⟨a, ha, hua⟩ := exposes_mem n hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        obtain ⟨e', he', hue'⟩ := exposes_encode n _ hua
        exact ⟨e', Or.inr he', hue'⟩
      · exact ⟨e, Or.inl hmem', hu⟩

/-- …and so does the normal form of a signed bag: cancellation only removes elements. -/
theorem exposes_gNF (X : SBag Sig.toGTermSignature)
    (he : exposes opn n (gNF S.mult S.inv S.one X) = true) :
    ∃ v, InBag v X ∧ exposes opn n v = true := by
  rw [gNF_def] at he
  obtain ⟨v, hv, hu⟩ := exposes_genc n _ _ he
  exact ⟨v, mem_nfPair hv, hu⟩

include h in
/-- **An element of a term's signed bag is reached through `mult` and `inv`**, which are open:
what it exposes, the term exposes. -/
theorem exposes_of_gflat : ∀ (t v : Sig.GTerm), InBag v (gflat S.mult S.inv S.one t) →
    exposes opn n v = true → exposes opn n t = true := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro v hv hu
      rw [gflat_mult] at hv
      refine (exposes_mult_iff h n).mpr ?_
      rcases inBag_gadd hv with hv' | hv'
      · exact .inl (iha v hv' hu)
      · exact .inr (ihb v hv' hu)
  | neg a iha =>
      intro v hv hu
      rw [gflat_inv] at hv
      exact exposes_at n (j := 0) rfl h.inv0 (iha v hv.symm hu)
  | unit => intro v hv; rw [gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v hv hu
      rw [gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv] at hu; exact hu
      · simp at hv

include h in
/-- The group product exposes only what a factor exposes. -/
theorem exposes_gmul {a b : Sig.GTerm}
    (he : exposes opn n (gmul S.mult S.inv S.one a b) = true) :
    exposes opn n a = true ∨ exposes opn n b = true := by
  unfold gmul at he
  obtain ⟨v, hv, hu⟩ := exposes_gNF n _ he
  rcases inBag_gadd hv with hv | hv
  · exact .inl (exposes_of_gflat h n a v hv hu)
  · exact .inr (exposes_of_gflat h n b v hv hu)

include h in
/-- The group inverse exposes only what its argument exposes. -/
theorem exposes_ginv {a : Sig.GTerm} (he : exposes opn n (ginv S.mult S.inv S.one a) = true) :
    exposes opn n a = true := by
  unfold ginv at he
  obtain ⟨v, hv, hu⟩ := exposes_gNF n _ he
  exact exposes_of_gflat h n a v hv.symm hu

/-! ## The exponent layer -/

include h in
/-- **Exponentiation exposes through its base, and through its exponent only where the table
opens it**: the result is the base, `DH-neutral`, the base's base, or an `exp` node whose base is
the base or the base's base and whose exponent is at the exponent's position again. -/
theorem exposes_expTop {b e : Sig.GTerm}
    (he : exposes opn n
      (DHMonoid.expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e) = true) :
    ∃ j a, [b, e][j]? = some a ∧ opn S.exp j 2 = true ∧ exposes opn n a = true := by
  have hbase : exposes opn n b = true →
      ∃ j a, [b, e][j]? = some a ∧ opn S.exp j 2 = true ∧ exposes opn n a = true :=
    fun hb => ⟨0, b, rfl, h.exp0, hb⟩
  by_cases hone : e = .func S.one []
  · subst hone; rw [DHMonoid.expTop_one] at he; exact hbase he
  by_cases hneu : b = .func S.neutral []
  · subst hneu; rw [DHMonoid.expTop_neutral hone, exposes_nullary] at he; cases he
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [DHMonoid.expTop_exp hone] at he
    -- the base's base is at the open base of the base
    have hb' : exposes opn n b' = true → exposes opn n (.func S.exp [b', e']) = true :=
      fun hu => exposes_at n (j := 0) rfl h.exp0 hu
    split at he
    · exact hbase (hb' he)
    · obtain ⟨j, a, ha, ho, hu⟩ := exposes_func_iff.mp he
      match j, ha with
      | 0, ha =>
          cases ha
          exact hbase (hb' hu)
      | 1, ha =>
          -- the exponent's position is open in this table: the product's factors
          cases ha
          rcases exposes_gmul h n hu with hu' | hu'
          · exact hbase (exposes_at n (j := 1) rfl ho hu')
          · exact ⟨1, e, rfl, ho, hu'⟩
  · rw [DHMonoid.expTop_other hone hneu hna] at he
    exact exposes_func_iff.mp he

/-! ## The law -/

include h in
/-- **The Diffie–Hellman normalizer step exposes only through an open position**, at each of its
symbols, for every table that opens the base of `exp`, the arguments of `mult` and the argument of
`inv` (`GroupOpen`): with the exponent of `exp` open (today's table) or closed. -/
theorem top_positionExposure (f : Sig.FunSym) (args : List Sig.GTerm)
    (he : exposes opn n (top S f args) = true) :
    ∃ j a, args[j]? = some a ∧ opn f j args.length = true ∧ exposes opn n a = true := by
  by_cases h₂ : (f = S.mult ∨ f = S.exp) ∧ args.length = 2
  · obtain ⟨hf₂, hl⟩ := h₂
    match args, hl with
    | [a, b], _ =>
        rcases hf₂ with rfl | rfl
        · rw [top_mult] at he
          rcases exposes_gmul h n he with hu | hu
          · exact ⟨0, a, rfl, h.mult0, hu⟩
          · exact ⟨1, b, rfl, h.mult1, hu⟩
        · rw [top_exp] at he
          exact exposes_expTop h n he
  · by_cases h₁ : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₁
      match args, hl with
      | [a], _ =>
          rw [top_inv] at he
          exact ⟨0, a, rfl, h.inv0, exposes_ginv h n he⟩
    · rw [top_id S f args h₂ h₁] at he
      exact exposes_func_iff.mp he

include h in
/-- **The per-position exposure law of Diffie–Hellman** (`Exposure.TopPositionExposure`), for every
table `GroupOpen` admits.  With `Exposure.positionExposureLaw_withDestructors` it holds for every
model over Diffie–Hellman with any layer of equations. -/
theorem rtheory_topPositionExposure : TopPositionExposure (rtheory S) opn :=
  fun f _ cs n he => top_positionExposure h n f cs he

/-! ## The table with the exponent closed -/

variable (S) in
/-- **The open table of a model over Diffie–Hellman with the exponent of `exp` closed**: every
argument of `mult` and `inv`, the base of `exp`, and the positions of the model's equations
(`Exposure.theoryOpenExcept`). -/
def expOpen (D : DestructorRules Sig.toGTermSignature) : OpenTable Sig :=
  theoryOpenExcept (rtheory S) D [(S.exp, 1, 2)]

/-- The table with the exponent closed opens what `GroupOpen` asks, where `mult` is not `exp`. -/
theorem groupOpen_expOpen (D : DestructorRules Sig.toGTermSignature) (hme : S.mult ≠ S.exp) :
    GroupOpen S (expOpen S D) := by
  have hl : ∀ f, dhLayer S f = true → (rtheory S).isOpaque f = false := by
    intro f hf
    have h' : (!(rtheory S).isOpaque f) = true := hf
    simpa using h'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [expOpen, theoryOpenExcept, hl _ (dhLayer_mult S), hl _ (dhLayer_inv S),
      hl _ (dhLayer_exp S), hme]

/-- **The per-position exposure law of every model over Diffie–Hellman, with the exponent
closed**, whatever the model's equations. -/
theorem positionExposureLaw_expOpen (D : DestructorRules Sig.toGTermSignature)
    (hc : (rtheory S).Composable) (hd : D.DisjointFrom (rtheory S)) (hme : S.mult ≠ S.exp) :
    PositionExposureLaw (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) D hc hd))
      (expOpen S D) :=
  positionExposureLaw_theoryOpenExcept (rtheory S) D hc hd
    (rtheory_topPositionExposure (groupOpen_expOpen D hme))

end Tamalean.Theories.DHGroup
