module

public import Tamalean.Metatheory.Theories.NormalForm.GroupSum
public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
import Tamalean.Metatheory.Theories.ExpRing.ZMod
import Mathlib.Tactic.Ring

/-!
# The closure at `mult`

The closure at `mult` is proved for a **product**: a list of known normal forms (factors), whose
target is the normal form of their product (`pval`).  Normal forms are compared through their
polynomials (`ExpRing.den`), which determine them (`ExpRing.den_injective`): this is where the
ring's distributivity enters.  The induction is on the product's weight, `Σ 3^(when the run first
knew the factor)` over the factors that are no ring atoms (`weight`).

* A factor is replaced by its parts (`partsAt`), the arguments of the first step that knew it.  A
  product (a construction or deconstruction at `mult`, or `one`) puts its arguments in its place.
  A sum (at `add`, `neg` or `zero`) splits the product into at most two products, which are
  closed one after the other and summed (the closures at `add` and `neg`).
* A factor the run has as `KD` from a step that is no deconstruction at a symbol of the ring is
  read last: the product of the others is the key (`Mode.closes_of_readable`).
* A product of ring atoms is built as its comb (`combClosesAt`).

This holds under any mode (`Mode`) with the closures at `add` and `neg`, for any commutative ring of
the exponent ring's shape (`ExpRingSyms`), in a carrier whose constructor computes its operations
(`RingCarrier`), under tests that admit the deconstructions at `mult`, where every symbol `mult` may
not follow is the ring's.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom)

/-- The ring's five symbols. -/
abbrev ExpRingSyms := Tamalean.Engine.Theories.ExpRing.Symbols

/-- The ring's additive group. -/
@[reducible] def ExpRingSyms.toGroupSyms {TSig : GTermSignature} (S : ExpRingSyms TSig) :
    GroupSyms TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  arities := by
    have h := S.arities
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  distinct := by
    have h := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at h ⊢
    tauto

instance {TSig : GTermSignature} : Coe (ExpRingSyms TSig) (GroupSyms TSig) :=
  ⟨ExpRingSyms.toGroupSyms⟩

/-- The arities of `mult` and `one`. -/
theorem ExpRingSyms.arity_mult {TSig : GTermSignature} (S : ExpRingSyms TSig) :
    TSig.funArity S.mult = 2 ∧ TSig.funArity S.one = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- **A symbol of the ring.** -/
def RingSym {TSig : GTermSignature} (S : ExpRingSyms TSig) (f : TSig.FunSym) : Prop :=
  f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one

/-! ## The carrier computes the ring -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the ring**: it is a rewrite theory's whose constructor computes the
ring's operations. -/
def RingCarrier (T : GTheory Sig) (S : ExpRingSyms Sig.toGTermSignature) : Prop :=
  ∃ R : RTheory Sig.toGTermSignature, T = GTheory.ofRTheory R ∧ ExpRing.RingOps S R.top

/-- **A ring atom**: neither a sum, a negation or `zero`, nor a product or `one`. -/
def IsRingAtom (S : ExpRingSyms Sig.toGTermSignature) (v : Sig.GTerm) : Prop :=
  IsGAtom S.add S.neg S.zero v ∧ ACU.IsAtom S.mult S.one v

/-- The product of a list of terms. -/
def pexpr (S : ExpRingSyms Sig.toGTermSignature) : List Sig.GTerm → Sig.GTerm
  | [] => .func S.one []
  | f :: F => .func S.mult [f, pexpr S F]

/-- **The product of a list**: the normal form of its expression. -/
@[irreducible] def pval (T : GTheory Sig) (S : ExpRingSyms Sig.toGTermSignature)
    (F : List Sig.GTerm) : Sig.GTerm :=
  T.normTerm (pexpr S F)

theorem pval_def (T : GTheory Sig) (S : ExpRingSyms Sig.toGTermSignature) (F : List Sig.GTerm) :
    pval T S F = T.normTerm (pexpr S F) := by
  unfold pval
  rfl

theorem pval_normal (T : GTheory Sig) (S : ExpRingSyms Sig.toGTermSignature) (F : List Sig.GTerm) :
    T.normTerm (pval T S F) = pval T S F := by
  rw [pval_def, T.normTerm_idempotent]

namespace RingCarrier

open Tamalean.Metatheory.Theories.ExpRing (den IsPoly)

variable {T : GTheory Sig} {S : ExpRingSyms Sig.toGTermSignature} (h : RingCarrier T S)
include h

theorem toGroup : GroupNormal T S where
  normTerm_add a b := by
    obtain ⟨R, rfl, hR⟩ := h
    show norm R.top _ = _
    rw [norm_func, List.map_cons, List.map_cons, List.map_nil, hR.add]
    rfl
  normTerm_neg a := by
    obtain ⟨R, rfl, hR⟩ := h
    show norm R.top _ = _
    rw [norm_func, List.map_cons, List.map_nil, hR.neg]
    rfl
  normTerm_zero := by
    obtain ⟨R, rfl, hR⟩ := h
    show norm R.top _ = _
    rw [norm_func, List.map_nil, hR.zero]
  acCanon_neg a ha := by
    have ha' := (GTheory.acCanon_law T).normal a
    rw [ha] at ha'
    obtain ⟨R, rfl, -⟩ := h
    show AC.acNorm R.ac _ = _
    rw [AC.acNorm_func_id R.ac S.neg [a] (.inr (by simp))]
    simp only [List.map_cons, List.map_nil]
    rw [show AC.acNorm R.ac a = a from ha']

/-- A normal form is canonical for the constructor. -/
private theorem canon_of_normal {R : RTheory Sig.toGTermSignature} (hT : T = GTheory.ofRTheory R) :
    ∀ {t : Sig.GTerm}, T.normTerm t = t → Canon R.top t := by
  intro t ht
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      have hsub : ∀ a ∈ args, T.normTerm a = a := fun a ha =>
        T.subtermNormal _ _ ht (.func ha (.refl a))
      refine canon_func.mpr ⟨fun a ha => ih a ha (hsub a ha), ?_⟩
      have h1 : T.normTerm (.func f args) = R.top f (args.map T.normTerm) := by
        subst hT
        show norm R.top _ = _
        rw [norm_func]
        rfl
      rw [(List.map_congr_left hsub).trans (List.map_id args)] at h1
      exact h1.symm.trans ht

/-- A normal form is a polynomial normal form of the ring. -/
theorem isPoly {R : RTheory Sig.toGTermSignature} (hT : T = GTheory.ofRTheory R)
    (hR : ExpRing.RingOps S R.top) {t : Sig.GTerm} (ht : T.normTerm t = t) : IsPoly S R.top t :=
  ExpRing.isPoly_of_canon hR (canon_of_normal h hT ht)

theorem normTerm_eq {R : RTheory Sig.toGTermSignature} (hT : T = GTheory.ofRTheory R)
    (f : Sig.FunSym) (args : List Sig.GTerm) :
    T.normTerm (.func f args) = R.top f (args.map T.normTerm) := by
  subst hT
  show norm R.top _ = _
  rw [norm_func]
  rfl

/-- `add` adds the polynomials. -/
private theorem den_add (a b : Sig.GTerm) :
    den S (T.normTerm (.func S.add [a, b])) =
      den S (T.normTerm a) + den S (T.normTerm b) := by
  rw [h.toGroup.normTerm_add]
  exact ExpRing.den_gmul _ _

/-- `neg` negates the polynomial. -/
private theorem den_neg (a : Sig.GTerm) :
    den S (T.normTerm (.func S.neg [a])) = - den S (T.normTerm a) := by
  rw [h.toGroup.normTerm_neg]
  exact ExpRing.den_ginv _

private theorem den_zero : den S (T.normTerm (.func S.zero [])) = 0 := by
  rw [h.toGroup.normTerm_zero]
  exact ExpRing.den_zero

/-- `one` is its own normal form. -/
theorem normTerm_one : T.normTerm (.func S.one []) = .func S.one [] := by
  obtain ⟨R, hT, hR⟩ := h
  rw [normTerm_eq ⟨R, hT, hR⟩ hT, List.map_nil]
  exact hR.one

private theorem den_one : den S (T.normTerm (.func S.one [])) = 1 := by
  rw [h.normTerm_one]
  exact ExpRing.den_one

/-- `mult` multiplies the polynomials. -/
private theorem den_mult (a b : Sig.GTerm) :
    den S (T.normTerm (.func S.mult [a, b])) =
      den S (T.normTerm a) * den S (T.normTerm b) := by
  obtain ⟨R, hT, hR⟩ := h
  rw [normTerm_eq ⟨R, hT, hR⟩ hT, List.map_cons, List.map_cons, List.map_nil]
  exact (congrArg (den S) (hR.mult _ _)).trans (ExpRing.den_rmul
    (isPoly ⟨R, hT, hR⟩ hT hR (T.normTerm_idempotent a))
    (isPoly ⟨R, hT, hR⟩ hT hR (T.normTerm_idempotent b)))

/-- **Normal forms are determined by their polynomials.** -/
private theorem eq_of_den {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hd : den S s = den S t) : s = t := by
  obtain ⟨R, hT, hR⟩ := h
  exact ExpRing.den_injective (isPoly ⟨R, hT, hR⟩ hT hR hs) (isPoly ⟨R, hT, hR⟩ hT hR ht) hd

/-- **The polynomial of a product** is the product of the factors' polynomials. -/
private theorem den_pval : ∀ (F : List Sig.GTerm), (∀ f ∈ F, T.normTerm f = f) →
    den S (pval T S F) = (F.map (den S)).prod
  | [], _ => by rw [pval_def]; exact h.den_one
  | f :: F, hF => by
      rw [pval_def, pexpr, h.den_mult, hF f (by simp), ← pval_def,
        den_pval F (fun g hg => hF g (by simp [hg]))]
      simp

/-- A product is the normal form with its polynomial. -/
private theorem pval_eq_of_den {F : List Sig.GTerm} (hF : ∀ f ∈ F, T.normTerm f = f)
    {u : Sig.GTerm} (hu : T.normTerm u = u)
    (hd : den S u = (F.map (den S)).prod) : pval T S F = u :=
  h.eq_of_den (pval_normal T S F) hu (by rw [h.den_pval F hF, hd])

omit [Destructors Sig.toGTermSignature] h in
open MvPolynomial in
private theorem prod_X : ∀ F : List Sig.GTerm,
    (F.map (X (R := ℤ))).prod = monomial (Multiset.toFinsupp (F : Multiset Sig.GTerm)) 1
  | [] => by simp
  | f :: F => by
      rw [List.map_cons, List.prod_cons, prod_X F, X, monomial_mul_monomial, one_mul, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

open Tamalean.Engine.Theories.Xor (encode) in
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted in
/-- **A product of ring atoms is the comb of their sorted list**, a normal form. -/
theorem pval_atoms {F : List Sig.GTerm} (hF : ∀ f ∈ F, T.normTerm f = f ∧ IsRingAtom S f) :
    pval T S F = encode S.mult S.one (insertAll F []) ∧
      T.normTerm (encode S.mult S.one (insertAll F [])) = encode S.mult S.one (insertAll F []) := by
  obtain ⟨R, hT, hR⟩ := h
  have hL : ∀ v ∈ insertAll F [], ExpRing.IsRAtom S R.top v := by
    intro v hv
    have hv' : v ∈ F := by simpa using mem_insertAll.mp hv
    exact ⟨canon_of_normal ⟨R, hT, hR⟩ hT (hF v hv').1, (hF v hv').2.1, (hF v hv').2.2⟩
  have hm : ExpRing.IsMono S R.top (encode S.mult S.one (insertAll F [])) :=
    ⟨_, insertAll_sorted F sorted_nil, hL, rfl⟩
  have hp : IsPoly S R.top (encode S.mult S.one (insertAll F [])) :=
    ⟨([encode S.mult S.one (insertAll F [])], []),
      DHGroup.reduced_of_sorted_nil (by simp [Sorted]),
      fun v hv => by
        rcases hv with hv | hv
        · rw [List.mem_singleton.mp hv]; exact hm
        · simp at hv,
      rfl⟩
  have hn : T.normTerm (encode S.mult S.one (insertAll F [])) =
      encode S.mult S.one (insertAll F []) := by
    subst hT
    exact canon_norm_eq (ExpRing.canon_of_isPoly hR hp)
  refine ⟨pval_eq_of_den ⟨R, hT, hR⟩ (fun f hf => (hF f hf).1) hn ?_, hn⟩
  rw [List.map_congr_left (fun f hf => ExpRing.den_atom (hF f hf).2.1 (hF f hf).2.2), prod_X]
  have hx : Xor.xflat S.mult S.one (encode S.mult S.one
      (insertAll F [])) = insertAll F [] := ExpRing.xflat_encode_rAtoms hL
  simp only [den, ExpRing.bagD, DHGroup.gflat_atom hm.gatom, ExpRing.monoD, ExpRing.expo,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
  erw [hx]
  rw [Multiset.coe_eq_coe.mpr (by simpa using insertAll_perm F [])]

end RingCarrier

/-! ## Ring atoms -/

section Atoms

variable {S : ExpRingSyms Sig.toGTermSignature}

omit [Destructors Sig.toGTermSignature] in
/-- A term that is no application of a symbol of the ring is a ring atom. -/
theorem isRingAtom_of_ne {u : Sig.GTerm} (h : ∀ g args, RingSym S g → u ≠ .func g args) :
    IsRingAtom S u :=
  ⟨isGAtom_of_ne (S := S.toGroupSyms) fun g args hg => h g args (hg.imp_right (Or.imp_right .inl)),
    fun ⟨_, _, e⟩ => h _ _ (.inr (.inr (.inr (.inl rfl)))) e,
    h _ _ (.inr (.inr (.inr (.inr rfl))))⟩

omit [Destructors Sig.toGTermSignature] in
/-- A term that is no ring atom is on the layer. -/
theorem onLayer_of_not_ringAtom {inT : Sig.FunSym → Bool}
    (hring : ∀ f, RingSym S f → inT f = true) {u : Sig.GTerm} (h : ¬ IsRingAtom S u) :
    onLayer inT u = true := by
  by_contra hl
  refine h (isRingAtom_of_ne ?_)
  rintro g args hg rfl
  exact hl (hring g hg)

end Atoms

/-! ## The closure at `mult` -/

namespace Local

open Tamalean.Metatheory.Theories.ExpRing (den)
open Tamalean.Metatheory.Sorted

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : ExpRingSyms Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (C : Local registry nf) {D D₀ : TheoryDeduction Sig}
  (hmod : RingCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.inT f = true)
  (hD : C.AdmitsAt (· = S.mult) D₀) (hns : ∀ p ∈ D₀.notFollows, p.2 = S.mult → RingSym S p.1)

include hmod hring hD hns in
/-- **The product of a list of known normal forms closes**, given the closures at `add` and `neg`:
by induction on the weight of the factors that are no ring atom, over runs that go on.

* A factor that is no ring atom and not readable at the ring's symbols is replaced by its parts
  (`partsAt`): the arguments of a product, or, for a sum, one product per summand, closed one after
  the other and summed.
* A readable factor that is no ring atom is read last (`Mode.closes_of_readable`).
* A product of ring atoms is their comb (`combClosesAt`). -/
theorem prodCloses {M : Mode registry D D₀} (hadd : M.ClosesAt S.add) (hneg : M.ClosesAt S.neg) :
    ∀ (m : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} (F : List Sig.GTerm),
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      weight (fun f => ¬ IsRingAtom S f) id acc F = m →
      (∀ f ∈ F, registry.theory.normTerm f = f ∧ Known t f) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (pval registry.theory S F) := by
  have hmult : C.inT S.mult = true := hring _ (.inr (.inr (.inr (.inl rfl))))
  have hone : C.inT S.one = true := hring _ (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨har, hnar, hzar⟩ := S.toGroupSyms.arity
  obtain ⟨hmar, honear⟩ := S.arity_mult
  have hidem := registry.theory.normTerm_idempotent
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro acc t F hacc hnd honce hm hF
  have hFn : ∀ f ∈ F, registry.theory.normTerm f = f := fun f hf => (hF f hf).1
  -- the product without one of its factors
  have hrest : ∀ c, ∀ f ∈ F.erase c, registry.theory.normTerm f = f ∧ Known t f :=
    fun _ f hf => hF f (List.mem_of_mem_erase hf)
  have hwF : ∀ c ∈ F, ¬ IsRingAtom S c →
      m = 3 ^ kidx acc c + weight (fun f => ¬ IsRingAtom S f) id acc (F.erase c) :=
    fun _ hc hat => hm ▸ weight_erase_of hc hat
  have hden : ∀ c ∈ F, (F.map (den S)).prod = den S c * ((F.erase c).map (den S)).prod :=
    fun c hc => by
      rw [((List.perm_cons_erase hc).map _).prod_eq, List.map_cons, List.prod_cons]
  by_cases hA : ∃ c ∈ F, ¬ IsRingAtom S c ∧ ¬ ReadableAt (RingSym S) acc c
  · -- a factor is replaced by its parts
    obtain ⟨c, hcF, hat, hrd⟩ := hA
    rcases partsAt C.split C.payload hD.normal (fun g hg => hD.inT g (hring g hg)) hacc hnd
        (hF c hcF).2 with h | h | ⟨g, args, hgR, hlen, hc, hargs, -⟩
    · exact absurd (isRingAtom_of_ne h) hat
    · exact absurd h hrd
    have hargsn : ∀ a ∈ args, registry.theory.normTerm a = a := fun a ha => (hargs a ha).1
    -- a product: its arguments replace it
    have hprod : (args.map (den S)).prod = den S c → args.length ≤ 2 →
        ∃ blk t', M.Ext acc t blk t' ∧ Known t' (pval registry.theory S F) := by
      intro hd hl
      have hall : ∀ f ∈ args ++ F.erase c, registry.theory.normTerm f = f ∧ Known t f :=
        fun f hf => (List.mem_append.mp hf).elim (fun h => ⟨hargsn f h, (hargs f h).2.1⟩)
          (hrest c f)
      obtain ⟨blk, t', he, hk⟩ := ih _
        (by
          rw [weight_append, hwF c hcF hat]
          exact Nat.add_lt_add_right (weight_parts hl fun p hp => (hargs p hp).2.2) _)
        (args ++ F.erase c) hacc hnd honce rfl hall
      refine ⟨blk, t', he, ?_⟩
      rwa [hmod.pval_eq_of_den hFn (pval_normal _ S _) (by
        rw [hmod.den_pval _ fun f hf => (hall f hf).1, List.map_append, List.prod_append, hd,
          hden c hcF])]
    -- a sum at `g`: one product per summand, then `g` of them
    have hsum : M.ClosesAt g →
        den S (registry.theory.normTerm (.func g (args.map fun a =>
          pval registry.theory S (a :: F.erase c)))) = (F.map (den S)).prod →
        ∃ blk t', M.Ext acc t blk t' ∧ Known t' (pval registry.theory S F) := by
      intro hg hd
      obtain ⟨blk₀, t₀, he₀, hk₀⟩ := Mode.knowAll hnd
        (args.map fun a => pval registry.theory S (a :: F.erase c)) (by
          intro x hx blk₀ t₀ he₀
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          obtain ⟨han, hak, hlt⟩ := hargs a ha
          have haF : ∀ f ∈ a :: F.erase c, registry.theory.normTerm f = f ∧ Known t f :=
            fun f hf => (List.mem_cons.mp hf).elim (· ▸ ⟨han, hak⟩) (hrest c f)
          obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
          obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih _
            (by
              rw [hwF c hcF hat]
              exact Nat.lt_of_le_of_lt (weight_cons_le _ _)
                (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide) hlt) _))
            _ (he₀'.steps hacc) he₀'.criterion honce₀
            (weight_run_append (fun f hf => (known_iff hacc).mp (haF f hf).2) blk₀')
            fun f hf => ⟨(haF f hf).1, (haF f hf).2.mono he₀'.le.2⟩
          exact ⟨_, t₁, he₀'.trans he₁, hle₀.trans he₁.le, hk₁⟩)
      obtain ⟨blk, t', he, hle, honce'⟩ := M.filter hacc honce he₀
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := hg (he.steps hacc) he.criterion honce'
        ((List.length_map _).trans hlen) fun x hx => ⟨by
          obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
          exact pval_normal _ S _, (hk₀ x hx).mono hle.2⟩
      exact ⟨blk ++ blk₂, t₂, he.trans he₂, by rwa [hmod.pval_eq_of_den hFn (hidem _) hd]⟩
    have hdenp : ∀ a ∈ args, den S (pval registry.theory S (a :: F.erase c)) =
        den S a * ((F.erase c).map (den S)).prod := fun a ha => by
      rw [hmod.den_pval _ fun f hf =>
        (List.mem_cons.mp hf).elim (· ▸ hargsn a ha) fun h => (hrest c f h).1,
        List.map_cons, List.prod_cons]
    rcases hgR with rfl | rfl | rfl | rfl | rfl
    · -- `add`
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
      refine hsum hadd ?_
      rw [List.map_cons, List.map_cons, List.map_nil, hmod.den_add, pval_normal, pval_normal,
        hdenp x (by simp), hdenp y (by simp), hden c hcF, hc, hmod.den_add, hargsn x (by simp),
        hargsn y (by simp), add_mul]
    · -- `neg`
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hnar)
      refine hsum hneg ?_
      rw [List.map_cons, List.map_nil, hmod.den_neg, pval_normal, hdenp x (by simp), hden c hcF, hc,
        hmod.den_neg, hargsn x (by simp), neg_mul]
    · -- `zero`
      obtain rfl := List.length_eq_zero_iff.mp (hlen.trans hzar)
      obtain ⟨blk, t', he, hk⟩ := C.constCloses (hring _ (.inr (.inr (.inl rfl)))) hzar
        hD.toSameConstructions hacc hnd hmod.toGroup.normTerm_zero
      refine ⟨blk, t', he, ?_⟩
      rwa [hmod.pval_eq_of_den hFn hmod.toGroup.normTerm_zero (by
        rw [hden c hcF, hc, hmod.den_zero, zero_mul]
        exact ExpRing.den_zero)]
    · -- `mult`
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen.trans hmar)
      refine hprod ?_ (by simp)
      rw [hc, hmod.den_mult, hargsn x (by simp), hargsn y (by simp)]
      simp
    · -- `one`
      obtain rfl := List.length_eq_zero_iff.mp (hlen.trans honear)
      refine hprod ?_ (by simp)
      rw [hc, hmod.den_one]
      simp
  push Not at hA
  by_cases hB : ∃ c ∈ F, ¬ IsRingAtom S c
  · -- a readable factor is read last
    obtain ⟨c, hcF, hat⟩ := hB
    obtain ⟨hcn, hck⟩ := hF c hcF
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih _
      (hwF c hcF hat ▸ Nat.lt_add_of_pos_left (Nat.pow_pos (by decide))) (F.erase c) hacc hnd honce
      rfl (hrest c)
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_readable (M := M) (c := c)
      (r := [pval registry.theory S (F.erase c)]) C.split (hD.inT _ hmult) (he₁'.steps hacc)
      he₁'.criterion honce₁ (by simp [hmar])
      (by simpa using ⟨⟨hcn, hck.mono he₁'.le.2⟩, pval_normal _ S _, hk₁.mono hle₁.2⟩)
      (hD.admits rfl (onLayer_of_not_ringAtom hring hat)) ((hA c hcF hat).append _) hns
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rw [hmod.pval_eq_of_den hFn (hidem _)]
    · exact hk₂
    rw [hmod.den_mult, hcn, pval_normal, hmod.den_pval _ fun f hf => (hrest c f hf).1, hden c hcF]
  -- a product of ring atoms
  push Not at hB
  obtain ⟨hp, hn⟩ := hmod.pval_atoms fun f hf => ⟨hFn f hf, hB f hf⟩
  rw [hp]
  exact C.combClosesAt hmult hmar hD.toSameConstructions hacc hnd _ (fun _ => ⟨hone, honear⟩) hn
    fun x hx => (hF x (by simpa using mem_insertAll.mp hx)).2

include hmod hring hD hns in
/-- **The closure at `mult`**, given those at `add` and `neg`: the product of its two arguments. -/
theorem multCloses {M : Mode registry D D₀} (hadd : M.ClosesAt S.add) (hneg : M.ClosesAt S.neg) :
    M.ClosesAt S.mult := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨hmar, -⟩ := S.arity_mult
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hmar)
  have ha := (hargs a (by simp)).1
  have hb := (hargs b (by simp)).1
  obtain ⟨blk, t', he, hk⟩ := C.prodCloses hmod hring hD hns hadd hneg _ [a, b] hacc hnd honce rfl
    hargs
  refine ⟨blk, t', he, ?_⟩
  have hd : den S (registry.theory.normTerm (.func S.mult [a, b])) =
      ([a, b].map (den S)).prod := by
    rw [hmod.den_mult, ha, hb]
    simp
  rwa [hmod.pval_eq_of_den (fun f hf => (hargs f hf).1)
    (registry.theory.normTerm_idempotent (.func S.mult [a, b])) hd] at hk

end Local

end Tamalean.Metatheory.Theories.NormalForm
