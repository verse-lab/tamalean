module

public import Tamalean.Metatheory.Theories.NormalForm.GroupSum
public import Tamalean.Metatheory.Theories.NormalForm.OrderRest
public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Tamalean.Metatheory.Theories.ExpRing.ZMod
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Search.RegistryFacts
import Mathlib.Tactic.Ring

/-!
# The closure's core at `mult`, given the closure at `add`

The closure at `mult` is proved for a **product**: a list of known normal forms (factors), whose
target is the normal form of their product (`pval`).  Normal forms are compared through their
polynomials (`ExpRing.den`), which determine them (`ExpRing.den_injective`): this is where the
ring's distributivity enters.  The induction is on the product's weight, `Σ 3^(when the run first
knew the factor)` over the factors that are no ring atoms (`pweight`).

* A factor is replaced by its parts (`mparts`), the arguments of the first step that knew it.  A
  product (a construction or deconstruction at `mult`, or `one`) puts its arguments in its place.
  A sum (at `add`, `neg` or `zero`) splits the product into at most two products, which are
  closed one after the other and summed by the closure at `add` (`sumCloses_of_add`).
* A factor the run has as `KD` from a step that is no deconstruction at `mult` or `add` is read
  last: the product of the others is the key (`readLastAt`).  One from `d_add_0` is a sum, split
  as any other, so that no `d_mult_0` follows a `d_add_0`.
* A product of ring atoms is built as its comb (`atomCombCloses`).

This holds for any commutative ring of the exponent ring's shape (`ExpRingSyms`), in a carrier
whose constructor computes its operations (`RingCarrier`), under Tamarin's normal-form tests where
`mult` does not follow itself.  The closure at `add` is the one hypothesis (`AddCloses`, from the group's
closure, `addCore`); the negation follows from it (`negCloses`).  `Requirements.holds_iff_mult` is
soundness modulo it, the core at the symbols other than the ring's, and what is left of Gap 2.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)
open Tamalean.Engine.Theories.DHGroup (gflat gmul ginv)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom)

/-- The ring's five symbols. -/
abbrev ExpRingSyms := Tamalean.Spec.Theories.DHModule.ExpRing.Symbols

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

/-! ## The carrier computes the ring -/


variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The ring's five symbols. -/
def RingSym (S : ExpRingSyms Sig.toGTermSignature) (f : Sig.FunSym) : Prop :=
  f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one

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
private theorem isPoly {R : RTheory Sig.toGTermSignature} (hT : T = GTheory.ofRTheory R)
    (hR : ExpRing.RingOps S R.top) {t : Sig.GTerm} (ht : T.normTerm t = t) : IsPoly S R.top t :=
  ExpRing.isPoly_of_canon hR (canon_of_normal h hT ht)

private theorem normTerm_eq {R : RTheory Sig.toGTermSignature} (hT : T = GTheory.ofRTheory R)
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

private theorem normTerm_one : T.normTerm (.func S.one []) = .func S.one [] := by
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

/-- The polynomial of a signed term. -/
private noncomputable def sden (S : ExpRingSyms Sig.toGTermSignature) (e : Bool × Sig.GTerm) :
    MvPolynomial Sig.GTerm ℤ :=
  if e.1 then den S e.2 else - den S e.2

/-- **The polynomial of a signed sum** is the sum of the signed polynomials. -/
private theorem den_sval : ∀ (L : List (Bool × Sig.GTerm)), (∀ e ∈ L, T.normTerm e.2 = e.2) →
    den S (sval S L) = (L.map (sden S)).sum := by
  intro L hL
  rw [← normTerm_sexpr h.toGroup L hL]
  induction L with
  | nil => exact h.den_zero
  | cons e L ih =>
      have he := hL e (by simp)
      rw [sexpr, h.den_add, ih (fun e' h' => hL e' (by simp [h'])), List.map_cons, List.sum_cons]
      congr 1
      unfold sden
      split
      · rw [he]
      · rw [h.den_neg, he]

end RingCarrier

/-! ## Ring atoms -/

section Atoms

variable {S : ExpRingSyms Sig.toGTermSignature}

omit [Destructors Sig.toGTermSignature] in
/-- An application of a symbol outside the ring is a ring atom. -/
theorem isRingAtom_func {f : Sig.FunSym} (hf : ¬ RingSym S f) (bs : List Sig.GTerm) :
    IsRingAtom S (.func f bs) := by
  simp only [RingSym, not_or] at hf
  refine ⟨DHGroup.isGAtom_func (fun h => hf.1 h.1) (fun h => hf.2.1 h.1) (fun h => hf.2.2.1 h.1),
    ?_, ?_⟩
  · rintro ⟨a, b, h⟩
    exact hf.2.2.2.1 (GTerm.func.inj h).1
  · intro h
    exact hf.2.2.2.2 (GTerm.func.inj h).1

omit [Destructors Sig.toGTermSignature] in
/-- A term off the layer is a ring atom. -/
theorem isRingAtom_of_offLayer {inT : Sig.FunSym → Bool} (hring : ∀ f, RingSym S f → inT f = true)
    {u : Sig.GTerm} (h : onLayer inT u = false) : IsRingAtom S u := by
  match u, h with
  | .fresh n, _ => exact ⟨DHGroup.isGAtom_fresh n, ACU.isAtom_fresh n⟩
  | .const c, _ => exact ⟨DHGroup.isGAtom_const c, ACU.isAtom_const c⟩
  | .metaVar e, _ => exact e.elim
  | .func f bs, h =>
      refine isRingAtom_func (fun hf => ?_) bs
      simp only [onLayer] at h
      rw [hring f hf] at h
      cases h

omit [Destructors Sig.toGTermSignature] in
/-- A term that is no ring atom is on the layer. -/
theorem onLayer_of_not_ringAtom {inT : Sig.FunSym → Bool}
    (hring : ∀ f, RingSym S f → inT f = true) {u : Sig.GTerm} (h : ¬ IsRingAtom S u) :
    onLayer inT u = true := by
  cases hl : onLayer inT u
  · exact absurd (isRingAtom_of_offLayer hring hl) h
  · rfl

end Atoms

/-! ## The weight of a product -/

section Weight

variable {S : ExpRingSyms Sig.toGTermSignature}

variable (S) in
open Classical in
/-- The weight of a factor: `3^(when the run first knew it)`, none for a ring atom. -/
noncomputable def fweight (acc : GDetailedTrace Sig) (f : Sig.GTerm) : Nat :=
  if IsRingAtom S f then 0 else 3 ^ kidx acc f

variable (S) in
/-- The weight of a product. -/
noncomputable def pweight (acc : GDetailedTrace Sig) (F : List Sig.GTerm) : Nat :=
  (F.map (fweight S acc)).sum

theorem fweight_le (acc : GDetailedTrace Sig) (f : Sig.GTerm) :
    fweight S acc f ≤ 3 ^ kidx acc f := by
  unfold fweight
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem fweight_of_not {acc : GDetailedTrace Sig} {f : Sig.GTerm} (h : ¬ IsRingAtom S f) :
    fweight S acc f = 3 ^ kidx acc f := by
  unfold fweight
  simp only [h, ↓reduceIte]

theorem pweight_append (acc : GDetailedTrace Sig) (F F' : List Sig.GTerm) :
    pweight S acc (F ++ F') = pweight S acc F + pweight S acc F' := by
  simp [pweight]

theorem pweight_cons (acc : GDetailedTrace Sig) (f : Sig.GTerm) (F : List Sig.GTerm) :
    pweight S acc (f :: F) = fweight S acc f + pweight S acc F := by
  simp [pweight]

/-- The weight of a product without one of its factors. -/
theorem pweight_erase (acc : GDetailedTrace Sig) {F : List Sig.GTerm} {f : Sig.GTerm}
    (h : f ∈ F) : pweight S acc F = fweight S acc f + pweight S acc (F.erase f) := by
  unfold pweight
  rw [perm_sum_nat (List.perm_cons_erase h), List.map_cons, List.sum_cons]

/-- The weight of a product of known factors does not change when the run goes on. -/
theorem pweight_run_append {acc : GDetailedTrace Sig} (blk : GDetailedTrace Sig)
    {F : List Sig.GTerm} (hF : ∀ f ∈ F, knownIn acc f = true) :
    pweight S (acc ++ blk) F = pweight S acc F := by
  unfold pweight
  congr 1
  refine List.map_congr_left fun f hf => ?_
  unfold fweight
  rw [kidx_append (hF f hf)]

/-- At most two factors, each known earlier, weigh less than the factor they replace. -/
theorem pweight_parts {acc : GDetailedTrace Sig} {u : Sig.GTerm} {P : List Sig.GTerm}
    (hl : P.length ≤ 2) (hP : ∀ p ∈ P, kidx acc p < kidx acc u) :
    pweight S acc P < 3 ^ kidx acc u := by
  have hb : ∀ p ∈ P, fweight S acc p * 3 ≤ 3 ^ kidx acc u := fun p hp => by
    have h1 := fweight_le (S := S) acc p
    have h2 : 3 ^ kidx acc p * 3 ≤ 3 ^ kidx acc u := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (hP p hp)
    have h3 : fweight S acc p * 3 ≤ 3 ^ kidx acc p * 3 := Nat.mul_le_mul_right 3 h1
    omega
  have h0 := three_pow_pos (kidx acc u)
  match P, hl with
  | [], _ => simp [pweight]
  | [a], _ =>
      have := hb a (by simp)
      simp only [pweight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | [a, b], _ =>
      have := hb a (by simp)
      have := hb b (by simp)
      simp only [pweight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

end Weight

/-! ## The parts of a factor -/

section Parts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : ExpRingSyms Sig.toGTermSignature}

variable (g : Sig.FunSym) in
/-- **A term the run has as `KD` from a step that is no deconstruction at `g`.** -/
def ReadableAt (acc : GDetailedTrace Sig) (u : Sig.GTerm) : Prop :=
  ∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
    ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig g i

variable (S) in
/-- **A term the run has as `KD` from a step that is no deconstruction at `mult` or `add`**: one
that `d_mult_0` may read. -/
def ReadableMult (acc : GDetailedTrace Sig) (u : Sig.GTerm) : Prop :=
  ∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
    (∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.mult i) ∧
      ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.add i

variable {nf : List (Sig.FunSym × Sig.FunSym)} (C : Requirements registry nf)
  (hring : ∀ f, RingSym S f → C.normal.inT f = true)

include hring in
/-- **The parts of a known term**: a ring atom, a term `d_mult_0` may read, or the normal form of
an application of a ring symbol to arguments the run knew earlier: those of the first step that
knew it, a construction or a deconstruction at a ring symbol. -/
theorem mparts {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc)
    {u : Sig.GTerm} (hk : Known t u) :
    IsRingAtom S u ∨ ReadableMult S acc u ∨
      ∃ g args, RingSym S g ∧ args.length = Sig.funArity g ∧
        u = registry.theory.normTerm (.func g args) ∧
        ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a ∧ kidx acc a < kidx acc u := by
  have hidem := registry.theory.normTerm_idempotent
  obtain ⟨axioms, ps, thys, hs⟩ := C.normal.split
  obtain ⟨j, hj, hki, hjk, hc⟩ := first_knowing ((known_iff hacc).mp hk)
  obtain ⟨s₁, s₂, hs₁, hT⟩ := hacc.decompose hj
  have hth := hT.theory_eq
  have hst : acc[j] ∈ acc := List.getElem_mem hj
  -- what the step reads, the run knew before it
  have hprem : ∀ v, (GFact.KU v ∈ acc[j].premise ∨ GFact.KD v ∈ acc[j].premise) →
      Known t v ∧ kidx acc v < kidx acc u := by
    intro v hv
    have hv₁ : Known s₁ v :=
      hv.imp (fun h => hT.persistent_premise h rfl) (fun h => hT.persistent_premise h rfl)
    refine ⟨hv₁.imp (fun h => hacc.persistent_of_take hs₁ h rfl)
      (fun h => hacc.persistent_of_take hs₁ h rfl), ?_⟩
    have := kidx_le ((known_iff hs₁).mp hv₁)
    omega
  -- the arguments of the step, normalized
  have hargs : ∀ g, ∃ args : List Sig.GTerm, args.length = Sig.funArity g ∧
      (∀ a ∈ args, registry.theory.normTerm a = a) ∧
      registry.theory.normTerm (.func g args) =
        registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) ∧
      ∀ k (hk : k < args.length), args[k] =
        registry.theory.normTerm (acc[j].valuation ⟨k⟩) := by
    intro g
    refine ⟨(constructionArgs acc[j].valuation g).map registry.theory.normTerm,
      by simp [constructionArgs], fun a ha => ?_,
      registry.theory.normFunc_congr g _ _ (by simp [List.map_map, Function.comp_def, hidem]),
      fun k hk => by simp [constructionArgs]⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha
    exact hidem y
  rcases hc with hKU | hKD
  · rcases ku_producer hs hT.rule_mem hKU with hco | hp | hgf | ⟨g, hgd, hr⟩
    · -- a `coerce` reads `KD u`, which the run knew before
      exfalso
      rw [coerce_mem_conclusion hco, GFact.KU.injEq] at hKU
      have h := hT.persistent_premise (coerce_mem_premise hco) rfl
      rw [← hKU] at h
      rw [(known_iff hs₁).mp (.inr h)] at hjk
      cases hjk
    · -- a public name
      have := AttackerRules.pub_concludes_const (dt := [acc[j]]) (p := 0) (by simp) hp hKU hT.side
      left
      rcases u with e | _ | c | ⟨_, _⟩
      · exact e.elim
      · simp [GTerm.IsConst] at this
      · exact ⟨DHGroup.isGAtom_const c, ACU.isAtom_const c⟩
      · simp [GTerm.IsConst] at this
    · -- a fresh name
      have hFr := AttackerRules.genFresh_consumes_fresh (dt := [acc[j]]) (p := 0) (by simp) hgf hKU
      have hFrs : GFact.Fr u ∈ s₁ := hT.premise_avail _ (Multiset.mem_of_mem_filter hFr)
      have := reachable_Fr_isFresh registry C.normal.payload hs₁ hFrs
      left
      rcases u with e | n | _ | ⟨_, _⟩
      · exact e.elim
      · exact ⟨DHGroup.isGAtom_fresh n, ACU.isAtom_fresh n⟩
      · simp [GTerm.IsFresh] at this
      · simp [GTerm.IsFresh] at this
    · -- a construction
      have hu' : u = registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
        rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hKU
        exact hKU
      obtain ⟨args', hlen', hnorm', hua, hval⟩ := hargs g
      rw [← hua] at hu'
      cases hgT : C.normal.inT g with
      | false =>
          left
          rw [hu']
          exact isRingAtom_of_offLayer hring (C.normal.roots g hgd hgT _).1
      | true =>
          by_cases hgR : RingSym S g
          · refine .inr (.inr ⟨g, args', hgR, hlen', hu', fun a ha => ?_⟩)
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            refine ⟨hnorm' _ ha, ?_⟩
            have h := construction_mem_premise hr (hlen' ▸ hk)
            rw [hth] at h
            rw [hval k hk]
            exact hprem _ (.inl h)
          left
          have hN1 : registry.theory.normTerm (.func g args') =
              registry.theory.acCanon (.func g args') := by
            have h := (hnd.1 _ hst).1 g hgT hr
            rw [hth] at h
            have hm : (constructionArgs acc[j].valuation g).map registry.theory.normTerm = args' := by
              refine List.ext_getElem (by simp [hlen', constructionArgs]) fun k h1 h2 => ?_
              rw [hval k h2]
              simp [constructionArgs]
            simpa [deduction, normalApp, hm] using h
          obtain ⟨bs, hbs⟩ := registry.theory.acCanon_law.head g args'
          rw [hu', hN1, hbs]
          exact isRingAtom_func hgR bs
  · -- a deconstruction at a ring symbol, or a term readable at `mult`
    by_cases hra : ∃ g i, RingSym S g ∧ acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i
    · obtain ⟨g, i, hgR, hr⟩ := hra
      have hu' : u = registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
        rw [deconstruction_mem_conclusion hr, hth, GFact.KD.injEq] at hKD
        exact hKD
      obtain ⟨args', hlen', hnorm', hua, hval⟩ := hargs g
      rw [← hua] at hu'
      refine .inr (.inr ⟨g, args', hgR, hlen', hu', fun a ha => ?_⟩)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      refine ⟨hnorm' _ ha, ?_⟩
      have h := deconstruction_mem_premise hr (hlen' ▸ hk)
      rw [hth] at h
      rw [hval k hk]
      refine hprem _ ?_
      split at h
      · exact .inr h
      · exact .inl h
    · exact .inr (.inl ⟨acc[j], hst, hKD, fun i h =>
        hra ⟨S.mult, i, .inr (.inr (.inr (.inl rfl))), h⟩, fun i h => hra ⟨S.add, i, .inl rfl, h⟩⟩)

end Parts

/-! ## Blocks -/

namespace Requirements

open Tamalean.Engine.Theories.Xor (encode)

omit [Destructors Sig.toGTermSignature] in
/-- The arities of `mult` and `one`. -/
theorem arities_mult (S : ExpRingSyms Sig.toGTermSignature) :
    Sig.funArity S.mult = 2 ∧ Sig.funArity S.one = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : ExpRingSyms Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (C : Requirements registry nf)

/-- **A term the run has as `KD` from a step that `d_g_0` may follow, read last**: its application
of the binary symbol `g` with a known normal form closes, by the construction or by the
deconstruction that reads it. -/
theorem readLastAt {g : Sig.FunSym} (hg : C.normal.inT g = true) (har : Sig.funArity g = 2)
    {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc)
    (honce : DerivedOnce acc) {c r : Sig.GTerm} (hcn : registry.theory.normTerm c = c)
    (hrn : registry.theory.normTerm r = r) (hon : onLayer C.normal.inT c = true)
    {st : GStep Sig} (hst : st ∈ acc) (hKD : GFact.KD c ∈ st.conclusion)
    (hng : ∀ p ∈ nf, p.2 = g → st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.1 0)
    (hck : Known t c) (hrk : Known t r) : M.Closes acc t g [c, r] := by
  refine Mode.readLastAt C.normal hg har hacc hnd honce hcn hrn (fun hN => ?_) hst hKD hng hck hrk
  have hN' : normalApp registry.theory g [c, r] = false := by simpa [deduction] using hN
  simp [deduction, admits, argsAt, hon, hN']

/-- **A normal comb of known terms closes**, at a binary symbol of the theory: one normal
construction per element. -/
theorem combClosesAt {g u : Sig.FunSym} (hg : C.normal.inT g = true) (har : Sig.funArity g = 2)
    {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc) :
    ∀ xs : List Sig.GTerm, xs ≠ [] →
      registry.theory.normTerm (encode g u xs) = encode g u xs → (∀ x ∈ xs, Known t x) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (encode g u xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton ys a ih =>
      intro _ hT hk
      by_cases hys : ys = []
      · subst hys
        exact ⟨[], t, M.refl hnd t, by simpa [encode] using hk a (by simp)⟩
      rw [DHGroup.encode_append_one hys] at hT ⊢
      have hsub : ∀ v, v.IsSubterm (.func g [encode g u ys, a]) →
          registry.theory.normTerm v = v :=
        fun v hv => registry.theory.subtermNormal _ _ hT hv
      have hys' := hsub (encode g u ys) (.func (by simp) (.refl _))
      have ha := hsub a (.func (by simp) (.refl _))
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ :=
        ih hys hys' (fun x hx => hk x (List.mem_append_left _ hx))
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_normal (M := M)
        (args := [encode g u ys, a]) (he₁.steps hacc) he₁.criterion
        hg (by simp [har])
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h <;> rw [h]
          · exact ⟨hys', hk₁⟩
          · exact ⟨ha, (hk a (by simp)).mono he₁.le.2⟩)
        (normalApp_of_normal hT)
      exact ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, by rwa [hT] at hk₂⟩

variable (hmod : GroupNormal registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)
  (hns : ∀ p ∈ nf, ((p.2 = S.add → p.1 = S.add) ∧
    (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg) ∧ p.2 ≠ S.zero) ∧
    (p.2 = S.mult → p.1 = S.mult ∨ p.1 = S.add))

variable (registry S) in
/-- **The closure at `add`**, on every run that meets the criterion and derives nothing twice. -/
def AddCloses (M : Mode registry C.tests) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {args : List Sig.GTerm},
    GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
    args.length = Sig.funArity S.add →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    M.Closes acc t S.add args

include hsyms in
/-- The closure at `add` from its core. -/
theorem addCloses_of_core (hcore : ClosureCoreSwapAt registry C.tests (· = S.add)) :
    AddCloses registry S C (Mode.plain C.normal rfl) :=
  fun hacc hnd honce hlen hargs =>
    closes_of_coreSwapAt C.normal rfl hacc hnd hsyms.1 hlen hargs honce hcore rfl

include hmod hsyms hns in
/-- **A signed sum of known normal forms closes**, given the closure at `add`: the sum of the
rest, then the element or its negation (`negCloses`), then their sum. -/
theorem sumCloses_of_add {M : Mode registry C.tests} (hadd : AddCloses registry S C M) :
    ∀ (L : List (Bool × Sig.GTerm)) {acc : GDetailedTrace Sig} {t : GState Sig},
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumClosesM M S acc t L
  | [], acc, t, hacc, hnd, _, _ => by
      obtain ⟨-, -, hzer⟩ := arities S.toGroupSyms
      obtain ⟨blk, t', he, hk⟩ := Mode.closes_of_normal (M := M) (args := [])
        hacc hnd hsyms.2.2 (by simp [hzer]) (by simp) (normalApp_of_normal hmod.normTerm_zero)
      refine ⟨blk, t', he, ?_⟩
      rw [hmod.normTerm_zero] at hk
      exact hk
  | (s, c) :: L, acc, t, hacc, hnd, honce, hL => by
      obtain ⟨har, -, -⟩ := arities S.toGroupSyms
      have hidem := registry.theory.normTerm_idempotent
      obtain ⟨hcn, hck⟩ := hL (s, c) (by simp)
      have hLn : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 := fun e he => (hL e (by simp [he])).1
      -- the sum of the rest
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := sumCloses_of_add hadd L hacc hnd honce
        (fun e he => hL e (by simp [he]))
      obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
      have hacc₁ := he₁'.steps hacc
      -- the element, or its negation
      obtain ⟨c', hc'n, hsv, blk₂, t₂, he₂, hk₂, honce₂⟩ : ∃ c',
          registry.theory.normTerm c' = c' ∧ sval S ((s, c) :: L) = sval S ((true, c') :: L) ∧
          ∃ blk₂ t₂, M.Ext (acc ++ blk₁') t₁' blk₂ t₂ ∧ Known t₂ c' ∧
            DerivedOnce (acc ++ blk₁' ++ blk₂) := by
        cases s with
        | true =>
            exact ⟨c, hcn, rfl, [], t₁', M.refl he₁'.criterion t₁',
              hck.mono he₁'.le.2, by simpa using honce₁⟩
        | false =>
            obtain ⟨blk, t₂, he, hk⟩ := C.negCloses hmod hsyms (fun p hp => (hns p hp).1) M hadd (acc ++ blk₁').length
              (by rw [List.take_length]; exact (known_iff hacc₁).mp (hck.mono he₁'.le.2))
              hacc₁ he₁'.criterion honce₁ hcn (hck.mono he₁'.le.2)
            obtain ⟨blk', t₂', he', hle, honce'⟩ := M.filter hacc₁ honce₁ he
            refine ⟨_, hidem _, ?_, blk', t₂', he', hk.mono hle.2, honce'⟩
            refine sval_congr fun x => ?_
            simp only [List.map_cons, List.sum_cons]
            congr 1
            simp [scoef, coef_neg hmod hcn]
      have hacc₂ := he₂.steps hacc₁
      -- their sum
      obtain ⟨blk₃, t₃, he₃, hk₃⟩ := hadd (args := [c', sval S L]) hacc₂ he₂.criterion honce₂
        (by simp [har])
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h <;> rw [h]
          · exact ⟨hc'n, hk₂⟩
          · exact ⟨sval_normal hmod hLn, (hk₁.mono hle₁.2).mono he₂.le.2⟩)
      refine ⟨blk₁' ++ (blk₂ ++ blk₃), t₃, he₁'.trans (he₂.trans he₃), ?_⟩
      rw [hsv, ← normTerm_add_sval hmod hc'n hLn]
      exact hk₃

end Requirements

/-! ## The closure at `mult` -/

namespace Requirements

open Tamalean.Engine.Theories.Xor (encode)
open Tamalean.Metatheory.Theories.ExpRing (den)
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : ExpRingSyms Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (C : Requirements registry nf)
  (hmod : RingCarrier registry.theory S)
  (hring : ∀ f, RingSym S f → C.normal.inT f = true)
  (hns : ∀ p ∈ nf, ((p.2 = S.add → p.1 = S.add) ∧
    (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg) ∧ p.2 ≠ S.zero) ∧
    (p.2 = S.mult → p.1 = S.mult ∨ p.1 = S.add))

include hmod hring hns in
/-- **The product of a list of known normal forms closes**, given the closure at `add`: by
induction on the product's weight (`pweight`), over runs that go on.

* A factor that is no ring atom and not readable at `mult` is replaced by its parts (`mparts`):
  the arguments of a product, or, for a sum, one product per summand, closed one after the other
  and summed (`sumCloses_of_add`).
* A factor readable at `mult` that is no ring atom is read last (`readLastAt`).
* A product of ring atoms is their comb (`combClosesAt`). -/
theorem prodCloses {M : Mode registry C.tests} (hadd : AddCloses registry S C M) :
    ∀ (m : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} (F : List Sig.GTerm),
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      pweight S acc F = m → (∀ f ∈ F, registry.theory.normTerm f = f ∧ Known t f) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (pval registry.theory S F) := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  have hmult : C.normal.inT S.mult = true := hring _ (.inr (.inr (.inr (.inl rfl))))
  have hone : C.normal.inT S.one = true := hring _ (.inr (.inr (.inr (.inr rfl))))
  obtain ⟨har, hneg, hzer⟩ := arities S.toGroupSyms
  obtain ⟨hmar, honear⟩ := arities_mult S
  have hidem := registry.theory.normTerm_idempotent
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro acc t F hacc hnd honce hm hF
  have hFn : ∀ f ∈ F, registry.theory.normTerm f = f := fun f hf => (hF f hf).1
  -- products of smaller weight close one after the other
  have ihw : ∀ (G : List (List Sig.GTerm)) {blk₀ : GDetailedTrace Sig} {t₀ : GState Sig},
      M.Ext acc t blk₀ t₀ → DerivedOnce (acc ++ blk₀) →
      (∀ F' ∈ G, pweight S acc F' < m ∧
        ∀ f ∈ F', registry.theory.normTerm f = f ∧ Known t f) →
      ∃ blk t', M.Ext acc t blk t' ∧ t₀.Le t' ∧ DerivedOnce (acc ++ blk) ∧
        ∀ F' ∈ G, Known t' (pval registry.theory S F') := by
    intro G
    induction G with
    | nil =>
        intro blk₀ t₀ he₀ honce₀ _
        exact ⟨blk₀, t₀, he₀, .refl t₀, honce₀, by simp⟩
    | cons F' G ihG =>
        intro blk₀ t₀ he₀ honce₀ hG
        obtain ⟨hw, hF'⟩ := hG F' (by simp)
        have hacc₀ := he₀.steps hacc
        obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih _ hw F' hacc₀ he₀.criterion honce₀
          (pweight_run_append blk₀ fun f hf => (known_iff hacc).mp (hF' f hf).2)
          (fun f hf => ⟨(hF' f hf).1, (hF' f hf).2.mono he₀.le.2⟩)
        obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc₀ honce₀ he₁
        obtain ⟨blk, t', he, hle, honce', hk⟩ := ihG (he₀.trans he₁')
          (by simpa [List.append_assoc] using honce₁) (fun F'' h => hG F'' (by simp [h]))
        refine ⟨blk, t', he, he₁'.le.trans hle, honce', fun F'' hF'' => ?_⟩
        rcases List.mem_cons.mp hF'' with rfl | h
        · exact (hk₁.mono hle₁.2).mono hle.2
        · exact hk F'' h
  by_cases hA : ∃ c ∈ F, ¬ IsRingAtom S c ∧ ¬ ReadableMult S acc c
  · -- a factor is replaced by its parts
    obtain ⟨c, hcF, hat, hrd⟩ := hA
    obtain ⟨hcn, hck⟩ := hF c hcF
    have hperm : F.Perm (c :: F.erase c) := List.perm_cons_erase hcF
    have hrest : ∀ f ∈ F.erase c, registry.theory.normTerm f = f ∧ Known t f :=
      fun f hf => hF f (List.mem_of_mem_erase hf)
    have hwF : m = 3 ^ kidx acc c + pweight S acc (F.erase c) := by
      rw [← hm, pweight_erase acc hcF, fweight_of_not hat]
    have hprodF : (F.map (den S)).prod =
        den S c * ((F.erase c).map (den S)).prod := by
      rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons]
    rcases mparts C hring hacc (M.deduction hnd) hck with h | h | ⟨g, args, hgR, hlen, hc, hargs⟩
    · exact absurd h hat
    · exact absurd h hrd
    have hargsn : ∀ a ∈ args, registry.theory.normTerm a = a := fun a ha => (hargs a ha).1
    -- a product: its arguments replace it
    have hprod : (args.map (den S)).prod = den S c → args.length ≤ 2 →
        ∃ blk t', M.Ext acc t blk t' ∧
          Known t' (pval registry.theory S F) := by
      intro hd hl
      obtain ⟨blk, t', he, hk⟩ := ih (pweight S acc (args ++ F.erase c))
        (by
          have := pweight_parts (S := S) hl (fun p hp => (hargs p hp).2.2)
          rw [pweight_append]
          omega)
        (args ++ F.erase c) hacc hnd honce rfl
        (by
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact ⟨(hargs f hf).1, (hargs f hf).2.1⟩
          · exact hrest f hf)
      refine ⟨blk, t', he, ?_⟩
      rw [hmod.pval_eq_of_den hFn (pval_normal _ S _)]
      · exact hk
      rw [hmod.den_pval _
        (fun f hf => (List.mem_append.mp hf).elim (hargsn f) (fun hf => (hrest f hf).1)),
        List.map_append, List.prod_append, hd, hprodF]
    -- a sum: one product per summand, then their sum
    have hsum : ∀ Q : List (Bool × Sig.GTerm), (∀ q ∈ Q, q.2 ∈ args) →
        (Q.map (RingCarrier.sden S)).sum = den S c →
        ∃ blk t', M.Ext acc t blk t' ∧
          Known t' (pval registry.theory S F) := by
      intro Q hQ hd
      obtain ⟨blk, t', he, -, honce', hk⟩ := ihw (Q.map fun q => q.2 :: F.erase c)
        (M.refl hnd t) (by simpa using honce)
        (by
          intro F' hF'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hF'
          have hqa := hargs q.2 (hQ q hq)
          refine ⟨?_, fun f hf => ?_⟩
          · rw [pweight_cons]
            have := fweight_le (S := S) acc q.2
            have : 3 ^ kidx acc q.2 < 3 ^ kidx acc c :=
              Nat.pow_lt_pow_right (by decide) hqa.2.2
            omega
          · rcases List.mem_cons.mp hf with rfl | hf
            · exact ⟨hqa.1, hqa.2.1⟩
            · exact hrest f hf)
      have hQn : ∀ e ∈ Q.map (fun q => (q.1, pval registry.theory S (q.2 :: F.erase c))),
          registry.theory.normTerm e.2 = e.2 := by
        intro e he
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp he
        exact pval_normal _ S _
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.sumCloses_of_add hmod.toGroup hsyms hns hadd
        (Q.map fun q => (q.1, pval registry.theory S (q.2 :: F.erase c))) (he.steps hacc)
        he.criterion honce'
        (by
          intro e he'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he'
          exact ⟨pval_normal _ S _, hk _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩)
      refine ⟨blk ++ blk₂, t₂, he.trans he₂, ?_⟩
      rw [hmod.pval_eq_of_den hFn (sval_normal hmod.toGroup hQn)]
      · exact hk₂
      rw [hmod.den_sval _ hQn, hprodF, ← hd, ← List.sum_map_mul_right, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      have hqn : ∀ f ∈ q.2 :: F.erase c, registry.theory.normTerm f = f := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact (hargs _ (hQ q hq)).1
        · exact (hrest f hf).1
      simp only [Function.comp_def, RingCarrier.sden]
      rw [hmod.den_pval _ hqn, List.map_cons, List.prod_cons]
      split <;> ring
    rcases hgR with rfl | rfl | rfl | rfl | rfl
    · -- `add`
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
      refine hsum [(true, x), (true, y)] (by simp) ?_
      rw [hc, hmod.den_add, hargsn x (by simp), hargsn y (by simp)]
      simp [RingCarrier.sden]
    · -- `neg`
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hneg)
      refine hsum [(false, x)] (by simp) ?_
      rw [hc, hmod.den_neg, hargsn x (by simp)]
      simp [RingCarrier.sden]
    · -- `zero`
      obtain rfl := List.length_eq_zero_iff.mp (hlen.trans hzer)
      refine hsum [] (by simp) ?_
      rw [hc, hmod.den_zero]
      simp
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
  · -- a factor readable at `mult` is read last
    obtain ⟨c, hcF, hat⟩ := hB
    obtain ⟨st, hst, hKD, hng, hnga⟩ := hA c hcF hat
    obtain ⟨hcn, hck⟩ := hF c hcF
    have hperm : F.Perm (c :: F.erase c) := List.perm_cons_erase hcF
    have hrest : ∀ f ∈ F.erase c, registry.theory.normTerm f = f ∧ Known t f :=
      fun f hf => hF f (List.mem_of_mem_erase hf)
    have hwF : m = 3 ^ kidx acc c + pweight S acc (F.erase c) := by
      rw [← hm, pweight_erase acc hcF, fweight_of_not hat]
    have h3 := three_pow_pos (kidx acc c)
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih _ (by omega) (F.erase c) hacc hnd honce rfl hrest
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.readLastAt hmult hmar (he₁'.steps hacc) he₁'.criterion
      honce₁ hcn (pval_normal _ S _) (onLayer_of_not_ringAtom hring hat) (List.mem_append_left _ hst) hKD
      (fun p hp hpg => by
        rcases (hns p hp).2 hpg with h | h <;> rw [h]
        · exact hng 0
        · exact hnga 0) (hck.mono he₁'.le.2) (hk₁.mono hle₁.2)
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rw [hmod.pval_eq_of_den hFn (hidem _)]
    · exact hk₂
    rw [hmod.den_mult, hcn, pval_normal, hmod.den_pval _ (fun f hf => (hrest f hf).1),
      (hperm.map _).prod_eq, List.map_cons, List.prod_cons]
  -- a product of ring atoms
  push Not at hB
  by_cases hF0 : F = []
  · subst hF0
    obtain ⟨blk, t', he, hk⟩ := Mode.closes_of_normal (M := M) (args := [])
      hacc hnd hone (by simp [honear]) (by simp) (normalApp_of_normal hmod.normTerm_one)
    exact ⟨blk, t', he, by rwa [pval_def]⟩
  obtain ⟨hp, hn⟩ := hmod.pval_atoms fun f hf => ⟨hFn f hf, hB f hf⟩
  rw [hp]
  refine C.combClosesAt hmult hmar hacc hnd _ ?_ hn fun x hx => ?_
  · intro h
    have := insertAll_length F []
    rw [h] at this
    exact hF0 (List.length_eq_zero_iff.mp (by simpa using this.symm))
  · exact (hF x (by simpa using mem_insertAll.mp hx)).2

include hmod hring hns in
/-- **The closure at `mult`**, given the closure at `add`. -/
theorem multCloses {M : Mode registry C.tests} (hadd : AddCloses registry S C M) {acc : GDetailedTrace Sig} {t : GState Sig}
    {args : List Sig.GTerm} (hacc : GSteps registry initialState acc t)
    (hnd : M.Inv acc) (honce : DerivedOnce acc)
    (hlen : args.length = Sig.funArity S.mult)
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) :
    M.Closes acc t S.mult args := by
  obtain ⟨hmar, -⟩ := arities_mult S
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hmar)
  have ha := (hargs a (by simp)).1
  have hb := (hargs b (by simp)).1
  obtain ⟨blk, t', he, hk⟩ := C.prodCloses hmod hring hns hadd _ [a, b] hacc hnd honce rfl hargs
  refine ⟨blk, t', he, ?_⟩
  have hd : den S (registry.theory.normTerm (.func S.mult [a, b])) =
      ([a, b].map (den S)).prod := by
    rw [hmod.den_mult, ha, hb]
    simp
  rwa [hmod.pval_eq_of_den (fun f hf => (hargs f hf).1)
    (registry.theory.normTerm_idempotent (.func S.mult [a, b])) hd] at hk

include hmod hring hns in
/-- **The core at `mult`**, given the closure at `add`. -/
theorem closureCoreSwapAt_mult (hadd : AddCloses registry S C (Mode.plain C.normal rfl)) :
    ClosureCoreSwapAt registry C.tests (· = S.mult) := by
  intro acc g args hg
  subst hg
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc)
    (g := S.mult) (args := args)
    (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
      args.length = Sig.funArity S.mult ∧
      ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
    (fun _ hacc ⟨hnd, honce, hlen, hargs⟩ => C.multCloses hmod hring hns hadd hacc hnd honce hlen hargs)
  exact ⟨blk, fun hacc hnd honce _ hlen hargs _ _ _ _ => hb _ hacc ⟨hnd, honce, hlen, hargs⟩⟩

include hmod hring hns in
/-- **The core at every symbol**, from the core at `add` and the core at the symbols other than
`add`, `neg`, `zero` and `mult`. -/
theorem closureCoreSwap_of_add (hadd : ClosureCoreSwapAt registry C.tests (· = S.add))
    (hcore : ClosureCoreSwapAt registry C.tests
      fun g => g ≠ S.add ∧ g ≠ S.neg ∧ g ≠ S.zero ∧ g ≠ S.mult) :
    ClosureCoreSwap registry C.tests := by
  have hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧
      C.normal.inT S.zero = true :=
    ⟨hring _ (.inl rfl), hring _ (.inr (.inl rfl)), hring _ (.inr (.inr (.inl rfl)))⟩
  refine C.closureCoreSwap_of_at hmod.toGroup hsyms (fun p hp => (hns p hp).1) ?_
  intro acc g args hg
  by_cases hga : g = S.add
  · exact hadd acc g args hga
  by_cases hgm : g = S.mult
  · exact C.closureCoreSwapAt_mult hmod hring hns (C.addCloses_of_core hsyms hadd) acc g args hgm
  exact hcore acc g args ⟨hga, hg.1, hg.2, hgm⟩

include hmod hring hns in
/-- **The criteria are a sound optimization, modulo the core at `add`, Gap 1's core at the
symbols other than the ring's (`exp`, `gmult` and the model's), and what is left of Gap 2's
core.** -/
theorem holds_iff_mult (heads : List (TransparentHead registry))
    (hadd : ClosureCoreSwapAt registry C.tests (· = S.add))
    (h₁ : ClosureCoreSwapAt registry C.tests
      fun g => g ≠ S.add ∧ g ≠ S.neg ∧ g ≠ S.zero ∧ g ≠ S.mult)
    (h₂ : OrderCoreRest registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl (C.closureCoreSwap_of_add hmod hring hns hadd h₁)))
        (orderGap_of_core C.normal rfl
          C.notFollowsOk
          (fun _ hg _ t keys => admits_one_comm hg t keys)
          (orderCore_of_rest C.normal rfl h₂)) h₃) :=
  C.holds_iff _ _ h₃ hb

include hmod hns in
/-- **The core at `add`.** -/
theorem addCore
    (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true) :
    ClosureCoreSwapAt registry C.tests (· = S.add) := by
  intro acc g args hg
  subst hg
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc)
    (g := S.add) (args := args)
    (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
      args.length = Sig.funArity S.add ∧
      ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
    (fun _ hacc ⟨hnd, honce, hlen, hargs⟩ =>
      C.addCloses hmod.toGroup hsyms (fun p hp => (hns p hp).1) (M := Mode.plain C.normal rfl) hacc hnd honce hlen hargs)
  exact ⟨blk, fun hacc hnd honce _ hlen hargs _ _ _ _ => hb _ hacc ⟨hnd, honce, hlen, hargs⟩⟩

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
