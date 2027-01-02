module

public import Tamalean.Metatheory.Theories.NormalForm.RingProduct
public import Tamalean.Metatheory.Theories.DHModule.Deduction
import Tamalean.Metatheory.Theories.DHModule.Polynomial

/-!
# The closures at `gmult` and `exp`

Normal forms of group elements are compared through their denotations in the free module
(`DHModule.gden`), which determine them (`gden_injective`).  Both closures are instances of the
closure of a **product of powers** (`prodPowCloses`), a list of known group elements with known
exponents: `gmult(a, b)` is the product of `a` and `b` with exponent `one` (`gmultCloses`),
`exp(b, e)` the product of the one power (`expCloses`).  The induction is on the weight
(`Σ 3^(when the run first knew it)` over the elements headed by `exp` or `gmult`) of the powers with
an exponent other than `one` (`gweightX`), then on twice that of all (`gweight`) plus the length.

* A power of `DH-neutral`, or with exponent `zero`, is dropped.
* An element with exponent `one` that the run has as `KD` from a step that is no deconstruction at
  `gmult` is read last.
* An element the run has only as `KU`, or as `KD` from deconstructions at `exp` or `gmult` alone,
  is replaced by its parts (`partsAt`): `gmult(x, y)` by the powers of `x` and `y`, `exp(x, p)` by
  the power of `x` with exponent `p * s` (the closure at `mult`).  For `s = one` the parts of
  `exp(x, p)` are a normal construction's, so `x` is a base and its power weighs nothing.
* Any other element headed by `exp` or `gmult` the run has as `KD` from a step that is no
  deconstruction at either, with an exponent other than `one`.  The run then knows its power
  (`Mode.closes_of_readable`), which replaces it, with exponent `one`.
* Powers of a base merge by the closure at `add`; powers of distinct bases are the comb of their
  factors.

The closures at `add` and `mult` are hypotheses, and the tests need only admit the deconstructions
at `exp` and `gmult`: where they refuse those at `add`, `neg` and `mult`, the two closures are those
of the sum invariant (`ClosureSum.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.DHModule.Symbols

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- The arities of `add`, `neg` and `zero`. -/
theorem arity : TSig.funArity S.add = 2 ∧ TSig.funArity S.neg = 1 ∧ TSig.funArity S.zero = 0 :=
  (Metatheory.Theories.NormalForm.ExpRingSyms.toGroupSyms S.toRing).arity

/-- The arities of `mult` and `one`. -/
theorem arity_mult : TSig.funArity S.mult = 2 ∧ TSig.funArity S.one = 0 :=
  Metatheory.Theories.NormalForm.ExpRingSyms.arity_mult S.toRing

/-- The arities of `exp`, `DH-neutral` and `gmult`. -/
theorem arity_exp :
    TSig.funArity S.exp = 2 ∧ TSig.funArity S.neutral = 0 ∧ TSig.funArity S.gmult = 2 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

end Tamalean.Engine.Theories.DHModule.Symbols

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

/-! ## The carrier computes the module -/

section Layers

variable {TSig : GTermSignature}

/-- A symbol of the module. -/
def ModSym (S : Symbols TSig) (f : TSig.FunSym) : Prop :=
  RingSym S.toRing f ∨ f = S.exp ∨ f = S.neutral ∨ f = S.gmult

/-- **A rewrite theory over the module** at `S`: at the module's symbols, which are symbols of
its theory, it normalizes as the module does, at `gmult` on the module's normal forms, and `exp` is
not associative-commutative. -/
structure OverAll (R : RTheory TSig) (S : Symbols TSig) : Prop where
  topOff : ∀ f args, ModSym S f → f ≠ S.gmult → R.top f args = top S f args
  topGmult : ∀ args, (∀ a ∈ args, Canon (top S) a) → R.top S.gmult args = top S S.gmult args
  inTheory : ∀ f, ModSym S f → R.isOpaque f = false
  expFree : R.ac.declFor S.exp = none

/-- **The module's table is over the module**: the engine's normalizer is the table's away from
`gmult` (`top_eq_off`), and at `gmult` on normal forms (`top_eq_of_canon`). -/
theorem table_overAll [Destructors TSig] (S : Symbols TSig) : OverAll (NormalizedEquationalTheory.rtheory S) S where
  topOff f args _ hg := (top_eq_off S f args fun h => hg h.1).symm
  topGmult args h := (top_eq_of_canon S S.gmult args h).symm
  inTheory f hf := by
    rcases hf with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_add S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_neg S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_zero S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_mult S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_one S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_exp S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_neutral S)
    · exact SymbolNormalizer.isOpaque_of_lookup (lookup_gmult S)
  expFree := by
    have h := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    show (perSymbol S).acSpec.declFor S.exp = none
    rw [← acSpec_eq]
    simpa [AC.ACSpec.declFor, acSpec] using
      ⟨h.1.2.2.2.2.1, h.2.2.2.1.2.1, Ne.symm h.2.2.2.2.2.1.2⟩

/-- The layer of a model's equations keeps the module. -/
theorem OverAll.withDestructors {R : RTheory TSig} {S : Symbols TSig} (h : OverAll R S)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R) :
    OverAll (RTheory.withDestructors R D hc hd) S where
  topOff f args hf hg := by
    show destrTop R D f args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory f hf))]
    exact h.topOff f args hf hg
  topGmult args ha := by
    show destrTop R D S.gmult args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory S.gmult (.inr (.inr (.inr rfl)))))]
    exact h.topGmult args ha
  inTheory f hf := by simp [RTheory.withDestructors, destrOpaque, h.inTheory f hf]
  expFree := h.expFree

/-- At a symbol of the module, on the module's normal forms, the theory normalizes as the
module does. -/
theorem OverAll.top {R : RTheory TSig} {S : Symbols TSig} (h : OverAll R S) {f : TSig.FunSym}
    (hf : ModSym S f) {args : List (GTerm TSig)} (ha : ∀ a ∈ args, Canon (top S) a) :
    R.top f args = top S f args := by
  by_cases hg : f = S.gmult
  · subst hg; exact h.topGmult args ha
  · exact h.topOff f args hf hg

end Layers

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the module**: it is a rewrite theory's over it. -/
def FullCarrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) : Prop :=
  ∃ R : RTheory Sig.toGTermSignature, T = GTheory.ofRTheory R ∧ OverAll R S

/-- The module's carrier with a layer of the model's equations computes the module. -/
theorem FullCarrier.of_carrier {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
    {D : DestructorRules Sig.toGTermSignature}
    {hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory S)}
    (hT : T = NormalizedEquationalTheory.carrier S D hd) : FullCarrier T S :=
  ⟨_, hT, (table_overAll S).withDestructors _ _ _⟩

namespace FullCarrier

open Tamalean.Metatheory.Theories.ExpRing (den)

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} (h : FullCarrier T S)
include h

/-- **It computes the exponents' ring**, so also its additive group (`RingCarrier.toGroup`). -/
theorem toRing : RingCarrier T S.toRing := by
  obtain ⟨R, rfl, hR⟩ := h
  have o := ringOps S
  exact ⟨R, rfl,
    { add := fun a b => (hR.topOff _ _ (.inl (.inl rfl)) S.gmult_ne_add.symm).trans (o.add a b)
      neg := fun a => (hR.topOff _ _ (.inl (.inr (.inl rfl))) S.gmult_ne_neg.symm).trans (o.neg a)
      mult := fun a b => (hR.topOff _ _ (.inl (.inr (.inr (.inr (.inl rfl)))))
        S.gmult_ne_mult.symm).trans (o.mult a b)
      zero := (hR.topOff _ _ (.inl (.inr (.inr (.inl rfl)))) S.gmult_ne_zero.symm).trans o.zero
      one := (hR.topOff _ _ (.inl (.inr (.inr (.inr (.inr rfl)))))
        S.gmult_ne_one.symm).trans o.one }⟩

/-- A normal form is canonical for the module's constructor. -/
private theorem canon {t : Sig.GTerm} (ht : T.normTerm t = t) : Canon (top S) t := by
  obtain ⟨R, hT, hR⟩ := h
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      have hsub : ∀ a ∈ args, T.normTerm a = a := fun a ha =>
        T.subtermNormal _ _ ht (.func ha (.refl a))
      refine canon_func.mpr ⟨fun a ha => ih a ha (hsub a ha), ?_⟩
      have h1 : R.top f args = .func f args := by
        have h2 : T.normTerm (.func f args) = R.top f (args.map T.normTerm) := by
          subst hT
          show norm R.top _ = _
          rw [norm_func]
          rfl
        rw [(List.map_congr_left hsub).trans (List.map_id args)] at h2
        exact h2.symm.trans ht
      by_cases hf : ModSym S f
      · rwa [← hR.top hf fun a ha => ih a ha (hsub a ha)]
      · simp only [ModSym, RingSym, not_or] at hf
        exact top_id S f args (by tauto) (by tauto)

/-- At a symbol of the module, the normal form of an application of normal forms is the module's
constructor's. -/
theorem normTerm_mod {f : Sig.FunSym} (hf : ModSym S f) {args : List Sig.GTerm}
    (hargs : ∀ a ∈ args, T.normTerm a = a) :
    T.normTerm (.func f args) = top S f args := by
  have hc : ∀ a ∈ args, Canon (top S) a := fun a ha => h.canon (hargs a ha)
  obtain ⟨R, hT, hR⟩ := h
  have h2 : T.normTerm (.func f args) = R.top f (args.map T.normTerm) := by
    subst hT
    show norm R.top _ = _
    rw [norm_func]
    rfl
  rw [h2, (List.map_congr_left hargs).trans (List.map_id args), hR.top hf hc]

private theorem isGrp {t : Sig.GTerm} (ht : T.normTerm t = t) : IsGrp S t :=
  isGrp_of_canon S (h.canon ht)

theorem isPoly {t : Sig.GTerm} (ht : T.normTerm t = t) :
    ExpRing.IsPoly S.toRing (top S) t :=
  isPoly_of_canon S (h.canon ht)

/-- `exp` is the scalar action. -/
private theorem gden_exp {b e : Sig.GTerm} (hb : T.normTerm b = b) (he : T.normTerm e = e) :
    gden S (T.normTerm (.func S.exp [b, e])) = den S.toRing e • gden S b := by
  rw [h.normTerm_mod (.inr (.inl rfl)) (by simp [hb, he]), top_exp]
  exact gden_expTop (h.isGrp hb) (h.isPoly he)

/-- `gmult` is the sum. -/
private theorem gden_gmult {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    gden S (T.normTerm (.func S.gmult [a, b])) = gden S a + gden S b := by
  rw [h.normTerm_mod (.inr (.inr (.inr rfl))) (by simp [ha, hb]), top_gmult]
  exact gden_gmultTop (h.isGrp ha) (h.isGrp hb)

/-- `mult` multiplies the polynomials. -/
private theorem den_mult {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    den S.toRing (T.normTerm (.func S.mult [a, b])) = den S.toRing a * den S.toRing b := by
  rw [h.normTerm_mod (f := S.mult) (.inl (.inr (.inr (.inr (.inl rfl))))) (by simp [ha, hb]),
    top_mult]
  exact ExpRing.den_rmul (h.isPoly ha) (h.isPoly hb)

theorem normTerm_neutral : T.normTerm (.func S.neutral []) = .func S.neutral [] := by
  rw [h.normTerm_mod (.inr (.inr (.inl rfl))) (by simp)]
  rfl

/-- **Group normal forms are determined by their denotations.** -/
private theorem eq_of_gden {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hd : gden S s = gden S t) : s = t :=
  gden_injective (h.isGrp hs) (h.isGrp ht) hd

/-- The normal form of `exp(b, e)`, for a base `b` and an exponent other than `zero` and `one`,
is the application itself. -/
private theorem normTerm_exp_base {b e : Sig.GTerm} (hb : T.normTerm b = b)
    (he : T.normTerm e = e) (hg : ¬ Spine.IsApp S.gmult b) (hx : ¬ Spine.IsApp S.exp b)
    (hn : b ≠ .func S.neutral []) (h0 : e ≠ .func S.zero []) (h1 : e ≠ .func S.one []) :
    T.normTerm (.func S.exp [b, e]) = .func S.exp [b, e] := by
  rw [h.normTerm_mod (.inr (.inl rfl)) (by simp [hb, he])]
  exact (canon_func.mp (canon_exp_base ⟨h.canon hb, hg, hx, hn⟩ (h.canon he) h0 h1)).2

end FullCarrier

/-! ## Products of powers -/

section Products

open Tamalean.Metatheory.Theories.ExpRing (den)

/-- The product of a list of powers. -/
def powExpr (S : Symbols Sig.toGTermSignature) : List (Sig.GTerm × Sig.GTerm) → Sig.GTerm
  | [] => .func S.neutral []
  | e :: L => .func S.gmult [.func S.exp [e.1, e.2], powExpr S L]

/-- **The product of a list of powers**, each a group element and its exponent: the normal form
of its expression. -/
@[irreducible] def powVal (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) : Sig.GTerm :=
  T.normTerm (powExpr S L)

theorem powVal_def (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) : powVal T S L = T.normTerm (powExpr S L) := by
  unfold powVal
  rfl

theorem powVal_normal (T : GTheory Sig) (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) : T.normTerm (powVal T S L) = powVal T S L := by
  rw [powVal_def, T.normTerm_idempotent]

theorem normal_cons {T : GTheory Sig} {a b : Sig.GTerm} (ha : T.normTerm a = a)
    (hb : T.normTerm b = b) {L : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) :
    ∀ e ∈ (a, b) :: L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨ha, hb⟩
  · exact hL e he

/-- A term headed by `exp` or `gmult`. -/
def IsGApp (S : Symbols Sig.toGTermSignature) (u : Sig.GTerm) : Prop :=
  Spine.IsApp S.exp u ∨ Spine.IsApp S.gmult u

/-- A term headed by `exp` or `gmult` is on the layer. -/
theorem IsGApp.onLayer {S : Symbols Sig.toGTermSignature} {inT : Sig.FunSym → Bool}
    (hexp : inT S.exp = true) (hgm : inT S.gmult = true) {u : Sig.GTerm} (h : IsGApp S u) :
    onLayer inT u = true := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> assumption

variable {S : Symbols Sig.toGTermSignature}

variable (S) in
/-- The weight of the powers of terms headed by `exp` or `gmult`. -/
noncomputable def gweight (acc : GDetailedTrace Sig) (L : List (Sig.GTerm × Sig.GTerm)) : Nat :=
  weight (fun e => IsGApp S e.1) Prod.fst acc L

variable (S) in
/-- The weight of those with an exponent other than `one`. -/
noncomputable def gweightX (acc : GDetailedTrace Sig) (L : List (Sig.GTerm × Sig.GTerm)) : Nat :=
  weight (fun e => IsGApp S e.1 ∧ e.2 ≠ .func S.one []) Prod.fst acc L

omit [Destructors Sig.toGTermSignature] in
/-- Distinct elements, when no element of the list is that of a later one. -/
theorem nodup_fst {L : List (Sig.GTerm × Sig.GTerm)}
    (h : ∀ e ∈ L, ∀ e' ∈ L.erase e, e'.1 ≠ e.1) : (L.map Prod.fst).Nodup := by
  induction L with
  | nil => simp
  | cons e L ih =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih fun x hx x' hx' => ?_⟩
      · obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
        exact h e (by simp) e' (by simpa using he') heq
      · exact h x (List.mem_cons_of_mem _ hx) x'
          (((List.sublist_cons_self e L).erase x).subset hx')

/-- The denotation of a list of powers. -/
private noncomputable def gsum (S : Symbols Sig.toGTermSignature)
    (L : List (Sig.GTerm × Sig.GTerm)) :=
  (L.map fun e => den S.toRing e.2 • gden S e.1).sum

omit [Destructors Sig.toGTermSignature] in
private theorem gsum_cons (e : Sig.GTerm × Sig.GTerm) (L : List (Sig.GTerm × Sig.GTerm)) :
    gsum S (e :: L) = den S.toRing e.2 • gden S e.1 + gsum S L := by
  simp [gsum]

omit [Destructors Sig.toGTermSignature] in
private theorem gsum_perm {L L' : List (Sig.GTerm × Sig.GTerm)} (h : L.Perm L') :
    gsum S L = gsum S L' :=
  (h.map _).sum_eq

end Products

namespace FullCarrier

open Tamalean.Metatheory.Theories.ExpRing (den)
open Tamalean.Engine.Theories.Xor (encode)

variable {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} (h : FullCarrier T S)
include h

/-- **The denotation of a product of powers.** -/
private theorem gden_powVal : ∀ (L : List (Sig.GTerm × Sig.GTerm)),
    (∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) → gden S (powVal T S L) = gsum S L
  | [], _ => by rw [powVal_def, powExpr, h.normTerm_neutral, gden_neutral]; rfl
  | e :: L, hL => by
      obtain ⟨h1, h2⟩ := hL e (by simp)
      rw [powVal_def, powExpr, T.normFunc_congr S.gmult _
          [T.normTerm (.func S.exp [e.1, e.2]), T.normTerm (powExpr S L)]
          (by simp [T.normTerm_idempotent]),
        h.gden_gmult (T.normTerm_idempotent _) (T.normTerm_idempotent _), h.gden_exp h1 h2,
        ← powVal_def, gden_powVal L (fun e' he' => hL e' (by simp [he'])), gsum_cons]

private theorem powVal_eq_of {L : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) {u : Sig.GTerm}
    (hu : T.normTerm u = u) (hd : gsum S L = gden S u) : powVal T S L = u :=
  h.eq_of_gden (powVal_normal T S L) hu (by rw [h.gden_powVal L hL, hd])

private theorem powVal_eq {L L' : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2)
    (hL' : ∀ e ∈ L', T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) (hd : gsum S L = gsum S L') :
    powVal T S L = powVal T S L' :=
  h.powVal_eq_of hL (powVal_normal T S L') (by rw [h.gden_powVal L' hL', hd])

/-- The product of a permutation of the powers. -/
theorem powVal_perm {L L' : List (Sig.GTerm × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.1 = e.1 ∧ T.normTerm e.2 = e.2) (hp : L.Perm L') :
    powVal T S L = powVal T S L' :=
  h.powVal_eq hL (fun e he => hL e (hp.symm.subset he)) (gsum_perm hp)

private theorem den_add {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    den S.toRing (T.normTerm (.func S.add [a, b])) = den S.toRing a + den S.toRing b := by
  rw [h.normTerm_mod (f := S.add) (.inl (.inl rfl)) (by simp [ha, hb]), top_add]
  exact den_gmul' a b

theorem normTerm_one : T.normTerm (.func S.one []) = .func S.one [] :=
  h.toRing.normTerm_one

omit [Destructors Sig.toGTermSignature] h in
/-- A base denotes itself at coefficient `1`. -/
private theorem gden_base {b : Sig.GTerm} (hb : ¬ IsGApp S b) (hn : b ≠ .func S.neutral []) :
    gden S b = Finsupp.single b 1 := by
  have hx : ¬ Spine.IsApp S.exp b := fun h => hb (.inl h)
  rw [gden, ACU.xflat_atom ⟨fun h => hb (.inr h), hn⟩, List.map_singleton, List.sum_singleton,
    fden, fbase_of_not hx, fexp_of_not hx, den_one']

/-- `exp` is no symbol the canonical arrangement reorders. -/
theorem acCanon_exp {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    T.acCanon (.func S.exp [a, b]) = .func S.exp [a, b] := by
  have ha' := T.acCanon_law.normal a
  have hb' := T.acCanon_law.normal b
  rw [ha] at ha'
  rw [hb] at hb'
  obtain ⟨R, rfl, hR⟩ := h
  show AC.acNorm R.ac _ = _
  rw [AC.acNorm_func_id R.ac S.exp [a, b] (.inl hR.expFree)]
  simp only [List.map_cons, List.map_nil]
  rw [show AC.acNorm R.ac a = a from ha', show AC.acNorm R.ac b = b from hb']

/-- **A power of an application of `exp` or `gmult` is no normal form**: a group normal form
headed by `exp` is a factor over a base. -/
theorem exp_not_normal {u s : Sig.GTerm} (hu : IsGApp S u)
    (hn : T.normTerm (.func S.exp [u, s]) = .func S.exp [u, s]) : False := by
  obtain ⟨L, -, hL, -, hL'⟩ := h.isGrp hn
  match L, hL, hL' with
  | [], _, hL' =>
      simp only [encode, Tamalean.Engine.Theories.Xor.zeroT, GTerm.func.injEq] at hL'
      exact S.exp_ne_neutral hL'.1
  | [f], hL, hL' =>
      obtain ⟨b, p, hb, -, -, rfl⟩ := hL f (by simp)
      simp only [encode, Spine.rebuild, List.foldl_nil] at hL'
      unfold mkF at hL'
      split at hL'
      · exact hb.2.2.1 ⟨u, s, hL'.symm⟩
      · obtain ⟨rfl, -⟩ : u = b ∧ s = p := by simpa using hL'
        rcases hu with hu | hu
        · exact hb.2.2.1 hu
        · exact hb.2.1 hu
  | f :: g :: L, _, hL' =>
      rw [← List.dropLast_append_getLast (List.cons_ne_nil g L), ← List.cons_append,
        DHGroup.encode_append_one (List.cons_ne_nil _ _)] at hL'
      exact S.gmult_ne_exp (GTerm.func.inj hL').1.symm

end FullCarrier

/-! ## The closures at `gmult` and `exp` -/

namespace DeductionLocal

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionLocal registry S) {D D₀ : TheoryDeduction Sig}
  (hmod : FullCarrier registry.theory S)
  (hring : ∀ f, RingSym S.toRing f → C.inT f = true)
  (hgrp : C.inT S.exp = true ∧ C.inT S.neutral = true ∧ C.inT S.gmult = true)
  (hD : C.AdmitsAt (fun g => g = S.exp ∨ g = S.gmult) D₀)
  (hns : ∀ p ∈ D₀.notFollows, (p.2 = S.exp → p.1 = S.exp ∨ p.1 = S.gmult) ∧
    (p.2 = S.gmult → p.1 = S.gmult))

open Tamalean.Engine.Theories.Xor (encode) in
include hmod hring hgrp hD hns in
/-- **The closure of a product of powers**, from those at `add` and `mult`: by induction on the
weight of the powers with an exponent other than `one`, then on twice that of all plus the list's
length. -/
theorem prodPowCloses {M : Mode registry D D₀} (hadd : M.ClosesAt S.add)
    (hmult : M.ClosesAt S.mult) :
    ∀ (a m : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} {L : List (Sig.GTerm × Sig.GTerm)},
      gweightX S acc L = a → 2 * gweight S acc L + L.length = m →
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      (∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
        Known t e.1 ∧ Known t e.2) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L) := by
  obtain ⟨hexp, hneu, hgmT⟩ := hgrp
  obtain ⟨hxar, hnar, hgar⟩ := S.arity_exp
  obtain ⟨hmar, honear⟩ := S.arity_mult
  have hadar : Sig.funArity S.add = 2 := S.arity.1
  have hidem := registry.theory.normTerm_idempotent
  have hone := hmod.normTerm_one
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro acc t L ha hm hacc hnd honce hL
  subst ha hm
  have ih : ∀ {acc' : GDetailedTrace Sig} {t' : GState Sig} {L' : List (Sig.GTerm × Sig.GTerm)},
      (gweightX S acc' L' < gweightX S acc L ∨ gweightX S acc' L' = gweightX S acc L ∧
        2 * gweight S acc' L' + L'.length < 2 * gweight S acc L + L.length) →
      GSteps registry initialState acc' t' → M.Inv acc' → DerivedOnce acc' →
      (∀ e ∈ L', registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 ∧
        Known t' e.1 ∧ Known t' e.2) →
      ∃ blk t'', M.Ext acc' t' blk t'' ∧ Known t'' (powVal registry.theory S L') := by
    rintro acc' t' L' (h | ⟨h, h'⟩)
    · exact iha _ h _ rfl rfl
    · exact ihm _ h' h rfl
  have hLn : ∀ e ∈ L, registry.theory.normTerm e.1 = e.1 ∧ registry.theory.normTerm e.2 = e.2 :=
    fun e he => ⟨(hL e he).1, (hL e he).2.1⟩
  have hperm : ∀ {L' : List (Sig.GTerm × Sig.GTerm)}, L.Perm L' →
      (∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L')) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (powVal registry.theory S L) := by
    rintro L' hp ⟨blk, t', he, hk⟩
    exact ⟨blk, t', he, by rwa [hmod.powVal_perm hLn hp]⟩
  -- the powers after one of them, in a run that goes on
  have hrest : ∀ e ∈ L, ∀ {blk t₁}, M.Ext acc t blk t₁ →
      ∀ x ∈ L.erase e, registry.theory.normTerm x.1 = x.1 ∧
        registry.theory.normTerm x.2 = x.2 ∧ Known t₁ x.1 ∧ Known t₁ x.2 := by
    intro e _ blk t₁ he₁ x hx
    obtain ⟨h1, h2, h3, h4⟩ := hL x (List.erase_subset hx)
    exact ⟨h1, h2, h3.mono he₁.le.2, h4.mono he₁.le.2⟩
  have hrestN : ∀ e ∈ L, ∀ x ∈ L.erase e,
      registry.theory.normTerm x.1 = x.1 ∧ registry.theory.normTerm x.2 = x.2 :=
    fun _ _ x hx => hLn x (List.erase_subset hx)
  have hrestK : ∀ e ∈ L, ∀ x ∈ L.erase e, knownIn acc x.1 = true :=
    fun _ _ x hx => (known_iff hacc).mp (hL x (List.erase_subset hx)).2.2.1
  have hlen : ∀ e ∈ L, L.length = (L.erase e).length + 1 := fun e he => by
    rw [(List.perm_cons_erase he).length_eq, List.length_cons]
  -- dropping a power lowers the measure
  have hdrop : ∀ e ∈ L, gweightX S acc (L.erase e) < gweightX S acc L ∨
      gweightX S acc (L.erase e) = gweightX S acc L ∧
        2 * gweight S acc (L.erase e) + (L.erase e).length < 2 * gweight S acc L + L.length :=
    fun e he => (Nat.lt_or_eq_of_le (weight_erase_le he)).imp_right fun h => ⟨h, by
      rw [hlen e he]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 (weight_erase_le he))
        (Nat.lt_succ_self _)⟩
  -- a power of `DH-neutral` or with exponent `zero`: dropped
  by_cases hA : ∃ e ∈ L, e.1 = .func S.neutral [] ∨ e.2 = .func S.zero []
  · obtain ⟨⟨a, b⟩, he, h0⟩ := hA
    refine hperm (List.perm_cons_erase he) ?_
    obtain ⟨blk, t', he', hk⟩ := ih (hdrop _ he) hacc hnd honce (hrest _ he (M.refl hnd t))
    refine ⟨blk, t', he', ?_⟩
    rwa [hmod.powVal_eq (hrestN _ he) (normal_cons (hLn _ he).1 (hLn _ he).2 (hrestN _ he)) (by
      rw [gsum_cons]
      rcases h0 with h0 | h0
      · rw [h0, gden_neutral, smul_zero, zero_add]
      · rw [h0, den_zero', zero_smul, zero_add])] at hk
  push Not at hA
  -- an element with exponent `one` readable at `gmult`: read last
  by_cases hO : ∃ e ∈ L, IsGApp S e.1 ∧ e.2 = .func S.one [] ∧ ReadableAt (· = S.gmult) acc e.1
  · obtain ⟨⟨u, s⟩, he, hu, hs1, hR⟩ := hO
    dsimp only at hu hs1 hR
    subst hs1
    obtain ⟨hun, hsn, hku, -⟩ := hL _ he
    dsimp only at hun hsn hku
    refine hperm (List.perm_cons_erase he) ?_
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih (hdrop _ he) hacc hnd honce (hrest _ he (M.refl hnd t))
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    have hon : onLayer C.inT u = true := hu.onLayer hexp hgmT
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_readable (M := M) (c := u)
      (r := [powVal registry.theory S (L.erase (u, _))]) C.split (hD.inT _ hgmT) (he₁'.steps hacc)
      he₁'.criterion honce₁ (by simp [hgar])
      (by simpa using ⟨⟨hun, hku.mono he₁'.le.2⟩, powVal_normal _ _ _, hk₁.mono hle₁.2⟩)
      (hD.admits (.inr rfl) hon) (hR.append _) fun p hp => (hns p hp).2
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rwa [← hmod.powVal_eq_of (normal_cons hun hsn (hrestN _ he)) (hidem _) (by
      rw [hmod.gden_gmult hun (powVal_normal _ _ _), hmod.gden_powVal _ (hrestN _ he), gsum_cons,
        den_one', one_smul])] at hk₂
  push Not at hO
  -- an element readable at neither `exp` nor `gmult`: its parts
  by_cases hB : ∃ e ∈ L, IsGApp S e.1 ∧
      ¬ ReadableAt (fun g => g = S.exp ∨ g = S.gmult) acc e.1
  · obtain ⟨⟨u, s⟩, he, hu, hnr⟩ := hB
    dsimp only at hu hnr
    obtain ⟨hun, hsn, hku, hks⟩ := hL _ he
    dsimp only at hun hsn hku hks
    refine hperm (List.perm_cons_erase he) ?_
    -- at most two powers of terms the run knew before `u` replace it
    have hparts : ∀ P : List (Sig.GTerm × Sig.GTerm), P.length ≤ 2 →
        (∀ e ∈ P, kidx acc e.1 < kidx acc u) →
        (s = .func S.one [] → ∀ e ∈ P, ¬ (IsGApp S e.1 ∧ e.2 ≠ .func S.one [])) →
        gweightX S acc (P ++ L.erase (u, s)) < gweightX S acc L ∨
          gweightX S acc (P ++ L.erase (u, s)) = gweightX S acc L ∧
            2 * gweight S acc (P ++ L.erase (u, s)) + (P ++ L.erase (u, s)).length <
              2 * gweight S acc L + L.length := by
      intro P hl hlt hP
      have hw := weight_parts (P := fun e => IsGApp S e.1) hl hlt
      unfold gweightX gweight
      rw [weight_append, weight_append, List.length_append, hlen _ he,
        weight_erase_of (L := L) (P := fun e => IsGApp S e.1) he hu]
      by_cases hs1 : s = .func S.one []
      · rw [weight_eq_zero (hP hs1), weight_erase_of_not (L := L) he fun h => h.2 hs1]
        exact .inr ⟨Nat.zero_add _, by dsimp only; omega⟩
      · rw [weight_erase_of (L := L) he ⟨hu, hs1⟩]
        exact .inl (Nat.add_lt_add_right (weight_parts hl hlt) _)
    obtain ⟨g, args, hg, hlg, hbu, hargs', hsrc⟩ := ((partsAt C.split C.payload hD.normal
      (fun g hg => hD.inT g (by rcases hg with rfl | rfl <;> assumption)) hacc hnd hku).resolve_left
        fun h => hu.elim (fun ⟨_, _, e⟩ => h _ _ (.inl rfl) e)
          fun ⟨_, _, e⟩ => h _ _ (.inr rfl) e).resolve_left hnr
    rcases hg with rfl | rfl
    · -- `u = exp(x, p)`: the power of `x` with exponent `p * s`
      obtain ⟨x, p, rfl⟩ := List.length_eq_two.mp (hlg.trans hxar)
      obtain ⟨hxn, hxk, hxlt⟩ := hargs' x (by simp)
      obtain ⟨hpn, hpk, -⟩ := hargs' p (by simp)
      -- with exponent `one`, the parts are those of a normal construction, over a base
      have hxg : s = .func S.one [] → ¬ IsGApp S x := by
        intro hs1 hx
        rcases hsrc with hN | hR
        · exact hmod.exp_not_normal hx (hN.trans (hmod.acCanon_exp hxn hpn))
        · exact hO _ he hu hs1 (hR.mono (by rintro _ rfl; exact S.gmult_ne_exp))
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hmult (args := [p, s]) hacc hnd honce (by simp [hmar])
        (by simpa using ⟨⟨hpn, hpk⟩, hsn, hks⟩)
      obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
      have hkn : ∀ y ∈ (x, registry.theory.normTerm (.func S.mult [p, s])) :: L.erase (u, s),
          knownIn acc y.1 = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (known_iff hacc).mp hxk
        · exact hrestK _ he y hy
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
        (by
          unfold gweightX gweight
          rw [weight_run_append hkn, weight_run_append hkn]
          exact hparts [_] (by simp) (by simpa using hxlt) fun hs1 => by simp [hxg hs1])
        (he₁'.steps hacc) he₁'.criterion honce₁
        (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hxn, hidem _, hxk.mono he₁'.le.2, hk₁.mono hle₁.2⟩
          · exact hrest _ he he₁' y hy)
      refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
      rwa [hmod.powVal_eq (normal_cons hxn (hidem _) (hrestN _ he))
        (normal_cons hun hsn (hrestN _ he)) (by
          rw [gsum_cons, gsum_cons, hbu, hmod.gden_exp hxn hpn, hmod.den_mult hpn hsn, smul_smul,
            mul_comm])] at hk₂
    · -- `u = gmult(x, y)`: the powers of `x` and `y` with exponent `s`
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlg.trans hgar)
      obtain ⟨hxn, hxk, hxlt⟩ := hargs' x (by simp)
      obtain ⟨hyn, hyk, hylt⟩ := hargs' y (by simp)
      obtain ⟨blk, t', he', hk⟩ := ih
        (hparts [(x, s), (y, s)] (by simp) (by simpa using ⟨hxlt, hylt⟩) fun hs1 => by simp [hs1])
        (L' := (x, s) :: (y, s) :: L.erase (u, s)) hacc hnd honce
        (by
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact ⟨hxn, hsn, hxk, hks⟩
          · exact ⟨hyn, hsn, hyk, hks⟩
          · exact hrest _ he (M.refl hnd t) z hz)
      refine ⟨blk, t', he', ?_⟩
      rwa [hmod.powVal_eq (normal_cons hxn hsn (normal_cons hyn hsn (hrestN _ he)))
        (normal_cons hun hsn (hrestN _ he)) (by
          rw [gsum_cons, gsum_cons, gsum_cons, hbu, hmod.gden_gmult hxn hyn, smul_add,
            add_assoc])] at hk
  push Not at hB
  by_cases hC : ∃ e ∈ L, IsGApp S e.1
  · -- an element readable at both, so with an exponent other than `one`: its power replaces it,
    -- with exponent `one`
    obtain ⟨⟨u, s⟩, he, hu⟩ := hC
    obtain ⟨hun, hsn, hku, hks⟩ := hL _ he
    have hs1 : s ≠ .func S.one [] := fun hs1 =>
      hO _ he hu hs1 ((hB _ he hu).mono fun _ => .inr)
    dsimp only at hu hun hsn hku hks
    refine hperm (List.perm_cons_erase he) ?_
    have hon : onLayer C.inT u = true := hu.onLayer hexp hgmT
    obtain ⟨blk₀, t₀, he₀, hk₀⟩ := Mode.closes_of_readable (M := M) (r := [s]) C.split
      (hD.inT _ hexp) hacc hnd honce (by simp [hxar]) (by simpa using ⟨⟨hun, hku⟩, hsn, hks⟩)
      (hD.admits (.inl rfl) hon) (hB _ he hu) fun p hp => (hns p hp).1
    obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
    have hacc₀ := he₀'.steps hacc
    obtain ⟨blkO, tO, heO, hkO⟩ := C.constCloses (hring _ (.inr (.inr (.inr (.inr rfl))))) honear
      hD.toSameConstructions hacc₀ he₀'.criterion hone
    obtain ⟨blkO', tO', heO', hleO, honceO⟩ := M.filter hacc₀ honce₀ heO
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
      (L' := (registry.theory.normTerm (.func S.exp [u, s]), .func S.one []) :: L.erase (u, s))
      (by
        refine .inl ?_
        unfold gweightX
        rw [weight_cons_of_not fun h => h.2 rfl, List.append_assoc,
          weight_run_append (hrestK _ he), weight_erase_of (L := L) he ⟨hu, hs1⟩]
        exact Nat.lt_add_of_pos_left (Nat.pow_pos (by norm_num)))
      (heO'.steps hacc₀) heO'.criterion honceO
      (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hidem _, hone, (hk₀.mono hle₀.2).mono heO'.le.2, hkO.mono hleO.2⟩
        · exact hrest _ he (he₀'.trans heO') y hy)
    refine ⟨blk₀' ++ (blkO' ++ blk₂), t₂, he₀'.trans (heO'.trans he₂), ?_⟩
    rwa [hmod.powVal_eq (normal_cons (hidem _) hone (hrestN _ he))
      (normal_cons hun hsn (hrestN _ he)) (by
        rw [gsum_cons, gsum_cons, den_one', one_smul, hmod.gden_exp hun hsn])] at hk₂
  push Not at hC
  -- only bases: two powers of the same base merge (the closure at `add`)
  by_cases hF : ∃ e ∈ L, ∃ e' ∈ L.erase e, e'.1 = e.1
  · obtain ⟨⟨b, s⟩, he, ⟨b', s'⟩, he', hbb⟩ := hF
    dsimp only at hbb
    rw [hbb] at he'
    obtain ⟨R, hRdef⟩ : ∃ R, R = (L.erase (b, s)).erase (b, s') := ⟨_, rfl⟩
    have hp : L.Perm ((b, s) :: (b, s') :: R) := by
      rw [hRdef]
      exact (List.perm_cons_erase he).trans (.cons _ (List.perm_cons_erase he'))
    have hRL : ∀ x ∈ R, x ∈ L := fun x hx => by
      rw [hRdef] at hx
      exact List.erase_subset (List.erase_subset hx)
    have hRn : ∀ y ∈ R, registry.theory.normTerm y.1 = y.1 ∧ registry.theory.normTerm y.2 = y.2 :=
      fun y hy => hLn y (hRL y hy)
    refine hperm hp ?_
    obtain ⟨hbn, hsn, hkb, hks⟩ := hL _ he
    obtain ⟨-, hsn', -, hks'⟩ := hL _ (List.erase_subset he')
    dsimp only at hbn hsn hkb hks hsn' hks'
    have hbg : ¬ IsGApp S b := hC _ he
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hadd (args := [s, s']) hacc hnd honce (by simp [hadar])
      (by simpa using ⟨⟨hsn, hks⟩, hsn', hks'⟩)
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    have hCR : ∀ e ∈ (b, registry.theory.normTerm (.func S.add [s, s'])) :: R, ¬ IsGApp S e.1 :=
      fun e he => (List.mem_cons.mp he).elim (· ▸ hbg) fun h => hC e (hRL e h)
    have hlL : L.length = R.length + 2 := by
      rw [hp.length_eq]
      simp
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih
      (L' := (b, registry.theory.normTerm (.func S.add [s, s'])) :: R)
      (by
        unfold gweightX gweight
        rw [weight_eq_zero fun e he h => hCR e he h.1, weight_eq_zero hCR,
          weight_eq_zero fun e he h => hC e he h.1, weight_eq_zero hC, List.length_cons]
        omega)
      (he₁'.steps hacc) he₁'.criterion honce₁
      (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨hbn, hidem _, hkb.mono he₁'.le.2, hk₁.mono hle₁.2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hL y (hRL y hy)
          exact ⟨h1, h2, h3.mono he₁'.le.2, h4.mono he₁'.le.2⟩)
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rwa [hmod.powVal_eq (normal_cons hbn (hidem _) hRn)
      (normal_cons hbn hsn (normal_cons hbn hsn' hRn)) (by
        rw [gsum_cons, gsum_cons, gsum_cons, hmod.den_add hsn hsn', add_smul, add_assoc])] at hk₂
  push Not at hF
  -- powers of distinct bases: the comb of their factors
  have hnd₁ := nodup_fst hF
  obtain ⟨Ls, -, hLsF, hLsnd, hLs⟩ := hmod.isGrp (powVal_normal registry.theory S L)
  have hgL : gden S (powVal registry.theory S L) =
      ((L.map fun e => mkF S.exp S.one e.1 e.2).map (fden S)).sum := by
    rw [hmod.gden_powVal L hLn, List.map_map]
    unfold gsum
    congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    rw [FullCarrier.gden_base (hC e he) (hA e he).1, fden_mkF (fun h => hC e he (.inl h)),
      Finsupp.smul_single, smul_eq_mul, mul_one]
  have hFb : (L.map fun e => mkF S.exp S.one e.1 e.2).map (fbase S.exp) = L.map Prod.fst := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => fbase_mkF (fun h => hC e he (.inl h))
  have hmem : ∀ f ∈ Ls, f ∈ L.map fun e => mkF S.exp S.one e.1 e.2 := by
    intro f hf
    have hff := hLsF f hf
    have hsum : (Ls.map (fden S)).sum =
        ((L.map fun e => mkF S.exp S.one e.1 e.2).map (fden S)).sum := by
      rw [← gden_encode hLsF, ← hLs, hgL]
    have h1 := sum_apply_mem hLsnd hf
    rw [hsum] at h1
    by_cases hB' : fbase S.exp f ∈ (L.map fun e => mkF S.exp S.one e.1 e.2).map (fbase S.exp)
    · obtain ⟨m, hm, hmf⟩ := List.mem_map.mp hB'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      have hx : ¬ Spine.IsApp S.exp e.1 := fun h => hC e he (.inl h)
      rw [← hmf, sum_apply_mem (by rw [hFb]; exact hnd₁) hm, fexp_mkF hx] at h1
      rw [fbase_mkF hx] at hmf
      have hp : e.2 = fexp S.exp S.one f :=
        ExpRing.den_injective (hmod.isPoly (hLn e he).2) hff.poly h1
      rw [hff.eq, ← hmf, ← hp]
      exact hm
    · rw [sum_apply_not hB'] at h1
      exact absurd h1.symm hff.den_ne_zero
  obtain ⟨blk₁, t₁, he₁, hk₁⟩ := Mode.knowAll (t := t) hnd
    (L.map fun e => mkF S.exp S.one e.1 e.2) (by
    intro x hx blk t₁ he₁
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hbn, hsn, hkb, hks⟩ := hL e he
    by_cases hs1 : e.2 = .func S.one []
    · refine ⟨blk, t₁, he₁, .refl t₁, ?_⟩
      unfold mkF
      rw [ite_eq_left hs1]
      exact hkb.mono he₁.le.2
    · have hn := hmod.normTerm_exp_base hbn hsn (fun h => hC e he (.inr h))
        (fun h => hC e he (.inl h)) (hA e he).1 (hA e he).2 hs1
      obtain ⟨blk', t', he', hk'⟩ := Mode.closes_of_normal (M := M) (args := [e.1, e.2])
        (he₁.steps hacc) he₁.criterion (hD.inT _ hexp) (by simp [hxar])
        (by simpa using ⟨⟨hbn, hkb.mono he₁.le.2⟩, hsn, hks.mono he₁.le.2⟩)
        (hD.normalApp_of_normal hexp hn)
      refine ⟨_, t', he₁.trans he', he'.le, ?_⟩
      unfold mkF
      rw [ite_eq_right hs1]
      rwa [hn] at hk')
  have hnorm : registry.theory.normTerm (encode S.gmult S.neutral Ls) =
      encode S.gmult S.neutral Ls := by
    rw [← hLs]
    exact powVal_normal _ _ _
  obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.combClosesAt hgmT hgar hD.toSameConstructions
    (he₁.steps hacc) he₁.criterion Ls (fun _ => ⟨hneu, hnar⟩) hnorm (fun x hx => hk₁ x (hmem x hx))
  refine ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, ?_⟩
  rw [hLs]
  exact hk₂

include hmod hring hgrp hD hns in
/-- **The closure at `gmult`**: the product of the two arguments with exponent `one`. -/
theorem gmultCloses {M : Mode registry D D₀} (hadd : M.ClosesAt S.add)
    (hmult : M.ClosesAt S.mult) : M.ClosesAt S.gmult := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans S.arity_exp.2.2)
  obtain ⟨ha, hka⟩ := hargs a (by simp)
  obtain ⟨hb, hkb⟩ := hargs b (by simp)
  have hone := hmod.normTerm_one
  obtain ⟨blk₀, t₀, he₀, hk₀⟩ := C.constCloses (hring _ (.inr (.inr (.inr (.inr rfl)))))
    S.arity_mult.2 hD.toSameConstructions hacc hnd hone
  obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
  obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.prodPowCloses hmod hring hgrp hD hns hadd hmult _ _
    (L := [(a, .func S.one []), (b, .func S.one [])]) rfl rfl (he₀'.steps hacc) he₀'.criterion
    honce₀
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨ha, hone, hka.mono he₀'.le.2, hk₀.mono hle₀.2⟩
      · exact ⟨hb, hone, hkb.mono he₀'.le.2, hk₀.mono hle₀.2⟩)
  refine ⟨blk₀' ++ blk₁, t₁, he₀'.trans he₁, ?_⟩
  rwa [hmod.powVal_eq_of (normal_cons ha hone (normal_cons hb hone fun _ h => absurd h
      List.not_mem_nil)) (registry.theory.normTerm_idempotent _) (by
    rw [gsum_cons, gsum_cons, hmod.gden_gmult ha hb, den_one', one_smul, one_smul]
    simp [gsum])] at hk₁

include hmod hring hgrp hD hns in
/-- **The closure at `exp`**: the product of the one power. -/
theorem expCloses {M : Mode registry D D₀} (hadd : M.ClosesAt S.add) (hmult : M.ClosesAt S.mult) :
    M.ClosesAt S.exp := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨b, e, rfl⟩ := List.length_eq_two.mp (hlen.trans S.arity_exp.1)
  obtain ⟨hb, hkb⟩ := hargs b (by simp)
  obtain ⟨he, hke⟩ := hargs e (by simp)
  obtain ⟨blk, t', he', hk⟩ := C.prodPowCloses hmod hring hgrp hD hns hadd hmult _ _
    (L := [(b, e)]) rfl rfl hacc hnd honce (by simpa using ⟨hb, he, hkb, hke⟩)
  refine ⟨blk, t', he', ?_⟩
  rwa [hmod.powVal_eq_of (normal_cons hb he fun _ h => absurd h List.not_mem_nil)
    (registry.theory.normTerm_idempotent _)
    (by rw [gsum_cons, hmod.gden_exp hb he]; simp [gsum])] at hk

end DeductionLocal

end Tamalean.Metatheory.Theories.DHModule
