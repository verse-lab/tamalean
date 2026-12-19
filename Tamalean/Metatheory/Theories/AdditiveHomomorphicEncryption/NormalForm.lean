module

public import Tamalean.Engine.Theory.AdditiveHomomorphicEncryption
public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theory.Canon
public import Tamalean.Engine.Theory.Theory
import Tamalean.Metatheory.Theories.ExpRing.NormalForm

/-!
# The normal forms of additively homomorphic encryption

* **Both groups** (`gflat`, `gNF` at `(padd, pneg, pzero)` and at `(hadd, hneg, hzero)`): for any
  constructor that is `gmul` and `ginv` at a group's symbols, a canonical term's signed bag holds
  canonical group atoms, is reduced, and encodes the term (`canon_gflat`), so a canonical term is
  determined by its coefficients (`canon_ext_coef`).
* **Ciphertexts** (`encBag`): the coefficient of `henc(v, k)` in `encBag k X` is that of `v` in
  `X`, and every other coefficient is zero (`gcoef_encBag`, `gcoef_encBag_cases`).
* **Canonical terms** (`Canon (top S)`): `top` maps canonical arguments to canonical results
  (`top_topCanon`).  The plaintext of a canonical ciphertext atom is a plaintext atom
  (`pAtom_of_canon_henc`): its coefficient in its own signed bag is one.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.Symbols

variable {TSig : GTermSignature} (S : Symbols TSig)

theorem henc_ne_hdec : S.henc ≠ S.hdec := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_hpk : S.henc ≠ S.hpk := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_hadd : S.henc ≠ S.hadd := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_hneg : S.henc ≠ S.hneg := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_hzero : S.henc ≠ S.hzero := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_padd : S.henc ≠ S.padd := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_pneg : S.henc ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem henc_ne_pzero : S.henc ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_hpk : S.hdec ≠ S.hpk := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_hadd : S.hdec ≠ S.hadd := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_hneg : S.hdec ≠ S.hneg := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_hzero : S.hdec ≠ S.hzero := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_padd : S.hdec ≠ S.padd := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_pneg : S.hdec ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem hdec_ne_pzero : S.hdec ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem hpk_ne_hadd : S.hpk ≠ S.hadd := fun h => by have := S.distinct; simp [h] at this
theorem hpk_ne_hneg : S.hpk ≠ S.hneg := fun h => by have := S.distinct; simp [h] at this
theorem hpk_ne_hzero : S.hpk ≠ S.hzero := fun h => by have := S.distinct; simp [h] at this
theorem hpk_ne_padd : S.hpk ≠ S.padd := fun h => by have := S.distinct; simp [h] at this
theorem hpk_ne_pneg : S.hpk ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem hpk_ne_pzero : S.hpk ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem hadd_ne_hneg : S.hadd ≠ S.hneg := fun h => by have := S.distinct; simp [h] at this
theorem hadd_ne_hzero : S.hadd ≠ S.hzero := fun h => by have := S.distinct; simp [h] at this
theorem hadd_ne_padd : S.hadd ≠ S.padd := fun h => by have := S.distinct; simp [h] at this
theorem hadd_ne_pneg : S.hadd ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem hadd_ne_pzero : S.hadd ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem hneg_ne_hzero : S.hneg ≠ S.hzero := fun h => by have := S.distinct; simp [h] at this
theorem hneg_ne_padd : S.hneg ≠ S.padd := fun h => by have := S.distinct; simp [h] at this
theorem hneg_ne_pneg : S.hneg ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem hneg_ne_pzero : S.hneg ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem hzero_ne_padd : S.hzero ≠ S.padd := fun h => by have := S.distinct; simp [h] at this
theorem hzero_ne_pneg : S.hzero ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem hzero_ne_pzero : S.hzero ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem padd_ne_pneg : S.padd ≠ S.pneg := fun h => by have := S.distinct; simp [h] at this
theorem padd_ne_pzero : S.padd ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this
theorem pneg_ne_pzero : S.pneg ≠ S.pzero := fun h => by have := S.distinct; simp [h] at this

end Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.Symbols

namespace Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption

open Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theory.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gNF gmul ginv genc nfPair)
open Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted

variable {TSig : GTermSignature}

/-! ## The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_pneg (a : GTerm TSig) : top S S.pneg [a] = ginv S.padd S.pneg S.pzero a := by
  simp [top]

@[simp] theorem top_hneg (a : GTerm TSig) : top S S.hneg [a] = ginv S.hadd S.hneg S.hzero a := by
  simp [top, S.hneg_ne_pneg]

@[simp] theorem top_padd (a b : GTerm TSig) :
    top S S.padd [a, b] = gmul S.padd S.pneg S.pzero a b := by
  simp [top]

@[simp] theorem top_hadd (a b : GTerm TSig) :
    top S S.hadd [a, b] = gmul S.hadd S.hneg S.hzero a b := by
  simp [top, S.hadd_ne_padd]

@[simp] theorem top_henc (a b : GTerm TSig) : top S S.henc [a, b] = hencTop S a b := by
  simp [top, S.henc_ne_padd, S.henc_ne_hadd]

@[simp] theorem top_hdec (a b : GTerm TSig) : top S S.hdec [a, b] = hdecTop S a b := by
  simp [top, S.hdec_ne_padd, S.hdec_ne_hadd, S.henc_ne_hdec.symm]

@[simp] theorem top_hpk (a : GTerm TSig) : top S S.hpk [a] = .func S.hpk [a] := by
  simp [top, S.hpk_ne_pneg, S.hpk_ne_hneg]

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- The nodes `top` rewrites: unary `pneg` and `hneg`, binary `padd`, `hadd`, `henc` and
`hdec`. -/
def Rewritten (f : TSig.FunSym) (args : List (GTerm TSig)) : Prop :=
  ((f = S.pneg ∨ f = S.hneg) ∧ args.length = 1) ∨
    ((f = S.padd ∨ f = S.hadd ∨ f = S.henc ∨ f = S.hdec) ∧ args.length = 2)

/-- Away from the rewritten nodes, `top` is `GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig)) (h : ¬ Rewritten S f args) :
    top S f args = .func f args := by
  match args with
  | [] => rfl
  | [_] =>
      have h1 : f ≠ S.pneg := fun hf => h (Or.inl ⟨Or.inl hf, rfl⟩)
      have h2 : f ≠ S.hneg := fun hf => h (Or.inl ⟨Or.inr hf, rfl⟩)
      simp [top, h1, h2]
  | [_, _] =>
      have h1 : f ≠ S.padd := fun hf => h (Or.inr ⟨Or.inl hf, rfl⟩)
      have h2 : f ≠ S.hadd := fun hf => h (Or.inr ⟨Or.inr (Or.inl hf), rfl⟩)
      have h3 : f ≠ S.henc := fun hf => h (Or.inr ⟨Or.inr (Or.inr (Or.inl hf)), rfl⟩)
      have h4 : f ≠ S.hdec := fun hf => h (Or.inr ⟨Or.inr (Or.inr (Or.inr hf)), rfl⟩)
      simp [top, h1, h2, h3, h4]
  | _ :: _ :: _ :: _ => rfl

/-- At a shape-preserving head, `top` is `GTerm.func`. -/
theorem top_of_shapeGate {f : TSig.FunSym} (hf : shapeGate S f = true) (args : List (GTerm TSig)) :
    top S f args = .func f args := by
  simp only [shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  refine top_id S f args ?_
  rintro (⟨h | h, -⟩ | ⟨h | h | h | h, -⟩)
  · exact hf.2 h
  · exact hf.1.1.2 h
  · exact hf.1.2 h
  · exact hf.1.1.1.2 h
  · exact hf.1.1.1.1.1 h
  · exact hf.1.1.1.1.2 h

end Shape

/-! ## A group layer, for any constructor that is `gmul` and `ginv` at its symbols -/

/-- A signed bag of canonical group atoms. -/
def CanonBag (nm : NormConstructor TSig) (add neg zero : TSig.FunSym) (X : SBag TSig) : Prop :=
  ∀ v, InBag v X → Canon nm v ∧ IsGAtom add neg zero v

section Layer

variable {add neg zero : TSig.FunSym} {nm : NormConstructor TSig}

theorem CanonBag.nfPair {X : SBag TSig} (h : CanonBag nm add neg zero X) :
    CanonBag nm add neg zero (nfPair X) :=
  fun v hv => h v (mem_nfPair hv)

theorem CanonBag.gadd {X Y : SBag TSig} (hX : CanonBag nm add neg zero X)
    (hY : CanonBag nm add neg zero Y) : CanonBag nm add neg zero (gadd X Y) :=
  fun v hv => (inBag_gadd hv).elim (hX v) (hY v)

theorem CanonBag.swap {X : SBag TSig} (hX : CanonBag nm add neg zero X) :
    CanonBag nm add neg zero X.swap :=
  fun v hv => hX v hv.symm

/-- `gmul` at a term and the inverse of it is the unit, whatever the term. -/
theorem gmul_ginv_self (a : GTerm TSig) :
    gmul add neg zero a (ginv add neg zero a) = .func zero [] := by
  show gNF add neg zero _ = gNF add neg zero ([], [])
  refine gNF_congr fun x => ?_
  have h := coef_ginv (mult := add) (inv := neg) (one := zero) x a
  simp only [coef] at h
  rw [gcoef_gadd, h, gcoef_nil]
  omega

variable (hadd : ∀ a b, nm add [a, b] = gmul add neg zero a b)
  (hneg : ∀ a, nm neg [a] = ginv add neg zero a)
  (hzero : nm zero [] = .func zero [])
include hadd hneg hzero

/-- The normal form of a bag of canonical atoms is canonical. -/
theorem canon_gNF {X : SBag TSig} (hX : CanonBag nm add neg zero X) :
    Canon nm (gNF add neg zero X) := by
  rw [gNF_def]
  exact ExpRing.canon_genc hadd hneg hzero (reduced_nfPair X) hX.nfPair

/-- **The group invariant**: a canonical term's signed bag holds canonical group atoms, is
reduced, and encodes the term. -/
theorem canon_gflat : ∀ t : GTerm TSig, Canon nm t →
    CanonBag nm add neg zero (gflat add neg zero t) ∧ Reduced (gflat add neg zero t) ∧
      genc add neg zero (gflat add neg zero t).1 (gflat add neg zero t).2 = t := by
  intro t
  induction t using gInduction (mult := add) (inv := neg) (one := zero) with
  | mul a b iha ihb =>
      intro h
      obtain ⟨hargs, hfix⟩ := canon_func.mp h
      rw [hadd] at hfix
      have ha := iha (hargs a (by simp))
      have hb := ihb (hargs b (by simp))
      have e : gflat add neg zero (.func add [a, b]) =
          nfPair (gadd (gflat add neg zero a) (gflat add neg zero b)) := by
        conv_lhs => rw [← hfix]
        exact gflat_gNF (atoms_gadd_gflat a b)
      rw [e]
      exact ⟨(ha.1.gadd hb.1).nfPair, reduced_nfPair _, hfix⟩
  | neg a iha =>
      intro h
      obtain ⟨hargs, hfix⟩ := canon_func.mp h
      rw [hneg] at hfix
      have ha := iha (hargs a (by simp))
      have e : gflat add neg zero (.func neg [a]) = nfPair (gflat add neg zero a).swap := by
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
theorem gNF_gflat_of_canon {t : GTerm TSig} (h : Canon nm t) :
    gNF add neg zero (gflat add neg zero t) = t := by
  rw [gNF_of_reduced (canon_gflat hadd hneg hzero t h).2.1]
  exact (canon_gflat hadd hneg hzero t h).2.2

/-- **Canonical extensionality**: canonical terms with the same coefficients are equal. -/
theorem canon_ext_coef {s t : GTerm TSig} (hs : Canon nm s) (ht : Canon nm t)
    (h : ∀ x, coef add neg zero x s = coef add neg zero x t) : s = t := by
  obtain ⟨_, hrs, hes⟩ := canon_gflat hadd hneg hzero s hs
  obtain ⟨_, hrt, het⟩ := canon_gflat hadd hneg hzero t ht
  rw [← hes, ← het, hrs.ext hrt h]

theorem canon_gmul {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    Canon nm (gmul add neg zero a b) :=
  canon_gNF hadd hneg hzero
    ((canon_gflat hadd hneg hzero a ha).1.gadd (canon_gflat hadd hneg hzero b hb).1)

theorem canon_ginv {a : GTerm TSig} (ha : Canon nm a) : Canon nm (ginv add neg zero a) :=
  canon_gNF hadd hneg hzero (canon_gflat hadd hneg hzero a ha).1.swap

/-- The unit is a right unit of `gmul` on canonical terms. -/
theorem gmul_zero_right {a : GTerm TSig} (ha : Canon nm a) :
    gmul add neg zero a (.func zero []) = a := by
  rw [gmul_one_right, gNF_gflat_of_canon hadd hneg hzero ha]

end Layer

/-! ## Ciphertexts of a signed bag -/

section Enc

variable {henc : TSig.FunSym} {k : GTerm TSig}

theorem count_map_enc (v : GTerm TSig) : ∀ L : List (GTerm TSig),
    (L.map fun x => GTerm.func henc [x, k]).count (.func henc [v, k]) = L.count v
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.count_cons, count_map_enc v xs]
      by_cases h : x = v
      · subst h; simp
      · have h' : GTerm.func henc [x, k] ≠ .func henc [v, k] := by simp [h]
        simp [h, h']

theorem count_map_enc_other {w : GTerm TSig} (hw : ∀ v, w ≠ .func henc [v, k]) :
    ∀ L : List (GTerm TSig), (L.map fun x => GTerm.func henc [x, k]).count w = 0 := by
  intro L
  refine List.count_eq_zero.mpr ?_
  simp only [List.mem_map, not_exists, not_and]
  exact fun v _ h => hw v h.symm

/-- The coefficient of `henc(v, k)` among the ciphertexts of `X` is that of `v` in `X`. -/
@[simp] theorem gcoef_encBag (v : GTerm TSig) (X : SBag TSig) :
    gcoef (.func henc [v, k]) (encBag henc k X) = gcoef v X := by
  simp only [gcoef, encBag, count_map_enc]

/-- A coefficient among the ciphertexts of a bag: at a ciphertext `henc(v, k)`, or zero. -/
theorem gcoef_encBag_cases (w : GTerm TSig) :
    (∃ v, w = .func henc [v, k]) ∨ ∀ X : SBag TSig, gcoef w (encBag henc k X) = 0 := by
  by_cases hw : ∃ v, w = .func henc [v, k]
  · exact Or.inl hw
  · refine Or.inr fun X => ?_
    have hw' : ∀ v, w ≠ .func henc [v, k] := fun v h => hw ⟨v, h⟩
    simp only [gcoef, encBag, count_map_enc_other hw']
    rfl

theorem inBag_encBag {u : GTerm TSig} {X : SBag TSig} (h : InBag u (encBag henc k X)) :
    ∃ v, InBag v X ∧ u = .func henc [v, k] := by
  rcases h with h | h <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
  · exact ⟨v, Or.inl hv, rfl⟩
  · exact ⟨v, Or.inr hv, rfl⟩

theorem isEncUnder_iff {t : GTerm TSig} : isEncUnder henc k t = true ↔ ∃ v, t = .func henc [v, k] := by
  constructor
  · intro h
    match t with
    | .metaVar e => exact e.elim
    | .fresh _ => simp [isEncUnder] at h
    | .const _ => simp [isEncUnder] at h
    | .func _ [] => simp [isEncUnder] at h
    | .func _ [_] => simp [isEncUnder] at h
    | .func f [a, b] =>
        simp only [isEncUnder, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨a, by rw [h.1, h.2]⟩
    | .func _ (_ :: _ :: _ :: _) => simp [isEncUnder] at h
  · rintro ⟨v, rfl⟩
    simp [isEncUnder]

theorem allEncUnder_iff {X : SBag TSig} :
    allEncUnder henc k X = true ↔ ∀ u, InBag u X → ∃ v, u = .func henc [v, k] := by
  simp only [allEncUnder, Bool.and_eq_true, List.all_eq_true, isEncUnder_iff, InBag]
  constructor
  · rintro ⟨h1, h2⟩ u (hu | hu)
    · exact h1 u hu
    · exact h2 u hu
  · intro h
    exact ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩

theorem allEncUnder_encBag (X : SBag TSig) : allEncUnder henc k (encBag henc k X) = true :=
  allEncUnder_iff.mpr fun _ hu => (inBag_encBag hu).imp fun _ h => h.2

theorem allEncUnder_of_inBag {X Y : SBag TSig} (h : allEncUnder henc k X = true)
    (hY : ∀ u, InBag u Y → InBag u X) : allEncUnder henc k Y = true :=
  allEncUnder_iff.mpr fun u hu => allEncUnder_iff.mp h u (hY u hu)

/-- On ciphertexts under `k`, `encBag k` undoes `plainBag`. -/
theorem encBag_plainBag {X : SBag TSig} (h : allEncUnder henc k X = true) :
    encBag henc k (plainBag X) = X := by
  have key : ∀ L : List (GTerm TSig), (∀ u ∈ L, ∃ v, u = .func henc [v, k]) →
      (L.map plain).map (fun x => GTerm.func henc [x, k]) = L := by
    intro L hL
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨v, rfl⟩ := hL u hu
    rfl
  have h' := allEncUnder_iff.mp h
  exact Prod.ext (key X.1 fun u hu => h' u (Or.inl hu)) (key X.2 fun u hu => h' u (Or.inr hu))

theorem gcoef_plainBag {X : SBag TSig} (h : allEncUnder henc k X = true) (v : GTerm TSig) :
    gcoef v (plainBag X) = gcoef (.func henc [v, k]) X := by
  conv_rhs => rw [← encBag_plainBag h]
  rw [gcoef_encBag]

theorem inBag_plainBag {u : GTerm TSig} {X : SBag TSig} (h : InBag u (plainBag X)) :
    ∃ e, InBag e X ∧ u = plain e := by
  rcases h with h | h <;> obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  · exact ⟨e, Or.inl he, rfl⟩
  · exact ⟨e, Or.inr he, rfl⟩

/-- The plaintext of a term is a subterm of it. -/
theorem plain_subterm : ∀ t : GTerm TSig, (plain t).IsSubterm t
  | .metaVar e => e.elim
  | .fresh _ => .refl _
  | .const _ => .refl _
  | .func _ [] => .refl _
  | .func _ [_] => .refl _
  | .func _ [a, _] => show a.IsSubterm _ from .func (by simp) (.refl a)
  | .func _ (_ :: _ :: _ :: _) => .refl _

end Enc

/-! ## Canonical terms -/

section Canonical

variable (S : Symbols TSig)

theorem hAtom_henc (u k : GTerm TSig) : IsGAtom S.hadd S.hneg S.hzero (.func S.henc [u, k]) :=
  isGAtom_func (fun h => S.henc_ne_hadd h.1) (fun h => absurd h.2 (by simp))
    (fun h => absurd h.2 (by simp))

theorem hAtoms_encBag (k : GTerm TSig) (X : SBag TSig) :
    ∀ v, InBag v (encBag S.henc k X) → IsGAtom S.hadd S.hneg S.hzero v := fun _ hv => by
  obtain ⟨u, -, rfl⟩ := inBag_encBag hv
  exact hAtom_henc S u k

/-- The ciphertext layer's signed bag of an encryption. -/
theorem gflat_hencTop (m k : GTerm TSig) :
    gflat S.hadd S.hneg S.hzero (hencTop S m k) =
      nfPair (encBag S.henc k (gflat S.padd S.pneg S.pzero m)) :=
  gflat_gNF (hAtoms_encBag S k _)

theorem coef_hencTop (w m k : GTerm TSig) :
    coef S.hadd S.hneg S.hzero w (hencTop S m k) =
      gcoef w (encBag S.henc k (gflat S.padd S.pneg S.pzero m)) :=
  coef_gNF (hAtoms_encBag S k _) w

/-- The plaintext of a canonical ciphertext atom is a plaintext atom: its coefficient in its own
signed bag is that of the ciphertext in itself, one. -/
theorem pAtom_of_canon_henc {u k : GTerm TSig} (h : Canon (top S) (.func S.henc [u, k])) :
    IsGAtom S.padd S.pneg S.pzero u := by
  have hfix := (canon_func.mp h).2
  rw [top_henc] at hfix
  have h1 := coef_hencTop S (.func S.henc [u, k]) u k
  rw [hfix, gcoef_encBag, coef, gflat_atom (hAtom_henc S u k)] at h1
  have hin : InBag u (gflat S.padd S.pneg S.pzero u) := by
    by_contra hn
    simp only [InBag, not_or] at hn
    simp [gcoef, List.count_eq_zero.mpr hn.1, List.count_eq_zero.mpr hn.2] at h1
  exact isGAtom_of_inBag hin

/-- A ciphertext atom over a canonical plaintext atom and a canonical key is canonical. -/
theorem canon_henc_atom {u k : GTerm TSig} (hu : Canon (top S) u)
    (hua : IsGAtom S.padd S.pneg S.pzero u) (hk : Canon (top S) k) :
    Canon (top S) (.func S.henc [u, k]) := by
  refine canon_func.mpr ⟨fun a ha => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hu
    · exact hk
  · rw [top_henc, hencTop, gflat_atom hua]
    show gNF S.hadd S.hneg S.hzero ([.func S.henc [u, k]], []) = _
    rw [gNF_of_reduced (reduced_of_sorted_nil (by simp [Sorted]))]
    rfl

theorem canon_hencTop {m k : GTerm TSig} (hm : Canon (top S) m) (hk : Canon (top S) k) :
    Canon (top S) (hencTop S m k) := by
  refine canon_gNF (top_hadd S) (top_hneg S) rfl fun v hv => ?_
  obtain ⟨u, hu, rfl⟩ := inBag_encBag hv
  have hcu := (canon_gflat (top_padd S) (top_pneg S) rfl m hm).1 u hu
  exact ⟨canon_henc_atom S hcu.1 hcu.2 hk, hAtom_henc S u k⟩

/-- The plaintexts of a canonical sum of ciphertexts under one key are canonical plaintext
atoms. -/
theorem canonBag_plainBag {c k : GTerm TSig} (hc : Canon (top S) c)
    (hall : allEncUnder S.henc k (gflat S.hadd S.hneg S.hzero c) = true) :
    CanonBag (top S) S.padd S.pneg S.pzero (plainBag (gflat S.hadd S.hneg S.hzero c)) := by
  intro v hv
  obtain ⟨e, he, rfl⟩ := inBag_plainBag hv
  obtain ⟨u, rfl⟩ := allEncUnder_iff.mp hall e he
  have hce := ((canon_gflat (top_hadd S) (top_hneg S) rfl c hc).1 _ he).1
  exact ⟨canon_args hce u (by simp), pAtom_of_canon_henc S hce⟩

theorem hdecTop_of_all {c s : GTerm TSig}
    (hall : allEncUnder S.henc (.func S.hpk [s]) (gflat S.hadd S.hneg S.hzero c) = true) :
    hdecTop S c s = gNF S.padd S.pneg S.pzero (plainBag (gflat S.hadd S.hneg S.hzero c)) := by
  unfold hdecTop
  rw [ite_eq_left hall]

theorem hdecTop_of_not {c s : GTerm TSig}
    (hn : ¬ allEncUnder S.henc (.func S.hpk [s]) (gflat S.hadd S.hneg S.hzero c) = true) :
    hdecTop S c s = .func S.hdec [c, s] := by
  unfold hdecTop
  rw [ite_eq_right hn]

theorem canon_hdecTop {c s : GTerm TSig} (hc : Canon (top S) c) (hs : Canon (top S) s) :
    Canon (top S) (hdecTop S c s) := by
  unfold hdecTop
  split
  · next hall => exact canon_gNF (top_padd S) (top_pneg S) rfl (canonBag_plainBag S hc hall)
  · next hn =>
      refine canon_func.mpr ⟨fun a ha => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hc
        · exact hs
      · rw [top_hdec, hdecTop, ite_eq_right hn]

/-- **`top` maps canonical arguments to canonical results.** -/
theorem top_topCanon : TopCanon (top S) := by
  intro f args hargs
  rw [canonList_iff] at hargs
  by_cases h : Rewritten S f args
  · rcases h with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · match args, hl, hargs with
      | [a], _, hargs =>
          have ha := hargs a (by simp)
          rcases hf with rfl | rfl
          · rw [top_pneg]; exact canon_ginv (top_padd S) (top_pneg S) rfl ha
          · rw [top_hneg]; exact canon_ginv (top_hadd S) (top_hneg S) rfl ha
    · match args, hl, hargs with
      | [a, b], _, hargs =>
          have ha := hargs a (by simp)
          have hb := hargs b (by simp)
          rcases hf with rfl | rfl | rfl | rfl
          · rw [top_padd]; exact canon_gmul (top_padd S) (top_pneg S) rfl ha hb
          · rw [top_hadd]; exact canon_gmul (top_hadd S) (top_hneg S) rfl ha hb
          · rw [top_henc]; exact canon_hencTop S ha hb
          · rw [top_hdec]; exact canon_hdecTop S ha hb
  · rw [top_id S f args h]
    exact canon_func.mpr ⟨hargs, top_id S f args h⟩

theorem canon_heNorm (t : GTerm TSig) : Canon (top S) (heNorm S t) :=
  canon_norm (top_topCanon S) t

/-- **The subterm law**: a subterm of a normal form is a normal form. -/
theorem top_subtermNormal : SubtermNormal (norm (top S)) :=
  fun _ _ ht hsub => isNormalized_of_subterm (top_topCanon S) hsub ht

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) :=
  output_normal_of_topCanon (top_topCanon S)

end Canonical

end Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
