module

public import Tamalean.Theories.Xor.Leaves
public import Tamalean.Core.Proof.Checker.RedundancyDeduction
import Tamalean.Theories.Xor.Bag

/-!
# Normal deduction under xor: the tests, and the normal forms they read

Tamarin's attacker under `builtins: xor` constructs with `c_xor` and `c_zero`, each instance in
normal form (CSF'12, §V-C, N1), and deconstructs with the variants of `[KD x, KU y] --> [KD x⊕y]`:
`[KD(x⊕y), KU(y)] --> [KD(x)]` and `[KD(x⊕y), KU(y⊕z)] --> [KD(x⊕z)]` (`xorIntruderRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`), whose instances are in normal form too.  No xor
deconstruction reads what another concluded (`forbiddenEdge`).  Tamalean's rule `d_xor_0` fires
on the normal forms of its patterns, so it has the steps of both shapes and more; what Tamarin's
normal instances add is this: on the normal forms `t` (the `KD` premise) and `k` (the key) of a
step of `d_xor_0`,

    t and k have a common summand, and t has a summand that k has not.

(With `y` the common summands, `x` the rest of `t` and `z` the rest of `k`: the second shape if
`z` is empty, the first otherwise; both conclude `x ⊕ z`.)  As the tests of the criterion of
normal deduction (`deduction`, `TheoryDeduction`):

* **`⊕`**: neither argument of a construction is `zero`, and they share no summand (`xorNormal`):
  the sum is then its own normal form up to the arrangement of its summands, and nothing
  cancels; a deconstruction at the first argument passes the test above (`admitsKey`), and there
  is none at the second; no deconstruction follows another.
* **`zero`**: its construction is normal; it has no deconstruction.

The rest of the file is what the criterion's elimination reads of a carrier's normal forms
(`DeductionCarrier`: xor's bag law, `XorCarrier`; normal forms are xor-canonical; the AC
canonicalization is the AC engine at `⊕`): what a normal sum is (`xflat_xor_perm`,
`normal_xor_isApp`), that it is its own normal form up to the arrangement of its summands
(`normal_xor_acCanon`), and that a normal application lies on the theory's layer
(`onLayer_of_normalApp`).
-/

@[expose] public section

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## The tests -/

section Tests

variable (xr zr : TSig.FunSym)

/-- **Two terms share no summand.** -/
def disjointSums (a b : GTerm TSig) : Bool :=
  (xflat xr zr a).all fun x => !(xflat xr zr b).contains x

/-- **The sum of two normal forms is normal up to the arrangement of its summands**: neither is
`zero`, and they share no summand. -/
def xorNormal (a b : GTerm TSig) : Bool :=
  decide (a ≠ .func zr []) && decide (b ≠ .func zr []) && disjointSums xr zr a b

/-- Tamarin's ↓-normal instances of the construction rules of xor. -/
def normalApp (g : TSig.FunSym) (args : List (GTerm TSig)) : Bool :=
  match args with
  | [a, b] => if g = xr then xorNormal xr zr a b else true
  | _ => true

/-- **A key that cancels part of the received sum and leaves part of it**: the received sum `t`
and the key `k` have a common summand, and `t` has a summand `k` has not. -/
def admitsKey (t k : GTerm TSig) : Bool :=
  (xflat xr zr t).any (fun x => (xflat xr zr k).contains x) &&
    (xflat xr zr t).any (fun x => !(xflat xr zr k).contains x)

/-- The deconstruction rules Tamarin has a normal instance for: at the first argument of `⊕`,
with a key that `admitsKey`. -/
def admits (g : TSig.FunSym) (i : Nat) (t : GTerm TSig) (keys : List (GTerm TSig)) : Bool :=
  decide (g = xr) && i == 0 &&
    match keys with
    | [k] => admitsKey xr zr t k
    | _ => false

end Tests

/-- **The tests of normal deduction under xor**, for the theory symbols `inT`. -/
def deduction (xr zr : Sig.FunSym) (inT : Sig.FunSym → Bool) : TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp xr zr
  admits := admits xr zr
  single := [xr]

section TestFacts

variable {xr zr : TSig.FunSym}

theorem disjointSums_iff {a b : GTerm TSig} :
    disjointSums xr zr a b = true ↔ ∀ x ∈ xflat xr zr a, x ∉ xflat xr zr b := by
  simp [disjointSums]

theorem xorNormal_iff {a b : GTerm TSig} :
    xorNormal xr zr a b = true ↔
      a ≠ .func zr [] ∧ b ≠ .func zr [] ∧ ∀ x ∈ xflat xr zr a, x ∉ xflat xr zr b := by
  simp [xorNormal, disjointSums, and_assoc]

theorem admitsKey_iff {t k : GTerm TSig} :
    admitsKey xr zr t k = true ↔
      (∃ x ∈ xflat xr zr t, x ∈ xflat xr zr k) ∧ ∃ x ∈ xflat xr zr t, x ∉ xflat xr zr k := by
  simp [admitsKey]

theorem admits_eq_false_of {g : TSig.FunSym} {i : Nat} (h : ¬ (g = xr ∧ i = 0))
    (t : GTerm TSig) (keys : List (GTerm TSig)) : admits xr zr g i t keys = false := by
  by_cases hg : g = xr
  · by_cases hi : i = 0
    · exact absurd ⟨hg, hi⟩ h
    · simp [admits, hi]
  · simp [admits, hg]

/-- A term with at most one summand is admitted with no key. -/
theorem admitsKey_of_length {t : GTerm TSig} (h : (xflat xr zr t).length ≤ 1)
    (k : GTerm TSig) : admitsKey xr zr t k = false := by
  rw [Bool.eq_false_iff]
  intro hk
  obtain ⟨⟨x, hx, hxk⟩, y, hy, hyk⟩ := admitsKey_iff.mp hk
  match hl : xflat xr zr t, h with
  | [], _ => rw [hl] at hx; cases hx
  | [z], _ =>
      rw [hl, List.mem_singleton] at hx hy
      subst hx hy
      exact hyk hxk

end TestFacts

/-! ## Atoms -/

section Atoms

variable {xr zr : TSig.FunSym}

/-- A term with two summands or more is a sum. -/
theorem isApp_of_two_le {t : GTerm TSig} (h : 2 ≤ (xflat xr zr t).length) :
    Spine.IsApp xr t := by
  by_contra hne
  have hle : (xflat xr zr t).length ≤ 1 := by
    by_cases hz : t = zeroT zr
    · rw [hz, xflat_zero]; exact Nat.zero_le _
    · rw [xflat_atom ⟨hne, hz⟩]; exact Nat.le_refl _
  omega

end Atoms

/-- A term off the layer of a theory with `⊕` and `zero` is its own only summand. -/
theorem xflat_of_offLayer {xr zr : Sig.FunSym} {inT : Sig.FunSym → Bool} (hx : inT xr = true)
    (hz : inT zr = true) {t : Sig.GTerm} (h : onLayer inT t = false) : xflat xr zr t = [t] := by
  refine xflat_atom ⟨?_, ?_⟩
  · rintro ⟨a, b, rfl⟩
    simp [onLayer, hx] at h
  · rintro rfl
    simp [onLayer, zeroT, hz] at h

/-! ## The normal forms of a carrier -/

/-- **A carrier with xor at `xr`, `zr`, as normal deduction reads it**: xor's bag law
(`XorCarrier`), every normal form is xor-canonical (a sorted comb of distinct atoms), and the
carrier's AC canonicalization is the AC engine at `xr`, which the normal-form condition of a
construction at `⊕` reads. -/
structure DeductionCarrier (T : GTheory Sig) (xr zr : Sig.FunSym) : Prop where
  xor : XorCarrier T xr zr
  canon : ∀ t, Canon xr zr (T.normTerm t)
  acCanon : ∀ t, T.acCanon t = AC.acNorm (AC.acSpec₁ xr) t

/-- **The carrier of an xor model** (xor with the model's equations layered on, its ground ones
among them for `builtins: xor, signing`) is one. -/
theorem deductionCarrier_withDestructors (xr zr : Sig.FunSym)
    (D : DestructorRules Sig.toGTermSignature) (hc : (xorTheory xr zr).Composable)
    (hd : D.DisjointFrom (xorTheory xr zr)) :
    DeductionCarrier (GTheory.ofRTheory (Sig := Sig)
      (RTheory.withDestructors (xorTheory xr zr) D hc hd)) xr zr where
  xor := xorCarrier_withDestructors xr zr D hc hd
  canon t := Bag.canon_Nm xr zr D hd t
  acCanon _ := rfl

namespace DeductionCarrier

variable {T : GTheory Sig} {xr zr : Sig.FunSym} (h : DeductionCarrier T xr zr)
include h

/-- A normal form has each summand at most once. -/
theorem count_le_one {t : Sig.GTerm} (ht : T.normTerm t = t) (u : Sig.GTerm) :
    (xflat xr zr t).count u ≤ 1 := by
  have := h.xor.le_one t u
  rwa [ht] at this

/-- The multiplicity of a summand in the sum of two normal forms. -/
theorem count_xor {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (u : Sig.GTerm) :
    (xflat xr zr (T.normTerm (.func xr [a, b]))).count u =
      ((xflat xr zr a).count u + (xflat xr zr b).count u) % 2 := by
  have := h.xor.count a b u
  rwa [ha, hb] at this

/-- A normal form has no summand twice. -/
theorem xflat_nodup {t : Sig.GTerm} (ht : T.normTerm t = t) : (xflat xr zr t).Nodup :=
  List.nodup_iff_count_le_one.mpr (h.count_le_one ht)

/-- **Two normal forms with the same summands are one.** -/
theorem ext_count {s t : Sig.GTerm} (hs : T.normTerm s = s) (ht : T.normTerm t = t)
    (hc : ∀ u, (xflat xr zr s).count u = (xflat xr zr t).count u) : s = t := by
  have := h.xor.ext s t (by rw [hs, ht]; exact hc)
  rwa [hs, ht] at this

/-- `zero` is a normal form. -/
theorem zero_normal : T.normTerm (.func zr []) = .func zr [] := h.xor.zero

/-- **A normal form without summands is `zero`.** -/
theorem eq_zero_of_xflat_nil {t : Sig.GTerm} (ht : T.normTerm t = t) (hn : xflat xr zr t = []) :
    t = .func zr [] :=
  h.ext_count ht h.zero_normal fun u => by
    rw [hn, show xflat xr zr (.func zr [] : Sig.GTerm) = [] from xflat_zero]

/-- A normal form other than `zero` has a summand. -/
theorem xflat_ne_nil {t : Sig.GTerm} (ht : T.normTerm t = t) (hz : t ≠ .func zr []) :
    xflat xr zr t ≠ [] := fun hn => hz (h.eq_zero_of_xflat_nil ht hn)

/-- **In a sum of normal forms that share no summand, the summands add up.** -/
theorem xflat_xor_perm {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (hd : ∀ x ∈ xflat xr zr a, x ∉ xflat xr zr b) :
    (xflat xr zr (T.normTerm (.func xr [a, b]))).Perm (xflat xr zr a ++ xflat xr zr b) := by
  refine List.perm_iff_count.mpr fun u => ?_
  rw [h.count_xor ha hb, List.count_append]
  have h₁ := h.count_le_one ha u
  have h₂ := h.count_le_one hb u
  have h₃ : (xflat xr zr a).count u = 0 ∨ (xflat xr zr b).count u = 0 := by
    by_cases hu : u ∈ xflat xr zr a
    · exact .inr (List.count_eq_zero.mpr (hd u hu))
    · exact .inl (List.count_eq_zero.mpr hu)
  omega

/-- **A normal sum is a sum**: its summands are both parts', two or more. -/
theorem normal_xor_isApp {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (hn : xorNormal xr zr a b = true) : Spine.IsApp xr (T.normTerm (.func xr [a, b])) := by
  obtain ⟨hza, hzb, hd⟩ := xorNormal_iff.mp hn
  refine isApp_of_two_le (zr := zr) ?_
  rw [(h.xflat_xor_perm ha hb hd).length_eq, List.length_append]
  have h₁ := List.length_pos_iff.mpr (h.xflat_ne_nil ha hza)
  have h₂ := List.length_pos_iff.mpr (h.xflat_ne_nil hb hzb)
  omega

omit h in
/-- The AC bag at `xr` of a canonical form other than `zero` is its list of summands. -/
theorem bag_canon {t : Sig.GTerm} (hc : Canon xr zr t) (hz : t ≠ .func zr []) :
    AC.bag xr t = xflat xr zr t := by
  have henc := encode_xflat t hc
  have hatoms := (canon_xflat t hc).2.2
  generalize hl : xflat xr zr t = l at henc hatoms
  match l, henc, hatoms with
  | [], henc, _ => exact absurd henc.symm hz
  | c :: cs, henc, hatoms =>
      rw [← henc, AC.bag]
      show (Spine.spineOf xr (Spine.rebuild xr c cs)).1 ::
        (Spine.spineOf xr (Spine.rebuild xr c cs)).2 = c :: cs
      rw [Spine.spineOf_rebuild xr (hatoms c (by simp)).2.1]

/-- **A normal sum is its own normal form up to the arrangement of its summands**: where `a`
and `b` are normal forms that meet `xorNormal`, the normal form of `a ⊕ b` is the canonical
arrangement of `a ⊕ b`.  Both are combs of the sorted list of the summands of `a` and `b`: the
normal form's summands add up (`xflat_xor_perm`) and are sorted (it is xor-canonical), and the
AC engine sorts the bags of `a` and `b`, which are their summands (`bag_canon`). -/
theorem normal_xor_acCanon {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (hn : xorNormal xr zr a b = true) :
    T.normTerm (.func xr [a, b]) = T.acCanon (.func xr [a, b]) := by
  obtain ⟨hza, hzb, hd⟩ := xorNormal_iff.mp hn
  have hca : Canon xr zr a := ha ▸ h.canon a
  have hcb : Canon xr zr b := hb ▸ h.canon b
  have hdecl : (AC.acSpec₁ xr : AC.ACSpec Sig.toGTermSignature).declFor xr = some ⟨xr⟩ := by
    rw [AC.declFor_acSpec₁]
    simp
  rw [h.acCanon, AC.acNorm_func]
  simp only [List.map_cons, List.map_nil]
  rw [AC.canon_norm_eq _ a (canon_ac a hca).1, AC.canon_norm_eq _ b (canon_ac b hcb).1]
  obtain ⟨c, x, cs, hins, htop⟩ := AC.acTop_ac _ hdecl a b
  rw [htop]
  -- the sorted summands of the normal form are the AC engine's sorted bag
  have hct : Canon xr zr (T.normTerm (.func xr [a, b])) := h.canon _
  have hperm := h.xflat_xor_perm ha hb hd
  have hsorted := (canon_xflat _ hct).1
  have hbags : insertAll (AC.bag xr a ++ AC.bag xr b) [] =
      xflat xr zr (T.normTerm (.func xr [a, b])) := by
    rw [bag_canon hca hza, bag_canon hcb hzb]
    exact sorted_eq_of_perm (insertAll_sorted _ sorted_nil) hsorted
      (((insertAll_perm _ []).trans (by simp)).trans hperm.symm)
  rw [hins] at hbags
  rw [← encode_xflat _ hct, ← hbags]
  rfl

/-- What a normal sum's summands are, as membership. -/
theorem mem_xflat_xor {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (u : Sig.GTerm) :
    u ∈ xflat xr zr (T.normTerm (.func xr [a, b])) ↔
      ¬ (u ∈ xflat xr zr a ↔ u ∈ xflat xr zr b) := by
  rw [← List.count_pos_iff, h.count_xor ha hb, ← List.count_pos_iff, ← List.count_pos_iff]
  have h₁ := h.count_le_one ha u
  have h₂ := h.count_le_one hb u
  omega

end DeductionCarrier

/-! ## A normal application lies on the theory's layer -/

/-- **What the criterion asks of the theory symbols** `inT` of a registry over xor at `xr`,
`zr`: they are the two symbols, with their arities.  Decided by the kernel. -/
def symbolsOkB (xr zr : Sig.FunSym) (inT : Sig.FunSym → Bool) : Bool :=
  decide (Sig.funArity xr = 2) && decide (Sig.funArity zr = 0) && inT xr && inT zr &&
    Sig.funSymbols.all fun g => !inT g || decide (g = xr) || decide (g = zr)

/-- `symbolsOkB`, as facts. -/
structure SymbolsOk (xr zr : Sig.FunSym) (inT : Sig.FunSym → Bool) : Prop where
  arity_xor : Sig.funArity xr = 2
  arity_zero : Sig.funArity zr = 0
  xor : inT xr = true
  zero : inT zr = true
  only : ∀ g, inT g = true → g = xr ∨ g = zr

theorem symbolsOk_of {xr zr : Sig.FunSym} {inT : Sig.FunSym → Bool}
    (h : symbolsOkB xr zr inT = true) : SymbolsOk xr zr inT := by
  simp only [symbolsOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun g hg => ?_⟩
  rcases h5 g (Sig.funSymbols_complete g) with (h | h) | h
  · rw [hg] at h; cases h
  · exact .inl h
  · exact .inr h

namespace SymbolsOk

variable {xr zr : Sig.FunSym} {inT : Sig.FunSym → Bool} (hok : SymbolsOk xr zr inT)
include hok

theorem xor_ne_zero : xr ≠ zr := fun h => by
  have h1 := hok.arity_xor
  rw [h, hok.arity_zero] at h1
  cases h1

/-- A term off the layer is its own only summand. -/
theorem xflat_offLayer {t : Sig.GTerm} (h : onLayer inT t = false) : xflat xr zr t = [t] :=
  xflat_of_offLayer hok.xor hok.zero h

end SymbolsOk

/-- **A normal application at a symbol of xor lies on the theory's layer**: it is a sum, or
`zero`. -/
theorem onLayer_of_normalApp {T : GTheory Sig} {xr zr : Sig.FunSym}
    (hT : DeductionCarrier T xr zr) {inT : Sig.FunSym → Bool} (hok : SymbolsOk xr zr inT)
    (g : Sig.FunSym) (args : List Sig.GTerm) (hg : inT g = true)
    (hlen : args.length = Sig.funArity g) (hargs : ∀ a ∈ args, T.normTerm a = a)
    (hn : normalApp xr zr g args = true) : onLayer inT (T.normTerm (.func g args)) = true := by
  rcases hok.only g hg with rfl | rfl
  · rw [hok.arity_xor] at hlen
    match args, hlen with
    | [a, b], _ =>
        have hn' : xorNormal g zr a b = true := by simpa [normalApp] using hn
        obtain ⟨x, y, hxy⟩ := hT.normal_xor_isApp (hargs a (by simp)) (hargs b (by simp)) hn'
        rw [hxy]
        exact hok.xor
  · rw [hok.arity_zero] at hlen
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [hT.zero_normal]
    exact hok.zero

end Tamalean.Theories.Xor
