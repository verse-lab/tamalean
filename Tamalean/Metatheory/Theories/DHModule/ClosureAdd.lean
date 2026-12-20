module

public import Tamalean.Metatheory.Theories.DHModule.ClosureNeg
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Search.RegistryFacts

/-!
# The closure's core at `add`

The closure at `add` is proved for a **signed list** of known normal forms, whose target is the
normal form of the sum of their signed bags (`sval`), by induction on a lexicographic measure.
An element weighs `3^(when the run first knew it)`, an atom of the sum nothing (`eweight`,
`kidx`).  First comes the weight of the elements of sign `-` whose negation is no normal form
(`NegD`, `dweight`); then twice the weight of the others, one more with an element of sign `-`
that is no atom (`rmeasure`).

* An element is replaced by its parts (`parts`), the arguments of the first step that knew it
  when that step is a construction at `add`, `neg` or `zero`, or a deconstruction at `add` or
  `neg`; the run knew them earlier.  Parts of an element with sign `+` that the run has as `KD`
  from no `d_neg_0` have sign `+` or a normal negation, so are no `NegD`.
* An element with sign `+` that the run has as `KD` from a step that is no deconstruction at
  `add` is read last: the sum of the rest, then the construction at `add`, or the deconstruction
  that reads the element (`readLast`; one step concludes `KD` of a term, `kd_unique`).
* A readable `NegD` element whose negation may be read (`NegReadable`) is negated by `d_neg_0`,
  and the negation is read last.  If the mode may not conclude the negation (`Mode.CanKD`), the
  run knows it or builds it (`Mode.free`), and it replaces the element with sign `+`.  Either way
  the `NegD` weight drops, so the cycle through the negation's parts ends.
* A `NegD` element whose negation is a sum of at most two terms the run knew earlier is
  replaced by them.
* A list whose elements that are no atom have sign `-` and no negative atoms is built as its
  Lankford normal form (`lankfordCloses`): the comb of its negative part (the sum of the list
  with every sign flipped and its positive atoms added), its negation, and the comb of that with
  the positive atoms, which are elements. A list of atoms is built so too (`atomsCloses`).

What is left (`AddBase`) is a list of atoms and readable terms with sign `-`, one of which has a
negative atom and a negation that may not be read (the run has `KD` of the negation from a
deconstruction at `add`) and that is no sum of at most two terms the run knew before the term
(`stuckCloses`, `DeductionRequirements.closureCoreSwap_of_base`).  Under a mode (`Mode`) the base
is `AddBaseM`, which is `AddBase` under normal deduction (`addBaseM_plain`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv gadd nfPair gList)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom gcoef coef)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Signed lists and their sums -/

section Sums

variable (S : Symbols Sig.toGTermSignature)

/-- The signed bag of a signed term. -/
def sflat (e : Bool × Sig.GTerm) : SBag Sig.toGTermSignature :=
  if e.1 then gflat S.add S.neg S.zero e.2 else (gflat S.add S.neg S.zero e.2).swap

/-- The signed bag of a signed list. -/
def sbag : List (Bool × Sig.GTerm) → SBag Sig.toGTermSignature
  | [] => ([], [])
  | e :: L => gadd (sflat S e) (sbag L)

/-- **The sum of a signed list**: the normal form of its signed bag. -/
def sval (L : List (Bool × Sig.GTerm)) : Sig.GTerm := gNF S.add S.neg S.zero (sbag S L)

/-- A term whose normal form is the sum. -/
def sexpr : List (Bool × Sig.GTerm) → Sig.GTerm
  | [] => .func S.zero []
  | e :: L => .func S.add [if e.1 then e.2 else .func S.neg [e.2], sexpr L]

/-- The coefficient of an atom in a signed term. -/
def scoef (x : Sig.GTerm) (e : Bool × Sig.GTerm) : Int :=
  if e.1 then coef S.add S.neg S.zero x e.2 else - coef S.add S.neg S.zero x e.2

variable {S}

theorem gcoef_sflat (x : Sig.GTerm) (e : Bool × Sig.GTerm) :
    gcoef x (sflat S e) = scoef S x e := by
  unfold sflat scoef coef
  split <;> simp

theorem gcoef_sbag (x : Sig.GTerm) :
    ∀ L : List (Bool × Sig.GTerm), gcoef x (sbag S L) = (L.map (scoef S x)).sum
  | [] => by simp [sbag]
  | e :: L => by simp [sbag, gcoef_sflat, gcoef_sbag x L]

theorem sbag_atoms : ∀ (L : List (Bool × Sig.GTerm)) (v : Sig.GTerm), DHGroup.InBag v (sbag S L) →
    IsGAtom S.add S.neg S.zero v
  | [], v, h => by simp [sbag, DHGroup.InBag] at h
  | e :: L, v, h => by
      rcases DHGroup.inBag_gadd h with h | h
      · unfold sflat at h
        split at h
        · exact DHGroup.isGAtom_of_inBag h
        · exact DHGroup.atoms_swap_gflat _ v h
      · exact sbag_atoms L v h

/-- The coefficients of the sum are the list's. -/
theorem coef_sval (L : List (Bool × Sig.GTerm)) (x : Sig.GTerm) :
    coef S.add S.neg S.zero x (sval S L) = (L.map (scoef S x)).sum := by
  rw [sval, DHGroup.coef_gNF (sbag_atoms L), gcoef_sbag]

/-- Two lists with the same coefficients have the same sum. -/
theorem sval_congr {L L' : List (Bool × Sig.GTerm)}
    (h : ∀ x, (L.map (scoef S x)).sum = (L'.map (scoef S x)).sum) : sval S L = sval S L' :=
  DHGroup.gNF_congr fun x => by rw [gcoef_sbag, gcoef_sbag, h]

/-- Sums of integers along permuted lists agree. -/
theorem perm_sum_int {α : Type} {f : α → Int} {L L' : List α} (h : L.Perm L') :
    (L.map f).sum = (L'.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Sums of naturals along permuted lists agree. -/
theorem perm_sum_nat {α : Type} {f : α → Nat} {L L' : List α} (h : L.Perm L') :
    (L.map f).sum = (L'.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sval_perm {L L' : List (Bool × Sig.GTerm)} (h : L.Perm L') : sval S L = sval S L' :=
  sval_congr fun _ => perm_sum_int h

variable {T : GTheory Sig} (hmod : ModuleCarrier T S)
include hmod

/-- **The sum is the normal form of the list's expression**, for normal elements. -/
theorem normTerm_sexpr :
    ∀ L : List (Bool × Sig.GTerm), (∀ e ∈ L, T.normTerm e.2 = e.2) →
      T.normTerm (sexpr S L) = sval S L
  | [], _ => by
      rw [sexpr, hmod.normTerm_zero]
      rfl
  | e :: L, hL => by
      have he := hL e (by simp)
      rw [sexpr, hmod.normTerm_add, normTerm_sexpr L (fun e' h => hL e' (by simp [h]))]
      refine DHGroup.gNF_congr fun x => ?_
      have h1 := coef_sval (S := S) L x
      simp only [coef] at h1
      rw [DHGroup.gcoef_gadd, h1, gcoef_sbag, List.map_cons, List.sum_cons]
      congr 1
      unfold scoef
      split
      · rw [he]; rfl
      · rw [hmod.normTerm_neg, he]
        exact DHGroup.coef_ginv x e.2

/-- The sum of a list of normal forms is a normal form. -/
theorem sval_normal {L : List (Bool × Sig.GTerm)} (hL : ∀ e ∈ L, T.normTerm e.2 = e.2) :
    T.normTerm (sval S L) = sval S L := by
  rw [← normTerm_sexpr hmod L hL, T.normTerm_idempotent]

/-- **A sum of two normal forms** is the sum of their list. -/
theorem normTerm_add_eq_sval {p q : Sig.GTerm} (hp : T.normTerm p = p) (hq : T.normTerm q = q) :
    T.normTerm (.func S.add [p, q]) = sval S [(true, p), (true, q)] := by
  rw [hmod.normTerm_add, hp, hq]
  refine DHGroup.gNF_congr fun x => ?_
  rw [DHGroup.gcoef_gadd, gcoef_sbag]
  simp [scoef, coef]

/-- **A normal form added to a sum** is the sum of the longer list. -/
theorem normTerm_add_sval {c : Sig.GTerm} (hc : T.normTerm c = c) {L : List (Bool × Sig.GTerm)}
    (hL : ∀ e ∈ L, T.normTerm e.2 = e.2) :
    T.normTerm (.func S.add [c, sval S L]) = sval S ((true, c) :: L) := by
  rw [hmod.normTerm_add, hc, sval_normal hmod hL]
  refine DHGroup.gNF_congr fun x => ?_
  have h1 := coef_sval (S := S) L x
  simp only [coef] at h1
  rw [DHGroup.gcoef_gadd, h1, gcoef_sbag, List.map_cons, List.sum_cons]
  simp [scoef, coef]

/-- The coefficients of a sum of two normal forms. -/
theorem coef_add {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b)
    (x : Sig.GTerm) :
    coef S.add S.neg S.zero x (T.normTerm (.func S.add [a, b])) =
      coef S.add S.neg S.zero x a + coef S.add S.neg S.zero x b := by
  rw [hmod.normTerm_add, ha, hb, DHGroup.coef_gmul]

/-- The coefficients of the negation of a normal form. -/
theorem coef_neg {a : Sig.GTerm} (ha : T.normTerm a = a) (x : Sig.GTerm) :
    coef S.add S.neg S.zero x (T.normTerm (.func S.neg [a])) = - coef S.add S.neg S.zero x a := by
  rw [hmod.normTerm_neg, ha, DHGroup.coef_ginv]

/-- `neg` is no symbol the canonical arrangement reorders. -/
theorem acCanon_neg {a : Sig.GTerm} (ha : T.normTerm a = a) :
    T.acCanon (.func S.neg [a]) = .func S.neg [a] := by
  have ha' := T.acCanon_law.normal a
  rw [ha] at ha'
  obtain ⟨R, rfl, -⟩ := hmod
  show AC.acNorm R.ac _ = _
  rw [AC.acNorm_func_id R.ac S.neg [a] (.inr (by simp))]
  simp only [List.map_cons, List.map_nil]
  rw [show AC.acNorm R.ac a = a from ha']

omit hmod in
/-- A comb of two terms or more is a sum. -/
theorem encode_ne_neg {L : List Sig.GTerm} (hL : 2 ≤ L.length) (bs : List Sig.GTerm) :
    Tamalean.Engine.Theories.Xor.encode S.add S.zero L ≠ .func S.neg bs := by
  obtain ⟨L', z, rfl⟩ : ∃ L' z, L = L' ++ [z] :=
    ⟨L.dropLast, L.getLast (List.ne_nil_of_length_pos (by omega)),
      (List.dropLast_append_getLast _).symm⟩
  have hL' : L' ≠ [] := by
    rintro rfl
    simp at hL
  rw [DHGroup.encode_append_one hL']
  intro h
  exact (DeductionRequirements.symbols_ne S).1 (GTerm.func.inj h).1

/-- **A term whose negation is its own normal form has no negative atom**: a normal form headed
by `neg` is the negation of the comb of its negative atoms. -/
theorem pure_of_negNormal {a : Sig.GTerm} (ha : T.normTerm a = a)
    (hn : T.normTerm (.func S.neg [a]) = .func S.neg [a]) :
    (gflat S.add S.neg S.zero a).2 = [] := by
  have hat : ∀ v, DHGroup.InBag v (gflat S.add S.neg S.zero a) →
      IsGAtom S.add S.neg S.zero v := fun v hv => DHGroup.isGAtom_of_inBag hv
  -- the bag of a normal form is its canonical pair
  have hred : nfPair (gflat S.add S.neg S.zero a) = gflat S.add S.neg S.zero a := by
    have h1 := DHGroup.gflat_gNF hat
    rw [hmod.gNF_gflat ha] at h1
    exact h1.symm
  rw [hmod.normTerm_neg, ha, ginv, DHGroup.gNF_def, DHGroup.genc_def] at hn
  -- the comb is a single negation, so the negation has no positive atom
  have hP : (nfPair (gflat S.add S.neg S.zero a).swap).1 = [] := by
    generalize hPQ : nfPair (gflat S.add S.neg S.zero a).swap = X at hn
    obtain ⟨P, Q⟩ := X
    have hPat : ∀ v ∈ P, IsGAtom S.add S.neg S.zero v := fun v hv => by
      have h := DHGroup.mem_nfPair (X := (gflat S.add S.neg S.zero a).swap) (v := v)
        (by rw [hPQ]; exact Or.inl hv)
      exact hat v (Or.symm h)
    dsimp only at hn ⊢
    cases Q with
    | nil =>
        rw [DHGroup.gList_nil] at hn
        match P, hPat, hn with
        | [], _, hn =>
            exact absurd (GTerm.func.inj hn).1 (DeductionRequirements.symbols_ne S).2.2.symm
        | [x], hPat, hn => exact absurd hn ((hPat x (by simp)).2.1 a)
        | _ :: _ :: _, _, hn => exact absurd hn (encode_ne_neg (by simp) _)
    | cons q qs =>
        rw [DHGroup.gList_cons] at hn
        cases P with
        | nil => rfl
        | cons x P =>
            refine absurd hn (encode_ne_neg ?_ _)
            rw [(Tamalean.Metatheory.Sorted.perm_sortedInsert _ _).length_eq]
            simp
  -- a negative atom would be a positive one of the negation
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  have h1 := (DHGroup.count_nfPair x (gflat S.add S.neg S.zero a).swap).1
  rw [hP] at h1
  have hd := (DHGroup.reduced_nfPair (gflat S.add S.neg S.zero a)).disjoint x
  rw [hred] at hd
  have := List.count_pos_iff.mpr hx
  simp only [List.count_nil, Prod.fst_swap, Prod.snd_swap] at h1
  omega

end Sums

/-! ## When the run first knew a term -/

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The first `m ≤ n` at which `p` holds, else `n`. -/
def firstUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (firstUpTo p n) then firstUpTo p n else n + 1

theorem firstUpTo_spec (p : Nat → Bool) : ∀ n,
    firstUpTo p n ≤ n ∧ (∀ m < firstUpTo p n, p m = false) ∧
      (firstUpTo p n < n → p (firstUpTo p n) = true)
  | 0 => ⟨Nat.le_refl 0, fun m hm => absurd hm (Nat.not_lt_zero m),
      fun h => absurd h (Nat.lt_irrefl 0)⟩
  | n + 1 => by
      obtain ⟨h1, h2, h3⟩ := firstUpTo_spec p n
      by_cases hp : p (firstUpTo p n) = true
      · have he : firstUpTo p (n + 1) = firstUpTo p n := by simp [firstUpTo, hp]
        rw [he]
        exact ⟨by omega, h2, fun _ => hp⟩
      · have hf : firstUpTo p n = n := by
          by_contra hne
          exact hp (h3 (by omega))
        have he : firstUpTo p (n + 1) = n + 1 := by simp [firstUpTo, hp]
        rw [he]
        refine ⟨Nat.le_refl _, fun m hm => ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
        by_cases hmn : m < n
        · exact h2 m (by omega)
        · obtain rfl : m = n := by omega
          rw [← hf]
          simpa using hp

/-- **When the run first knew a term**: the length of its shortest prefix that knows it. -/
def kidx (acc : GDetailedTrace Sig) (u : Sig.GTerm) : Nat :=
  firstUpTo (fun n => knownIn (acc.take n) u) acc.length

theorem kidx_le {acc : GDetailedTrace Sig} {u : Sig.GTerm} {n : Nat}
    (h : knownIn (acc.take n) u = true) : kidx acc u ≤ n := by
  obtain ⟨-, h2, -⟩ := firstUpTo_spec (fun n => knownIn (acc.take n) u) acc.length
  by_contra hlt
  have := h2 n (by unfold kidx at hlt; omega)
  simp [h] at this

theorem kidx_spec {acc : GDetailedTrace Sig} {u : Sig.GTerm} (h : knownIn acc u = true) :
    knownIn (acc.take (kidx acc u)) u = true := by
  obtain ⟨h1, -, h3⟩ := firstUpTo_spec (fun n => knownIn (acc.take n) u) acc.length
  unfold kidx
  by_cases hlt : firstUpTo (fun n => knownIn (acc.take n) u) acc.length < acc.length
  · exact h3 hlt
  · have he : firstUpTo (fun n => knownIn (acc.take n) u) acc.length = acc.length := by omega
    rw [he, List.take_length]
    exact h

/-- **The first step that knew a term** concludes `KU` or `KD` of it; the run before it does
not know it. -/
theorem first_knowing {acc : GDetailedTrace Sig} {u : Sig.GTerm} (h : knownIn acc u = true) :
    ∃ j, ∃ hj : j < acc.length, kidx acc u = j + 1 ∧ knownIn (acc.take j) u = false ∧
      (GFact.KU u ∈ acc[j].conclusion ∨ GFact.KD u ∈ acc[j].conclusion) := by
  have hk := kidx_spec h
  have hmin : ∀ m < kidx acc u, knownIn (acc.take m) u = false := fun m hm => by
    cases hm' : knownIn (acc.take m) u
    · rfl
    · exact absurd (kidx_le hm') (by omega)
  cases hki : kidx acc u with
  | zero => rw [hki] at hk; simp [knownIn, kuConcludedIn, kdConcludedIn] at hk
  | succ j =>
    rw [hki] at hk
    have hjk := hmin j (by omega)
    have hj : j < acc.length := by
      by_contra hge
      rw [List.take_of_length_le (by omega)] at hk hjk
      rw [hk] at hjk
      cases hjk
    refine ⟨j, hj, rfl, hjk, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hj] at hk
    simp only [knownIn, kuConcludedIn, kdConcludedIn, List.any_append, Option.toList_some,
      List.any_cons, List.any_nil, Bool.or_false] at hk hjk
    simp only [Bool.or_eq_false_iff] at hjk
    rw [hjk.1, hjk.2] at hk
    simpa using hk

theorem kidx_le_length (acc : GDetailedTrace Sig) (u : Sig.GTerm) : kidx acc u ≤ acc.length :=
  (firstUpTo_spec _ _).1

/-- **When the run first knew a term does not change when the run goes on.** -/
theorem kidx_append {acc : GDetailedTrace Sig} {u : Sig.GTerm} (h : knownIn acc u = true)
    (blk : GDetailedTrace Sig) : kidx (acc ++ blk) u = kidx acc u := by
  have hle := kidx_le_length acc u
  have hs := kidx_spec h
  apply Nat.le_antisymm
  · apply kidx_le
    rw [List.take_append_of_le_length hle]
    exact hs
  · have h1 : knownIn ((acc ++ blk).take (kidx (acc ++ blk) u)) u = true :=
      kidx_spec (knownIn_append blk h)
    have h2 : kidx (acc ++ blk) u ≤ acc.length := Nat.le_trans (kidx_le (by
      rw [List.take_append_of_le_length hle]; exact hs)) hle
    rw [List.take_append_of_le_length h2] at h1
    exact kidx_le h1

end Runs

/-! ## The parts of a known term -/

section Parts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}

variable (S) in
/-- **A term the run has as `KD` from a step other than a deconstruction at `add` or `neg`.** -/
def Readable (acc : GDetailedTrace Sig) (u : Sig.GTerm) : Prop :=
  ∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
    (∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.add i) ∧
    st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.neg 0

/-- A term off the layer is an atom of the sum. -/
theorem isGAtom_of_offLayer {inT : Sig.FunSym → Bool}
    (hsyms : inT S.add = true ∧ inT S.neg = true ∧ inT S.zero = true) {u : Sig.GTerm}
    (h : onLayer inT u = false) : IsGAtom S.add S.neg S.zero u := by
  match u, h with
  | .fresh _, _ => exact DHGroup.isGAtom_fresh _
  | .const _, _ => exact DHGroup.isGAtom_const _
  | .metaVar e, _ => exact e.elim
  | .func f bs, h =>
      simp only [onLayer] at h
      refine DHGroup.isGAtom_func ?_ ?_ ?_ <;> rintro ⟨rfl, -⟩
      · rw [hsyms.1] at h; cases h
      · rw [hsyms.2.1] at h; cases h
      · rw [hsyms.2.2] at h; cases h

/-- A term that is no atom of the sum is on the layer. -/
theorem onLayer_of_not_atom {inT : Sig.FunSym → Bool}
    (hsyms : inT S.add = true ∧ inT S.neg = true ∧ inT S.zero = true) {u : Sig.GTerm}
    (h : ¬ IsGAtom S.add S.neg S.zero u) : onLayer inT u = true := by
  cases hl : onLayer inT u
  · exact absurd (isGAtom_of_offLayer hsyms hl) h
  · rfl

variable (C : DeductionRequirements registry S) (hmod : ModuleCarrier registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)

include hmod hsyms in
/-- **The parts of a known term**: an atom of the sum, a readable term, or at most two signed
terms the run knew earlier, with its coefficients: the arguments of the first step that knew
it, a construction at `add`, `neg` or `zero`, or a deconstruction at `add` or `neg`.  A part
with sign `-` is the argument of a normal construction at `neg`, or of a `d_neg_0` that
concluded the term. -/
theorem parts {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc)
    {u : Sig.GTerm} (hk : Known t u) :
    IsGAtom S.add S.neg S.zero u ∨ Readable S acc u ∨
      ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧
          kidx acc p.2 < kidx acc u) ∧
        (∀ x, (P.map (scoef S x)).sum = coef S.add S.neg S.zero x u) ∧
        ((∀ p ∈ P, p.1 = true ∨
            registry.theory.normTerm (.func S.neg [p.2]) = .func S.neg [p.2]) ∨
          ∃ st ∈ acc, GFact.KD u ∈ st.conclusion ∧
            st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.neg 0) := by
  obtain ⟨har, hneg, hzer⟩ := DeductionRequirements.arities S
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
  -- a sum or a negation of arguments the run knew before
  have hsum : ∀ args' : List Sig.GTerm, (∀ x ∈ args', registry.theory.normTerm x = x) →
      (∀ k (hk : k < args'.length), Known t args'[k] ∧ kidx acc args'[k] < kidx acc u) →
      (args'.length = 2 ∧ u = registry.theory.normTerm (.func S.add args') ∨
        args'.length = 1 ∧ u = registry.theory.normTerm (.func S.neg args')) →
      ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧
          kidx acc p.2 < kidx acc u) ∧
        (∀ x, (P.map (scoef S x)).sum = coef S.add S.neg S.zero x u) ∧
        ∀ p ∈ P, p.1 = true ∨ args' = [p.2] := by
    intro args' hnorm hpk h
    rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · obtain ⟨b₁, b₂, rfl⟩ := List.length_eq_two.mp hl
      have h₁ := hpk 0 (by simp)
      have h₂ := hpk 1 (by simp)
      have hb₁ := hnorm b₁ (by simp)
      have hb₂ := hnorm b₂ (by simp)
      refine ⟨[(true, b₁), (true, b₂)], by simp, ?_, fun x => ?_, fun p hp => .inl ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hb₁, by simpa using h₁⟩
        · exact ⟨hb₂, by simpa using h₂⟩
      · rw [hu, coef_add hmod hb₁ hb₂]
        simp [scoef]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
      have h₁ := hpk 0 (by simp)
      have hb := hnorm b (by simp)
      refine ⟨[(false, b)], by simp, ?_, fun x => ?_, fun p hp => .inr ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact ⟨hb, by simpa using h₁⟩
      · rw [hu, coef_neg hmod hb]
        simp [scoef]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        rfl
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
      · exact DHGroup.isGAtom_const c
      · simp [GTerm.IsConst] at this
    · -- a fresh name
      have hFr := AttackerRules.genFresh_consumes_fresh (dt := [acc[j]]) (p := 0) (by simp) hgf hKU
      have hFrs : GFact.Fr u ∈ s₁ := hT.premise_avail _ (Multiset.mem_of_mem_filter hFr)
      have := reachable_Fr_isFresh registry C.normal.payload hs₁ hFrs
      left
      rcases u with e | n | _ | ⟨_, _⟩
      · exact e.elim
      · exact DHGroup.isGAtom_fresh n
      · simp [GTerm.IsFresh] at this
      · simp [GTerm.IsFresh] at this
    · -- a construction
      have hu' : u = registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
        rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hKU
        exact hKU
      set args' := (constructionArgs acc[j].valuation g).map registry.theory.normTerm
        with hargs'
      have hua : u = registry.theory.normTerm (.func g args') := by
        rw [hu']
        exact registry.theory.normFunc_congr g _ _
          (by simp [hargs', List.map_map, Function.comp_def, hidem])
      have hlen' : args'.length = Sig.funArity g := by simp [hargs', constructionArgs]
      have hnorm' : ∀ x ∈ args', registry.theory.normTerm x = x := fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact hidem y
      have hpk : ∀ k (hk : k < args'.length),
          Known t args'[k] ∧ kidx acc args'[k] < kidx acc u := fun k hk => by
        have h := construction_mem_premise hr (hlen' ▸ hk)
        rw [hth] at h
        exact hprem _ (.inl (by simpa [hargs', constructionArgs] using h))
      cases hgT : C.normal.inT g with
      | false =>
          left
          rw [hu']
          exact isGAtom_of_offLayer hsyms (C.normal.roots g hgd hgT _).1
      | true =>
          have hN1 : registry.theory.normTerm (.func g args') =
              registry.theory.acCanon (.func g args') := by
            have h := (hnd.1 _ hst).1 g hgT hr
            rw [hth] at h
            simpa [deduction, normalApp, hargs'] using h
          by_cases hga : g = S.add
          · subst hga
            obtain ⟨P, hPl, hP, hPc, hPs⟩ := hsum args' hnorm' hpk (.inl ⟨hlen'.trans har, hua⟩)
            refine .inr (.inr ⟨P, hPl, hP, hPc, .inl fun p hp => (hPs p hp).imp_right fun h => ?_⟩)
            have := hlen'.trans har
            rw [h] at this
            simp at this
          by_cases hgn : g = S.neg
          · subst hgn
            obtain ⟨P, hPl, hP, hPc, hPs⟩ := hsum args' hnorm' hpk (.inr ⟨hlen'.trans hneg, hua⟩)
            refine .inr (.inr ⟨P, hPl, hP, hPc, .inl fun p hp => (hPs p hp).imp_right fun h => ?_⟩)
            rw [h] at hN1
            have hpn : registry.theory.normTerm p.2 = p.2 := hnorm' p.2 (by simp [h])
            rw [hN1, acCanon_neg hmod hpn]
          by_cases hgz : g = S.zero
          · subst hgz
            have hnil : args' = [] := List.length_eq_zero_iff.mp (hlen'.trans hzer)
            refine .inr (.inr ⟨[], by simp, by simp, fun x => ?_, .inl (by simp)⟩)
            rw [hua, hnil, hmod.normTerm_zero, DHGroup.coef_one]
            rfl
          left
          obtain ⟨bs, hbs⟩ := registry.theory.acCanon_law.head g args'
          rw [hua, hN1, hbs]
          exact DHGroup.isGAtom_func (fun h => hga h.1) (fun h => hgn h.1) (fun h => hgz h.1)
  · -- a deconstruction at `add` or `neg`, or a readable term
    have hdec : ∀ {g i}, acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i →
        ∃ args' : List Sig.GTerm, (∀ x ∈ args', registry.theory.normTerm x = x) ∧
          (∀ k (hk : k < args'.length), Known t args'[k] ∧ kidx acc args'[k] < kidx acc u) ∧
          args'.length = Sig.funArity g ∧ u = registry.theory.normTerm (.func g args') := by
      intro g i hr
      have hu' : u = registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
        rw [deconstruction_mem_conclusion hr, hth, GFact.KD.injEq] at hKD
        exact hKD
      refine ⟨(constructionArgs acc[j].valuation g).map registry.theory.normTerm, ?_, ?_,
        by simp [constructionArgs], ?_⟩
      · intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact hidem y
      · intro k hk
        have hk' : k < Sig.funArity g := by simpa [constructionArgs] using hk
        have h := deconstruction_mem_premise hr hk'
        rw [hth] at h
        refine hprem _ ?_
        split at h
        · exact .inr (by simpa [constructionArgs] using h)
        · exact .inl (by simpa [constructionArgs] using h)
      · rw [hu']
        exact registry.theory.normFunc_congr g _ _
          (by simp [List.map_map, Function.comp_def, hidem])
    by_cases hra : ∃ i, acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.add i
    · obtain ⟨i, hr⟩ := hra
      obtain ⟨args', hnorm', hpk, hl, hu⟩ := hdec hr
      obtain ⟨P, hPl, hP, hPc, hPs⟩ := hsum args' hnorm' hpk (.inl ⟨hl.trans har, hu⟩)
      refine .inr (.inr ⟨P, hPl, hP, hPc, .inl fun p hp => (hPs p hp).imp_right fun h => ?_⟩)
      have := hl.trans har
      rw [h] at this
      simp at this
    by_cases hrn : acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.neg 0
    · obtain ⟨args', hnorm', hpk, hl, hu⟩ := hdec hrn
      obtain ⟨P, hPl, hP, hPc, -⟩ := hsum args' hnorm' hpk (.inr ⟨hl.trans hneg, hu⟩)
      exact .inr (.inr ⟨P, hPl, hP, hPc, .inr ⟨acc[j], hst, hKD, hrn⟩⟩)
    exact .inr (.inl ⟨acc[j], hst, hKD, fun i h => hra ⟨i, h⟩, hrn⟩)

end Parts

/-! ## The closure at `add` -/

section Closure

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

variable (registry) (D : TheoryDeduction Sig) (S : Symbols Sig.toGTermSignature) in
/-- **A block extends the run to one that knows the list's sum.** -/
def SumCloses (acc : GDetailedTrace Sig) (t : GState Sig) (L : List (Bool × Sig.GTerm)) : Prop :=
  ∃ blk t', Extends registry D acc t blk t' ∧ Known t' (sval S L)

variable (registry) (D : TheoryDeduction Sig) (S : Symbols Sig.toGTermSignature) in
/-- **The negation of a term may be read**: `d_neg_0` is admitted on it, and no deconstruction
at `add` of the run concluded `KD` of the negation. -/
def NegReadable (acc : GDetailedTrace Sig) (c : Sig.GTerm) : Prop :=
  D.normalApp S.neg [c] = false ∧
    ¬ ∃ st ∈ acc, GFact.KD (registry.theory.normTerm (.func S.neg [c])) ∈ st.conclusion ∧
      ∃ i, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.add i

variable (registry) (D : TheoryDeduction Sig) (S : Symbols Sig.toGTermSignature) in
/-- **What is left of the closure at `add`**: the sum of a list of known normal forms, each an
atom of the sum or, with sign `-`, a readable term, one of which has a negative atom and a
negation that may not be read (`NegReadable`: in practice, the run has `KD` of the negation
from a deconstruction at `add`) and that is no sum of at most two terms the run knew before the
term. -/
def AddBase : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} (L : List (Bool × Sig.GTerm)),
    GSteps registry initialState acc t → normalDeduction D acc → DerivedOnce acc →
    (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2 ∧
      (IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧ Readable S acc e.2)) →
    (∃ c, (false, c) ∈ L ∧ ¬ IsGAtom S.add S.neg S.zero c ∧
      (gflat S.add S.neg S.zero c).2 ≠ [] ∧ ¬ NegReadable registry D S acc c ∧
      ¬ ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧ kidx acc p.2 < kidx acc c) ∧
        ∀ x, (P.map (scoef S x)).sum = - coef S.add S.neg S.zero x c) →
    SumCloses registry D S acc t L

/-- `SumCloses` under the mode `M`. -/
def SumClosesM {D : TheoryDeduction Sig} (M : Mode registry D) (S : Symbols Sig.toGTermSignature)
    (acc : GDetailedTrace Sig) (t : GState Sig) (L : List (Bool × Sig.GTerm)) : Prop :=
  ∃ blk t', M.Ext acc t blk t' ∧ Known t' (sval S L)

/-- **`AddBase` under the mode `M`**: under `Mode.plain` it is `AddBase` (`addBaseM_plain`). -/
def AddBaseM {D : TheoryDeduction Sig} (M : Mode registry D)
    (S : Symbols Sig.toGTermSignature) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} (L : List (Bool × Sig.GTerm)),
    GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
    (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2 ∧
      (IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧ Readable S acc e.2)) →
    (∃ c, (false, c) ∈ L ∧ ¬ IsGAtom S.add S.neg S.zero c ∧
      (gflat S.add S.neg S.zero c).2 ≠ [] ∧ ¬ NegReadable registry D S acc c ∧
      ¬ ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧ kidx acc p.2 < kidx acc c) ∧
        ∀ x, (P.map (scoef S x)).sum = - coef S.add S.neg S.zero x c) →
    SumClosesM M S acc t L

/-- `AddBase` is `AddBaseM` under normal deduction. -/
theorem addBaseM_plain {D : TheoryDeduction Sig} {S : Symbols Sig.toGTermSignature}
    (hn : NormalConstruction.Requirements registry) (hD : D.inT = hn.inT)
    (h : AddBase registry D S) : AddBaseM (Mode.plain hn hD) S :=
  fun L hacc hnd honce hL hc => h L hacc hnd honce hL hc

open Classical in
/-- The weight of a signed term: `3^(when the run first knew it)`, none for an atom of the sum. -/
noncomputable def eweight (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig)
    (e : Bool × Sig.GTerm) : Nat :=
  if IsGAtom S.add S.neg S.zero e.2 then 0 else 3 ^ kidx acc e.2

/-- The weight of a list. -/
noncomputable def sweight (S : Symbols Sig.toGTermSignature) (acc : GDetailedTrace Sig)
    (L : List (Bool × Sig.GTerm)) : Nat :=
  (L.map (eweight S acc)).sum

variable {S : Symbols Sig.toGTermSignature}

theorem eweight_le (acc : GDetailedTrace Sig) (e : Bool × Sig.GTerm) :
    eweight S acc e ≤ 3 ^ kidx acc e.2 := by
  unfold eweight
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem eweight_of_not {acc : GDetailedTrace Sig} {b : Bool} {u : Sig.GTerm}
    (h : ¬ IsGAtom S.add S.neg S.zero u) : eweight S acc (b, u) = 3 ^ kidx acc u := by
  unfold eweight
  simp only [h, ↓reduceIte]

theorem eweight_of_atom {acc : GDetailedTrace Sig} {b : Bool} {u : Sig.GTerm}
    (h : IsGAtom S.add S.neg S.zero u) : eweight S acc (b, u) = 0 := by
  unfold eweight
  simp only [h, ↓reduceIte]

theorem sweight_append (acc : GDetailedTrace Sig) (L L' : List (Bool × Sig.GTerm)) :
    sweight S acc (L ++ L') = sweight S acc L + sweight S acc L' := by
  simp [sweight]

/-- The weight of a list depends on its elements' terms alone. -/
theorem sweight_map_sign (acc : GDetailedTrace Sig) (f : Bool × Sig.GTerm → Bool)
    (L : List (Bool × Sig.GTerm)) :
    sweight S acc (L.map fun e => (f e, e.2)) = sweight S acc L := by
  unfold sweight
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun _ _ => rfl)

/-- A list of atoms weighs nothing. -/
theorem sweight_atoms (acc : GDetailedTrace Sig) :
    ∀ {P : List Sig.GTerm}, (∀ v ∈ P, IsGAtom S.add S.neg S.zero v) →
      sweight S acc (P.map fun v => (true, v)) = 0
  | [], _ => rfl
  | v :: P, h => by
      have ih := sweight_atoms acc (P := P) (fun w hw => h w (by simp [hw]))
      simp only [sweight, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, eweight_of_atom (h v (by simp))]

theorem three_pow_pos : ∀ k : Nat, 0 < 3 ^ k
  | 0 => by decide
  | k + 1 => by have := three_pow_pos k; rw [Nat.pow_succ]; omega

/-- At most two parts, each known earlier, weigh less than the term. -/
theorem sweight_parts {acc : GDetailedTrace Sig} {u : Sig.GTerm} {P : List (Bool × Sig.GTerm)}
    (hl : P.length ≤ 2) (hP : ∀ p ∈ P, kidx acc p.2 < kidx acc u) :
    sweight S acc P < 3 ^ kidx acc u := by
  have hb : ∀ p ∈ P, eweight S acc p * 3 ≤ 3 ^ kidx acc u := fun p hp => by
    have h1 := eweight_le (S := S) acc p
    have h2 : 3 ^ kidx acc p.2 * 3 ≤ 3 ^ kidx acc u := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (hP p hp)
    have h3 : eweight S acc p * 3 ≤ 3 ^ kidx acc p.2 * 3 := Nat.mul_le_mul_right 3 h1
    omega
  have h0 := three_pow_pos (kidx acc u)
  match P, hl with
  | [], _ => simpa [sweight] using h0
  | [a], _ =>
      have := hb a (by simp)
      simp only [sweight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | [a, b], _ =>
      have := hb a (by simp)
      have := hb b (by simp)
      simp only [sweight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

variable (S) in
/-- A list with an element of sign `-` that is no atom of the sum. -/
def NegComposite (L : List (Bool × Sig.GTerm)) : Prop :=
  ∃ e ∈ L, e.1 = false ∧ ¬ IsGAtom S.add S.neg S.zero e.2

theorem sum_map_erase {α : Type} [DecidableEq α] {f : α → Nat} {L : List α} {e : α}
    (he : e ∈ L) : (L.map f).sum = f e + ((L.erase e).map f).sum := by
  rw [perm_sum_nat (List.perm_cons_erase he), List.map_cons, List.sum_cons]

variable (registry S) in
/-- **An element of sign `-` whose negation is no normal form**, and no atom. -/
def NegD (e : Bool × Sig.GTerm) : Prop :=
  e.1 = false ∧ ¬ IsGAtom S.add S.neg S.zero e.2 ∧
    registry.theory.normTerm (.func S.neg [e.2]) ≠ .func S.neg [e.2]

theorem not_negD_true {u : Sig.GTerm} : ¬ NegD registry S (true, u) := fun h => by
  simp [NegD] at h

theorem sweight_erase {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)} {b : Bool}
    {u : Sig.GTerm} (he : (b, u) ∈ L) (hat : ¬ IsGAtom S.add S.neg S.zero u) :
    sweight S acc L = 3 ^ kidx acc u + sweight S acc (L.erase (b, u)) := by
  unfold sweight
  rw [sum_map_erase he, eweight_of_not hat]

open Classical in
variable (registry S) in
/-- The weight of a list's `NegD` elements. -/
noncomputable def dweight (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) : Nat :=
  (L.map fun e => if NegD registry S e then eweight S acc e else 0).sum

open Classical in
variable (registry S) in
/-- The weight of the other elements. -/
noncomputable def rweight (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) : Nat :=
  (L.map fun e => if NegD registry S e then 0 else eweight S acc e).sum

open Classical in
variable (registry S) in
/-- **The second component of the measure**: twice `rweight`, one more with an element of
sign `-` that is no atom. -/
noncomputable def rmeasure (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) : Nat :=
  2 * rweight registry S acc L + if NegComposite S L then 1 else 0

theorem dweight_add_rweight (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) :
    dweight registry S acc L + rweight registry S acc L = sweight S acc L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      simp only [dweight, rweight, sweight, List.map_cons, List.sum_cons] at ih ⊢
      split_ifs <;> omega

theorem dweight_append (acc : GDetailedTrace Sig) (L L' : List (Bool × Sig.GTerm)) :
    dweight registry S acc (L ++ L') = dweight registry S acc L + dweight registry S acc L' := by
  simp [dweight]

theorem rweight_append (acc : GDetailedTrace Sig) (L L' : List (Bool × Sig.GTerm)) :
    rweight registry S acc (L ++ L') = rweight registry S acc L + rweight registry S acc L' := by
  simp [rweight]

theorem dweight_cons_of_not {acc : GDetailedTrace Sig} {e : Bool × Sig.GTerm}
    (hd : ¬ NegD registry S e) (L : List (Bool × Sig.GTerm)) :
    dweight registry S acc (e :: L) = dweight registry S acc L := by
  simp [dweight, hd]

theorem dweight_erase_of_d {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)} {b : Bool}
    {u : Sig.GTerm} (he : (b, u) ∈ L) (hd : NegD registry S (b, u)) :
    dweight registry S acc L = 3 ^ kidx acc u + dweight registry S acc (L.erase (b, u)) := by
  unfold dweight
  rw [sum_map_erase he]
  simp only [hd, ↓reduceIte, eweight_of_not hd.2.1]

theorem dweight_erase_of_not {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)}
    {e : Bool × Sig.GTerm} (he : e ∈ L) (hd : ¬ NegD registry S e) :
    dweight registry S acc L = dweight registry S acc (L.erase e) := by
  unfold dweight
  rw [sum_map_erase he]
  simp only [hd, ↓reduceIte, Nat.zero_add]

theorem rweight_erase_of_not {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)} {b : Bool}
    {u : Sig.GTerm} (he : (b, u) ∈ L) (hd : ¬ NegD registry S (b, u))
    (hat : ¬ IsGAtom S.add S.neg S.zero u) :
    rweight registry S acc L = 3 ^ kidx acc u + rweight registry S acc (L.erase (b, u)) := by
  unfold rweight
  rw [sum_map_erase he]
  simp only [hd, ↓reduceIte, eweight_of_not hat]

theorem dweight_le (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) :
    dweight registry S acc L ≤ sweight S acc L := by
  have := dweight_add_rweight (registry := registry) (S := S) acc L
  omega

theorem rweight_le (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) :
    rweight registry S acc L ≤ sweight S acc L := by
  have := dweight_add_rweight (registry := registry) (S := S) acc L
  omega

/-- A list without `NegD` elements has `dweight` none. -/
theorem dweight_of_not {acc : GDetailedTrace Sig} :
    ∀ {L : List (Bool × Sig.GTerm)}, (∀ e ∈ L, ¬ NegD registry S e) →
      dweight registry S acc L = 0
  | [], _ => rfl
  | e :: L, h => by
      rw [dweight_cons_of_not (h e (by simp))]
      exact dweight_of_not fun e' he' => h e' (by simp [he'])

theorem rweight_of_not {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)}
    (h : ∀ e ∈ L, ¬ NegD registry S e) : rweight registry S acc L = sweight S acc L := by
  have := dweight_add_rweight (registry := registry) (S := S) acc L
  rw [dweight_of_not h] at this
  omega

theorem dweight_run_append {acc : GDetailedTrace Sig} (blk : GDetailedTrace Sig)
    {L : List (Bool × Sig.GTerm)} (hL : ∀ e ∈ L, knownIn acc e.2 = true) :
    dweight registry S (acc ++ blk) L = dweight registry S acc L := by
  unfold dweight
  congr 1
  refine List.map_congr_left fun e he => ?_
  unfold eweight
  rw [kidx_append (hL e he)]

theorem rmeasure_le (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) :
    rmeasure registry S acc L ≤ 2 * rweight registry S acc L + 1 := by
  unfold rmeasure
  split <;> omega

theorem rmeasure_ge (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) :
    2 * rweight registry S acc L ≤ rmeasure registry S acc L := by
  unfold rmeasure
  split <;> omega

theorem rmeasure_of_not {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)}
    (h : ¬ NegComposite S L) : rmeasure registry S acc L = 2 * rweight registry S acc L := by
  unfold rmeasure
  simp only [h, ↓reduceIte, Nat.add_zero]

theorem rmeasure_of_neg {acc : GDetailedTrace Sig} {L : List (Bool × Sig.GTerm)}
    (h : NegComposite S L) : rmeasure registry S acc L = 2 * rweight registry S acc L + 1 := by
  unfold rmeasure
  simp only [h, ↓reduceIte]

/-- Parts signed as the term they replace. -/
theorem sum_scoef_sign (s : Bool) (x : Sig.GTerm) :
    ∀ P : List (Bool × Sig.GTerm),
      ((P.map fun p => (s == p.1, p.2)).map (scoef S x)).sum =
        if s then (P.map (scoef S x)).sum else - (P.map (scoef S x)).sum
  | [] => by cases s <;> simp
  | ⟨b, v⟩ :: P => by
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        sum_scoef_sign s x P]
      cases s <;> cases b <;> simp [scoef] <;> omega

/-- The list with every sign flipped. -/
def sflip (L : List (Bool × Sig.GTerm)) : List (Bool × Sig.GTerm) := L.map fun e => (!e.1, e.2)

theorem sum_scoef_sflip (x : Sig.GTerm) :
    ∀ L : List (Bool × Sig.GTerm), ((sflip L).map (scoef S x)).sum = - (L.map (scoef S x)).sum
  | [] => by simp [sflip]
  | ⟨b, v⟩ :: L => by
      have ih := sum_scoef_sflip x L
      simp only [sflip, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      cases b <;> simp [scoef] <;> omega

/-- Known atoms with sign `+` sum to their counts. -/
theorem sum_scoef_atoms (x : Sig.GTerm) :
    ∀ {P : List Sig.GTerm}, (∀ v ∈ P, IsGAtom S.add S.neg S.zero v) →
      (((P.map fun v => (true, v)).map (scoef S x)).sum = (List.count x P : Int))
  | [], _ => by simp
  | v :: P, h => by
      have ih := sum_scoef_atoms x (P := P) (fun w hw => h w (by simp [hw]))
      have hv : scoef S x (true, v) = (List.count x [v] : Int) := by
        show coef S.add S.neg S.zero x v = _
        rw [coef, DHGroup.gflat_atom (h v (by simp))]
        simp [DHGroup.gcoef]
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, hv,
        show v :: P = [v] ++ P from rfl, List.count_append]
      push_cast
      omega

/-- An element of sign `-` without negative atoms adds no positive coefficient. -/
theorem scoef_false_nonpos {u : Sig.GTerm} (h : (gflat S.add S.neg S.zero u).2 = [])
    (x : Sig.GTerm) : scoef S x (false, u) ≤ 0 := by
  show - coef S.add S.neg S.zero x u ≤ 0
  unfold coef DHGroup.gcoef
  rw [h, List.count_nil]
  omega

theorem exists_pos_of_sum_pos {α : Type} {f : α → Int} :
    ∀ {L : List α}, 0 < (L.map f).sum → ∃ a ∈ L, 0 < f a
  | [], h => by simp at h
  | a :: L, h => by
      rw [List.map_cons, List.sum_cons] at h
      by_cases ha : 0 < f a
      · exact ⟨a, by simp, ha⟩
      · obtain ⟨b, hb, hb'⟩ := exists_pos_of_sum_pos (f := f) (L := L) (by omega)
        exact ⟨b, by simp [hb], hb'⟩

end Closure

/-! ## The base without composites: combs of known terms -/

section Combs

open Tamalean.Engine.Theories.Xor (encode)

variable {S : Symbols Sig.toGTermSignature}

/-- An atom of a list's signed bag is an atom of one of its elements. -/
theorem inBag_sbag : ∀ {L : List (Bool × Sig.GTerm)} {v : Sig.GTerm},
    DHGroup.InBag v (sbag S L) → ∃ e ∈ L, DHGroup.InBag v (gflat S.add S.neg S.zero e.2)
  | [], v, h => by simp [sbag, DHGroup.InBag] at h
  | e :: L, v, h => by
      rcases DHGroup.inBag_gadd h with h | h
      · refine ⟨e, by simp, ?_⟩
        unfold sflat at h
        split at h
        · exact h
        · exact Or.symm h
      · obtain ⟨e', he', h'⟩ := inBag_sbag h
        exact ⟨e', by simp [he'], h'⟩

/-- An element of a comb is a subterm of it. -/
theorem isSubterm_encode {x : Sig.GTerm} :
    ∀ {xs : List Sig.GTerm}, x ∈ xs → x.IsSubterm (encode S.add S.zero xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton ys a ih =>
      intro h
      by_cases hys : ys = []
      · subst hys
        obtain rfl : x = a := by simpa using h
        exact .refl _
      rw [DHGroup.encode_append_one hys]
      rcases List.mem_append.mp h with h | h
      · exact .func (by simp) (ih h)
      · obtain rfl : x = a := by simpa using h
        exact .func (by simp) (.refl _)

end Combs

namespace DeductionRequirements

open Tamalean.Engine.Theories.Xor (encode)

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (hmod : ModuleCarrier registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)

include hsyms in
/-- **A normal comb of known terms closes**: one normal construction at `add` per element. -/
theorem combCloses {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc) :
    ∀ xs : List Sig.GTerm, xs ≠ [] →
      registry.theory.normTerm (encode S.add S.zero xs) = encode S.add S.zero xs →
      (∀ x ∈ xs, Known t x) →
      ∃ blk t', M.Ext acc t blk t' ∧ Known t' (encode S.add S.zero xs) := by
  obtain ⟨har, -, -⟩ := arities S
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton ys a ih =>
      intro _ hT hk
      by_cases hys : ys = []
      · subst hys
        exact ⟨[], t, M.refl hnd t, by simpa [encode] using hk a (by simp)⟩
      rw [DHGroup.encode_append_one hys] at hT ⊢
      have hsub : ∀ u, u.IsSubterm (.func S.add [encode S.add S.zero ys, a]) →
          registry.theory.normTerm u = u :=
        fun u hu => registry.theory.subtermNormal _ _ hT hu
      have hys' := hsub (encode S.add S.zero ys) (.func (by simp) (.refl _))
      have ha := hsub a (.func (by simp) (.refl _))
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ :=
        ih hys hys' (fun x hx => hk x (List.mem_append_left _ hx))
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_normal (M := M)
        (args := [encode S.add S.zero ys, a]) (he₁.steps hacc) he₁.criterion
        hsyms.1 (by simp [har])
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h <;> rw [h]
          · exact ⟨hys', hk₁⟩
          · exact ⟨ha, (hk a (by simp)).mono he₁.le.2⟩)
        (normalApp_of_normal hT)
      exact ⟨blk₁ ++ blk₂, t₂, he₁.trans he₂, by rwa [hT] at hk₂⟩

include hmod hsyms in
/-- **A sum closes Lankford-wise** when the atoms of its positive part are known and the comb of
its negative part closes: the negation of that comb, then the comb of it with the positive atoms,
each a normal construction. -/
theorem lankfordCloses {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc)
    (L : List (Bool × Sig.GTerm)) (hT : registry.theory.normTerm (sval S L) = sval S L)
    (hP : ∀ v ∈ (nfPair (sbag S L)).1, Known t v)
    (hN : (nfPair (sbag S L)).2 ≠ [] →
      registry.theory.normTerm (encode S.add S.zero (nfPair (sbag S L)).2) =
        encode S.add S.zero (nfPair (sbag S L)).2 →
      ∃ blk t₁, M.Ext acc t blk t₁ ∧
        Known t₁ (encode S.add S.zero (nfPair (sbag S L)).2)) :
    SumClosesM M S acc t L := by
  obtain ⟨-, hneg, hzer⟩ := arities S
  have hsv : sval S L = encode S.add S.zero
      (gList S.add S.neg S.zero (nfPair (sbag S L)).1 (nfPair (sbag S L)).2) := rfl
  unfold SumClosesM
  rw [hsv] at hT ⊢
  revert hN
  revert hP
  revert hT
  generalize nfPair (sbag S L) = X
  obtain ⟨P, N⟩ := X
  intro hT hP hN
  dsimp only at hT hP hN ⊢
  cases N with
  | nil =>
      rw [DHGroup.gList_nil] at hT ⊢
      by_cases hPe : P = []
      · subst hPe
        obtain ⟨blk, t', he, hk⟩ := Mode.closes_of_normal (M := M) (args := [])
          hacc hnd hsyms.2.2 (by simp [hzer]) (by simp) (normalApp_of_normal hmod.normTerm_zero)
        refine ⟨blk, t', he, ?_⟩
        rw [hmod.normTerm_zero] at hk
        exact hk
      · exact C.combCloses hsyms hacc hnd P hPe hT hP
  | cons q qs =>
      rw [DHGroup.gList_cons] at hT ⊢
      set x : Sig.GTerm := .func S.neg [encode S.add S.zero (q :: qs)] with hx
      have hxm : x ∈ Tamalean.Engine.Sorted.sortedInsert x P :=
        (Tamalean.Metatheory.Sorted.perm_sortedInsert x P).mem_iff.mpr (by simp)
      have hxn : registry.theory.normTerm x = x :=
        registry.theory.subtermNormal _ _ hT (isSubterm_encode hxm)
      have hNn : registry.theory.normTerm (encode S.add S.zero (q :: qs)) =
          encode S.add S.zero (q :: qs) :=
        registry.theory.subtermNormal _ _ hxn (.func (by simp) (.refl _))
      -- the comb of the negative part
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hN (by simp) hNn
      -- its negation
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := Mode.closes_of_normal (M := M)
        (args := [encode S.add S.zero (q :: qs)]) (he₁.steps hacc) he₁.criterion
        hsyms.2.1 (by simp [hneg]) (by simpa using ⟨hNn, hk₁⟩) (normalApp_of_normal hxn)
      rw [hxn] at hk₂
      -- the comb of it with the positive atoms
      obtain ⟨blk₃, t₃, he₃, hk₃⟩ := C.combCloses hsyms (he₂.steps (he₁.steps hacc))
        he₂.criterion _ (DHGroup.sortedInsert_ne_nil x P) hT
        (fun v hv => by
          rcases List.mem_cons.mp
              ((Tamalean.Metatheory.Sorted.perm_sortedInsert x P).mem_iff.mp hv) with rfl | hv
          · exact hk₂
          · exact ((hP v hv).mono he₁.le.2).mono he₂.le.2)
      exact ⟨blk₁ ++ (blk₂ ++ blk₃), t₃, he₁.trans (he₂.trans he₃), hk₃⟩

include hmod hsyms in
/-- **The sum of known atoms closes**: Lankford-wise, the comb of the negative atoms built from
them (`combCloses`). -/
theorem atomsCloses {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc)
    (L : List (Bool × Sig.GTerm))
    (hL : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2 ∧
      IsGAtom S.add S.neg S.zero e.2) :
    SumClosesM M S acc t L := by
  -- the atoms of the normal form are the list's
  have hknown : ∀ v, DHGroup.InBag v (nfPair (sbag S L)) → Known t v := by
    intro v hv
    obtain ⟨e, he, hv'⟩ := inBag_sbag (DHGroup.mem_nfPair hv)
    rw [DHGroup.gflat_atom (hL e he).2.2] at hv'
    rcases hv' with h | h
    · rw [List.mem_singleton.mp h]
      exact (hL e he).2.1
    · simp at h
  exact C.lankfordCloses hmod hsyms hacc hnd L (sval_normal hmod fun e he => (hL e he).1)
    (fun v hv => hknown v (.inl hv))
    (fun hne hNn => C.combCloses hsyms hacc hnd _ hne hNn fun v hv => hknown v (.inr hv))

include hsyms in
/-- **A term the run has as `KD` from a step that is no deconstruction at `add`, read last**:
its sum with a known normal form closes, by the construction at `add` or by the deconstruction
that reads it. -/
theorem readLast {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {M : Mode registry C.tests} (hnd : M.Inv acc)
    (honce : DerivedOnce acc) {c r : Sig.GTerm} (hcn : registry.theory.normTerm c = c)
    (hrn : registry.theory.normTerm r = r) (hon : onLayer C.normal.inT c = true)
    {st : GStep Sig} (hst : st ∈ acc) (hKD : GFact.KD c ∈ st.conclusion)
    (hnadd : ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.add i)
    (hck : Known t c) (hrk : Known t r) : M.Closes acc t S.add [c, r] := by
  obtain ⟨har, -, -⟩ := arities S
  refine Mode.readLastAt C.normal hsyms.1 har hacc hnd honce hcn hrn (fun hN => ?_) hst hKD
    (fun _ => hnadd 0) hck hrk
  have hN' : normalApp registry.theory S.add [c, r] = false := by simpa [deduction] using hN
  simp [deduction, admits, argsAt, hon, hN']

/-- The deconstruction at `neg` of `c` concludes `KD` of its negation, and nothing else. -/
theorem negStep_conclusion {hgd : Sig.isDestructor S.neg = false} {c : Sig.GTerm}
    {f : GFact Sig} :
    f ∈ (deconstructionStep registry S.neg 0 hgd [c]).conclusion ↔
      f = GFact.KD (registry.theory.normTerm (.func S.neg [c])) := by
  rw [deconstruction_mem_conclusion (st := deconstructionStep registry S.neg 0 hgd [c])
    (g := S.neg) (i := 0) rfl]
  show f = GFact.KD (registry.theory.normTerm
    (.func S.neg (constructionArgs (argVal [c]) S.neg))) ↔ _
  rw [constructionArgs_argVal (g := S.neg) (args := [c]) (by simp [(arities S).2.1])]

end DeductionRequirements

namespace DeductionRequirements

open Tamalean.Engine.Theories.Xor (encode)

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (hmod : ModuleCarrier registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)

include hmod hsyms in
/-- **An element that is no atom, with the rest of the list**: with sign `+` and `KD` from a
step that is no deconstruction at `add`, read last (`readLast`); otherwise replaced by its parts
(`parts`), which, for sign `+`, have sign `+` or a normal negation. -/
theorem pieceCloses {M : Mode registry C.tests} {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : M.Inv acc) (honce : DerivedOnce acc)
    {L : List (Bool × Sig.GTerm)}
    (hL : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2)
    {s : Bool} {c : Sig.GTerm} (he : (s, c) ∈ L) (hat : ¬ IsGAtom S.add S.neg S.zero c)
    (hrd : s = false → ¬ Readable S acc c)
    (hlast : s = true → SumClosesM M S acc t (L.erase (s, c)))
    (hparts : ∀ P : List (Bool × Sig.GTerm), P.length ≤ 2 →
      (∀ p ∈ P, kidx acc p.2 < kidx acc c) →
      (s = true → ∀ p ∈ P, p.1 = true ∨
        registry.theory.normTerm (.func S.neg [p.2]) = .func S.neg [p.2]) →
      (∀ e ∈ (P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c),
        registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumClosesM M S acc t ((P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c))) :
    SumClosesM M S acc t L := by
  obtain ⟨-, hneg, -⟩ := arities S
  have hrest : ∀ x ∈ L.erase (s, c), registry.theory.normTerm x.2 = x.2 ∧ Known t x.2 :=
    fun x hx => hL x (List.mem_of_mem_erase hx)
  have hrestn : ∀ x ∈ L.erase (s, c), registry.theory.normTerm x.2 = x.2 :=
    fun x hx => (hrest x hx).1
  have hsv : sval S L = sval S ((s, c) :: L.erase (s, c)) := sval_perm (List.perm_cons_erase he)
  obtain ⟨hcn, hck⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
  by_cases hR : s = true ∧ ∃ st ∈ acc, GFact.KD c ∈ st.conclusion ∧
      ∀ i, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.add i
  · obtain ⟨rfl, st, hst, hKD, hnadd⟩ := hR
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := hlast rfl
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := C.readLast hsyms (he₁'.steps hacc) he₁'.criterion honce₁
      hcn (sval_normal hmod hrestn) (onLayer_of_not_atom hsyms hat)
      (List.mem_append_left _ hst) hKD hnadd (hck.mono he₁'.le.2) (hk₁.mono hle₁.2)
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rw [hsv, ← normTerm_add_sval hmod hcn hrestn]
    exact hk₂
  rcases parts C hmod hsyms hacc (M.deduction hnd) hck with h | h | ⟨P, hPl, hP, hPc, hPs⟩
  · exact absurd h hat
  · cases s
    · exact absurd h (hrd rfl)
    · obtain ⟨st, hst, hKD, hnadd, -⟩ := h
      exact absurd ⟨rfl, st, hst, hKD, hnadd⟩ hR
  obtain ⟨blk, t', he', hk'⟩ := hparts P hPl (fun p hp => (hP p hp).2.2)
    (fun hs => hPs.resolve_right fun ⟨st, hst, hKD, hrn⟩ => hR ⟨hs, st, hst, hKD, fun i hi =>
      (symbols_ne S).1 (kdTheoryRule_inj (g := S.neg) (i := 0) (by rw [hneg]; omega)
        (hrn.symm.trans hi)).1.symm⟩)
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact ⟨(hP p hp).1, (hP p hp).2.1⟩
      · exact hrest x hx)
  refine ⟨blk, t', he', ?_⟩
  rw [hsv, sval_congr (L' := (P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c))]
  · exact hk'
  intro x
  rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, sum_scoef_sign, hPc]
  cases s <;> simp [scoef]

include hmod hsyms in
/-- **A list with a stuck element closes**, given the base.  The element `c` has sign `-`, is
readable, has a negative atom, a negation that may not be read, and no parts the run knew
earlier.  By induction on the weight, in the same run: the other elements that are no atom and
not readable with sign `-` are taken apart (`pieceCloses`), and `c` stays. -/
theorem stuckCloses {M : Mode registry C.tests} (hbase : AddBaseM M S)
    {acc : GDetailedTrace Sig} {t : GState Sig} (hacc : GSteps registry initialState acc t)
    (hnd : M.Inv acc) (honce : DerivedOnce acc) {c : Sig.GTerm} (hRc : Readable S acc c)
    (hstuck : ¬ IsGAtom S.add S.neg S.zero c ∧ (gflat S.add S.neg S.zero c).2 ≠ [] ∧
      ¬ NegReadable registry C.tests S acc c ∧
      ¬ ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧ kidx acc p.2 < kidx acc c) ∧
        ∀ x, (P.map (scoef S x)).sum = - coef S.add S.neg S.zero x c) :
    ∀ (n : Nat) (L : List (Bool × Sig.GTerm)), sweight S acc L = n → (false, c) ∈ L →
      (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumClosesM M S acc t L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hc hL
  subst hn
  by_cases hB : ∀ e ∈ L, IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧ Readable S acc e.2
  · exact hbase L hacc hnd honce (fun e he => ⟨(hL e he).1, (hL e he).2, hB e he⟩)
      ⟨c, hc, hstuck⟩
  push Not at hB
  obtain ⟨⟨s, u⟩, he, hat, hrd⟩ := hB
  dsimp only at hat hrd
  have hne : (false, c) ≠ (s, u) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hrd rfl hRc
  have hc' : (false, c) ∈ L.erase (s, u) := (List.mem_erase_of_ne hne).mpr hc
  have hwL := sweight_erase (S := S) (acc := acc) he hat
  have h3 := three_pow_pos (kidx acc u)
  refine C.pieceCloses hmod hsyms hacc hnd honce hL he hat hrd (fun _ => ?_)
    fun P hPl hP _ hPL => ?_
  · exact ih _ (by omega) (L.erase (s, u)) rfl hc' fun x hx => hL x (List.mem_of_mem_erase hx)
  · refine ih _ ?_ _ rfl (List.mem_append_right _ hc') hPL
    have := sweight_parts (S := S) hPl hP
    rw [sweight_append, sweight_map_sign acc (fun p => s == p.1) P]
    omega

include hmod hsyms in
/-- **The sum of a list of known normal forms closes**, given its base: by induction on the
list's measure, over runs that go on.  The measure is lexicographic: the weight of the elements
with sign `-` whose negation is no normal form (`NegD`, `dweight`), then twice the weight of
the others, one more with an element of sign `-` that is no atom (`rmeasure`).

* An element that is no atom, with sign `+` or `NegD` and not readable, is taken apart
  (`pieceCloses`).  With sign `+`, its parts are no `NegD`.
* A `NegD` element `c` whose negation is a sum of at most two terms the run knew earlier is
  replaced by them.
* A readable `NegD` element `c` whose negation may be read (`NegReadable`) is negated: if the
  mode may not conclude the negation (`Mode.CanKD`), the run knows it or builds it
  (`Mode.free`), and it replaces `c`; otherwise `d_neg_0` derives it, unless the run has its
  `KD` already, and it is read last or, an atom, replaces `c`.
* A list whose elements that are no atom, all with sign `-`, have no negative atom is built
  Lankford-wise (`lankfordCloses`). Its positive atoms are elements, and the comb of its
  negative part is the sum of the list with every sign flipped and its positive atoms, which
  has no element of sign `-` that is no atom, so a smaller measure.
* A list with a stuck element closes by the base (`stuckCloses`), a list of atoms from them
  (`atomsCloses`). -/
theorem sumCloses {M : Mode registry C.tests} (hbase : AddBaseM M S) :
    ∀ (a m : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} (L : List (Bool × Sig.GTerm)),
      dweight registry S acc L = a → rmeasure registry S acc L = m →
      GSteps registry initialState acc t → M.Inv acc → DerivedOnce acc →
      (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumClosesM M S acc t L := by
  obtain ⟨-, hneg, -⟩ := arities S
  have hidem := registry.theory.normTerm_idempotent
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro acc t L ha hm hacc hnd honce hL
  subst ha hm
  have ih : ∀ {acc' : GDetailedTrace Sig} {t' : GState Sig} (L' : List (Bool × Sig.GTerm)),
      (dweight registry S acc' L' < dweight registry S acc L ∨
        dweight registry S acc' L' = dweight registry S acc L ∧
          rmeasure registry S acc' L' < rmeasure registry S acc L) →
      GSteps registry initialState acc' t' → M.Inv acc' → DerivedOnce acc' →
      (∀ e ∈ L', registry.theory.normTerm e.2 = e.2 ∧ Known t' e.2) →
      SumClosesM M S acc' t' L' := by
    rintro acc' t' L' (h | ⟨h, h'⟩)
    · exact iha _ h _ L' rfl rfl
    · exact ihm _ h' L' h rfl
  have hLn : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 := fun e he => (hL e he).1
  have hrest : ∀ e ∈ L, ∀ x ∈ L.erase e, registry.theory.normTerm x.2 = x.2 ∧ Known t x.2 :=
    fun _ _ x hx => hL x (List.mem_of_mem_erase hx)
  have hrestK : ∀ e ∈ L, ∀ x ∈ L.erase e, knownIn acc x.2 = true :=
    fun _ _ x hx => (known_iff hacc).mp (hL x (List.mem_of_mem_erase hx)).2
  have hderase : ∀ {c : Sig.GTerm}, NegD registry S (false, c) → (false, c) ∈ L →
      dweight registry S acc (L.erase (false, c)) < dweight registry S acc L := fun {c} hd he => by
    rw [dweight_erase_of_d he hd]
    have := three_pow_pos (kidx acc c)
    omega
  by_cases hB : ∀ e ∈ L, IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧
      (Readable S acc e.2 ∨ registry.theory.normTerm (.func S.neg [e.2]) = .func S.neg [e.2])
  · -- the base
    by_cases hA : ∃ e ∈ L, ¬ IsGAtom S.add S.neg S.zero e.2
    swap
    · push Not at hA
      exact C.atomsCloses hmod hsyms hacc hnd L fun e he => ⟨(hL e he).1, (hL e he).2, hA e he⟩
    have hNC : NegComposite S L := by
      obtain ⟨⟨s, c⟩, he, hat⟩ := hA
      rcases hB _ he with h | ⟨h, -⟩
      · exact absurd h hat
      · exact ⟨_, he, h, hat⟩
    have hRd : ∀ {c : Sig.GTerm}, NegD registry S (false, c) → (false, c) ∈ L →
        Readable S acc c := fun {c} hd he => by
      rcases hB _ he with h | ⟨-, h | h⟩
      · exact absurd h hd.2.1
      · exact h
      · exact absurd h hd.2.2
    -- `c` replaced by its negation, with sign `+`
    have hsvn : ∀ {c : Sig.GTerm}, (false, c) ∈ L → registry.theory.normTerm c = c →
        sval S L = sval S ((true, registry.theory.normTerm (.func S.neg [c])) ::
          L.erase (false, c)) := fun {c} he hcn => by
      rw [sval_perm (List.perm_cons_erase he)]
      refine sval_congr fun x => ?_
      simp only [List.map_cons, List.sum_cons]
      congr 1
      simp [scoef, coef_neg hmod hcn]
    by_cases hE : ∃ c, NegD registry S (false, c) ∧ (false, c) ∈ L ∧
        ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
          (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧
            kidx acc p.2 < kidx acc c) ∧
          ∀ x, (P.map (scoef S x)).sum = - coef S.add S.neg S.zero x c
    · -- the negation of a `NegD` element is a sum of terms known earlier
      obtain ⟨c, hd, he, P, hPl, hP, hPc⟩ := hE
      obtain ⟨blk, t', he₁, hk₁⟩ := ih (P ++ L.erase (false, c))
        (.inl (by
          have := sweight_parts (S := S) hPl (fun p hp => (hP p hp).2.2)
          have := dweight_le (registry := registry) (S := S) acc P
          rw [dweight_append, dweight_erase_of_d he hd]
          omega))
        hacc hnd honce
        (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ⟨(hP x hx).1, (hP x hx).2.1⟩
          · exact hrest _ he x hx)
      refine ⟨blk, t', he₁, ?_⟩
      rw [sval_perm (List.perm_cons_erase he), sval_congr (L' := P ++ L.erase (false, c))]
      · exact hk₁
      intro x
      rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, hPc]
      simp [scoef]
    by_cases hX : ∃ c, NegD registry S (false, c) ∧ (false, c) ∈ L ∧
        NegReadable registry C.tests S acc c ∧
        GFact.KD (registry.theory.normTerm (.func S.neg [c])) ∉ t.persistent ∧
        ¬ M.CanKD t (registry.theory.normTerm (.func S.neg [c]))
    · -- a negation the mode may not conclude: the run knows it, or builds it, and it replaces
      -- `c`
      obtain ⟨c, hd, he, -, -, hc⟩ := hX
      obtain ⟨hcn, hck⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
      obtain ⟨blk₀, t₀, he₀, hk₀⟩ : ∃ blk₀ t₀, M.Ext acc t blk₀ t₀ ∧
          Known t₀ (registry.theory.normTerm (.func S.neg [c])) := by
        by_cases hkw : Known t (registry.theory.normTerm (.func S.neg [c]))
        · exact ⟨[], t, M.refl hnd t, hkw⟩
        by_cases hfw : M.Free (registry.theory.normTerm (.func S.neg [c]))
        · obtain ⟨blk₀, t₀, he₀, hKU⟩ := M.free (args := [c]) hacc hnd hsyms.2.1
            (by simp [hneg]) (by simpa using hck) hfw
          exact ⟨blk₀, t₀, he₀, .inl hKU⟩
        exact absurd (M.canKD hacc hnd hkw hfw) hc
      obtain ⟨blk₀', t₀', he₀', hle₀, honce₀⟩ := M.filter hacc honce he₀
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ :=
        ih ((true, registry.theory.normTerm (.func S.neg [c])) :: L.erase (false, c))
          (.inl (by
            rw [dweight_cons_of_not not_negD_true, dweight_run_append _ (hrestK _ he)]
            exact hderase hd he))
          (he₀'.steps hacc) he₀'.criterion honce₀
          (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hidem _, hk₀.mono hle₀.2⟩
            · exact ⟨(hrest _ he x hx).1, (hrest _ he x hx).2.mono he₀'.le.2⟩)
      exact ⟨blk₀' ++ blk₁, t₁, he₀'.trans he₁, by rw [hsvn he hcn]; exact hk₁⟩
    by_cases hR : ∃ c, NegD registry S (false, c) ∧ (false, c) ∈ L ∧
        NegReadable registry C.tests S acc c
    · -- the negation of a readable `NegD` element may be read
      obtain ⟨c, hd, he, hNr, hnb⟩ := hR
      have hat := hd.2.1
      have hcan : GFact.KD (registry.theory.normTerm (.func S.neg [c])) ∉ t.persistent →
          M.CanKD t (registry.theory.normTerm (.func S.neg [c])) := fun hK =>
        Classical.byContradiction fun hc => hX ⟨c, hd, he, ⟨hNr, hnb⟩, hK, hc⟩
      obtain ⟨hcn, -⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
      obtain ⟨st, hst, hKDc, -, -⟩ := hRd hd he
      have hKDct : GFact.KD c ∈ t.persistent := kd_mem_of_step hacc hst hKDc
      have hon := onLayer_of_not_atom hsyms hat
      have hgd := C.normal.not_destructor hsyms.2.1
      have hsv := hsvn he hcn
      set c' := registry.theory.normTerm (.func S.neg [c]) with hc'
      have hc'n : registry.theory.normTerm c' = c' := hidem _
      -- a run that has `KD c'` from a step that is no deconstruction at `add`
      obtain ⟨blk₀, t₁, he₀, honce₁, st₁, hst₁, hKD₁, hnadd₁⟩ : ∃ blk₀ t₁,
          M.Ext acc t blk₀ t₁ ∧ DerivedOnce (acc ++ blk₀) ∧
          ∃ st₁ ∈ acc ++ blk₀, GFact.KD c' ∈ st₁.conclusion ∧
            ∀ i, st₁.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig S.add i := by
        by_cases hK : GFact.KD c' ∈ t.persistent
        · obtain ⟨st₁, hst₁, hc₁⟩ := step_of_kd_mem hacc hK
          exact ⟨[], t, M.refl hnd t, by simpa using honce, st₁,
            List.mem_append_left _ hst₁, hc₁, fun i hi => hnb ⟨st₁, hst₁, hc₁, i, hi⟩⟩
        · have hN' : normalApp registry.theory S.neg [c] = false := by
            simpa [deduction] using hNr
          obtain ⟨st₀, t₁, he₀, hr₀, -, hc₀⟩ := M.dstep (args := [c]) hacc hnd hsyms.2.1
            (by simp [hneg]) (by rw [hneg]; omega) (by simpa using hcn) (by simp)
            (by simpa [argVal] using hKDct)
            (by simp [deduction, admits, argsAt, argVal, hneg, hcn, hon, hN'])
            (fun hs => absurd hs (not_single S).1) (hcan hK)
          -- the step derives what the run did not conclude
          have hnew : ∀ a ∈ acc, ∀ f ∈ st₀.conclusion, f ∉ a.conclusion := by
            intro a ha f hf hfa
            rw [(hc₀ f).mp hf] at hfa
            exact hK (kd_mem_of_step hacc ha hfa)
          refine ⟨[st₀], t₁, he₀, ?_, st₀, List.mem_append_right _ (List.mem_singleton_self _),
            (hc₀ _).mpr rfl, fun i hi => (symbols_ne S).1
              (kdTheoryRule_inj (g := S.neg) (i := 0) (by rw [hneg]; omega)
                (hr₀.symm.trans hi)).1.symm⟩
          exact derivedOnce_snoc honce hnew
      have hacc₁ := he₀.steps hacc
      have hnd₁ := he₀.criterion
      have hk₁ : Known t₁ c' := .inr (kd_mem_of_step hacc₁ hst₁ hKD₁)
      have hrestn : ∀ x ∈ L.erase (false, c), registry.theory.normTerm x.2 = x.2 :=
        fun x hx => (hrest _ he x hx).1
      have hrest₁ : ∀ x ∈ L.erase (false, c),
          registry.theory.normTerm x.2 = x.2 ∧ Known t₁ x.2 :=
        fun x hx => ⟨(hrest _ he x hx).1, (hrest _ he x hx).2.mono he₀.le.2⟩
      have hw₁ : dweight registry S (acc ++ blk₀) (L.erase (false, c)) <
          dweight registry S acc L := by
        rw [dweight_run_append _ (hrestK _ he)]
        exact hderase hd he
      by_cases hc'at : IsGAtom S.add S.neg S.zero c'
      · -- an atom, which replaces `c`
        obtain ⟨blk₁, t₂, he₁, hk₂⟩ := ih ((true, c') :: L.erase (false, c))
          (.inl (by rw [dweight_cons_of_not not_negD_true]; exact hw₁)) hacc₁ hnd₁ honce₁
          (by
            intro x hx
            rcases List.mem_cons.mp hx with h | hx
            · rw [h]
              exact ⟨hc'n, hk₁⟩
            · exact hrest₁ x hx)
        exact ⟨blk₀ ++ blk₁, t₂, he₀.trans he₁, by rw [hsv]; exact hk₂⟩
      · -- read last
        obtain ⟨blk₁, t₂, he₁, hk₂⟩ := ih (L.erase (false, c)) (.inl hw₁) hacc₁ hnd₁ honce₁
          hrest₁
        obtain ⟨blk₁', t₂', he₁', hle₁, honce₂⟩ := M.filter hacc₁ honce₁ he₁
        obtain ⟨blk₂, t₃, he₂, hk₃⟩ := C.readLast hsyms (he₁'.steps hacc₁) he₁'.criterion
          honce₂ hc'n (sval_normal hmod hrestn) (onLayer_of_not_atom hsyms hc'at)
          (List.mem_append_left _ hst₁) hKD₁ hnadd₁ (hk₁.mono he₁'.le.2) (hk₂.mono hle₁.2)
        refine ⟨blk₀ ++ (blk₁' ++ blk₂), t₃, he₀.trans (he₁'.trans he₂), ?_⟩
        rw [hsv, ← normTerm_add_sval hmod hc'n hrestn]
        exact hk₃
    by_cases hpos : ∀ c, (false, c) ∈ L → ¬ IsGAtom S.add S.neg S.zero c →
        (gflat S.add S.neg S.zero c).2 = []
    · -- Lankford-wise
      have hT := sval_normal hmod hLn
      -- every positive atom of the normal form is an element with sign `+`
      have hPmem : ∀ v ∈ (nfPair (sbag S L)).1, (true, v) ∈ L := by
        intro v hv
        have hc : 0 < gcoef v (sbag S L) := by
          have h1 := ((DHGroup.reduced_nfPair (sbag S L)).count_eq v).1
          rw [DHGroup.gcoef_nfPair] at h1
          have h2 : 0 < List.count v (nfPair (sbag S L)).1 := List.count_pos_iff.mpr hv
          omega
        rw [gcoef_sbag] at hc
        obtain ⟨⟨b, u⟩, heu, hpos'⟩ := exists_pos_of_sum_pos hc
        cases b with
        | false =>
            exfalso
            have h2 : (gflat S.add S.neg S.zero u).2 = [] := by
              by_cases hu : IsGAtom S.add S.neg S.zero u
              · rw [DHGroup.gflat_atom hu]
              · exact hpos u heu hu
            have := scoef_false_nonpos (S := S) h2 v
            omega
        | true =>
            have hu : IsGAtom S.add S.neg S.zero u := by
              rcases hB _ heu with h | ⟨h, -⟩
              · exact h
              · exact absurd h (by simp)
            have h3 : scoef S v (true, u) = (List.count v [u] : Int) := by
              show coef S.add S.neg S.zero v u = _
              rw [coef, DHGroup.gflat_atom hu]
              simp [DHGroup.gcoef]
            rw [h3] at hpos'
            have : v ∈ [u] := List.count_pos_iff.mp (by omega)
            rw [List.mem_singleton.mp this]
            exact heu
      have hPat : ∀ v ∈ (nfPair (sbag S L)).1, IsGAtom S.add S.neg S.zero v := fun v hv =>
        sbag_atoms L v (DHGroup.mem_nfPair (.inl hv))
      -- the comb of the negative part: the flipped list with the positive atoms
      have hvalN : sval S (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) =
          encode S.add S.zero (nfPair (sbag S L)).2 := by
        have hred := DHGroup.reduced_nfPair (sbag S L)
        have h1 : sval S (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) =
            gNF S.add S.neg S.zero ((nfPair (sbag S L)).2, []) := by
          refine DHGroup.gNF_congr fun x => ?_
          rw [gcoef_sbag, List.map_append, List.sum_append, sum_scoef_sflip,
            sum_scoef_atoms x hPat, ← gcoef_sbag]
          have hc := hred.count_eq x
          rw [DHGroup.gcoef_nfPair] at hc
          show _ = (List.count x (nfPair (sbag S L)).2 : Int) - (List.count x [] : Int)
          rw [List.count_nil]
          omega
        rw [h1, DHGroup.gNF_of_reduced (DHGroup.reduced_of_sorted_nil hred.sorted₂)]
        rfl
      have hLNw : sweight S acc (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) =
          sweight S acc L := by
        rw [sweight_append, sflip, sweight_map_sign acc (fun e => !e.1) L, sweight_atoms acc hPat,
          Nat.add_zero]
      have hLNn : ¬ NegComposite S (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v)) := by
        rintro ⟨⟨b, u⟩, he, hb, hu⟩
        dsimp only at hb hu
        rcases List.mem_append.mp he with he | he
        · unfold sflip at he
          obtain ⟨⟨b', u'⟩, he', heq⟩ := List.mem_map.mp he
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hb', rfl⟩ := heq
          rcases hB _ he' with h | ⟨h, -⟩
          · exact hu h
          · dsimp only at h
            subst h
            rw [← hb'] at hb
            exact absurd hb (by decide)
        · obtain ⟨v, -, heq⟩ := List.mem_map.mp he
          simp only [Prod.mk.injEq] at heq
          rw [← heq.1] at hb
          cases hb
      have hND : ∀ e ∈ sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v),
          ¬ NegD registry S e := fun e he hd => hLNn ⟨e, he, hd.1, hd.2.1⟩
      obtain ⟨blkN, tN, heN, hkN⟩ :=
        ih (sflip L ++ (nfPair (sbag S L)).1.map fun v => (true, v))
          (by
            rw [dweight_of_not hND]
            by_cases h0 : dweight registry S acc L = 0
            · refine .inr ⟨h0.symm, ?_⟩
              have := dweight_add_rweight (registry := registry) (S := S) acc L
              rw [rmeasure_of_not hLNn, rweight_of_not hND, hLNw, rmeasure_of_neg hNC]
              omega
            · exact .inl (Nat.pos_of_ne_zero h0))
          hacc hnd honce
          (by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · unfold sflip at hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact hL y hy
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
              exact hL _ (hPmem v hv))
      rw [hvalN] at hkN
      exact C.lankfordCloses hmod hsyms hacc hnd L hT (fun v hv => (hL _ (hPmem v hv)).2)
        (fun _ _ => ⟨blkN, tN, heN, hkN⟩)
    -- a stuck element
    push Not at hpos
    obtain ⟨c, he, hat, hc2⟩ := hpos
    obtain ⟨hcn, -⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
    have hd : NegD registry S (false, c) :=
      ⟨rfl, hat, fun h => hc2 (pure_of_negNormal hmod hcn h)⟩
    exact C.stuckCloses hmod hsyms hbase hacc hnd honce (hRd hd he)
      ⟨hat, hc2, fun h => hR ⟨c, hd, he, h⟩, fun hP => hE ⟨c, hd, he, hP⟩⟩ _ L rfl he hL
  -- an element that is no atom, with sign `+` or `NegD` and not readable
  obtain ⟨⟨s, c⟩, he, hat, hrd⟩ : ∃ e ∈ L, ¬ IsGAtom S.add S.neg S.zero e.2 ∧ (e.1 = false →
      ¬ Readable S acc e.2 ∧
        registry.theory.normTerm (.func S.neg [e.2]) ≠ .func S.neg [e.2]) := by
    by_contra hno
    refine hB fun e he => ?_
    by_cases ha : IsGAtom S.add S.neg S.zero e.2
    · exact .inl ha
    by_cases hs : e.1 = false
    · refine .inr ⟨hs, ?_⟩
      by_contra hrn
      push Not at hrn
      exact hno ⟨e, he, ha, fun _ => hrn⟩
    · exact absurd ⟨e, he, ha, fun h => absurd h hs⟩ hno
  dsimp only at hat hrd
  have h3 := three_pow_pos (kidx acc c)
  refine C.pieceCloses hmod hsyms hacc hnd honce hL he hat (fun hs => (hrd hs).1)
    (fun hs => ?_) fun P hPl hP hPs hPL => ?_
  · -- read last, with sign `+`
    subst hs
    have hd : ¬ NegD registry S (true, c) := not_negD_true
    refine ih _ (.inr ⟨(dweight_erase_of_not he hd).symm, ?_⟩) hacc hnd honce (hrest _ he)
    have h1 := rmeasure_le (registry := registry) (S := S) acc (L.erase (true, c))
    have h2 := rmeasure_ge (registry := registry) (S := S) acc L
    rw [rweight_erase_of_not he hd hat] at h2
    omega
  have hwP := sweight_parts (S := S) hPl hP
  have hwP' := sweight_map_sign (S := S) acc (fun p => s == p.1) P
  cases s
  · -- `c` is `NegD`
    have hd : NegD registry S (false, c) := ⟨rfl, hat, (hrd rfl).2⟩
    refine ih _ (.inl ?_) hacc hnd honce hPL
    have := dweight_le (registry := registry) (S := S) acc (P.map fun p => (false == p.1, p.2))
    rw [dweight_append, dweight_erase_of_d he hd]
    omega
  · -- the parts are no `NegD`
    have hd : ¬ NegD registry S (true, c) := not_negD_true
    have hPd : ∀ e ∈ P.map fun p => (true == p.1, p.2), ¬ NegD registry S e := by
      intro e he'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he'
      rintro ⟨h1, -, h2⟩
      rcases hPs rfl p hp with h | h
      · simp [h] at h1
      · exact h2 h
    refine ih _ (.inr ⟨?_, ?_⟩) hacc hnd honce hPL
    · rw [dweight_append, dweight_of_not hPd, dweight_erase_of_not he hd, Nat.zero_add]
    · have h1 := rmeasure_le (registry := registry) (S := S) acc
        ((P.map fun p => (true == p.1, p.2)) ++ L.erase (true, c))
      rw [rweight_append] at h1
      have h2 := rmeasure_ge (registry := registry) (S := S) acc L
      rw [rweight_erase_of_not he hd hat] at h2
      have h4 := rweight_le (registry := registry) (S := S) acc
        (P.map fun p => (true == p.1, p.2))
      omega

include hmod hsyms in
/-- **The closure at `add`**, given its base. -/
theorem addCloses {M : Mode registry C.tests} (hbase : AddBaseM M S) {acc : GDetailedTrace Sig}
    {t : GState Sig} {args : List Sig.GTerm} (hacc : GSteps registry initialState acc t)
    (hnd : M.Inv acc) (honce : DerivedOnce acc)
    (hlen : args.length = Sig.funArity S.add)
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) :
    M.Closes acc t S.add args := by
  obtain ⟨har, -, -⟩ := arities S
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
  have hp := hargs p (by simp)
  have hq := hargs q (by simp)
  obtain ⟨blk, t', he, hk⟩ := C.sumCloses hmod hsyms hbase _ _ [(true, p), (true, q)] rfl rfl
    hacc hnd honce
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      exacts [hp, hq])
  exact ⟨blk, t', he, by rwa [normTerm_add_eq_sval hmod hp.1 hq.1]⟩

include hmod hsyms in
/-- **The core at `add`, `neg` and `zero`** from the base at `add` and the core at the other
symbols. -/
theorem closureCoreSwap_of_base (hbase : AddBase registry C.tests S)
    (hcore : ClosureCoreSwapAt registry C.tests fun g => g ≠ S.add ∧ g ≠ S.neg ∧ g ≠ S.zero) :
    ClosureCoreSwap registry C.tests := by
  refine C.closureCoreSwap_of_at hmod hsyms ?_
  intro acc g args hg
  by_cases hga : g = S.add
  · subst hga
    obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc)
      (g := S.add) (args := args)
      (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
        args.length = Sig.funArity S.add ∧
        ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a)
      (fun _ hacc ⟨hnd, honce, hlen, hargs⟩ =>
        C.addCloses hmod hsyms (M := Mode.plain C.normal rfl)
          (addBaseM_plain C.normal rfl hbase) hacc hnd honce
          hlen hargs)
    exact ⟨blk, fun hacc hnd honce _ hlen hargs _ _ _ _ => hb _ hacc ⟨hnd, honce, hlen, hargs⟩⟩
  · exact hcore acc g args ⟨hga, hg⟩

include hmod hsyms in
/-- **The criteria are a sound optimization, modulo the base at `add`, Gap 1's core at the
symbols other than `add`, `neg` and `zero`, and Gap 2's core.** -/
theorem holds_iff_cores_add (heads : List (TransparentHead registry))
    (hbase : AddBase registry C.tests S)
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => g ≠ S.add ∧ g ≠ S.neg ∧ g ≠ S.zero)
    (h₂ : OrderCore registry C.tests heads) (h₃ : registry.theory.ConstructionLaws)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl (C.closureCoreSwap_of_base hmod hsyms hbase h₁)))
        (orderGap_of_core C.normal rfl
          (fun g hg => (by simpa using List.all_eq_true.mp C.single g hg :
            C.normal.inT g = true ∧ 0 < Sig.funArity g))
          (fun _ hg _ t keys => admits_one_comm hg t keys) h₂) h₃) :=
  C.holds_iff _ _ h₃ hb

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHModule
