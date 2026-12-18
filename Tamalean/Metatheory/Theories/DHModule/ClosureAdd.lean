module

public import Tamalean.Metatheory.Theories.DHModule.ClosureNeg
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Search.RegistryFacts

/-!
# The closure's core at `add`

The closure at `add` is proved for a **signed list** of known normal forms, whose target is the
normal form of the sum of their signed bags (`sval`), by induction on the list's weight
`Σ 3^(when the run first knew the element)` (`sweight`, `kidx`):

* an element is replaced by its parts (`parts`), the arguments of the first step that knew it
  when that step is a construction at `add`, `neg` or `zero`, or a deconstruction at `add` or
  `neg`; the run knew them earlier, so the weight decreases;
* an element with sign `+` that the run has as `KD` from another step (`Readable`) is read last:
  the sum of the rest, then the construction at `add`, or the deconstruction that reads the
  element (`closes_of_usable`; one step concludes `KD` of a term, `kd_unique`);
* a list of atoms of the sum is built as its normal form (`atomsCloses`): the comb of the
  negative atoms, its negation, and the comb of that with the positive atoms, each a normal
  construction (`combCloses`).

What is left (`AddBase`) is a list of atoms and readable terms with sign `-`, at least one of
them readable (`DeductionRequirements.closureCoreSwap_of_base`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kd_mem_iff kuConcludedIn ku_mem_iff)
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv gadd)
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

/-- **One step of a run that derives nothing twice concludes `KD u`.** -/
theorem kd_unique (hn : NormalConstruction.Requirements registry) {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t) (honce : DerivedOnce acc)
    {a b : GStep Sig} (ha : a ∈ acc) (hb : b ∈ acc) {u : Sig.GTerm}
    (hua : GFact.KD u ∈ a.conclusion) (hub : GFact.KD u ∈ b.conclusion) : a = b := by
  obtain ⟨axioms, ps, thys, hs⟩ := hn.split
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  obtain rfl := kdConcluded_unique hs.kdDerivesB ⟨t, hacc⟩ honce.2 hi hj hua hub
  rfl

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
it, a construction at `add`, `neg` or `zero`, or a deconstruction at `add` or `neg`. -/
theorem parts {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc)
    {u : Sig.GTerm} (hk : Known t u) :
    IsGAtom S.add S.neg S.zero u ∨ Readable S acc u ∨
      ∃ P : List (Bool × Sig.GTerm), P.length ≤ 2 ∧
        (∀ p ∈ P, registry.theory.normTerm p.2 = p.2 ∧ Known t p.2 ∧
          kidx acc p.2 < kidx acc u) ∧
        ∀ x, (P.map (scoef S x)).sum = coef S.add S.neg S.zero x u := by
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
        ∀ x, (P.map (scoef S x)).sum = coef S.add S.neg S.zero x u := by
    intro args' hnorm hpk h
    rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · obtain ⟨b₁, b₂, rfl⟩ := List.length_eq_two.mp hl
      have h₁ := hpk 0 (by simp)
      have h₂ := hpk 1 (by simp)
      have hb₁ := hnorm b₁ (by simp)
      have hb₂ := hnorm b₂ (by simp)
      refine ⟨[(true, b₁), (true, b₂)], by simp, ?_, fun x => ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hb₁, by simpa using h₁⟩
        · exact ⟨hb₂, by simpa using h₂⟩
      · rw [hu, coef_add hmod hb₁ hb₂]
        simp [scoef]
    · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
      have h₁ := hpk 0 (by simp)
      have hb := hnorm b (by simp)
      refine ⟨[(false, b)], by simp, ?_, fun x => ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact ⟨hb, by simpa using h₁⟩
      · rw [hu, coef_neg hmod hb]
        simp [scoef]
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
            exact .inr (.inr (hsum args' hnorm' hpk (.inl ⟨hlen'.trans har, hua⟩)))
          by_cases hgn : g = S.neg
          · subst hgn
            exact .inr (.inr (hsum args' hnorm' hpk (.inr ⟨hlen'.trans hneg, hua⟩)))
          by_cases hgz : g = S.zero
          · subst hgz
            have hnil : args' = [] := List.length_eq_zero_iff.mp (hlen'.trans hzer)
            refine .inr (.inr ⟨[], by simp, by simp, fun x => ?_⟩)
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
      exact .inr (.inr (hsum args' hnorm' hpk (.inl ⟨hl.trans har, hu⟩)))
    by_cases hrn : acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.neg 0
    · obtain ⟨args', hnorm', hpk, hl, hu⟩ := hdec hrn
      exact .inr (.inr (hsum args' hnorm' hpk (.inr ⟨hl.trans hneg, hu⟩)))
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
/-- **What is left of the closure at `add`**: the sum of a list of known normal forms, each an
atom of the sum or, with sign `-`, a readable term, and at least one of them readable. -/
def AddBase : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} (L : List (Bool × Sig.GTerm)),
    GSteps registry initialState acc t → normalDeduction D acc → DerivedOnce acc →
    (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2 ∧
      (IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧ Readable S acc e.2)) →
    (∃ e ∈ L, ¬ IsGAtom S.add S.neg S.zero e.2) →
    SumCloses registry D S acc t L

/-- The weight of a list: `Σ 3^(when the run first knew it)`. -/
noncomputable def sweight (acc : GDetailedTrace Sig) (L : List (Bool × Sig.GTerm)) : Nat :=
  (L.map fun e => 3 ^ kidx acc e.2).sum

theorem sweight_append (acc : GDetailedTrace Sig) (L L' : List (Bool × Sig.GTerm)) :
    sweight acc (L ++ L') = sweight acc L + sweight acc L' := by
  simp [sweight]

theorem three_pow_pos : ∀ k : Nat, 0 < 3 ^ k
  | 0 => by decide
  | k + 1 => by have := three_pow_pos k; rw [Nat.pow_succ]; omega

/-- At most two parts, each known earlier, weigh less than the term. -/
theorem sweight_parts {acc : GDetailedTrace Sig} {u : Sig.GTerm} {P : List (Bool × Sig.GTerm)}
    (hl : P.length ≤ 2) (hP : ∀ p ∈ P, kidx acc p.2 < kidx acc u) :
    sweight acc P < 3 ^ kidx acc u := by
  have hb : ∀ p ∈ P, 3 ^ kidx acc p.2 * 3 ≤ 3 ^ kidx acc u := fun p hp => by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (hP p hp)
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

/-- Parts signed as the term they replace. -/
theorem sum_scoef_sign {S : Symbols Sig.toGTermSignature} (s : Bool) (x : Sig.GTerm) :
    ∀ P : List (Bool × Sig.GTerm),
      ((P.map fun p => (s == p.1, p.2)).map (scoef S x)).sum =
        if s then (P.map (scoef S x)).sum else - (P.map (scoef S x)).sum
  | [] => by cases s <;> simp
  | ⟨b, v⟩ :: P => by
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        sum_scoef_sign s x P]
      cases s <;> cases b <;> simp [scoef] <;> omega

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
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc) :
    ∀ xs : List Sig.GTerm, xs ≠ [] →
      registry.theory.normTerm (encode S.add S.zero xs) = encode S.add S.zero xs →
      (∀ x ∈ xs, Known t x) →
      ∃ blk t', Extends registry C.tests acc t blk t' ∧ Known t' (encode S.add S.zero xs) := by
  obtain ⟨har, -, -⟩ := arities S
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro h; exact absurd rfl h
  | append_singleton ys a ih =>
      intro _ hT hk
      by_cases hys : ys = []
      · subst hys
        exact ⟨[], t, Extends.refl hnd t, by simpa [encode] using hk a (by simp)⟩
      rw [DHGroup.encode_append_one hys] at hT ⊢
      have hsub : ∀ u, u.IsSubterm (.func S.add [encode S.add S.zero ys, a]) →
          registry.theory.normTerm u = u :=
        fun u hu => registry.theory.subtermNormal _ _ hT hu
      have hys' := hsub (encode S.add S.zero ys) (.func (by simp) (.refl _))
      have ha := hsub a (.func (by simp) (.refl _))
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ :=
        ih hys hys' (fun x hx => hk x (List.mem_append_left _ hx))
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := closes_of_normal (D := C.tests)
        (args := [encode S.add S.zero ys, a]) C.normal rfl (he₁.steps hacc) he₁.criterion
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
/-- **The sum of known atoms closes**: the comb of the negative atoms, its negation, and the comb
of it with the positive atoms (Lankford's normal form), each a normal construction. -/
theorem atomsCloses {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction C.tests acc)
    (L : List (Bool × Sig.GTerm))
    (hL : ∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2 ∧
      IsGAtom S.add S.neg S.zero e.2) :
    SumCloses registry C.tests S acc t L := by
  obtain ⟨-, hneg, hzer⟩ := arities S
  have hT : registry.theory.normTerm (sval S L) = sval S L :=
    sval_normal hmod fun e he => (hL e he).1
  -- the atoms of the normal form are the list's
  have hknown : ∀ v, DHGroup.InBag v (Tamalean.Engine.Theories.DHGroup.nfPair (sbag S L)) →
      Known t v := by
    intro v hv
    obtain ⟨e, he, hv'⟩ := inBag_sbag (DHGroup.mem_nfPair hv)
    rw [DHGroup.gflat_atom (hL e he).2.2] at hv'
    rcases hv' with h | h
    · rw [List.mem_singleton.mp h]
      exact (hL e he).2.1
    · simp at h
  have hsv : sval S L = encode S.add S.zero (Tamalean.Engine.Theories.DHGroup.gList S.add S.neg
      S.zero (Tamalean.Engine.Theories.DHGroup.nfPair (sbag S L)).1
      (Tamalean.Engine.Theories.DHGroup.nfPair (sbag S L)).2) := rfl
  unfold SumCloses
  rw [hsv] at hT ⊢
  revert hT
  revert hknown
  generalize Tamalean.Engine.Theories.DHGroup.nfPair (sbag S L) = X
  obtain ⟨P, N⟩ := X
  intro hknown hT
  dsimp only at hknown hT ⊢
  have hP : ∀ v ∈ P, Known t v := fun v hv => hknown v (.inl hv)
  cases N with
  | nil =>
      rw [DHGroup.gList_nil] at hT ⊢
      by_cases hPe : P = []
      · subst hPe
        obtain ⟨blk, t', he, hk⟩ := closes_of_normal (D := C.tests) (args := []) C.normal rfl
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
      -- the comb of the negative atoms
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := C.combCloses hsyms hacc hnd (q :: qs) (by simp) hNn
        (fun v hv => hknown v (.inr hv))
      -- its negation
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := closes_of_normal (D := C.tests)
        (args := [encode S.add S.zero (q :: qs)]) C.normal rfl (he₁.steps hacc) he₁.criterion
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

end DeductionRequirements

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} (C : DeductionRequirements registry S)
  (hmod : ModuleCarrier registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)

include hmod hsyms in
/-- **The sum of a list of known normal forms closes**, given its base: by induction on the
list's weight, an element is replaced by its parts (`parts`), or, readable with sign `+`, read
last (`closes_of_usable`). -/
theorem sumCloses (hbase : AddBase registry C.tests S) {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t)
    (hnd : normalDeduction C.tests acc) (honce : DerivedOnce acc) :
    ∀ L : List (Bool × Sig.GTerm), (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumCloses registry C.tests S acc t L := by
  obtain ⟨har, -, -⟩ := arities S
  suffices H : ∀ m (L : List (Bool × Sig.GTerm)), sweight acc L = m →
      (∀ e ∈ L, registry.theory.normTerm e.2 = e.2 ∧ Known t e.2) →
      SumCloses registry C.tests S acc t L from fun L => H _ L rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L hm hL
  by_cases hB : ∀ e ∈ L, IsGAtom S.add S.neg S.zero e.2 ∨ e.1 = false ∧ Readable S acc e.2
  · by_cases hA : ∃ e ∈ L, ¬ IsGAtom S.add S.neg S.zero e.2
    · exact hbase L hacc hnd honce (fun e he => ⟨(hL e he).1, (hL e he).2, hB e he⟩) hA
    · push Not at hA
      exact C.atomsCloses hmod hsyms hacc hnd L fun e he => ⟨(hL e he).1, (hL e he).2, hA e he⟩
  push Not at hB
  obtain ⟨⟨s, c⟩, he, hat, hrd⟩ := hB
  dsimp only at hat hrd
  have hperm : L.Perm ((s, c) :: L.erase (s, c)) := List.perm_cons_erase he
  have hrest : ∀ x ∈ L.erase (s, c), registry.theory.normTerm x.2 = x.2 ∧ Known t x.2 :=
    fun x hx => hL x (List.mem_of_mem_erase hx)
  have hrestn : ∀ x ∈ L.erase (s, c), registry.theory.normTerm x.2 = x.2 :=
    fun x hx => (hrest x hx).1
  have hmL : m = 3 ^ kidx acc c + sweight acc (L.erase (s, c)) := by
    rw [← hm, sweight, perm_sum_nat hperm, List.map_cons, List.sum_cons]
    rfl
  have h3 := three_pow_pos (kidx acc c)
  have hsv : sval S L = sval S ((s, c) :: L.erase (s, c)) := sval_perm hperm
  obtain ⟨hcn, hck⟩ : registry.theory.normTerm c = c ∧ Known t c := hL _ he
  by_cases hR : Readable S acc c
  · -- `c`, readable with sign `+`, is read last
    obtain rfl : s = true := by
      cases s
      · exact absurd hR (hrd rfl)
      · rfl
    obtain ⟨st, hst, hKD, hnadd, -⟩ := hR
    obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih (sweight acc (L.erase (true, c))) (by omega) _ rfl hrest
    obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := Extends.filter hacc honce he₁
    have hacc₁ := he₁'.steps hacc
    have hnd₁ := he₁'.criterion
    have hrn := sval_normal hmod hrestn
    have hargs : ∀ a ∈ [c, sval S (L.erase (true, c))],
        registry.theory.normTerm a = a ∧ Known t₁' a := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨hcn, hck.mono he₁'.le.2⟩
      · exact ⟨hrn, hk₁.mono hle₁.2⟩
    have hlen : [c, sval S (L.erase (true, c))].length = Sig.funArity S.add := by simp [har]
    have hcl : Closes registry C.tests (acc ++ blk₁') t₁' S.add
        [c, sval S (L.erase (true, c))] := by
      by_cases hk : Known t₁'
          (registry.theory.normTerm (.func S.add [c, sval S (L.erase (true, c))]))
      · exact closes_of_known hnd₁ hk
      by_cases hN : C.tests.normalApp S.add [c, sval S (L.erase (true, c))] = true
      · exact closes_of_normal C.normal rfl hacc₁ hnd₁ hsyms.1 hlen hargs hN
      have hN' : normalApp registry.theory S.add [c, sval S (L.erase (true, c))] = false := by
        simpa [deduction] using Bool.eq_false_iff.mpr hN
      have hon : onLayer C.normal.inT c = true := onLayer_of_not_atom hsyms hat
      refine closes_of_usable C.normal rfl hacc₁ hnd₁ hsyms.1 hlen hargs (i := 0)
        ⟨by rw [har]; omega, ?_, ?_, ?_⟩
      · simp only [kdConcludedIn, List.any_eq_true, decide_eq_true_eq]
        exact ⟨st, List.mem_append_left _ hst, by simpa [argVal] using hKD⟩
      · have hr2 : (List.range 2).erase 0 = [1] := by decide
        simp [deduction, admits, argsAt, argVal, har, hr2, hcn, hrn, hon, hN']
      · intro _ _ a ha hr hKDa
        simp only [argVal_lt (show 0 < [c, sval S (L.erase (true, c))].length by simp),
          List.getElem_cons_zero, hcn] at hKDa
        obtain rfl := kd_unique C.normal hacc₁ honce₁ ha (List.mem_append_left _ hst) hKDa hKD
        exact hnadd 0 hr
    obtain ⟨blk₂, t₂, he₂, hk₂⟩ := hcl
    refine ⟨blk₁' ++ blk₂, t₂, he₁'.trans he₂, ?_⟩
    rw [hsv]
    rwa [normTerm_add_sval hmod hcn hrestn] at hk₂
  -- otherwise `c` is replaced by its parts
  rcases parts C hmod hsyms hacc hnd hck with h | h | ⟨P, hPl, hP, hPc⟩
  · exact absurd h hat
  · exact absurd h hR
  have hw : sweight acc ((P.map fun p => (s == p.1, p.2)) ++ L.erase (s, c)) < m := by
    have hPw : sweight acc (P.map fun p => (s == p.1, p.2)) = sweight acc P := by
      simp [sweight, List.map_map, Function.comp_def]
    have := sweight_parts hPl (fun p hp => (hP p hp).2.2)
    rw [sweight_append, hPw]
    omega
  obtain ⟨blk, t', he', hk'⟩ := ih _ hw _ rfl (by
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
/-- **The closure at `add`**, given its base. -/
theorem addCloses (hbase : AddBase registry C.tests S) {acc : GDetailedTrace Sig}
    {t : GState Sig} {args : List Sig.GTerm} (hacc : GSteps registry initialState acc t)
    (hnd : normalDeduction C.tests acc) (honce : DerivedOnce acc)
    (hlen : args.length = Sig.funArity S.add)
    (hargs : ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) :
    Closes registry C.tests acc t S.add args := by
  obtain ⟨har, -, -⟩ := arities S
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
  have hp := hargs p (by simp)
  have hq := hargs q (by simp)
  obtain ⟨blk, t', he, hk⟩ := C.sumCloses hmod hsyms hbase hacc hnd honce [(true, p), (true, q)]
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
        C.addCloses hmod hsyms hbase hacc hnd honce hlen hargs)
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
