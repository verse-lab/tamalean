module

public import Tamalean.Metatheory.Theories.NormalForm.Mode
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# When the run first knew a term

A theory's closures build the value of a list of known terms by induction on when the run first
knew each (`GroupSum.lean`, `RingProduct.lean`, `DHModule/ClosureExp.lean`).  The run knows a term
from the first step that concludes `KU` or `KD` of it (`first_knowing`), after `kidx` steps.  At a
set of the theory's symbols, that step gives the term's **parts** (`partsAt`), arguments the run
knew earlier.  A list weighs `3^kidx` for each element that counts (`weight`), so an element weighs
more than the two parts, at most, that replace it (`weight_parts`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kdConcludedIn kuConcludedIn)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-! ## When the run first knew a term -/

/-- The first `m ≤ n` at which `p` holds, else `n`. -/
def firstUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (firstUpTo p n) then firstUpTo p n else n + 1

/-- `p` holds at none before it, and holds at it unless it is `n`. -/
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

/-- A prefix that knows the term is no shorter. -/
theorem kidx_le {acc : GDetailedTrace Sig} {u : Sig.GTerm} {n : Nat}
    (h : knownIn (acc.take n) u = true) : kidx acc u ≤ n := by
  obtain ⟨-, h2, -⟩ := firstUpTo_spec (fun n => knownIn (acc.take n) u) acc.length
  by_contra hlt
  have := h2 n (by unfold kidx at hlt; omega)
  simp [h] at this

/-- That prefix of the run knows the term. -/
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

/-- It is no longer than the run. -/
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

/-! ## The weight of a list -/

variable {α : Type} {P : α → Prop} {term : α → Sig.GTerm} {acc : GDetailedTrace Sig} {L : List α}

open Classical in
/-- **The weight of a list** whose elements stand for known terms: an element `P` holds of weighs
`3^(when the run first knew its term)`, any other nothing. -/
noncomputable def weight (P : α → Prop) (term : α → Sig.GTerm) (acc : GDetailedTrace Sig)
    (L : List α) : Nat :=
  (L.map fun e => if P e then 3 ^ kidx acc (term e) else 0).sum

/-- An element `P` holds of adds its weight. -/
theorem weight_cons_of {e : α} (h : P e) (L : List α) :
    weight P term acc (e :: L) = 3 ^ kidx acc (term e) + weight P term acc L := by
  simp [weight, h]

/-- Any other adds nothing. -/
theorem weight_cons_of_not {e : α} (h : ¬ P e) (L : List α) :
    weight P term acc (e :: L) = weight P term acc L := by
  simp [weight, h]

/-- So an element adds at most `3^(when the run first knew its term)`. -/
theorem weight_cons_le (e : α) (L : List α) :
    weight P term acc (e :: L) ≤ 3 ^ kidx acc (term e) + weight P term acc L := by
  by_cases h : P e
  · exact Nat.le_of_eq (weight_cons_of h L)
  · rw [weight_cons_of_not h]
    exact Nat.le_add_left _ _

/-- Two lists weigh the sum of their weights. -/
theorem weight_append (L L' : List α) :
    weight P term acc (L ++ L') = weight P term acc L + weight P term acc L' := by
  simp [weight]

/-- The weight of a list's image. -/
theorem weight_map {β : Type} (f : β → α) (L : List β) :
    weight P term acc (L.map f) = weight (fun e => P (f e)) (fun e => term (f e)) acc L := by
  simp [weight, Function.comp_def]

/-- The weight does not depend on the order. -/
theorem weight_perm {L' : List α} (h : L.Perm L') :
    weight P term acc L = weight P term acc L' :=
  (h.map _).sum_nat

/-- Without an element `P` holds of, the list weighs that much less. -/
theorem weight_erase_of [DecidableEq α] {e : α} (he : e ∈ L) (h : P e) :
    weight P term acc L = 3 ^ kidx acc (term e) + weight P term acc (L.erase e) := by
  rw [weight_perm (List.perm_cons_erase he), weight_cons_of h]

/-- Without any other, it weighs the same. -/
theorem weight_erase_of_not [DecidableEq α] {e : α} (he : e ∈ L) (h : ¬ P e) :
    weight P term acc L = weight P term acc (L.erase e) := by
  rw [weight_perm (List.perm_cons_erase he), weight_cons_of_not h]

/-- So without an element the list weighs no more. -/
theorem weight_erase_le [DecidableEq α] {e : α} (he : e ∈ L) :
    weight P term acc (L.erase e) ≤ weight P term acc L := by
  by_cases h : P e
  · rw [weight_erase_of he h]
    exact Nat.le_add_left _ _
  · exact Nat.le_of_eq (weight_erase_of_not he h).symm

/-- A list with no element `P` holds of weighs nothing. -/
theorem weight_eq_zero (h : ∀ e ∈ L, ¬ P e) : weight P term acc L = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      rw [weight_cons_of_not (h e (by simp)), ih fun e' he' => h e' (by simp [he'])]

/-- The weight does not change when the run goes on. -/
theorem weight_run_append (h : ∀ e ∈ L, knownIn acc (term e) = true)
    (blk : GDetailedTrace Sig) : weight P term (acc ++ blk) L = weight P term acc L :=
  congrArg List.sum (List.map_congr_left fun e he => by rw [kidx_append (h e he)])

/-- At most two elements, each known earlier, weigh less than the term they replace. -/
theorem weight_parts {u : Sig.GTerm} (hl : L.length ≤ 2)
    (h : ∀ e ∈ L, kidx acc (term e) < kidx acc u) : weight P term acc L < 3 ^ kidx acc u := by
  have hb : ∀ e ∈ L, 3 ^ kidx acc (term e) * 3 ≤ 3 ^ kidx acc u := fun e he => by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (h e he)
  match L, hl with
  | [], _ => exact Nat.pow_pos (by decide)
  | [a], _ =>
      have := hb a (by simp)
      have := weight_cons_le (P := P) (term := term) (acc := acc) a []
      have h0 : weight P term acc [] = 0 := rfl
      have : 0 < 3 ^ kidx acc (term a) := Nat.pow_pos (by decide)
      omega
  | [a, b], _ =>
      have := hb a (by simp)
      have := hb b (by simp)
      have := weight_cons_le (P := P) (term := term) (acc := acc) a [b]
      have := weight_cons_le (P := P) (term := term) (acc := acc) b []
      have h0 : weight P term acc [] = 0 := rfl
      have : 0 < 3 ^ kidx acc (term a) := Nat.pow_pos (by decide)
      omega

/-! ## The parts of a known term -/

/-- **The parts of a known term at a set `G` of the theory's symbols**, read off the first step that
knew it: the term is no application of a symbol of `G`, is readable at `G` (`ReadableAt`), or is
the normal form of an application of a symbol of `G` to arguments the run knew earlier, by a normal
construction or a deconstruction at that symbol. -/
theorem partsAt
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (hpay : registry.freshPayloadCheck = true) {D D₀ : TheoryDeduction Sig}
    (hN : ∀ {g args}, D₀.inT g = true → D₀.normalApp g args = true →
      normalApp registry.theory g args = true)
    {G : Sig.FunSym → Prop} (hG : ∀ g, G g → D₀.inT g = true) {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t) {M : Mode registry D D₀}
    (hnd : M.Inv acc) {u : Sig.GTerm} (hk : Known t u) :
    (∀ g args, G g → u ≠ .func g args) ∨ ReadableAt G acc u ∨
      ∃ g args, G g ∧ args.length = Sig.funArity g ∧
        u = registry.theory.normTerm (.func g args) ∧
        (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a ∧ kidx acc a < kidx acc u) ∧
        (registry.theory.normTerm (.func g args) = registry.theory.acCanon (.func g args) ∨
          ReadableAt (· ≠ g) acc u) := by
  have hidem := registry.theory.normTerm_idempotent
  obtain ⟨axioms, ps, thys, unions, hs⟩ := hsplit
  obtain ⟨j, hj, hki, hjk, hc⟩ := first_knowing ((known_iff hacc).mp hk)
  obtain ⟨s₁, s₂, hs₁, hT⟩ := hacc.decompose hj
  have hth := hT.theory_eq
  have hst : acc[j] ∈ acc := List.getElem_mem hj
  -- the step's arguments, normalized, which the run knew before it
  have hargs : ∀ g, u = registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) →
      (∀ k < Sig.funArity g, GFact.KU (registry.theory.normTerm (acc[j].valuation ⟨k⟩)) ∈
        acc[j].premise ∨ GFact.KD (registry.theory.normTerm (acc[j].valuation ⟨k⟩)) ∈
          acc[j].premise) →
      let args := (constructionArgs acc[j].valuation g).map registry.theory.normTerm
      args.length = Sig.funArity g ∧ u = registry.theory.normTerm (.func g args) ∧
        ∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a ∧ kidx acc a < kidx acc u := by
    intro g hu hpr
    refine ⟨by simp [constructionArgs], ?_, fun a ha => ?_⟩
    · rw [hu]
      exact registry.theory.normFunc_congr g _ _
        (by simp [List.map_map, Function.comp_def, hidem])
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hk' : k < Sig.funArity g := by simpa [constructionArgs] using hk
    have hv₁ : Known s₁ (registry.theory.normTerm (acc[j].valuation ⟨k⟩)) :=
      (hpr k hk').imp (fun h => hT.persistent_premise h rfl) (fun h => hT.persistent_premise h rfl)
    have := kidx_le ((known_iff hs₁).mp hv₁)
    rw [show ((constructionArgs acc[j].valuation g).map registry.theory.normTerm)[k] =
      registry.theory.normTerm (acc[j].valuation ⟨k⟩) by simp [constructionArgs]]
    exact ⟨hidem _, hv₁.imp (fun h => hacc.persistent_of_take hs₁ h rfl)
      (fun h => hacc.persistent_of_take hs₁ h rfl), by omega⟩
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
      refine .inl fun g args _ h => ?_
      simp [h, GTerm.IsConst] at this
    · -- a fresh name
      have hFr := AttackerRules.genFresh_consumes_fresh (dt := [acc[j]]) (p := 0) (by simp) hgf hKU
      have hFrs : GFact.Fr u ∈ s₁ := hT.premise_avail _ (Multiset.mem_of_mem_filter hFr)
      have := reachable_Fr_isFresh registry hpay hs₁ hFrs
      refine .inl fun g args _ h => ?_
      simp [h, GTerm.IsFresh] at this
    · -- a construction
      have hu : u = registry.theory.normTerm (.func g (constructionArgs acc[j].valuation g)) := by
        rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hKU
        exact hKU
      cases hgT : D₀.inT g with
      | false =>
          refine .inl fun g' args hg' h => ?_
          have := offLayer_of_landsOff M.landsOff hacc (M.deduction hnd) hst hgd hgT hr
          rw [← hu, h] at this
          cases (hG g' hg').symm.trans this
      | true =>
          obtain ⟨hl, hua, hpk⟩ := hargs g hu fun k hk => .inl (by
            have h := construction_mem_premise hr hk
            rwa [hth] at h)
          have hc := hN hgT (Mode.normalApp_of_construction hacc hnd hst hgT hr)
          simp only [normalApp, decide_eq_true_eq] at hc
          by_cases hg : G g
          · exact .inr (.inr ⟨g, _, hg, hl, hua, hpk, .inl hc⟩)
          refine .inl fun g' args hg' h => hg ?_
          obtain ⟨bs, hbs⟩ := registry.theory.acCanon_law.head g
            ((constructionArgs acc[j].valuation g).map registry.theory.normTerm)
          rw [hua, hc, hbs] at h
          exact (GTerm.func.inj h).1 ▸ hg'
  · -- a step that concluded `KD u`
    by_cases h : ∃ g i, G g ∧ acc[j].lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i
    · obtain ⟨g, i, hg, hr⟩ := h
      obtain ⟨hl, hua, hpk⟩ := hargs g
        (by have h := (deconstruction_mem_conclusion hr).mp hKD; rwa [hth, GFact.KD.injEq] at h)
        fun k hk => by
          have h := deconstruction_mem_premise hr hk
          rw [hth] at h
          split at h
          exacts [.inr h, .inl h]
      refine .inr (.inr ⟨g, _, hg, hl, hua, hpk, .inr ⟨acc[j], hst, hKD, fun g' i' hne hr' => ?_⟩⟩)
      have h := congrArg GProtocolRule.conclusions (hr'.symm.trans hr)
      simp only [AttackerRules.kdTheoryRule, List.cons.injEq, GFact.KD.injEq, GTerm.func.injEq,
        and_true] at h
      exact hne h.1
    · exact .inr (.inl ⟨acc[j], hst, hKD, fun g i hg hr => h ⟨g, i, hg, hr⟩⟩)

end Tamalean.Metatheory.Theories.NormalForm
