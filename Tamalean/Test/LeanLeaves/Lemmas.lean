import Tamalean.Test.LeanLeaves.Realize
import Tamalean.Test.LeanLeaves.Attr

/-!
# Experiment: translation lemmas

What a realized context says (`Realize.lean`), as facts `grind` and `omega` can use.  Each lemma
has an explicit pattern and belongs to the attribute `tamaleaf` only.
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Steps -/

/-- A step fires one rule. -/
theorem ruleAt_unique {dt : GDetailedTrace Sig} {r r' : GLawfulProtocolRule Sig} {i : Nat}
    (h : RuleAt dt r i) (h' : RuleAt dt r' i) : r = r' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

grind_pattern [tamaleaf] ruleAt_unique => RuleAt dt r i, RuleAt dt r' i

/-! ## Sorts -/

section Sorts

variable {TSig : GTermSignature}

theorem isFresh_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    ¬ (GTerm.func f args).IsFresh := id

theorem isFresh_const (c : String) : ¬ (GTerm.const (TSig := TSig) c).IsFresh := id

theorem isConst_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    ¬ (GTerm.func f args).IsConst := id

theorem isConst_fresh (n : Nat) : ¬ (GTerm.fresh (TSig := TSig) n).IsConst := id

grind_pattern [tamaleaf] isFresh_func => (GTerm.func f args).IsFresh
grind_pattern [tamaleaf] isFresh_const => (GTerm.const (TSig := TSig) c).IsFresh
grind_pattern [tamaleaf] isConst_func => (GTerm.func f args).IsConst
grind_pattern [tamaleaf] isConst_fresh => (GTerm.fresh (TSig := TSig) n).IsConst

end Sorts

end Tamalean.Test.LeanLeaves

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Time points -/

/-- No step lies strictly between `a` and `b` (`Constraint.adjacent`, which `kuFact` records):
as arithmetic. -/
theorem adjacent_le {a b : Nat} (h : ∀ k, ¬ a < k ∨ ¬ k < b) : b ≤ a + 1 := by
  rcases h (a + 1) with h | h <;> omega

/-! ## A step is an instance of its rule -/

/-- Membership in a list, as a disjunction that a literal list unfolds to by computation. -/
def memL {α : Type _} (a : α) : List α → Prop
  | [] => False
  | [b] => a = b
  | b :: bs => a = b ∨ memL a bs

theorem memL_of_mem {α : Type _} {a : α} : ∀ {l : List α}, a ∈ l → memL a l
  | [], h => by simp at h
  | [b], h => by simpa [memL] using h
  | b :: c :: bs, h => by
      rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr (memL_of_mem h)

/-- **The step at `i` is an instance of the rule `r`** under a valuation `ρ` of normal forms:
its premises, its actions and its conclusions are among the rule's, read under `ρ`. -/
structure StepInst (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (r : GLawfulProtocolRule Sig) (i : Nat) (ρ : Sig.TermValuation) : Prop where
  normal : ∀ x, registry.theory.normTerm (ρ x) = ρ x
  prem : ∀ f, PremAt dt f i → memL f (r.rule.premises.map (realFact registry.theory ρ))
  act : ∀ a, dt.actionAtIdx a i → memL a (r.rule.actions.map (realAction registry.theory ρ))
  conc : ∀ f, ConcAt dt f i → memL f (r.rule.conclusions.map (realFact registry.theory ρ))

theorem ruleAt_stepInst {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {r : GLawfulProtocolRule Sig} {i : Nat}
    (h : RuleAt dt r i) : ∃ ρ, StepInst registry dt r i ρ := by
  obtain ⟨hi, rfl⟩ := h
  have hT := registry.step_theory htr hi
  refine ⟨nvOf registry.theory (dt[i]'hi).valuation, nvOf_normal _ _, ?_, ?_, ?_⟩
  · rintro f ⟨_, hf⟩
    rw [GStep.premise, Multiset.mem_coe, List.mem_map] at hf
    obtain ⟨F, hF, rfl⟩ := hf
    exact memL_of_mem (List.mem_map.mpr ⟨F, hF, by rw [realFact_eq, hT]⟩)
  · rintro a ⟨_, ha⟩
    rw [GStep.label, Multiset.mem_coe, List.mem_map] at ha
    obtain ⟨A, hA, rfl⟩ := ha
    exact memL_of_mem (List.mem_map.mpr ⟨A, hA, by rw [realAction_eq, hT]⟩)
  · rintro f ⟨_, hf⟩
    rw [GStep.conclusion, Multiset.mem_coe, List.mem_map] at hf
    obtain ⟨F, hF, rfl⟩ := hf
    exact memL_of_mem (List.mem_map.mpr ⟨F, hF, by rw [realFact_eq, hT]⟩)

/-! ## Fresh names -/

/-- Two steps that consume one `Fr t` are one step. -/
theorem linPrem_fr_unique {registry : GRuleRegistry Sig} (hff : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTerm} {i j : Nat} (hi : LinPremAt dt (.Fr t) i) (hj : LinPremAt dt (.Fr t) j) :
    i = j := by
  obtain ⟨hi, hci⟩ := hi
  obtain ⟨hj, hcj⟩ := hj
  exact fresh_consumed_unique hff htr hfu hi hj hci hcj

grind_pattern [tamaleaf] linPrem_fr_unique =>
  registry.frFromFresh, registry.DetailedTraces dt, LinPremAt dt (GFact.Fr t) i,
    LinPremAt dt (GFact.Fr t) j

/-- Two steps that log one built-in `Fresh t` are one step (trace validity). -/
theorem fresh_act_unique {dt : GDetailedTrace Sig} (hfu : dt.FreshUnique) {t : Sig.GTerm}
    {i j : Nat} (hi : dt.actionAtIdx (.Fresh t) i) (hj : dt.actionAtIdx (.Fresh t) j) : i = j :=
  hfu t i j hi hj

grind_pattern [tamaleaf] fresh_act_unique =>
  dt.FreshUnique, dt.actionAtIdx (GAction.Fresh t) i, dt.actionAtIdx (GAction.Fresh t) j

/-! ## What the redundancy criteria give -/

/-- On the traces the criteria keep, a `KU` is logged once (N5↑). -/
theorem ku_unique {registry : GRuleRegistry Sig} {NR : GDetailedTrace Sig → Prop}
    (hk : KUUnique registry NR) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) (hn : NR dt) {u : Sig.GTerm} {i j : Nat}
    (hi : dt.actionAtIdx (.KU u) i) (hj : dt.actionAtIdx (.KU u) j) : i = j := by
  obtain ⟨hi, hui⟩ := hi
  obtain ⟨hj, huj⟩ := hj
  exact hk dt ⟨htr, hfu⟩ hn i j hi hj u hui huj

grind_pattern [tamaleaf] ku_unique =>
  KUUnique registry NR, registry.DetailedTraces dt, dt.actionAtIdx (GAction.KU u) i,
    dt.actionAtIdx (GAction.KU u) j

/-- On the traces the criteria keep, a `KD` is concluded once (N5↓). -/
theorem kd_unique {registry : GRuleRegistry Sig} {NR : GDetailedTrace Sig → Prop}
    (hk : KDUnique registry NR) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) (hn : NR dt) {u : Sig.GTerm} {i j : Nat}
    (hi : ConcAt dt (.KD u) i) (hj : ConcAt dt (.KD u) j) : i = j := by
  obtain ⟨hi, hui⟩ := hi
  obtain ⟨hj, huj⟩ := hj
  exact hk dt ⟨htr, hfu⟩ hn i j hi hj u hui huj

grind_pattern [tamaleaf] kd_unique =>
  KDUnique registry NR, registry.DetailedTraces dt, ConcAt dt (GFact.KD u) i,
    ConcAt dt (GFact.KD u) j

/-- On the traces the criteria keep, a `KD` conclusion comes before the `KU` of the same
message (N6). -/
theorem kd_before_ku {registry : GRuleRegistry Sig} {NR : GDetailedTrace Sig → Prop}
    {heads : List (Sig.FunSym × Nat)} (hk : KDBeforeKU registry NR heads)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) {u : Sig.GTerm} {i j : Nat}
    (hi : ConcAt dt (.KD u) i) (hj : dt.actionAtIdx (.KU u) j) : i < j := by
  obtain ⟨hi, hui⟩ := hi
  obtain ⟨hj, huj⟩ := hj
  exact (hk dt ⟨htr, hfu⟩ hn i j hi hj u hui huj).1

grind_pattern [tamaleaf] kd_before_ku =>
  KDBeforeKU registry NR heads, registry.DetailedTraces dt, ConcAt dt (GFact.KD u) i,
    dt.actionAtIdx (GAction.KU u) j

end Tamalean.Test.LeanLeaves

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The carrier's alien-head law, for terms over atoms -/

/-- A fresh name or a public constant. -/
def AtomT {TSig : GTermSignature} (t : GTerm TSig) : Prop := t.IsFresh ∨ t.IsConst

theorem atomT_of_fresh {TSig : GTermSignature} {t : GTerm TSig} (h : t.IsFresh) : AtomT t :=
  .inl h

theorem atomT_const {TSig : GTermSignature} (c : String) : AtomT (GTerm.const (TSig := TSig) c) :=
  .inr trivial

grind_pattern [tamaleaf] atomT_of_fresh => AtomT t
grind_pattern [tamaleaf] atomT_const => AtomT (GTerm.const (TSig := TSig) c)

/-- **The alien-head law over atoms**: a symbol of the theory applied to two atoms does not
normalize to an application of a symbol foreign to the theory (`GTheory.alienOpaque_sound`, with
the atoms fixed by the open-comparison law).  `sortedClash`'s argument, as a lemma. -/
theorem alien_head2 {T : GTheory Sig} {f g : Sig.FunSym} {a b : Sig.GTerm} {bs : List Sig.GTerm}
    (hop : T.openSubst = true) (hf : T.alienOpaque f = false) (hg : T.alienOpaque g = true)
    (ha : AtomT a) (hb : AtomT b) (h : T.normTerm (.func f [a, b]) = .func g bs) : False := by
  obtain ⟨x, hx, hsub⟩ := T.alienOpaque_sound f [a, b] (by simp [hf]) g bs h (by simp [hg])
  have hatoms := T.openAtoms_sound hop
  have key : ∀ x : Sig.GTerm, AtomT x → ¬ (GTerm.func g bs).IsSubterm (T.normTerm x) := by
    intro x hx hs
    rcases x with n | c | _
    · rw [hatoms.1] at hs; cases hs
    · rw [hatoms.2] at hs; cases hs
    · rcases hx with hx | hx <;> exact hx.elim
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [key _ ha hsub, key _ hb hsub]

grind_pattern [tamaleaf] alien_head2 => T.normTerm (GTerm.func f [a, b]), GTerm.func g bs

end Tamalean.Test.LeanLeaves

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core

/-! ## The occurs check, as arithmetic on sizes

A term is larger than each of its arguments (`sizeOf`); `grind` then refutes `x = f(…x…)` by
congruence on `sizeOf` and linear arithmetic, at any depth.  For the free part of the theory
only: a realized term is a constructor tree exactly at the symbols the carrier normalizes
argument-wise, and the lemmas are about `GTerm.func`, not about `normTerm`. -/

section Sizes

variable {TSig : GTermSignature}

theorem size_arg1 (f : TSig.FunSym) (a : GTerm TSig) : sizeOf a < sizeOf (GTerm.func f [a]) := by
  simp; omega

theorem size_arg2_1 (f : TSig.FunSym) (a b : GTerm TSig) :
    sizeOf a < sizeOf (GTerm.func f [a, b]) := by
  simp; omega

theorem size_arg2_2 (f : TSig.FunSym) (a b : GTerm TSig) :
    sizeOf b < sizeOf (GTerm.func f [a, b]) := by
  simp; omega

grind_pattern [tamaleaf] size_arg1 => GTerm.func f [a]
grind_pattern [tamaleaf] size_arg2_1 => GTerm.func f [a, b]
grind_pattern [tamaleaf] size_arg2_2 => GTerm.func f [a, b]

end Sizes

end Tamalean.Test.LeanLeaves
