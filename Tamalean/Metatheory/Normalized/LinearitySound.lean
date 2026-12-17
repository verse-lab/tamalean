module

public import Tamalean.Engine.Normalized.Linearity
public import Tamalean.Metatheory.Normalized.Semantics
public import Mathlib.Data.List.GetD

/-!
# Linear-fact accounting (the `NonInjectiveFactInstance` kernel)

Tamarin closes a constraint system when a *linear* fact instance would have to be
consumed by two different steps: linear facts are consumed at most as often as
they are produced.  This module proves the trace-semantics kernel that backs
that closing rule — a **conservation law** for the multiplicity of a linear fact:

```
count f final.linear + (times f is consumed) = count f initial.linear + (times f is produced)
```

From it, `consumed f ≤ count f initial.linear + produced f`, and over a trace
from `initialState` (empty linear state) simply `consumed f ≤ produced f`.  A
fresh fact `Fr(t)` produced at most once is therefore consumed at most once —
the contradiction that refutes "two rules fired with the same fresh term".  This
file proves the general accounting; the freshness bridge (`Freshness.lean`: a
`Fr(t)` is concluded by at most one step) builds on it separately.

The definitions it is about are in `Linearity.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- How many copies of the linear fact `f` this step consumes (as a linear
premise). -/
@[expose] def GStep.linConsumes (ra : GStep Sig) (f : GFact Sig) : Nat :=
  Multiset.count f (filterLinear ra.premise)

/-- How many copies of the linear fact `f` this step produces (as a linear
conclusion). -/
@[expose] def GStep.linProduces (ra : GStep Sig) (f : GFact Sig) : Nat :=
  Multiset.count f (filterLinear ra.conclusion)

/-- Total consumption of `f` along a trace. -/
def GDetailedTrace.consumed (dt : GDetailedTrace Sig) (f : GFact Sig) : Nat :=
  (dt.map (·.linConsumes f)).sum

/-- Total production of `f` along a trace. -/
@[expose] def GDetailedTrace.produced (dt : GDetailedTrace Sig) (f : GFact Sig) : Nat :=
  (dt.map (·.linProduces f)).sum

@[simp] theorem GDetailedTrace.consumed_append (a b : GDetailedTrace Sig) (f : GFact Sig) :
    GDetailedTrace.consumed (a ++ b) f = GDetailedTrace.consumed a f + GDetailedTrace.consumed b f := by
  simp [GDetailedTrace.consumed]

@[simp] theorem GDetailedTrace.produced_append (a b : GDetailedTrace Sig) (f : GFact Sig) :
    GDetailedTrace.produced (a ++ b) f = GDetailedTrace.produced a f + GDetailedTrace.produced b f := by
  simp [GDetailedTrace.produced]

@[simp] theorem GDetailedTrace.consumed_singleton (ra : GStep Sig) (f : GFact Sig) :
    GDetailedTrace.consumed [ra] f = ra.linConsumes f := by
  simp [GDetailedTrace.consumed]

@[simp] theorem GDetailedTrace.produced_singleton (ra : GStep Sig) (f : GFact Sig) :
    GDetailedTrace.produced [ra] f = ra.linProduces f := by
  simp [GDetailedTrace.produced]

/-- One transition conserves the multiplicity of `f`: final count plus what the
step consumes equals initial count plus what it produces. -/
theorem GTransition.count_linear {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig}
    {ra : GStep Sig} (h : GTransition registry s ra s') (f : GFact Sig) :
    Multiset.count f s'.linear + ra.linConsumes f
      = Multiset.count f s.linear + ra.linProduces f := by
  cases h with
  | mk ra frame hmem hside hpers =>
    simp only [GStep.linConsumes, GStep.linProduces, Multiset.count_add]
    omega

/-- **Conservation law.** Over any run, the final multiplicity of `f` plus its
total consumption equals its initial multiplicity plus its total production. -/
theorem GSteps.linear_conservation {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s0 : GState Sig}
    (f : GFact Sig) : ∀ {dt : GDetailedTrace Sig} {sf : GState Sig},
      GSteps registry s0 dt sf →
      Multiset.count f sf.linear + dt.consumed f
        = Multiset.count f s0.linear + dt.produced f := by
  intro dt sf h
  induction h with
  | refl => simp [GDetailedTrace.consumed, GDetailedTrace.produced]
  | ext _ htrans ih =>
    have ht := htrans.count_linear f
    simp only [GDetailedTrace.consumed_append, GDetailedTrace.produced_append,
      GDetailedTrace.consumed_singleton, GDetailedTrace.produced_singleton]
    omega

/-- Consumption is bounded by initial multiplicity plus production. -/
theorem GSteps.consumed_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s0 sf : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps registry s0 dt sf) (f : GFact Sig) :
    dt.consumed f ≤ Multiset.count f s0.linear + dt.produced f := by
  have := GSteps.linear_conservation f h; omega

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Over a protocol trace (from the empty initial linear state), a linear fact is
consumed no more often than it is produced. -/
theorem GRuleRegistry.consumed_le_produced {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} (h : registry.DetailedTraces dt) (f : GFact Sig) :
    dt.consumed f ≤ dt.produced f := by
  obtain ⟨sf, hsteps⟩ := h
  have := GSteps.consumed_le hsteps f
  simpa using this

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Two distinct consumers force consumption ≥ 2
-- ============================================================================

private theorem natGetD_le_sum : ∀ (l : List Nat) (j : Nat), l.getD j 0 ≤ l.sum := by
  intro l
  induction l with
  | nil => intro j; simp
  | cons a t ih =>
    intro j
    cases j with
    | zero => simp only [List.getD_cons_zero, List.sum_cons]; omega
    | succ j => simp only [List.getD_cons_succ, List.sum_cons]; have := ih j; omega

private theorem natGetD_add_le_sum : ∀ (l : List Nat) {i j : Nat}, i ≠ j →
    l.getD i 0 + l.getD j 0 ≤ l.sum := by
  intro l
  induction l with
  | nil => intro i j _; simp
  | cons a t ih =>
    intro i j hne
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | 0, j + 1 =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
      have := natGetD_le_sum t j; omega
    | i + 1, 0 =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
      have := natGetD_le_sum t i; omega
    | i + 1, j + 1 =>
      simp only [List.getD_cons_succ, List.sum_cons]
      have := ih (i := i) (j := j) (by omega); omega

/-- A positive total sum has a positive entry. -/
private theorem exists_pos {l : List Nat} (h : 1 ≤ l.sum) :
    ∃ i, ∃ _ : i < l.length, 1 ≤ l[i] := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.sum_cons] at h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      obtain ⟨i, hi, hpi⟩ := ih (by omega)
      exact ⟨i + 1, by simpa using hi, by simpa using hpi⟩
    · exact ⟨0, by simp, by simpa using! ha⟩

/-- A sum `≥ 2` of a list whose entries are each `≤ 1` has two distinct positive
entries (the converse of the forward bound: the support cannot fit in one slot). -/
private theorem exists_two_pos {l : List Nat}
    (hle : ∀ i, ∀ _ : i < l.length, l[i] ≤ 1) (h : 2 ≤ l.sum) :
    ∃ i j, ∃ (_ : i < l.length) (_ : j < l.length), i ≠ j ∧ 1 ≤ l[i] ∧ 1 ≤ l[j] := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.sum_cons] at h
    have ha : a ≤ 1 := hle 0 (by simp)
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      obtain ⟨i, j, hi, hj, hij, hpi, hpj⟩ :=
        ih (fun k hk => by simpa using! hle (k + 1) (by simpa using hk)) (by omega)
      exact ⟨i + 1, j + 1, by simpa using hi, by simpa using hj, by omega,
        by simpa using hpi, by simpa using hpj⟩
    · obtain ⟨j, hj, hpj⟩ := exists_pos (l := t) (by omega)
      exact ⟨0, j + 1, by simp, by simpa using hj, by omega, by simpa using! ha0,
        by simpa using hpj⟩

/-- One step consumes `f` no more often than the trace does. -/
theorem GDetailedTrace.linConsumes_le_consumed {dt : GDetailedTrace Sig} {f : GFact Sig}
    {i : Nat} (hi : i < dt.length) : dt[i].linConsumes f ≤ dt.consumed f := by
  have key := natGetD_le_sum (dt.map (·.linConsumes f)) i
  rw [List.getD_eq_getElem (dt.map (·.linConsumes f)) 0 (by simpa using hi),
    List.getElem_map] at key
  exact key

/-- Two distinct steps that each consume `f` force total consumption `≥ 2` — the
`NonInjectiveFactInstance` hypothesis: combined with `consumed_le_produced`, a
fact produced `≤ 1` time cannot have two consumers. -/
theorem GDetailedTrace.two_le_consumed {dt : GDetailedTrace Sig} {f : GFact Sig}
    {i j : Nat} (hi : i < dt.length) (hj : j < dt.length) (hne : i ≠ j)
    (hci : 1 ≤ dt[i].linConsumes f) (hcj : 1 ≤ dt[j].linConsumes f) :
    2 ≤ dt.consumed f := by
  have key := natGetD_add_le_sum (dt.map (·.linConsumes f)) (i := i) (j := j) hne
  have hmi : (dt.map (·.linConsumes f)).getD i 0 = dt[i].linConsumes f := by
    rw [List.getD_eq_getElem (dt.map (·.linConsumes f)) 0 (by simpa using hi), List.getElem_map]
  have hmj : (dt.map (·.linConsumes f)).getD j 0 = dt[j].linConsumes f := by
    rw [List.getD_eq_getElem (dt.map (·.linConsumes f)) 0 (by simpa using hj), List.getElem_map]
  rw [hmi, hmj] at key
  simp only [GDetailedTrace.consumed]; omega

private theorem map_sum_le_map_sum {α : Type _} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.map_cons, List.sum_cons]
    have h0 : f a ≤ g a := h a (by simp)
    have ht := map_sum_le_map_sum f g t (fun x hx => h x (by simp [hx]))
    omega

/-- **Lineage step.**  If every step produces `Lₘ` no more often than it consumes
`Lₚᵣₑᵥ`, then so do the totals — the inequality that propagates uniqueness up a
linear-fact chain (`produced Lₘ ≤ consumed Lₚᵣₑᵥ`). -/
theorem GDetailedTrace.produced_le_consumed_of_cover {dt : GDetailedTrace Sig}
    {Lm Lprev : GFact Sig}
    (h : ∀ ra ∈ dt, ra.linProduces Lm ≤ ra.linConsumes Lprev) :
    dt.produced Lm ≤ dt.consumed Lprev :=
  map_sum_le_map_sum _ _ dt h

/-- Dual: a total production `≥ 2` of a fact each step produces `≤ 1` of comes
from two *distinct* producing steps. -/
theorem GDetailedTrace.exists_two_producers {dt : GDetailedTrace Sig} {f : GFact Sig}
    (hle : ∀ k, ∀ _ : k < dt.length, dt[k].linProduces f ≤ 1) (h : 2 ≤ dt.produced f) :
    ∃ i j, ∃ (_ : i < dt.length) (_ : j < dt.length),
      i ≠ j ∧ 1 ≤ dt[i].linProduces f ∧ 1 ≤ dt[j].linProduces f := by
  have hle' : ∀ i, ∀ _ : i < (dt.map (·.linProduces f)).length,
      (dt.map (·.linProduces f))[i] ≤ 1 := by
    intro i hi; rw [List.getElem_map]; exact hle i (by simpa using hi)
  obtain ⟨i, j, hi, hj, hij, hpi, hpj⟩ :=
    exists_two_pos hle' (by simpa [GDetailedTrace.produced] using h)
  rw [List.getElem_map] at hpi hpj
  exact ⟨i, j, by simpa using hi, by simpa using hj, hij, hpi, hpj⟩

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Linear-fact collision** (general `NonInjectiveFactInstance`).  A *uniquely
produced* linear fact (`produced ≤ 1`) consumed by two steps forces them equal —
independent of *how* uniqueness was established (`Fr` directly, or via a lineage
chain).  `2 ≤ consumed ≤ produced ≤ 1` is the contradiction. -/
theorem GRuleRegistry.linearCollision {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {L : GFact Sig} (huniq : dt.produced L ≤ 1)
    {i j : Nat} (hi : i < dt.length) (hj : j < dt.length)
    (hci : L ∈ filterLinear dt[i].premise) (hcj : L ∈ filterLinear dt[j].premise) :
    i = j := by
  by_contra hne
  have hc2 := dt.two_le_consumed hi hj hne
    (Multiset.count_pos.mpr hci) (Multiset.count_pos.mpr hcj)
  have := registry.consumed_le_produced htr L
  omega

end Tamalean.Engine
