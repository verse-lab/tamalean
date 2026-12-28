module

public import Tamalean.Metatheory.NonRedundant.Redundancy
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Normalized.TraceReplay

/-!
# Trace surgery: the lemmas redundancy eliminations are proved with

A redundancy elimination (`RedundancyStep.eliminate`) rewrites a valid trace: it drops attacker
steps, inserts others, or replaces one step by several.  Its author proves that the result is
still a valid trace, that it keeps the labels a bridgeable formula reads (`kuFreeLabels`), and
that it keeps the earlier criteria.  This file supplies the generic part of those proofs, so that
an author reasons about one step at a time.

* **States ordered by what they offer** (`GState.Le`: at least the linear facts, at least the
  persistent ones).  Transitions are monotone in it (`GTransition.mono`, `GSteps.mono`).
* **Rewriting a trace step by step** (`GDetailedTrace.rewrite f`): every step is replaced by a
  block of steps that may depend on the steps before it.  If every block simulates its step for
  some relation between the states of the two runs, the rewritten trace is a run
  (`GSteps.rewrite`); for `GState.Le` this is `GSteps.rewrite_le`.
* **Removal**: a step whose conclusions are persistent facts the state already has may be dropped
  (`GTransition.le_of_concluded`, `GSteps.drop`, `GSteps.filter`); a step that concludes nothing
  always may (`GRuleRegistry.DetailedTraces.filter`).
* **Insertion and replacement**: a block without linear premises only adds facts
  (`GSteps.le_of_noLinearPremises`), so it may be inserted before a step (`GSteps.insert`), and it
  may replace a step whose conclusions are persistent facts it concludes
  (`GTransition.le_of_replacement`).  `GTransition.of_available` fires a step without linear
  premises whose persistent premises are present.
* **Labels**: `kuFreeLabels` of a concatenation, of a rewriting (`kuFreeLabels_rewrite`), and of a
  removal of steps that log only `KU` actions (`kuFreeLabels_filter`).
* **Fresh-name uniqueness reads only `kuFreeLabels`** (`freshUnique_iff_kuFreeLabels`), so an
  elimination that keeps them keeps it (`GRuleRegistry.ValidTrace.of_kuFreeLabels`).
* **Criterion shapes and what each pass keeps** (`StepLocal`, `PairwiseOrdered`, `ConclusionOnly`):
  a removal keeps every step-local and every pairwise criterion (`StepLocal.sublist`,
  `PairwiseOrdered.sublist`, with `rewrite_sublist`); a rewriting that emits only its input steps
  and steps of a declared kind keeps every step-local criterion that holds on that kind
  (`StepLocal.rewrite`), and every pairwise criterion whose relation holds of that kind with
  every step (`PairwiseOrdered.rewrite`); a map that keeps conclusions and labels keeps every
  criterion that reads only them (`ConclusionOnly.map`).

Every lemma is stated for arbitrary registries, relations and blocks, so that criteria beyond the
first packages (pairing, fresh names, the merges) can reuse them.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## States ordered by what they offer -/

/-- `t` offers at least what `s` offers: at least its linear facts, with their multiplicities,
and at least its persistent facts. -/
def GState.Le (s t : GState Sig) : Prop :=
  s.linear ≤ t.linear ∧ s.persistent ⊆ t.persistent

namespace GState

theorem Le.refl (s : GState Sig) : s.Le s :=
  ⟨le_rfl, fun _ h => h⟩

theorem Le.trans {s t u : GState Sig} (h₁ : s.Le t) (h₂ : t.Le u) : s.Le u := by
  obtain ⟨hl₁, hp₁⟩ := h₁
  obtain ⟨hl₂, hp₂⟩ := h₂
  exact ⟨le_trans hl₁ hl₂, fun _ h => hp₂ (hp₁ h)⟩

end GState

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **Monotonicity**: a step that fires in `s` fires in every state offering more, and leads to a
state offering more than the one it leads to from `s`. -/
theorem GTransition.mono {s s' t : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hle : s.Le t) :
    ∃ t', GTransition registry t st t' ∧ s'.Le t' := by
  cases h with
  | mk _ frame hmem htheory hside hpers =>
    obtain ⟨hl, hp⟩ := hle
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    refine ⟨⟨frame.linear + u + filterLinear st.conclusion,
      t.persistent ∪ filterPersistent st.conclusion⟩, ?_, ?_⟩
    · refine GTransition.mk' st ⟨frame.linear + u, t.persistent⟩ hmem htheory hside
        (fun _ hf => hp (hpers hf)) ?_ rfl
      cases t
      simp only at hu ⊢
      rw [hu, Multiset.add_assoc, Multiset.add_comm (filterLinear _) u, ← Multiset.add_assoc]
    · refine ⟨Multiset.le_iff_exists_add.2 ⟨u, ?_⟩, fun f hf => ?_⟩
      · simp only
        rw [Multiset.add_assoc, Multiset.add_comm u, ← Multiset.add_assoc]
      · simp only [Finset.mem_union] at hf ⊢
        exact hf.imp_left fun h => hp h

/-- **Monotonicity of runs.** -/
theorem GSteps.mono {s s' t : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s dt s') (hle : s.Le t) :
    ∃ t', GSteps registry t dt t' ∧ s'.Le t' := by
  induction h with
  | refl => exact ⟨t, .refl t, hle⟩
  | ext _ hlast ih =>
      obtain ⟨t₁, g₁, le₁⟩ := ih
      obtain ⟨t₂, g₂, le₂⟩ := hlast.mono le₁
      exact ⟨t₂, .ext g₁ g₂, le₂⟩

/-- A single transition is a run. -/
theorem GSteps.single {s s' : GState Sig} {st : GStep Sig} (h : GTransition registry s st s') :
    GSteps registry s [st] s' := by
  simpa using GSteps.ext (.refl s) h

/-- **Runs compose.** -/
theorem GSteps.append {s₁ s₂ s₃ : GState Sig} {dt₁ dt₂ : GDetailedTrace Sig}
    (h₁ : GSteps registry s₁ dt₁ s₂) (h₂ : GSteps registry s₂ dt₂ s₃) :
    GSteps registry s₁ (dt₁ ++ dt₂) s₃ := by
  induction h₂ with
  | refl => simpa using h₁
  | ext _ hlast ih => rw [← List.append_assoc]; exact .ext ih hlast

/-- A transition keeps every persistent fact. -/
theorem GTransition.persistent_subset {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') : s.persistent ⊆ s'.persistent := by
  cases h
  exact fun _ hf => Finset.mem_union_left _ hf

/-- A persistent premise of a step is in the persistent part of the state it fires from. -/
theorem GTransition.persistent_premise {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.premise)
    (hp : f.isPersistent = true) : f ∈ s.persistent := by
  cases h with
  | mk _ frame _ _ _ hpers => exact hpers (by simp [filterPersistent, hf, hp])

/-- A transition adds the persistent facts its step concludes. -/
theorem GTransition.concluded_mem {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.conclusion)
    (hp : f.isPersistent = true) : f ∈ s'.persistent := by
  cases h
  exact Finset.mem_union_right _ (by simp [filterPersistent, hf, hp])

/-- A run keeps every persistent fact. -/
theorem GSteps.persistent_subset {s s' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s dt s') : s.persistent ⊆ s'.persistent := by
  induction h with
  | refl => exact fun _ hf => hf
  | ext _ hlast ih => exact fun _ hf => hlast.persistent_subset (ih hf)

/-- A run ends with every persistent fact one of its steps concludes. -/
theorem GSteps.concluded_mem {s s' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s dt s') {st : GStep Sig} (hst : st ∈ dt) {f : GFact Sig}
    (hf : f ∈ st.conclusion) (hp : f.isPersistent = true) : f ∈ s'.persistent := by
  induction h with
  | refl => simp at hst
  | ext _ hlast ih =>
      simp only [List.mem_append, List.mem_singleton] at hst
      rcases hst with hst | rfl
      · exact hlast.persistent_subset (ih hst)
      · exact hlast.concluded_mem hf hp

end Runs

/-! ## Rewriting a trace step by step -/

/-- `rewrite f` from the steps `pre` already passed: every step `st` becomes the block
`f pre st`. -/
def GDetailedTrace.rewriteFrom (f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig) :
    GDetailedTrace Sig → GDetailedTrace Sig → GDetailedTrace Sig
  | _, [] => []
  | pre, st :: rest => f pre st ++ rewriteFrom f (pre ++ [st]) rest

/-- **Rewrite a trace step by step**: every step `st` is replaced by the block `f pre st`, where
`pre` are the steps before it in the original trace.  A removal returns `[]` or `[st]`, an
insertion `ins ++ [st]`, a replacement any block. -/
def GDetailedTrace.rewrite (f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig)
    (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  rewriteFrom f [] dt

namespace GDetailedTrace

variable {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}

theorem rewriteFrom_append_singleton (pre dt : GDetailedTrace Sig) (st : GStep Sig) :
    rewriteFrom f pre (dt ++ [st]) = rewriteFrom f pre dt ++ f (pre ++ dt) st := by
  induction dt generalizing pre with
  | nil => simp [rewriteFrom]
  | cons a dt ih => simp [rewriteFrom, ih, List.append_assoc]

@[simp] theorem rewrite_nil : GDetailedTrace.rewrite f [] = [] := rfl

theorem rewrite_append_singleton (dt : GDetailedTrace Sig) (st : GStep Sig) :
    GDetailedTrace.rewrite f (dt ++ [st]) = dt.rewrite f ++ f dt st := by
  unfold rewrite
  rw [rewriteFrom_append_singleton, List.nil_append]

/-- Every step of a rewriting comes from the block of some step. -/
theorem mem_rewrite {dt : GDetailedTrace Sig} {st' : GStep Sig} (h : st' ∈ dt.rewrite f) :
    ∃ pre st, pre ++ [st] <+: dt ∧ st' ∈ f pre st := by
  induction dt using List.reverseRecOn with
  | nil => simp at h
  | append_singleton dt st ih =>
      rw [rewrite_append_singleton, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨pre, st₀, hp, hm⟩ := ih h
        exact ⟨pre, st₀, hp.trans (List.prefix_append _ _), hm⟩
      · exact ⟨dt, st, List.prefix_refl _, h⟩

/-- A rewriting whose blocks keep or drop their step is a sublist. -/
theorem rewrite_sublist {dt : GDetailedTrace Sig}
    (h : ∀ pre st, pre ++ [st] <+: dt → f pre st = [] ∨ f pre st = [st]) :
    List.Sublist (dt.rewrite f) dt := by
  induction dt using List.reverseRecOn with
  | nil => simp
  | append_singleton dt st ih =>
      rw [rewrite_append_singleton]
      have ih' := ih fun pre st' hp => h pre st' (hp.trans (List.prefix_append _ _))
      rcases h dt st (List.prefix_refl _) with he | he <;> rw [he]
      · simpa using ih'.trans (List.sublist_append_left dt [st])
      · exact ih'.append (List.Sublist.refl _)

/-- Keeping the steps `keep` accepts, whatever the steps before them, is `List.filter`. -/
theorem rewrite_filter (keep : GStep Sig → Bool) (dt : GDetailedTrace Sig) :
    dt.rewrite (fun _ st => if keep st then [st] else []) = dt.filter keep := by
  induction dt using List.reverseRecOn with
  | nil => rfl
  | append_singleton dt st ih =>
      rw [rewrite_append_singleton, ih, List.filter_append]
      by_cases hk : keep st = true <;> simp [hk]

end GDetailedTrace

section Simulation

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}

/-- **The simulation lemma**: if the block of every step runs from any state related to the one
the step starts from, to a state related to the one it leads to, the rewritten trace runs, to a
state related to where the original run ends.  The relation is the author's choice: `GState.Le`
for passes that never lose a fact (`GSteps.rewrite_le`), a finer one for passes that drop facts
no later step reads. -/
theorem GSteps.rewrite (Rel : GState Sig → GState Sig → Prop) {s₀ t₀ s : GState Sig}
    {dt : GDetailedTrace Sig}
    (hsim : ∀ pre st s s' t, pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → Rel s t → ∃ t', GSteps registry t (f pre st) t' ∧ Rel s' t')
    (h : GSteps registry s₀ dt s) (h₀ : Rel s₀ t₀) :
    ∃ t, GSteps registry t₀ (dt.rewrite f) t ∧ Rel s t := by
  revert hsim
  induction h with
  | refl => exact fun _ => ⟨t₀, .refl t₀, h₀⟩
  | @ext _ _ dt ra hpre hlast ih =>
      intro hsim
      obtain ⟨t₁, g₁, r₁⟩ :=
        ih fun pre st s s' t hp => hsim pre st s s' t (hp.trans (List.prefix_append _ _))
      obtain ⟨t₂, g₂, r₂⟩ := hsim dt ra _ _ _ (List.prefix_refl _) hpre hlast r₁
      exact ⟨t₂, by rw [GDetailedTrace.rewrite_append_singleton]; exact g₁.append g₂, r₂⟩

/-- The simulation lemma for `GState.Le`: every block runs from any state offering at least what
its step starts from, to a state offering at least what the step leads to. -/
theorem GSteps.rewrite_le {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (hsim : ∀ pre st s s' t, pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → s.Le t → ∃ t', GSteps registry t (f pre st) t' ∧ s'.Le t')
    (h : GSteps registry s₀ dt s) :
    ∃ t, GSteps registry s₀ (dt.rewrite f) t ∧ s.Le t :=
  GSteps.rewrite GState.Le hsim h (GState.Le.refl _)

end Simulation
end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Simulation
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}

/-- The simulation lemma for the traces of a registry. -/
theorem GRuleRegistry.DetailedTraces.rewrite {dt : GDetailedTrace Sig}
    (hsim : ∀ pre st s s' t, pre ++ [st] <+: dt → GSteps registry initialState pre s →
      GTransition registry s st s' → s.Le t → ∃ t', GSteps registry t (f pre st) t' ∧ s'.Le t')
    (h : registry.DetailedTraces dt) : registry.DetailedTraces (dt.rewrite f) :=
  let ⟨_, hs⟩ := h
  let ⟨t, ht, _⟩ := hs.rewrite_le hsim
  ⟨t, ht⟩

end Simulation
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Removal -/

section Removal

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A step whose conclusions are all persistent facts the state already has leads to a state
offering no more than the one it starts from: it may be dropped. -/
theorem GTransition.le_of_concluded {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s')
    (hc : ∀ f ∈ st.conclusion, f.isPersistent = true ∧ f ∈ s.persistent) : s'.Le s := by
  cases h with
  | mk _ frame hmem htheory hside hpers =>
    have hlin : filterLinear st.conclusion = 0 :=
      Multiset.filter_eq_nil.mpr fun f hf => by simp [(hc f hf).1]
    refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise, by simp [hlin]⟩,
      fun f hf => ?_⟩
    simp only [Finset.mem_union] at hf
    rcases hf with hf | hf
    · exact hf
    · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
      exact (hc f hf.1).2

/-- **Removal**: drop the steps `keep` rejects, where `keep` may read the steps before (to drop a
later duplicate, say).  A dropped step must conclude only persistent facts that the state already
has where it fires.  The trace without it runs, to a state offering at least as much. -/
theorem GSteps.drop {keep : GDetailedTrace Sig → GStep Sig → Bool} {s₀ s : GState Sig}
    {dt : GDetailedTrace Sig}
    (hdrop : ∀ pre st s s', pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → keep pre st = false →
      ∀ f ∈ st.conclusion, f.isPersistent = true ∧ f ∈ s.persistent)
    (h : GSteps registry s₀ dt s) :
    ∃ t, GSteps registry s₀ (dt.rewrite fun pre st => if keep pre st then [st] else []) t ∧
      s.Le t := by
  refine h.rewrite_le fun pre st s s' t hp hpre hst hle => ?_
  by_cases hk : keep pre st = true
  · obtain ⟨t', ht', hle'⟩ := hst.mono hle
    exact ⟨t', by simpa [hk] using GSteps.single ht', hle'⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    exact ⟨t, .refl t, (hst.le_of_concluded
      (hdrop pre st s s' hp hpre hst (by simpa using hk))).trans hle⟩

/-- **Removal by a filter**: drop the steps `keep` rejects, each concluding only persistent facts
the state already has where it fires. -/
theorem GSteps.filter {keep : GStep Sig → Bool} {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (hdrop : ∀ pre st s s', pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → keep st = false →
      ∀ f ∈ st.conclusion, f.isPersistent = true ∧ f ∈ s.persistent)
    (h : GSteps registry s₀ dt s) :
    ∃ t, GSteps registry s₀ (dt.filter keep) t ∧ s.Le t := by
  have := GSteps.drop (keep := fun _ st => keep st) hdrop h
  rwa [GDetailedTrace.rewrite_filter] at this

end Removal
end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Removal
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **Removal of steps that conclude nothing** keeps a trace a trace
of the registry. -/
theorem GRuleRegistry.DetailedTraces.filter {keep : GStep Sig → Bool} {dt : GDetailedTrace Sig}
    (hdrop : ∀ st ∈ dt, keep st = false → ∀ f, f ∉ st.conclusion)
    (h : registry.DetailedTraces dt) : registry.DetailedTraces (dt.filter keep) :=
  let ⟨_, hs⟩ := h
  let ⟨t, ht, _⟩ := hs.filter fun _ st _ _ hp _ _ hk f hf =>
    absurd hf (hdrop st (hp.subset (by simp)) hk f)
  ⟨t, ht⟩

end Removal
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Insertion and replacement -/

section Insertion

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- A step without linear premises only adds facts. -/
theorem GTransition.le_self_of_noLinearPremise {t t' : GState Sig} {st : GStep Sig}
    (h : GTransition registry t st t') (hl : filterLinear st.premise = 0) : t.Le t' := by
  cases h with
  | mk _ frame _ _ _ _ =>
    refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.conclusion, ?_⟩,
      fun _ hf => Finset.mem_union_left _ hf⟩
    simp [hl]

/-- A run of steps without linear premises only adds facts. -/
theorem GSteps.le_of_noLinearPremises {t t' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry t dt t') (hl : ∀ st ∈ dt, filterLinear st.premise = 0) : t.Le t' := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih =>
      exact (ih fun st hst => hl st (by simp [hst])).trans
        (hlast.le_self_of_noLinearPremise (hl _ (by simp)))

/-- **A step fires where its premises are**: a registered step, in the registry's theory, whose
side conditions hold, without linear premises and whose persistent premises the state has. -/
theorem GTransition.of_available {t : GState Sig} {st : GStep Sig}
    (hmem : st.lawfulRule ∈ registry.rules) (htheory : st.theory = registry.theory)
    (hside : st.sideConditionsHold) (hl : filterLinear st.premise = 0)
    (hpers : filterPersistent st.premise ⊆ t.persistent) :
    ∃ t', GTransition registry t st t' ∧ t.Le t' :=
  ⟨_, GTransition.mk' st t hmem htheory hside hpers (by cases t; simp [hl]) rfl,
    ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.conclusion, rfl⟩,
      fun _ hf => Finset.mem_union_left _ hf⟩⟩

/-- **Insertion**: a block without linear premises may be inserted before each step, when it runs
from any state offering at least what the step starts from. -/
theorem GSteps.insert {ins : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}
    {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (hins : ∀ pre st s s' t, pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → s.Le t →
      (∃ t₁, GSteps registry t (ins pre st) t₁) ∧ ∀ st' ∈ ins pre st, filterLinear st'.premise = 0)
    (h : GSteps registry s₀ dt s) :
    ∃ t, GSteps registry s₀ (dt.rewrite fun pre st => ins pre st ++ [st]) t ∧ s.Le t := by
  refine h.rewrite_le fun pre st s s' t hp hpre hst hle => ?_
  obtain ⟨⟨t₁, g₁⟩, hl⟩ := hins pre st s s' t hp hpre hst hle
  obtain ⟨t', g', hle'⟩ := hst.mono (hle.trans (g₁.le_of_noLinearPremises hl))
  exact ⟨t', g₁.append (GSteps.single g'), hle'⟩

/-- **Replacement**: a block without linear premises, run from a state offering at least what `st`
starts from, simulates `st` when it ends with every conclusion of `st`, all of them persistent. -/
theorem GTransition.le_of_replacement {s s' t t' : GState Sig} {st : GStep Sig}
    {block : GDetailedTrace Sig} (h : GTransition registry s st s') (hle : s.Le t)
    (hblock : GSteps registry t block t') (hl : ∀ st' ∈ block, filterLinear st'.premise = 0)
    (hc : ∀ f ∈ st.conclusion, f.isPersistent = true ∧ f ∈ t'.persistent) : s'.Le t' := by
  have hle' := hle.trans (hblock.le_of_noLinearPremises hl)
  cases h with
  | mk _ frame _ _ _ _ =>
    have hlin : filterLinear st.conclusion = 0 :=
      Multiset.filter_eq_nil.mpr fun f hf => by simp [(hc f hf).1]
    obtain ⟨hl', hp⟩ := hle'
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl'
    refine ⟨Multiset.le_iff_exists_add.2 ⟨filterLinear st.premise + u, ?_⟩, fun f hf => ?_⟩
    · rw [hu, hlin, Multiset.add_zero, Multiset.add_assoc]
    · simp only [Finset.mem_union] at hf
      rcases hf with hf | hf
      · exact hp hf
      · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        exact (hc f hf.1).2

end Insertion

/-! ## Labels -/

namespace GDetailedTrace

@[simp] theorem kuFreeLabels_nil : GDetailedTrace.kuFreeLabels ([] : GDetailedTrace Sig) = [] :=
  rfl

theorem kuFreeLabels_append (dt₁ dt₂ : GDetailedTrace Sig) :
    GDetailedTrace.kuFreeLabels (dt₁ ++ dt₂) = dt₁.kuFreeLabels ++ dt₂.kuFreeLabels := by
  simp [kuFreeLabels, List.filter_append]

/-- A step that logs only `KU` actions is silent: it adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_singleton_eq_nil {st : GStep Sig} (h : ∀ a ∈ st.label, a.isKU = true) :
    GDetailedTrace.kuFreeLabels [st] = [] := by
  have : (st.label.filter fun a => a.isKU = false) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha => by simp [h a ha]
  simp [kuFreeLabels, this]

/-- Steps that log only `KU` actions add nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_eq_nil_of_ku {dt : GDetailedTrace Sig}
    (h : ∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) : dt.kuFreeLabels = [] := by
  induction dt with
  | nil => rfl
  | cons st dt ih =>
      rw [show st :: dt = [st] ++ dt from rfl, kuFreeLabels_append,
        kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
        ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]

/-- A rewriting keeps `kuFreeLabels` when every block has the labels of its step. -/
theorem kuFreeLabels_rewrite {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}
    {dt : GDetailedTrace Sig}
    (h : ∀ pre st, pre ++ [st] <+: dt →
      (f pre st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st]) :
    (dt.rewrite f).kuFreeLabels = dt.kuFreeLabels := by
  induction dt using List.reverseRecOn with
  | nil => rfl
  | append_singleton dt st ih =>
      rw [rewrite_append_singleton, kuFreeLabels_append, kuFreeLabels_append,
        ih fun pre st' hp => h pre st' (hp.trans (List.prefix_append _ _)),
        h dt st (List.prefix_refl _)]

/-- Dropping steps that log only `KU` actions keeps `kuFreeLabels`. -/
theorem kuFreeLabels_filter {keep : GStep Sig → Bool} {dt : GDetailedTrace Sig}
    (h : ∀ st ∈ dt, keep st = false → ∀ a ∈ st.label, a.isKU = true) :
    GDetailedTrace.kuFreeLabels (dt.filter keep) = dt.kuFreeLabels := by
  rw [← rewrite_filter]
  refine kuFreeLabels_rewrite fun pre st hp => ?_
  by_cases hk : keep st = true
  · simp [hk]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, kuFreeLabels_nil]
    exact (kuFreeLabels_singleton_eq_nil
      (h st (hp.subset (by simp)) (by simpa using hk))).symm

/-! ## Fresh-name uniqueness reads only `kuFreeLabels` -/

/-- **Fresh-name uniqueness reads only `kuFreeLabels`**: a trace is fresh-unique exactly when no
two entries of its `kuFreeLabels` log the same built-in `Fresh t`.  The built-in `Fresh` is not a
`KU` action, so dropping `KU` actions and silent steps loses none. -/
theorem freshUnique_iff_kuFreeLabels (dt : GDetailedTrace Sig) :
    dt.FreshUnique ↔ dt.kuFreeLabels.Pairwise fun l r =>
      ∀ t : Sig.GTerm, GAction.Fresh t ∈ l → GAction.Fresh t ∈ r → False := by
  have key : ∀ (st : GStep Sig) (t : Sig.GTerm),
      GAction.Fresh t ∈ st.label ↔ GAction.Fresh t ∈ st.label.filter fun a => a.isKU = false :=
    fun _ _ => ⟨fun h => Multiset.mem_filter.mpr ⟨h, rfl⟩, fun h => (Multiset.mem_filter.mp h).1⟩
  have hmap : dt.toTrace.FreshUnique ↔
      GTrace.FreshUnique (dt.map fun st => st.label.filter fun a => a.isKU = false) := by
    simp only [GTrace.FreshUnique, toTrace, List.pairwise_map]
    exact List.pairwise_iff_forall_sublist.trans (by
      simp only [key]
      exact List.pairwise_iff_forall_sublist.symm)
  rw [freshUnique_iff_toTrace, hmap]
  constructor
  · exact fun h => List.Pairwise.filter _ h
  · exact fun h => GTrace.pairwise_fresh_of_filterEmpty h

/-- An elimination that keeps `kuFreeLabels` keeps fresh-name uniqueness. -/
theorem freshUnique_of_kuFreeLabels {dt dt' : GDetailedTrace Sig}
    (h : dt'.kuFreeLabels = dt.kuFreeLabels) (hfu : dt.FreshUnique) : dt'.FreshUnique := by
  rw [freshUnique_iff_kuFreeLabels, h]
  exact (freshUnique_iff_kuFreeLabels dt).mp hfu

end GDetailedTrace

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Validity from the run alone**: a run of the registry with the `kuFreeLabels` of a valid
trace is valid.  So an elimination's `valid` obligation is its run, once `labels` is proved. -/
theorem GRuleRegistry.ValidTrace.of_kuFreeLabels {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {dt dt' : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (htr : registry.DetailedTraces dt')
    (h : dt'.kuFreeLabels = dt.kuFreeLabels) : registry.ValidTrace dt' :=
  ⟨htr, GDetailedTrace.freshUnique_of_kuFreeLabels h hv.2⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Criterion shapes, and what each pass keeps -/

/-- **A criterion on single steps**: every step is good.  Tamarin's `illegalCoerce` (N2) and its
forbidden-`KD` condition are of this shape. -/
def StepLocal (Good : GStep Sig → Prop) (dt : GDetailedTrace Sig) : Prop :=
  ∀ st ∈ dt, Good st

/-- **A criterion on pairs of steps, in trace order**: every step is related to every later one.
Tamarin's merges (N5) and its ordering of deconstruction before construction (N6) are of this
shape. -/
def PairwiseOrdered (Rel : GStep Sig → GStep Sig → Prop) (dt : GDetailedTrace Sig) : Prop :=
  dt.Pairwise Rel

/-- **A criterion that reads only the steps' conclusions and labels**, in order. -/
def ConclusionOnly (C : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt dt' : GDetailedTrace Sig,
    dt.map (fun st => (st.conclusion, st.label)) = dt'.map (fun st => (st.conclusion, st.label)) →
      C dt → C dt'

variable {Good : GStep Sig → Prop} {dt dt' : GDetailedTrace Sig}

/-- A removal keeps every step-local criterion. -/
theorem StepLocal.sublist (h : StepLocal Good dt) (hs : List.Sublist dt' dt) : StepLocal Good dt' :=
  fun st hst => h st (hs.subset hst)

/-- A removal keeps every pairwise criterion. -/
theorem PairwiseOrdered.sublist {Rel : GStep Sig → GStep Sig → Prop} (h : PairwiseOrdered Rel dt)
    (hs : List.Sublist dt' dt) : PairwiseOrdered Rel dt' :=
  List.Pairwise.sublist hs h

/-- A filter establishes that every step passes it. -/
theorem StepLocal.filter (keep : GStep Sig → Bool) (dt : GDetailedTrace Sig) :
    StepLocal (fun st => keep st = true) (dt.filter keep) :=
  fun _ hst => (List.mem_filter.mp hst).2

/-- **Local rewriting keeps a step-local criterion** that holds on every step the rewriting emits
besides its input steps. -/
theorem StepLocal.rewrite {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}
    (h : StepLocal Good dt) (hnew : ∀ pre st, pre ++ [st] <+: dt → ∀ st' ∈ f pre st,
      st' = st ∨ Good st') : StepLocal Good (dt.rewrite f) := by
  intro st' hst'
  obtain ⟨pre, st, hp, hm⟩ := GDetailedTrace.mem_rewrite hst'
  rcases hnew pre st hp st' hm with rfl | hg
  · exact h _ (hp.subset (by simp))
  · exact hg

/-- **Local rewriting keeps a criterion on ordered pairs** when every block is its step alone, or
consists of steps the relation holds of with every step, on either side: an insertion of such
steps anywhere in the trace. -/
theorem PairwiseOrdered.rewrite {Rel : GStep Sig → GStep Sig → Prop}
    {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig} (h : PairwiseOrdered Rel dt)
    (hnew : ∀ pre st, pre ++ [st] <+: dt → f pre st = [st] ∨
      ∀ x ∈ f pre st, ∀ y, Rel x y ∧ Rel y x) : PairwiseOrdered Rel (dt.rewrite f) := by
  induction dt using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton dt st ih =>
      rw [GDetailedTrace.rewrite_append_singleton]
      unfold PairwiseOrdered at h ih ⊢
      rw [List.pairwise_append] at h ⊢
      refine ⟨ih h.1 fun pre st' hp => hnew pre st' (hp.trans (List.prefix_append _ _)), ?_,
        fun a ha b hb => ?_⟩
      · rcases hnew dt st (List.prefix_refl _) with heq | hn
        · rw [heq]
          exact List.pairwise_singleton _ _
        · exact List.pairwise_of_forall_mem_list fun a ha b _ => (hn a ha b).1
      · obtain ⟨pre, st₀, hp, hm⟩ := GDetailedTrace.mem_rewrite ha
        rcases hnew pre st₀ (hp.trans (List.prefix_append _ _)) with heq | hn
        · rw [heq, List.mem_singleton] at hm
          subst hm
          rcases hnew dt st (List.prefix_refl _) with heq' | hn'
          · rw [heq'] at hb
            exact h.2.2 a (hp.subset (by simp)) b hb
          · exact (hn' b hb a).2
        · exact (hn a hm b).1

/-- **A map that keeps conclusions and labels keeps every criterion that reads only them.** -/
theorem ConclusionOnly.map {C : GDetailedTrace Sig → Prop} (hC : ConclusionOnly C)
    {g : GStep Sig → GStep Sig}
    (hg : ∀ st ∈ dt, (g st).conclusion = st.conclusion ∧ (g st).label = st.label) (h : C dt) :
    C (dt.map g) := by
  refine hC dt _ ?_ h
  simp only [List.map_map]
  exact List.map_congr_left fun st hst => by simp [Function.comp, hg st hst]

end Tamalean.Metatheory
