module

public import Tamalean.Metatheory.NonRedundant.KUBefore
public import Tamalean.Metatheory.Theory.GroupAtoms

/-!
# The product split, as a condition on a trace

A step that logs `KU t`, for `t` headed by the operation or the inverse of a group, comes after
steps that log `KU u` for each atom `u` the split reads off `t` (`SymbolGroup.splitAtoms`): the
condition Tamarin's `insertAction` reads of a `KU` action of a product or an inverse.  It reads
only the steps' labels, in order, a prefix keeps it, and it is decidable on a concrete trace.  Its
redundancy elimination is in `RedundancyProductSplit.lean`, and the checker's eager split of a
product's `KU` reads it (`Refutation.Checker.ProductSplitSound`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GroupSplit

/-- **What a step that logs `KU` of a term headed by the group `G` needs**: the atoms the split
reads off the term. -/
@[expose] def need (G : SymbolGroup Sig.toGTermSignature) (st : GStep Sig) (e : Sig.GTerm) : Prop :=
  ∃ t, GAction.KU t ∈ st.label ∧ e ∈ G.splitAtoms t

/-- **The product split, for the groups `groups`**: every step that logs `KU` of a term headed by
one of them comes after steps that log the `KU` of each atom the split reads off the term. -/
@[expose] def criterion (groups : List (SymbolGroup Sig.toGTermSignature))
    (dt : GDetailedTrace Sig) : Prop :=
  ∀ G ∈ groups, KUBefore (need G) dt

/-- Without groups the criterion holds of every trace. -/
theorem criterion_nil (dt : GDetailedTrace Sig) : criterion [] dt :=
  fun _ h => absurd h List.not_mem_nil

/-- The atoms a step that logs `a` needs: those of the split, for the `KU` of a term. -/
@[expose] def actionAtoms (G : SymbolGroup Sig.toGTermSignature) : GAction Sig → List Sig.GTerm
  | .KU t => G.splitAtoms t
  | _ => []

/-- **One group's half of the criterion, in a form decided by evaluation**: at every position,
each atom the split reads off a term whose `KU` the step logs is logged by one of the steps
before it. -/
theorem kuBefore_iff_take {G : SymbolGroup Sig.toGTermSignature} {dt : GDetailedTrace Sig} :
    KUBefore (need G) dt ↔ ∀ (j : Nat) (hj : j < dt.length), ∀ a ∈ (dt[j]'hj).label,
      ∀ e ∈ actionAtoms G a, ∃ b ∈ dt.take j, GAction.KU e ∈ b.label := by
  rw [KUBefore.iff_index]
  constructor
  · intro h j hj a ha e he
    cases a with
    | KU t =>
        obtain ⟨k, hk, hkj, hlab⟩ := h j hj e ⟨t, ha, he⟩
        refine ⟨dt[k], List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩, hlab⟩
        · rw [List.length_take]; omega
        · rw [List.getElem_take]
    | Fresh _ => cases he
    | K _ => cases he
    | ProtoAction _ _ => cases he
  · intro h j hj e ⟨t, ht, he⟩
    obtain ⟨b, hb, hlab'⟩ := h j hj (.KU t) ht e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
    have hkj : k < j := by simp at hk; omega
    exact ⟨k, by omega, hkj, by rwa [List.getElem_take] at hlab'⟩

instance (G : SymbolGroup Sig.toGTermSignature) (dt : GDetailedTrace Sig) :
    Decidable (KUBefore (need G) dt) :=
  decidable_of_iff _ kuBefore_iff_take.symm

instance (groups : List (SymbolGroup Sig.toGTermSignature)) (dt : GDetailedTrace Sig) :
    Decidable (criterion groups dt) := by
  unfold criterion
  infer_instance

/-- **A prefix keeps the criterion**: what a step needs is logged before it. -/
theorem criterion_take {groups : List (SymbolGroup Sig.toGTermSignature)}
    {dt : GDetailedTrace Sig} (h : criterion groups dt) (n : Nat) :
    criterion groups (dt.take n) := by
  intro G hG
  rw [← List.take_append_drop n dt] at h
  exact (h G hG).of_append_left

/-- **The criterion reads only the labels**, in order. -/
theorem kuBefore_of_labels {G : SymbolGroup Sig.toGTermSignature} {dt dt' : GDetailedTrace Sig}
    (hl : dt'.map GStep.label = dt.map GStep.label) (h : KUBefore (need G) dt) :
    KUBefore (need G) dt' := by
  have hlen : dt'.length = dt.length := by simpa using congrArg List.length hl
  have hlab : ∀ (j : Nat) (hj : j < dt'.length), (dt'[j]'hj).label = (dt[j]'(hlen ▸ hj)).label := by
    intro j hj
    have := congrArg (fun l => l[j]?) hl
    simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj)] using this
  rw [KUBefore.iff_index] at h ⊢
  intro j hj e ⟨t, ht, he⟩
  rw [hlab] at ht
  obtain ⟨k, hk, hkj, hke⟩ := h j (hlen ▸ hj) e ⟨t, ht, he⟩
  exact ⟨k, by omega, hkj, by rw [hlab]; exact hke⟩

theorem criterion_of_labels {groups : List (SymbolGroup Sig.toGTermSignature)}
    {dt dt' : GDetailedTrace Sig} (hl : dt'.map GStep.label = dt.map GStep.label)
    (h : criterion groups dt) : criterion groups dt' :=
  fun G hG => kuBefore_of_labels hl (h G hG)

end GroupSplit

end Tamalean.Metatheory
