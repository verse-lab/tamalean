module

public import Tamalean.Metatheory.Normalized.Semantics

/-!
# Logged before

A condition on a trace that each step, for each term it needs, comes after a step that logs the
`KU` of the term (`KUBefore`).  Union elements (`RedundancyUnion.lean`) and the product split
(`ProductSplit.lean`) are such conditions: a step that logs `KU` of a union needs its elements,
one that logs `KU` of a product or an inverse the atoms the split reads off it.  The condition
refers only to the steps before a step, so a prefix keeps it, and it holds of a run built step
by step when each step's needs are logged before it (`KUBefore.snoc`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every step `st` of `l` has, for each term `e` it needs (`need st e`), the action `KU e` logged
by a step before it. -/
def KUBefore (need : GStep Sig → Sig.GTerm → Prop) (l : GDetailedTrace Sig) : Prop :=
  ∀ pre st post, l = pre ++ st :: post → ∀ e, need st e → ∃ a ∈ pre, GAction.KU e ∈ a.label

namespace KUBefore

variable {need : GStep Sig → Sig.GTerm → Prop} {l l' : GDetailedTrace Sig}

theorem nil : KUBefore need [] := by
  intro pre st post h
  simp at h

theorem of_append_left (h : KUBefore need (l ++ l')) : KUBefore need l :=
  fun pre st post heq e he => h pre st (post ++ l') (by rw [heq]; simp) e he

theorem append (h : KUBefore need l) (h' : KUBefore need l') : KUBefore need (l ++ l') := by
  intro pre st post heq e he
  rcases List.append_eq_append_iff.mp heq with ⟨m, hpre, hm⟩ | ⟨m, hl, hm⟩
  · obtain ⟨a, ha, hlab⟩ := h' m st post hm e he
    exact ⟨a, by rw [hpre]; exact List.mem_append_right _ ha, hlab⟩
  · cases m with
    | nil =>
        obtain ⟨a, ha, -⟩ := h' [] st post (by simpa using hm.symm) e he
        cases ha
    | cons st' m =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hm
        exact h pre st m hl e he

/-- A step is added at the end, when what it needs is logged before it. -/
theorem snoc (h : KUBefore need l) {st : GStep Sig}
    (hst : ∀ e, need st e → ∃ a ∈ l, GAction.KU e ∈ a.label) : KUBefore need (l ++ [st]) := by
  intro pre st' post heq e he
  rcases List.eq_nil_or_concat' post with rfl | ⟨post', x, rfl⟩
  · obtain ⟨rfl, hst'⟩ := List.append_inj' heq rfl
    obtain rfl : st = st' := by simpa using hst'
    exact hst e he
  · have heq' : l ++ [st] = (pre ++ st' :: post') ++ [x] := by simpa using heq
    exact h pre st' post' (List.append_inj' heq' rfl).1 e he

/-- What the last step needs was logged before it. -/
theorem last {st : GStep Sig} (h : KUBefore need (l ++ [st])) :
    ∀ e, need st e → ∃ a ∈ l, GAction.KU e ∈ a.label :=
  h l st [] rfl

/-- A step that needs nothing. -/
theorem singleton {st : GStep Sig} (h : ∀ e, ¬ need st e) : KUBefore need [st] := by
  simpa using (nil (need := need)).snoc (st := st) fun e he => absurd he (h e)

/-- The same with positions: what the step at `j` needs is logged at a position before `j`. -/
theorem iff_index : KUBefore need l ↔ ∀ (j : Nat) (hj : j < l.length) (e : Sig.GTerm),
    need (l[j]'hj) e → ∃ k, ∃ hk : k < l.length, k < j ∧ GAction.KU e ∈ (l[k]'hk).label := by
  constructor
  · intro h j hj e he
    have heq : l = l.take j ++ l[j] :: l.drop (j + 1) := by simp
    obtain ⟨a, ha, hlab⟩ := h _ _ _ heq e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hkj : k < j := by simp at hk; omega
    exact ⟨k, by omega, hkj, by rwa [List.getElem_take] at hlab⟩
  · intro h pre st post heq e he
    subst heq
    have hj : pre.length < (pre ++ st :: post).length := by simp
    obtain ⟨k, hk, hkj, hlab⟩ := h pre.length hj e (by simpa using he)
    rw [List.getElem_append_left hkj] at hlab
    exact ⟨_, List.getElem_mem hkj, hlab⟩

end KUBefore

end Tamalean.Metatheory
