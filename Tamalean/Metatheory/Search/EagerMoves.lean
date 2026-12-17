module

import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Search.ProgressMoves
import Tamalean.Metatheory.Search.Resolution
import Tamalean.Metatheory.NonRedundant.DeconstructionFirst
public import Tamalean.Metatheory.Search.FormulaMoves
import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Normalized.NodeNormalSound

/-!
# The eager moves the search has at a leaf that is not solved

The solved check fails a leaf with a pending merge (`Failure.unmerged`) or a pending split
(`Failure.unsplit`) when the eager moves the search proposes on the leaf, read after its
definitions, are not done: the merges of two loggings of one `KU` or two conclusions of one `KD`
(`mergeMoves`), and the splits of a logged `KU` of a transparent application
(`eagerSplitMoves`).  Where the search has no move the check reads the leaf as it is, so it calls
these generators as the search does (`eagerMoves`); this file shows that the search accepts every
move they propose, with progress (`accept_of_mergeMoves`, `accept_of_eagerSplitMoves`), so that
the eager tier offers one (`acceptedMoves_ne_nil_of_eager`).

* **A merge** adds the equality of two slots, which `mergePairs` proposes only where the leaf
  lacks it, and the checker reads the two facts after the definitions as the generator does.
* **A split** (`kuImplicit`) is under the recorded application, or under the resolved pattern,
  which the definitions leave alone (`resolveN_ctxDefs_resolveN`): the checker finds the logging
  either way; and the leaf lacks the logging of one argument before the split's slot.

The merges' pairs come with the oldest logging of a term (`oldestBefore`), and two loggings of
one `KU` at two classes of slots get a merge the search takes too
(`exists_mergeMove_of_twoLoggings`), which the check's condition on merges asks of slots without
a step whatever the criteria.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The eager tier -/

/-- The merges and the eager splits are eager moves, where the criteria merge logged `KU`. -/
theorem mem_eagerMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (hD : D.kuUnique = true)
    (h : r ∈ mergeMoves registry D ctx (Resolved.of registry (readCtx ctx)) ∨
      r ∈ eagerSplitMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    r ∈ eagerMoves registry D ctx := by
  unfold eagerMoves
  simp only [hD, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  rcases h with h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inr h)

/-! ## The logged `KU` after the definitions -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The resolution the eager moves read: the definitions of the context's expansion. -/
theorem Resolved.of_res (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    (Resolved.of registry (readCtx ctx)).res = resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) := by
  simp only [Resolved.of, SolvedForm.readCtx_idem]

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A logged `KU` the eager moves read is one the expansion observes**, with what its pattern
resolves to. -/
theorem mem_logged {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {ρ a : Sig.GTermPattern}
    {s : TimeMetaId} (h : (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).logged) :
    Constraint.observed (.KU a) s ∈ readCtx ctx ∧
      ρ = (Resolved.of registry (readCtx ctx)).res a := by
  rw [Resolved.of_res]
  simp only [Resolved.of, SolvedForm.readCtx_idem] at h
  obtain ⟨⟨A, s'⟩, hA, hAs⟩ := List.mem_filterMap.mp h
  cases A <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hAs
  obtain ⟨rfl, rfl, rfl⟩ := hAs
  refine ⟨?_, rfl⟩
  obtain ⟨c, hc, hcA⟩ := List.mem_filterMap.mp hA
  split at hcA
  · cases hcA
    exact hc
  · cases hcA

/-- **A `KU` the expansion observes is a logged `KU` the eager moves read.** -/
theorem mem_logged_of {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {a : Sig.GTermPattern}
    {s : TimeMetaId} (h : Constraint.observed (.KU a) s ∈ readCtx ctx) :
    ((Resolved.of registry (readCtx ctx)).res a, a, s) ∈
      (Resolved.of registry (readCtx ctx)).logged := by
  rw [Resolved.of_res]
  simp only [Resolved.of, SolvedForm.readCtx_idem]
  exact List.mem_filterMap.mpr ⟨(.KU a, s), List.mem_filterMap.mpr ⟨_, h, rfl⟩, rfl⟩

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What the merges read a term as: after the definitions, in normal form (`resolveNorm`). -/
theorem Resolved.of_norm_res (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (a : Sig.GTermPattern) :
    (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res a) =
      resolveNorm registry.theory (ctxDefs registry.theory (readCtx ctx)) a := by
  simp only [Resolved.of, SolvedForm.readCtx_idem, resolveNorm]

/-- **The merges read the logged `KU` as the definitions leave them** where the context passes
the scope's tests, over a carrier that normalizes an application of a constructor argument by
argument: a logged term applies no destructor after the definitions, so it is its own normal form
(`resolveNorm_of_constructorOnly`). -/
theorem Resolved.of_loggedN_of_scope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (hT : registry.theory.NormArgwiseOnConstructors) (hsh : Passes ShapeTest.scope (readCtx ctx)) :
    (Resolved.of registry (readCtx ctx)).loggedN = (Resolved.of registry (readCtx ctx)).logged := by
  unfold Resolved.loggedN
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
  obtain ⟨ρ, a, s⟩ := x
  obtain ⟨ho, rfl⟩ := mem_logged hx
  have ha : a.constructorOnly = true :=
    GTermPattern.constructorOnly_of_scope (hsh _ ho)
  dsimp only [id]
  rw [Resolved.of_norm_res, resolveNorm_of_constructorOnly hT
    (hsh.resolveN_constructorOnly registry.theory _ ha), ← Resolved.of_res]

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A logged `KU` the merges read is one the expansion observes**, with what its pattern
resolves to in normal form. -/
theorem mem_loggedN {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {ρ a : Sig.GTermPattern}
    {s : TimeMetaId} (h : (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).loggedN) :
    Constraint.observed (.KU a) s ∈ readCtx ctx ∧
      ρ = (Resolved.of registry (readCtx ctx)).norm
        ((Resolved.of registry (readCtx ctx)).res a) := by
  obtain ⟨⟨ρ₀, a₀, s₀⟩, h₀, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨ho, rfl⟩ := mem_logged h₀
  exact ⟨ho, rfl⟩

/-- A conclusion `KD` the merges read is one of a node, whatever its rule, with what its pattern
resolves to. -/
theorem mem_concludedKD {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {ρ a : Sig.GTermPattern}
    {s : TimeMetaId} (h : (ρ, a, s) ∈ concludedKD (Resolved.of registry (readCtx ctx)) ctx) :
    ctx.hasConclusion (.KD a) s = true ∧
      ρ = (Resolved.of registry (readCtx ctx)).norm
        ((Resolved.of registry (readCtx ctx)).res a) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_flatMap.mp h
  cases c with
  | node s' n =>
      obtain ⟨F, hF, hFs⟩ := List.mem_filterMap.mp hcs
      cases F with
      | KD t =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hFs
          obtain ⟨rfl, rfl, rfl⟩ := hFs
          exact ⟨hasConclusion_of_mem hc hF, rfl⟩
      | _ => simp at hFs
  | _ => cases hcs

/-! ## The pairs the merges propose -/

/-- **The fold `mergePairs` picks the oldest entry with**: one of the list or the start, at a slot
no later than any of them. -/
theorem foldl_oldest {α : Type}
    {g : Option (α × TimeMetaId) → α × TimeMetaId → Option (α × TimeMetaId)}
    (hnone : ∀ x, g none x = some x)
    (hsome : ∀ u k x, g (some (u, k)) x = if x.2.val < k.val then some x else some (u, k)) :
    ∀ (l : List (α × TimeMetaId)) (init : Option (α × TimeMetaId)) (x : α × TimeMetaId),
      l.foldl g init = some x → (x ∈ l ∨ init = some x) ∧ (∀ y ∈ l, x.2.val ≤ y.2.val) ∧
        ∀ y, init = some y → x.2.val ≤ y.2.val := by
  intro l
  induction l with
  | nil =>
      intro init x h
      simp only [List.foldl_nil] at h
      exact ⟨.inr h, nofun, fun y hy => by rw [h] at hy; cases hy; exact Nat.le_refl _⟩
  | cons y₀ l ih =>
      intro init x h
      rw [List.foldl_cons] at h
      obtain ⟨hm, hl, hi⟩ := ih _ x h
      -- the start after the first entry, and its slot
      have hstep : ∃ z, g init y₀ = some z ∧ (z = y₀ ∨ init = some z) ∧ z.2.val ≤ y₀.2.val ∧
          ∀ y, init = some y → z.2.val ≤ y.2.val := by
        cases init with
        | none => exact ⟨y₀, hnone y₀, .inl rfl, Nat.le_refl _, nofun⟩
        | some uk =>
            obtain ⟨u, k⟩ := uk
            rw [hsome]
            split
            · rename_i hlt
              exact ⟨y₀, rfl, .inl rfl, Nat.le_refl _, fun y hy => by
                cases hy; exact Nat.le_of_lt hlt⟩
            · rename_i hlt
              exact ⟨(u, k), rfl, .inr rfl, Nat.le_of_not_lt hlt, fun y hy => by
                cases hy; exact Nat.le_refl _⟩
      obtain ⟨z, hz, hzm, hzy, hzi⟩ := hstep
      have hxz : x.2.val ≤ z.2.val := hi z hz
      refine ⟨?_, ?_, fun y hy => Nat.le_trans hxz (hzi y hy)⟩
      · rcases hm with hm | hm
        · exact .inl (List.mem_cons_of_mem _ hm)
        · rw [hz] at hm
          cases hm
          rcases hzm with rfl | hzm
          · exact .inl List.mem_cons_self
          · exact .inr hzm
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_trans hxz hzy
        · exact hl y hy

/-- The oldest entry of the term `ρ` before the slot `#j`, as `mergePairs` finds it: its pattern
and its slot. -/
def oldestBefore (slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId))
    (ρ : Sig.GTermPattern) (j : TimeMetaId) : Option (Sig.GTermPattern × TimeMetaId) :=
  ((slots.filter fun e => e.1 == ρ && decide (e.2.2.val < j.val)).map (·.2)).foldl
    (fun m x => match m with
      | some (u, k) => if x.2.val < k.val then some x else some (u, k)
      | none => some x) none

/-- `mergePairs` merges every entry with the oldest entry of its term before it, unless the
context has their equality. -/
theorem mergePairs_eq (ctx : Ctx Sig)
    (slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)) :
    mergePairs ctx slots = slots.filterMap fun e =>
      match oldestBefore slots e.1 e.2.2 with
      | some (t, i) => if ctx.contains (Constraint.eqIdx i e.2.2) then none else some (t, i, e.2.2)
      | none => none := rfl

/-- **The oldest entry before a slot** is an entry of the term before the slot, no younger than
any other. -/
theorem oldestBefore_spec {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)}
    {ρ : Sig.GTermPattern} {j : TimeMetaId} {x : Sig.GTermPattern × TimeMetaId}
    (h : oldestBefore slots ρ j = some x) :
    (ρ, x.1, x.2) ∈ slots ∧ x.2.val < j.val ∧
      ∀ b y, (ρ, b, y) ∈ slots → y.val < j.val → x.2.val ≤ y.val := by
  obtain ⟨hm, hmin, -⟩ := foldl_oldest (fun _ => rfl) (fun _ _ _ => rfl) _ none x h
  rcases hm with hm | hm
  swap
  · cases hm
  obtain ⟨⟨ρ', b, y⟩, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨he', hρ⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hρ
  obtain ⟨rfl, hlt⟩ := hρ
  exact ⟨he', hlt, fun b' y' hy hy' => hmin (b', y')
    (List.mem_map.mpr ⟨(ρ', b', y'), List.mem_filter.mpr ⟨hy, by simp [hy']⟩, rfl⟩)⟩

/-- There is an oldest entry before a slot where there is an entry of the term before it. -/
theorem oldestBefore_isSome {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)}
    {ρ b : Sig.GTermPattern} {j y : TimeMetaId} (h : (ρ, b, y) ∈ slots) (hy : y.val < j.val) :
    ∃ x, oldestBefore slots ρ j = some x := by
  have hsomes : ∀ (l : List (Sig.GTermPattern × TimeMetaId)) z, ∃ w, l.foldl
      (fun m x => match m with
        | some (u, k) => if x.2.val < k.val then some x else some (u, k)
        | none => some x) (some z) = some w := by
    intro l
    induction l with
    | nil => exact fun z => ⟨z, rfl⟩
    | cons x l ih =>
        intro z
        obtain ⟨u, k⟩ := z
        rw [List.foldl_cons]
        dsimp only
        split
        · exact ih x
        · exact ih (u, k)
  unfold oldestBefore
  cases hl : (slots.filter fun e => e.1 == ρ && decide (e.2.2.val < j.val)).map (·.2) with
  | nil =>
      have : (b, y) ∈ (slots.filter fun e => e.1 == ρ && decide (e.2.2.val < j.val)).map (·.2) :=
        List.mem_map.mpr ⟨(ρ, b, y), List.mem_filter.mpr ⟨h, by simp [hy]⟩, rfl⟩
      rw [hl] at this
      cases this
  | cons x l => exact hsomes l x

/-- **The oldest entry `mergePairs` merges a younger one with**: an entry of the same term no
younger than any older one, merged with the younger unless the context has their equality. -/
theorem mergePairs_oldest {ctx : Ctx Sig}
    {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)} {ρ a a' : Sig.GTermPattern}
    {s s' : TimeMetaId} (h : (ρ, a, s) ∈ slots) (h' : (ρ, a', s') ∈ slots) (hlt : s.val < s'.val) :
    ∃ tₒ o, (ρ, tₒ, o) ∈ slots ∧ o.val ≤ s.val ∧
      (∀ b y, (ρ, b, y) ∈ slots → y.val < s'.val → o.val ≤ y.val) ∧
      ((tₒ, o, s') ∈ mergePairs ctx slots ∨ ctx.contains (Constraint.eqIdx o s') = true) := by
  obtain ⟨⟨tₒ, o⟩, hx⟩ := oldestBefore_isSome h hlt
  obtain ⟨hmem, -, hmin⟩ := oldestBefore_spec hx
  refine ⟨tₒ, o, hmem, hmin a s h hlt, hmin, ?_⟩
  cases hc : ctx.contains (Constraint.eqIdx o s')
  · left
    rw [mergePairs_eq]
    exact List.mem_filterMap.mpr ⟨(ρ, a', s'), h', by
      simp only [hx]
      rw [hc]
      rfl⟩
  · exact .inr rfl

/-- **A pair `mergePairs` proposes**: two entries of one term, the older one's pattern, the older
slot first, whose equality the context lacks. -/
theorem mem_mergePairs {ctx : Ctx Sig}
    {slots : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)} {t : Sig.GTermPattern}
    {i j : TimeMetaId} (h : (t, i, j) ∈ mergePairs ctx slots) :
    ∃ ρ tj, (ρ, tj, j) ∈ slots ∧ (ρ, t, i) ∈ slots ∧ i.val < j.val ∧
      ctx.contains (Constraint.eqIdx i j) = false := by
  rw [mergePairs_eq] at h
  obtain ⟨⟨ρ, tj, j'⟩, hmem, hj⟩ := List.mem_filterMap.mp h
  dsimp only at hj
  split at hj
  · rename_i t' i' hx
    split at hj
    · cases hj
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl, rfl⟩ := hj
      obtain ⟨hm, hlt, -⟩ := oldestBefore_spec hx
      exact ⟨ρ, tj, hmem, hm, hlt, by simpa using hne⟩
  · cases hj

/-- An equality of two slots puts them in one class. -/
theorem classRep_eq_of_eqIdx {ctx : Ctx Sig} {i j : TimeMetaId}
    (h : Constraint.eqIdx i j ∈ ctx) :
    classRep (slotClasses ctx) i.val = classRep (slotClasses ctx) j.val := by
  unfold Constraint.eqIdx at h
  split at h
  · exact classRep_eq_of_tEq h
  · exact (classRep_eq_of_tEq h).symm

/-! ## The eager moves the search accepts -/

/-- An equality of two slots is no node. -/
theorem isNode_eqIdx (i j : TimeMetaId) :
    (Constraint.eqIdx i j : Constraint Sig).isNode = false := by
  unfold Constraint.eqIdx
  split <;> rfl

/-- The leaf logs at `#i` the `KU` of a pattern its definitions resolve as `a`. -/
theorem logsKUAfter_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    {i : TimeMetaId} (h : Constraint.observed (.KU a) i ∈ readCtx ctx)
    (hab : (Resolved.of registry (readCtx ctx)).res a =
      (Resolved.of registry (readCtx ctx)).res b) :
    logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) b) i = true := by
  rw [Resolved.of_res] at hab
  refine List.any_eq_true.mpr ⟨_, h, ?_⟩
  simp only [Constraint.observed, decide_true, Bool.true_and, decide_eq_true_eq]
  exact hab

/-- The leaf logs at `#i` the `KU` of a pattern its definitions resolve as `a`, read in normal
form, as the merges read it. -/
theorem logsKUAfterN_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} {i : TimeMetaId} (h : Constraint.observed (.KU a) i ∈ readCtx ctx)
    (hab : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res a) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res b)) :
    logsKUAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx.expand
      (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) b) i = true := by
  rw [Resolved.of_norm_res, Resolved.of_norm_res] at hab
  refine List.any_eq_true.mpr ⟨_, h, ?_⟩
  simp only [Constraint.observed, decide_true, Bool.true_and, decide_eq_true_eq]
  exact hab

/-- A node of the leaf at `#i` concludes `KD` of a pattern its definitions resolve as `a`, read
in normal form, as the merges and the ordering read it. -/
theorem concludesKDAfter_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} {i : TimeMetaId}
    (h : ctx.hasConclusion (.KD a) i = true)
    (hab : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res a) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res b)) :
    concludesKDAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx
      (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) b) i = true := by
  rw [Resolved.of_norm_res, Resolved.of_norm_res] at hab
  obtain ⟨n, hn, hF⟩ := exists_of_hasConclusion h
  refine List.any_eq_true.mpr ⟨_, hn, ?_⟩
  simp only [decide_true, Bool.true_and]
  exact List.any_eq_true.mpr ⟨_, hF, decide_eq_true hab⟩

/-- **A merge of two loggings of one `KU` that the eager moves propose is accepted, with
progress**: the checker reads the two loggings after the definitions, as the moves do, and adds
the equality of the two slots, which the leaf lacks. -/
theorem accept_kuUnique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {i j : TimeMetaId} (hD : D.kuUnique = true)
    (h : (t, i, j) ∈ mergePairs (readCtx ctx) (Resolved.of registry (readCtx ctx)).loggedN) :
    ∃ m', searchAccept registry D next ctx (.kuUnique t i j) = some m' := by
  obtain ⟨ρ, tj, hj, hi, hlt, hne⟩ := mem_mergePairs h
  obtain ⟨hoj, hρj⟩ := mem_loggedN hj
  obtain ⟨hoi, hρi⟩ := mem_loggedN hi
  have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  refine accept_of_progress (cases := [next.case registry.theory [Constraint.eqIdx i j] ctx]) ?_
    (List.forall_mem_singleton.mpr ?_)
  · simp only [checkReductionFromR, checkKuUniqueReduction, hD, ne_eq, hij, not_false_eq_true,
      decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    split
    · rfl
    · rename_i hc
      exact absurd (.inr ⟨logsKUAfterN_of_mem hoi rfl, logsKUAfterN_of_mem hoj (hρj ▸ hρi)⟩) hc
  · exact progresses_cons (isNode_eqIdx i j) (by rw [Constraint.toNormal_eqIdx]; simpa using hne)

/-- **A merge of two conclusions of one `KD` that the eager moves propose is accepted, with
progress**, as for `KU` (`accept_kuUnique`). -/
theorem accept_kdUnique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {i j : TimeMetaId} (hD : D.kdUnique = true)
    (h : (t, i, j) ∈ mergePairs (readCtx ctx)
      (concludedKD (Resolved.of registry (readCtx ctx)) ctx)) :
    ∃ m', searchAccept registry D next ctx (.kdUnique t i j) = some m' := by
  obtain ⟨ρ, tj, hj, hi, hlt, hne⟩ := mem_mergePairs h
  obtain ⟨hoj, hρj⟩ := mem_concludedKD hj
  obtain ⟨hoi, hρi⟩ := mem_concludedKD hi
  have hij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  refine accept_of_progress (cases := [next.case registry.theory [Constraint.eqIdx i j] ctx]) ?_
    (List.forall_mem_singleton.mpr ?_)
  · simp only [checkReductionFromR, checkKdUniqueReduction, hD, ne_eq, hij, not_false_eq_true,
      decide_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true]
    split
    · rfl
    · rename_i hc
      exact absurd (.inr ⟨concludesKDAfter_of_mem hoi rfl,
        concludesKDAfter_of_mem hoj (hρj ▸ hρi)⟩) hc
  · exact progresses_cons (isNode_eqIdx i j) (by rw [Constraint.toNormal_eqIdx]; simpa using hne)

/-- The split of a logged `KU` adds, for each argument, its `KU` logged at a slot from `c` on and
that slot before the split's. -/
theorem mem_kuImplicitAdded {c : Nat} {j : TimeMetaId} {a : Sig.GTermPattern} :
    ∀ (k : Nat) (as : List Sig.GTermPattern), a ∈ as → ∃ p : TimeMetaId, c ≤ p.val ∧
      Constraint.observed (.KU a) p ∈ (kuImplicitAdded c j k as : Ctx Sig) ∧
        Constraint.ltIdx p j ∈ (kuImplicitAdded c j k as : Ctx Sig)
  | _, [], h => by cases h
  | k, b :: as, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨⟨c + k⟩, Nat.le_add_right c k, by simp [kuImplicitAdded],
          by simp [kuImplicitAdded]⟩
      · obtain ⟨p, hp, h₁, h₂⟩ := mem_kuImplicitAdded (c := c) (j := j) (k + 1) as h
        exact ⟨p, hp, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₁),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₂)⟩

/-- **A split of a logged `KU` of a transparent application that the eager moves propose is
accepted, with progress**: the checker reads the logging as recorded, when the split is under
that pattern, or after the definitions, which leave the resolved pattern alone
(`resolveN_ctxDefs_resolveN`).  For each argument, it adds the argument's `KU` logged at a new
slot of the supply, ordered before `#j`.  The progress is that order: the leaf names no slot of
the supply (`Supply.Bounds`), so it lacks the order, whatever `KU`s it has logged already.  The
eager moves propose the split only where an argument is left (`splitDone`), so there is one. -/
theorem accept_kuImplicit {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} (hb : next.Bounds ctx) {ρ t u : Sig.GTermPattern} {j : TimeMetaId}
    (hl : (ρ, t, j) ∈ (Resolved.of registry (readCtx ctx)).logged)
    (htr : transparentApp registry D ρ = true)
    (hu : u = ρ ∨ (u = t ∧ ∃ f as, t = .func f as))
    (hsplit : splitDone (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
      (Resolved.of registry (readCtx ctx)).logged u j = false) :
    ∃ m', searchAccept registry D next ctx (.kuImplicit u j) = some m' := by
  obtain ⟨ho, hρ⟩ := mem_logged hl
  -- the split pattern: an application of a transparent head, logged at `#j`
  obtain ⟨f, as, hfu, htr', hlog⟩ : ∃ f as, u = .func f as ∧
      (D.transparent.any (fun p => p.1 == f && p.2 == as.length) &&
        registry.theory.argwise f) = true ∧
      (ctx.expand.contains (Constraint.observed (.KU (.func f as)) j) ||
        logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
          (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1) (.func f as)) j) = true := by
    rcases hu with hu | ⟨rfl, f, as, rfl⟩
    · cases hρf : ρ with
      | func f as =>
          rw [hρf] at htr
          refine ⟨f, as, hu.trans hρf, by simpa [transparentApp] using htr, ?_⟩
          simp only [Bool.or_eq_true]
          refine .inr (logsKUAfter_of_mem ho ?_)
          rw [← hρf, hρ]
          simp only [Resolved.of_res]
          rw [resolveN_ctxDefs_resolveN]
      | _ => rw [hρf] at htr; simp [transparentApp] at htr
    · obtain ⟨bs, hb, hbl⟩ := resolveN_func (ctxDefs registry.theory (readCtx ctx)) f
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) as
      rw [hρ, Resolved.of_res, hb] at htr
      refine ⟨f, as, rfl, by simpa [transparentApp, hbl] using htr, ?_⟩
      simp only [Bool.or_eq_true]
      exact .inl (by simpa [readCtx] using ho)
  subst hfu
  have hc : checkReductionFromR registry D next ctx (.kuImplicit (.func f as) j) =
      some [next.case registry.theory (kuImplicitAdded next.slot j 0 as) ctx] := by
    simp only [checkReductionFromR, checkKuImplicitReduction]
    split
    · rfl
    · rename_i hn
      simp only [Bool.and_eq_true] at htr'
      exact absurd (by simp_all) hn
  refine accept_of_progress hc (List.forall_mem_singleton.mpr ?_)
  -- an argument, whose order before `#j` at a slot of the supply the leaf lacks
  simp only [splitDone, List.all_eq_false] at hsplit
  obtain ⟨a, ha, -⟩ := hsplit
  obtain ⟨p, hp, -, h₂⟩ := mem_kuImplicitAdded (c := next.slot) (j := j) 0 as ha
  refine progresses_case h₂ rfl fun hl' => ?_
  rw [Constraint.toNormal_ltIdx] at hl'
  have := hb.slot_lt_expand hl' (s := p) (by
    simp [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas])
  omega

/-! ## Every merge and every split the search proposes -/

/-- **Every merge the search proposes is accepted, with progress** (`accept_kuUnique`,
`accept_kdUnique`). -/
theorem accept_of_mergeMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig}
    (h : m ∈ mergeMoves registry D ctx (Resolved.of registry (readCtx ctx))) :
    ∃ m', searchAccept registry D next ctx m = some m' := by
  unfold mergeMoves at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · rename_i hD
      obtain ⟨⟨t, i, j⟩, hp, rfl⟩ := List.mem_map.mp h
      exact accept_kuUnique hD hp
    · cases h
  · split at h
    · rename_i hD
      obtain ⟨⟨t, i, j⟩, hp, rfl⟩ := List.mem_map.mp h
      exact accept_kdUnique hD hp
    · cases h

/-- **Every eager split the search proposes is accepted, with progress**, where the criteria
split no union (`accept_kuImplicit`). -/
theorem accept_of_eagerSplitMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} (hb : next.Bounds ctx) {m : Reduction Sig}
    (hun : D.unions = [])
    (h : m ∈ eagerSplitMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    ∃ m', searchAccept registry D next ctx m = some m' := by
  unfold eagerSplitMoves at h
  simp only [SolvedForm.readCtx_idem] at h
  split at h
  · cases h
  · obtain ⟨⟨ρ, t, j⟩, hl, hm⟩ := List.mem_filterMap.mp h
    -- the split is under the recorded application, or under the resolved pattern
    have key : ∀ u, (u = ρ ∨ (u = t ∧ ∃ f as, t = .func f as)) →
        (if transparentApp registry D ρ = true then
          if (!splitDone (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
              (Resolved.of registry (readCtx ctx)).logged u j &&
              !kuMergedAway registry D (readCtx ctx) t j) = true then
            some (Reduction.kuImplicit u j) else none
        else if unionApp D ρ = true then
          let u := unionSplitPattern registry (readCtx ctx) t ρ
          if (!unionSplitDone registry (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
              (Resolved.of registry (readCtx ctx)).logged u j &&
              !kuMergedAway registry D (readCtx ctx) t j) = true then
            some (Reduction.kuImplicit u j) else none
        else none) = some m →
        ∃ m', searchAccept registry D next ctx m = some m' := by
      intro u hu hm
      split at hm
      · rename_i htr
        split at hm
        · rename_i hc
          cases hm
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          exact accept_kuImplicit hb hl htr hu hc.1
        · cases hm
      · split at hm
        · rename_i hunion
          simp only [unionApp, hun, List.contains_nil, Bool.false_and] at hunion
          split at hunion <;> cases hunion
        · cases hm
    cases t with
    | func f as => exact key _ (.inr ⟨rfl, f, as, rfl⟩) hm
    | metaVar _ => exact key _ (.inl rfl) hm
    | fresh _ | const _ => exact key _ (.inl rfl) hm

/-- A pair `mergePairs` proposes on the logged `KU` is a merge move. -/
theorem kuUnique_mem_mergeMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} {i j : TimeMetaId} (hD : D.kuUnique = true)
    (h : (t, i, j) ∈ mergePairs (readCtx ctx) (Resolved.of registry (readCtx ctx)).loggedN) :
    .kuUnique t i j ∈ mergeMoves registry D ctx (Resolved.of registry (readCtx ctx)) := by
  unfold mergeMoves
  simp only [hD, ↓reduceIte, List.mem_append, List.mem_map]
  exact .inl ⟨(t, i, j), h, rfl⟩

/-- **Two loggings of one `KU` at two classes of slots have a merge the search takes**: the
younger has an oldest logging of the term before it, which `mergePairs` merges it with unless the
leaf has their equality; and that one is the older of the two, or older than both, and then
merged with the older too, unless that equality is the leaf's as well: then the two are one
class. -/
theorem exists_mergeMove_of_twoLoggings {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} (hD : D.kuUnique = true) {ρ a a' : Sig.GTermPattern} {s s' : TimeMetaId}
    (h : (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).loggedN)
    (h' : (ρ, a', s') ∈ (Resolved.of registry (readCtx ctx)).loggedN)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) s'.val) :
    ∃ m ∈ mergeMoves registry D ctx (Resolved.of registry (readCtx ctx)),
      ∃ m', searchAccept registry D next ctx m = some m' := by
  have aux : ∀ {a a' : Sig.GTermPattern} {s s' : TimeMetaId},
      (ρ, a, s) ∈ (Resolved.of registry (readCtx ctx)).loggedN →
      (ρ, a', s') ∈ (Resolved.of registry (readCtx ctx)).loggedN → s.val < s'.val →
      classRep (slotClasses (readCtx ctx)) s.val ≠ classRep (slotClasses (readCtx ctx)) s'.val →
      ∃ m ∈ mergeMoves registry D ctx (Resolved.of registry (readCtx ctx)),
        ∃ m', searchAccept registry D next ctx m = some m' := by
    intro a a' s s' h h' hlt hcls
    obtain ⟨tₒ, o, hom, hos, hmin, hor⟩ := mergePairs_oldest (ctx := readCtx ctx) h h' hlt
    rcases hor with hp | hc
    · exact ⟨_, kuUnique_mem_mergeMoves hD hp, accept_kuUnique hD hp⟩
    have hos' := classRep_eq_of_eqIdx (List.contains_iff_mem.mp hc)
    rcases Nat.lt_or_eq_of_le hos with hlt' | heq
    · obtain ⟨tₒ', o', hom', ho'o, -, hor'⟩ := mergePairs_oldest (ctx := readCtx ctx) hom h hlt'
      have hoo : o' = o := SolvedForm.TimeMetaId.eq_of_val_eq (Nat.le_antisymm ho'o
        (hmin _ _ hom' (by omega)))
      subst hoo
      rcases hor' with hp | hc'
      · exact ⟨_, kuUnique_mem_mergeMoves hD hp, accept_kuUnique hD hp⟩
      · exact absurd ((classRep_eq_of_eqIdx (List.contains_iff_mem.mp hc')).symm.trans hos') hcls
    · rw [SolvedForm.TimeMetaId.eq_of_val_eq heq] at hos'
      exact absurd hos' hcls
  rcases Nat.lt_trichotomy s.val s'.val with hlt | heq | hlt
  · exact aux h h' hlt hcls
  · exact absurd (by rw [SolvedForm.TimeMetaId.eq_of_val_eq heq]) hcls
  · exact aux h' h hlt (Ne.symm hcls)

end Tamalean.Metatheory.Refutation.Search
