module

public import Tamalean.Core.Search.Invariant.Pieces
public import Tamalean.Engine.Proof.Constraints.Last

/-!
# No context the checker reaches from a seed of formulas has a last position

A last position (`Constraint.last`) comes only with the step case of Tamarin's induction, whose
context the induction's entry builds; no reduction of the checker adds one.  So every context
the checker reaches from a seed without one has none (`Invariant.noLast`), where the cases of the
graph sources have none, and the ordering with the last position, the closer of the last
position and what an instance drops by them are inert there (`lastSlots_eq_nil`).

The invariant is one of the framework's (`noLastInv`, in the category of last positions): no
piece writes a constraint of that category, a case of a graph source renames a leaf that has
none, the two rewrites keep a constraint's kind, and a replacement adds only equations, sort
conditions and normal-form conditions.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is a last position. -/
def Constraint.isLast : Constraint Sig → Bool
  | .last _ => true
  | _ => false

/-- Substituting a definition makes no constraint a last position, and keeps one. -/
@[simp] theorem Constraint.isLast_substitute (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isLast = c.isLast := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- Renaming makes no constraint a last position, and keeps one. -/
@[simp] theorem Constraint.isLast_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isLast = c.isLast := by
  cases c <;> rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **No last position** (`Constraint.last`). -/
def NoLast (ctx : Ctx Sig) : Prop := ∀ s, Constraint.last s ∉ ctx

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
has no last position. -/
theorem noLast_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    NoLast ctx := fun _ hs => by
  simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hs

/-- **The invariant**: a constraint is good where it is no last position.  It constrains last
positions. -/
def noLastInv : LocalInv Sig where
  Good _ c := c.isLast = false
  mono h _ := h
  cats k := k == .last
  off {_ c} h := by cases c <;> first | rfl | simp [Constraint.cat] at h

theorem holds_noLastInv {ctx : Ctx Sig} :
    (noLastInv (Sig := Sig)).Holds ctx ↔ NoLast ctx := by
  refine ⟨fun h s hs => (nomatch h _ hs), fun h c hc => ?_⟩
  cases c with
  | last s => exact absurd hc (h s)
  | _ => rfl

/-- **Every piece keeps the invariant**: a case of a graph source renames a leaf without a last
position, with its goal behind it; no other piece writes one. -/
theorem noLast_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : noLastInv.OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources noLastInv := by
  intro p
  cases p
  case imported g n u leaf =>
    intro _ _ _ hf _ _ _ c hc
    obtain ⟨-, hg, cs, hcs, hleaf, -⟩ := hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    exact (Constraint.isLast_rename _ _ d).trans
      ((ht g hg).2 _ _ cs hcs leaf hleaf d (List.mem_append_left _ hd))
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps the invariant**: it keeps a constraint's kind. -/
theorem noLast_rewrites (registry : GRuleRegistry Sig) :
    (noLastInv (Sig := Sig)).Rewrites registry where
  substitute hf h := by
    refine noLastInv.holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (Constraint.isLast_substitute _ _ _ c₀).trans (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        rfl

/-- **Every replacement keeps the invariant**: it adds only equations, sort conditions and
normal-form conditions (`ReplaceFits.added`). -/
theorem noLast_replaces (registry : GRuleRegistry Sig) :
    (noLastInv (Sig := Sig)).Replaces registry :=
  ⟨fun hf h c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · have ha := hf.added c hc
      cases c with
      | last s => simp [Constraint.cat] at ha
      | _ => rfl
    · exact h c (List.mem_filter.mp hc).1⟩

/-- **Without a last position there is no last slot.** -/
theorem lastSlots_eq_nil {ctx : Ctx Sig} (h : NoLast ctx) : lastSlots ctx = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun s hs => ?_
  simp only [lastSlots, List.mem_filterMap] at hs
  obtain ⟨c, hc, hcs⟩ := hs
  cases c with
  | last s' => cases hcs; exact h _ hc
  | _ => simp at hcs

/-- **The expansion has no last position where the context has none.** -/
theorem NoLast.expand {ctx : Ctx Sig} (h : NoLast ctx) : NoLast ctx.expand := fun s hs => by
  unfold Ctx.expand at hs
  split at hs
  · obtain ⟨c, hc, hsc⟩ := List.mem_flatMap.mp hs
    cases c with
    | node _ _ => simp [Constraint.expandOne] at hsc
    | edge _ _ _ _ | chain _ _ _ _ => simp [Constraint.expandOne, Constraint.ltIdx] at hsc
    | last s' =>
        simp only [Constraint.expandOne, List.mem_singleton, Constraint.last.injEq] at hsc
        subst hsc; exact h _ hc
    | _ => simp [Constraint.expandOne] at hsc
  · exact h s hs

/-- **The source view has no last position where the context has none.** -/
theorem NoLast.sourceView {ctx : Ctx Sig} (h : NoLast ctx) : NoLast ctx.sourceView := fun s hs => by
  unfold Ctx.sourceView at hs
  split at hs
  · rcases List.mem_append.mp hs with hs | hs
    · exact h.expand s hs
    · exact h s (List.mem_filter.mp hs).1
  · exact h s hs

end Tamalean.Core.Refutation.Search
