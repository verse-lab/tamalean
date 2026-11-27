module

public import Tamalean.Core.Search.Invariant.Replacements
public import Tamalean.Core.Search.Invariant.SeedRealized

/-!
# A search from a seed without a last position reaches none

A last position (`Constraint.last`) comes only with the step case of Tamarin's induction, whose
context its entry builds; no reduction of the checker writes one.  So every context the checker
reaches from a seed without one has none (`Reached.noLast`), where the cases of the graph sources
have none: no piece writes a constraint of that category, a case of a graph source renames a leaf
without one, both rewrites keep a constraint's kind, and so does the normal form a case is written
in, and a replacement adds only equations, sort conditions and normal-form conditions.  On such a leaf, an attack its last position aside is an
attack (`AttackAtButLast.attackAt`).

This is a fact about a run from a seed, not a field of the invariant (`Invariant`): the step case of
an induction is a seed of the scope with a last position.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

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

/-- **The invariant of the run**: a constraint is good where it is no last position.  It
constrains last positions. -/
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

/-- **The invariant is kept respelled**: a constraint in normal form is a last position where the
constraint is one (`Constraint.isLast_toNormal`). -/
theorem noLast_respells (T : GTheory Sig) : (noLastInv (Sig := Sig)).Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he | he⟩ := hC.bwd c' hc' <;> rw [he]
    · exact h c hc
    · exact (Constraint.isLast_toNormal T c).trans (h c hc)⟩

/-- **A context the checker reaches from a seed without a last position has none**, where the
cases of the data's graph sources have none (`noLastInv.OnSources`), the tables of variants have
their laws (`TableLaws`), and the graph sources are action sources, over every carrier: one run of
the generic theorem (`Reached.holds`). -/
theorem Reached.noLast {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (hD : ∀ g ∈ D.graphSources, g.premise = none) (hsrc : noLastInv.OnSources D.graphSources)
    (h₀ : NoLast ctx₀) (h : Reached registry D ctx₀ ctx) : NoLast ctx :=
  holds_noLastInv.mp (h.holds ht hD (noLast_keeps registry hsrc) (noLast_rewrites registry)
    (noLast_replaces registry) (noLast_respells registry.theory) (holds_noLastInv.mpr h₀))

end Tamalean.Core.Refutation.Search
