module

import Tamalean.Core.Search.Invariant.Shape
public import Tamalean.Core.Search.Invariant.Pieces

/-!
# No context the checker reaches has a normal-form condition, without a table of variants or a group

A normal-form condition (`Constraint.irreducible`, or `Constraint.irreducibleAC` up to the
arrangement of AC factors) is added only by the variant splits (`variants`, `defVariants`,
`sortVariants`), for a symbol the carrier has a table of variants for, and by the marking of a
construction node (`constructionNormal`), which only a carrier with such a table or with a group
admits.  So over a carrier with neither, no context the checker reaches from a seed without such
a condition has one (`Invariant.noNormalForm`), where the cases of the graph sources have none.

The invariant is one of the framework's (`noNormalFormInv`, in the category of normal-form
conditions).  Of the pieces of a case, a normal-form condition (`Piece.normal`) fits only with a
table or a group, and a case of a graph source renames a leaf that has none; the two rewrites keep a normal-form condition one and make no other
constraint one.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is a normal-form condition (`irreducible`, or `irreducibleAC` up to the
arrangement of AC factors). -/
def Constraint.isIrreducible : Constraint Sig → Bool
  | .irreducible _ | .irreducibleAC _ => true
  | _ => false

/-- Substituting a definition keeps a normal-form condition one, and makes no other constraint
one. -/
@[simp] theorem Constraint.isIrreducible_substitute (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isIrreducible = c.isIrreducible := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- Rewriting a term keeps a normal-form condition one, and makes no other constraint one. -/
@[simp] theorem Constraint.isIrreducible_replaceP (p q : Sig.GTermPattern) (c : Constraint Sig) :
    (c.replaceP p q).isIrreducible = c.isIrreducible := by
  cases c with
  | termCondition c => cases c <;> rfl
  | _ => rfl

/-- Renaming keeps a normal-form condition one, and makes no other constraint one. -/
@[simp] theorem Constraint.isIrreducible_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isIrreducible = c.isIrreducible := by
  cases c <;> rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts without a normal-form condition -/

/-- **No normal-form condition** (`Constraint.irreducible`, `Constraint.irreducibleAC`): only
the variants of a symbol with a table of variants add one, and the marking of a construction
node, which a carrier with such a table admits. -/
def NoNormalFormCondition (ctx : Ctx Sig) : Prop :=
  ∀ p, Constraint.irreducible p ∉ ctx ∧ Constraint.irreducibleAC p ∉ ctx

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
has no normal-form condition. -/
theorem noNormalForm_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    NoNormalFormCondition ctx := fun _ =>
  ⟨fun hp => by simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hp,
    fun hp => by simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hp⟩

/-- **The invariant**: a constraint is good where it is no normal-form condition.  It constrains
normal-form conditions. -/
def noNormalFormInv : LocalInv Sig where
  Good _ c := c.isIrreducible = false
  mono h _ := h
  cats k := k == .normal
  off {_ c} h := by cases c <;> first | rfl | simp [Constraint.cat] at h

theorem holds_noNormalFormInv {ctx : Ctx Sig} :
    (noNormalFormInv (Sig := Sig)).Holds ctx ↔ NoNormalFormCondition ctx := by
  refine ⟨fun h p => ⟨(nomatch h _ ·), (nomatch h _ ·)⟩, fun h c hc => ?_⟩
  cases c with
  | irreducible p => exact absurd hc (h p).1
  | irreducibleAC p => exact absurd hc (h p).2
  | _ => rfl

/-- **Every piece keeps the invariant over a carrier without a table of variants and without a
group**: a case of a graph source renames a leaf without a normal-form condition, with its goal
behind it; the normal-form conditions of a variant's case and of a construction node come only
with a table or a group; no other piece adds one. -/
theorem noNormalForm_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    {sources : List (GraphSource Sig)} (ht : noNormalFormInv.OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources noNormalFormInv := by
  intro p
  cases p
  case normal c =>
    intro _ _ _ hf
    cases hf with
    | variant hsplit => have h := hsplit.2.2.2; simp [variantsOf, hv] at h
    | construction hgv => simp [hv, hg] at hgv
  case imported g n u leaf =>
    intro _ _ _ hf _ _ _ c hc
    obtain ⟨-, hg, cs, hcs, hleaf, -⟩ := hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    exact (Constraint.isIrreducible_rename _ _ d).trans
      ((ht g hg).2 _ _ cs hcs leaf hleaf d (List.mem_append_left _ hd))
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **Both rewrites keep the invariant**: they keep a normal-form condition one, and make no other
constraint one. -/
theorem noNormalForm_rewrites (registry : GRuleRegistry Sig) :
    (noNormalFormInv (Sig := Sig)).Rewrites registry where
  substitute hf h := by
    refine noNormalFormInv.holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (Constraint.isIrreducible_substitute _ _ _ c₀).trans (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        rfl
  normalize _ h c hc := by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (Constraint.isIrreducible_replaceP _ _ c₀).trans (h c₀ hc₀)

/-- **Every replacement keeps the invariant over a carrier without a table of variants and
without a group**: there it adds no normal-form condition (`ReplaceFits.normal`). -/
theorem noNormalForm_replaces (registry : GRuleRegistry Sig) :
    ((noNormalFormInv (Sig := Sig)).onlyIf
      (registry.theory.variants = [] ∧ registry.theory.groups = [])).Replaces registry :=
  ⟨fun hf h c hc hp => by
    rcases List.mem_append.mp hc with hc | hc
    · have hn := hf.normal hp.1 c hc
      cases c <;> first | rfl | exact absurd rfl hn
    · exact h c (List.mem_filter.mp hc).1 hp⟩

end Tamalean.Core.Refutation.Search
