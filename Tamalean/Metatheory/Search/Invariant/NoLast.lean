module

public import Tamalean.Metatheory.Search.Invariant.Replacements
public import Tamalean.Metatheory.Search.Invariant.SeedRealized

/-!
# A search from a seed without a last position reaches none

A last position (`Constraint.last`) comes only with the step case of Tamarin's induction, whose
context its entry builds; no reduction of the checker writes one.  So every context the checker
reaches from a seed without one has none (`Reached.noLast`), where the cases of the graph sources
have none: no piece writes a constraint of that category, a case of a graph source, at an action or
at a premise, renames a leaf without one, both rewrites keep a constraint's kind, and so does the
normal form a case is written in, and a replacement adds only equations, sort conditions and
normal-form conditions.  On such a leaf, an attack its last position aside is an attack
(`AttackAtButLast.attackAt`).

This is a fact about a run from a seed, not a field of the invariant (`Invariant`): the step case of
an induction is a seed of the scope with a last position.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Renaming makes no constraint a last position, and keeps one. -/
@[simp] theorem Constraint.isLast_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isLast = c.isLast := by
  cases c <;> rfl

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-- **The cases a graph source gives have no last position**, at every use, in every using
context. -/
def _root_.Tamalean.Engine.Refutation.Checker.GraphSource.CasesNoLast (g : GraphSource Sig) : Prop :=
  ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, NoLast leaf

/-- **The cases of graph sources that keep the invariant with their goals behind them have no last
position.** -/
theorem LocalInv.OnSources.casesNoLast {sources : List (GraphSource Sig)}
    (h : noLastInv.OnSources sources) : ∀ g ∈ sources, g.CasesNoLast :=
  fun g hg u ctx cs hcs leaf hl _ hs =>
    nomatch (h g hg).2 u ctx cs hcs leaf hl _ (List.mem_append_left _ hs)

/-- **Every piece keeps the invariant**: a case of a graph source renames a leaf without a last
position; no other piece writes one. -/
theorem noLast_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (ht : ∀ g ∈ sources, g.CasesNoLast) :
    ∀ p : Piece Sig, p.Keeps registry sources noLastInv := by
  intro p
  cases p
  case imported g n u leaf =>
    intro _ _ _ hf _ _ _ c hc
    obtain ⟨-, hg, cs, hcs, hleaf, -⟩ := hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    refine (Constraint.isLast_rename _ _ d).trans ?_
    cases d with
    | last s => exact absurd hd (ht g hg _ _ cs hcs leaf hleaf s)
    | _ => rfl
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps the invariant**: it keeps a constraint's kind. -/
theorem noLast_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (noLastInv (Sig := Sig)).Rewrites registry where
  substitute hf h := by
    refine noLastInv.holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (Constraint.isLast_substitute _ _ _ c₀).trans (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        rfl
  renameSlot _ h := fun c hc => by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (isLast_slotMap _ _ c₀).trans (h c₀ hc₀)
  drop _ h := LocalInv.drop_of_const (fun h => h) h
  dropSlot _ h := LocalInv.dropSlot_of_const (fun h => h) h

/-- **Every replacement keeps the invariant**: it adds only equations, sort conditions and
normal-form conditions (`ReplaceFits.added`). -/
theorem noLast_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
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

/-- **A case of a premise source whose cases have no last position has none but its context's**:
it renames a leaf without one in front of the context, and the normal form it is written in keeps
a constraint's kind (`noLast_respells`). -/
theorem PremiseImported.noLast {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)}
    (ht : ∀ g ∈ sources, g.CasesNoLast) {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c) (hctx : noLastInv.Holds ctx) :
    noLastInv.Holds c.2 := by
  obtain ⟨g, hg, n, t, l, u, cs, leaf, -, -, hcs, hleaf, -, rfl⟩ := h
  simp only [GraphSource.caseAt]
  refine (noLast_respells registry.theory).respell (Respelled.case _ next _ ctx)
    (noLastInv.holds_append hctx fun d hd => ?_)
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  show (d₀.rename _ _).isLast = false
  rw [Constraint.isLast_rename]
  cases d₀ with
  | last s => exact absurd hd₀ (ht g hg _ _ cs hcs leaf hleaf s)
  | _ => rfl

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A context the checker reaches from a seed without a last position has none**, where the
cases of the data's graph sources have none (`GraphSource.CasesNoLast`) and the tables of variants
have their laws (`TableLaws`), over every carrier: one run of the generic theorem
(`Reached.holdsP`), a case of a premise source renaming a leaf without one
(`PremiseImported.noLast`). -/
theorem Reached.noLast {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (hsrc : ∀ g ∈ D.graphSources, g.CasesNoLast)
    (h₀ : NoLast ctx₀) (h : Reached registry D ctx₀ ctx) : NoLast ctx :=
  holds_noLastInv.mp (h.holdsP ht (noLast_keeps registry hsrc) (noLast_rewrites registry)
    (noLast_replaces registry) (.of_cats rfl) (noLast_respells registry.theory)
    (fun hp hc => hp.noLast hsrc hc) (holds_noLastInv.mpr h₀))

end Tamalean.Engine.Refutation.Search
