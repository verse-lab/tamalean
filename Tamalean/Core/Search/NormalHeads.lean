module

public import Tamalean.Core.Search.RenamedNormal
public import Tamalean.Core.Search.SearchUnmarked
public import Tamalean.Core.Search.Invariant.Replacements
import Tamalean.Core.Search.Invariant.NormalConditions

/-!
# The normal-form conditions of a leaf the search reaches are at heads where the law holds

The realization of a solved leaf reads, at the head of each of its normal-form conditions, that the
carrier keeps a normal application under renaming (`NormalHeadsKept`,
`Normalization.RenamingKeeps`).  The law holds at the heads of the tables' normal-form patterns over
every carrier the frontend builds (`GTheory.TableHeadsKept`), and fails at Diffie–Hellman's `mult`
with the identity.  This module shows where a leaf's conditions come from.

* **A split by variants** writes `irreducible` at an instance of a normal-form pattern of a case of
  a table: a piece (`NormalFrom.variant`), or a replacement (`ReplaceFits.tabled`).
* **A case of a graph source** brings the conditions of its leaf, renamed, at the heads they have
  there.  What the sources bring is the data's: a source table's entry or another source.  The
  search keeps them where they are at heads where the law holds (`GraphSource.HeadsKept`).
* **The marking of a construction node** (`Marked`) writes a condition at the symbols the criteria's
  data name (`CriteriaData.constructionNormal`, `CriteriaData.constructionNormalAC`), whatever they
  are.  The search takes it only in a plan that closes the leaf (`tryCloseSuffixMin`): no move it
  takes at a leaf it leaves open marks a node (`SearchUnmarked.unm_of_mem_acceptedMoves`).

The substitution of a definition and a renaming keep an application's head, and the normal form
leaves a normal-form condition as it is.  So the invariant that every normal-form condition is on
an application of a symbol where the carrier keeps a normal application under renaming
(`normalHeadsInv`) is kept by every piece, the substitution and the replacements, but not by the
marking; it holds at every leaf the search reaches (`SearchReachable.holds`, the framework's
induction along the search's moves alone), from a seed without normal-form conditions, where the
graph sources' cases keep it.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm (NormalHeadsKept)

variable {Sig : GProtocolSignature}

/-- **A normal-form condition on an application of a symbol where the carrier keeps a normal
application under renaming** (`Normalization.RenamingKeeps`): with the identity for
`irreducible`, with the canonical arrangement of AC factors for `irreducibleAC`.  A normal-form
condition on a name or a metavariable is none; every other constraint is one. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.HeadKept (T : GTheory Sig) :
    Constraint Sig → Prop
  | .irreducible (.func f _) => Normalization.RenamingKeeps T.normTerm id f
  | .irreducibleAC (.func f _) => Normalization.RenamingKeeps T.normTerm T.acCanon f
  | .irreducible _ | .irreducibleAC _ => False
  | _ => True

/-- **The sources' cases are at heads where the law holds**: every constraint of a leaf of a case
of `g` is (`Constraint.HeadKept`). -/
def _root_.Tamalean.Core.Refutation.Checker.GraphSource.HeadsKept (T : GTheory Sig)
    (g : GraphSource Sig) : Prop :=
  ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, ∀ c ∈ leaf, c.HeadKept T

/-- **The invariant**: every normal-form condition is on an application of a symbol where the
carrier keeps a normal application under renaming.  It constrains normal-form conditions. -/
def normalHeadsInv (T : GTheory Sig) : LocalInv Sig where
  Good _ c := c.HeadKept T
  mono h _ := h
  cats k := k == .normal
  off {_ c} h := by
    cases c with
    | irreducible p => simp [Constraint.cat] at h
    | irreducibleAC p => simp [Constraint.cat] at h
    | _ => trivial

/-- **A context the invariant holds of has the law at the heads of its normal-form conditions**
(`NormalHeadsKept`). -/
theorem normalHeadsKept_of_holds {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : (normalHeadsInv registry.theory).Holds ctx) : NormalHeadsKept registry ctx :=
  ⟨fun _ _ hc => h _ hc, fun _ _ hc => h _ hc⟩

/-- A substitution keeps the head of a condition up to the arrangement of AC factors. -/
theorem Constraint.headKeptAC_subst {T : GTheory Sig} {p : Sig.GTermPattern}
    (σ : TermMetaId → Sig.GTermPattern) (h : (Constraint.irreducibleAC p).HeadKept T) :
    (Constraint.irreducibleAC (p.subst σ)).HeadKept T := by
  cases p with
  | func f ps => simp only [GTermPattern.subst_func]; exact h
  | _ => exact h.elim

/-- A substitution keeps the head of an application a condition is on. -/
theorem Constraint.headKept_subst {T : GTheory Sig} {p : Sig.GTermPattern}
    (σ : TermMetaId → Sig.GTermPattern) (h : (Constraint.irreducible p).HeadKept T) :
    (Constraint.irreducible (p.subst σ)).HeadKept T := by
  cases p with
  | func f ps => simp only [GTermPattern.subst_func]; exact h
  | _ => exact h.elim

/-- **A renaming keeps the heads.** -/
theorem Constraint.HeadKept.rename {T : GTheory Sig} (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) {c : Constraint Sig} (h : c.HeadKept T) :
    (c.rename σ ρ).HeadKept T := by
  cases c with
  | irreducible p => exact Constraint.headKept_subst σ h
  | irreducibleAC p => exact Constraint.headKeptAC_subst σ h
  | _ => trivial

/-- **The substitution of a definition keeps the heads.** -/
theorem Constraint.HeadKept.substitute {T : GTheory Sig} (x : TermMetaId)
    (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.HeadKept T) :
    (c.substitute T x t).HeadKept T := by
  cases c with
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · exact Constraint.headKept_subst _ h
      · exact h
  | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact Constraint.headKeptAC_subst _ h
      · exact h
  | _ => trivial

/-- **The normal form leaves the heads as they are.** -/
theorem Constraint.HeadKept.toNormal {T : GTheory Sig} {c : Constraint Sig} (h : c.HeadKept T) :
    (c.toNormal T).HeadKept T := by
  unfold Constraint.toNormal
  split
  · exact h
  · cases c <;> exact h

/-- **A condition a table's case writes is at a head where the law holds**, over a carrier with
the law at the heads of its tables' normal-form patterns. -/
theorem Constraint.FromTable.headKept {T : GTheory Sig} (hT : T.TableHeadsKept)
    {c : Constraint Sig} (h : c.FromTable T) : c.HeadKept T := by
  cases c with
  | irreducible q =>
      obtain ⟨V, hV, c, hc, p, hp, θ, rfl⟩ := h
      obtain ⟨f, ps, rfl, hlaw⟩ := hT V hV c hc p hp
      simp only [GTermPattern.subst_func]
      exact hlaw
  | irreducibleAC q => exact h.elim
  | _ => trivial

/-- **Every piece keeps the invariant**, over a carrier with the law at the heads of its tables'
normal-form patterns, where the graph sources' cases keep it: a variant's case writes its
condition at a table's normal-form pattern, a case of a graph source renames a leaf whose
conditions are at such heads, and no other piece writes a normal-form condition. -/
theorem normalHeads_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.TableHeadsKept) {sources : List (GraphSource Sig)}
    (hsrc : ∀ g ∈ sources, g.HeadsKept registry.theory) :
    ∀ p : Piece Sig, p.Keeps registry sources (normalHeadsInv registry.theory) := by
  intro p
  cases p
  case normal c =>
    intro _ _ _ hf _ _ _ d hd
    simp only [Piece.denote, List.mem_singleton] at hd
    subst hd
    cases hf with
    | variant hsplit hc hp =>
        exact Constraint.FromTable.headKept hT
          ⟨_, List.mem_of_find?_eq_some hsplit.2.2.2, _, hc, _, hp, _, rfl⟩
  case imported g n u leaf =>
    intro next ctx _ hf _ _ _ d hd
    obtain ⟨rfl, hg, cs, hcs, hleaf, -, -⟩ := hf
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    exact Constraint.HeadKept.rename _ _ (hsrc g hg _ _ cs hcs leaf hleaf d₀ hd₀)
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps the invariant**: it keeps an application's head, and what it puts in
front is an equation. -/
theorem normalHeads_rewrites (registry : GRuleRegistry Sig) :
    (normalHeadsInv (Sig := Sig) registry.theory).Rewrites registry where
  substitute hf h := by
    refine (normalHeadsInv _).holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact Constraint.HeadKept.substitute _ _ (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        trivial

/-- **Every replacement keeps the invariant**, over a carrier with the law at the heads of its
tables' normal-form patterns: the conditions it adds are a table's case's (`ReplaceFits.tabled`). -/
theorem normalHeads_replaces (registry : GRuleRegistry Sig) (hT : registry.theory.TableHeadsKept) :
    (normalHeadsInv (Sig := Sig) registry.theory).Replaces registry :=
  ⟨fun hf h c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact Constraint.FromTable.headKept hT (hf.tabled c hc)
    · exact h c (List.mem_filter.mp hc).1⟩

/-- **Respelled, the invariant holds**: the normal form leaves a normal-form condition as it is. -/
theorem normalHeads_respells (T : GTheory Sig) :
    (normalHeadsInv (Sig := Sig) T).Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    rcases he with he | he <;> rw [he]
    · exact h c hc
    · exact Constraint.HeadKept.toNormal (h c hc)⟩

/-- **A case of a premise source keeps the invariant**, where the graph sources' cases are at heads
where the law holds: it renames a leaf of the source in front of the context
(`GraphSource.caseAt`), and the renaming and the normal form keep the heads. -/
theorem PremiseImported.normalHeads {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hsrc : ∀ g ∈ sources, g.HeadsKept registry.theory)
    {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c)
    (hctx : (normalHeadsInv registry.theory).Holds ctx) :
    (normalHeadsInv registry.theory).Holds c.2 := by
  obtain ⟨g, hg, n, t, l, u, cs, leaf, -, -, hcs, hleaf, -, rfl⟩ := h
  simp only [GraphSource.caseAt]
  refine (normalHeads_respells registry.theory).respell (Respelled.case _ next _ ctx)
    ((normalHeadsInv _).holds_append hctx fun d hd => ?_)
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  exact Constraint.HeadKept.rename _ _ (hsrc g hg _ _ cs hcs leaf hleaf d₀ hd₀)

/-! ## A decided test of a source table -/

/-- **The heads of the normal-form patterns of the carrier's tables.** -/
def _root_.Tamalean.Core.GTheory.tableNormalHeads (T : GTheory Sig) : List Sig.FunSym :=
  T.variants.flatMap fun V => V.cases.flatMap fun c => c.normal.filterMap fun p => match p with
    | .func f _ => some f
    | _ => none

/-- **The constraint is no normal-form condition, or one `irreducible` on an application of a head
of a normal-form pattern of the carrier's tables** (`GTheory.tableNormalHeads`).  Decided. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.atTableHeadB (T : GTheory Sig) :
    Constraint Sig → Bool
  | .irreducible (.func f _) => decide (f ∈ T.tableNormalHeads)
  | .irreducible _ | .irreducibleAC _ => false
  | _ => true

/-- **A condition at the head of a table's normal-form pattern is at a head where the law holds**,
over a carrier with the law at those heads. -/
theorem Constraint.headKept_of_atTableHeadB {T : GTheory Sig} (hT : T.TableHeadsKept)
    {c : Constraint Sig} (h : c.atTableHeadB T = true) : c.HeadKept T := by
  cases c with
  | irreducible q =>
      cases q with
      | func f ps =>
          simp only [Constraint.atTableHeadB, decide_eq_true_eq, GTheory.tableNormalHeads,
            List.mem_flatMap, List.mem_filterMap] at h
          obtain ⟨V, hV, c, hc, p, hp, hpf⟩ := h
          obtain ⟨g, qs, rfl, hlaw⟩ := hT V hV c hc p hp
          cases hpf
          exact hlaw
      | _ => cases h
  | irreducibleAC q => cases q <;> cases h
  | _ => trivial

/-- **An entry of a source table whose cases' normal-form conditions are at the heads of the
tables' normal-form patterns brings conditions at heads where the law holds**, as a graph source
(`SourceEntry.toGraphSource`), as an action source or a premise source, over a carrier with the
law at those heads.  Decided per table. -/
theorem SourceEntry.headsKept_of_atTableHeadB {T : GTheory Sig} (hT : T.TableHeadsKept)
    {e : SourceEntry Sig} {premise : Option Nat}
    (h : e.cases.all (·.all (·.atTableHeadB T)) = true) :
    (e.toGraphSource premise).HeadsKept T := by
  intro u ctx cs hcs leaf hleaf c hc
  simp only [SourceEntry.toGraphSource] at hcs
  split at hcs
  · cases hcs
    exact Constraint.headKept_of_atTableHeadB hT
      (List.all_eq_true.mp (List.all_eq_true.mp h leaf hleaf) c hc)
  · cases hcs

/-! ## Along the search's moves -/

/-- **An invariant that every piece, the substitution and the replacements keep, that is kept
respelled, and that every case of a premise source keeps, holds at every leaf the search reaches
from a seed it holds of**, where the tables of variants have their laws and the search's moves
supply no name with a prime (`SearchNamesUnprimed`): each move the search takes is one the checker
accepts (`mem_acceptedMoves_pruned`), and none marks a construction node
(`SearchUnmarked.unm_of_mem_acceptedMoves`), so each of its cases is one of the framework's
(`CaseOf.of_unmarked`) or a case of a premise source (`checkReductionFromG_decompositionP`).  The marking of a construction node need not keep the invariant: the search
takes it only in a plan that closes the leaf. -/
theorem SearchReachable.holds {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    {I : LocalInv Sig} (hk : ∀ p : Piece Sig, p.Keeps registry D.graphSources I)
    (hr : I.Rewrites registry) (hp : I.Replaces registry) (hn : I.Respells registry.theory)
    (hprem : ∀ {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig},
      PremiseImported registry D.graphSources next ctx c → I.Holds ctx → I.Holds c.2)
    (hs : SearchNamesUnprimed registry D ctx₀) (hseed : I.Holds ctx₀) {l : OpenLeaf Sig}
    (hl : SearchReachable registry D ctx₀ l) : I.Holds l.ctx := by
  induction hl with
  | root => exact hseed
  | step hl' _ hhead hk' ih =>
      have hm := mem_acceptedMoves_pruned hhead
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hd := dataChecked_of_mem_acceptedMoves hhead
      have hds := Reduction.dataPasses_scope hd.1 (hs _ _ _ _ (hl'.reached hs) hhead) hd.2
      have hc := (List.mem_filter.mp (List.mem_of_getElem? hk')).1
      rcases checkReductionFromG_decompositionP registry ht hds hcs _ hc with h | h
      · exact (h.of_unmarked (SearchUnmarked.unm_of_mem_acceptedMoves hhead)).holds hk hr hp hn ih
      · exact hprem h ih

/-- **The normal-form conditions of a leaf the search reaches are at heads where the carrier keeps
a normal application under renaming** (`NormalHeadsKept`), from a seed without normal-form
conditions, over a carrier with the law at the heads of its tables' normal-form patterns
(`GTheory.TableHeadsKept`), where the graph sources' cases are at such heads
(`GraphSource.HeadsKept`; a case of a premise source renames such a leaf,
`PremiseImported.normalHeads`), the tables have their laws and the search's moves supply no name
with a prime. -/
theorem SearchReachable.normalHeadsKept {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry) (hT : registry.theory.TableHeadsKept)
    (hsrc : ∀ g ∈ D.graphSources, g.HeadsKept registry.theory)
    (hs : SearchNamesUnprimed registry D ctx₀) (h₀ : NoNormalFormCondition ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) : NormalHeadsKept registry l.ctx :=
  normalHeadsKept_of_holds (SearchReachable.holds ht (normalHeads_keeps registry hT hsrc)
    (normalHeads_rewrites registry) (normalHeads_replaces registry hT)
    (normalHeads_respells registry.theory) (fun h hc => h.normalHeads hsrc hc) hs
    (fun c hc => by
      cases c with
      | irreducible p => exact absurd hc (h₀ p).1
      | irreducibleAC p => exact absurd hc (h₀ p).2
      | _ => trivial) hl)

end Tamalean.Core.Refutation.Search
