module

public import Tamalean.Core.Search.CaseNamesSteps
public import Tamalean.Core.Search.SearchNamesFrom
public import Tamalean.Core.Search.Invariant.SplitRecordsKept
import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# No move brings back a recorded split's metavariable

The recorded splits by variants hold at every leaf the search reaches where no move brings in a
free metavariable of a record that its context does not have free (`SplitMoves.fresh`,
`SearchReachable.splitsHeld_of_fresh`).  This file proves that hypothesis from two facts about
names.

* **The records name metavariables below the leaf's supply** (`SearchReachable.recordsBelow`): a
  split records the sides of an equation of its context, a substitution rewrites a record with a
  term of its context, and the context's free metavariables are below its supply
  (`SearchReachable.bounds`); the supply only grows (`CaseFrom`).
* **A case brings in no free name below its context's supply that the context lacks**
  (`checkReductionFromG_caseFrom`), where the move's data mention only metavariables the context
  has free (`Reduction.NamesFrom`) and the data's graph sources bring in no such name
  (`GraphCasesFrom`).

So a record's metavariable that the leaf does not have free is below the supply, and a case does
not bring it in (`SplitMoves.fresh_of_names`); every recorded split holds at every leaf
(`SearchReachable.splitsHeld_of_names`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The recorded splits of the leaf name only metavariables below its supply.** -/
def RecordsBelow (l : OpenLeaf Sig) : Prop :=
  ∀ lr ∈ l.memo.variantSplit, ∀ m, m ∈ lr.1.metas ∨ m ∈ lr.2.metas →
    m.val < l.next.term

/-- A metavariable a context has free is below a supply that bounds it. -/
theorem CtxFree.lt_of_bounds {next : Supply} {ctx : Ctx Sig} (hb : next.Bounds ctx)
    {m : TermMetaId} (h : CtxFree ctx m) : m.val < next.term := by
  obtain ⟨c, hc, hm⟩ := h
  exact hb.term_lt hc (Constraint.mem_termMetas_of_mem_freeMetas hm)

/-- **The cases of a move the search's model takes are cases the checker accepts**, those its
pruning keeps. -/
theorem SearchMove.mem_cases {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
    (hmove : SearchMove registry D l (r, cs)) (hc : c ∈ cs) :
    ∃ cs', checkReductionFromG registry D l.next l.ctx r = some cs' ∧ c ∈ cs' := by
  have hp : prunedCasesR registry D l.next l.ctx r = some cs :=
    hmove.elim (fun h => mem_acceptedMoves_pruned h) (fun h => h.pruned)
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨cs', hcs, (List.mem_filter.mp hc).1⟩

section Fresh

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}

/-- **What the moves' data say of names**: at every leaf the search reaches, the data of every
move it may take mention only metavariables the leaf has free, and an instance binds every binder
(`Reduction.NamesFrom`). -/
def MovesNamesFrom (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx₀ : Ctx Sig) :
    Prop :=
  ∀ {l : OpenLeaf Sig} {m : Reduction Sig × List (Supply × Ctx Sig)},
    SearchReachable registry D ctx₀ l → SearchMove registry D l m → m.1.NamesFrom l.ctx

/-- A case of a move the search takes brings in no name below the supply that its leaf lacks, and
its supply is at least the leaf's (`checkReductionFromG_caseFrom`). -/
theorem SearchMove.caseFrom (hg : GraphCasesFrom registry D) (hn : MovesNamesFrom registry D ctx₀)
    {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
    (hl : SearchReachable registry D ctx₀ l) (hmove : SearchMove registry D l (r, cs))
    (hc : c ∈ cs) : CaseFrom l.next l.ctx c := by
  obtain ⟨cs', hcs, hc'⟩ := SearchMove.mem_cases hmove hc
  exact checkReductionFromG_caseFrom D hg (hn hl hmove) hcs c hc'

/-- **The records a case of a move writes name only metavariables below the leaf's supply**, where
the records before it do: a split records the sides of its equation, which the leaf has free, and
a substitution rewrites a record with a term of the leaf (`SubstituteFits.read`). -/
theorem recordsAfter_below (hn : MovesNamesFrom registry D ctx₀) {l : OpenLeaf Sig}
    {r : Reduction Sig} {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
    (hl : SearchReachable registry D ctx₀ l) (hmove : SearchMove registry D l (r, cs))
    (hc : c ∈ cs) (ih : RecordsBelow l) :
    ∀ lr ∈ splitsAfter registry.theory r l.memo.variantSplit, ∀ m,
      m ∈ lr.1.metas ∨ m ∈ lr.2.metas → m.val < l.next.term := by
  have hb := hl.bounds
  intro lr hlr m hm
  cases r with
  | variants a b =>
      rcases List.mem_cons.mp hlr with rfl | hlr
      · have hab := hn hl hmove
        rcases hm with hm | hm
        · exact CtxFree.lt_of_bounds hb (hab.1 m hm)
        · exact CtxFree.lt_of_bounds hb (hab.2 m hm)
      · exact ih lr hlr m hm
  | substitute x t pos =>
      obtain ⟨lr₀, hlr₀, rfl⟩ :=
        List.mem_map.mp (mem_map_of_mem_filterMap_splitPairSubst? hlr)
      obtain ⟨X, hf, -⟩ := substitute_case hmove hc
      by_cases hdef : definesAt x t (.atom true (.mEq lr₀.1 lr₀.2)) = true
      · have he : splitPairSubst registry.theory x t lr₀ = lr₀ := by
          simp [splitPairSubst, hdef]
        rw [he] at hm
        exact ih lr₀ hlr₀ m hm
      · have hdef' : definesAt x t (.atom true (.mEq lr₀.1 lr₀.2)) = false := by
          simpa using hdef
        obtain ⟨h1, h2⟩ := mem_metas_splitPairSubst (T := registry.theory) (l := lr₀.1)
          (r := lr₀.2) hdef' (m := m)
        have hsub : ∀ p : Sig.GTermPattern, m ∈ (p.subst (substAt x t)).metas →
            m ∈ p.metas ∨ m ∈ t.metas := by
          intro p hp
          obtain ⟨z, hz, hmz⟩ := GTermPattern.mem_metas_subst_of _ p hp
          rcases mem_metas_substAt hmz with hmz | rfl
          · exact .inr hmz
          · exact .inl hz
        have hm' : m ∈ lr₀.1.metas ∨ m ∈ lr₀.2.metas ∨ m ∈ t.metas := by
          rcases hm with hm | hm
          · rcases hsub _ (h1 hm) with hm | hm
            · exact .inl hm
            · exact .inr (.inr hm)
          · rcases hsub _ (h2 hm) with hm | hm
            · exact .inr (.inl hm)
            · exact .inr (.inr hm)
        rcases hm' with hm | hm | hm
        · exact ih lr₀ hlr₀ m (.inl hm)
        · exact ih lr₀ hlr₀ m (.inr hm)
        · exact CtxFree.lt_of_bounds hb (hf.read (.inr hm))
  | _ => exact ih lr hlr m hm

/-- **The recorded splits of every leaf the search reaches name only metavariables below its
supply**, where the moves' data mention only metavariables their leaf has free and the data's
graph sources bring in no name below the supply that the using context lacks: the root records
none, a move's records are below the leaf's supply (`recordsAfter_below`), and the case's supply
is at least the leaf's (`SearchMove.caseFrom`). -/
theorem SearchReachable.recordsBelow (hg : GraphCasesFrom registry D)
    (hn : MovesNamesFrom registry D ctx₀) {l : OpenLeaf Sig}
    (hl : SearchReachable registry D ctx₀ l) : RecordsBelow l := by
  induction hl with
  | root => intro lr hlr; cases hlr
  | step hl hmem hk ih =>
      have hmove : SearchMove registry D _ _ := .inl hmem
      have hc := List.mem_of_getElem? hk
      intro lr hlr m hm
      rw [Memo.atCase_step_variantSplit] at hlr
      exact Nat.lt_of_lt_of_le (recordsAfter_below hn hl hmove hc ih lr hlr m hm)
        (SearchMove.caseFrom hg hn hl hmove hc).1
  | substitute hl hround hk ih =>
      have hmove : SearchMove registry D _ _ := .inr hround
      have hc := List.mem_of_getElem? hk
      intro lr hlr m hm
      rw [Memo.atCase_step_variantSplit] at hlr
      exact Nat.lt_of_lt_of_le (recordsAfter_below hn hl hmove hc ih lr hlr m hm)
        (SearchMove.caseFrom hg hn hl hmove hc).1

/-- **No case of a move brings in a recorded split's metavariable that its leaf does not have
free** (`SplitMoves.fresh`), where the moves' data mention only metavariables their leaf has free
and the data's graph sources bring in no name below the supply that the using context lacks: the
metavariable is below the leaf's supply (`SearchReachable.recordsBelow`), and a case has free
below the supply only what the leaf has free (`SearchMove.caseFrom`). -/
theorem SplitMoves.fresh_of_names (hg : GraphCasesFrom registry D)
    (hn : MovesNamesFrom registry D ctx₀) {l : OpenLeaf Sig} {r : Reduction Sig}
    {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
    (hl : SearchReachable registry D ctx₀ l) (hmove : SearchMove registry D l (r, cs))
    (hc : c ∈ cs) : RecordMetasKept l.memo.variantSplit l.ctx c.2 := by
  intro lr hlr m hm hnot d hd hmd
  have hlt := hl.recordsBelow hg hn lr hlr m hm
  obtain ⟨e, he, hme⟩ := (SearchMove.caseFrom hg hn hl hmove hc).2 d hd m hmd hlt
  exact hnot e he hme

/-- **Every recorded split holds at every leaf the search reaches**, where the moves' data
mention only metavariables their leaf has free (`MovesNamesFrom`) and the data's graph sources
bring in no name below the supply that the using context lacks (`GraphCasesFrom`, which data
without graph sources have, `GraphCasesFrom.of_nil`): no move brings back a record's
metavariable (`SplitMoves.fresh_of_names`), and the substitution and the replacements keep the
records (`SearchReachable.splitsHeld_of_fresh`). -/
theorem SearchReachable.splitsHeld_of_names (ht : TableLaws registry)
    (hs : SearchNamesUnprimed registry D ctx₀) (hg : GraphCasesFrom registry D)
    (hn : MovesNamesFrom registry D ctx₀) {l : OpenLeaf Sig}
    (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit :=
  hl.splitsHeld_of_fresh ht hs (fun hl' hmove hc => SplitMoves.fresh_of_names hg hn hl' hmove hc)

/-- **Every recorded split holds at every leaf the search reaches**, over a carrier whose normal
forms invent no name and that has the shape law, where every leaf the search reaches passes the
scope's tests, the saturation's instances bind every binder (`SaturationBinds`), and the data's
graph sources bring in no name below the supply that the using context lacks (`GraphCasesFrom`):
the moves' data mention only metavariables their leaf has free (`SearchMove.namesFrom`). -/
theorem SearchReachable.splitsHeld_of_binds (ht : TableLaws registry)
    (hs : SearchNamesUnprimed registry D ctx₀) (hg : GraphCasesFrom registry D)
    (hK : registry.theory.NamesKept) (hlaw : registry.theory.ShapeLaw)
    (hb : SaturationBinds registry D ctx₀)
    (hscope : ∀ {l : OpenLeaf Sig}, SearchReachable registry D ctx₀ l →
      Passes ShapeTest.scope l.ctx)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit :=
  hl.splitsHeld_of_names ht hs hg
    (fun hl' hmove => SearchMove.namesFrom hK hlaw hb hl' (hscope hl') hmove)

end Fresh

end Tamalean.Core.Refutation.Search
