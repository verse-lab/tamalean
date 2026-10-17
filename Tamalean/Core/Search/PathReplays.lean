import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Proof.Derivations.DerivationSound

/-!
# The path of a leaf the search reaches replays

The solved check recovers an open leaf's certificate from its path (`SolvedForm.certificate`):
the source case each chase took, which it finds by replaying the step (`annotationOf`), and
`leafFailure` is an error where a step does not replay.  Every move the search takes is checked,
with the cases the search's pruning leaves (`mem_acceptedMoves_pruned`); where the move takes a
source case (`producer`, `producerAt`), the annotated branches are the checker's
(`annotatedBranches_ctx`), so the ones the replay keeps are the move's cases, and the step's is
among them (`annotationOf_ok_of_accepted`).  So the path of every leaf the search reaches replays
(`SearchReachable.pathReplays`), and the check recovers its certificate
(`SearchReachable.certificate`).

And where the model's sources are exact (`ExactSources`), every explanation of a certificate
records a derivation (`SolvedForm.certificateOf_derivation`): it is a case of a refinement of the
sources, and the later steps of the path leave its derivation as it is.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-! ## The path of a leaf replays -/

/-- The context the first step of `rest` is taken at, or the leaf after the last step: the
context the step before `rest` leads to. -/
def childOf (leaf : Ctx Sig) : List (PathStep Sig) → Ctx Sig
  | st :: _ => st.ctx
  | [] => leaf

/-- The second components of the pairs a filter on them keeps are those the filter keeps. -/
theorem map_snd_filter {α β : Type} (p : β → Bool) (l : List (α × β)) :
    (l.filter fun x => p x.2).map (·.2) = (l.map (·.2)).filter p := by
  rw [List.filter_map]
  rfl

/-- One step of the certificate's recursion, with the context the step leads to as `childOf`. -/
theorem certificateOf_cons (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (leaf : Ctx Sig) (st : PathStep Sig)
    (rest : List (PathStep Sig)) :
    certificateOf registry refs leaf (st :: rest) =
      match certificateOf registry refs leaf rest,
          annotationOf registry refs st (childOf leaf rest) with
      | .ok cert, .ok (some e) =>
          .ok { cert with explanations := e.after rest :: cert.explanations }
      | .ok cert, .ok none => .ok cert
      | .error e, _ | _, .error e => .error e := by
  cases rest <;> rfl

/-- **Every step of a path replays**: the replay finds its annotation (`annotationOf`), with the
context it leads to. -/
def PathReplays (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (leaf : Ctx Sig) : List (PathStep Sig) → Prop
  | [] => True
  | st :: rest => (∃ a, annotationOf registry refs st (childOf leaf rest) = .ok a) ∧
      PathReplays registry refs leaf rest

/-- A path every step of which replays gives a certificate. -/
theorem certificateOf_ok_of_pathReplays {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {leaf : Ctx Sig} :
    ∀ {path : List (PathStep Sig)}, PathReplays registry refs leaf path →
      ∃ cert, certificateOf registry refs leaf path = .ok cert
  | [], _ => ⟨{}, rfl⟩
  | st :: rest, ⟨⟨a, ha⟩, hrest⟩ => by
      obtain ⟨cert, hc⟩ := certificateOf_ok_of_pathReplays hrest
      rw [certificateOf_cons, hc, ha]
      cases a
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- A path with a step at its end replays where the path replays up to the context of that step,
and the step replays with the leaf it leads to. -/
theorem pathReplays_append_singleton {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {leaf : Ctx Sig} {st : PathStep Sig} :
    ∀ {p : List (PathStep Sig)}, PathReplays registry refs st.ctx p →
      (∃ a, annotationOf registry refs st leaf = .ok a) →
      PathReplays registry refs leaf (p ++ [st])
  | [], _, ha => ⟨ha, trivial⟩
  | s :: p, ⟨hs, hp⟩, ha => by
      refine ⟨?_, pathReplays_append_singleton hp ha⟩
      cases p with
      | nil => exact hs
      | cons s' p => exact hs

/-- **A step of a path the search takes replays**: its move is one `acceptedMoves` offers, whose
cases are the checker's pruned cases (`mem_acceptedMoves_pruned`); where the move takes a source
case (`producer`, `producerAt`), the annotated branches are the checker's
(`annotatedBranches_ctx`), so the ones the replay keeps are the move's cases, and the step's is
among them, the context it leads to. -/
theorem annotationOf_ok_of_accepted {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    {k n : Nat} {c : Supply × Ctx Sig}
    (hm : (r, cases) ∈ acceptedMoves registry refs D ctx memo next) (hk : cases[k]? = some c) :
    ∃ a, annotationOf registry refs ⟨next, ctx, r, k, n⟩ c.2 = .ok a := by
  unfold annotationOf
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i brs hb
    -- the move takes a source case: its cases are `prunedCases'`, which the checker over the
    -- traces the criteria keep sends there
    have hp : prunedCases registry refs next ctx r = some cases := by
      have := mem_acceptedMoves_pruned hm
      cases r <;> simp only [annotatedBranches, reduceCtorEq] at hb <;> exact this
    obtain ⟨full, hfull, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hctx := annotatedBranches_ctx registry refs next ctx r brs hb
    rw [hfull, Option.map_some, Option.some.injEq] at hctx
    have hkept : (brs.filter fun br => !prunedCase registry br.2).map (·.2) =
        (full.filter fun br => !prunedCase registry br.2).map (·.2) := by
      have h1 := map_snd_filter (fun x => !prunedCase registry x) brs
      have h2 := map_snd_filter (fun x => !prunedCase registry x) full
      rw [h1, h2, ← hctx]
      rfl
    have hk' : ((brs.filter fun br => !prunedCase registry br.2).map (·.2))[k]? = some c.2 := by
      rw [hkept, List.getElem?_map, hk]
      rfl
    rw [List.getElem?_map] at hk'
    obtain ⟨⟨a, c'⟩, hac, hc'⟩ := Option.map_eq_some_iff.mp hk'
    cases hc'
    rw [hac]
    exact ⟨some a, by simp⟩

/-! ## The explanations record derivations -/

/-- The later steps of a path leave an explanation's derivation as it is. -/
theorem Explanation.after_derivation (e : Explanation Sig) (later : List (PathStep Sig)) :
    (e.after later).case.derivation = e.case.derivation := by
  unfold Explanation.after
  induction later generalizing e with
  | nil => rfl
  | cons st later ih =>
      rw [List.foldl_cons, ih]
      split <;> rfl

/-- **An explanation a step of a path adds records a derivation**, where the model's sources are
exact: it is a case of a refinement of the source set the query resolves to. -/
theorem annotationOf_derivation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} [hx : ExactSources refs] {st : PathStep Sig}
    {child : Ctx Sig} {e : Explanation Sig}
    (h : annotationOf registry refs st child = .ok (some e)) : e.case.derivation.isSome = true := by
  unfold annotationOf at h
  split at h
  · cases h
  rename_i brs hb
  have hmem : ∀ br ∈ brs, br.1.case.derivation.isSome = true := by
    have hcases : ∀ (next : Supply) (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId),
        explainedCases registry refs next ctx F slot = some brs →
        ∀ br ∈ brs, br.1.case.derivation.isSome = true := by
      intro next ctx F slot hc br hbr
      unfold explainedCases at hc
      split at hc
      · rename_i refined hr
        obtain ⟨cases, hcs, rfl⟩ := Option.map_eq_some_iff.mp hc
        simp only [refinedSourceBranchesA, List.mem_map] at hbr
        obtain ⟨c, hc, rfl⟩ := hbr
        have hex := GRuleRegistry.resolveSources_exact registry hx.exact F refined (by rw [hr]; rfl)
        obtain ⟨d, hd, -⟩ := hex next _ cases hcs c hc
        simp [hd]
      · cases hc
    cases hst : st.move <;> rw [hst] at hb <;> simp only [annotatedBranches, reduceCtorEq] at hb
    · split at hb
      · exact hcases _ _ _ _ hb
      · cases hb
    · split at hb
      · exact hcases _ _ _ _ hb
      · cases hb
  dsimp only at h
  split at h
  · rename_i a c' hk
    split at h
    · cases h
      exact hmem _ (List.mem_of_mem_filter (List.mem_of_getElem? hk))
    · cases h
  · cases h

/-- **Every explanation of a certificate records a derivation**, where the model's sources are
exact (`ExactSources`): the explanations are those of the path's steps, each a case of a
refinement of the sources, which the later steps leave with its derivation. -/
theorem certificateOf_derivation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} [ExactSources refs] {leaf : Ctx Sig} :
    ∀ {path : List (PathStep Sig)} {cert : Certificate Sig},
      certificateOf registry refs leaf path = .ok cert →
      ∀ e ∈ cert.explanations, e.case.derivation.isSome = true
  | [], cert, h, e, he => by
      cases h
      cases he
  | st :: rest, cert, h, e, he => by
      rw [certificateOf_cons] at h
      split at h
      · rename_i cert' e' hc ha
        cases h
        rcases List.mem_cons.mp he with rfl | he
        · rw [Explanation.after_derivation]
          exact annotationOf_derivation ha
        · exact certificateOf_derivation hc e he
      · rename_i cert' hc ha
        cases h
        exact certificateOf_derivation hc e he
      · cases h
      · cases h

end Tamalean.Core.Refutation.SolvedForm

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-- **The path of a leaf the search reaches replays**, step by step. -/
theorem SearchReachable.pathReplays {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) :
    PathReplays registry refs l.ctx l.path := by
  induction hl with
  | root => trivial
  | step _ _ hhead hk ih =>
      exact pathReplays_append_singleton ih
        (annotationOf_ok_of_accepted (List.mem_of_head? hhead) hk)

/-- **The solved check recovers the certificate of every leaf the search reaches** from its
path (`SolvedForm.certificate`). -/
theorem SearchReachable.certificate {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) :
    ∃ cert, SolvedForm.certificate registry refs l = .ok cert :=
  certificateOf_ok_of_pathReplays hl.pathReplays

end Tamalean.Core.Refutation.Search
