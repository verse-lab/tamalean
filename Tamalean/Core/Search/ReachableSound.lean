import Tamalean.Core.Proof.Derivations.DerivationSound
import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Engine.Search.Reachable

/-!
# What holds of every leaf the search reaches

The leaves the search reaches (`SearchReachable`) are reached by checked moves: every move
`acceptedMoves` offers is one the checker accepts, with the cases the search's pruning leaves
(`mem_acceptedMoves_pruned`).  Two facts about the leaves follow, which the statement of progress
(`SearchReachable.move_of_unsolved`, in `Completeness.lean`) needs of them:

* **the path of a leaf replays** (`SearchReachable.certificate`): the solved check recovers the
  leaf's certificate from its path (`SolvedForm.certificate`), the source case each chase took,
  because each step of the path is a move the search took, and its case one of the move's pruned
  cases, which are the annotated branches the replay prunes as the search does;
* **every explanation of a certificate records a derivation**, where the model's sources are
  exact (`ExactSources`): the cases a certificate records are those of the sources' refinements
  (`SolvedForm.certificateOf_derivation`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The moves the search takes are checked -/

/-- A single case, pruned as the search prunes: none where the syntactic closer closes it. -/
theorem filter_singleton_pruned (registry : GRuleRegistry Sig) (c : Supply × Ctx Sig) :
    [c].filter (fun br => !prunedCase registry br.2) =
      if prunedCase registry c.2 then [] else [c] := by
  cases h : prunedCase registry c.2 <;> simp [h]

/-- **The substitution move is checked**, with its pruned case. -/
theorem substitutionMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) :
    prunedCases registry refs next ctx m.1 = some m.2 := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · rename_i c hc
    split at hx
    · cases hx
    · cases hx
      simp only [prunedCases, checkReductionFrom, hc, Option.map_some, filter_singleton_pruned]
  · cases hx

/-- **The rewriting move is checked**, with its pruned case. -/
theorem normalizationMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) :
    prunedCases registry refs next ctx m.1 = some m.2 := by
  unfold normalizationMove? at h
  simp only at h
  split at h
  · cases h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · cases hp
  split at hp
  · rename_i c hc
    split at hp
    · cases hp
    · cases hp
      simp only [prunedCases, checkReductionFrom, hc, Option.map_some, filter_singleton_pruned]
  · cases hp

/-- **The solution of an equation in a group is checked**, with its pruned case. -/
theorem groupSolveMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    prunedCases registry refs next ctx m.1 = some m.2 := by
  unfold groupSolveMove? at h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  split at hr
  · split at hr
    · rename_i c hc
      split at hr
      · cases hr
      · cases hr
        simp only [prunedCases, checkReductionFrom, hc, Option.map_some, filter_singleton_pruned]
    · cases hr
  · cases hr

/-- **The evaluation move is checked**, with its pruned cases: the fold keeps a move the checker
accepts, with its cases. -/
theorem evaluationMove?_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) :
    prunedCases registry refs next ctx m.1 = some m.2 := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig))
      (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → prunedCases registry refs next ctx b.1 = some b.2) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry refs next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → prunedCases registry refs next ctx b.1 = some b.2 := by
    intro rs
    induction rs with
    | nil => exact fun best hb => hb
    | cons r rs ih =>
        intro best hb
        refine ih _ fun b hb' => ?_
        dsimp only at hb'
        split at hb'
        · rename_i cases hc
          split at hb'
          · split at hb'
            · cases hb'
              exact hc
            · exact hb b hb'
          · cases hb'
            exact hc
        · exact hb b hb'
  exact key _ none (fun _ h => by cases h) m h

/-- A move of a list that `filterMap` keeps with the search's acceptance (`prunedCasesR`, the
cases kept where they progress or where there are none) is checked, with those cases. -/
theorem mem_filterMap_accept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {next : Supply} {rs : List (Reduction Sig)} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rs.filterMap fun r =>
      match prunedCasesR registry refs D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  obtain ⟨r, -, hr⟩ := List.mem_filterMap.mp h
  split at hr
  · rename_i hc
    cases hr
    exact hc
  · split at hr
    · cases hr
      assumption
    · cases hr
  · cases hr

/-- The moves the bounds deferred are checked, with the cases `accept` keeps. -/
theorem mem_deferredMoves_accept {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next fun r =>
      match prunedCasesR registry refs D next ctx r with
      | some [] => some (r, [])
      | some ctxs => if progresses ctx ctxs rc then some (r, ctxs) else none
      | none => none) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 := by
  unfold deferredMoves at h
  repeat' split at h
  all_goals exact mem_filterMap_accept h

/-- An eager collision the search takes is checked, with the cases it keeps. -/
theorem collisionCases_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx rc : Ctx Sig}
    {next : Supply} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    (h : collisionCases registry refs D next ctx r rc = some cs) :
    prunedCasesR registry refs D next ctx r = some cs := by
  have key : ∀ (b : Bool) (o : Option (List (Supply × Ctx Sig))),
      (if !b then none else
        match o with
        | some [] => some []
        | some cases => if progresses ctx cases rc then some cases else none
        | none => none) = some cs → o = some cs := by
    intro b o h
    cases b
    · simp at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases o with _ | _ | ⟨c, cs'⟩
      · cases h
      · exact h
      · simp only at h
        split at h
        · exact h
        · cases h
  exact key _ _ h

/-- **Every move the search takes is checked**: each move `acceptedMoves` offers comes with the
cases the checker gives it, without those the syntactic closer closes (`prunedCasesR`, or
`prunedCases` for the moves the criteria's data does not read).  The tiers that take a move by a
test of their own (a substitution, a rewriting, a solution in a group) keep its one case unless
the closer closes it, which is what the pruning leaves. -/
theorem mem_acceptedMoves_pruned {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ acceptedMoves registry refs D ctx memo next) :
    prunedCasesR registry refs D next ctx m.1 = some m.2 ∨
      prunedCases registry refs next ctx m.1 = some m.2 := by
  unfold acceptedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact .inr (substitutionMove?_pruned hm')
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact .inr (normalizationMove?_pruned hm')
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.mem_singleton.mp h]
    exact .inl (collisionCases_pruned hcs)
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    left
    split at hr
    · rename_i hp
      cases hr
      rw [List.mem_singleton.mp h]
      exact hp
    · split at hr
      · cases hr
        rwa [List.mem_singleton.mp h]
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    right
    split at hr
    · rename_i hp
      cases hr
      rw [List.mem_singleton.mp h]
      exact hp
    · split at hr
      · cases hr
        rwa [List.mem_singleton.mp h]
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.mem_singleton.mp h]
    exact .inr hcs
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact .inl (mem_filterMap_accept (List.mem_of_mem_filter h))
    · exact .inl (mem_filterMap_accept (List.mem_of_mem_filter h))
  split at h
  · split at h
    · rename_i m' hm'
      rw [List.mem_singleton.mp h]
      exact .inr (groupSolveMove?_pruned hm')
    split at h
    · split at h
      · rename_i m' hm'
        rw [List.mem_singleton.mp h]
        exact .inr (evaluationMove?_pruned hm')
      split at h
      · split at h
        · split at h
          · exact .inl (mem_deferredMoves_accept h)
          · exact .inl (mem_filterMap_accept h)
        · exact .inl (mem_filterMap_accept h)
      · exact .inl (mem_filterMap_accept h)
    · exact .inl (mem_filterMap_accept h)
  · rcases List.mem_append.mp h with h | h
    · left
      split at h <;> exact mem_filterMap_accept h
    · exact .inl (mem_filterMap_accept h)

end Tamalean.Core.Refutation.Search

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
among them. -/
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
    -- the move takes a source case: its cases are `prunedCases`'
    have hp : prunedCases registry refs next ctx r = some cases := by
      rcases mem_acceptedMoves_pruned hm with hp | hp
      · cases r <;> simp only [annotatedBranches, reduceCtorEq] at hb <;> exact hp
      · exact hp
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
    obtain ⟨⟨a, c'⟩, hac, rfl⟩ := Option.map_eq_some_iff.mp hk'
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
        (annotationOf_ok_of_accepted (List.mem_of_mem_head? hhead) hk)

/-- **The solved check recovers the certificate of every leaf the search reaches** from its
path (`SolvedForm.certificate`). -/
theorem SearchReachable.certificate {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l) :
    ∃ cert, SolvedForm.certificate registry refs l = .ok cert :=
  certificateOf_ok_of_pathReplays hl.pathReplays

end Tamalean.Core.Refutation.Search
