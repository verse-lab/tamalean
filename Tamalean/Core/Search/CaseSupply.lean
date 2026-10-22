import Tamalean.Engine.Search.Reachable
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Checker.NormalizeSound

/-!
# Every case of a checked reduction is bounded by its supply

A reduction takes its new names from the supply of its context, and gives each case the supply
raised above what the case adds (`Supply.case`), or the context's supply where it rewrites the
context (`substitute`, `normalize`).  So where the supply bounds the context (`Supply.Bounds`:
every metavariable and every slot of the context is below it), it bounds every case
(`checkReductionFromR_bounds`), not only the one a trace realizes, as the soundness theorems
state it.  The search's leaves and a plan's carry such supplies (`Search.SearchReachable.bounds`,
in `ReachedSound.lean`), which the contexts the checker reaches ask of their reductions
(`Search.Reached`).

One lemma per checker: almost every case is `next.case X ctx` for the context `ctx` and its
supply `next` (`CasesOf`); the rewritings have their own bound lemmas.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **Every case puts constraints in front of the context, with the supply raised above
them.** -/
def CasesOf (next : Supply) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c = next.case X ctx

theorem CasesOf.case {next : Supply} {ctx X : Ctx Sig} : CasesOf next ctx [next.case X ctx] :=
  fun _ hc => ⟨X, List.mem_singleton.mp hc⟩

theorem CasesOf.nil {next : Supply} {ctx : Ctx Sig} : CasesOf next ctx [] := nofun

theorem CasesOf.append {next : Supply} {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : CasesOf next ctx A) (hB : CasesOf next ctx B) : CasesOf next ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every case of a reduction is bounded by its supply.** -/
def CasesBounded (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, c.1.Bounds c.2

theorem CasesOf.bounded {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : CasesOf next ctx cases) (hnext : next.Bounds ctx) : CasesBounded cases := by
  intro c hc
  obtain ⟨X, rfl⟩ := h c hc
  exact hnext.case X

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_cases [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    CasesOf next ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl⟩

theorem nodeActionBranches_cases (n : Node Sig) (A : GActionPattern Sig) :
    CasesOf next ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl⟩

theorem producerBranches_cases [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    CasesOf next ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl⟩

theorem solvePremiseBranches_cases [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    CasesOf next ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl⟩

theorem producerCases_cases [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    CasesOf next ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl⟩
    · exact producerBranches_cases registry refs F slot
  · exact producerBranches_cases registry refs F slot

theorem freshUnique_cases [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : CasesOf next ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

/-- **The one case of the normal-form condition of a construction node**: the context with one
normal-form condition in front, strict or up to the arrangement of AC factors, over a carrier with
a table of variants. -/
theorem checkConstructionNormalReduction_eq_some {registry : GRuleRegistry Sig}
    {syms symsAC : List Sig.FunSym} {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (h : checkConstructionNormalReduction registry syms symsAC next ctx s = some cases) :
    registry.theory.variants ≠ [] ∧ ∃ p, cases = [next.case [.irreducible p] ctx] ∨
      cases = [next.case [.irreducibleAC p] ctx] := by
  unfold checkConstructionNormalReduction at h
  split at h
  · cases h
  rename_i hv
  refine ⟨fun h' => hv (by simp [h']), ?_⟩
  cases hc : constructionNormalAt? registry syms symsAC ctx s with
  | none => rw [hc] at h; cases h
  | some c =>
      rw [hc] at h
      cases h
      unfold constructionNormalAt? at hc
      obtain ⟨d, -, hdc⟩ := List.exists_of_findSome?_eq_some hc
      cases d with
      | node t n =>
          simp only at hdc
          split at hdc
          · cases hsym : constructionSymbol? (syms ++ symsAC) n.rule.rule with
            | none => rw [hsym] at hdc; cases hdc
            | some g =>
                rw [hsym] at hdc
                simp only at hdc
                split at hdc
                · cases hdc
                  unfold constructionCondition
                  split
                  · exact ⟨_, .inl rfl⟩
                  · exact ⟨_, .inr rfl⟩
                · cases hdc
          · cases hdc
      | _ => simp at hdc

theorem constructionNormal_cases {syms symsAC : List Sig.FunSym} {s : TimeMetaId}
    (h : checkConstructionNormalReduction registry syms symsAC next ctx s = some cases) :
    CasesOf next ctx cases := by
  unfold checkConstructionNormalReduction at h
  split at h
  · cases h
  · cases hc : constructionNormalAt? registry syms symsAC ctx s with
    | none => rw [hc] at h; cases h
    | some c =>
        rw [hc] at h
        cases h
        exact CasesOf.case
theorem splitEq_cases {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : CasesOf next ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem consumerCollide_cases [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    CasesOf next ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem splitAtoms_cases {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : CasesOf next ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, rfl⟩
  · cases h

theorem instantiate_cases {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    CasesOf next ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals first | exact CasesOf.nil | exact CasesOf.case

theorem openExistsMsg_cases {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : CasesOf next ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  exact CasesOf.case

theorem kuLog_cases [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : CasesOf next ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem kuFact_cases [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : CasesOf next ctx cases := by
  unfold checkKuFactReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem producer_cases [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : CasesOf next ctx cases :=
        by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_cases registry refs F _
  · cases h

theorem producerAt_cases [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    CasesOf next ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_cases registry refs F _
  · cases h

theorem openExistsAction_cases {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : CasesOf next ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem decomposeFormula_cases {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : CasesOf next ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals (try cases h)
  · exact CasesOf.case
  · exact CasesOf.append (CasesOf.case) (CasesOf.case)

theorem rewriteObserved_cases {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    CasesOf next ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem rewriteFact_cases {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : CasesOf next ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem decomposeTermEq_cases {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    CasesOf next ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem openExistsFormula_cases {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : CasesOf next ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem chainUnique_cases [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    CasesOf next ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem nodeEq_cases {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : CasesOf next ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact CasesOf.case
  · exact CasesOf.nil

theorem solvePremise_cases [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    CasesOf next ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact CasesOf.case
  · exact solvePremiseBranches_cases registry _ _ _

theorem edgeUnique_cases {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : CasesOf next ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact CasesOf.nil | exact CasesOf.case

theorem solveAction_cases [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : CasesOf next ctx cases :=
        by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_cases registry _ _
  · exact actionOriginBranches_cases registry _ _

theorem splitNotBefore_cases {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : CasesOf next ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact CasesOf.append (CasesOf.case) (CasesOf.case)
  · cases h

theorem chainStep_cases [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    CasesOf next ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine CasesOf.append ?_ ?_
  · split
    · exact CasesOf.case
    · exact CasesOf.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl⟩
      · cases hP
    · cases hlr

theorem variants_cases {l r : Sig.GTermPattern}
    (h : checkVariantsReduction registry next ctx l r = some cases) : CasesOf next ctx cases := by
  unfold checkVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨_, rfl⟩

theorem irreducibleEq_cases {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    CasesOf next ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem kuImplicit_cases {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    CasesOf next ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem kuUnion_cases {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    CasesOf next ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact CasesOf.case

theorem kuUnique_cases {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    CasesOf next ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact CasesOf.case
  · cases h

theorem kdUnique_cases {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    CasesOf next ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact CasesOf.case
  · cases h

theorem kdBeforeKu_cases {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    CasesOf next ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact CasesOf.case


theorem dropCase_bounded {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    (X : Ctx Sig) (keep : Constraint Sig → Bool) :
    (next.case X (ctx.filter keep)).1.Bounds (next.case X (ctx.filter keep)).2 :=
  (hnext.of_subset fun _ hc => (List.mem_filter.mp hc).1).case X

theorem solveFor_bounded {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hnext : next.Bounds ctx) (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesBounded cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact dropCase_bounded hnext _ _
  · cases h

theorem defVariants_bounded {x : TermMetaId} {t : Sig.GTermPattern} (hnext : next.Bounds ctx)
    (h : checkDefVariantsReduction registry next ctx x t = some cases) : CasesBounded cases := by
  unfold checkDefVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact dropCase_bounded hnext _ _

theorem sortVariants_bounded {c : GTermCondition Sig.toGTermSignature} (hnext : next.Bounds ctx)
    (h : checkSortVariantsReduction registry next ctx c = some cases) : CasesBounded cases := by
  unfold checkSortVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact dropCase_bounded hnext _ _

theorem tableSolveActionCases?_cases [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    CasesOf next ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, -, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · cases hu
      intro c hc
      obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl⟩
    · cases hu
  · cases h

end Checkers

/-- **Every case of a reduction is bounded by its supply**, where the context's supply bounds
the context. -/
theorem checkReductionFrom_bounds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesBounded cases := by
  cases r with
  | producer F => exact (producer_cases registry refs h).bounded hnext
  | producerAt F slot => exact (producerAt_cases registry refs h).bounded hnext
  | substitute x t => exact fun c hc => (substitute_bounds hnext h c hc).2.2
  | solveFor l r x t => exact solveFor_bounded registry hnext h
  | defVariants x t => exact defVariants_bounded registry hnext h
  | sortVariants c => exact sortVariants_bounded registry hnext h
  | normalize p q => exact fun c hc => (normalize_bounds hnext h c hc).2.2
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_cases registry h).bounded hnext
  | openExistsAction φ => exact (openExistsAction_cases h).bounded hnext
  | decomposeFormula φ => exact (decomposeFormula_cases h).bounded hnext
  | rewriteObserved A src dst => exact (rewriteObserved_cases h).bounded hnext
  | rewriteFact F src dst => exact (rewriteFact_cases h).bounded hnext
  | decomposeTermEq l r => exact (decomposeTermEq_cases registry h).bounded hnext
  | openExistsFormula φ => exact (openExistsFormula_cases h).bounded hnext
  | chainUnique A n chain off => exact (chainUnique_cases registry h).bounded hnext
  | splitEq a b => exact (splitEq_cases h).bounded hnext
  | consumerCollide n chain off => exact (consumerCollide_cases registry h).bounded hnext
  | splitAtoms l r => exact (splitAtoms_cases registry h).bounded hnext
  | instantiate φ σ ρ => exact (instantiate_cases registry h).bounded hnext
  | openExistsMsg φ => exact (openExistsMsg_cases h).bounded hnext
  | kuLog t s => exact (kuLog_cases registry h).bounded hnext
  | kuFact t j => exact (kuFact_cases registry h).bounded hnext
  | splitNotBefore i j => exact (splitNotBefore_cases h).bounded hnext
  | nodeEq s t => exact (nodeEq_cases h).bounded hnext
  | solvePremise t l => exact (solvePremise_cases registry h).bounded hnext
  | edgeUnique e₁ e₂ => exact (edgeUnique_cases h).bounded hnext
  | solveAction s A => exact (solveAction_cases registry h).bounded hnext
  | variants l r => exact (variants_cases registry h).bounded hnext
  | irreducibleEq l r p q => exact (irreducibleEq_cases registry h).bounded hnext
  | chainStep s k t l => exact (chainStep_cases registry h).bounded hnext

/-- **Every case of a reduction over the traces the criteria keep is bounded by its supply**,
where the context's supply bounds the context. -/
theorem checkReductionFromR_bounds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx) (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesBounded cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_cases registry h).bounded hnext
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_cases registry hi).bounded hnext
  | kuUnique t i j => exact (kuUnique_cases registry h).bounded hnext
  | kdUnique t i j => exact (kdUnique_cases registry h).bounded hnext
  | kdBeforeKu t i j => exact (kdBeforeKu_cases registry h).bounded hnext
  | constructionNormal s => exact (constructionNormal_cases registry h).bounded hnext
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_cases registry h).bounded hnext
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_cases registry hi).bounded hnext
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_bounds registry refs hnext h

/-- The cases a list of graph sources gives at an action are cases of the context. -/
theorem graphActionCases?_cases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {S : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId}
    {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)}
    (h : graphActionCases? registry S next ctx s A = some cases) : CasesOf next ctx cases := by
  unfold graphActionCases? at h
  split at h
  · cases h
  split at h
  · obtain ⟨g, -, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold GraphSource.casesAt? at hu
    split at hu
    · split at hu
      · cases hu
        intro c hc
        obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
        exact ⟨_, rfl⟩
      · cases hu
    · cases hu
  · cases h

/-- The cases a list of graph sources gives at a premise are cases of the context. -/
theorem graphPremiseCases?_cases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {S : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {t : TimeMetaId} {l : Nat}
    {cases : List (Supply × Ctx Sig)}
    (h : graphPremiseCases? registry S next ctx t l = some cases) : CasesOf next ctx cases := by
  unfold graphPremiseCases? at h
  split at h
  · cases h
  split at h
  · obtain ⟨g, -, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold GraphSource.casesAt? at hu
    split at hu
    · split at hu
      · cases hu
        intro c hc
        obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
        exact ⟨_, rfl⟩
      · cases hu
    · cases hu
  · cases h

/-- **Every case of a plan's reduction is bounded by its supply** (`checkReductionFromG`, the
data's graph sources first, as the search reads them too), where the context's supply bounds the
context. -/
theorem checkReductionFromG_bounds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx) (h : checkReductionFromG registry refs D next ctx r = some cases) :
    CasesBounded cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG] at h
      cases hg : graphActionCases? registry D.graphSources next ctx s A with
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact checkReductionFromR_bounds registry refs D hnext h
      | some x =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact (graphActionCases?_cases registry hg).bounded hnext
  | solvePremise t l =>
      simp only [checkReductionFromG] at h
      cases hg : graphPremiseCases? registry D.graphSources next ctx t l with
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact checkReductionFromR_bounds registry refs D hnext h
      | some x =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact (graphPremiseCases?_cases registry hg).bounded hnext
  | _ =>
      simp only [checkReductionFromG] at h
      exact checkReductionFromR_bounds registry refs D hnext h

end Tamalean.Core.Refutation.Checker
