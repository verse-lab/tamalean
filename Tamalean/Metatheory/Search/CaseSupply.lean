module

import Tamalean.Metatheory.Proof.Sources.CaseSupplySound
import Tamalean.Engine.Search.Reachable
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSlotSound
public import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
public import Mathlib.Data.Finset.Basic

/-!
# Every case of a checked reduction is bounded by its supply

A reduction takes its new names from the supply of its context, and gives each case the supply
raised above what the case adds (`Supply.case`), or the context's supply where it rewrites the
context (`substitute`).  So where the supply bounds the context (`Supply.Bounds`:
every metavariable and every slot of the context is below it), it bounds every case
(`checkReductionFromR_bounds`), not only the one a trace realizes, as the soundness theorems
state it.  The search's leaves and a plan's carry such supplies (`Search.SearchReachable.bounds`,
in `ReachedSound.lean`), which the contexts the checker reaches ask of their reductions
(`Search.Reached`).

One lemma per checker: almost every case is `next.case registry.theory X ctx` for the context
`ctx` and its supply `next` (`CasesOf`); the substitution has its own bound lemma.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every case puts constraints in front of the context, with the supply raised above
them.** -/
@[expose] def CasesOf (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig)
    (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c = next.case T X ctx

theorem CasesOf.case {T : GTheory Sig} {next : Supply} {ctx X : Ctx Sig} :
    CasesOf T next ctx [next.case T X ctx] :=
  fun _ hc => ⟨X, List.mem_singleton.mp hc⟩

theorem CasesOf.nil {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig} : CasesOf T next ctx [] :=
  nofun

theorem CasesOf.append {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    {A B : List (Supply × Ctx Sig)} (hA : CasesOf T next ctx A) (hB : CasesOf T next ctx B) :
    CasesOf T next ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **A case with the normal-form condition of the node inserted at a slot is a case of the
context**: the condition is one more constraint in front (`withConstructionNormal`). -/
theorem CasesOf.map_withConstructionNormal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)} (h : CasesOf registry.theory next ctx cases)
    (syms : List Sig.FunSym) (s : TimeMetaId) :
    CasesOf registry.theory next ctx (cases.map (withConstructionNormal registry syms s)) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨X, rfl⟩ := h c₀ hc₀
  unfold withConstructionNormal
  split
  · rename_i d _
    refine ⟨d :: X, ?_⟩
    have h1 : ctxTermCeil (d :: X) = max (ctxTermCeil [d]) (ctxTermCeil X) :=
      ctxTermCeil_append [d] X
    have h2 : ctxSlotCeil (d :: X) = max (ctxSlotCeil [d]) (ctxSlotCeil X) :=
      ctxSlotCeil_append [d] X
    refine Prod.ext ?_ (by simp [Supply.case])
    show Supply.mk _ _ = Supply.mk _ _
    rw [h1, h2]
    simp only [Supply.case, Supply.over, Supply.mk.injEq]
    omega
  · exact ⟨X, rfl⟩

/-- **Every case of a reduction is bounded by its supply.** -/
@[expose] def CasesBounded (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, c.1.Bounds c.2

theorem CasesOf.bounded {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    {cases : List (Supply × Ctx Sig)} (h : CasesOf T next ctx cases) (hnext : next.Bounds ctx) :
    CasesBounded cases := by
  intro c hc
  obtain ⟨X, rfl⟩ := h c hc
  exact hnext.case T X

section Checkers

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem actionOriginBranches_cases [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    CasesOf registry.theory next ctx
      (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl⟩

theorem nodeActionBranches_cases (n : Node Sig) (A : GActionPattern Sig) :
    CasesOf registry.theory next ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl⟩

theorem solvePremiseBranches_cases [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    CasesOf registry.theory next ctx
      (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl⟩

theorem freshUnique_cases [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

/-- **The one case of the normal-form condition of a construction node**: the context with one
normal-form condition in front, strict or up to the arrangement of AC factors, over a carrier with
a table of variants or a recorded group. -/
theorem checkConstructionNormalReduction_eq_some {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {syms symsAC : List Sig.FunSym} {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (h : checkConstructionNormalReduction registry syms symsAC next ctx s = some cases) :
    ¬ (registry.theory.variants = [] ∧ registry.theory.groups = []) ∧
      ∃ p, cases = [next.case registry.theory [.irreducible p] ctx] ∨
        cases = [next.case registry.theory [.irreducibleAC p] ctx] := by
  unfold checkConstructionNormalReduction at h
  split at h
  · cases h
  rename_i hv
  refine ⟨fun ⟨h₁, h₂⟩ => hv (by simp [h₁, h₂]), ?_⟩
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
    CasesOf registry.theory next ctx cases := by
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
    (h : checkSplitEqReduction registry.theory next ctx a b = some cases) :
    CasesOf registry.theory next ctx cases := by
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
    CasesOf registry.theory next ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

theorem splitAtoms_cases {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      intro c hc
      obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl⟩
    · obtain ⟨Es, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨E, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨_, rfl⟩
  · cases h

theorem instantiate_cases {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkInstantiateReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  all_goals first | exact CasesOf.nil | exact CasesOf.case

theorem openExistsMsg_cases {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg registry.theory next ctx φ = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkOpenExistsMsg at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  exact CasesOf.case

theorem openExistsAction_cases {φ : NNFFormula Sig}
    (h : checkOpenExistsAction registry.theory next ctx φ = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  exact CasesOf.case

theorem decomposeFormula_cases {φ : NNFFormula Sig}
    (h : checkDecomposeFormula registry.theory next ctx φ = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkDecomposeFormula at h
  repeat' split at h
  all_goals cases h
  · exact CasesOf.case
  · exact CasesOf.append (CasesOf.case) (CasesOf.case)

theorem rewriteObserved_cases {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction registry.theory next ctx A src dst = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

theorem decomposeTermEq_cases {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  all_goals exact CasesOf.case

theorem openExistsFormula_cases {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula registry.theory next ctx φ = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkOpenExistsFormula openExistsGeneral at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  all_goals exact CasesOf.case

theorem chainUnique_cases [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

theorem nodeEq_cases {s t : TimeMetaId}
    (h : checkNodeEqReduction registry.theory next ctx s t = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals cases h
  · exact CasesOf.case
  · exact CasesOf.nil

theorem solvePremise_cases [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals cases h
  · exact CasesOf.case
  · exact solvePremiseBranches_cases registry _ _ _

theorem edgeUnique_cases {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction registry.theory next ctx e₁ e₂ = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact CasesOf.nil | exact CasesOf.case

theorem solveAction_cases [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    CasesOf registry.theory next ctx cases :=
        by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals cases h
  · exact nodeActionBranches_cases registry _ _
  · exact actionOriginBranches_cases registry _ _

theorem splitNotBefore_cases {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction registry.theory next ctx i j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact CasesOf.nil
    | exact CasesOf.case
    | exact CasesOf.append (CasesOf.case) (CasesOf.case)

theorem injectiveEdge_cases [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {j : TimeMetaId}
    (h : checkInjectiveEdgeReduction registry next ctx s k t l j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkInjectiveEdgeReduction at h
  split at h
  · cases h
    refine CasesOf.append (CasesOf.append (CasesOf.append ?_ CasesOf.case) ?_) CasesOf.case <;>
      split <;> first | exact CasesOf.nil | exact CasesOf.case
  · cases h

theorem injectiveMono_cases [RegistryEvidence registry] {i : TimeMetaId} {l : Nat}
    {j : TimeMetaId} {l' p : Nat}
    (h : checkInjectiveMonoReduction registry next ctx i l j l' p = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkInjectiveMonoReduction at h
  split at h
  · obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact CasesOf.case
  · cases h

theorem chainStep_cases [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals cases h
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

theorem chainStepR_cases [RegistryEvidence registry] {unions : List Sig.FunSym} {s : TimeMetaId}
    {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepR registry unions next ctx s k t l = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkChainStepR at h
  repeat' split at h
  all_goals cases h
  intro c hc
  rcases mem_chainStepAtBranchesR hc with ⟨eqs, -, rfl⟩ |
      ⟨lr, -, kd, carrier, found, -, -, -, -, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem variants_cases {l r : Sig.GTermPattern}
    (h : checkVariantsReduction registry next ctx l r = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact ⟨_, rfl⟩

theorem irreducibleEq_cases {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  exact CasesOf.case

theorem kuImplicit_cases {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

theorem kuUnion_cases {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

theorem kuGroup_cases {groups : List (SymbolGroup Sig.toGTermSignature)} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : checkKuGroupReduction registry groups next ctx t j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkKuGroupReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesOf.case

theorem kuUnique_cases {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact CasesOf.case
  · cases h

theorem kdUnique_cases {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact CasesOf.case
  · cases h

theorem kdBeforeKu_cases {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  all_goals exact CasesOf.case


theorem dropCase_bounded {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    (hnext : next.Bounds ctx) (X : Ctx Sig) (keep : Constraint Sig → Bool) :
    (next.case T X (ctx.filter keep)).1.Bounds (next.case T X (ctx.filter keep)).2 :=
  (hnext.of_subset fun _ hc => (List.mem_filter.mp hc).1).case T X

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

theorem splitGroupAtoms_cases {l r u v : Sig.GTermPattern}
    (h : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkSplitGroupAtomsReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · cases h

theorem nameTerm_bounded {c : GTermCondition Sig.toGTermSignature} (hnext : next.Bounds ctx)
    (h : checkNameTermReduction registry next ctx c = some cases) : CasesBounded cases := by
  unfold checkNameTermReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact dropCase_bounded hnext _ _
  · cases h

theorem changeVar_cases {x : TermMetaId} {f : Sig.FunSym} {s : Sig.GTermPattern}
    (h : checkChangeVarReduction registry next ctx x f s = some cases) :
    CasesOf registry.theory next ctx cases := by
  unfold checkChangeVarReduction at h
  dsimp only at h
  split at h
  · cases h
    exact CasesOf.case
  · cases h

theorem root_bounded {l r a b : Sig.GTermPattern} {g : Nat} (hnext : next.Bounds ctx)
    (h : checkRootReduction registry next ctx l r a b g = some cases) : CasesBounded cases := by
  unfold checkRootReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact dropCase_bounded hnext _ _
  · cases h

theorem cancel_bounded {l r c a b : Sig.GTermPattern} (hnext : next.Bounds ctx)
    (h : checkCancelReduction registry next ctx l r c a b = some cases) : CasesBounded cases := by
  unfold checkCancelReduction at h
  dsimp only at h
  split at h
  · cases h
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact dropCase_bounded hnext _ _
  · cases h

theorem defVariants_bounded {x : TermMetaId} {t : Sig.GTermPattern} (hnext : next.Bounds ctx)
    (h : checkDefVariantsReduction registry next ctx x t = some cases) : CasesBounded cases := by
  unfold checkDefVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact dropCase_bounded hnext _ _

theorem sortVariants_bounded {c : GTermCondition Sig.toGTermSignature} (hnext : next.Bounds ctx)
    (h : checkSortVariantsReduction registry next ctx c = some cases) : CasesBounded cases := by
  unfold checkSortVariantsReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals cases h
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact dropCase_bounded hnext _ _

end Checkers

/-- **Every case of a reduction is bounded by its supply**, where the context's supply bounds
the context. -/
theorem checkReductionFrom_bounds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (h : checkReductionFrom registry next ctx r = some cases) : CasesBounded cases := by
  cases r with
  | substitute x t pos => exact fun c hc => (substitute_bounds hnext h c hc).2.2
  | substituteSlot s t =>
      obtain ⟨heq, rfl⟩ := checkSubstituteSlotReduction_cases h
      exact fun c hc => List.mem_singleton.mp hc ▸
        dropSlotEquation_bounds (substituteSlotCtx_bounds hnext heq)
  | solveFor l r x t => exact solveFor_bounded registry hnext h
  | splitGroupAtoms l r u v => exact (splitGroupAtoms_cases registry h).bounded hnext
  | nameTerm c => exact nameTerm_bounded registry hnext h
  | changeVar x f s => exact (changeVar_cases registry h).bounded hnext
  | root l r a b g => exact root_bounded registry hnext h
  | cancel l r c a b => exact cancel_bounded registry hnext h
  | defVariants x t => exact defVariants_bounded registry hnext h
  | sortVariants c => exact sortVariants_bounded registry hnext h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_cases registry h).bounded hnext
  | openExistsAction φ => exact (openExistsAction_cases registry h).bounded hnext
  | decomposeFormula φ => exact (decomposeFormula_cases registry h).bounded hnext
  | rewriteObserved A src dst => exact (rewriteObserved_cases registry h).bounded hnext
  | decomposeTermEq l r => exact (decomposeTermEq_cases registry h).bounded hnext
  | openExistsFormula φ => exact (openExistsFormula_cases registry h).bounded hnext
  | chainUnique A n chain off => exact (chainUnique_cases registry h).bounded hnext
  | splitEq a b => exact (splitEq_cases registry h).bounded hnext
  | consumerCollide n chain off => exact (consumerCollide_cases registry h).bounded hnext
  | splitAtoms l r => exact (splitAtoms_cases registry h).bounded hnext
  | instantiate φ σ ρ => exact (instantiate_cases registry h).bounded hnext
  | openExistsMsg φ => exact (openExistsMsg_cases registry h).bounded hnext
  | splitNotBefore i j => exact (splitNotBefore_cases registry h).bounded hnext
  | injectiveEdge s k t l j => exact (injectiveEdge_cases registry h).bounded hnext
  | injectiveMono i l j l' p => exact (injectiveMono_cases registry h).bounded hnext
  | nodeEq s t => exact (nodeEq_cases registry h).bounded hnext
  | solvePremise t l => exact (solvePremise_cases registry h).bounded hnext
  | edgeUnique e₁ e₂ => exact (edgeUnique_cases registry h).bounded hnext
  | solveAction s A => exact (solveAction_cases registry h).bounded hnext
  | variants l r => exact (variants_cases registry h).bounded hnext
  | irreducibleEq l r p q => exact (irreducibleEq_cases registry h).bounded hnext
  | chainStep s k t l => exact (chainStep_cases registry h).bounded hnext

/-- **Every case of a reduction over the traces the criteria keep is bounded by its supply**,
where the context's supply bounds the context. -/
theorem checkReductionFromR_bounds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx) (h : checkReductionFromR registry D next ctx r = some cases) :
    CasesBounded cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          cases hu : checkKuUnionReduction registry D.unions next ctx t j with
          | some y =>
              rw [hu] at h
              cases h
              exact (kuUnion_cases registry hu).bounded hnext
          | none =>
              rw [hu] at h
              exact (kuGroup_cases registry h).bounded hnext
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_cases registry hi).bounded hnext
  | kuUnique t i j => exact (kuUnique_cases registry h).bounded hnext
  | kdUnique t i j => exact (kdUnique_cases registry h).bounded hnext
  | kdBeforeKu t i j => exact (kdBeforeKu_cases registry h).bounded hnext
  | constructionNormal s => exact (constructionNormal_cases registry h).bounded hnext
  | chainStep s k t l => exact (chainStepR_cases registry h).bounded hnext
  | solveAction s A =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ((solveAction_cases registry hcs).map_withConstructionNormal _ _).bounded hnext
  | solvePremise t l =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ((solvePremise_cases registry hcs).map_withConstructionNormal _ _).bounded hnext
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_bounds registry hnext h

/-- The cases a list of graph sources gives at an action are bounded by their supplies, where the
context's supply bounds the context: each has the supply its source gives it
(`GraphSource.caseAt_bounds`). -/
theorem graphActionCases?_bounded (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {S : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId}
    {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (h : graphActionCases? registry S next ctx s A = some cases) :
    CasesBounded cases := by
  unfold graphActionCases? at h
  split at h
  · cases h
  split at h
  · obtain ⟨g, -, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    rw [GraphSource.casesAt?_eq] at hu
    split at hu
    · split at hu
      · rename_i happ
        cases hu
        intro c hc
        obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
        simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
        exact GraphSource.caseAt_bounds hnext happ.1.2 _ leaf
      · cases hu
    · cases hu
  · cases h

/-- The cases a list of graph sources gives at a premise are bounded by their supplies, where the
context's supply bounds the context: each has the supply its source gives it
(`GraphSource.caseAt_bounds`). -/
theorem graphPremiseCases?_bounded (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {S : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {t : TimeMetaId} {l : Nat}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (h : graphPremiseCases? registry S next ctx t l = some cases) :
    CasesBounded cases := by
  unfold graphPremiseCases? at h
  split at h
  · cases h
  split at h
  · obtain ⟨g, -, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    rw [GraphSource.casesAt?_eq] at hu
    split at hu
    · split at hu
      · rename_i happ
        cases hu
        intro c hc
        obtain ⟨leaf, -, rfl⟩ := List.mem_map.mp hc
        simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
        exact GraphSource.caseAt_bounds hnext happ.1.2 _ leaf
      · cases hu
    · cases hu
  · cases h

/-- **Every case of a plan's reduction is bounded by its supply** (`checkReductionFromG`, the
data's graph sources first, as the search reads them too), where the context's supply bounds the
context. -/
theorem checkReductionFromG_bounds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx) (h : checkReductionFromG registry D next ctx r = some cases) :
    CasesBounded cases := by
  cases r with
  | solveAction s A =>
      simp only [checkReductionFromG] at h
      cases hg : graphActionCases? registry D.graphSources next ctx s A with
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact checkReductionFromR_bounds registry D hnext h
      | some x =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact graphActionCases?_bounded registry hnext hg
  | solvePremise t l =>
      simp only [checkReductionFromG] at h
      cases hg : graphPremiseCases? registry D.graphSources next ctx t l with
      | none =>
          simp only [hg, Option.orElse_none] at h
          exact checkReductionFromR_bounds registry D hnext h
      | some x =>
          simp only [hg, Option.orElse_some, Option.some.injEq] at h
          subst h
          exact graphPremiseCases?_bounded registry hnext hg
  | _ =>
      simp only [checkReductionFromG] at h
      exact checkReductionFromR_bounds registry D hnext h

end Tamalean.Metatheory.Refutation.Checker
