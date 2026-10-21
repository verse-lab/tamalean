import Tamalean.Core.Search.SearchAllConcrete
import Tamalean.Core.Search.Invariant.NamesUnprimed

/-!
# The search's moves supply no name with a prime where the context has none

Every move the search takes has data without a name with a prime (`Reduction.dataUnprimed`) at a
context whose names have none and that applies no destructor, over a structural carrier
(`dun_of_mem_acceptedMoves`), so that the leaves the search reaches are contexts the checker
reaches (`SearchReachable.reached`, which takes this as `SearchNamesUnprimed`).

Every definition and theorem here is the one of `SearchAllConcrete.lean` at the test
`GTerm.unprimed`, under the name the rest of the library uses: a definition keeps its text, which
unfolds to the generic one at that test, and a theorem is the generic one's instance.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace SearchNames

open FormulaMoves AttackerMoves QuietWalk

theorem resolveAct_unprimed {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : DefsNamesUnprimed defs) (n : Nat) {A : GActionPattern Sig}
    (hA : A.unprimed = true) : (resolveAct defs n A).unprimed = true :=
  resolveAct_allConcrete (test := GTerm.unprimed) hdefs n hA

theorem reuseObs_unprimed {rc : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hrc : NamesUnprimed (readCtx rc)) (hdefs : DefsNamesUnprimed defs)
    {o : GActionPattern Sig × TimeMetaId × ObsSrc Sig × Bool} (h : o ∈ reuseObs rc defs n) :
    o.1.unprimed = true :=
  reuseObs_allConcrete (test := GTerm.unprimed) hrc hdefs h

theorem findGuardMatch_unprimed {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α}
    {a : α} (hobs : ∀ o ∈ obs, o.1.unprimed = true ∧ o.2.2.2 = none) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      σ.Unprimed → findGuardMatch obs modE same p gs σ ρ virt = some a →
      ∃ σ' ρ' virt', p σ' ρ' virt' = some a ∧ σ'.Unprimed :=
  findGuardMatch_allConcrete (test := GTerm.unprimed) hobs

theorem matchEqGuards_unprimed {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hdefs : DefsNamesUnprimed defs) {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      σ.Unprimed → (∀ a ∈ es, a.toTrace.unprimed = true) →
      ∀ σ' ρ', (σ', ρ') ∈ matchEqGuards T acs false defs n xs is capped es σ ρ →
        σ'.Unprimed :=
  matchEqGuards_allConcrete (test := GTerm.unprimed) hdefs

theorem guardedOf_eqs_unprimed {φ : NNFFormula Sig} {g : Guarded Sig}
    (h : guardedOf φ = some g) (hφ : φ.unprimed = true) :
    ∀ a ∈ g.eqs, a.toTrace.unprimed = true :=
  guardedOf_eqs_allConcrete (test := GTerm.unprimed) h hφ

theorem dun_of_ne {r : Reduction Sig} (hi : ∀ φ σ ρ, r ≠ .instantiate φ σ ρ)
    (hn : ∀ p q, r ≠ .normalize p q) : r.dataUnprimed = true :=
  dac_of_ne (test := GTerm.unprimed) hi hn

theorem dun_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataUnprimed = true)
    (h : r ∈ l.filterMap f) : r.dataUnprimed = true :=
  dac_of_mem_filterMap (test := GTerm.unprimed) hf h

theorem dun_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataUnprimed = true :=
  dac_of_substitutionMove? (test := GTerm.unprimed) h

theorem dun_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hd : NoDestructor ctx)
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataUnprimed = true :=
  dac_of_normalizationMove? (test := GTerm.unprimed) hT hd h

theorem dun_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataUnprimed = true :=
  dac_of_mem_collisionMoves (test := GTerm.unprimed) h

theorem dun_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataUnprimed = true :=
  dac_of_mem_eagerMoves (test := GTerm.unprimed) h

theorem dun_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataUnprimed = true :=
  dac_of_mem_equationMoves (test := GTerm.unprimed) h

theorem dun_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true) (hn : NamesUnprimed ctx)
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.dataUnprimed = true :=
  dac_of_saturationMove? (test := GTerm.unprimed) hT hn h

theorem dun_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true) (hn : NamesUnprimed ctx)
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.dataUnprimed = true :=
  dac_of_saturationStep? (test := GTerm.unprimed) hT hn h

theorem dun_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataUnprimed = true :=
  dac_of_groupSolveMove? (test := GTerm.unprimed) h

theorem dun_of_evaluationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) : m.1.dataUnprimed = true :=
  dac_of_evaluationMove? (test := GTerm.unprimed) h

theorem dun_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataUnprimed = true :=
  dac_of_mem_variantEquationMoves (test := GTerm.unprimed) h

theorem dun_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataUnprimed = true :=
  dac_of_mem_splitAtomsMoves (test := GTerm.unprimed) h

theorem dun_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataUnprimed = true :=
  dac_of_mem_splitEqMoves (test := GTerm.unprimed) h

theorem dun_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataUnprimed = true :=
  dac_of_mem_falsumMoves (test := GTerm.unprimed) h

theorem dun_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataUnprimed = true :=
  dac_of_mem_chainMoves (test := GTerm.unprimed) h

theorem dun_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : r.dataUnprimed = true :=
  dac_of_mem_formulaMoves (test := GTerm.unprimed) h

theorem dun_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataUnprimed = true :=
  dac_of_mem_actionOriginMoves (test := GTerm.unprimed) h

theorem dun_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : r.dataUnprimed = true :=
  dac_of_mem_rewriteFactMoves (test := GTerm.unprimed) h

theorem dun_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} :
    (premiseMove refs ctx F s).dataUnprimed = true :=
  dac_premiseMove (test := GTerm.unprimed)

theorem dun_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded backstops) :
    r.dataUnprimed = true :=
  dac_of_mem_producerMoves (test := GTerm.unprimed) h

theorem dun_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : r.dataUnprimed = true :=
  dac_of_mem_chaseMoves (test := GTerm.unprimed) h

theorem dun_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded backstops) :
    r.dataUnprimed = true :=
  dac_of_mem_lastResortMoves (test := GTerm.unprimed) h

theorem dun_of_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry refs ctx memo) :
    r.dataUnprimed = true :=
  dac_of_mem_completionMoves (test := GTerm.unprimed) h

theorem dun_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) :
    r.dataUnprimed = true :=
  dac_of_kuSplit? (test := GTerm.unprimed) h

theorem dun_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops) :
    r.dataUnprimed = true :=
  dac_of_mem_rawAttackerMoves (test := GTerm.unprimed) h

theorem dun_of_mem_supplyMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves registry refs ctx) : r.dataUnprimed = true :=
  dac_of_mem_supplyMoves (test := GTerm.unprimed) h

theorem dun_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hT : registry.theory.constructorStructural = true)
    (hn : NamesUnprimed ctx)
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next accept) :
    m.1.dataUnprimed = true :=
  dac_of_mem_backstopMoves (test := GTerm.unprimed) hT hn ha h

theorem dun_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hT : registry.theory.constructorStructural = true)
    (hn : NamesUnprimed ctx)
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next accept) :
    m.1.dataUnprimed = true :=
  dac_of_mem_deferredMoves (test := GTerm.unprimed) hT hn ha h

theorem dun_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hn : NamesUnprimed ctx)
    (hd : NoDestructor ctx)
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.dataUnprimed = true :=
  dac_of_mem_rankedMoves (test := GTerm.unprimed) hT hn hd h

/-- **No move the search takes supplies a name with a prime, where the context has none**, on a
context without destructors, over a structural carrier: `acceptedMoves` keeps moves of
`rankedMoves` (`dun_of_mem_rankedMoves`). -/
theorem dun_of_mem_acceptedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hn : NamesUnprimed ctx)
    (hd : NoDestructor ctx)
    (h : m ∈ acceptedMoves registry refs D ctx memo next) : m.1.dataUnprimed = true :=
  dac_of_mem_acceptedMoves (test := GTerm.unprimed) hT hn hd h

end SearchNames

end Tamalean.Core.Refutation.Search
