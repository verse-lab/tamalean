import Tamalean.Core.Search.SearchNames
import Tamalean.Core.Search.Invariant.NamesOnly

/-!
# The search's moves write names only where the context does

Every move the search takes has data that write names only as concrete terms
(`Reduction.dataNamesOnly`) at a context that writes names only and applies no destructor, over a
structural carrier (`dno_of_mem_acceptedMoves`), so that the leaves the search reaches are
contexts the checker reaches (`SearchReachable.reached`, which takes this as `SearchNamesOnly`).

Every definition and theorem here is the one of `SearchAllConcrete.lean` at the test `GTerm.isName`,
under the name the rest of the library uses: a definition keeps its text, which unfolds to the
generic one at that test, and a theorem is the generic one's instance.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace SearchNames

open FormulaMoves AttackerMoves QuietWalk

theorem resolveAct_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : DefsNamesOnly defs) (n : Nat) {A : GActionPattern Sig}
    (hA : A.namesOnly = true) : (resolveAct defs n A).namesOnly = true :=
  resolveAct_allConcrete (test := GTerm.isName) hdefs n hA

theorem reuseObs_namesOnly {rc : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hrc : NamesOnly (readCtx rc)) (hdefs : DefsNamesOnly defs)
    {o : GActionPattern Sig × TimeMetaId × ObsSrc Sig × Bool} (h : o ∈ reuseObs rc defs n) :
    o.1.namesOnly = true :=
  reuseObs_allConcrete (test := GTerm.isName) hrc hdefs h

theorem findGuardMatch_namesOnly {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α}
    {a : α} (hobs : ∀ o ∈ obs, o.1.namesOnly = true ∧ o.2.2.2 = none) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      σ.NamesOnly → findGuardMatch obs modE same p gs σ ρ virt = some a →
      ∃ σ' ρ' virt', p σ' ρ' virt' = some a ∧ σ'.NamesOnly :=
  findGuardMatch_allConcrete (test := GTerm.isName) hobs

theorem matchEqGuards_namesOnly {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hdefs : DefsNamesOnly defs) {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      σ.NamesOnly → (∀ a ∈ es, a.toTrace.namesOnly = true) →
      ∀ σ' ρ', (σ', ρ') ∈ matchEqGuards T acs false defs n xs is capped es σ ρ →
        σ'.NamesOnly :=
  matchEqGuards_allConcrete (test := GTerm.isName) hdefs

theorem guardedOf_eqs_namesOnly {φ : NNFFormula Sig} {g : Guarded Sig}
    (h : guardedOf φ = some g) (hφ : φ.namesOnly = true) :
    ∀ a ∈ g.eqs, a.toTrace.namesOnly = true :=
  guardedOf_eqs_allConcrete (test := GTerm.isName) h hφ

theorem dno_of_ne {r : Reduction Sig} (hi : ∀ φ σ ρ, r ≠ .instantiate φ σ ρ)
    (hn : ∀ p q, r ≠ .normalize p q) : r.dataNamesOnly = true :=
  dac_of_ne (test := GTerm.isName) hi hn

theorem dno_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataNamesOnly = true)
    (h : r ∈ l.filterMap f) : r.dataNamesOnly = true :=
  dac_of_mem_filterMap (test := GTerm.isName) hf h

theorem dno_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataNamesOnly = true :=
  dac_of_substitutionMove? (test := GTerm.isName) h

theorem dno_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hd : NoDestructor ctx)
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataNamesOnly = true :=
  dac_of_normalizationMove? (test := GTerm.isName) hT hd h

theorem dno_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataNamesOnly = true :=
  dac_of_mem_collisionMoves (test := GTerm.isName) h

theorem dno_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataNamesOnly = true :=
  dac_of_mem_eagerMoves (test := GTerm.isName) h

theorem dno_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataNamesOnly = true :=
  dac_of_mem_equationMoves (test := GTerm.isName) h

theorem dno_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.dataNamesOnly = true :=
  dac_of_saturationMove? (test := GTerm.isName) hT hn h

theorem dno_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.dataNamesOnly = true :=
  dac_of_saturationStep? (test := GTerm.isName) hT hn h

theorem dno_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataNamesOnly = true :=
  dac_of_groupSolveMove? (test := GTerm.isName) h

theorem dno_of_evaluationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) : m.1.dataNamesOnly = true :=
  dac_of_evaluationMove? (test := GTerm.isName) h

theorem dno_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataNamesOnly = true :=
  dac_of_mem_variantEquationMoves (test := GTerm.isName) h

theorem dno_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataNamesOnly = true :=
  dac_of_mem_splitAtomsMoves (test := GTerm.isName) h

theorem dno_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataNamesOnly = true :=
  dac_of_mem_splitEqMoves (test := GTerm.isName) h

theorem dno_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataNamesOnly = true :=
  dac_of_mem_falsumMoves (test := GTerm.isName) h

theorem dno_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataNamesOnly = true :=
  dac_of_mem_chainMoves (test := GTerm.isName) h

theorem dno_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : r.dataNamesOnly = true :=
  dac_of_mem_formulaMoves (test := GTerm.isName) h

theorem dno_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataNamesOnly = true :=
  dac_of_mem_actionOriginMoves (test := GTerm.isName) h

theorem dno_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : r.dataNamesOnly = true :=
  dac_of_mem_rewriteFactMoves (test := GTerm.isName) h

theorem dno_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} :
    (premiseMove refs ctx F s).dataNamesOnly = true :=
  dac_premiseMove (test := GTerm.isName)

theorem dno_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded backstops) :
    r.dataNamesOnly = true :=
  dac_of_mem_producerMoves (test := GTerm.isName) h

theorem dno_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : r.dataNamesOnly = true :=
  dac_of_mem_chaseMoves (test := GTerm.isName) h

theorem dno_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded backstops) :
    r.dataNamesOnly = true :=
  dac_of_mem_lastResortMoves (test := GTerm.isName) h

theorem dno_of_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry refs ctx memo) :
    r.dataNamesOnly = true :=
  dac_of_mem_completionMoves (test := GTerm.isName) h

theorem dno_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) :
    r.dataNamesOnly = true :=
  dac_of_kuSplit? (test := GTerm.isName) h

theorem dno_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops) :
    r.dataNamesOnly = true :=
  dac_of_mem_rawAttackerMoves (test := GTerm.isName) h

theorem dno_of_mem_supplyMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves registry refs ctx) : r.dataNamesOnly = true :=
  dac_of_mem_supplyMoves (test := GTerm.isName) h

theorem dno_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hT : registry.theory.constructorStructural = true)
    (hn : NamesOnly ctx)
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next accept) :
    m.1.dataNamesOnly = true :=
  dac_of_mem_backstopMoves (test := GTerm.isName) hT hn ha h

theorem dno_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hT : registry.theory.constructorStructural = true)
    (hn : NamesOnly ctx)
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next accept) :
    m.1.dataNamesOnly = true :=
  dac_of_mem_deferredMoves (test := GTerm.isName) hT hn ha h

theorem dno_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (hd : NoDestructor ctx)
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.dataNamesOnly = true :=
  dac_of_mem_rankedMoves (test := GTerm.isName) hT hn hd h

/-- **Every move the search takes supplies data that write names only, where the context writes
names only**, on a context without destructors, over a structural carrier: `acceptedMoves` keeps
moves of `rankedMoves` (`dno_of_mem_rankedMoves`). -/
theorem dno_of_mem_acceptedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (hd : NoDestructor ctx)
    (h : m ∈ acceptedMoves registry refs D ctx memo next) : m.1.dataNamesOnly = true :=
  dac_of_mem_acceptedMoves (test := GTerm.isName) hT hn hd h

end SearchNames

end Tamalean.Core.Refutation.Search
