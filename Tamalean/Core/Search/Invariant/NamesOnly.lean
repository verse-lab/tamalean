import Tamalean.Core.Search.Invariant.AllConcrete
import Tamalean.Core.Proof.Sources.NamesOnlySources

/-!
# Every context the checker reaches writes names only as concrete terms

A context writes names only when every concrete term of its patterns is a name, and so does
every rule of its steps (`NamesOnly`): it writes no compound ground term as one concrete term,
such as `.concrete (h('a'))` for `h(.concrete 'a')`.  The completeness statements are for a seed
that writes names only, on a model whose rules write names only (`Search.Scope`), as the frontend
writes them; every context the checker reaches from such a seed writes names only too
(`Reached.namesOnly`).  The checker compares a concrete term as a whole, so that at such a context
no equation has a side that is a compound concrete term, which the checker neither splits nor
closes, and two facts with one value under every valuation are one pattern
(`GTermPattern.eq_of_eval_eq`).

Every definition and theorem here is the one of `AllConcrete.lean` at the test `GTerm.isName`, under
the name the rest of the library uses: a definition keeps its text, which unfolds to the generic one
at that test, and a theorem is the generic one's instance.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem _root_.Tamalean.Core.Refutation.Checker.NamesOnly.observed {X : Ctx Sig}
    (h : NamesOnly X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.namesOnly = true :=
  _root_.Tamalean.Core.Refutation.Checker.AllConcrete.observed (test := GTerm.isName) h hm

/-- **Every definition defines its metavariable as a pattern that writes names only.** -/
def DefsNamesOnly (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.namesOnly = true

theorem alignArgwise_namesOnly (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.namesOnly = true → r.namesOnly = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.namesOnly = true ∧ e.2.namesOnly = true :=
  alignArgwise_allConcrete (test := GTerm.isName) argwise

theorem ctxEqPairs_namesOnly (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesOnly ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.namesOnly = true ∧ e.2.namesOnly = true :=
  ctxEqPairs_allConcrete (test := GTerm.isName) T h

theorem DefsNamesOnly.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesOnly defs) : SubstNamesOnly (defsSubst defs) :=
  DefsAllConcrete.defsSubst (test := GTerm.isName) h

theorem DefsNamesOnly.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesOnly defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.namesOnly = true →
      (resolveN defs n p).namesOnly = true :=
  DefsAllConcrete.resolveN (test := GTerm.isName) h

theorem namesOnly_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).namesOnly = true →
      p.namesOnly = true :=
  allConcrete_of_resolveN (test := GTerm.isName) defs

theorem orientWith_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.namesOnly = true ∧ e.2.namesOnly = true) :
    d.2.namesOnly = true :=
  orientWith_allConcrete (test := GTerm.isName) hd he

theorem addDef_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesOnly defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.namesOnly = true ∧ e.2.namesOnly = true) :
    DefsNamesOnly (addDef defs e) :=
  addDef_allConcrete (test := GTerm.isName) h he

/-- **The definitions of a context that writes names only define patterns that write names
only.** -/
theorem ctxDefs_namesOnly (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesOnly ctx) :
    DefsNamesOnly (ctxDefs T ctx) :=
  ctxDefs_allConcrete (test := GTerm.isName) T h

theorem _root_.Tamalean.Core.Refutation.Checker.NamesOnly.resolveN (T : GTheory Sig)
    {ctx : Ctx Sig} (h : NamesOnly ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.namesOnly = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).namesOnly = true :=
  _root_.Tamalean.Core.Refutation.Checker.AllConcrete.resolveN (test := GTerm.isName) T h n hp

/-- **What a unification has found writes names only**: the patterns it binds, and both sides of
each equation it kept. -/
def UnifiedNamesOnly (u : Unified Sig) : Prop :=
  u.1.NamesOnly ∧ ∀ e ∈ u.2, e.1.namesOnly = true ∧ e.2.namesOnly = true

theorem UnifiedNamesOnly.nil : UnifiedNamesOnly (Sig := Sig) ([], []) :=
  UnifiedAllConcrete.nil (test := GTerm.isName)

theorem UnifiedNamesOnly.keep {u : Unified Sig} (hu : UnifiedNamesOnly u)
    {l r : Sig.GTermPattern} (hl : l.namesOnly = true) (hr : r.namesOnly = true) :
    UnifiedNamesOnly (u.1, (l, r) :: u.2) :=
  UnifiedAllConcrete.keep (test := GTerm.isName) hu hl hr

theorem unifyTerm_namesOnly (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.namesOnly = true → q.namesOnly = true → UnifiedNamesOnly u →
      UnifiedNamesOnly u' :=
  unifyTerm_allConcrete (test := GTerm.isName) T sorted

theorem unifyTermList_namesOnly (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.namesOnly = true) → (∀ y ∈ ys, y.namesOnly = true) →
      UnifiedNamesOnly u → UnifiedNamesOnly u' :=
  unifyTermList_allConcrete (test := GTerm.isName) T sorted

theorem unifyFact_namesOnly (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.namesOnly = true) (hG : G.namesOnly = true) : UnifiedNamesOnly u :=
  unifyFact_allConcrete (test := GTerm.isName) T sorted h hF hG

theorem unifyAction_namesOnly (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.namesOnly = true) (hB : B.namesOnly = true) :
    UnifiedNamesOnly u :=
  unifyAction_allConcrete (test := GTerm.isName) T sorted h hA hB

theorem Unified.equations_namesOnly {u : Unified Sig} (hu : UnifiedNamesOnly u)
    (off : Nat) :
    NamesOnly (u.equations off) :=
  Unified.equations_allConcrete (test := GTerm.isName) hu off

theorem matchedRuleBody_namesOnly {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : ruleNamesOnly lr = true) (hσ : σ.NamesOnly) (off : Nat) (p : TimeMetaId) :
    NamesOnly (matchedRuleBody lr σ off p) :=
  matchedRuleBody_allConcrete (test := GTerm.isName) hlr hσ off p

theorem unifiedRuleBody_namesOnly {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : ruleNamesOnly lr = true) (hu : UnifiedNamesOnly u) (off : Nat)
    (p : TimeMetaId) : NamesOnly (unifiedRuleBody lr u off p) :=
  unifiedRuleBody_allConcrete (test := GTerm.isName) hlr hu off p

theorem nodeBody_namesOnly {n : Node Sig} (hn : n.namesOnly = true) (p : TimeMetaId) :
    NamesOnly (nodeBody n p) :=
  nodeBody_allConcrete (test := GTerm.isName) hn p

theorem exploitPremises_namesOnly (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.namesOnly = true) (s : TimeMetaId) (base : Nat) :
    NamesOnly (exploitPremises registry n s base) :=
  exploitPremises_allConcrete (test := GTerm.isName) registry hn s base

theorem withExploit_namesOnly (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NamesOnly body) (base : Nat) :
    NamesOnly (withExploit registry body base) :=
  withExploit_allConcrete (test := GTerm.isName) registry h base

theorem stepRecord_namesOnly {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} (hlr : ruleNamesOnly lr = true)
    (hσ : SubstNamesOnly σ) (d : TimeMetaId) : NamesOnly (stepRecord lr σ d) :=
  stepRecord_allConcrete (test := GTerm.isName) hlr hσ d

theorem kuImplicitAdded_namesOnly (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.namesOnly = true) →
      NamesOnly (kuImplicitAdded c j k as) :=
  kuImplicitAdded_allConcrete (test := GTerm.isName) c j

theorem coerceAtSlot_namesOnly (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.namesOnly = true)
    (j : TimeMetaId) : NamesOnly (coerceAtSlot registry heads t j) :=
  coerceAtSlot_allConcrete (test := GTerm.isName) registry heads ht j

theorem actionArgEquations_namesOnly {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.namesOnly = true) (hB : B.namesOnly = true) :
    ∀ e ∈ eqs, e.1.namesOnly = true ∧ e.2.namesOnly = true :=
  actionArgEquations_allConcrete (test := GTerm.isName) h hA hB

theorem namesOnly_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.namesOnly = true ∧ e.2.namesOnly = true) :
    NamesOnly (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  allConcrete_eqTerms (test := GTerm.isName) h

theorem namesOnly_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.namesOnly = true →
      (φ.peelAllAux xs is).2.2.namesOnly = true :=
  allConcrete_peelAllAux (test := GTerm.isName) φ

theorem namesOnly_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.namesOnly = true → ∀ d ∈ φ.disjuncts,
      d.namesOnly = true :=
  allConcrete_of_mem_disjuncts (test := GTerm.isName)

theorem namesOnly_canonTEqAll :
    ∀ (φ : NNFFormula Sig), (canonTEqAll φ).namesOnly = φ.namesOnly :=
  allConcrete_canonTEqAll (test := GTerm.isName)

theorem namesOnly_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.namesOnly = true) →
      (orList ds).namesOnly = true :=
  allConcrete_orList (test := GTerm.isName)

theorem instantiateE_namesOnly {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.namesOnly = true)
    (hσ : σb.NamesOnly) : ψ.namesOnly = true :=
  instantiateE_allConcrete (test := GTerm.isName) h hφ hσ

/-- **Every case puts constraints that write names only in front of the context.** -/
def AddsNamesOnly (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NamesOnly X

/-- **Every case of a reduction writes names only.** -/
def CasesNamesOnly (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NamesOnly c.2

theorem AddsNamesOnly.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNamesOnly ctx cases) (hctx : NamesOnly ctx) : CasesNamesOnly cases :=
  AddsAllConcrete.cases (test := GTerm.isName) h hctx

theorem AddsNamesOnly.case {ctx X : Ctx Sig} {next : Supply} (h : NamesOnly X) :
    AddsNamesOnly ctx [next.case X ctx] :=
  AddsAllConcrete.case (test := GTerm.isName) h

theorem AddsNamesOnly.nil {ctx : Ctx Sig} : AddsNamesOnly ctx [] :=
  AddsAllConcrete.nil (test := GTerm.isName)

theorem AddsNamesOnly.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNamesOnly ctx A) (hB : AddsNamesOnly ctx B) :
    AddsNamesOnly ctx (A ++ B) :=
  AddsAllConcrete.append (test := GTerm.isName) hA hB

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry writes names only, under the scope's checks. -/
local notation "RegistryNamesOnly" =>
  RulesNamesOnly registry

theorem actionOriginBranches_namesOnly [RegistryEvidence registry]
    (hreg : RegistryNamesOnly) {A : GActionPattern Sig} (hA : A.namesOnly = true)
    (slot : TimeMetaId) :
    AddsNamesOnly ctx (actionOriginBranches registry next ctx A slot) :=
  actionOriginBranches_allConcrete (test := GTerm.isName) registry hreg hA slot

theorem nodeActionBranches_namesOnly {n : Node Sig} (hn : n.namesOnly = true)
    {A : GActionPattern Sig} (hA : A.namesOnly = true) :
    AddsNamesOnly ctx (nodeActionBranches registry next ctx n A) :=
  nodeActionBranches_allConcrete (test := GTerm.isName) registry hn hA

theorem freshUnique_namesOnly [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNamesOnly ctx cases :=
  freshUnique_allConcrete (test := GTerm.isName) registry h

theorem copyWith_namesOnly {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.namesOnly = true) (h : copyWith a b c = some d) : d.namesOnly = true :=
  copyWith_allConcrete (test := GTerm.isName) hc h

theorem copyAssigned_namesOnly {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.namesOnly = true) (h : copyAssigned A c = some d) : d.namesOnly = true :=
  copyAssigned_allConcrete (test := GTerm.isName) hc h

theorem splitEq_namesOnly (hctx : NamesOnly ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNamesOnly ctx cases :=
  splitEq_allConcrete (test := GTerm.isName) hctx h

theorem consumerCollide_namesOnly [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNamesOnly ctx cases :=
  consumerCollide_allConcrete (test := GTerm.isName) registry h

theorem splitAtoms_namesOnly (hctx : NamesOnly ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNamesOnly ctx cases :=
  splitAtoms_allConcrete (test := GTerm.isName) registry hctx h

theorem instantiate_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hσ : σ.all (fun b => b.2.namesOnly) = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNamesOnly ctx cases :=
  instantiate_allConcrete (test := GTerm.isName) registry hctx hσ h

theorem openExistsMsg_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNamesOnly ctx cases :=
  openExistsMsg_allConcrete (test := GTerm.isName) hctx h

theorem kuLog_namesOnly [RegistryEvidence registry] (hctx : NamesOnly ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNamesOnly ctx cases :=
  kuLog_allConcrete (test := GTerm.isName) registry hctx h

theorem kuFact_namesOnly [RegistryEvidence registry] (hctx : NamesOnly ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsNamesOnly ctx cases :=
  kuFact_allConcrete (test := GTerm.isName) registry hctx h

theorem inLog_namesOnly [RegistryEvidence registry] (hctx : NamesOnly ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNamesOnly ctx cases :=
  inLog_allConcrete (test := GTerm.isName) registry hctx h

theorem openExistsAction_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNamesOnly ctx cases :=
  openExistsAction_allConcrete (test := GTerm.isName) hctx h

theorem decomposeFormula_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNamesOnly ctx cases :=
  decomposeFormula_allConcrete (test := GTerm.isName) hctx h

end Checkers

theorem materializeFrom_namesOnly (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.namesOnly = true) →
      NamesOnly (FactSourceCase.materializeFrom q k Fs) :=
  materializeFrom_allConcrete (test := GTerm.isName) q

theorem materializeConcluded_namesOnly (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.namesOnly = true) →
      NamesOnly (FactSourceCase.materializeConcluded q k Fs) :=
  materializeConcluded_allConcrete (test := GTerm.isName) q

theorem FactSourceCase.NamesOnly.added {c : FactSourceCase Sig} (h : c.NamesOnly)
    (q : TimeMetaId) (k : Nat) : NamesOnly (c.added q k) :=
  FactSourceCase.AllConcrete.added (test := GTerm.isName) h q k

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry writes names only, under the scope's checks. -/
local notation "RegistryNamesOnly" =>
  RulesNamesOnly registry

theorem producerBranches_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    {F : GFactPattern Sig} (hF : F.namesOnly = true) (slot : TimeMetaId) :
    AddsNamesOnly ctx (producerBranches registry refs next ctx F slot) :=
  producerBranches_allConcrete (test := GTerm.isName) registry hreg refs hsrc.toAllConcreteSources
    hF slot

theorem producerCases_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (hctx : NamesOnly ctx) {F : GFactPattern Sig} (hF : F.namesOnly = true)
    (slot : TimeMetaId) : AddsNamesOnly ctx (producerCases registry refs next ctx F slot) :=
  producerCases_allConcrete (test := GTerm.isName) registry hreg refs hsrc.toAllConcreteSources hctx
    hF slot

theorem producer_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (hctx : NamesOnly ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNamesOnly ctx cases :=
  producer_allConcrete (test := GTerm.isName) registry hreg refs hsrc.toAllConcreteSources hctx h

theorem producerAt_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (hctx : NamesOnly ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNamesOnly ctx cases :=
  producerAt_allConcrete (test := GTerm.isName) registry hreg refs hsrc.toAllConcreteSources hctx h

end Checkers

theorem conjSignedAtoms_namesOnly :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.namesOnly = true →
        ∀ sa ∈ atoms, sa.2.toTrace.namesOnly = true :=
  conjSignedAtoms_allConcrete (test := GTerm.isName)

theorem FormulaAtom.renameSlot_namesOnly (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.namesOnly = a.toTrace.namesOnly :=
  FormulaAtom.renameSlot_allConcrete (test := GTerm.isName) src dst a

theorem unifyPartsN_namesOnly (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.namesOnly = true → r.namesOnly = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.namesOnly = true ∧ e.2.namesOnly = true :=
  unifyPartsN_allConcrete (test := GTerm.isName) argwise

theorem unifyParts_namesOnly (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.namesOnly = true) (hr : r.namesOnly = true) :
    ∀ e ∈ eqs, e.1.namesOnly = true ∧ e.2.namesOnly = true :=
  unifyParts_allConcrete (test := GTerm.isName) T h hl hr

theorem logsKUAfter_namesOnly (T : GTheory Sig) {X : Ctx Sig} (hX : NamesOnly X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.namesOnly = true :=
  logsKUAfter_allConcrete (test := GTerm.isName) T hX h

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- Every rule of the registry writes names only, under the scope's checks. -/
local notation "RegistryNamesOnly" =>
  RulesNamesOnly registry

theorem rewriteObserved_namesOnly (hctx : NamesOnly ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNamesOnly ctx cases :=
  rewriteObserved_allConcrete (test := GTerm.isName) hctx h

theorem rewriteFact_namesOnly (hctx : NamesOnly ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNamesOnly ctx cases :=
  rewriteFact_allConcrete (test := GTerm.isName) hctx h

theorem decomposeResolved_namesOnly (hctx : NamesOnly ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : AddsNamesOnly ctx cases :=
  decomposeResolved_allConcrete (test := GTerm.isName) registry hctx h

theorem decomposeTermEq_namesOnly (hctx : NamesOnly ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNamesOnly ctx cases :=
  decomposeTermEq_allConcrete (test := GTerm.isName) registry hctx h

theorem openExistsFormula_namesOnly (hctx : NamesOnly ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNamesOnly ctx cases :=
  openExistsFormula_allConcrete (test := GTerm.isName) hctx h

theorem chainUnique_namesOnly [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNamesOnly ctx cases :=
  chainUnique_allConcrete (test := GTerm.isName) registry h

theorem nodeEq_namesOnly (hctx : NamesOnly ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNamesOnly ctx cases :=
  nodeEq_allConcrete (test := GTerm.isName) hctx h

theorem solvePremiseBranches_namesOnly [RegistryEvidence registry]
    (hreg : RegistryNamesOnly) {P : GFactPattern Sig} (hP : P.namesOnly = true)
    (t : TimeMetaId) (l : Nat) :
    AddsNamesOnly ctx (solvePremiseBranches registry next ctx P t l) :=
  solvePremiseBranches_allConcrete (test := GTerm.isName) registry hreg hP t l

theorem kdPremiseBranch_namesOnly (t : TimeMetaId) (l : Nat) :
    AddsNamesOnly ctx [kdPremiseBranch next ctx t l] :=
  kdPremiseBranch_allConcrete (test := GTerm.isName) t l

theorem solvePremise_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (hctx : NamesOnly ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNamesOnly ctx cases :=
  solvePremise_allConcrete (test := GTerm.isName) registry hreg hctx h

theorem edgeUnique_namesOnly {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsNamesOnly ctx cases :=
  edgeUnique_allConcrete (test := GTerm.isName) h

theorem solveAction_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (hctx : NamesOnly ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNamesOnly ctx cases :=
  solveAction_allConcrete (test := GTerm.isName) registry hreg hctx h

theorem splitNotBefore_namesOnly {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNamesOnly ctx cases :=
  splitNotBefore_allConcrete (test := GTerm.isName) h

theorem chainStep_namesOnly [RegistryEvidence registry] (hreg : RegistryNamesOnly)
    (hctx : NamesOnly ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNamesOnly ctx cases :=
  chainStep_allConcrete (test := GTerm.isName) registry hreg hctx h

theorem irreducibleEq_namesOnly (hctx : NamesOnly ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNamesOnly ctx cases :=
  irreducibleEq_allConcrete (test := GTerm.isName) registry hctx h

theorem kuImplicit_namesOnly (hctx : NamesOnly ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNamesOnly ctx cases :=
  kuImplicit_allConcrete (test := GTerm.isName) registry hctx h

theorem kuUnique_namesOnly {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesOnly ctx cases :=
  kuUnique_allConcrete (test := GTerm.isName) registry h

theorem kdUnique_namesOnly {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesOnly ctx cases :=
  kdUnique_allConcrete (test := GTerm.isName) registry h

theorem kdBeforeKuAfter_namesOnly (hctx : NamesOnly ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsNamesOnly ctx cases :=
  kdBeforeKuAfter_allConcrete (test := GTerm.isName) registry hctx h

theorem kdBeforeKu_namesOnly (hctx : NamesOnly ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNamesOnly ctx cases :=
  kdBeforeKu_allConcrete (test := GTerm.isName) registry hctx h

theorem substitute_namesOnly (hctx : NamesOnly ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNamesOnly cases :=
  substitute_allConcrete (test := GTerm.isName) registry hctx h

theorem normalize_namesOnly (hctx : NamesOnly ctx) {p q : Sig.GTermPattern}
    (hpq : (!p.namesOnly || q.namesOnly) = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNamesOnly cases :=
  normalize_allConcrete (test := GTerm.isName) registry hctx hpq h

/-- **Every leaf of a source table writes names only.**  An entry's case is one of them, renamed
into the using context.  The empty table has no leaf. -/
def TableNamesOnly (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NamesOnly leaf

theorem tableSolveActionCases?_namesOnly [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableNamesOnly table) (hctx : NamesOnly ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNamesOnly ctx cases :=
  tableSolveActionCases?_allConcrete (test := GTerm.isName) registry ht hctx h

theorem unionPatternParts_namesOnly (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.namesOnly = true →
      ∀ q ∈ unionPatternParts u p, q.namesOnly = true :=
  unionPatternParts_allConcrete (test := GTerm.isName) u

theorem kuUnion_namesOnly (hctx : NamesOnly ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNamesOnly ctx cases :=
  kuUnion_allConcrete (test := GTerm.isName) registry hctx h

end Checkers

theorem checkReductionFrom_namesOnly (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesNamesOnly registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesOnly ctx) (hr : r.dataNamesOnly = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNamesOnly cases :=
  checkReductionFrom_allConcrete (test := GTerm.isName) registry hreg hv hg refs
    hsrc.toAllConcreteSources hctx hr h

theorem checkReductionFromR_namesOnly (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesNamesOnly registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : NamesOnlySources refs)
    (D : CriteriaData Sig) (ht : TableNamesOnly D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesOnly ctx) (hr : r.dataNamesOnly = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNamesOnly cases :=
  checkReductionFromR_allConcrete (test := GTerm.isName) registry hreg hv hg refs
    hsrc.toAllConcreteSources D ht hctx hr h

theorem NNFFormula.namesOnly_eq_formulaArgs :
    ∀ φ : NNFFormula Sig, φ.namesOnly = (SolvedForm.formulaArgs φ).all GTermPattern.namesOnly :=
  NNFFormula.allConcrete_eq_formulaArgs (test := GTerm.isName)

theorem factArgs_namesOnly {F : GFactPattern Sig} :
    (SolvedForm.factArgs F).all GTermPattern.namesOnly = F.namesOnly :=
  factArgs_allConcrete (test := GTerm.isName)

theorem actionArgs_namesOnly {A : GActionPattern Sig} :
    (SolvedForm.actionArgs A).all GTermPattern.namesOnly = A.namesOnly :=
  actionArgs_allConcrete (test := GTerm.isName)

theorem constraintArgs_namesOnly {c : Constraint Sig} (h : c.namesOnly = true) :
    ∀ p ∈ SolvedForm.constraintArgs c, p.namesOnly = true :=
  constraintArgs_allConcrete (test := GTerm.isName) h

/-- **A context that writes names only passes the scope's check** (`Ctx.namesOnlyB`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.NamesOnly.namesOnlyB {X : Ctx Sig}
    (h : NamesOnly X) : X.namesOnlyB = true :=
  _root_.Tamalean.Core.Refutation.Checker.AllConcrete.allConcreteB (test := GTerm.isName) h

/-- **A context of formulas only that passes the scope's check writes names only**, as the scope
asks of a seed (`Ctx.formulasOnlyB`, `Ctx.namesOnlyB`). -/
theorem namesOnly_of_namesOnlyB {X : Ctx Sig} (hf : X.formulasOnlyB = true)
    (hn : X.namesOnlyB = true) : NamesOnly X :=
  allConcrete_of_allConcreteB (test := GTerm.isName) hf hn

/-- **Every rule of the registry writes names only** (`RulesNamesOnly`), where the scope's check
finds its facts and actions writing names only (`GRuleRegistry.namesOnlyB`) and its side
conditions are sort conditions on variables (`GRuleRegistry.sidesOnVariablesB`). -/
theorem rulesNamesOnly_of_namesOnlyB {registry : GRuleRegistry Sig}
    (hn : registry.namesOnlyB = true) (hs : registry.sidesOnVariablesB = true) :
    RulesNamesOnly registry :=
  rulesAllConcrete_of_allConcreteB (test := GTerm.isName) hn hs

/-- **Every context the checker reaches from a seed that writes names only writes names only**
(`NamesOnly`): every concrete term of its nodes' instances, facts, actions, equations, sort
conditions and formulas, and of the rules of its nodes, is a name.  On a registry whose rules
write names only (`RulesNamesOnly`), over a carrier without a table of variants and without a
group, with sources that keep a context writing names only (`NamesOnlySources`) and a source
table whose leaves write names only (`TableNamesOnly`).  Every reduction `Reached` follows has
data that write names only (`Reduction.dataNamesOnly`), and each of its cases writes names only
(`checkReductionFromR_namesOnly`). -/
theorem Reached.namesOnly {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hreg : RulesNamesOnly registry) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : NamesOnlySources refs)
    (ht : TableNamesOnly D.table) (hseed : NamesOnly ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : NamesOnly ctx :=
  Reached.allConcrete (test := GTerm.isName) hreg hv hg hsrc.toAllConcreteSources ht hseed
    (fun _ _ hn => hn) h

end Tamalean.Core.Refutation.Search
