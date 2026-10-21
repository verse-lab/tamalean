import Tamalean.Core.Search.Invariant.AllConcrete
import Tamalean.Core.Proof.Sources.PrimeFreeSources

/-!
# No context the checker reaches has a name with a prime

A context's names have no prime when no public name of its patterns has one, nor one of the rules
of its steps (`NamesUnprimed`).  The completeness statements are for a seed whose names have none,
on a model whose rules have none (`Search.Scope`); no context the checker reaches from such a seed
has one either (`Reached.namesUnprimed`).  The construction of a trace from a solved leaf names
the public variables the leaf leaves open `A'`, `B'`, … (`SolvedForm.publicName`), so that, at a
leaf the checker reaches, these names are none the leaf or the rules mention, and the
construction's names are faithful (`SolvedForm.openNamesFaithful_of_unprimedNamesB`).

Every definition and theorem here is the one of `AllConcrete.lean` at the test `GTerm.unprimed`,
under the name the rest of the library uses: a definition keeps its text, which unfolds to the
generic one at that test, and a theorem is the generic one's instance.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem _root_.Tamalean.Core.Refutation.Checker.NamesUnprimed.observed {X : Ctx Sig}
    (h : NamesUnprimed X) {A : GActionPattern Sig}
    {s : TimeMetaId} (hm : Constraint.observed A s ∈ X) : A.unprimed = true :=
  _root_.Tamalean.Core.Refutation.Checker.AllConcrete.observed (test := GTerm.unprimed) h hm

/-- **Every definition defines its metavariable as a pattern whose names have no prime.** -/
def DefsNamesUnprimed (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.unprimed = true

theorem alignArgwise_namesUnprimed (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.unprimed = true → r.unprimed = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.unprimed = true ∧ e.2.unprimed = true :=
  alignArgwise_allConcrete (test := GTerm.unprimed) argwise

theorem ctxEqPairs_namesUnprimed (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.unprimed = true ∧ e.2.unprimed = true :=
  ctxEqPairs_allConcrete (test := GTerm.unprimed) T h

theorem DefsNamesUnprimed.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesUnprimed defs) : SubstUnprimed (defsSubst defs) :=
  DefsAllConcrete.defsSubst (test := GTerm.unprimed) h

theorem DefsNamesUnprimed.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesUnprimed defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.unprimed = true →
      (resolveN defs n p).unprimed = true :=
  DefsAllConcrete.resolveN (test := GTerm.unprimed) h

theorem unprimed_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).unprimed = true →
      p.unprimed = true :=
  allConcrete_of_resolveN (test := GTerm.unprimed) defs

theorem orientWith_namesUnprimed {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith defs e = some d)
    (he : e.1.unprimed = true ∧ e.2.unprimed = true) :
    d.2.unprimed = true :=
  orientWith_allConcrete (test := GTerm.unprimed) hd he

theorem addDef_namesUnprimed {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsNamesUnprimed defs) {e : Sig.GTermPattern × Sig.GTermPattern}
    (he : e.1.unprimed = true ∧ e.2.unprimed = true) :
    DefsNamesUnprimed (addDef defs e) :=
  addDef_allConcrete (test := GTerm.unprimed) h he

theorem ctxDefs_namesUnprimed (T : GTheory Sig) {ctx : Ctx Sig} (h : NamesUnprimed ctx) :
    DefsNamesUnprimed (ctxDefs T ctx) :=
  ctxDefs_allConcrete (test := GTerm.unprimed) T h

theorem _root_.Tamalean.Core.Refutation.Checker.NamesUnprimed.resolveN (T : GTheory Sig)
    {ctx : Ctx Sig} (h : NamesUnprimed ctx)
    (n : Nat) {p : Sig.GTermPattern} (hp : p.unprimed = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).unprimed = true :=
  _root_.Tamalean.Core.Refutation.Checker.AllConcrete.resolveN (test := GTerm.unprimed) T h n hp

/-- **What a unification has found has no name with a prime**: the patterns it binds, and both sides
of each equation it kept. -/
def UnifiedNamesUnprimed (u : Unified Sig) : Prop :=
  u.1.Unprimed ∧ ∀ e ∈ u.2, e.1.unprimed = true ∧ e.2.unprimed = true

theorem UnifiedNamesUnprimed.nil : UnifiedNamesUnprimed (Sig := Sig) ([], []) :=
  UnifiedAllConcrete.nil (test := GTerm.unprimed)

theorem UnifiedNamesUnprimed.keep {u : Unified Sig} (hu : UnifiedNamesUnprimed u)
    {l r : Sig.GTermPattern} (hl : l.unprimed = true) (hr : r.unprimed = true) :
    UnifiedNamesUnprimed (u.1, (l, r) :: u.2) :=
  UnifiedAllConcrete.keep (test := GTerm.unprimed) hu hl hr

theorem unifyTerm_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.unprimed = true → q.unprimed = true → UnifiedNamesUnprimed u →
      UnifiedNamesUnprimed u' :=
  unifyTerm_allConcrete (test := GTerm.unprimed) T sorted

theorem unifyTermList_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.unprimed = true) → (∀ y ∈ ys, y.unprimed = true) →
      UnifiedNamesUnprimed u → UnifiedNamesUnprimed u' :=
  unifyTermList_allConcrete (test := GTerm.unprimed) T sorted

theorem unifyFact_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId)
    {F G : GFactPattern Sig} {u : Unified Sig} (h : unifyFact T sorted F G = some u)
    (hF : F.unprimed = true) (hG : G.unprimed = true) : UnifiedNamesUnprimed u :=
  unifyFact_allConcrete (test := GTerm.unprimed) T sorted h hF hG

theorem unifyAction_namesUnprimed (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.unprimed = true) (hB : B.unprimed = true) :
    UnifiedNamesUnprimed u :=
  unifyAction_allConcrete (test := GTerm.unprimed) T sorted h hA hB

theorem Unified.equations_namesUnprimed {u : Unified Sig} (hu : UnifiedNamesUnprimed u)
    (off : Nat) :
    NamesUnprimed (u.equations off) :=
  Unified.equations_allConcrete (test := GTerm.unprimed) hu off

theorem matchedRuleBody_namesUnprimed {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : ruleUnprimed lr = true) (hσ : σ.Unprimed) (off : Nat) (p : TimeMetaId) :
    NamesUnprimed (matchedRuleBody lr σ off p) :=
  matchedRuleBody_allConcrete (test := GTerm.unprimed) hlr hσ off p

theorem unifiedRuleBody_namesUnprimed {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : ruleUnprimed lr = true) (hu : UnifiedNamesUnprimed u) (off : Nat)
    (p : TimeMetaId) : NamesUnprimed (unifiedRuleBody lr u off p) :=
  unifiedRuleBody_allConcrete (test := GTerm.unprimed) hlr hu off p

theorem nodeBody_namesUnprimed {n : Node Sig} (hn : n.unprimed = true) (p : TimeMetaId) :
    NamesUnprimed (nodeBody n p) :=
  nodeBody_allConcrete (test := GTerm.unprimed) hn p

theorem exploitPremises_namesUnprimed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {n : Node Sig} (hn : n.unprimed = true) (s : TimeMetaId) (base : Nat) :
    NamesUnprimed (exploitPremises registry n s base) :=
  exploitPremises_allConcrete (test := GTerm.unprimed) registry hn s base

theorem withExploit_namesUnprimed (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : NamesUnprimed body) (base : Nat) :
    NamesUnprimed (withExploit registry body base) :=
  withExploit_allConcrete (test := GTerm.unprimed) registry h base

theorem stepRecord_namesUnprimed {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} (hlr : ruleUnprimed lr = true)
    (hσ : SubstUnprimed σ) (d : TimeMetaId) : NamesUnprimed (stepRecord lr σ d) :=
  stepRecord_allConcrete (test := GTerm.unprimed) hlr hσ d

theorem kuImplicitAdded_namesUnprimed (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.unprimed = true) →
      NamesUnprimed (kuImplicitAdded c j k as) :=
  kuImplicitAdded_allConcrete (test := GTerm.unprimed) c j

theorem coerceAtSlot_namesUnprimed (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) {t : Sig.GTermPattern} (ht : t.unprimed = true)
    (j : TimeMetaId) : NamesUnprimed (coerceAtSlot registry heads t j) :=
  coerceAtSlot_allConcrete (test := GTerm.unprimed) registry heads ht j

theorem actionArgEquations_namesUnprimed {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.unprimed = true) (hB : B.unprimed = true) :
    ∀ e ∈ eqs, e.1.unprimed = true ∧ e.2.unprimed = true :=
  actionArgEquations_allConcrete (test := GTerm.unprimed) h hA hB

theorem namesUnprimed_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.unprimed = true ∧ e.2.unprimed = true) :
    NamesUnprimed (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  allConcrete_eqTerms (test := GTerm.unprimed) h

theorem unprimed_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.unprimed = true →
      (φ.peelAllAux xs is).2.2.unprimed = true :=
  allConcrete_peelAllAux (test := GTerm.unprimed) φ

theorem unprimed_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.unprimed = true → ∀ d ∈ φ.disjuncts,
      d.unprimed = true :=
  allConcrete_of_mem_disjuncts (test := GTerm.unprimed)

theorem unprimed_canonTEqAll :
    ∀ (φ : NNFFormula Sig), (canonTEqAll φ).unprimed = φ.unprimed :=
  allConcrete_canonTEqAll (test := GTerm.unprimed)

theorem unprimed_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.unprimed = true) →
      (orList ds).unprimed = true :=
  allConcrete_orList (test := GTerm.unprimed)

theorem instantiateE_unprimed {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.unprimed = true)
    (hσ : σb.Unprimed) : ψ.unprimed = true :=
  instantiateE_allConcrete (test := GTerm.unprimed) h hφ hσ

/-- **Every case puts constraints whose names have no prime in front of the context.** -/
def AddsNamesUnprimed (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ NamesUnprimed X

/-- **No case of a reduction has a name with a prime.** -/
def CasesNamesUnprimed (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, NamesUnprimed c.2

theorem AddsNamesUnprimed.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsNamesUnprimed ctx cases) (hctx : NamesUnprimed ctx) : CasesNamesUnprimed cases :=
  AddsAllConcrete.cases (test := GTerm.unprimed) h hctx

theorem AddsNamesUnprimed.case {ctx X : Ctx Sig} {next : Supply} (h : NamesUnprimed X) :
    AddsNamesUnprimed ctx [next.case X ctx] :=
  AddsAllConcrete.case (test := GTerm.unprimed) h

theorem AddsNamesUnprimed.nil {ctx : Ctx Sig} : AddsNamesUnprimed ctx [] :=
  AddsAllConcrete.nil (test := GTerm.unprimed)

theorem AddsNamesUnprimed.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsNamesUnprimed ctx A) (hB : AddsNamesUnprimed ctx B) :
    AddsNamesUnprimed ctx (A ++ B) :=
  AddsAllConcrete.append (test := GTerm.unprimed) hA hB

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- No name of a rule of the registry has a prime, under the scope's checks. -/
local notation "RegistryUnprimed" =>
  RulesUnprimed registry

theorem actionOriginBranches_namesUnprimed [RegistryEvidence registry]
    (hreg : RegistryUnprimed) {A : GActionPattern Sig} (hA : A.unprimed = true)
    (slot : TimeMetaId) :
    AddsNamesUnprimed ctx (actionOriginBranches registry next ctx A slot) :=
  actionOriginBranches_allConcrete (test := GTerm.unprimed) registry hreg hA slot

theorem nodeActionBranches_namesUnprimed {n : Node Sig} (hn : n.unprimed = true)
    {A : GActionPattern Sig} (hA : A.unprimed = true) :
    AddsNamesUnprimed ctx (nodeActionBranches registry next ctx n A) :=
  nodeActionBranches_allConcrete (test := GTerm.unprimed) registry hn hA

theorem freshUnique_namesUnprimed [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    AddsNamesUnprimed ctx cases :=
  freshUnique_allConcrete (test := GTerm.unprimed) registry h

theorem copyWith_namesUnprimed {a b : TermMetaId} {c d : Constraint Sig}
    (hc : c.unprimed = true) (h : copyWith a b c = some d) : d.unprimed = true :=
  copyWith_allConcrete (test := GTerm.unprimed) hc h

theorem copyAssigned_namesUnprimed {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (hc : c.unprimed = true) (h : copyAssigned A c = some d) : d.unprimed = true :=
  copyAssigned_allConcrete (test := GTerm.unprimed) hc h

theorem splitEq_namesUnprimed (hctx : NamesUnprimed ctx) {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsNamesUnprimed ctx cases :=
  splitEq_allConcrete (test := GTerm.unprimed) hctx h

theorem consumerCollide_namesUnprimed [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsNamesUnprimed ctx cases :=
  consumerCollide_allConcrete (test := GTerm.unprimed) registry h

theorem splitAtoms_namesUnprimed (hctx : NamesUnprimed ctx) {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsNamesUnprimed ctx cases :=
  splitAtoms_allConcrete (test := GTerm.unprimed) registry hctx h

theorem instantiate_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hσ : σ.all (fun b => b.2.unprimed) = true)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsNamesUnprimed ctx cases :=
  instantiate_allConcrete (test := GTerm.unprimed) registry hctx hσ h

theorem openExistsMsg_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsNamesUnprimed ctx cases :=
  openExistsMsg_allConcrete (test := GTerm.unprimed) hctx h

theorem kuLog_namesUnprimed [RegistryEvidence registry] (hctx : NamesUnprimed ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsNamesUnprimed ctx cases :=
  kuLog_allConcrete (test := GTerm.unprimed) registry hctx h

theorem kuFact_namesUnprimed [RegistryEvidence registry] (hctx : NamesUnprimed ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kuFact_allConcrete (test := GTerm.unprimed) registry hctx h

theorem inLog_namesUnprimed [RegistryEvidence registry] (hctx : NamesUnprimed ctx)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsNamesUnprimed ctx cases :=
  inLog_allConcrete (test := GTerm.unprimed) registry hctx h

theorem openExistsAction_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsNamesUnprimed ctx cases :=
  openExistsAction_allConcrete (test := GTerm.unprimed) hctx h

theorem decomposeFormula_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsNamesUnprimed ctx cases :=
  decomposeFormula_allConcrete (test := GTerm.unprimed) hctx h

end Checkers

theorem materializeFrom_namesUnprimed (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.unprimed = true) →
      NamesUnprimed (FactSourceCase.materializeFrom q k Fs) :=
  materializeFrom_allConcrete (test := GTerm.unprimed) q

theorem materializeConcluded_namesUnprimed (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)), (∀ F ∈ Fs, F.unprimed = true) →
      NamesUnprimed (FactSourceCase.materializeConcluded q k Fs) :=
  materializeConcluded_allConcrete (test := GTerm.unprimed) q

theorem FactSourceCase.Unprimed.added {c : FactSourceCase Sig} (h : c.Unprimed)
    (q : TimeMetaId) (k : Nat) : NamesUnprimed (c.added q k) :=
  FactSourceCase.AllConcrete.added (test := GTerm.unprimed) h q k

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- No name of a rule of the registry has a prime, under the scope's checks. -/
local notation "RegistryUnprimed" =>
  RulesUnprimed registry

theorem producerBranches_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    {F : GFactPattern Sig} (hF : F.unprimed = true) (slot : TimeMetaId) :
    AddsNamesUnprimed ctx (producerBranches registry refs next ctx F slot) :=
  producerBranches_allConcrete (test := GTerm.unprimed) registry hreg refs hsrc.toAllConcreteSources
    hF slot

theorem producerCases_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (hctx : NamesUnprimed ctx) {F : GFactPattern Sig} (hF : F.unprimed = true)
    (slot : TimeMetaId) : AddsNamesUnprimed ctx (producerCases registry refs next ctx F slot) :=
  producerCases_allConcrete (test := GTerm.unprimed) registry hreg refs hsrc.toAllConcreteSources
    hctx hF slot

theorem producer_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (hctx : NamesUnprimed ctx) {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsNamesUnprimed ctx cases :=
  producer_allConcrete (test := GTerm.unprimed) registry hreg refs hsrc.toAllConcreteSources hctx h

theorem producerAt_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (hctx : NamesUnprimed ctx) {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsNamesUnprimed ctx cases :=
  producerAt_allConcrete (test := GTerm.unprimed) registry hreg refs hsrc.toAllConcreteSources hctx
    h

end Checkers

theorem conjSignedAtoms_namesUnprimed :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.unprimed = true →
        ∀ sa ∈ atoms, sa.2.toTrace.unprimed = true :=
  conjSignedAtoms_allConcrete (test := GTerm.unprimed)

theorem FormulaAtom.renameSlot_unprimed (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.unprimed = a.toTrace.unprimed :=
  FormulaAtom.renameSlot_allConcrete (test := GTerm.unprimed) src dst a

theorem unifyPartsN_namesUnprimed (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.unprimed = true → r.unprimed = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.unprimed = true ∧ e.2.unprimed = true :=
  unifyPartsN_allConcrete (test := GTerm.unprimed) argwise

theorem unifyParts_namesUnprimed (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.unprimed = true) (hr : r.unprimed = true) :
    ∀ e ∈ eqs, e.1.unprimed = true ∧ e.2.unprimed = true :=
  unifyParts_allConcrete (test := GTerm.unprimed) T h hl hr

theorem logsKUAfter_namesUnprimed (T : GTheory Sig) {X : Ctx Sig} (hX : NamesUnprimed X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.unprimed = true :=
  logsKUAfter_allConcrete (test := GTerm.unprimed) T hX h

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

/-- No name of a rule of the registry has a prime, under the scope's checks. -/
local notation "RegistryUnprimed" =>
  RulesUnprimed registry

theorem rewriteObserved_namesUnprimed (hctx : NamesUnprimed ctx) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsNamesUnprimed ctx cases :=
  rewriteObserved_allConcrete (test := GTerm.unprimed) hctx h

theorem rewriteFact_namesUnprimed (hctx : NamesUnprimed ctx) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) :
    AddsNamesUnprimed ctx cases :=
  rewriteFact_allConcrete (test := GTerm.unprimed) hctx h

theorem decomposeResolved_namesUnprimed (hctx : NamesUnprimed ctx) {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : AddsNamesUnprimed ctx cases :=
  decomposeResolved_allConcrete (test := GTerm.unprimed) registry hctx h

theorem decomposeTermEq_namesUnprimed (hctx : NamesUnprimed ctx) {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsNamesUnprimed ctx cases :=
  decomposeTermEq_allConcrete (test := GTerm.unprimed) registry hctx h

theorem openExistsFormula_namesUnprimed (hctx : NamesUnprimed ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsNamesUnprimed ctx cases :=
  openExistsFormula_allConcrete (test := GTerm.unprimed) hctx h

theorem chainUnique_namesUnprimed [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsNamesUnprimed ctx cases :=
  chainUnique_allConcrete (test := GTerm.unprimed) registry h

theorem nodeEq_namesUnprimed (hctx : NamesUnprimed ctx) {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsNamesUnprimed ctx cases :=
  nodeEq_allConcrete (test := GTerm.unprimed) hctx h

theorem solvePremiseBranches_namesUnprimed [RegistryEvidence registry]
    (hreg : RegistryUnprimed) {P : GFactPattern Sig} (hP : P.unprimed = true)
    (t : TimeMetaId) (l : Nat) :
    AddsNamesUnprimed ctx (solvePremiseBranches registry next ctx P t l) :=
  solvePremiseBranches_allConcrete (test := GTerm.unprimed) registry hreg hP t l

theorem kdPremiseBranch_namesUnprimed (t : TimeMetaId) (l : Nat) :
    AddsNamesUnprimed ctx [kdPremiseBranch next ctx t l] :=
  kdPremiseBranch_allConcrete (test := GTerm.unprimed) t l

theorem solvePremise_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (hctx : NamesUnprimed ctx) {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsNamesUnprimed ctx cases :=
  solvePremise_allConcrete (test := GTerm.unprimed) registry hreg hctx h

theorem edgeUnique_namesUnprimed {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) :
    AddsNamesUnprimed ctx cases :=
  edgeUnique_allConcrete (test := GTerm.unprimed) h

theorem solveAction_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (hctx : NamesUnprimed ctx) {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsNamesUnprimed ctx cases :=
  solveAction_allConcrete (test := GTerm.unprimed) registry hreg hctx h

theorem splitNotBefore_namesUnprimed {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsNamesUnprimed ctx cases :=
  splitNotBefore_allConcrete (test := GTerm.unprimed) h

theorem chainStep_namesUnprimed [RegistryEvidence registry] (hreg : RegistryUnprimed)
    (hctx : NamesUnprimed ctx) {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsNamesUnprimed ctx cases :=
  chainStep_allConcrete (test := GTerm.unprimed) registry hreg hctx h

theorem irreducibleEq_namesUnprimed (hctx : NamesUnprimed ctx) {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsNamesUnprimed ctx cases :=
  irreducibleEq_allConcrete (test := GTerm.unprimed) registry hctx h

theorem kuImplicit_namesUnprimed (hctx : NamesUnprimed ctx) {transparent : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kuImplicit_allConcrete (test := GTerm.unprimed) registry hctx h

theorem kuUnique_namesUnprimed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kuUnique_allConcrete (test := GTerm.unprimed) registry h

theorem kdUnique_namesUnprimed {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kdUnique_allConcrete (test := GTerm.unprimed) registry h

theorem kdBeforeKuAfter_namesUnprimed (hctx : NamesUnprimed ctx) {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : kdBeforeKuAfter registry heads next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kdBeforeKuAfter_allConcrete (test := GTerm.unprimed) registry hctx h

theorem kdBeforeKu_namesUnprimed (hctx : NamesUnprimed ctx) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kdBeforeKu_allConcrete (test := GTerm.unprimed) registry hctx h

theorem substitute_namesUnprimed (hctx : NamesUnprimed ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSubstituteReduction registry next ctx x t = some cases) :
    CasesNamesUnprimed cases :=
  substitute_allConcrete (test := GTerm.unprimed) registry hctx h

theorem normalize_namesUnprimed (hctx : NamesUnprimed ctx) {p q : Sig.GTermPattern}
    (hpq : (!p.unprimed || q.unprimed) = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) :
    CasesNamesUnprimed cases :=
  normalize_allConcrete (test := GTerm.unprimed) registry hctx hpq h

/-- **No name of a leaf of a source table has a prime.**  An entry's case is one of them,
renamed into the using context.  The empty table has none. -/
def TableNamesUnprimed (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, NamesUnprimed leaf

theorem tableSolveActionCases?_namesUnprimed [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : TableNamesUnprimed table) (hctx : NamesUnprimed ctx)
    {s : TimeMetaId} {A : GActionPattern Sig}
    (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsNamesUnprimed ctx cases :=
  tableSolveActionCases?_allConcrete (test := GTerm.unprimed) registry ht hctx h

theorem unionPatternParts_namesUnprimed (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.unprimed = true →
      ∀ q ∈ unionPatternParts u p, q.unprimed = true :=
  unionPatternParts_allConcrete (test := GTerm.unprimed) u

theorem kuUnion_namesUnprimed (hctx : NamesUnprimed ctx) {unions : List Sig.FunSym}
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsNamesUnprimed ctx cases :=
  kuUnion_allConcrete (test := GTerm.unprimed) registry hctx h

end Checkers

theorem checkReductionFrom_namesUnprimed (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesUnprimed registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesUnprimed ctx) (hr : r.dataUnprimed = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) :
    CasesNamesUnprimed cases :=
  checkReductionFrom_allConcrete (test := GTerm.unprimed) registry hreg hv hg refs
    hsrc.toAllConcreteSources hctx hr h

theorem checkReductionFromR_namesUnprimed (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (hreg : RulesUnprimed registry)
    (hv : registry.theory.variants = []) (hg : registry.theory.groups = [])
    (refs : List (SourceRefinement registry)) (hsrc : PrimeFreeSources refs)
    (D : CriteriaData Sig) (ht : TableNamesUnprimed D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hctx : NamesUnprimed ctx) (hr : r.dataUnprimed = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesNamesUnprimed cases :=
  checkReductionFromR_allConcrete (test := GTerm.unprimed) registry hreg hv hg refs
    hsrc.toAllConcreteSources D ht hctx hr h

theorem NNFFormula.unprimed_eq_formulaArgs :
    ∀ φ : NNFFormula Sig, φ.unprimed = (SolvedForm.formulaArgs φ).all GTermPattern.unprimed :=
  NNFFormula.allConcrete_eq_formulaArgs (test := GTerm.unprimed)

theorem factArgs_unprimed {F : GFactPattern Sig} :
    (SolvedForm.factArgs F).all GTermPattern.unprimed = F.unprimed :=
  factArgs_allConcrete (test := GTerm.unprimed)

theorem actionArgs_unprimed {A : GActionPattern Sig} :
    (SolvedForm.actionArgs A).all GTermPattern.unprimed = A.unprimed :=
  actionArgs_allConcrete (test := GTerm.unprimed)

theorem constraintArgs_unprimed {c : Constraint Sig} (h : c.unprimed = true) :
    ∀ p ∈ SolvedForm.constraintArgs c, p.unprimed = true :=
  constraintArgs_allConcrete (test := GTerm.unprimed) h

/-- **A context whose names have no prime passes the scope's check** (`Ctx.unprimedNamesB`). -/
theorem _root_.Tamalean.Core.Refutation.Checker.NamesUnprimed.unprimedNamesB {X : Ctx Sig}
    (h : NamesUnprimed X) : X.unprimedNamesB = true :=
  _root_.Tamalean.Core.Refutation.Checker.AllConcrete.allConcreteB (test := GTerm.unprimed) h

/-- **A context of formulas only that passes the scope's check has no name with a prime**, as
the scope asks of a seed (`Ctx.formulasOnlyB`, `Ctx.unprimedNamesB`). -/
theorem namesUnprimed_of_unprimedNamesB {X : Ctx Sig} (hf : X.formulasOnlyB = true)
    (hn : X.unprimedNamesB = true) : NamesUnprimed X :=
  allConcrete_of_allConcreteB (test := GTerm.unprimed) hf hn

/-- **No public name of a rule of the registry has a prime** (`RulesUnprimed`), where the scope's
check finds none in its facts and actions (`GRuleRegistry.unprimedNamesB`) and its side
conditions are sort conditions on variables (`GRuleRegistry.sidesOnVariablesB`). -/
theorem rulesUnprimed_of_unprimedNamesB {registry : GRuleRegistry Sig}
    (hn : registry.unprimedNamesB = true) (hs : registry.sidesOnVariablesB = true) :
    RulesUnprimed registry :=
  rulesAllConcrete_of_allConcreteB (test := GTerm.unprimed) hn hs

/-- **No context the checker reaches from a seed whose names have no prime has one**
(`NamesUnprimed`): no public name of its nodes' instances, facts, actions, equations, sort
conditions and formulas, and none of the rules of its nodes.  On a registry whose rules have none
(`RulesUnprimed`), over a carrier without a table of variants and without a group, with sources
that keep a context's names without a prime (`PrimeFreeSources`) and a source table whose leaves
have none (`TableNamesUnprimed`).  Every reduction `Reached` follows has data without such a name
(`Reduction.dataUnprimed`), and each of its cases has none
(`checkReductionFromR_namesUnprimed`). -/
theorem Reached.namesUnprimed {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hreg : RulesUnprimed registry) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hsrc : PrimeFreeSources refs)
    (ht : TableNamesUnprimed D.table) (hseed : NamesUnprimed ctx₀)
    (h : Reached registry refs D ctx₀ ctx) : NamesUnprimed ctx :=
  Reached.allConcrete (test := GTerm.unprimed) hreg hv hg hsrc.toAllConcreteSources ht hseed
    (fun _ hu _ => hu) h

end Tamalean.Core.Refutation.Search
