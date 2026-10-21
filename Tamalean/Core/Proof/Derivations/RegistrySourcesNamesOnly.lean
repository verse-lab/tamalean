import Tamalean.Core.Proof.Derivations.RegistrySourcesAllConcrete
import Tamalean.Core.Proof.Sources.NamesOnlySources

/-!
# The derived default sources keep a context writing names only

On a registry whose rules write names only as concrete terms, for a query and a context that
write names only, every case of the sources the frontend derives writes names only
(`derivedDefaultSourcesStructural_namesOnly`).  That is what the invariant that every context the
checker reaches writes names only takes of a model's sources (`NamesOnlySources`,
`Search.Reached.namesOnly`); the frontend registers it next to `PrimeFreeSources`.

Every definition and theorem here is the one of `RegistrySourcesAllConcrete.lean` at the test
`GTerm.isName`, under the name the rest of the library uses: a definition keeps its text, which
unfolds to the generic one at that test, and a theorem is the generic one's instance.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem pathTerms_namesOnly :
    ∀ (p : Sig.GTermPattern) (path : List (Nat × Nat)), p.namesOnly = true →
      ∀ x ∈ pathTerms p path, x.namesOnly = true :=
  pathTerms_allConcrete (test := GTerm.isName)

theorem pathSteps_namesOnly {p : Sig.GTermPattern} (hp : p.namesOnly = true)
    (path : List (Nat × Nat)) : ∀ F ∈ pathSteps p path, F.namesOnly = true :=
  pathSteps_allConcrete (test := GTerm.isName) hp path

namespace DerivedSources.Keyed

theorem alignBind_namesOnly :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), t.namesOnly = true → σ.NamesOnly →
      (alignBind p t σ).NamesOnly :=
  alignBind_allConcrete (test := GTerm.isName)

theorem alignBindList_namesOnly :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ t ∈ ts, t.namesOnly = true) → σ.NamesOnly →
      (alignBindList ps ts σ).NamesOnly :=
  alignBindList_allConcrete (test := GTerm.isName)

theorem linkSubst_namesOnly {p t : Sig.GTermPattern} (ht : t.namesOnly = true)
    (ceil : Nat) : SubstNamesOnly (linkSubst (positionBind p t) ceil) :=
  linkSubst_allConcrete (test := GTerm.isName) ht ceil

theorem collectSub_namesOnly (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.namesOnly = true →
      ∀ q ∈ collectSub moves op, q.1.namesOnly = true ∧ ∀ k ∈ q.2, k.namesOnly = true :=
  collectSub_allConcrete (test := GTerm.isName) moves

theorem collectSubArgs_namesOnly (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.namesOnly = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.namesOnly = true) →
      ∀ q ∈ collectSubArgs moves g n all i as,
        q.1.namesOnly = true ∧ ∀ k ∈ q.2, k.namesOnly = true :=
  collectSubArgs_allConcrete (test := GTerm.isName) moves g n all hall

theorem collectPos_namesOnly (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.namesOnly = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, k.namesOnly = true :=
  collectPos_allConcrete (test := GTerm.isName) moves

theorem collectArgs_namesOnly (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.namesOnly = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.namesOnly = true) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, k.namesOnly = true :=
  collectArgs_allConcrete (test := GTerm.isName) moves g n all hall

theorem positionCase_namesOnly {rules : List Nat} {op t : Sig.GTermPattern} {ceil : Nat}
    {q : Reached Sig Sig.GTermPattern} {c : FactSourceCase Sig}
    (h : positionCase rules op t ceil q = some c) (hop : op.namesOnly = true)
    (ht : t.namesOnly = true)
    (hq : q.1.namesOnly = true ∧ ∀ k ∈ q.2, k.namesOnly = true) :
    c.NamesOnly :=
  positionCase_allConcrete (test := GTerm.isName) h hop ht hq

theorem compoundKDCases_namesOnly (registry : GRuleRegistry Sig) (hreg : RulesNamesOnly registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.namesOnly = true) (next : Supply) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.NamesOnly :=
  compoundKDCases_allConcrete (test := GTerm.isName) registry hreg axioms ht next

theorem compoundKUCases_namesOnly (registry : GRuleRegistry Sig) (hreg : RulesNamesOnly registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (ht : (GTermPattern.func f args).namesOnly = true)
    (next : Supply) : ∀ c ∈ compoundKUCases registry axioms f args next, c.NamesOnly :=
  compoundKUCases_allConcrete (test := GTerm.isName) registry hreg axioms ht next

theorem ctxPin?_namesOnly {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    (hctx : NamesOnly ctx) {F' : GFactPattern Sig} {σ : Bindings Sig}
    (h : ctxPin? R slot ctx = some (F', σ)) : SubstNamesOnly σ.toSubst :=
  ctxPin?_allConcrete (test := GTerm.isName) hctx h

theorem caseSubst_namesOnly {x : TermMetaId} {pin : Option (Bindings Sig)} {ceil : Nat}
    {t : Sig.GTermPattern} (ht : t.namesOnly = true)
    (hpin : ∀ σ ∈ pin, SubstNamesOnly σ.toSubst) :
    SubstNamesOnly (caseSubst x pin ceil t) :=
  caseSubst_allConcrete (test := GTerm.isName) ht hpin

theorem freshKDCases_namesOnly (registry : GRuleRegistry Sig) (hreg : RulesNamesOnly registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.namesOnly = true) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) {ctx : Ctx Sig} (hctx : NamesOnly ctx)
    (shape : List (Nat × Nat) → DerivationShape) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.NamesOnly :=
  freshKDCases_allConcrete (test := GTerm.isName) registry hreg axioms ht R slot next hctx shape

/-- The source of `KU` of a constructor application keeps a context writing names only. -/
theorem compoundKUFlat_along_keepsNamesOnly (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (compoundKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle t hokt).KeepsNamesOnly :=
  compoundKUFlat_along_keepsAllConcrete (test := GTerm.isName) registry axioms ps hrules hps hdecon
    hpayload hflat hal hwfout atomic hatomOK horacle t hokt

end DerivedSources.Keyed

namespace RegistrySources

open Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed

/-- **The derived default sources keep a context writing names only**: every refinement of each
of the five families. -/
theorem derivedDefaultSources_keepsNamesOnly (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck,
      r.KeepsNamesOnly :=
  derivedDefaultSources_keepsAllConcrete (test := GTerm.isName) registry axioms ps heads hrules hal
    hcheck

/-- **The derived default sources over a structural carrier keep a context writing names only**:
the requirement the invariant that every context the checker reaches writes names only takes of
a model's sources (`NamesOnlySources`), for the sources the frontend registers for a model
without an equational builtin.  Generic in the model; the frontend registers it as the model's
instance. -/
theorem derivedDefaultSourcesStructural_namesOnly (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    NamesOnlySources
      (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨(derivedDefaultSourcesStructural_allConcrete (test := GTerm.isName) registry axioms ps heads
    hrules hcheck).keeps⟩

end RegistrySources

end Tamalean.Core
