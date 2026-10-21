import Tamalean.Core.Proof.Derivations.RegistrySourcesAllConcrete
import Tamalean.Core.Proof.Sources.PrimeFreeSources

/-!
# The derived default sources keep a context's names without a prime

On a registry whose rules have no name with a prime, for a query and a context that have none, no
case of the sources the frontend derives has one (`derivedDefaultSourcesStructural_primeFree`).
That is what the invariant that no context the checker reaches has a name with a prime takes of a
model's sources (`PrimeFreeSources`, `Search.Reached.namesUnprimed`); the frontend registers it
next to `DestructorFreeSources`.

Every definition and theorem here is the one of `RegistrySourcesAllConcrete.lean` at the test
`GTerm.unprimed`, under the name the rest of the library uses: a definition keeps its text, which
unfolds to the generic one at that test, and a theorem is the generic one's instance.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem pathTerms_unprimed :
    ∀ (p : Sig.GTermPattern) (path : List (Nat × Nat)), p.unprimed = true →
      ∀ x ∈ pathTerms p path, x.unprimed = true :=
  pathTerms_allConcrete (test := GTerm.unprimed)

theorem pathSteps_unprimed {p : Sig.GTermPattern} (hp : p.unprimed = true)
    (path : List (Nat × Nat)) : ∀ F ∈ pathSteps p path, F.unprimed = true :=
  pathSteps_allConcrete (test := GTerm.unprimed) hp path

namespace DerivedSources.Keyed

theorem alignBind_unprimed :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), t.unprimed = true → σ.Unprimed →
      (alignBind p t σ).Unprimed :=
  alignBind_allConcrete (test := GTerm.unprimed)

theorem alignBindList_unprimed :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ t ∈ ts, t.unprimed = true) → σ.Unprimed →
      (alignBindList ps ts σ).Unprimed :=
  alignBindList_allConcrete (test := GTerm.unprimed)

theorem linkSubst_unprimed {p t : Sig.GTermPattern} (ht : t.unprimed = true)
    (ceil : Nat) : SubstUnprimed (linkSubst (positionBind p t) ceil) :=
  linkSubst_allConcrete (test := GTerm.unprimed) ht ceil

theorem collectSub_unprimed (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.unprimed = true →
      ∀ q ∈ collectSub moves op, q.1.unprimed = true ∧ ∀ k ∈ q.2, k.unprimed = true :=
  collectSub_allConcrete (test := GTerm.unprimed) moves

theorem collectSubArgs_unprimed (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.unprimed = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.unprimed = true) →
      ∀ q ∈ collectSubArgs moves g n all i as,
        q.1.unprimed = true ∧ ∀ k ∈ q.2, k.unprimed = true :=
  collectSubArgs_allConcrete (test := GTerm.unprimed) moves g n all hall

theorem collectPos_unprimed (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.unprimed = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, k.unprimed = true :=
  collectPos_allConcrete (test := GTerm.unprimed) moves

theorem collectArgs_unprimed (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.unprimed = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.unprimed = true) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, k.unprimed = true :=
  collectArgs_allConcrete (test := GTerm.unprimed) moves g n all hall

theorem positionCase_unprimed {rules : List Nat} {op t : Sig.GTermPattern} {ceil : Nat}
    {q : Reached Sig Sig.GTermPattern} {c : FactSourceCase Sig}
    (h : positionCase rules op t ceil q = some c) (hop : op.unprimed = true)
    (ht : t.unprimed = true)
    (hq : q.1.unprimed = true ∧ ∀ k ∈ q.2, k.unprimed = true) :
    c.Unprimed :=
  positionCase_allConcrete (test := GTerm.unprimed) h hop ht hq

theorem compoundKDCases_unprimed (registry : GRuleRegistry Sig) (hreg : RulesUnprimed registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.unprimed = true) (next : Supply) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.Unprimed :=
  compoundKDCases_allConcrete (test := GTerm.unprimed) registry hreg axioms ht next

theorem compoundKUCases_unprimed (registry : GRuleRegistry Sig) (hreg : RulesUnprimed registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (ht : (GTermPattern.func f args).unprimed = true)
    (next : Supply) : ∀ c ∈ compoundKUCases registry axioms f args next, c.Unprimed :=
  compoundKUCases_allConcrete (test := GTerm.unprimed) registry hreg axioms ht next

theorem ctxPin?_unprimed {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    (hctx : NamesUnprimed ctx) {F' : GFactPattern Sig} {σ : Bindings Sig}
    (h : ctxPin? R slot ctx = some (F', σ)) : SubstUnprimed σ.toSubst :=
  ctxPin?_allConcrete (test := GTerm.unprimed) hctx h

theorem caseSubst_unprimed {x : TermMetaId} {pin : Option (Bindings Sig)} {ceil : Nat}
    {t : Sig.GTermPattern} (ht : t.unprimed = true)
    (hpin : ∀ σ ∈ pin, SubstUnprimed σ.toSubst) :
    SubstUnprimed (caseSubst x pin ceil t) :=
  caseSubst_allConcrete (test := GTerm.unprimed) ht hpin

theorem freshKDCases_unprimed (registry : GRuleRegistry Sig) (hreg : RulesUnprimed registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.unprimed = true) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) {ctx : Ctx Sig} (hctx : NamesUnprimed ctx)
    (shape : List (Nat × Nat) → DerivationShape) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.Unprimed :=
  freshKDCases_allConcrete (test := GTerm.unprimed) registry hreg axioms ht R slot next hctx shape

theorem compoundKUFlat_along_keepsUnprimed (registry : GRuleRegistry Sig)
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
      hatomOK horacle t hokt).KeepsUnprimed :=
  compoundKUFlat_along_keepsAllConcrete (test := GTerm.unprimed) registry axioms ps hrules hps
    hdecon hpayload hflat hal hwfout atomic hatomOK horacle t hokt

end DerivedSources.Keyed

namespace RegistrySources

open Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed

theorem derivedDefaultSources_keepsUnprimed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck,
      r.KeepsUnprimed :=
  derivedDefaultSources_keepsAllConcrete (test := GTerm.unprimed) registry axioms ps heads hrules
    hal hcheck

/-- **The derived default sources over a structural carrier keep a context's names without a
prime**: the requirement the invariant that no context the checker reaches has a name with a
prime takes of a model's sources (`PrimeFreeSources`), for the sources the frontend registers for
a model without an equational builtin.  Generic in the model; the frontend registers it as the
model's instance. -/
theorem derivedDefaultSourcesStructural_primeFree (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    PrimeFreeSources
      (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨(derivedDefaultSourcesStructural_allConcrete (test := GTerm.unprimed) registry axioms ps heads
    hrules hcheck).keeps⟩

end RegistrySources

end Tamalean.Core
