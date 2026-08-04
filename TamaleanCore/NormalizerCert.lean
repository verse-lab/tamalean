import TamaleanCore.RefutationChecker

/-!
# Checked source-normalizer certificates

`SourceNormalizer` is deliberately semantic: an arbitrary reducer may be
attached to a source refinement when it comes with a proof that one of its
output contexts is realised.  That is the right escape hatch for hand-written
source lemmas, but it is not by itself a certificate boundary for an untrusted
preprocessor.

This file supplies that boundary for the important **refuting** case.  An
untrusted preprocessor returns a finite `Refutation.Plan` for the current
context.  The verified `checkPlan` recomputes every reduction, source case, and
closer.  Only when the plan checks does the reducer return `some []`: the empty
list says that the current source branch is impossible.  Soundness follows
immediately from `checkPlan_sound`; a realised input context would contradict
the checked plan.

The zero-hint constructor checks with `refs := []`, hence all `producer`
reductions use conservative raw sources and cannot recursively invoke the
normalizer being constructed.  An explicit-refinement variant is also exposed
for layering already-constructed, independently sound normalizers.  Callers
must keep that dependency graph acyclic for computation to terminate.

This is intentionally only the checked Phase-A/Phase-B boundary.  It does not
yet implement the search that discovers a plan, nor a cyclic/SCC certificate
capable of summarising an unbounded destructor chase.
-/

namespace TamaleanCore

open Refutation Refutation.Checker

variable {Sig : GProtocolSignature}

/-- Finite data emitted by a source-normalization preprocessor.

The wrapper is intentionally small: `Plan` already records every reduction and
every branch needed for deterministic replay. -/
structure NormalizerCert (Sig : GProtocolSignature) where
  plan : Plan Sig

/-- An untrusted preprocessor.  It may use arbitrary search heuristics; its
output has no force until `NormalizerCert.check` accepts it. -/
abbrev NormalizerPreprocessor (Sig : GProtocolSignature) :=
  Ctx Sig -> Option (NormalizerCert Sig)

namespace NormalizerCert

/-- Executable certificate validation.  This is the same structural checker
used for top-level refutation plans, parameterised by the source refinements
that the certificate is allowed to consult. -/
def check (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (cert : NormalizerCert Sig) : Bool :=
  checkPlan registry refs ctx cert.plan

end NormalizerCert

/-- Run an untrusted preprocessor and expose an empty normalized case split only
after its finite plan has passed the executable checker.

Returning `some []` is useful at a `producer` node: it certifies that the whole
current context is inconsistent, so that source branch has no successor. -/
def runNormalizerPreprocessor (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    (search : NormalizerPreprocessor Sig) (ctx : Ctx Sig) :
    Option (List (Ctx Sig)) :=
  match search ctx with
  | none => none
  | some cert =>
      if cert.check registry refs ctx then some [] else none

/-- Kernel-level meaning of successful preprocessing: if the checked runner
returns any result, the input context cannot be realised in a valid,
fresh-unique trace.  The result is currently necessarily `[]`; quantifying over
it keeps the theorem convenient for `SourceNormalizer.sound`. -/
theorem runNormalizerPreprocessor_refutes
    (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    (search : NormalizerPreprocessor Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {ctx : Ctx Sig} {ctxs : List (Ctx Sig)}
    (hred : runNormalizerPreprocessor registry refs search ctx = some ctxs)
    (hreal : CtxRealized registry dt ctx) : False := by
  unfold runNormalizerPreprocessor at hred
  cases hs : search ctx with
  | none =>
      rw [hs] at hred
      simp at hred
  | some cert =>
      rw [hs] at hred
      change (if cert.check registry refs ctx then some [] else none) = some ctxs at hred
      cases hc : cert.check registry refs ctx with
      | false =>
          rw [hc] at hred
          simp at hred
      | true =>
          apply checkPlan_sound registry refs htr hfu cert.plan ctx
          · simpa [NormalizerCert.check] using hc
          · exact hreal

namespace SourceNormalizer

/-- Construct a semantic source normalizer from an untrusted checked-plan
preprocessor, allowing an explicit list of previously established source
refinements during replay.

The constructor is sound for every such list because each refinement already
contains its own semantic proof.  For executable preprocessing, the caller must
not put the normalizer currently being defined back into `refs`; use
`ofCheckedPlanSearch` below for the intrinsically acyclic zero-hint case. -/
def ofCheckedPlanSearchUsing (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig)
    (search : NormalizerPreprocessor Sig) : SourceNormalizer registry F where
  reduce := runNormalizerPreprocessor registry refs search
  sound := by
    intro dt htr hfu ctx ctxs hred _hfact hreal
    exact (runNormalizerPreprocessor_refutes registry refs search
      htr hfu hred hreal).elim

/-- Zero-hint checked normalizer constructor.

Certificates are replayed with no user source refinements.  Consequently every
`producer` in the plan uses conservative `rawSources`, and the constructed
normalizer cannot call itself. -/
def ofCheckedPlanSearch (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (search : NormalizerPreprocessor Sig) : SourceNormalizer registry F :=
  ofCheckedPlanSearchUsing registry [] F search

end SourceNormalizer

/-! ## Small computation check -/

section

variable (Sig : GProtocolSignature)

private def contradictoryCtx (A : GActionPattern Sig) : Ctx Sig :=
  [Constraint.observed A ⟨0⟩,
   .formula (.atom false (.action A ⟨0⟩))]

private def closeContradiction : NormalizerPreprocessor Sig :=
  fun _ => some { plan := .close .contra }

example (registry : GRuleRegistry Sig) (A : GActionPattern Sig) :
    runNormalizerPreprocessor registry [] (closeContradiction Sig)
      (contradictoryCtx Sig A) = some [] := by
  simp [runNormalizerPreprocessor, closeContradiction,
    NormalizerCert.check, contradictoryCtx, checkPlan, checkCloser,
    Constraint.observed]

end

end TamaleanCore
