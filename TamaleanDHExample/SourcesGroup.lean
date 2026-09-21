import TamaleanDHExample.Modulo
import TamaleanCore.DerivedSources
import TamaleanCore.Deduction
import TamaleanTheories.DHGroup.Sources

/-!
# Source refinements for the signed-DH model, over Tamarin's full DH theory

The counterpart of `Sources.lean` (which is stated over the exponent-commutation fragment)
for `Model.lean`.  Over the full theory the one-step analysis "learned via `KD`, or built
from the arguments" is false, because `exp(x, one) = x` and `(t^x)^inv(x) = t` let a
construction step *collapse* to an earlier-known term.  `DHGroup.ku_opaque_sources` adds
the third case, and this file packages all three as a `RefinedSources`.

**What the third case can and cannot say.**  Its witness is some earlier-known `u` having
the queried term as a subterm.  A precise DH cover would list the shapes `u` can take —
`t^e'` together with a cancelling `inv`, `inv(t)`, or a `mult`-product with `t` among its
factors — but the last of these is not a finite set of *patterns*: matching `t * ?rest`
needs AC matching, the engine's deferred component C.  So the case is stated as the
strongest thing patterns can express today, a fresh metavariable: sound, but a branch
the search cannot close.  This is exactly where Tamarin's per-builtin DH deduction rules
and normal-form conditions do their work.
-/

namespace TamaleanDHExample.SourcesGroup

open TamaleanCore TamaleanCore.DerivedSources TamaleanDHExample.DH TamaleanDHExample.Modulo

private abbrev Term := protocolSig.GTerm
private abbrev TermPattern := protocolSig.GTermPattern

private abbrev mv (i : Nat) : TermPattern := .metaVar ⟨i⟩

/-- The generated registry has the standard attacker-prefix shape required by
the generic producer classifiers. -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-! ## Checked refinements for signatures and wire formats -/

/-- The source alternatives for any non-DH constructor, over the full theory: three cases. -/
def nonExpKUAlternatives (f : Fun) (args : List TermPattern)
    (ctx : Refutation.Checker.Ctx protocolSig) :
    Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := s!"{protocolSig.funName f} learned via KD"
      ingredientFacts := [.KD (.func f args)] },
    { description := s!"{protocolSig.funName f} constructed from its arguments"
      ingredientFacts := args.map GFactPattern.KU },
    { description := s!"{protocolSig.funName f} collapsed out of an earlier-known term"
      ingredientFacts := [.KU (.metaVar ⟨Refutation.Checker.ctxTermCeil ctx⟩)] }]

/-- Package `DHGroup.ku_opaque_sources` in the source-refinement interface consumed by
the checked search.  The third case introduces one fresh metavariable (above the
context's ceiling) for the earlier-known term the query collapsed out of. -/
def nonExpKURefined (f : Fun) (hf : TamaleanTheories.DHGroup.opaqueGate dhSyms f = true)
    (args : List TermPattern) :
    RefinedSources registry (.KU (.func f args)) where
  alternatives := nonExpKUAlternatives f args
  sound := by
    intro dt htr _hfu ctx cases hcases querySlot hknowledge hreal
    simp only [nonExpKUAlternatives, Option.some.injEq] at hcases
    subst cases
    obtain ⟨tv, iv, henv⟩ := hreal
    obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
    have hq : querySlot.val < Refutation.Checker.ctxSlotCeil ctx :=
      Refutation.Checker.slot_lt_ctxSlotCeil hknowledge
        (by simp [Refutation.Checker.Constraint.timeMetas])
    have hKU' : GFact.KU
        (registry.theory.normTerm (.func f (args.map (fun a => a.eval tv)))) ∈ state := by
      simpa [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, GTermPattern.eval_func] using hKU
    rcases TamaleanTheories.DHGroup.ku_opaque_sources registry_standard rfl f hf _ htr hpre hKU'
      with hKD | hargs | ⟨u, hu, hsub⟩
    · refine ⟨
        { description := s!"{protocolSig.funName f} learned via KD"
          ingredientFacts := [.KD (.func f args)] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
      intro F hF
      simp only [List.mem_singleton] at hF
      subst F
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, GTermPattern.eval_func,
        registry.theory.normTerm_idempotent] using hKD
    · refine ⟨
        { description := s!"{protocolSig.funName f} constructed from its arguments"
          ingredientFacts := args.map GFactPattern.KU }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
      intro F hF
      rw [List.mem_map] at hF
      obtain ⟨a, ha, rfl⟩ := hF
      have haEval : a.eval tv ∈ args.map (fun q => q.eval tv) :=
        List.mem_map_of_mem ha
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, registry.theory.normTerm_idempotent] using
          hargs (a.eval tv) haEval
    · -- collapsed out of `u`: one fresh metavariable, valued `u`
      refine ⟨
        { description := s!"{protocolSig.funName f} collapsed out of an earlier-known term"
          ingredientFacts := [.KU (.metaVar ⟨Refutation.Checker.ctxTermCeil ctx⟩)] },
        by simp, ?_⟩
      refine FactSourceCase.realized_of_reachable _ tv iv henv hq
        (tv.set ⟨Refutation.Checker.ctxTermCeil ctx⟩ u) ?_ ?_
      · intro c hc id hid
        have hlt := Refutation.Checker.le_ctxTermCeil_of_mem hc hid
        simp only [TermValuation.set]
        rw [if_neg]
        intro h; subst h; simp at hlt
      · intro F hF
        simp only [List.mem_singleton] at hF
        subst F
        simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
          GFactPattern.eval, TermValuation.set, registry.theory.normTerm_idempotent] using hu

/-- A reusable source schema for an applied non-exponent constructor. -/
def nonExpKUSources (f : Fun) (hf : TamaleanTheories.DHGroup.opaqueGate dhSyms f = true)
    (args : List TermPattern) :
    SourceRefinement registry where
  pattern := .KU (.func f args)
  sourcesFor := fun σ =>
    let args' := args.map (fun a => a.subst σ.toSubst)
    let query := GFactPattern.KU (.func f args')
    let result : Sources registry query :=
      { registry.rawSources query with
        refined := some (nonExpKURefined f hf args') }
    by
      simpa [query, args', GFactPattern.subst, GTermPattern.subst] using result


/-- Signature construction/deconstruction sources, uniformly for `sign(m,k)`. -/
def signatureKUSources : SourceRefinement registry :=
  nonExpKUSources .sign (by decide) [mv 0, mv 1]

/-- Transparent five-field wire-format sources. -/
def formatKUSources : SourceRefinement registry :=
  nonExpKUSources .format (by decide) [mv 0, mv 1, mv 2, mv 3, mv 4]

/-- Source refinements for the signed-DH proof search over the full theory. -/
def dhSources : List (SourceRefinement registry) :=
  [signatureKUSources, formatKUSources]

end TamaleanDHExample.SourcesGroup
