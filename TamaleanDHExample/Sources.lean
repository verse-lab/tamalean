import TamaleanDHExample.ModelComm
import TamaleanCore.DerivedSources
import TamaleanCore.Deduction
import TamaleanCore.TheorySources
import TamaleanTheories.DH.Sources

/-!
# Source refinements for the signed-DH model, over the FRAGMENT

This development runs against `ModelComm.lean` (`builtins: diffie-hellman-commutation`,
`TamaleanTheories.DH.theory`), **not** against `Model.lean`, which selects Tamarin's full
DH theory.  The reason is `ku_opaque_sources`: its shape hypothesis fails once the theory
has collapse rules.  Under the full theory `exp(t, one)` normalizes to `t`, so the
attacker can conclude `KU(f(args))` from a `kuApply[exp]` step whose premises are
`KU(f(args))` and `KU(one)` — and then "either learned via `KD`, or built from the
arguments" is false.  Tamarin rules such steps out with its normal-form conditions; the
theory-aware source lemmas that would replace them here do not exist yet.

Every theorem below is therefore a theorem modulo exponent commutativity only.
-/

namespace TamaleanDHExample.Sources

open TamaleanCore TamaleanCore.DerivedSources TamaleanDHExample.DHComm

private abbrev Term := protocolSig.GTerm
private abbrev TermPattern := protocolSig.GTermPattern

private abbrev mv (i : Nat) : TermPattern := .metaVar ⟨i⟩
private abbrev constP (s : String) : TermPattern := .concrete (.const s)
private abbrev appP (f : Fun) (args : List TermPattern) : TermPattern := .func f args

/-- The signed first-flight message accepted by Alice. -/
def aliceInputP (B A X Y skB : TermPattern) : TermPattern :=
  appP .sign [appP .format [constP "0", B, A, appP .exp [constP "g", X], Y], skB]

/-- The unsigned first-flight payload authenticated by Bob's signature. -/
def bobPayloadP (B A X Y : TermPattern) : TermPattern :=
  appP .format [constP "0", B, A, X, Y]

/-- The generated registry has the standard attacker-prefix shape required by
the generic producer classifiers. -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-! ## Theory-aware constructor sources

The generic derived-source pass is disabled for non-syntactic theories.  Every
constructor other than exponentiation is argument-wise under DH normalization, so
the theory-generic `TamaleanTheories.DH.ku_nonExp_sources` (`TamaleanTheories.DH.Sources`) applies. -/

theorem ku_nonExp_sources (f : Fun) (hf : f ≠ .exp) (args : List Term)
    {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      ∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a) :=
  TamaleanTheories.DH.ku_nonExp_sources registry_standard rfl f hf args htr hpre hKU

/-! ## Checked refinements for signatures and wire formats -/

/-- The DH-aware source alternatives for any non-`exp` constructor. -/
def nonExpKUAlternatives (f : Fun) (args : List TermPattern)
    (_ctx : Refutation.Checker.Ctx protocolSig) :
    Option (List (FactSourceCase protocolSig)) :=
  some [
    { description := s!"{protocolSig.funName f} learned via KD"
      ingredientFacts := [.KD (.func f args)] },
    { description := s!"{protocolSig.funName f} constructed from its arguments"
      ingredientFacts := args.map GFactPattern.KU }]

/-- Package `ku_nonExp_sources` in the source-refinement interface consumed by
the checked search.  This is theory-aware: all ingredient queries are evaluated
and compared after the registry's DH normalization. -/
def nonExpKURefined (f : Fun) (hf : f ≠ .exp) (args : List TermPattern) :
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
    rcases ku_nonExp_sources f hf _ htr hpre hKU' with hKD | hargs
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

/-- A reusable source schema for an applied non-exponent constructor. -/
def nonExpKUSources (f : Fun) (hf : f ≠ .exp) (args : List TermPattern) :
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

/-- Transparent five-field wire-format sources.  In particular, construction
of the first-flight payload exposes knowledge of its DH-share field. -/
def formatKUSources : SourceRefinement registry :=
  nonExpKUSources .format (by decide) [mv 0, mv 1, mv 2, mv 3, mv 4]

/-- Source refinements currently required by the signed-DH proof search. -/
def dhSources : List (SourceRefinement registry) :=
  [signatureKUSources, formatKUSources]

example :
    (nonExpKUAlternatives .sign [mv 0, mv 1] []).map
        (fun cases => cases.map (fun c => c.ingredientFacts.length)) =
      some [1, 2] := by
  native_decide

example :
    (nonExpKUAlternatives .format [mv 0, mv 1, mv 2, mv 3, mv 4] []).map
        (fun cases => cases.map (fun c => c.ingredientFacts.length)) =
      some [1, 5] := by
  native_decide

end TamaleanDHExample.Sources
