import Tamalean.Examples.DH.Modulo
import Tamalean.Core.Proof.Sources.DerivedSourcesSound
import Tamalean.Core.Proof.Sources.Deduction
import Tamalean.Core.Theory.DestructorAlienHead
import Tamalean.Core.Proof.Sources.TheorySources

/-!
# Source refinements for the signed-DH model, over Tamarin's full DH theory

For `Model.lean`.  Over the full theory the one-step analysis "learned via `KD`, or built
from the arguments" (which holds when exponents only commute) is false, because `exp(x, one) = x` and `(t^x)^inv(x) = t` let a
construction step *collapse* to an earlier-known term.  The source lemma adds a third case,
and this file packages all three as a `RefinedSources`.

**What the carrier is now.**  A model's `equations:` block is no longer only a set of
attacker rewrite rules: it is also folded into the registry's equational carrier, so

    registry.theory = GTheory.ofRTheory rtheory
    rtheory         = RTheory.withDestructors (DHGroup.rtheory theorySymbols) destructors …

i.e. `E` is Tamarin's own `diffie-hellman` theory *together with* this model's six
destructor equations (`extract`, `ex1`–`ex5`).  So the theory-specific
`DHGroup.ku_opaque_sources`, which asks for `registry.theory = DHGroup.theory …`, no longer
applies; its generic replacement for combined carriers is
`Tamalean.Core.ku_opaque_sources_withDestructors`, packaged as `ku_opaque_sources_weak`
below.  Its conclusion is the same three-way one, and its side condition is the *combined*
gate `rtheory.isOpaque f = true` — normalization is argument-wise at `f` — which holds away
from the five DH symbols **and** the six destructor heads.  The old gate
`DHGroup.opaqueGate dhSyms f = true` is no longer sufficient: it admits `f = .extract`,
where `norm (extract (sign m k)) = m` refutes the argument-wise reading.

The collapse case is *not* eliminated here: were exponents only to commute it could be (no `kuApply` at a
destructor, and every non-destructor head is shape-safe), but that argument fails over the
full theory, where `kuApply[exp]` is a genuine collapse step.

**What the third case can and cannot say.**  Its witness is some earlier-known `u` having
the queried term as a subterm.  A precise DH cover would list the shapes `u` can take —
`t^e'` together with a cancelling `inv`, `inv(t)`, or a `mult`-product with `t` among its
factors — but the last of these is not a finite set of *patterns*: matching `t * ?rest`
needs AC matching, the engine's deferred component C.  So the case is stated as the
strongest thing patterns can express today, a fresh metavariable: sound, but a branch
the search cannot close.  This is exactly where Tamarin's per-builtin DH deduction rules
and normal-form conditions do their work.
-/

namespace Tamalean.Examples.DH.SourcesGroup

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Examples.DH.Modulo
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open Tamalean.Examples.DH.DH hiding registry rtheory
open Tamalean.Examples.DH.DH renaming baseRegistry → registry, baseRtheory → rtheory

private abbrev Term := protocolSig.GTerm
private abbrev TermPattern := protocolSig.GTermPattern

private abbrev mv (i : Nat) : TermPattern := .metaVar ⟨i⟩

/-- The generated registry has the standard attacker-prefix shape required by
the generic producer classifiers — over the builtin's symbols, whose theory-deconstruction
rules (`d_exp`) the attacker also has. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-- Normalization is argument-wise at a combined-opaque head — the carrier's own gate. -/
theorem norm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm) :=
  rtheory.gated.argwise f hf args

/-- **`KU` sources at a combined-opaque constructor, over `diffie-hellman ⊎ destructors`.**
Straight from the core lemma for such carriers: a reachable `KU(norm (f args))` was coerced
from a reachable `KD(f args)`, or built from a reachable `KU a` for every argument `a`, or
*collapsed out of* an earlier-known term `u` that contains it — e.g. `u = (f args)^x`
together with `inv(x)`. -/
theorem ku_opaque_sources_weak (f : Fun) (hf : rtheory.isOpaque f = true) (args : List Term)
    {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Term, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u :=
  Tamalean.Core.ku_opaque_sources_withDestructors registry_standard _ destructors _ _ rfl
    f hf args htr hpre hKU

/-! ## Checked refinements for signatures and wire formats -/

/-- The source alternatives for any combined-opaque constructor, over the full theory:
three cases. -/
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

/-- Package `ku_opaque_sources_weak` in the source-refinement interface consumed by
the checked search.  The third case introduces one fresh metavariable (above the
context's ceiling) for the earlier-known term the query collapsed out of. -/
def nonExpKURefined (f : Fun) (_hf : rtheory.isOpaque f = true) (args : List TermPattern) :
    RefinedSources registry (.KU (.func f args)) where
  alternatives := nonExpKUAlternatives f args

/-- The certificate of `nonExpKURefined`. -/
theorem nonExpKURefined_sound (f : Fun) (hf : rtheory.isOpaque f = true) (args : List TermPattern) :
    (nonExpKURefined f hf args).Sound := by
  intro dt htr _hfu ctx cases hcases querySlot hknowledge hreal
  simp only [nonExpKUAlternatives, Option.some.injEq] at hcases
  subst cases
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
  have hq : querySlot.val < Refutation.Checker.ctxSlotCeil ctx :=
    Refutation.Checker.slot_lt_ctxSlotCeil hknowledge
      (by simp [Refutation.Checker.Constraint.timeMetas])
  have hKU' : GFact.KU
      (registry.theory.normTerm (.func f (args.map (fun a => a.eval tv)))) ∈ state := by
    simpa [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_func] using hKU
  rcases ku_opaque_sources_weak f hf _ htr hpre hKU'
    with hKD | hargs | ⟨u, hu, hsub⟩
  · refine ⟨
      { description := s!"{protocolSig.funName f} learned via KD"
        ingredientFacts := [.KD (.func f args)] }, by simp, ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hq ?_ rfl
    intro F hF
    simp only [List.mem_singleton] at hF
    subst F
    simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
      GFactPattern.eval, GTermPattern.eval_func,
      registry.theory.normTerm_idempotent] using hKD
  · refine ⟨
      { description := s!"{protocolSig.funName f} constructed from its arguments"
        ingredientFacts := args.map GFactPattern.KU }, by simp, ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hq ?_ rfl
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
    refine FactSourceCase.realized_of_reachable _ tv iv hπ henv hq
      (tv.set ⟨Refutation.Checker.ctxTermCeil ctx⟩ u) ?_ ?_ rfl
    · intro c hc id hid
      have hlt := Refutation.Checker.le_ctxTermCeil_of_mem hc hid
      simp only [TermValuation.set]
      rw [ite_eq_right]
      intro h; subst h; simp at hlt
    · intro F hF
      simp only [List.mem_singleton] at hF
      subst F
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, TermValuation.set, registry.theory.normTerm_idempotent] using hu

/-- A reusable source schema for an applied combined-opaque constructor. -/
def nonExpKUSources (f : Fun) (hf : rtheory.isOpaque f = true) (args : List TermPattern) :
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

/-- A source set cast along an equation of its queries is sound if it was. -/
private theorem sound_mpr {F G : GFactPattern protocolSig} (hFG : F = G)
    (h : Sources registry F = Sources registry G) {S : Sources registry G} (hS : S.Sound) :
    (h.mpr S).Sound := by
  subst hFG
  exact hS

/-- The certificate of `nonExpKUSources`. -/
theorem nonExpKUSources_sound (f : Fun) (hf : rtheory.isOpaque f = true) (args : List TermPattern) :
    (nonExpKUSources f hf args).Sound := by
  intro σ
  have hq : (GFactPattern.KU (.func f args)).subst σ.toSubst =
      GFactPattern.KU (.func f (args.map fun a => a.subst σ.toSubst)) := by
    simp [GFactPattern.subst, GTermPattern.subst]
  dsimp only [nonExpKUSources]
  refine sound_mpr hq ?_ ?_
  exact (registry.rawSources_sound _).withRefined (nonExpKURefined_sound f hf _)

/-- Source refinements for the signed-DH proof search over the full theory. -/
def dhSources : List (SourceRefinement registry) :=
  [signatureKUSources, formatKUSources]

/-- **The signed-DH sources are sound.** -/
theorem dhSources_sound : ∀ r ∈ dhSources, r.Sound := by
  simp only [dhSources, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact nonExpKUSources_sound .sign (by decide) _
  · exact nonExpKUSources_sound .format (by decide) _

end Tamalean.Examples.DH.SourcesGroup
