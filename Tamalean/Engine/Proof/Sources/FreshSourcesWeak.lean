import Tamalean.Engine.Proof.Sources.AtomicSources
import Tamalean.Engine.Theory.FreshSubterm

/-!
# The atomic `KU` source refinement, for **every** theory

`AtomicSources.honestFreshKUSources` packages the one-disjunct law
`honestFresh_KU_source_KD` — an honestly consumed fresh atom is `KU`-known only by coercion
from `KD` — and therefore needs `registry.theory.FreshSafe`.  Over a carrier with a collapse
rule (`exp(x, one) = x`, `x ⊕ 0 = x`) that law is false: a `kuApply` step can *expose* the
nonce that was sitting inside one of its arguments, so the refinement cannot be built and a
refutation dies in source analysis.

The two-disjunct law `honestFresh_KU_source_KD_or_super` holds for every `GTheory`: the
second disjunct is an earlier-known `KU u` with the queried atom a subterm of `u`.  This
file packages it as a `RefinedSources` the checked search can engage, with **no**
hypothesis on the normalizer.  Tamarin confines the same collapse to explicit `K↓`
deconstruction rules; here the "super" disjunct is the accounting for it.

## How the second disjunct becomes a source case

The superterm `u` is existential — nothing in the context names it — so its case carries
one ingredient fact `KU ?u` at a **fresh metavariable**, the next of the context's supply
(`Supply.term`), exactly as the "collapsed out of an earlier-known term" case
of `Tamalean.Examples.DH.SourcesGroup.nonExpKUAlternatives` does.  The subterm relation
`t ⊑ ?u` is *not* recorded: the constraint vocabulary (`Constraint`: `formula`,
`frPremise`, `factInState`, `premiseAt`, `termCondition` with `isFresh`/`isConst`, and
`ruleAt`) has no subterm or extractable atom, and `FactSourceCase` carries only
`ingredientFacts`.  So the subterm fact lives in the soundness proof alone, where it is
simply discarded.  This is the strongest thing the vocabulary can say today; the case is
sound but open — the branch a per-theory deconstruction analysis has to close.

## The chased refinement: the second case as a `KD` fact

The "super" case above is open because `KU ?u` loops straight back into `KU` analysis.
`FreshChase.honestFresh_KU_source_KD_chased'` iterates the super disjunct down the trace —
under the subterm freshness law `NormFreshSubterm` — until it bottoms out at **downward**
knowledge: `∃ u ⊒ t, KD u` reachable strictly earlier.  The second section of this file
packages *that* statement (`honestFreshKUSourcesChased`): same guard, same
`Standard`/`frFromFresh` hypotheses, plus `hsub : NormFreshSubterm registry.theory.normTerm`
(available generically for every composable rewrite theory, `FreshSubterm.lean`), and its
second case carries `KD ?u` instead of `KU ?u`.  `KD` facts are the input of the
output-anchoring layer (`DerivedSources.kd_extractable_of_out_gated`,
`anchoredReceived_sound`), which traces them to protocol outputs — a finite enumeration,
where Tamarin's `case Reg`-style conclusions come from — whereas `KU ?u` loops straight
back into `KU` analysis.

Two limits remain.  The subterm relation `t ⊑ ?u` is still not recorded in the context
(same vocabulary limitation as above); the realization proof uses it only to pick the first
case when the chase bottomed out at `KD t` itself.  And the anchoring layer is gated on
`anchorGate` — a syntactic or constructor-structural carrier — which the DH carriers do
not pass; there a bare-metavariable `KD ?u` has no refinement at all, so the search
reports the branch as a dead end at a missing source instead of looping.  The weak (`KU`-case)
refinement is kept untouched.

## Structure

The realization argument is factored out of the guard: `honestFreshKUWeakCases_realized`
takes an `HonestFreshUse` witness for the query's own value and produces a realized case.
The guard (`honestFreshSlot?`) supplies that witness through its existing lemma
(`honestFreshUse_of_slot`), unchanged, so the weak refinement is a few lines.
`honestFreshKUAlternatives` and the strong refinement are untouched: they stay valid for
`FreshSafe` carriers, with one branch fewer.

The proofs about these definitions are in `FreshSourcesWeakSound.lean`.
-/

namespace Tamalean.Core.AtomicSources

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.DerivedSources

variable {Sig : GProtocolSignature}

/-- The two surviving cases: coerced from `KD`, or collapsed out of an earlier-known term
named by one fresh metavariable, the next of the supply `next`. -/
def honestFreshKUWeakCases (t : Sig.GTermPattern) (next : Supply) :
    List (FactSourceCase Sig) :=
  [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] },
   { description := "honest fresh value collapsed out of an earlier-known term",
     ingredientFacts := [.KU (.metaVar ⟨next.term⟩)] }]

/-- The two cases, guarded by the context guard. -/
def honestFreshKUWeakAlternatives (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ => some (honestFreshKUWeakCases t next)

/-! ## The weak refinement -/

/-- The derived weak refinement for an atomic `KU` query.  No `FreshSafe` hypothesis. -/
def honestFreshKURefinedWeak (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUWeakAlternatives t

/-- **The plug-in weak refinement.**  Matches any `KU` query; declines (falls back to raw
sources) unless the context pins the term to an honest freshness consumption.  Unlike
`honestFreshKUSources` it is available for every carrier, at the price of the second,
open "super" case. -/
def honestFreshKUSourcesWeak (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefinedWeak registry hstd hwf t) }

/-! ## The chased refinement: `KD ?u` instead of `KU ?u`

Requires the subterm freshness law `NormFreshSubterm` of the carrier.  Everything else —
the guard, the `Standard`/`frFromFresh` hypotheses, the fresh-metavariable allocation —
is exactly as in the weak refinement above. -/

/-- The two chased cases: coerced from `KD t` itself, or collapsed out of an earlier-known
term `u ⊒ t` — recorded as **downward** knowledge `KD ?u` at one fresh metavariable, the
next of the supply `next`. -/
def honestFreshKUChasedCases (t : Sig.GTermPattern) (next : Supply) :
    List (FactSourceCase Sig) :=
  [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] },
   { description := "honest fresh value collapsed out of an earlier-known term",
     ingredientFacts := [.KD (.metaVar ⟨next.term⟩)] }]

/-- The two chased cases, guarded by the context guard. -/
def honestFreshKUChasedAlternatives (t : Sig.GTermPattern) (next : Supply) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ => some (honestFreshKUChasedCases t next)

/-- The derived chased refinement for an atomic `KU` query. -/
def honestFreshKURefinedChased (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hsub : NormFreshSubterm registry.theory.normTerm)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := honestFreshKUChasedAlternatives t

/-- **The plug-in chased refinement.**  Matches any `KU` query; declines (falls back to raw
sources) unless the context pins the term to an honest freshness consumption.  Like
`honestFreshKUSourcesWeak` it is available without `FreshSafe`; unlike it, its second case
is a `KD` fact — the input of the output-anchoring layer — at the price of the carrier's
subterm freshness law. -/
def honestFreshKUSourcesChased (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefinedChased registry hstd hwf hsub t) }

end Tamalean.Core.AtomicSources
