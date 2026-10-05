import Tamalean.Theories.DHGroup.Theory
import Tamalean.Theories.DHGroup.Composable
import Tamalean.Core.Proof.Sources.TheorySources

/-!
# `KU` sources over the full DH theory

The one-step source analysis `ku_opaque_sources` ("`KU(f args)` was learned via `KD` or
built from `KU` of the arguments") is **false** for this theory, because it has collapse
rules: from `KU(h(a)^x)` and `KU(inv(x))` the attacker concludes `KU(h(a))` by one
`kuApply[exp]` step, and `exp(h(a), one)` collapses to `h(a)` outright.

What survives is the alien-head law `NormOpaqueOccurs`: a DH symbol applied to normal
arguments yields a term headed by a *non*-DH symbol only if that term already sat inside an
argument.  That is not proved here: it is a generic consequence of the destructor layer's
`Composable.alien_subterm` (`RTheory.Composable.opaque_occurs`), which `rtheory_composable`
already supplies.  With it, the theory-generic `ku_opaque_sources_weak` gives the three-way
source analysis for every constructor outside the five DH symbols (`ku_opaque_sources`).
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted

variable {TSig : GTermSignature}

variable (S : Symbols TSig)

/-- **The alien-head law** for the DH group normalizer, with "in the theory" read off the
clash gate: the DH symbols are exactly the non-opaque ones.  Generic: `(rtheory S).isOpaque`
*is* `opaqueGate S`, and `(rtheory S).top` *is* `top S`, so the composability certificate
already carries the law. -/
theorem top_opaque_occurs : NormOpaqueOccurs (norm (top S)) (fun f => !opaqueGate S f) :=
  (rtheory_composable S).opaque_occurs

/-! ## The carrier-level source lemma -/

variable {Sig : GProtocolSignature}

theorem theory_opaque_occurs (syms : Symbols Sig.toGTermSignature) :
    NormOpaqueOccurs (theory Sig syms).normTerm (fun f => !opaqueGate syms f) :=
  top_opaque_occurs syms

/-- **`KU` sources at any non-DH constructor, over Tamarin's full DH theory.**  A reachable
`KU(f args)` was coerced from `KD(f args)`, or built from `KU` of every argument, or
*collapsed out of* an earlier-known term `u` that contains `f args` — e.g. `u = f(args)^x`
together with `inv(x)`. -/
theorem ku_opaque_sources
    {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    {syms : Symbols Sig.toGTermSignature} (hth : registry.theory = theory Sig syms)
    (f : Sig.FunSym) (hf : opaqueGate syms f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine Tamalean.Core.ku_opaque_sources_weak hstd (fun g => !opaqueGate syms g) ?_ ?_ f
    (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact theory_opaque_occurs syms
  · intro g hg as
    rw [hth]
    exact (rtheory syms).gated.argwise g (by simpa using! hg) as

end Tamalean.Theories.DHGroup
