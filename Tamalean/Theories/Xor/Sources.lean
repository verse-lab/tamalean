import Tamalean.Theories.Xor.Theory
import Tamalean.Theories.Xor.Composable
import Tamalean.Core.Proof.Sources.TheorySources

/-!
# `KU` sources over xor

Like the DH group, xor has collapse rules, and its one-step `KU` source analysis fails
in the same way: from `KU(h(a) ⊕ k)` and `KU(k)` the attacker concludes `KU(h(a))`.  The
alien-head law `NormOpaqueOccurs` holds, and needs no bespoke proof: it is the generic
`RTheory.Composable.opaque_occurs`, read off `xorTheory_composable`.  The theory-generic
`ku_opaque_sources_weak` then gives the three-way analysis.
-/

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Sorted

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-- **The alien-head law** for xor, with "in the theory" read off the clash gate.  Generic:
`(xorTheory xr zr).isOpaque` *is* the gate and `(xorTheory xr zr).top` *is* `xorTop xr zr`,
so composability already carries the law. -/
theorem xorTop_opaque_occurs :
    NormOpaqueOccurs (norm (xorTop xr zr)) (fun f => !(xorTheory xr zr).isOpaque f) :=
  (xorTheory_composable xr zr).opaque_occurs

variable {Sig : GProtocolSignature}

theorem theory_opaque_occurs (xr zr : Sig.FunSym) :
    NormOpaqueOccurs (theory Sig xr zr).normTerm (fun f => !(xorTheory xr zr).isOpaque f) :=
  xorTop_opaque_occurs xr zr

/-- **`KU` sources at any non-xor constructor.**  Coerced from `KD`, built from the
arguments, or collapsed out of an earlier-known term containing it (`f(args) ⊕ k` with
`k` known). -/
theorem ku_opaque_sources
    {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    {xr zr : Sig.FunSym} (hth : registry.theory = theory Sig xr zr)
    (f : Sig.FunSym) (hf : (xorTheory xr zr).isOpaque f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine Tamalean.Core.ku_opaque_sources_weak hstd (fun g => !(xorTheory xr zr).isOpaque g)
    ?_ ?_ f (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact theory_opaque_occurs xr zr
  · intro g hg as
    rw [hth]
    exact (xorTheory xr zr).gated.argwise g (by simpa using hg) as

end Tamalean.Theories.Xor
