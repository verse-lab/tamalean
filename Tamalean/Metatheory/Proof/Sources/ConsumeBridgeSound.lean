module

import Tamalean.Engine.Proof.Sources.ConsumeBridge
import Tamalean.Metatheory.Proof.Matching.CertCheckSound
import Tamalean.Metatheory.Normalized.LinearitySound
public import Tamalean.Engine.Proof.Matching.Unify
public import Tamalean.Engine.Normalized.Linearity
import Tamalean.Metatheory.Proof.Matching.UnifySound
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.GetD

/-!
# The consumption bridge: the proofs

The evaluation lemmas the bridge from a consuming action to its premise rests on.  The code they are
about is in `ConsumeBridge.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Evaluating a fact pattern under a fresh-extended valuation, modulo the theory. -/
theorem GFactPattern.evalT_freshVal (T : GTheory Sig) {off : Nat}
    {qv val : Sig.TermValuation} {p : GFactPattern Sig} (h : metaCeil p.metas ≤ off) :
    p.evalT T (freshVal off qv val) = p.evalT T qv :=
  congrArg T.normFact (GFactPattern.eval_freshVal h)

/-- A linear fact pattern evaluates — modulo the theory — to a non-persistent fact:
normalization is term-wise, so it preserves the fact's constructor and symbol. -/
theorem GFactPattern.isPersistent_evalT_eq_false (T : GTheory Sig)
    {L : GFactPattern Sig} (h : L.isLinear = true) (tv : Sig.TermValuation) :
    (L.evalT T tv).isPersistent = false := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq]
  cases L with
  | In t => rfl
  | Out t => rfl
  | Fr t => rfl
  | KD t => simp [GFactPattern.isLinear] at h
  | KU t => simp [GFactPattern.isLinear] at h
  | K t => simp [GFactPattern.isLinear] at h
  | ProtoFact s args =>
      have hs : Sig.persistent s = false := by simpa [GFactPattern.isLinear] using h
      simpa [GFact.eval, GFact.mapTerms, GFact.isPersistent] using hs

end Tamalean.Spec
