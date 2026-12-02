module

public import Tamalean.Examples.DH.Modulo
public import Tamalean.Core.Proof.Matching.Determinacy
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Core.Proof.Matching.Determinacy
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Normalizing the trace: what it buys, and what it does not

The natural next move, and the one Bob DyLean makes: **arrange that only normalized
terms ever appear in observable trace/state data**, and then syntactic equality of
those terms *is* equality modulo the theory.  This file records, mechanically and over
the case study's own model (`Model.lean`: Tamarin's full DH theory with `dh.spthy`'s
other equations), both what that buys and why it does not by itself justify recovering
a unique rule valuation.

## It is right, and here it can be mechanized rather than assumed

`eq_iff_of_normalized` proves the property for the model's theory: on normalized terms
`s = t ↔ s ≈ t`, from the faithfulness of the carrier (`Modulo.registry_faithful`).
That is the Wallez–Cremers argument, and it is sound.

Better, it is enforceable at a *single point* here.  A `GStep` is a lawful rule plus a
`TermValuation`, and every term on a trace is `pattern.eval valuation` for a pattern
written in the protocol source — including the attacker's, since its construction and
destruction steps are rules like any other.  So replacing `eval` by `norm ∘ eval` makes
every trace term normalized *by construction*, with no side condition on valuations
(`norm` is total and idempotent).  Contrast DyLean, where the same invariant is a
discipline over smart constructors with a live escape hatch — `Dh.SubF.pack` is a
`public abbrev`, and packing directly yields a term that fails `dh_commutes`.

## What it does not buy: the matcher stops determining the valuation

`GTermPattern.eval_determines` — "equal evaluations agree on the pattern's metas" — is
the only bridge from *the matcher matched* to *the trace step's valuation agrees*
(`ValuationsBridge`, and through it `ConsumeBridge` and the lineage checks; the node a
reduction adds for a goal does not go through it, below).  Normalizing the trace does not
repair it, and `eval_determines_fails` below is the counterexample **at the case study's own
shape**: `Alice_recvAndSend` computes `key = Y^x` with `Y` and `x` both variables, and

    Y := g^~1, x := ~0        and        Y := g^~0, x := ~1

are two normalized valuations giving one normalized key, `g^(~0*~1)`.  Both readings are
real runs, and the rule's premises (`St_Alice_1(…, x)` and
`In(sign(format(…, "g"^x, Y), skB))`) mention `Y` and `x` separately — so a proof that
inverts the `Commit` cannot proceed without knowing which.  This is not a corner case; it
is the rule the agreement lemmas have to invert.

`decompose_unsound` records the second casualty: splitting `f(as) = f(bs)`
argument-wise fails at `exp`.  Accordingly `checkDecomposeTermEqReduction` is guarded
by `Refutation.Checker.sharpTermGate`, which the DH carrier fails at `exp` (checked
below, at the key's shape).

## How the checker handles this

The general refutation checker does not assume that normalized pattern evaluation
determines a unique valuation.  Its action-origin and fact-producer reductions branch
over every non-clashing registered source and unify the source's pattern with the query
(`unifyTerm`, `Tamalean/Engine/Proof/Checker/NodeBinding.lean`).  A parameter of the source
that faces a part of the query is bound to it, which holds for every carrier: the equation
of the parameter with that part is the hypothesis itself.  An equation of two applications
of one symbol is decomposed only where the carrier normalizes argument-wise at the symbol,
so the key `Y^x` against a key of the query binds neither `Y` nor `x`: the equation is
retained whole, as a checked equality-of-normal-forms constraint
(`Tamalean/Test/Checker/NodeBinding.lean`).  That is sound and complete for retaining the
actual source branch without solving E-matching.

Some older certificate and convenience reductions genuinely require a projected
substitution.  They remain guarded by the carrier gates (`certActionGate`/`certFactGate`),
which open only for a query whose evaluation stays argument-wise; supporting the
remaining paths for DH would require a complete set of E-matchers (Tamarin-style
variants), or a theory-specific determinacy proof at the selected position.  This is an
automation precision limitation, not a gap in normalized trace/state semantics.

DyLean never meets this because it never inverts: proofs are forward Hoare-style with
human-supplied trace invariants, so "which rule produced this fact, with what
parameters" is a question its automation does not ask.  Syntactic-equality-is-`≈_E`
therefore buys that style more directly; backward search must retain the additional
source-parameter constraints described above.
-/

public section

namespace Tamalean.Test.Theories.DHObstacles

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Examples.DH Tamalean.Examples.DH.Dh

/-- **The property the proposal is after, proved.**  On normalized terms, syntactic
equality *is* equality modulo all of `dh.spthy`'s equations — so a checker that only ever
sees normalized terms may compare them with `=`. -/
theorem eq_iff_of_normalized {s t : protocolSig.GTerm}
    (hs : registry.theory.normTerm s = s) (ht : registry.theory.normTerm t = t) :
    s = t ↔ EquationalEq Modulo.dhE s t := by
  rw [Modulo.registry_faithful s t, hs, ht]

/-! ## The counterexamples, on the case study's own shape -/

abbrev T := protocolSig.GTerm
def g : T := .const "g"
def a : T := .fresh 0
def b : T := .fresh 1
def ex (s t : T) : T := .func .exp [s, t]

/-- `Alice_recvAndSend`'s key as a pattern: `key = Y^x`, with `Y` and `x` both
variables.  This is the shape, verbatim from the model. -/
def keyPat : protocolSig.GTermPattern := .func .exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- The initiator read: `Y := g^~1`, `x := ~0`. -/
def vAlice : protocolSig.TermValuation := fun id => if id.val = 0 then ex g b else a

/-- The other read of the same key: `Y := g^~0`, `x := ~1`. -/
def vSwapped : protocolSig.TermValuation := fun id => if id.val = 0 then ex g a else b

example : keyPat.metas = [⟨0⟩, ⟨1⟩] := rfl

/-- **Determinacy fails under normalized semantics.**  Two valuations, both assigning
only normalized terms, agreeing on the normalized value of the pattern, disagreeing on
a meta the pattern mentions.  `GTermPattern.eval_determines` has no analogue here — this
is the obligation any modulo-E checker owes, and it cannot be discharged by a port. -/
theorem eval_determines_fails :
    ∃ (p : protocolSig.GTermPattern) (v₁ v₂ : protocolSig.TermValuation),
      (∀ id ∈ p.metas, registry.theory.normTerm (v₁ id) = v₁ id) ∧
      (∀ id ∈ p.metas, registry.theory.normTerm (v₂ id) = v₂ id) ∧
      registry.theory.normTerm (p.eval v₁) = registry.theory.normTerm (p.eval v₂) ∧
      ∃ id ∈ p.metas, v₁ id ≠ v₂ id :=
  ⟨keyPat, vAlice, vSwapped, by decide, by decide, by decide, by decide⟩

/-- **Argument-wise decomposition is unsound at `exp`.**  `f(as) = f(bs) → as = bs` is
what `RefutationChecker.checkDecomposeTermEqReduction` does; equal towers need not have
equal parts. -/
theorem decompose_unsound :
    registry.theory.normTerm (ex (ex g a) b) = registry.theory.normTerm (ex (ex g b) a) ∧
      registry.theory.normTerm (ex g a) ≠ registry.theory.normTerm (ex g b) :=
  ⟨by decide, by decide⟩

/-- The decomposition's gate is closed at the key's shape. -/
example : Refutation.Checker.sharpTermGate registry keyPat = false := by decide

end Tamalean.Test.Theories.DHObstacles
