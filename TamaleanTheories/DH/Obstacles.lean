import TamaleanTheories.DH.NormalizeSpec
import TamaleanCore.Proof.Matching.Determinacy

open TamaleanCore

/-!
# Normalizing the trace: what it buys, and what it does not

The natural next move, and the one Bob DyLean makes: **arrange that only normalized
terms ever appear in observable trace/state data**, and then syntactic equality of
those terms *is* equality modulo the theory.  This file records, mechanically, both
what that buys and why it does not by itself justify recovering a unique rule
valuation.

## It is right, and here it can be mechanized rather than assumed

`eq_iff_of_normalized` proves the property for our DH theory: on normalized terms
`s = t ↔ s ≈ t`.  That is the Wallez–Cremers argument, and it is sound.

Better, it is enforceable at a *single point* here.  A `GStep` is a lawful rule plus a
`TermValuation`, and every term on a trace is `pattern.eval valuation` for a pattern
written in the protocol source — including the attacker's, since its construction and
destruction steps are rules like any other.  So replacing `eval` by `norm ∘ eval` makes
every trace term normalized *by construction*, with no side condition on valuations
(`norm` is total and idempotent).  Contrast DyLean, where the same invariant is a
discipline over smart constructors with a live escape hatch — `Dh.SubF.pack` is a
`public abbrev`, and packing directly yields a term that fails `dh_commutes`.

## What it does not buy: the matcher stops determining the valuation

`Determinacy.eval_determines` — "equal evaluations agree on the pattern's metas" — is
the only bridge from *the matcher matched* to *the trace step's valuation agrees*
(`ValuationsBridge`, and through it `ConsumeBridge` and
`RefutationChecker.matchedRuleBody_holds`).  Normalizing the trace does not repair it,
and `eval_determines_fails` below is the counterexample **at the DH case study's own
shape**: `Alice_recvAndSend` computes `key = Y^x` with `Y` and `x` both variables, and

    Y := g^a, x := b        and        Y := g^b, x := a

are two normalized valuations giving one normalized key.  Both readings are real runs,
and the rule's premises (`St_Alice_1(…, x)` and `In(sign(format(…, "g"^x, Y), skB))`)
mention `Y` and `x` separately — so a proof that inverts the `Commit` cannot proceed
without knowing which.  This is not a corner case; it is the rule the agreement lemmas
have to invert.

`decompose_unsound` records the second casualty: splitting `f(as) = f(bs)`
argument-wise fails at `exp`.  Accordingly `checkDecomposeTermEqReduction` is guarded
by `Refutation.Checker.sharpTermGate`, which the DH carrier fails at `exp`.

## How the checker handles this

The general refutation checker does not assume that normalized pattern evaluation
determines a unique valuation.  Its action-origin and fact-producer reductions branch
over every non-clashing registered source, freshen the source parameters, and retain
the connection to the query as checked equality-of-normal-form constraints.  That is
sound and complete for retaining the actual source branch without solving E-matching.

Some older certificate and convenience reductions genuinely require a projected
substitution.  They remain guarded by the carrier gates (`certActionGate`/`certFactGate`),
which the DH carrier opens only pattern-locally; supporting the remaining
paths for DH would require a complete set of E-matchers (Tamarin-style variants), or a
theory-specific determinacy proof at the selected position.  This is an automation
precision limitation, not a gap in normalized trace/state semantics.

DyLean never meets this because it never inverts: proofs are forward Hoare-style with
human-supplied trace invariants, so "which rule produced this fact, with what
parameters" is a question its automation does not ask.  Syntactic-equality-is-`≈_E`
therefore buys that style more directly; backward search must retain the additional
source-parameter constraints described above.

## One caveat about the meaning, not the mechanism

Our theory is exponent commutativity alone.  Tamarin's `builtins: diffie-hellman` also
has the AC exponent product, inverses and `1`.  A weaker theory means a weaker
attacker, hence fewer attack traces, hence a refutation-based secrecy proof against
this theory is a *weaker claim* than the same lemma in Tamarin.  Matching the rules is
not the same as matching the model.
-/

namespace TamaleanTheories.DH.Obstacles

open TamaleanCore TamaleanTheories.DH TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- **The property the proposal is after, proved.**  On normalized terms, syntactic
equality *is* equality modulo the DH theory — so a checker that only ever sees
normalized terms may compare them with `=`. -/
theorem eq_iff_of_normalized (exp : TSig.FunSym) {s t : GTerm TSig}
    (hs : dhNorm exp s = s) (ht : dhNorm exp t = t) :
    s = t ↔ EquationalEq (dhEq exp) s t := by
  rw [dhNorm_isNormalizingFor exp s t, hs, ht]

/-! ## The counterexamples, on the DH case study's own shape -/

inductive F | e
  deriving DecidableEq

/-- One binary symbol, `exp`. -/
def sig : GTermSignature where
  FunSym := F
  funArity | .e => 2
  funName | .e => "exp"
  funSymbols := [.e]

private abbrev T := GTerm sig
private def g : T := .const "g"
private def a : T := .fresh 0
private def b : T := .fresh 1
private def ex (s t : T) : T := .func .e [s, t]

/-- `Alice_recvAndSend`'s key as a pattern: `key = Y^x`, with `Y` and `x` both
variables.  This is the shape, verbatim from the translated model. -/
def keyPat : GTermPattern sig := .func .e [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- The initiator read: `Y := g^a`, `x := b`. -/
def vAlice : TermValuation sig := fun id => if id.val = 0 then ex g a else b

/-- The other read of the same key: `Y := g^b`, `x := a`. -/
def vSwapped : TermValuation sig := fun id => if id.val = 0 then ex g b else a

example : keyPat.metas = [⟨0⟩, ⟨1⟩] := rfl

/-- **Determinacy fails under normalized semantics.**  Two valuations, both assigning
only normalized terms, agreeing on the normalized value of the pattern, disagreeing on
a meta the pattern mentions.  `eval_determines` has no analogue here — this is the
obligation any future modulo-E checker owes, and it cannot be discharged by a port. -/
theorem eval_determines_fails :
    ∃ (p : GTermPattern sig) (v₁ v₂ : TermValuation sig),
      (∀ id ∈ p.metas, dhNorm F.e (v₁ id) = v₁ id) ∧
      (∀ id ∈ p.metas, dhNorm F.e (v₂ id) = v₂ id) ∧
      dhNorm F.e (p.eval v₁) = dhNorm F.e (p.eval v₂) ∧
      ∃ id ∈ p.metas, v₁ id ≠ v₂ id :=
  ⟨keyPat, vAlice, vSwapped, by decide, by decide, by decide, by decide⟩

/-- **Argument-wise decomposition is unsound at `exp`.**  `f(as) = f(bs) → as = bs` is
what `RefutationChecker.checkDecomposeTermEqReduction` does; equal towers need not have
equal parts. -/
theorem decompose_unsound :
    dhNorm F.e (ex (ex g a) b) = dhNorm F.e (ex (ex g b) a) ∧
      dhNorm F.e (ex g a) ≠ dhNorm F.e (ex g b) :=
  ⟨by decide, by decide⟩

end TamaleanTheories.DH.Obstacles
