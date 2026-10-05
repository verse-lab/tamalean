import TamaleanCore.Proof.Matching.CertCheck
import TamaleanCore.Normalized.Linearity

/-!
# Action→premise consumption bridge

Observing an action `A @ i` forces step `i` to **consume** a fact `L`: every rule
that can emit `A` (does not `clash`) must match `A` and have `L` among its
premises.  `L` need not be fully determined by `A` — a premise's hidden parameters
(session keys/ids) are renamed to fresh metas at offset `off` and threaded by
`freshVal` in the soundness.

The core `actionConsumes_premiseCS` (proved in `RefutationChecker`, which is where the
carrier gate is cashed in) lands the consumed fact in the (full) premise multiset;
linearity (`filterLinear`) and prior-state placement are *optional* corollaries.  This is
shared infrastructure: the linear-fact collision (`LinearCollision`) uses the linear
corollary; message deduction (`Sources` / `Covered_sound`) uses the state corollary
(`K(s) ⇒ KU(s)`, with `KU` persistent).
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **The registry scan** shared by the two action→premise checks: every rule action
that can emit `A` (does not `clash`) must match `A`, and the rule must then have `L`
among its premises.  `L` need *not* be fully determined by `A`: a premise's
undetermined parameters are renamed to fresh metas at offset `off` (above `A`'s metas
— see `hoff`), so `L = fp.subst (σ.toSubstOffset off)` may carry fresh metas `≥ off`,
threaded by `freshVal` in the soundness statement.

The scan is purely syntactic (`GActionPattern.clash`, `matchActionPat`), so on its own
it is sound only where syntactic and normalized evaluation agree; that is exactly what
the two gates below decide. -/
def actionConsumesScan (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) (off : Nat) : Bool :=
  (List.range registry.rules.length).all fun k =>
    match registry.rules[k]? with
    | none => true
    | some lr => lr.rule.actions.all fun ap =>
        ap.clash A ||
        (match matchActionPat ap A [] with
         | none => false
         | some σ =>
           lr.rule.premises.any fun fp => decide (fp.subst (σ.toSubstOffset off) = L))

/-- **Action→premise bridge**, gated on the *conditional* law: the carrier is structural at
constructors ∧ the registry is variable-originating ∧ the query is constructor-built, **or**
the pattern-local condition along `argwise` — the gate `certActionGate`/`sharpActionGate`
already use.  A carrier with destructor equations passes, and so does a carrier that
genuinely normalizes whenever the query and the same-head rule actions mention no symbol it
normalizes at — `Gen(?0, ?1)` consuming `Fr(?1)` over the DH carrier.  The trailing
`argwise` defaults to the carrier's own `argwise`, which is where the reduction checker
evaluates it; for the free theory that is `fun _ => true`, so the gate is open for every
query (`certActionGate_free`).

Its soundness (`actionConsumes_premiseCS`, in `RefutationChecker`) concludes about the
**normalized** valuations, which is all a collapsing carrier pins — see
`GStep.normValuation_destructorFree` and `CollapseCounterexample`. -/
def actionConsumesFactCheckCS (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) (off : Nat) (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  certActionGate registry A argwise && actionConsumesScan registry A L off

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
  | ProtoFact s args =>
      have hs : Sig.persistent s = false := by simpa [GFactPattern.isLinear] using h
      simpa [GFactPattern.eval, GFact.mapTerms, GFact.isPersistent] using hs

end TamaleanCore
