import TamaleanCore.CertCheck
import TamaleanCore.Linearity

/-!
# Action→premise consumption bridge

Observing an action `A @ i` forces step `i` to **consume** a fact `L`: every rule
that can emit `A` (does not `clash`) must match `A` and have `L` among its
premises.  `L` need not be fully determined by `A` — a premise's hidden parameters
(session keys/ids) are renamed to fresh metas at offset `off` and threaded by
`freshVal` in the soundness.

The core `actionConsumes_premise` lands the consumed fact in the (full) premise
multiset; linearity (`filterLinear`) and prior-state placement are *optional*
corollaries.  This is shared infrastructure: the linear-fact collision
(`LinearCollision`) uses the linear corollary; message deduction (`Sources` /
`Covered_sound`) uses the state corollary (`K(s) ⇒ KU(s)`, with `KU` persistent).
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

/-- **Action→premise bridge** (unification check), gated on an *identity-normalizing*
carrier.  This is the legacy check the reduction checker's `consumes`/`freshUnique`/
`chainUnique` arms still call: their soundness proofs cash the first conjunct in as
`syntacticMatching = true`, so the flag cannot be weakened here without generalizing
those proofs to normalized valuations.  A carrier that folds a model's `equations:`
into itself (`syntacticMatching = false`) should use `actionConsumesFactCheckCS`. -/
def actionConsumesFactCheckU (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) (off : Nat) : Bool :=
  registry.theory.syntacticMatching && actionConsumesScan registry A L off

/-- **Action→premise bridge**, gated on the *conditional* law instead of the flag:
the old flag **or** (carrier structural at constructors ∧ registry variable-originating
∧ query constructor-built) **or** the pattern-local condition along `argwise` — the gate
`certActionGate`/`sharpActionGate` already use.  `true || _` reduces, so every model that
passed `actionConsumesFactCheckU` passes this one definitionally unchanged
(`actionConsumesFactCheckCS_of_U`), while a carrier with destructor equations now passes
too, and so does a carrier that genuinely normalizes whenever the query and the same-head
rule actions mention no symbol it normalizes at — `Gen(?0, ?1)` consuming `Fr(?1)` over
the DH carrier.  The trailing `argwise` defaults to admitting no symbol, which is where
the reduction checker evaluates it; the default is sound for every carrier
(`GTheory.argwiseFuncs_none`).

Its soundness (`actionConsumes_premiseCS`, in `RefutationChecker`) concludes about the
**normalized** valuations, which is all a collapsing carrier pins — see
`GStep.normValuation_destructorFree` and `CollapseCounterexample`. -/
def actionConsumesFactCheckCS (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) (off : Nat) (argwise : Sig.FunSym → Bool := fun _ => false) : Bool :=
  certActionGate registry A argwise && actionConsumesScan registry A L off

theorem actionConsumesFactCheckCS_of_U {registry : GRuleRegistry Sig}
    {A : GActionPattern Sig} {L : GFactPattern Sig} {off : Nat}
    (h : actionConsumesFactCheckU registry A L off = true) :
    actionConsumesFactCheckCS registry A L off = true := by
  rw [actionConsumesFactCheckU, Bool.and_eq_true] at h
  rw [actionConsumesFactCheckCS, Bool.and_eq_true]
  exact ⟨by simp only [certActionGate, h.1, Bool.true_or], h.2⟩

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

/-- **Action→premise bridge (core).**  Observing `A @ i` means step `i` consumes
`L`, evaluated under the **extended** valuation `freshVal off qv val_i` which fills
the renamed fresh metas with step `i`'s own values (the hidden parameters) —
landing in the (full) premise multiset.  Linearity (`filterLinear`) and prior-state
placement are *optional* add-ons, the two corollaries below.  The proof mirrors the
reachability chase (`checkFactCert_sound`): bake `freshVal` into the match-eval
equation via `eval_freshVal`, so `val_agree` yields the agreement directly in
`freshVal` terms for `toSubstOffset_eval`. -/
theorem actionConsumes_premise (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hchk : actionConsumesFactCheckU registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    L.eval (freshVal off qv (dt[i]'hobs.1).valuation) ∈ (dt[i]'hobs.1).premise := by
  rw [actionConsumesFactCheckU, Bool.and_eq_true] at hchk
  obtain ⟨hsyn, hchk⟩ := hchk
  rw [actionConsumesScan] at hchk
  obtain ⟨hi, hL, hrule, _, _, _, _⟩ := actionAtIdx_origin htr hobs
  have htheory := registry.step_theory htr hi
  have hsynStep : dt[i].theory.syntacticMatching = true := by
    rw [htheory]
    exact hsyn
  rw [GStep.mem_label] at hL
  obtain ⟨ap', hap', haev⟩ := hL
  rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep] at haev
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hcj := (List.all_eq_true.mp hchk) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcap := (List.all_eq_true.mp hcj) ap' hap'
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hclash | hmatch
  · exact absurd haev (GActionPattern.clash_sound hclash dt[i].valuation qv)
  · cases hm : matchActionPat ap' A [] with
    | none => rw [hm] at hmatch; simp at hmatch
    | some σ =>
      rw [hm, List.any_eq_true] at hmatch
      obtain ⟨fp, hfpmem, hfpcond⟩ := hmatch
      have hfpsubst : fp.subst (σ.toSubstOffset off) = L := of_decide_eq_true hfpcond
      have hAqv : ap'.eval dt[i].valuation = A.eval (freshVal off qv dt[i].valuation) := by
        rw [haev]; exact (GActionPattern.eval_freshVal (off := off) hoff).symm
      have hagree := val_agree_of_matchAction hm hAqv
      have hbridge : (fp.subst (σ.toSubstOffset off)).eval (freshVal off qv dt[i].valuation)
          = fp.eval dt[i].valuation :=
        toSubstOffset_eval σ off qv dt[i].valuation fp
          (fun id _ hsome => hagree id (matchActionPat_dom hm id hsome))
      rw [GStep.mem_premise]
      exact ⟨fp, hfpmem, by
        rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep,
          ← hbridge, hfpsubst]⟩

/-- Bridge into the **linear** premise: `actionConsumes_premise` plus `L`'s
linearity, so the consumed fact lands in `filterLinear` — what the linear-fact
collision needs. -/
theorem actionConsumesFactU_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off) (hlin : L.isLinear = true)
    (hchk : actionConsumesFactCheckU registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    L.eval (freshVal off qv (dt[i]'hobs.1).valuation) ∈ filterLinear (dt[i]'hobs.1).premise :=
  Multiset.mem_filter.mpr ⟨actionConsumes_premise registry hoff hchk htr qv hobs,
    GFactPattern.isPersistent_eval_eq_false hlin _⟩

/-- **Action→premise→state bridge.**  Like `actionConsumesFactU_sound`, but lands
the consumed fact in the *prior state* `s₀` (the state reached by the first `i`
steps), via `premise_avail`.  No linearity needed — works for **persistent** facts
too (e.g. `KU`/`KD`), which is exactly what the message-deduction covering
(`Covered_sound`) consumes.  This is the `K(s) ⇒ KU(s)` bridge: every emitter of
the action consumes `L`, so observing it puts `L` in the state beforehand. -/
theorem actionConsumes_state (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off)
    (hchk : actionConsumesFactCheckU registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    ∃ s₀, GSteps registry initialState (dt.take i) s₀ ∧
      L.eval (freshVal off qv (dt[i]'hobs.1).valuation) ∈ s₀ := by
  obtain ⟨_, _, _, _, s₀, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  exact ⟨s₀, hpre, hprem _ (actionConsumes_premise registry hoff hchk htr qv hobs)⟩

end TamaleanCore
