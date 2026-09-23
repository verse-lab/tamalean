import TamaleanCore.CertCheck
import TamaleanCore.RefutationChecker

/-!
# Soundness of the certificate checker

`checkActionCert … cert = true → (the property holds)`.  The proof recurses on a
*fuel* bound for the certificate depth (so the certificate stays a plain
parameter — no well-founded recursion).  At each producing step the registry
conclusion either `clash`es the query (refuted by `clash_sound`) or is covered
by a certificate source whose `emit`/`chase` obligation is discharged by the
`Bridge` lemmas (the `chase` case recursing at lower fuel).  Per-node reasoning
mirrors `checkFactQuery_sound`; only the source is now obtained from the
certificate's coverage rather than an all-rules scan.

## What the carrier gate buys

`factCoverage`/`actionCoverage` used to demand `registry.theory.syntacticMatching`
outright, and the proof below then rewrote every `evalT` to `eval` in one step.  The
gate is now the disjunction `certFactGate`/`certActionGate` (see `CertCheck`), so the
proof runs in the branches the gate opens.  For the fact gate they are packaged as
`CertGate`:

* **syntactic** — `evalT = eval` everywhere, exactly as before; or
* **structural** — the carrier is the identity on destructor-free terms and the registry
  is variable-originating, so `evalT = eval` holds at the *normalized* valuation, which
  is all the argument ever needs (the WLOG lemma `evalT_normalize_valuation` moves it
  there, and `GStep.normValuation_destructorFree` supplies destructor-freeness).

The action gate has a third, **pattern-local** branch: the query and the same-head rule
actions are built from symbols the carrier is argument-wise at.  That branch says nothing
about the rest of the rule, so `checkActionCert_sound_norm` reads only the *emitter's*
action plainly (`certActionGate_source`); the emitted consequent and the chased premise
are read modulo the theory, which is all their uses need.

Because the normalized valuation is the only one a general carrier pins, the statements
speak about `evalT` rather than `eval`: the query observed is `Q.evalT registry.theory qv`
(definitionally `registry.actionAtIdx dt (Q.eval qv) i`, the surface DSL's own reading),
and so is the witness.  Under `syntacticMatching` the two coincide, so nothing that used
to be provable is lost — `checkActionCert_sound_of_syntacticMatching` restates the old
form verbatim.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Certificate depth
-- ============================================================================

mutual
def FactSource.depth : FactSource Sig → Nat
  | .emit _ _ => 0
  | .chase _ _ _ sub => 1 + FactSource.depthMax sub
def FactSource.depthMax : List (FactSource Sig) → Nat
  | [] => 0
  | s :: ss => max s.depth (FactSource.depthMax ss)
end

def factCertDepth (cert : FactCert Sig) : Nat := FactSource.depthMax cert

def ActionSource.depth : ActionSource Sig → Nat
  | .emit _ _ => 0
  | .chase _ _ _ sub => 1 + factCertDepth sub

-- ============================================================================
-- Bookkeeping lemmas
-- ============================================================================

theorem FactSource.depth_le_depthMax {s : FactSource Sig} :
    ∀ {cert : List (FactSource Sig)}, s ∈ cert → s.depth ≤ FactSource.depthMax cert := by
  intro cert hm
  induction cert with
  | nil => simp at hm
  | cons a as ih =>
    simp only [FactSource.depthMax]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact le_max_left _ _
    · exact le_trans (ih hm') (le_max_right _ _)

theorem checkFactSourceList_mem (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) {cert : List (FactSource Sig)} {s : FactSource Sig}
    (h : checkFactSourceList registry C F cert = true) (hm : s ∈ cert) :
    checkFactSource registry C F s = true := by
  induction cert with
  | nil => simp at hm
  | cons a as ih =>
    rw [checkFactSourceList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact ih h.2 hm'

-- ============================================================================
-- The carrier gate, cashed in
-- ============================================================================

/-- The inlined origination check of `CertCheck` is the one the reduction gates use. -/
theorem GRuleRegistry.groundedCert_eq (registry : GRuleRegistry Sig) :
    registry.groundedCert = registry.groundedB := rfl

/-- The certificate checker's fact gate passes the reduction checker's, which widens it
pattern-locally (`Refutation.Checker.sharpFactGate`); `certFactGate` itself stays
carrier-wide because `lineageCoverCheck` (`LineageCheck`) consumes it as
`ConstructorStructural`. -/
theorem certFactGate_sharp {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {argwise : Sig.FunSym → Bool} (h : certFactGate registry F = true) :
    Refutation.Checker.sharpFactGate registry F argwise = true :=
  Refutation.Checker.sharpFactGate_of_certFactGate h

/-- The certificate checker's action gate **is** the reduction checker's, at every
`argwise`. -/
theorem certActionGate_eq (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    (argwise : Sig.FunSym → Bool) :
    certActionGate registry Q argwise = Refutation.Checker.sharpActionGate registry Q argwise := rfl

/-- The restatement of `DerivedSources.argwiseAlong` in `CertCheck` is that function. -/
theorem GTerm.argwiseAlongCert_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool) :
    ∀ t : GTerm TSig, t.argwiseAlongCert argwise = t.argwiseAlong argwise := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const c => rfl
  | func f args ih =>
      rw [GTerm.argwiseAlongCert_func, GTerm.argwiseAlong_func]
      congr 1
      induction args with
      | nil => rfl
      | cons a as ihl =>
          simp only [List.all_cons]
          rw [ih a (List.mem_cons_self ..),
            ihl (fun q hq => ih q (List.mem_cons_of_mem _ hq))]

theorem GTermPattern.argwiseAlongCert_eq {TSig : GTermSignature} (argwise : TSig.FunSym → Bool) :
    ∀ p : GTermPattern TSig, p.argwiseAlongCert argwise = p.argwiseAlong argwise := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => rfl
  | concrete t => exact GTerm.argwiseAlongCert_eq argwise t
  | func f args ih =>
      rw [GTermPattern.argwiseAlongCert_func, GTermPattern.argwiseAlong_func]
      congr 1
      induction args with
      | nil => rfl
      | cons a as ihl =>
          simp only [List.all_cons]
          rw [ih a (List.mem_cons_self ..),
            ihl (fun q hq => ih q (List.mem_cons_of_mem _ hq))]

/-- What a passing **fact** gate hands the soundness proof: either the carrier is
syntactic, or it is structural at constructors **and** the registry is
variable-originating.  Both branches give "normalized evaluation is plain evaluation" on
everything a trace carries; the lemmas below are the two-branch form of that. -/
def CertGate (registry : GRuleRegistry Sig) : Prop :=
  registry.theory.syntacticMatching = true ∨
    (registry.theory.ConstructorStructural ∧ registry.Grounded)

theorem CertGate.of_factGate {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (h : certFactGate registry F = true) : CertGate registry := by
  rcases factGate_cases h with hsyn | ⟨hgr, _⟩
  · exact Or.inl hsyn
  · exact Or.inr ⟨factGate_structural h, hgr⟩

/-- **Query side, facts.**  Under the gate, a fact query available in a reachable state
evaluates without normalization at the normalized valuation. -/
theorem certFactGate_query {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (hgate : certFactGate registry F = true)
    {s : GState Sig} {tr : GDetailedTrace Sig}
    (hsteps : GSteps registry initialState tr s)
    (tv : Sig.TermValuation) (hmem : F.evalT registry.theory tv ∈ s) :
    F.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = F.eval (fun m => registry.theory.normTerm (tv m)) :=
  factGate_query hgate hsteps tv hmem

/-- **Query side, actions.**  The `_along` form takes the carrier law at an arbitrary
`argwise`; the plain form is its instance at the default, where the law is free
(`GTheory.argwiseFuncs_none`). -/
theorem certActionGate_query_along {registry : GRuleRegistry Sig} {Q : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : certActionGate registry Q argwise = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (tv : Sig.TermValuation) {i : Nat}
    (hobs : dt.actionAtIdx (Q.evalT registry.theory tv) i) :
    Q.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = Q.eval (fun m => registry.theory.normTerm (tv m)) := by
  rw [certActionGate_eq] at hgate
  exact Refutation.Checker.sharpActionGate_query_along hfun hgate htr tv hobs

theorem certActionGate_query {registry : GRuleRegistry Sig} {Q : GActionPattern Sig}
    (hgate : certActionGate registry Q = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (tv : Sig.TermValuation) {i : Nat}
    (hobs : dt.actionAtIdx (Q.evalT registry.theory tv) i) :
    Q.evalT registry.theory (fun m => registry.theory.normTerm (tv m))
      = Q.eval (fun m => registry.theory.normTerm (tv m)) :=
  certActionGate_query_along registry.theory.argwiseFuncs_none hgate htr tv hobs

/-- **Source side, the emitter.**  Under the action gate, the action of the step that
emitted the query — one with the query's head — evaluates without normalization at the
step's normalized valuation. -/
theorem certActionGate_source_along {registry : GRuleRegistry Sig} {Q : GActionPattern Sig}
    {argwise : Sig.FunSym → Bool} (hfun : registry.theory.ArgwiseFuncs argwise)
    (hgate : certActionGate registry Q argwise = true) {ra : GStep Sig}
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory) (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀) (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {ap : GActionPattern Sig} (hap : ap ∈ ra.lawfulRule.rule.actions)
    (hhead : ap.sameHead Q = true) :
    ap.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = ap.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  rw [certActionGate_eq] at hgate
  exact Refutation.Checker.sharpActionGate_source_along hfun hgate hmem htheory hside hpre
    hprem hap hhead

theorem certActionGate_source {registry : GRuleRegistry Sig} {Q : GActionPattern Sig}
    (hgate : certActionGate registry Q = true) {ra : GStep Sig}
    (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory) (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀) (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {ap : GActionPattern Sig} (hap : ap ∈ ra.lawfulRule.rule.actions)
    (hhead : ap.sameHead Q = true) :
    ap.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = ap.eval (fun m => registry.theory.normTerm (ra.valuation m)) :=
  certActionGate_source_along registry.theory.argwiseFuncs_none hgate hmem htheory hside hpre
    hprem hap hhead

/-- **Source side, conclusions.** -/
theorem CertGate.source_conclusion {registry : GRuleRegistry Sig} (hg : CertGate registry)
    {ra : GStep Sig} (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory) (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀) (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {fp : GFactPattern Sig} (hfp : fp ∈ ra.lawfulRule.rule.conclusions) :
    fp.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = fp.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  rcases hg with hsyn | ⟨hstr, hgr⟩
  · exact GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn _ _
  · exact GStep.conclusion_evalT_eq_eval_norm hstr (hgr _ hmem) htheory hside
      (fun f hf t ht =>
        reachable_destructorFree_of_structural hstr hgr hpre f (hprem f hf) t ht) hfp

/-- **Source side, actions.** -/
theorem CertGate.source_action {registry : GRuleRegistry Sig} (hg : CertGate registry)
    {ra : GStep Sig} (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory) (hside : ra.sideConditionsHold)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀) (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {ap : GActionPattern Sig} (hap : ap ∈ ra.lawfulRule.rule.actions) :
    ap.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = ap.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  rcases hg with hsyn | ⟨hstr, hgr⟩
  · exact GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsyn _ _
  · exact GStep.action_evalT_eq_eval_norm hstr (hgr _ hmem) htheory hside
      (fun f hf t ht =>
        reachable_destructorFree_of_structural hstr hgr hpre f (hprem f hf) t ht) hap

/-- **Source side, premises.**  A rule's premise is constructor-built and its instance is
available in the reachable pre-state, hence destructor-free — so it too evaluates without
normalization at the step's normalized valuation. -/
theorem CertGate.source_premise {registry : GRuleRegistry Sig} (hg : CertGate registry)
    {ra : GStep Sig} (htheory : ra.theory = registry.theory)
    {s₀ : GState Sig} {tr : GDetailedTrace Sig}
    (hpre : GSteps registry initialState tr s₀) (hprem : ∀ f ∈ ra.premise, f ∈ s₀)
    {p : GFactPattern Sig} (hp : p ∈ ra.lawfulRule.rule.premises) :
    p.evalT registry.theory (fun m => registry.theory.normTerm (ra.valuation m))
      = p.eval (fun m => registry.theory.normTerm (ra.valuation m)) := by
  rcases hg with hsyn | ⟨hstr, hgr⟩
  · exact GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsyn _ _
  · have hco := GProtocolRule.constructorOnly_of_valid ra.lawfulRule.valid
    simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
    have hmem : p.evalT registry.theory ra.valuation ∈ ra.premise := by
      rw [← htheory]; exact GStep.mem_premise.mpr ⟨p, hp, rfl⟩
    exact GFactPattern.evalT_eq_eval_normTv _ hstr p (hco.1.1 p hp) ra.valuation
      (fun t ht => reachable_destructorFree_of_structural hstr hgr hpre _ (hprem _ hmem) t ht)

/-- Extending a normalized valuation with a normalized one stays normalized. -/
theorem freshVal_normalized (T : GTheory Sig) (off : Nat) {qv val : Sig.TermValuation}
    (hqv : ∀ m, T.normTerm (qv m) = qv m) (hval : ∀ m, T.normTerm (val m) = val m) :
    ∀ m, T.normTerm (freshVal off qv val m) = freshVal off qv val m := by
  intro m
  by_cases h : off ≤ m.val
  · rw [show freshVal off qv val m = val ⟨m.val - off⟩ from by simp [freshVal, h]]
    exact hval _
  · rw [show freshVal off qv val m = qv m from by simp [freshVal, h]]
    exact hqv _

/-- A normalized instance is a fixed point of the carrier (fact level). -/
theorem GFactPattern.normFact_evalT (T : GTheory Sig) (F : GFactPattern Sig)
    (ρ : Sig.TermValuation) : T.normFact (F.evalT T ρ) = F.evalT T ρ :=
  T.normFact_idempotent _

/-- A normalized instance is a fixed point of the carrier (action level). -/
theorem GActionPattern.normAction_evalT (T : GTheory Sig) (A : GActionPattern Sig)
    (ρ : Sig.TermValuation) : T.normAction (A.evalT T ρ) = A.evalT T ρ :=
  T.normAction_idempotent _

/-- The surface DSL's registry-aware occurrence **is** occurrence of the normalized
instance — definitionally, so the statements below are the DSL's own reading. -/
theorem GRuleRegistry.actionAtIdx_eq_evalT (registry : GRuleRegistry Sig)
    (dt : GDetailedTrace Sig) (A : GActionPattern Sig) (tv : Sig.TermValuation) (i : Nat) :
    registry.actionAtIdx dt (A.eval tv) i = dt.actionAtIdx (A.evalT registry.theory tv) i := rfl

-- ============================================================================
-- Fact-certificate soundness (recursion on the fuel bound)
-- ============================================================================

/-- The fact-certificate core, run at an **already normalized** valuation — the only shape
a general carrier pins down.  `checkFactCert_sound` is this lemma with the query
valuation normalized first (which the WLOG lemma says changes nothing). -/
theorem checkFactCert_sound_norm (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) :
    ∀ (cert : FactCert Sig) (F : GFactPattern Sig),
      factCertDepth cert ≤ fuel → checkFactCert registry C F cert = true →
      ∀ {dt : GDetailedTrace Sig} (_htr : registry.DetailedTraces dt)
        (qv : Sig.TermValuation)
        (_hqv : ∀ m, registry.theory.normTerm (qv m) = qv m)
        {i : Nat} {s₁ : GState Sig},
        GSteps registry initialState (dt.take i) s₁ → F.eval qv ∈ s₁ →
        ∃ k, k < i ∧ dt.actionAtIdx (C.evalT registry.theory qv) k := by
  intro cert F hd hchk dt htr qv hqv i s₁ hpre hf
  obtain ⟨j, hjlen, hji, hc, hrule, hside⟩ := fact_origin hpre hf
  rw [GStep.mem_conclusion] at hc
  obtain ⟨fp', hfp', hcev⟩ := hc
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hchk' := Bool.and_eq_true_iff.mp (by simpa only [checkFactCert] using hchk)
  obtain ⟨hcovFull, hlist⟩ := hchk'
  have hcov' := Bool.and_eq_true_iff.mp (by simpa only [factCoverage] using hcovFull)
  obtain ⟨hgate, hcov⟩ := hcov'
  have hg : CertGate registry := CertGate.of_factGate hgate
  have htheory := registry.step_theory htr hjlen
  -- the producing step's own prefix run, and its premises in the state it reached
  have hjtake : j < (dt.take i).length := by simp only [List.length_take]; omega
  obtain ⟨t₁, t₂, hprej, htj⟩ := hpre.decompose hjtake
  rw [List.getElem_take] at htj
  have hmin : min j i = j := by omega
  rw [List.take_take, hmin] at hprej
  have hpremAvail : ∀ f ∈ dt[j].premise, f ∈ t₁ := htj.premise_avail
  -- the producing conclusion, at the step's *normalized* valuation
  have hcevN : fp'.eval (fun m => registry.theory.normTerm (dt[j].valuation m)) = F.eval qv := by
    rw [← hcev, htheory,
      GFactPattern.evalT_normalize_valuation registry.theory fp' dt[j].valuation,
      hg.source_conclusion hrule htheory hside hprej hpremAvail hfp']
  have hcj := (List.all_eq_true.mp hcov) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcfp := (List.all_eq_true.mp hcj) fp' hfp'
  rw [Bool.or_eq_true] at hcfp
  rcases hcfp with hclash | hmatch
  · exact absurd hcevN (GFactPattern.clash_sound hclash _ qv)
  · rw [Bool.and_eq_true] at hmatch
    obtain ⟨_, hcovered⟩ := hmatch
    rw [List.any_eq_true] at hcovered
    obtain ⟨s, hsmem, hscov⟩ := hcovered
    have hsvalid := checkFactSourceList_mem registry C F hlist hsmem
    cases s with
    | emit ix src =>
      rw [FactSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkFactSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchFactPat fp' F [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true] at hsvalid
        obtain ⟨_, hemit⟩ := hsvalid
        rw [emitsC, List.any_eq_true] at hemit
        obtain ⟨a2, ha2mem, ha2cond⟩ := hemit
        rw [Bool.and_eq_true] at ha2cond
        obtain ⟨ha2metas, ha2subst⟩ := ha2cond
        have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
        have hagree := val_agree_of_matchFact hm hcevN
        have hcovm : ∀ id ∈ a2.metas,
            registry.theory.normTerm (dt[j].valuation id) = (σ.toSubst id).eval qv := by
          intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
        have hchain : a2.evalT dt[j].theory dt[j].valuation = C.eval qv := by
          rw [htheory,
            GActionPattern.evalT_normalize_valuation registry.theory a2 dt[j].valuation,
            hg.source_action hrule htheory hside hprej hpremAvail ha2mem,
            actionTarget_eval hcovm, hsubstEq]
        have hCnorm : C.evalT registry.theory qv = C.eval qv := by
          show registry.theory.normAction (C.eval qv) = C.eval qv
          rw [← hchain, htheory]
          exact registry.theory.normAction_idempotent _
        refine ⟨j, hji, GDetailedTrace.actionAtIdx_intro hjlen ?_⟩
        rw [hCnorm, GStep.mem_label]
        exact ⟨a2, ha2mem, hchain⟩
    | chase ix src premise sub =>
      rw [FactSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkFactSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchFactPat fp' F [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsvalid
        obtain ⟨⟨⟨_, hpremmem⟩, hsubcov⟩, hsublist⟩ := hsvalid
        have hdsub : 1 + factCertDepth sub ≤ fuel :=
          le_trans (FactSource.depth_le_depthMax (cert := cert) hsmem) hd
        obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
        -- The extended valuation: `qv` below the fresh offset, the producing step's
        -- *normalized* values at the renamed fresh metas above it.  The fact query is
        -- unchanged below the offset, so the producing conclusion still matches it.
        have hFqv : fp'.eval (fun m => registry.theory.normTerm (dt[j].valuation m))
            = F.eval (freshVal (freshOffset F C) qv
                (fun m => registry.theory.normTerm (dt[j].valuation m))) := by
          rw [hcevN]; exact (GFactPattern.eval_freshVal (off := freshOffset F C)
            (Nat.le_max_left _ _)).symm
        have hagree := val_agree_of_matchFact hm hFqv
        -- Bridge: the chased premise under the extended valuation is the actual premise.
        have hbridge : (chaseFactQuery C F σ premise).eval
            (freshVal (freshOffset F C) qv
              (fun m => registry.theory.normTerm (dt[j].valuation m)))
            = premise.eval (fun m => registry.theory.normTerm (dt[j].valuation m)) :=
          toSubstOffset_eval σ (freshOffset F C) qv
            (fun m => registry.theory.normTerm (dt[j].valuation m)) premise
            (fun id _ hsome => hagree id (matchFactPat_dom hm id hsome))
        have hmemprem : premise.eval (fun m => registry.theory.normTerm (dt[j].valuation m))
            ∈ dt[j].premise := by
          rw [GStep.mem_premise]
          exact ⟨premise, of_decide_eq_true hpremmem, by
            rw [htheory,
              GFactPattern.evalT_normalize_valuation registry.theory premise dt[j].valuation,
              hg.source_premise htheory hprej hpremAvail (of_decide_eq_true hpremmem)]⟩
        have hmemt1 : (chaseFactQuery C F σ premise).eval
            (freshVal (freshOffset F C) qv
              (fun m => registry.theory.normTerm (dt[j].valuation m))) ∈ t₁ := by
          rw [hbridge]; exact htj.premise_avail _ hmemprem
        have hqv2 : ∀ m, registry.theory.normTerm
            (freshVal (freshOffset F C) qv
              (fun m => registry.theory.normTerm (dt[j].valuation m)) m)
            = freshVal (freshOffset F C) qv
              (fun m => registry.theory.normTerm (dt[j].valuation m)) m :=
          freshVal_normalized registry.theory _ hqv
            (fun m => registry.theory.normTerm_idempotent _)
        have hsubchk : checkFactCert registry C (chaseFactQuery C F σ premise) sub = true := by
          rw [checkFactCert, Bool.and_eq_true]; exact ⟨hsubcov, hsublist⟩
        obtain ⟨k, hki, hk⟩ := checkFactCert_sound_norm registry C n sub
          (chaseFactQuery C F σ premise) (by omega) hsubchk htr
          (freshVal (freshOffset F C) qv
            (fun m => registry.theory.normTerm (dt[j].valuation m))) hqv2 hprej hmemt1
        -- the witness `k < j < i`; `C`'s metas lie below the offset, so its value is the same.
        have hCsame : C.evalT registry.theory
            (freshVal (freshOffset F C) qv
              (fun m => registry.theory.normTerm (dt[j].valuation m)))
            = C.evalT registry.theory qv := by
          show registry.theory.normAction (C.eval _) = registry.theory.normAction (C.eval qv)
          rw [GActionPattern.eval_freshVal (off := freshOffset F C) (Nat.le_max_right _ _)]
        exact ⟨k, Nat.lt_trans hki hji, by rwa [hCsame] at hk⟩
  termination_by fuel

/-- **Fact-certificate soundness.**  A validated fact certificate turns "the query's
normalized instance is available after `i` steps" into "the consequent's normalized
instance is observed strictly earlier". -/
theorem checkFactCert_sound (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) :
    ∀ (cert : FactCert Sig) (F : GFactPattern Sig),
      factCertDepth cert ≤ fuel → checkFactCert registry C F cert = true →
      ∀ {dt : GDetailedTrace Sig} (_htr : registry.DetailedTraces dt)
        (qv : Sig.TermValuation) {i : Nat} {s₁ : GState Sig},
        GSteps registry initialState (dt.take i) s₁ →
        F.evalT registry.theory qv ∈ s₁ →
        ∃ k, k < i ∧ dt.actionAtIdx (C.evalT registry.theory qv) k := by
  intro cert F hd hchk dt htr qv i s₁ hpre hf
  have hcov' := Bool.and_eq_true_iff.mp
    (by simpa only [factCoverage] using
      (Bool.and_eq_true_iff.mp (by simpa only [checkFactCert] using hchk)).1)
  have hgate : certFactGate registry F = true := hcov'.1
  have hFn : F.eval (fun m => registry.theory.normTerm (qv m)) ∈ s₁ := by
    rw [← certFactGate_query hgate hpre qv hf,
      ← GFactPattern.evalT_normalize_valuation registry.theory F qv]
    exact hf
  obtain ⟨k, hki, hk⟩ := checkFactCert_sound_norm registry C fuel cert F hd hchk htr
    (fun m => registry.theory.normTerm (qv m))
    (fun m => registry.theory.normTerm_idempotent _) hpre hFn
  refine ⟨k, hki, ?_⟩
  rwa [← GActionPattern.evalT_normalize_valuation registry.theory C qv] at hk

-- ============================================================================
-- Top-level (antecedent action) soundness
-- ============================================================================

/-- The action-certificate core, with the query read plainly.  Only the emitter's own
action is read plainly on the rule side (`certActionGate_source`): the emitted consequent
and a chased premise are read modulo the theory — the consequent's witness is stated
modulo the theory anyway, and the chased sub-certificate is run through
`checkFactCert_sound`, whose hypothesis is the premise's normalized instance. -/
theorem checkActionCert_sound_norm (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) (cert : ActionCert Sig)
    (hchk : checkActionCert registry C Q cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (Q.eval qv) i) :
    ∃ k, k ≤ i ∧ dt.actionAtIdx (C.evalT registry.theory qv) k ∧
      (cert.all ActionSource.isChase = true → k < i) := by
  obtain ⟨hi, hL, hrule, hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  rw [GStep.mem_label] at hL
  obtain ⟨ap', hap', haev⟩ := hL
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hchk' := Bool.and_eq_true_iff.mp (by simpa only [checkActionCert] using hchk)
  obtain ⟨hcovFull, hlist⟩ := hchk'
  have hcov' := Bool.and_eq_true_iff.mp (by simpa only [actionCoverage] using hcovFull)
  obtain ⟨hgate, hcov⟩ := hcov'
  have htheory := registry.step_theory htr hi
  -- the emitter has the query's head, so the gate's registry side covers its action
  have hhead : ap'.sameHead Q = true := by
    have h := haev
    rw [htheory] at h
    exact GActionPattern.sameHead_of_evalT_eq_eval _ h
  have haevN : ap'.eval (fun m => registry.theory.normTerm (dt[i].valuation m)) = Q.eval qv := by
    rw [← haev, htheory,
      GActionPattern.evalT_normalize_valuation registry.theory ap' dt[i].valuation,
      certActionGate_source hgate hrule htheory hside hpre hprem hap' hhead]
  have hcj := (List.all_eq_true.mp hcov) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcap := (List.all_eq_true.mp hcj) ap' hap'
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hclash | hmatch
  · exact absurd haevN (GActionPattern.clash_sound hclash _ qv)
  · rw [Bool.and_eq_true] at hmatch
    obtain ⟨_, hcovered⟩ := hmatch
    rw [List.any_eq_true] at hcovered
    obtain ⟨s, hsmem, hscov⟩ := hcovered
    have hsvalid := (List.all_eq_true.mp hlist) s hsmem
    cases s with
    | emit ix src =>
      rw [ActionSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkActionSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchActionPat ap' Q [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true] at hsvalid
        obtain ⟨_, hemit⟩ := hsvalid
        rw [emitsC, List.any_eq_true] at hemit
        obtain ⟨a2, ha2mem, ha2cond⟩ := hemit
        rw [Bool.and_eq_true] at ha2cond
        obtain ⟨ha2metas, ha2subst⟩ := ha2cond
        have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
        have hagree := val_agree_of_matchAction hm haevN
        have hcovm : ∀ id ∈ a2.metas,
            registry.theory.normTerm (dt[i].valuation id) = (σ.toSubst id).eval qv := by
          intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
        -- the emitted consequent, modulo the theory: the witness is stated that way
        have hchain : a2.evalT dt[i].theory dt[i].valuation = C.evalT registry.theory qv := by
          rw [htheory,
            GActionPattern.evalT_normalize_valuation registry.theory a2 dt[i].valuation]
          unfold GActionPattern.evalT
          rw [actionTarget_eval hcovm, hsubstEq]
        refine ⟨i, le_refl i, GDetailedTrace.actionAtIdx_intro hi ?_,
          fun h => absurd (List.all_eq_true.mp h _ hsmem) (by simp [ActionSource.isChase])⟩
        rw [GStep.mem_label]
        exact ⟨a2, ha2mem, hchain⟩
    | chase ix src premise sub =>
      rw [ActionSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkActionSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchActionPat ap' Q [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsvalid
        obtain ⟨⟨⟨_, hpremmem⟩, hsubcov⟩, hsublist⟩ := hsvalid
        -- The extended valuation, with offset above the antecedent query `Q` and the
        -- consequent `C` (the offset used by `chaseFactQueryA`).
        have hQqv : ap'.eval (fun m => registry.theory.normTerm (dt[i].valuation m))
            = Q.eval (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv
                (fun m => registry.theory.normTerm (dt[i].valuation m))) := by
          rw [haevN]; exact (GActionPattern.eval_freshVal
            (off := max (metaCeil Q.metas) (metaCeil C.metas)) (Nat.le_max_left _ _)).symm
        have hagree := val_agree_of_matchAction hm hQqv
        have hbridge : (chaseFactQueryA C Q σ premise).eval
            (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv
              (fun m => registry.theory.normTerm (dt[i].valuation m)))
            = premise.eval (fun m => registry.theory.normTerm (dt[i].valuation m)) :=
          toSubstOffset_eval σ (max (metaCeil Q.metas) (metaCeil C.metas)) qv
            (fun m => registry.theory.normTerm (dt[i].valuation m)) premise
            (fun id _ hsome => hagree id (matchActionPat_dom hm id hsome))
        -- the chased premise, modulo the theory: its stored instance is in the step's
        -- premise multiset outright, and the bridge identifies it with the sub-query's
        -- normalized instance at the extended valuation
        have hmempremT : premise.evalT registry.theory dt[i].valuation ∈ dt[i].premise := by
          rw [GStep.mem_premise]
          exact ⟨premise, of_decide_eq_true hpremmem, by rw [htheory]⟩
        have hbridgeT : (chaseFactQueryA C Q σ premise).evalT registry.theory
            (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv
              (fun m => registry.theory.normTerm (dt[i].valuation m)))
            = premise.evalT registry.theory dt[i].valuation := by
          unfold GFactPattern.evalT
          rw [hbridge]
          exact (GFactPattern.evalT_normalize_valuation registry.theory premise
            dt[i].valuation).symm
        have hmems1 : (chaseFactQueryA C Q σ premise).evalT registry.theory
            (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv
              (fun m => registry.theory.normTerm (dt[i].valuation m))) ∈ s₁ := by
          rw [hbridgeT]; exact hprem _ hmempremT
        have hsubchk : checkFactCert registry C (chaseFactQueryA C Q σ premise) sub = true := by
          rw [checkFactCert, Bool.and_eq_true]; exact ⟨hsubcov, hsublist⟩
        obtain ⟨k, hki, hk⟩ := checkFactCert_sound registry C (factCertDepth sub) sub
          (chaseFactQueryA C Q σ premise) (le_refl _) hsubchk htr
          (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv
            (fun m => registry.theory.normTerm (dt[i].valuation m))) hpre hmems1
        have hCsame : C.evalT registry.theory
            (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv
              (fun m => registry.theory.normTerm (dt[i].valuation m)))
            = C.evalT registry.theory qv := by
          show registry.theory.normAction (C.eval _) = registry.theory.normAction (C.eval qv)
          rw [GActionPattern.eval_freshVal
            (off := max (metaCeil Q.metas) (metaCeil C.metas)) (Nat.le_max_right _ _)]
        exact ⟨k, Nat.le_of_lt hki, by rwa [hCsame] at hk, fun _ => hki⟩

/-- **Top-level certificate soundness.**  `hobs`/the witness are stated on the *normalized*
instance — definitionally `registry.actionAtIdx dt (Q.eval qv) i`, the surface DSL's own
reading (`GRuleRegistry.actionAtIdx_eq_evalT`). -/
theorem checkActionCert_sound (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) (cert : ActionCert Sig)
    (hchk : checkActionCert registry C Q cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (Q.evalT registry.theory qv) i) :
    ∃ k, k ≤ i ∧ dt.actionAtIdx (C.evalT registry.theory qv) k ∧
      (cert.all ActionSource.isChase = true → k < i) := by
  have hgate : certActionGate registry Q = true :=
    (Bool.and_eq_true_iff.mp (by simpa only [actionCoverage] using
      (Bool.and_eq_true_iff.mp (by simpa only [checkActionCert] using hchk)).1)).1
  have hobsN : dt.actionAtIdx (Q.eval (fun m => registry.theory.normTerm (qv m))) i := by
    rw [← certActionGate_query hgate htr qv hobs,
      ← GActionPattern.evalT_normalize_valuation registry.theory Q qv]
    exact hobs
  obtain ⟨k, hki, hk, hlt⟩ := checkActionCert_sound_norm registry C Q cert hchk htr
    (fun m => registry.theory.normTerm (qv m)) hobsN
  refine ⟨k, hki, ?_, hlt⟩
  rwa [← GActionPattern.evalT_normalize_valuation registry.theory C qv] at hk

/-- **Nothing is lost.**  For a syntactic carrier the statement above *is* the one this
file used to prove, verbatim. -/
theorem checkActionCert_sound_of_syntacticMatching (registry : GRuleRegistry Sig)
    (hsyn : registry.theory.syntacticMatching = true)
    (C : GActionPattern Sig) (Q : GActionPattern Sig) (cert : ActionCert Sig)
    (hchk : checkActionCert registry C Q cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (Q.eval qv) i) :
    ∃ k, k ≤ i ∧ dt.actionAtIdx (C.eval qv) k ∧
      (cert.all ActionSource.isChase = true → k < i) := by
  rw [← GActionPattern.evalT_eq_eval_of_syntacticMatching registry.theory hsyn Q qv] at hobs
  obtain ⟨k, hki, hk, hlt⟩ := checkActionCert_sound registry C Q cert hchk htr qv hobs
  exact ⟨k, hki, by rwa [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] at hk, hlt⟩

end TamaleanCore
