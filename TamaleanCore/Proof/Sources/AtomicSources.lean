import TamaleanCore.Proof.Sources.DerivedSources
import TamaleanCore.Normalized.Freshness
import TamaleanCore.Proof.Sources.Deduction

/-!
# Derived sources for **atomic** attacker facts

`DerivedSources` handles compound attacker facts; `Anchoring` handles the `KD` side of
self-anchored ones.  Both stop at an atomic term, because for a bare nonce the producers `pub`
and `gen_fresh` are genuine and cannot be excluded structurally.  This file closes the `KU`
half of that gap **generically**, so a protocol no longer writes its own honest-freshness
refinement.

## What replaces the missing sort

Tamarin states this source over a *fresh-sorted* query, `!KU(~t)`, and lists three cases —
`Coerce`, the protocol rule that emitted the nonce, and its own `fresh` rule.  We have no sorts,
so the fresh-sortedness has to come from the constraint context: `honestFreshSlot?` looks for a
slot that consumes `Fr t` under a rule the context records as *not* `gen_fresh`.

That guard buys more than sortedness — it also discharges Tamarin's third case up front. A
freshness resource is consumed once (`fresh_consumed_unique`), so if the context pins its
consumption to an honest rule, `gen_fresh` cannot have consumed it too, and the attacker cannot
have generated `t` himself.  `pub` goes by freshness, `kuApply` because a fresh atom is not a
function application.  One case survives: the coercion from `KD`.

Nothing here mentions a protocol.  The rule the context pins may be *any* registry rule other
than the attacker's generator.
-/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## The context guard -/

/-- Is this the attacker's own freshness generator?  Compared by rule **name**, which is sound
in the direction used below: different names imply different rules. -/
def isGenFreshRule (R : GLawfulProtocolRule Sig) : Bool :=
  decide (R.rule.name = (AttackerRules.genFresh Sig).rule.name)

theorem ne_genFresh_of_isGenFreshRule_false {R : GLawfulProtocolRule Sig}
    (h : isGenFreshRule R = false) : R ≠ AttackerRules.genFresh Sig := by
  intro heq
  rw [isGenFreshRule, heq] at h
  simp at h

/-- A context slot that consumes `Fr t` under a rule the context records, and that rule is not
`gen_fresh`.  This is the framework's stand-in for Tamarin's `~`-sorted query variable. -/
def honestFreshSlot? (t : Sig.GTermPattern) (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t && ctx.any (fun c' => match c' with
            | .ruleAt R slot' => decide (slot' = slot) && !isGenFreshRule R
            | _ => false) then
          some slot
        else none
    | _ => none).head?

/-- What the guard witnesses: the `Fr` consumption constraint, and a recorded non-`gen_fresh`
rule at the same slot. -/
theorem honestFreshSlot_mem {t : Sig.GTermPattern} {ctx : Ctx Sig} {slot : TimeMetaId}
    (h : honestFreshSlot? t ctx = some slot) :
    Constraint.frPremise t slot ∈ ctx ∧
      ∃ R, Constraint.ruleAt R slot ∈ ctx ∧ isGenFreshRule R = false := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | frPremise t' slot' =>
      simp only at heq
      split at heq
      next hcond =>
        simp only [Option.some.injEq] at heq
        subst heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨rfl, hany⟩ := hcond
        obtain ⟨c', hc', hc'eq⟩ := List.any_eq_true.mp hany
        cases c' with
        | ruleAt R slot'' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'eq
            obtain ⟨rfl, hgf⟩ := hc'eq
            exact ⟨hc, R, hc', hgf⟩
        | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | conclusionAt _ _ =>
            simp at hc'eq
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ | conclusionAt _ _ => simp at heq

/-- The guard really does witness an honest freshness use. -/
theorem honestFreshUse_of_slot {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {t : Sig.GTermPattern} {slot : TimeMetaId} (h : honestFreshSlot? t ctx = some slot) :
    HonestFreshUse dt (registry.theory.normTerm (t.eval tv)) := by
  obtain ⟨hfr, R, hrule, hgf⟩ := honestFreshSlot_mem h
  obtain ⟨hlen, hfrPrem⟩ := henv _ hfr
  obtain ⟨_hlen', hruleEq⟩ := henv _ hrule
  refine ⟨iv slot, hlen, ?_, ?_⟩
  · simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hfrPrem
  rw [hruleEq]
  exact ne_genFresh_of_isGenFreshRule_false hgf

/-! ## The generic source -/

/-- **The atomic `KU` source.**  For an honestly consumed fresh atom, the only immediate source
of construction knowledge is the `KD → KU` coercion: `pub` needs a constant, `kuApply` needs a
function application, and `gen_fresh` would have to consume a freshness resource that the honest
step already consumed. -/
theorem honestFresh_KU_source_KD {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    ReachableFactBefore registry dt i (GFact.KD t) := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU t) = GFact.KU t := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have htNorm : registry.theory.normTerm t = t := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: the `KD` fact was a premise, hence available in the reachable pre-state
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm
        ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm
          ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, htNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh).elim
  · exact (AttackerRules.kuApply_not_producer hp hku
      (registry.step_freshSafe htr hp hfs) hconcl hfresh).elim

/-- **The atomic `KU` source under a weak theory.**  Drop `FreshSafe` and the `kuApply`
case no longer dies: with a unit, nilpotence or destructor equation a construction step
really can *expose* the honest nonce that was sitting inside one of its arguments
(`~n ⊕ 0 = ~n`).  What `AttackerRules.kuApply_fresh_premise` still delivers is a premise
`KU u` of that very step with `t` a subterm of `u`, and premises are available in the
reachable pre-state — hence the second disjunct.

This is the twin of `honestFresh_KU_source_KD` that holds for **every** `GTheory`: no
hypothesis on the normalizer at all.  A `FreshSafe` theory recovers the one-disjunct
statement, because there the `kuApply` branch is impossible outright. -/
theorem honestFresh_KU_source_KD_or_super {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD t) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧ t.IsSubterm u := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU t) = GFact.KU t := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have htNorm : registry.theory.normTerm t = t := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  have hthy : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: exactly as in the `FreshSafe` proof
    left
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, htNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh).elim
  · -- the branch the strong law used to kill: a superterm premise survives
    right
    obtain ⟨n, rfl⟩ : ∃ n, t = GTerm.fresh n := by
      cases t with
      | fresh n => exact ⟨n, rfl⟩
      | const _ => simp [GTerm.IsFresh] at hfresh
      | func _ _ => simp [GTerm.IsFresh] at hfresh
    obtain ⟨u, huprem, husub⟩ := AttackerRules.kuApply_fresh_premise hp hku hconcl
    have hunorm : registry.theory.normFact (GFact.KU u) = GFact.KU u := by
      have := (dt[p]'hp).premise_normalized _ huprem
      rwa [hthy] at this
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    exact ⟨u, ⟨p, hpi, state0, hpre0, by rw [hunorm]; exact htrans.premise_avail _ huprem⟩, husub⟩

/-- The single surviving case, guarded by the context. -/
def honestFreshKUAlternatives (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] }]

/-- The derived refinement for an atomic `KU` query. -/
def honestFreshKURefined (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hfs : registry.theory.FreshSafe) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t

/-- The certificate of `honestFreshKURefined`. -/
theorem honestFreshKURefined_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hfs : registry.theory.FreshSafe) (t : Sig.GTermPattern) :
    (honestFreshKURefined registry hstd hwf hfs t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      obtain ⟨state, hpre, hKU⟩ := henv _ hknow
      have huse := honestFreshUse_of_slot henv hslot
      have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKU
      have hKD := honestFresh_KU_source_KD hstd hwf htr hfu hpre huse hKU' hfs
      refine ⟨{ description := "honest fresh value learned via KD",
                ingredientFacts := [.KD t] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
      intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [GFactPattern.evalT, registry.theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The plug-in refinement.**  Matches any `KU` query; declines (falls back to raw sources)
unless the context pins the term to an honest freshness consumption. -/
def honestFreshKUSources (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined registry hstd hwf hfs t) }

/-- The certificate of `honestFreshKUSources`. -/
theorem honestFreshKUSources_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    (honestFreshKUSources registry hstd hwf hfs).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined (honestFreshKURefined_sound registry hstd hwf hfs _)

/-! ## The alias-aware guard

The guard above compares the query pattern with the freshness pattern by *literal*
syntactic equality.  That is enough when one metavariable reaches both sides, and it is
exactly what fails in a real backward search: a producer split that cannot invert a
projection emits a `Constraint.eqTerm` instead of substituting, so the freshness
constraint sits on one metavariable and the `KU` query on another, joined only by a
**chain** of context equations.

In the signed-DH model the chain that pins a signing key is

    Fr(?21) … pk(?21) = pk(?20),  ?20 = ?14,  ?14 = ?7  … KU(?7)

— three links, and the first of them is a *congruence*: the equation the search recorded
is between two `pk` applications, not between the arguments.  `checkDecomposeTermEqReduction`
would peel it, but it is guarded by `Refutation.Checker.sharpTermGate`, which DH's carrier
fails at `pk`, so no reduction puts `?21 = ?20` into the context.  The closure below therefore
peels congruences itself, for the function symbols a `inj` flag marks — see
`HeadInjective` for the side condition that makes the peel sound, and why it cannot be
discharged generically.

Everything here is **additive**.  `honestFreshSlot?`, `honestFreshKURefined` and
`honestFreshKUSources` are untouched, because a guard that fires more often changes
`hasRefinement`, hence producer branch counts, hence every stored plan literal recorded
against them.  A protocol opts in by naming the aliased schema in its source list
instead; the two must not both appear, since a list holds at most one `KU` catch-all.

### Why a fuel parameter rather than a fixpoint

Plan acceptance is a kernel `decide` — see `NormalizationSpec`'s module docstring for the
same trade-off on the normalizer.  A well-founded recursion, whose equation lemmas are
proved rather than definitional, does not reduce in the kernel, so the closure is a
`Nat`-structural iteration run `ctx.length` times: one round per context constraint is
more than enough, since every link of a chain consumes a distinct constraint. -/

/-- **The side condition a congruence peel needs.**  For the symbols `inj` marks, two
same-headed applications with equal normal forms must have pairwise equal arguments —
congruence read backwards.

This is not derivable from `GTheory`'s interface, and it is genuinely false in general:
under DH, `exp(exp(g, x), y)` and `exp(exp(g, y), x)` normalize alike with different
arguments.  A protocol discharges it once for its own theory (for DH: every symbol but
`exp`, because `dhNorm` is argument-wise away from a binary exponentiation). -/
def HeadInjective (T : GTheory Sig) (inj : Sig.FunSym → Bool) : Prop :=
  ∀ f, inj f = true → ∀ as bs : List Sig.GTerm, as.length = bs.length →
    T.normTerm (.func f as) = T.normTerm (.func f bs) →
    ∀ p ∈ as.zip bs, T.normTerm p.1 = T.normTerm p.2

/-- A convenience for discharging `HeadInjective` when the theory's normalizer is
argument-wise at a symbol: equality of two mapped lists forces equality along their
zip, which is the shape `HeadInjective` asks for. -/
theorem zip_of_map_eq {α β : Type _} {g : α → β} :
    ∀ {as bs : List α}, as.map g = bs.map g → ∀ p ∈ as.zip bs, g p.1 = g p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: as, b :: bs, hmap, p, hp => by
      simp only [List.map_cons, List.cons.injEq] at hmap
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hmap.1
      · exact zip_of_map_eq hmap.2 p hp

/-- The argument pairs a congruence peel exposes: empty unless both sides are
applications of one `inj`-marked symbol at equal arity. -/
def peelPairs (inj : Sig.FunSym → Bool) (a b : Sig.GTermPattern) :
    List (Sig.GTermPattern × Sig.GTermPattern) :=
  match a, b with
  | .func f as, .func g bs =>
      if f = g && inj f && as.length == bs.length then as.zip bs else []
  | _, _ => []

/-- A peeled pair is an argument pair of one marked symbol applied at equal arity. -/
theorem peelPairs_spec {inj : Sig.FunSym → Bool} {a b : Sig.GTermPattern}
    {p : Sig.GTermPattern × Sig.GTermPattern} (h : p ∈ peelPairs inj a b) :
    ∃ (f : Sig.FunSym) (as bs : List Sig.GTermPattern),
      a = .func f as ∧ b = .func f bs ∧ inj f = true ∧ as.length = bs.length ∧
        p ∈ as.zip bs := by
  unfold peelPairs at h
  split at h
  · next f as g bs =>
      split at h
      · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨rfl, hinj⟩, hlen⟩ := hcond
          exact ⟨f, as, bs, rfl, rfl, hinj, hlen, h⟩
      · next => simp at h
  · next => simp at h

/-- Under `HeadInjective`, a peeled pair really is forced equal. -/
theorem peelPairs_normTerm {T : GTheory Sig} {inj : Sig.FunSym → Bool}
    (hinj : HeadInjective T inj) {tv : Sig.TermValuation} {a b : Sig.GTermPattern}
    (heq : T.normTerm (a.eval tv) = T.normTerm (b.eval tv))
    {p : Sig.GTermPattern × Sig.GTermPattern} (h : p ∈ peelPairs inj a b) :
    T.normTerm (p.1.eval tv) = T.normTerm (p.2.eval tv) := by
  obtain ⟨f, as, bs, rfl, rfl, hf, hlen, hmem⟩ := peelPairs_spec h
  have heq' : T.normTerm (.func f (as.map (GTermPattern.eval · tv))) =
      T.normTerm (.func f (bs.map (GTermPattern.eval · tv))) := by
    simpa using heq
  have := hinj f hf _ _ (by simp [hlen]) heq'
  have hzip : (p.1.eval tv, p.2.eval tv) ∈
      (as.map (GTermPattern.eval · tv)).zip (bs.map (GTermPattern.eval · tv)) := by
    rw [List.zip_map]
    exact List.mem_map_of_mem hmem
  exact this _ hzip

/-- **Every term pair the context forces equal**: its `mEq` constraints, plus the
argument pairs peeled off same-headed applications at `inj`-marked symbols. -/
def eqEdges (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) :
    List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.flatMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => (a, b) :: peelPairs inj a b
    | _ => []

/-- Each edge denotes equality of *normalized* evaluations.  A context equation's
denotation is `GTheory.TermEq` (`FormulaAtom.evalT` at `mEq`), so the bridge is
theory-aware for free — no syntactic-matching side condition on the plain links, and
`HeadInjective` only for the peeled ones. -/
theorem eqEdges_normTerm {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    {inj : Sig.FunSym → Bool} (hinj : HeadInjective registry.theory inj)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {p : Sig.GTermPattern × Sig.GTermPattern} (h : p ∈ eqEdges inj ctx) :
    registry.theory.normTerm (p.1.eval tv) = registry.theory.normTerm (p.2.eval tv) := by
  rw [eqEdges, List.mem_flatMap] at h
  obtain ⟨c, hc, hp⟩ := h
  cases c with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
  | ruleAt _ _ | conclusionAt _ _ => simp at hp
  | formula phi =>
      cases phi with
      | atom pos atom =>
          cases pos with
          | false => simp at hp
          | true =>
              cases atom with
              | action _ _ | tLt _ _ | tEq _ _ => simp at hp
              | mEq a b =>
                  have heq : registry.theory.normTerm (a.eval tv) =
                      registry.theory.normTerm (b.eval tv) := by
                    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                      GTheory.TermEq] using henv _ hc
                  simp only [List.mem_cons] at hp
                  rcases hp with rfl | hpeel
                  · exact heq
                  · exact peelPairs_normTerm hinj heq hpeel
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _
      | exT _ _ => simp at hp

/-- Terms one edge joins to `t`, in either orientation. -/
def eqNeighbors (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    List Sig.GTermPattern :=
  (eqEdges inj ctx).flatMap fun p =>
    (if p.1 = t then [p.2] else []) ++ (if p.2 = t then [p.1] else [])

theorem eqNeighbors_normTerm {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    {inj : Sig.FunSym → Bool} (hinj : HeadInjective registry.theory inj)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {t t' : Sig.GTermPattern}
    (h : t' ∈ eqNeighbors inj t ctx) :
    registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (t'.eval tv) := by
  rw [eqNeighbors, List.mem_flatMap] at h
  obtain ⟨p, hp, hmem⟩ := h
  have hedge := eqEdges_normTerm hinj henv hp
  rw [List.mem_append] at hmem
  rcases hmem with hl | hr
  · split at hl
    · next hp1 =>
        simp only [List.mem_singleton] at hl
        subst hl; subst hp1; exact hedge
    · next => simp at hl
  · split at hr
    · next hp2 =>
        simp only [List.mem_singleton] at hr
        subst hr; subst hp2; exact hedge.symm
    · next => simp at hr

/-- Add one term to an accumulator unless it is already present.  Keeping the
accumulator duplicate-free is what stops the iteration below from growing
exponentially in the number of rounds. -/
def eqInsert (acc : List Sig.GTermPattern) (u : Sig.GTermPattern) : List Sig.GTermPattern :=
  if acc.contains u then acc else u :: acc

theorem mem_eqInsert {acc : List Sig.GTermPattern} {u v : Sig.GTermPattern}
    (h : v ∈ eqInsert acc u) : v = u ∨ v ∈ acc := by
  rw [eqInsert] at h
  split at h
  · exact .inr h
  · exact List.mem_cons.mp h

/-- `eqInsert`, iterated over a list. -/
def eqInsertAll (acc : List Sig.GTermPattern) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => acc
  | u :: us => eqInsertAll (eqInsert acc u) us

theorem mem_eqInsertAll {acc us : List Sig.GTermPattern} {v : Sig.GTermPattern}
    (h : v ∈ eqInsertAll acc us) : v ∈ us ∨ v ∈ acc := by
  induction us generalizing acc with
  | nil => exact .inr h
  | cons u us ih =>
      rw [eqInsertAll] at h
      rcases ih h with hus | hacc
      · exact .inl (List.mem_cons_of_mem _ hus)
      · rcases mem_eqInsert hacc with rfl | hacc'
        · exact .inl (by simp)
        · exact .inr hacc'

/-- One round of closure: add every one-step neighbour of every term already collected.
`todo` is consumed structurally, so the recursion reduces in the kernel. -/
def eqExpandAux (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) (acc : List Sig.GTermPattern) :
    List Sig.GTermPattern → List Sig.GTermPattern
  | [] => acc
  | u :: us => eqExpandAux inj ctx (eqInsertAll acc (eqNeighbors inj u ctx)) us

theorem mem_eqExpandAux {inj : Sig.FunSym → Bool} {ctx : Ctx Sig}
    {acc todo : List Sig.GTermPattern} {v : Sig.GTermPattern}
    (h : v ∈ eqExpandAux inj ctx acc todo) :
    v ∈ acc ∨ ∃ u ∈ todo, v ∈ eqNeighbors inj u ctx := by
  induction todo generalizing acc with
  | nil => exact .inl h
  | cons u us ih =>
      rw [eqExpandAux] at h
      rcases ih h with hacc | ⟨w, hw, hv⟩
      · rcases mem_eqInsertAll hacc with hn | hacc'
        · exact .inr ⟨u, by simp, hn⟩
        · exact .inl hacc'
      · exact .inr ⟨w, List.mem_cons_of_mem _ hw, hv⟩

/-- One round of closure. -/
def eqExpand (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) (acc : List Sig.GTermPattern) :
    List Sig.GTermPattern :=
  eqExpandAux inj ctx acc acc

theorem mem_eqExpand {inj : Sig.FunSym → Bool} {ctx : Ctx Sig}
    {acc : List Sig.GTermPattern} {v : Sig.GTermPattern} (h : v ∈ eqExpand inj ctx acc) :
    v ∈ acc ∨ ∃ u ∈ acc, v ∈ eqNeighbors inj u ctx := mem_eqExpandAux h

/-- The rounds, bounded by a fuel parameter. -/
def eqClosureFuel (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) :
    Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | 0, acc => acc
  | n + 1, acc => eqClosureFuel inj ctx n (eqExpand inj ctx acc)

/-- Everything the context's equations join to `t`, up to chains of length
`ctx.length`. -/
def eqClosure (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    List Sig.GTermPattern :=
  eqClosureFuel inj ctx ctx.length [t]

/-- **The decidable alias test**: are `t` and `t'` joined by the reflexive–symmetric–
transitive closure of the context's term equations (and, at `inj`-marked symbols, their
congruence peels)? -/
def eqJoined (inj : Sig.FunSym → Bool) (t t' : Sig.GTermPattern) (ctx : Ctx Sig) : Bool :=
  (eqClosure inj t ctx).contains t'

/-- **Soundness of the closure.**  Every term it collects evaluates, after
normalization, to the value the seed does.  The induction is along the chain; each link
is one `.mEq` constraint's denotation (or one congruence peel of it). -/
theorem eqClosure_normTerm {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    {inj : Sig.FunSym → Bool} (hinj : HeadInjective registry.theory inj)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {t t' : Sig.GTermPattern}
    (h : t' ∈ eqClosure inj t ctx) :
    registry.theory.normTerm (t'.eval tv) = registry.theory.normTerm (t.eval tv) := by
  have key : ∀ (n : Nat) (acc : List Sig.GTermPattern),
      (∀ u ∈ acc, registry.theory.normTerm (u.eval tv) =
        registry.theory.normTerm (t.eval tv)) →
      ∀ v ∈ eqClosureFuel inj ctx n acc, registry.theory.normTerm (v.eval tv) =
        registry.theory.normTerm (t.eval tv) := by
    intro n
    induction n with
    | zero => intro acc hacc v hv; exact hacc v hv
    | succ n ih =>
        intro acc hacc v hv
        refine ih (eqExpand inj ctx acc) ?_ v hv
        intro w hw
        rcases mem_eqExpand hw with hw' | ⟨u, hu, hwu⟩
        · exact hacc w hw'
        · rw [← eqNeighbors_normTerm hinj henv hwu]
          exact hacc u hu
  refine key ctx.length [t] ?_ t' h
  intro u hu
  simp only [List.mem_singleton] at hu
  subst hu
  rfl

/-- The `Bool` test is sound. -/
theorem eqJoined_normTerm {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    {inj : Sig.FunSym → Bool} (hinj : HeadInjective registry.theory inj)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {t t' : Sig.GTermPattern}
    (h : eqJoined inj t t' ctx = true) :
    registry.theory.normTerm (t'.eval tv) = registry.theory.normTerm (t.eval tv) :=
  eqClosure_normTerm hinj henv (by simpa [eqJoined] using h)

/-! ### The guard, and the source it licenses -/

/-- The honest-freshness witnesses, factored out of `honestFreshUse_of_slot` so that
both the literal and the aliased guard can use them. -/
theorem honestFreshUse_of_witnesses {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {t' : Sig.GTermPattern} {slot : TimeMetaId} {R : GLawfulProtocolRule Sig}
    (hfr : Constraint.frPremise t' slot ∈ ctx)
    (hrule : Constraint.ruleAt R slot ∈ ctx) (hgf : isGenFreshRule R = false) :
    HonestFreshUse dt (registry.theory.normTerm (t'.eval tv)) := by
  obtain ⟨hlen, hfrPrem⟩ := henv _ hfr
  obtain ⟨_hlen', hruleEq⟩ := henv _ hrule
  refine ⟨iv slot, hlen, ?_, ?_⟩
  · simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hfrPrem
  rw [hruleEq]
  exact ne_genFresh_of_isGenFreshRule_false hgf

/-- `honestFreshSlot?`, with literal equality of the freshness pattern relaxed to the
context's equation closure. -/
def honestFreshSlotAliased? (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if eqJoined inj t t' ctx && ctx.any (fun c' => match c' with
            | .ruleAt R slot' => decide (slot' = slot) && !isGenFreshRule R
            | _ => false) then
          some slot
        else none
    | _ => none).head?

/-- What the aliased guard witnesses: an `Fr` consumption on some pattern the context
joins to `t`, and a recorded non-`gen_fresh` rule at the same slot. -/
theorem honestFreshSlotAliased_mem {inj : Sig.FunSym → Bool} {t : Sig.GTermPattern}
    {ctx : Ctx Sig} {slot : TimeMetaId}
    (h : honestFreshSlotAliased? inj t ctx = some slot) :
    ∃ t', eqJoined inj t t' ctx = true ∧ Constraint.frPremise t' slot ∈ ctx ∧
      ∃ R, Constraint.ruleAt R slot ∈ ctx ∧ isGenFreshRule R = false := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | frPremise t' slot' =>
      simp only at heq
      split at heq
      next hcond =>
        simp only [Option.some.injEq] at heq
        subst heq
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨hjoin, hany⟩ := hcond
        obtain ⟨c', hc', hc'eq⟩ := List.any_eq_true.mp hany
        cases c' with
        | ruleAt R slot'' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'eq
            obtain ⟨rfl, hgf⟩ := hc'eq
            exact ⟨t', hjoin, hc, R, hc', hgf⟩
        | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | conclusionAt _ _ =>
            simp at hc'eq
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ | conclusionAt _ _ => simp at heq

/-- The aliased guard really does witness an honest freshness use **of the query's own
value**: the equation chain transports it from the freshness pattern to the query. -/
theorem honestFreshUseAliased_of_slot {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    {ctx : Ctx Sig} {inj : Sig.FunSym → Bool}
    (hinj : HeadInjective registry.theory inj)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {t : Sig.GTermPattern} {slot : TimeMetaId}
    (h : honestFreshSlotAliased? inj t ctx = some slot) :
    HonestFreshUse dt (registry.theory.normTerm (t.eval tv)) := by
  obtain ⟨t', hjoin, hfr, R, hrule, hgf⟩ := honestFreshSlotAliased_mem h
  have huse := honestFreshUse_of_witnesses henv hfr hrule hgf
  rwa [eqJoined_normTerm hinj henv hjoin] at huse

/-- The single surviving case, under the alias-aware guard. -/
def honestFreshKUAliasedAlternatives (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match honestFreshSlotAliased? inj t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] }]

/-- The alias-aware refinement for an atomic `KU` query. -/
def honestFreshKUAliasedRefined (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hfs : registry.theory.FreshSafe) (inj : Sig.FunSym → Bool)
    (_hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedAlternatives inj t

/-- The certificate of `honestFreshKUAliasedRefined`. -/
theorem honestFreshKUAliasedRefined_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hfs : registry.theory.FreshSafe) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    (honestFreshKUAliasedRefined registry hstd hwf hfs inj hinj t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUAliasedAlternatives] at hcases
  cases hslot : honestFreshSlotAliased? inj t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      obtain ⟨state, hpre, hKU⟩ := henv _ hknow
      have huse := honestFreshUseAliased_of_slot hinj henv hslot
      have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKU
      have hKD := honestFresh_KU_source_KD hstd hwf htr hfu hpre huse hKU' hfs
      refine ⟨{ description := "honest fresh value learned via KD",
                ingredientFacts := [.KD t] }, by simp, ?_⟩
      apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
      intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [GFactPattern.evalT, registry.theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The alias-aware plug-in refinement.**  Matches any `KU` query; declines unless the
context pins the term — up to the closure of its term equations — to an honest freshness
consumption.  Opt-in: a protocol names this *instead of* `honestFreshKUSources`, never
both, since a source list holds at most one `KU` catch-all. -/
def honestFreshKUAliasedSources (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKUAliasedRefined registry hstd hwf hfs inj hinj t) }

/-- The certificate of `honestFreshKUAliasedSources`. -/
theorem honestFreshKUAliasedSources_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    (honestFreshKUAliasedSources registry hstd hwf inj hinj hfs).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKUAliasedRefined_sound registry hstd hwf hfs inj hinj _)

end TamaleanCore.AtomicSources
