import TamaleanCore.GroundLayer
import TamaleanCore.ModuloTheory
import TamaleanCore.Attacker

/-!
# Conservativity of the ground layer

`GroundLayer.lean` certifies a carrier for `E_B ∪ E_G`, where `E_G` holds equations whose
right-hand side is a public constant (`verify(sign(m, k), pk(k)) = true`).  Tamarin treats
such an equation as an equation only.  The attacker keeps its construction rules `c_verify`
and `c_true`, and gets no deconstruction rule (a ground public right-hand side yields none in
`IntruderRules.hs`).  So a model with and without the equation has the **same rules**, and only
its **theory** changes.

This module relates two registries set up that way (`GroundExtension regB regV`):

* the base `regB`, whose carrier normalizes with `B` (`B.rNorm`);
* the faithful `regV`, with the same rules and carrier `B.withGround G`.

There are two transfers, and they go in opposite directions.  Neither is an equivalence, and
none is claimed: `E_G` identifies terms that `E_B` keeps apart, so the two registries really
have different traces.

1. **All-traces lemmas, `regB ⟹ regV`** (`GroundExtension.holds`,
   `GroundExtension.moduloHolds`).  Every `regV` trace is simulated by a `regB` trace with the
   *same action labels* (`traces_V_to_B`).  A `regV` step `(r, σ)` becomes the `regB` step
   `(r, nV ∘ σ)`, where `nV` is the faithful normalizer.  The facts are equal because the rule's
   patterns avoid the ground-rule heads (`norm_b_eval_norm_g`).  The only rule that mentions a
   ground-rule head is the attacker's construction rule there (`kuApply verify`).  If its result
   collapses (the redex `verify(sign(m, k), pk(k))`), the step becomes the construction of the
   constant (`kuApply true`).  `KU` is persistent, so the state and label are the same.  The
   formula is then transferred on the common labels.

   **Covered shape** (`TraceFormula.forallAvoids`): a prefix of message quantifiers `∀ x.`
   (any sort), over a body with **no message quantifier**.  Timepoint quantifiers, all
   connectives including `¬` and `→`, action atoms and `=` are all allowed, and every
   pattern must avoid the ground-rule heads.  This is the shape `tamarinProperty` builds for
   `All x⃗ #i⃗. hyp ==> conseq` when the consequent binds only timepoints.  All six
   all-traces lemmas of `dh.spthy` have it.

2. **Exists-trace lemmas, `regB ⟹ regV`, for one witness** (`GroundExtension.sat_of_base`).
   Take a `regB` trace in which every fact and action it exposes avoids the ground-rule heads.
   This is a decidable check on a concrete trace (`GStep.exposedAvoid`).  That trace, with
   each step's theory switched to `regV.theory`, is a `regV` trace with the same labels
   (`traces_B_to_V`).  A **positive** formula it satisfies over `regB` holds over `regV` too.
   Positive means (`TraceFormula.positive`) `∃ x.`, `∃ #i.`, `∀ #i.`, `∧`, `∨`, action atoms,
   `=` and timepoint atoms, with no `¬`, `→` or `∀ x.`.  This is the shape of an
   `exists-trace` lemma such as `exec`.

Neither direction goes further.  A `regB` trace may apply `c_verify` to a redex.  That step
is labelled `KU(verify(sign(m, k), pk(k)))` in `regB` and `KU(true)` in `regV`, so the trace is
not a `regV` trace with the same labels.  Item 1 does not cover message quantifiers inside the
body either.  `evalT_body_iff` needs every value of the valuation to be `regV`-normal, and a
quantifier inside the body would put a `regB` normal form there.
-/

namespace TamaleanCore

open Normalization

variable {Sig : GProtocolSignature}

/-! ## Avoiding the ground-rule heads, lifted to rules, formulas and ground terms -/

/-- Every term pattern of the fact avoids `heads`. -/
def GFactPattern.avoids (heads : Sig.FunSym → Bool) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => patAvoids heads t
  | .ProtoFact _ args => patAvoidsList heads args

/-- Every term pattern of the action avoids `heads`. -/
def GActionPattern.avoids (heads : Sig.FunSym → Bool) : GActionPattern Sig → Bool
  | .K t | .KU t => patAvoids heads t
  | .ProtoAction _ args => patAvoidsList heads args

/-- The side condition's pattern avoids `heads`. -/
def GTermCondition.avoids (heads : Sig.FunSym → Bool) :
    GTermCondition Sig.toGTermSignature → Bool
  | .isFresh t | .isConst t => patAvoids heads t

/-- Every pattern of the rule (premises, actions, conclusions, side conditions) avoids
`heads`. -/
def GProtocolRule.avoids (heads : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Bool :=
  r.premises.all (·.avoids heads) && r.actions.all (·.avoids heads) &&
    r.conclusions.all (·.avoids heads) && r.sideConditions.all (·.avoids heads)

/-- A formula body: **no message quantifier**, and every pattern avoids `heads`. -/
def TraceFormula.bodyAvoids (heads : Sig.FunSym → Bool) : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.avoids heads
  | .mEq a b => patAvoids heads a && patAvoids heads b
  | .neg φ => φ.bodyAvoids heads
  | .and φ ψ => φ.bodyAvoids heads && ψ.bodyAvoids heads
  | .or φ ψ => φ.bodyAvoids heads && ψ.bodyAvoids heads
  | .imp φ ψ => φ.bodyAvoids heads && ψ.bodyAvoids heads
  | .allT _ φ => φ.bodyAvoids heads
  | .exT _ φ => φ.bodyAvoids heads
  | .allM _ _ _ | .exM _ _ _ => false

/-- **The all-traces shape the transfer covers**: a prefix of universal message quantifiers
over a `bodyAvoids` body. -/
def TraceFormula.forallAvoids (heads : Sig.FunSym → Bool) : TraceFormula Sig → Bool
  | .allM _ _ φ => φ.forallAvoids heads
  | .tt => true
  | .ff => true
  | .action A i => (TraceFormula.action A i).bodyAvoids heads
  | .tLt i j => (TraceFormula.tLt i j).bodyAvoids heads
  | .tEq i j => (TraceFormula.tEq i j).bodyAvoids heads
  | .mEq a b => (TraceFormula.mEq a b).bodyAvoids heads
  | .neg φ => (TraceFormula.neg φ).bodyAvoids heads
  | .and φ ψ => (TraceFormula.and φ ψ).bodyAvoids heads
  | .or φ ψ => (TraceFormula.or φ ψ).bodyAvoids heads
  | .imp φ ψ => (TraceFormula.imp φ ψ).bodyAvoids heads
  | .exM _ _ _ => false
  | .allT i φ => (TraceFormula.allT i φ).bodyAvoids heads
  | .exT i φ => (TraceFormula.exT i φ).bodyAvoids heads

/-- **The exists-trace shape the transfer covers**: no negation, no implication, no universal
message quantifier. -/
def TraceFormula.positive : TraceFormula Sig → Bool
  | .tt | .ff | .action _ _ | .tLt _ _ | .tEq _ _ | .mEq _ _ => true
  | .and φ ψ => φ.positive && ψ.positive
  | .or φ ψ => φ.positive && ψ.positive
  | .exM _ _ φ => φ.positive
  | .exT _ φ => φ.positive
  | .allT _ φ => φ.positive
  | .neg _ | .imp _ _ | .allM _ _ _ => false

mutual

/-- No application in the ground term is headed by one of `heads`. -/
def GTerm.avoidsHeads {TSig : GTermSignature} (heads : TSig.FunSym → Bool) :
    GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => !heads f && GTerm.avoidsHeadsList heads args

def GTerm.avoidsHeadsList {TSig : GTermSignature} (heads : TSig.FunSym → Bool) :
    List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => t.avoidsHeads heads && GTerm.avoidsHeadsList heads ts

end

theorem GTerm.avoidsHeadsList_iff {TSig : GTermSignature} {heads : TSig.FunSym → Bool} :
    ∀ {ts : List (GTerm TSig)},
      GTerm.avoidsHeadsList heads ts = true ↔ ∀ t ∈ ts, t.avoidsHeads heads = true
  | [] => by simp [GTerm.avoidsHeadsList]
  | t :: ts => by
      simp only [GTerm.avoidsHeadsList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => GTerm.avoidsHeadsList_iff

/-- A subterm of a term avoiding `heads` is not headed by one of them. -/
theorem GTerm.avoidsHeads_subterm {TSig : GTermSignature} {heads : TSig.FunSym → Bool}
    {v t : GTerm TSig} (hsub : v.IsSubterm t) (ht : t.avoidsHeads heads = true)
    {g : TSig.FunSym} {bs : List (GTerm TSig)} (hv : v = .func g bs) : heads g = false := by
  induction hsub with
  | refl =>
      subst hv
      simp only [GTerm.avoidsHeads, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at ht
      exact ht.1
  | func ha _ ih =>
      simp only [GTerm.avoidsHeads, Bool.and_eq_true] at ht
      exact ih (GTerm.avoidsHeadsList_iff.mp ht.2 _ ha)

/-- Every term of the fact avoids `heads`. -/
def GFact.avoidsHeads (heads : Sig.FunSym → Bool) : GFact Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.avoidsHeads heads
  | .ProtoFact _ args => GTerm.avoidsHeadsList heads args

/-- Every term of the action avoids `heads`. -/
def GAction.avoidsHeads (heads : Sig.FunSym → Bool) : GAction Sig → Bool
  | .K t | .KU t => t.avoidsHeads heads
  | .ProtoAction _ args => GTerm.avoidsHeadsList heads args

/-- **The witness check.**  Every fact and action the step exposes avoids `heads`.  It is
decidable, and `decide` runs it on a concrete trace. -/
def GStep.exposedAvoid (heads : Sig.FunSym → Bool) (rb : GStep Sig) : Bool :=
  (rb.lawfulRule.rule.premises.all fun F => (F.evalT rb.theory rb.valuation).avoidsHeads heads) &&
  (rb.lawfulRule.rule.actions.all fun A => (A.evalT rb.theory rb.valuation).avoidsHeads heads) &&
  (rb.lawfulRule.rule.conclusions.all fun F =>
    (F.evalT rb.theory rb.valuation).avoidsHeads heads)

/-! ## The rules a ground extension admits -/

namespace GroundRules

variable (G : GroundRules Sig.toGTermSignature)

/-- A rule is admissible if it avoids the ground-rule heads, or if it is the attacker's
construction rule at a ground-rule head (Tamarin's `c_verify`). -/
def ruleAdmissible (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.avoids G.hasRule ||
    G.rules.any fun r => decide (lr.rule = AttackerRules.kuApplyRule Sig r.head)

/-- Every ground right-hand side is a nullary application `c()` of a symbol of arity `0`.
Its construction rule (Tamarin's `c_true`) is among `rules`. -/
def rhsConstructible (rules : List (GLawfulProtocolRule Sig)) : Bool :=
  G.rules.all fun r =>
    match r.rhs with
    | .func c [] => decide (Sig.funArity c = 0) &&
        rules.any fun lr => decide (lr.rule = AttackerRules.kuApplyRule Sig c)
    | _ => false

theorem ruleAdmissible_cases {lr : GLawfulProtocolRule Sig} (h : G.ruleAdmissible lr = true) :
    lr.rule.avoids G.hasRule = true ∨
      ∃ r ∈ G.rules, lr.rule = AttackerRules.kuApplyRule Sig r.head := by
  unfold ruleAdmissible at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact .inl h
  · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h
    exact .inr ⟨r, hr, of_decide_eq_true he⟩

theorem rhsConstructible_mem {rules : List (GLawfulProtocolRule Sig)}
    (h : G.rhsConstructible rules = true) {r : GRewriteRule Sig.toGTermSignature}
    (hr : r ∈ G.rules) :
    ∃ c, r.rhs = .func c [] ∧ Sig.funArity c = 0 ∧
      ∃ lr ∈ rules, lr.rule = AttackerRules.kuApplyRule Sig c := by
  have h1 := List.all_eq_true.mp h r hr
  revert h1
  generalize r.rhs = p
  intro h1
  match p, h1 with
  | .func c [], h1 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
      exact ⟨c, rfl, h1.1, h1.2⟩

end GroundRules

/-! ## The setup -/

/-- **A ground extension.**  `regV` has the rules of `regB`.  Its carrier is `regB`'s base
theory `base` together with the ground equations `ground`.  Every rule is admissible, and the
construction rule of every ground right-hand side is registered.  The last two fields are
decidable checks on the rule list. -/
structure GroundExtension (regB regV : GRuleRegistry Sig) where
  base : RTheory Sig.toGTermSignature
  ground : GroundRules Sig.toGTermSignature
  alien : base.AlienSubterm
  disjoint : ground.DisjointFrom base
  rules_eq : regV.rules = regB.rules
  normB : regB.theory.normTerm = base.rNorm
  normV : regV.theory.normTerm = (RTheory.withGround base ground alien disjoint).rNorm
  admissible : regB.rules.all ground.ruleAdmissible = true
  rhs_constructible : ground.rhsConstructible regB.rules = true

namespace GroundExtension

variable {regB regV : GRuleRegistry Sig} (X : GroundExtension regB regV)

/-- The faithful normalizer. -/
abbrev nV : Sig.GTerm → Sig.GTerm := norm (groundTop X.base X.ground)

theorem normV_eq : regV.theory.normTerm = X.nV := X.normV

theorem normB_eq : regB.theory.normTerm = norm X.base.top := X.normB

theorem nV_nB (t : Sig.GTerm) : X.nV (norm X.base.top t) = X.nV t :=
  norm_g_norm_b X.base X.ground X.alien X.disjoint t

theorem nB_nV (t : Sig.GTerm) : norm X.base.top (X.nV t) = X.nV t :=
  norm_b_norm_g X.base X.ground X.alien X.disjoint t

theorem nV_idem (t : Sig.GTerm) : X.nV (X.nV t) = X.nV t :=
  groundTop_idem X.base X.ground X.alien X.disjoint t

/-- The pattern-level key lemma, in the registries' own normalizers. -/
theorem key {p : Sig.GTermPattern} (hp : patAvoids X.ground.hasRule p = true)
    (σ : Sig.TermValuation) :
    regB.theory.normTerm (p.eval fun x => regV.theory.normTerm (σ x)) =
      regV.theory.normTerm (p.eval σ) := by
  rw [X.normB_eq, X.normV_eq]
  exact norm_b_eval_norm_g X.base X.ground X.alien X.disjoint hp σ

theorem key_list {ps : List Sig.GTermPattern} (hps : patAvoidsList X.ground.hasRule ps = true)
    (σ : Sig.TermValuation) :
    ps.map (fun p => regB.theory.normTerm (p.eval fun x => regV.theory.normTerm (σ x))) =
      ps.map (fun p => regV.theory.normTerm (p.eval σ)) :=
  List.map_congr_left fun p hp => X.key (patAvoidsList_iff.mp hps p hp) σ

/-- A `regB`-normal term that avoids the ground-rule heads is `regV`-normal. -/
theorem nV_fix {t : Sig.GTerm} (ht : regB.theory.normTerm t = t)
    (hav : t.avoidsHeads X.ground.hasRule = true) : regV.theory.normTerm t = t := by
  rw [X.normB_eq] at ht
  rw [X.normV_eq]
  have hB : Canon X.base.top t := (isNormalized_iff_canon X.alien.topCanon t).mp ht
  have hV : Canon (groundTop X.base X.ground) t :=
    canon_b_to_g X.base X.ground hB fun v hv hh => by
      cases v with
      | fresh _ => trivial
      | const _ => trivial
      | func g bs =>
          have := GTerm.avoidsHeads_subterm hv hav rfl
          rw [hh g bs rfl] at this
          cases this
  exact canon_norm_eq hV

/-! ### Facts, actions and side conditions, one rule instance at a time -/

theorem fact_eq {F : GFactPattern Sig} (hF : F.avoids X.ground.hasRule = true)
    (σ : Sig.TermValuation) :
    F.evalT regB.theory (fun x => regV.theory.normTerm (σ x)) = F.evalT regV.theory σ := by
  unfold GFactPattern.evalT
  rw [regB.theory.normFact_eq, regV.theory.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.avoids] at hF
      simp only [GFactPattern.eval, GFact.mapTerms, X.key hF σ]
  | ProtoFact s args =>
      simp only [GFactPattern.avoids] at hF
      simp only [GFactPattern.eval, GFact.mapTerms, List.map_map, Function.comp_def]
      rw [X.key_list hF σ]

theorem action_eq {A : GActionPattern Sig} (hA : A.avoids X.ground.hasRule = true)
    (σ : Sig.TermValuation) :
    A.evalT regB.theory (fun x => regV.theory.normTerm (σ x)) = A.evalT regV.theory σ := by
  unfold GActionPattern.evalT
  rw [regB.theory.normAction_eq, regV.theory.normAction_eq]
  cases A with
  | K p | KU p =>
      simp only [GActionPattern.avoids] at hA
      simp only [GActionPattern.eval, GAction.mapTerms, X.key hA σ]
  | ProtoAction s args =>
      simp only [GActionPattern.avoids] at hA
      simp only [GActionPattern.eval, GAction.mapTerms, List.map_map, Function.comp_def]
      rw [X.key_list hA σ]

theorem cond_iff {c : GTermCondition Sig.toGTermSignature}
    (hc : c.avoids X.ground.hasRule = true) (σ : Sig.TermValuation) :
    c.evalT regB.theory (fun x => regV.theory.normTerm (σ x)) ↔ c.evalT regV.theory σ := by
  cases c with
  | isFresh p =>
      simp only [GTermCondition.avoids] at hc
      simp only [GTermCondition.evalT, X.key hc σ]
  | isConst p =>
      simp only [GTermCondition.avoids] at hc
      simp only [GTermCondition.evalT, X.key hc σ]

/-! ## All-traces: every `regV` trace is simulated by a `regB` trace with the same labels -/

omit X in
/-- A multiset of persistent facts has no linear part. -/
theorem filterLinear_eq_zero {P : Multiset (GFact Sig)}
    (h : ∀ f ∈ P, f.isPersistent = true) : filterLinear P = 0 := by
  unfold filterLinear
  rw [Multiset.filter_eq_nil]
  intro f hf
  simp [h f hf]

/-- One `regV` step at a rule avoiding the ground-rule heads, as a `regB` step. -/
theorem transition_avoids {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition regV s ra s') (hav : ra.lawfulRule.rule.avoids X.ground.hasRule = true) :
    ∃ rb : GStep Sig, GTransition regB s rb s' ∧ rb.label = ra.label ∧
      rb.conclusion = ra.conclusion := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    simp only [GProtocolRule.avoids, Bool.and_eq_true, List.all_eq_true] at hav
    obtain ⟨⟨⟨hprem, hact⟩, hconc⟩, hsc⟩ := hav
    let rb : GStep Sig :=
      { lawfulRule := ra.lawfulRule
        valuation := fun x => regV.theory.normTerm (ra.valuation x)
        theory := regB.theory }
    have hP : rb.premise = ra.premise := by
      simp only [rb, GStep.premise, htheory]
      congr 1
      exact List.map_congr_left fun F hF => X.fact_eq (hprem F hF) ra.valuation
    have hL : rb.label = ra.label := by
      simp only [rb, GStep.label, htheory]
      congr 1
      exact List.map_congr_left fun A hA => X.action_eq (hact A hA) ra.valuation
    have hC : rb.conclusion = ra.conclusion := by
      simp only [rb, GStep.conclusion, htheory]
      congr 1
      exact List.map_congr_left fun F hF => X.fact_eq (hconc F hF) ra.valuation
    have hS : rb.sideConditionsHold := by
      intro c hc
      have := hside c hc
      rw [htheory] at this
      exact (X.cond_iff (hsc c hc) ra.valuation).mpr this
    refine ⟨rb, GTransition.mk' rb frame (X.rules_eq ▸ hmem) rfl hS (hP ▸ hpers)
      (by rw [hP]) (by rw [hC]), hL, hC⟩

/-- The construction rule at a ground-rule head, as a `regB` step.  Either the construction
is stuck (then it is the same construction in `regB`), or it collapses to the ground
right-hand side `c()` (then it is the construction of `c` in `regB`). -/
theorem transition_kuApply {s s' : GState Sig} {ra : GStep Sig}
    (h : GTransition regV s ra s') {r : GRewriteRule Sig.toGTermSignature}
    (hr : r ∈ X.ground.rules) (hrule : ra.lawfulRule.rule = AttackerRules.kuApplyRule Sig r.head) :
    ∃ rb : GStep Sig, GTransition regB s rb s' ∧ rb.label = ra.label ∧
      rb.conclusion = ra.conclusion := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    set f := r.head with hf
    set n := Sig.funArity f with hn
    set σ := ra.valuation with hσ
    -- the construction's arguments, normalized
    set cs : List Sig.GTerm := (List.range n).map fun i => X.nV (σ ⟨i⟩) with hcs
    have hcsV : ∀ c ∈ cs, Canon (groundTop X.base X.ground) c := by
      intro c hc
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
      exact canon_norm (groundTop_topCanon X.base X.ground X.alien X.disjoint) _
    have hcsB : ∀ c ∈ cs, Canon X.base.top c := fun c hc =>
      canon_g_to_b X.base X.ground X.disjoint (hcsV c hc)
    -- the step, computed
    have hprem : ra.premise =
        ↑((List.range n).map fun i => (GFact.KU (X.nV (σ ⟨i⟩)) : GFact Sig)) := by
      simp only [GStep.premise, hrule, htheory, AttackerRules.kuApplyRule, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, GFactPattern.evalT, regV.theory.normFact_eq,
        GFactPattern.eval, GTermPattern.eval, GFact.mapTerms, X.normV_eq, ← hσ]
    have hterm : regV.theory.normTerm
        (.func f (((List.range n).map fun i => (GTermPattern.metaVar ⟨i⟩ : Sig.GTermPattern)).map
          (·.eval σ))) = groundTop X.base X.ground f cs := by
      rw [X.normV_eq]
      show norm (groundTop X.base X.ground) _ = _
      rw [norm_func, List.map_map, List.map_map]
      rfl
    have hlabel : ra.label = ↑[(GAction.KU (groundTop X.base X.ground f cs) : GAction Sig)] := by
      simp only [GStep.label, hrule, htheory, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, GActionPattern.evalT, regV.theory.normAction_eq, GActionPattern.eval,
        GAction.mapTerms, GTermPattern.eval_func, ← hσ, ← hn]
      rw [hterm]
    have hconcl : ra.conclusion =
        ↑[(GFact.KU (groundTop X.base X.ground f cs) : GFact Sig)] := by
      simp only [GStep.conclusion, hrule, htheory, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, GFactPattern.evalT, regV.theory.normFact_eq, GFactPattern.eval,
        GFact.mapTerms, GTermPattern.eval_func, ← hσ, ← hn]
      rw [hterm]
    have hlin : filterLinear ra.premise = 0 := by
      apply filterLinear_eq_zero
      intro F hF
      rw [hprem, Multiset.mem_coe, List.mem_map] at hF
      obtain ⟨i, -, rfl⟩ := hF
      rfl
    have hmemB : ra.lawfulRule ∈ regB.rules := X.rules_eq ▸ hmem
    cases hm : dmatchList r.args cs [] with
    | none =>
        -- stuck: the same construction, at the normalized valuation
        let rb : GStep Sig :=
          { lawfulRule := ra.lawfulRule
            valuation := fun x => X.nV (σ x)
            theory := regB.theory }
        have hB : groundTop X.base X.ground f cs = X.base.top f cs :=
          groundTop_of_nomatch X.base X.ground (X.ground.ruleFor_of_mem hr) hm
        have hmapB : cs.map (norm X.base.top) = cs := map_norm_of_canon X.base hcsB
        have hP : rb.premise = ra.premise := by
          rw [hprem]
          simp only [rb, GStep.premise, hrule, AttackerRules.kuApplyRule, List.map_map]
          congr 1
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, GFactPattern.evalT, regB.theory.normFact_eq,
            GFactPattern.eval, GTermPattern.eval, GFact.mapTerms, X.normB_eq, X.nB_nV]
        have hbterm : regB.theory.normTerm
            (.func f (((List.range n).map fun i =>
              (GTermPattern.metaVar ⟨i⟩ : Sig.GTermPattern)).map (·.eval fun x => X.nV (σ x)))) =
            groundTop X.base X.ground f cs := by
          rw [X.normB_eq, norm_func, hB]
          congr 1
          rw [hcs]
          simp only [List.map_map]
          refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, GTermPattern.eval]
          exact X.nB_nV _
        have hL : rb.label = ra.label := by
          rw [hlabel]
          simp only [rb, GStep.label, hrule, AttackerRules.kuApplyRule, List.map_cons,
            List.map_nil, GActionPattern.evalT, regB.theory.normAction_eq, GActionPattern.eval,
            GAction.mapTerms, GTermPattern.eval_func, ← hn]
          rw [hbterm]
        have hC : rb.conclusion = ra.conclusion := by
          rw [hconcl]
          simp only [rb, GStep.conclusion, hrule, AttackerRules.kuApplyRule, List.map_cons,
            List.map_nil, GFactPattern.evalT, regB.theory.normFact_eq, GFactPattern.eval,
            GFact.mapTerms, GTermPattern.eval_func, ← hn]
          rw [hbterm]
        have hS : rb.sideConditionsHold := by
          intro c hc
          simp [rb, hrule, AttackerRules.kuApplyRule] at hc
        exact ⟨rb, GTransition.mk' rb frame hmemB rfl hS (hP ▸ hpers)
          (by rw [hP]) (by rw [hC]), hL, hC⟩
    | some τ =>
        -- collapsed: the construction of the ground right-hand side `c()`
        obtain ⟨c, hrhs, harity, lr, hlr, hlrule⟩ :=
          X.ground.rhsConstructible_mem X.rhs_constructible hr
        have hopc : X.base.isOpaque c = true := by
          have hcons := X.disjoint.rhs_constructor r hr
          rw [hrhs] at hcons
          simp only [patConstructor, patConstructorList, Bool.and_true, Bool.and_eq_true] at hcons
          exact hcons.1
        have hV : groundTop X.base X.ground f cs = .func c [] := by
          rw [groundTop_of_match X.base X.ground (X.ground.ruleFor_of_mem hr) hm, hrhs]
          rfl
        have hcB : regB.theory.normTerm (.func c []) = .func c [] := by
          rw [X.normB_eq, norm_func]
          exact X.base.top_eq_of_opaque hopc fun a ha => by cases ha
        let rb : GStep Sig :=
          { lawfulRule := lr
            valuation := σ
            theory := regB.theory }
        have hP : rb.premise = 0 := by
          simp [rb, GStep.premise, hlrule, AttackerRules.kuApplyRule, harity]
        have hL : rb.label = ra.label := by
          rw [hlabel, hV]
          simp only [rb, GStep.label, hlrule, AttackerRules.kuApplyRule, harity, List.range_zero,
            List.map_nil, List.map_cons, GActionPattern.evalT, regB.theory.normAction_eq,
            GActionPattern.eval, GAction.mapTerms, GTermPattern.eval_func, hcB]
        have hC : rb.conclusion = ra.conclusion := by
          rw [hconcl, hV]
          simp only [rb, GStep.conclusion, hlrule, AttackerRules.kuApplyRule, harity,
            List.range_zero, List.map_nil, List.map_cons, GFactPattern.evalT,
            regB.theory.normFact_eq, GFactPattern.eval, GFact.mapTerms, GTermPattern.eval_func,
            hcB]
        have hS : rb.sideConditionsHold := by
          intro c hc
          simp [rb, hlrule, AttackerRules.kuApplyRule] at hc
        refine ⟨rb, GTransition.mk' rb frame hlr rfl hS ?_ ?_ ?_, hL, hC⟩
        · rw [hP]; simp [filterPersistent]
        · rw [hlin, hP]; rfl
        · rw [hC]

include X in
/-- **One step of the simulation.** -/
theorem transition_V_to_B {s s' : GState Sig} {ra : GStep Sig} (h : GTransition regV s ra s') :
    ∃ rb : GStep Sig, GTransition regB s rb s' ∧ rb.label = ra.label ∧
      rb.conclusion = ra.conclusion := by
  have hmem : ra.lawfulRule ∈ regB.rules := by
    cases h with
    | mk _ _ hmem _ _ _ => exact X.rules_eq ▸ hmem
  rcases X.ground.ruleAdmissible_cases (List.all_eq_true.mp X.admissible _ hmem) with
    hav | ⟨r, hr, hrule⟩
  · exact X.transition_avoids h hav
  · exact X.transition_kuApply h hr hrule

include X in
/-- **The simulation**: every run of `regV` is a run of `regB` with the same action labels
and the same conclusions (and the same states). -/
theorem steps_V_to_B {s s' : GState Sig} {dt' : GDetailedTrace Sig}
    (h : GSteps regV s dt' s') :
    ∃ dt : GDetailedTrace Sig, GSteps regB s dt s' ∧ dt.toTrace = dt'.toTrace ∧
      dt.map GStep.conclusion = dt'.map GStep.conclusion := by
  induction h with
  | refl => exact ⟨[], .refl _, rfl, rfl⟩
  | ext _ hlast ih =>
      obtain ⟨dt, hdt, hlab, hcon⟩ := ih
      obtain ⟨rb, hrb, hl, hc⟩ := X.transition_V_to_B hlast
      refine ⟨dt ++ [rb], .ext hdt hrb, ?_, ?_⟩
      · simp only [GDetailedTrace.toTrace, List.map_append, List.map_cons, List.map_nil]
          at hlab ⊢
        rw [hlab, hl]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [hcon, hc]

include X in
theorem traces_V_to_B {dt' : GDetailedTrace Sig} (h : regV.DetailedTraces dt') :
    ∃ dt : GDetailedTrace Sig, regB.DetailedTraces dt ∧ dt.toTrace = dt'.toTrace ∧
      dt.map GStep.conclusion = dt'.map GStep.conclusion := by
  obtain ⟨s', hs⟩ := h
  obtain ⟨dt, hdt, hlab, hcon⟩ := X.steps_V_to_B hs
  exact ⟨dt, ⟨s', hdt⟩, hlab, hcon⟩

/-! ### Labels decide action atoms, conclusions decide freshness -/

omit X in
theorem actionAtIdx_iff_of_toTrace {dt dt' : GDetailedTrace Sig}
    (h : dt.toTrace = dt'.toTrace) (a : GAction Sig) (i : Nat) :
    dt.actionAtIdx a i ↔ dt'.actionAtIdx a i := by
  have hlen : dt.length = dt'.length := by
    have := congrArg List.length h
    simpa [GDetailedTrace.toTrace] using this
  have hget : ∀ (i : Nat) (h1 : i < dt.length) (h2 : i < dt'.length),
      dt[i].label = dt'[i].label := by
    intro i h1 h2
    have := congrArg (fun l => l[i]?) h
    simpa [GDetailedTrace.toTrace, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2] using this
  constructor
  · rintro ⟨hi, hmem⟩
    exact ⟨hlen ▸ hi, (hget i hi (hlen ▸ hi)) ▸ hmem⟩
  · rintro ⟨hi, hmem⟩
    exact ⟨hlen ▸ hi, (hget i (hlen ▸ hi) hi).symm ▸ hmem⟩

/-! ### The formula, on the common labels -/

/-- On a body without message quantifiers, at a `regV`-normal valuation, the two readings
agree. -/
theorem evalT_body_iff {dt dt' : GDetailedTrace Sig} (hlab : dt.toTrace = dt'.toTrace) :
    ∀ (φ : TraceFormula Sig), φ.bodyAvoids X.ground.hasRule = true →
      ∀ (tv : Sig.TermValuation) (iv : TimeValuation),
        (∀ x, regV.theory.normTerm (tv x) = tv x) →
        (φ.evalT regB.theory dt tv iv ↔ φ.evalT regV.theory dt' tv iv) := by
  intro φ
  induction φ with
  | tt | ff | tLt _ _ | tEq _ _ => intros; exact Iff.rfl
  | action A i =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids] at hφ
      have hval : (fun x => regV.theory.normTerm (tv x)) = tv := funext htv
      have := X.action_eq hφ tv
      rw [hval] at this
      simp only [TraceFormula.evalT, this]
      exact actionAtIdx_iff_of_toTrace hlab _ _
  | mEq a b =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids, Bool.and_eq_true] at hφ
      have hval : (fun x => regV.theory.normTerm (tv x)) = tv := funext htv
      have ha := X.key hφ.1 tv
      have hb := X.key hφ.2 tv
      rw [hval] at ha hb
      simp only [TraceFormula.evalT, GTheory.TermEq, ha, hb]
  | neg φ ih =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids] at hφ
      simp only [TraceFormula.evalT]
      exact not_congr (ih hφ tv iv htv)
  | and φ ψ ihφ ihψ =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids, Bool.and_eq_true] at hφ
      simp only [TraceFormula.evalT]
      exact and_congr (ihφ hφ.1 tv iv htv) (ihψ hφ.2 tv iv htv)
  | or φ ψ ihφ ihψ =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids, Bool.and_eq_true] at hφ
      simp only [TraceFormula.evalT]
      exact or_congr (ihφ hφ.1 tv iv htv) (ihψ hφ.2 tv iv htv)
  | imp φ ψ ihφ ihψ =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids, Bool.and_eq_true] at hφ
      simp only [TraceFormula.evalT]
      exact imp_congr (ihφ hφ.1 tv iv htv) (ihψ hφ.2 tv iv htv)
  | allM _ _ _ _ => intro hφ; simp [TraceFormula.bodyAvoids] at hφ
  | exM _ _ _ _ => intro hφ; simp [TraceFormula.bodyAvoids] at hφ
  | allT i φ ih =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids] at hφ
      simp only [TraceFormula.evalT]
      exact forall_congr' fun k => ih hφ tv (iv.set i k) htv
  | exT i φ ih =>
      intro hφ tv iv htv
      simp only [TraceFormula.bodyAvoids] at hφ
      simp only [TraceFormula.evalT]
      exact exists_congr fun k => ih hφ tv (iv.set i k) htv

set_option linter.unnecessarySimpa false in
/-- Through the universal message prefix: a `regV` witness is instantiated in `regB` at its
normal form. -/
theorem evalT_forall_imp {dt dt' : GDetailedTrace Sig} (hlab : dt.toTrace = dt'.toTrace) :
    ∀ (φ : TraceFormula Sig), φ.forallAvoids X.ground.hasRule = true →
      ∀ (tv : Sig.TermValuation) (iv : TimeValuation),
        (∀ x, regV.theory.normTerm (tv x) = tv x) →
        φ.evalT regB.theory dt tv iv → φ.evalT regV.theory dt' tv iv := by
  intro φ
  induction φ with
  | allM s x ψ ih =>
      intro hφ tv iv htv h t hs
      simp only [TraceFormula.forallAvoids] at hφ
      have hBV : regB.theory.normTerm (regV.theory.normTerm t) = regV.theory.normTerm t := by
        rw [X.normB_eq, X.normV_eq]; exact X.nB_nV t
      have h' := h (regV.theory.normTerm t) (by rw [hBV]; exact hs)
      rw [hBV] at h'
      refine ih hφ _ iv ?_ h'
      intro y
      simp only [TermValuation.set]
      split
      · exact regV.theory.normTerm_idempotent t
      · exact htv y
  | exM _ _ _ _ => intro hφ; simp [TraceFormula.forallAvoids] at hφ
  | tt | ff | tLt _ _ | tEq _ _ | action _ _ | mEq _ _ | neg _ _ | and _ _ _ _ | or _ _ _ _
  | imp _ _ _ _ | allT _ _ _ | exT _ _ _ =>
      intro hφ tv iv htv
      exact (X.evalT_body_iff hlab _
        (by simpa [TraceFormula.forallAvoids, TraceFormula.bodyAvoids] using hφ) tv iv htv).mp

/-- **All-traces lemmas transfer from the base to the faithful registry**, for every formula
of the covered shape (`TraceFormula.forallAvoids`): a universal message prefix over a body
without message quantifiers whose patterns avoid the ground-rule heads. -/
theorem holds {φ : TraceFormula Sig} (hφ : φ.forallAvoids X.ground.hasRule = true)
    (h : φ.Holds regB) : φ.Holds regV := by
  intro dt' htr' hfu'
  obtain ⟨dt, htr, hlab, hcon⟩ := X.traces_V_to_B htr'
  exact X.evalT_forall_imp hlab φ hφ _ _ (fun x => by
      show regV.theory.normTerm (.const "") = .const ""
      rw [X.normV_eq]; rfl)
    (h dt htr (GDetailedTrace.freshUnique_of_conclusions hcon hfu'))

/-- …and so do the statements **modulo the equations** (`tamarinProperty`), through the two
registries' faithfulness certificates. -/
theorem moduloHolds [ModuloTheory regB] [ModuloTheory regV] {φ : TraceFormula Sig}
    (hφ : φ.forallAvoids X.ground.hasRule = true) (h : ModuloTheory.Holds regB φ) :
    ModuloTheory.Holds regV φ :=
  ModuloTheory.holds_of_checker regV (X.holds hφ ((ModuloTheory.holds_iff regB φ).mp h))

/-! ## Exists-trace: a witness avoiding the ground-rule heads is a witness of `regV` -/

/-- The step, evaluated in `regV`'s theory instead. -/
def retheory (rb : GStep Sig) : GStep Sig :=
  { rb with theory := regV.theory }

/-- `regV`'s normalizer does nothing to a `regB`-normal fact that avoids the ground-rule
heads. -/
theorem fact_fix {F : GFactPattern Sig} {ρ : Sig.TermValuation}
    (hav : (F.evalT regB.theory ρ).avoidsHeads X.ground.hasRule = true) :
    F.evalT regV.theory ρ = F.evalT regB.theory ρ := by
  have hVB : ∀ t, regV.theory.normTerm (regB.theory.normTerm t) = regV.theory.normTerm t := by
    intro t; rw [X.normV_eq, X.normB_eq]; exact X.nV_nB t
  have hfix : ∀ t, (regB.theory.normTerm t).avoidsHeads X.ground.hasRule = true →
      regV.theory.normTerm t = regB.theory.normTerm t := fun t ht => by
    rw [← hVB t]; exact X.nV_fix (regB.theory.normTerm_idempotent t) ht
  unfold GFactPattern.evalT at hav ⊢
  rw [regB.theory.normFact_eq] at hav ⊢
  rw [regV.theory.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.eval, GFact.mapTerms, GFact.avoidsHeads] at hav ⊢
      rw [hfix _ hav]
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, GFact.avoidsHeads, List.map_map] at hav ⊢
      congr 1
      refine List.map_congr_left fun p hp => ?_
      exact hfix _ (GTerm.avoidsHeadsList_iff.mp hav _ (List.mem_map_of_mem hp))

theorem action_fix {A : GActionPattern Sig} {ρ : Sig.TermValuation}
    (hav : (A.evalT regB.theory ρ).avoidsHeads X.ground.hasRule = true) :
    A.evalT regV.theory ρ = A.evalT regB.theory ρ := by
  have hVB : ∀ t, regV.theory.normTerm (regB.theory.normTerm t) = regV.theory.normTerm t := by
    intro t; rw [X.normV_eq, X.normB_eq]; exact X.nV_nB t
  have hfix : ∀ t, (regB.theory.normTerm t).avoidsHeads X.ground.hasRule = true →
      regV.theory.normTerm t = regB.theory.normTerm t := fun t ht => by
    rw [← hVB t]; exact X.nV_fix (regB.theory.normTerm_idempotent t) ht
  unfold GActionPattern.evalT at hav ⊢
  rw [regB.theory.normAction_eq] at hav ⊢
  rw [regV.theory.normAction_eq]
  cases A with
  | K p | KU p =>
      simp only [GActionPattern.eval, GAction.mapTerms, GAction.avoidsHeads] at hav ⊢
      rw [hfix _ hav]
  | ProtoAction s args =>
      simp only [GActionPattern.eval, GAction.mapTerms, GAction.avoidsHeads,
        List.map_map] at hav ⊢
      congr 1
      refine List.map_congr_left fun p hp => ?_
      exact hfix _ (GTerm.avoidsHeadsList_iff.mp hav _ (List.mem_map_of_mem hp))

include X in
/-- A `regB` side condition implies the `regV` one: the faithful normalizer only identifies
more, and it fixes atoms. -/
theorem cond_B_to_V {c : GTermCondition Sig.toGTermSignature} {ρ : Sig.TermValuation}
    (h : c.evalT regB.theory ρ) : c.evalT regV.theory ρ := by
  have hVB : ∀ t, regV.theory.normTerm (regB.theory.normTerm t) = regV.theory.normTerm t := by
    intro t; rw [X.normV_eq, X.normB_eq]; exact X.nV_nB t
  cases c with
  | isFresh p =>
      simp only [GTermCondition.evalT] at h ⊢
      rw [← hVB]
      revert h
      generalize regB.theory.normTerm (p.eval ρ) = u
      intro h
      cases u with
      | fresh n => rw [X.normV_eq]; exact trivial
      | const _ => exact absurd h id
      | func _ _ => exact absurd h id
  | isConst p =>
      simp only [GTermCondition.evalT] at h ⊢
      rw [← hVB]
      revert h
      generalize regB.theory.normTerm (p.eval ρ) = u
      intro h
      cases u with
      | const s => rw [X.normV_eq]; exact trivial
      | fresh _ => exact absurd h id
      | func _ _ => exact absurd h id

/-- One `regB` step whose exposed facts avoid the ground-rule heads is the same step of
`regV`. -/
theorem transition_B_to_V {s s' : GState Sig} {rb : GStep Sig} (h : GTransition regB s rb s')
    (hav : rb.exposedAvoid X.ground.hasRule = true) :
    GTransition regV s (retheory (regV := regV) rb) s' := by
  cases h with
  | mk rb frame hmem htheory hside hpers =>
    simp only [GStep.exposedAvoid, Bool.and_eq_true, List.all_eq_true, htheory] at hav
    obtain ⟨⟨hprem, hact⟩, hconc⟩ := hav
    have hP : (retheory (regV := regV) rb).premise = rb.premise := by
      simp only [retheory, GStep.premise, htheory]
      congr 1
      exact List.map_congr_left fun F hF => X.fact_fix (hprem F hF)
    have hC : (retheory (regV := regV) rb).conclusion = rb.conclusion := by
      simp only [retheory, GStep.conclusion, htheory]
      congr 1
      exact List.map_congr_left fun F hF => X.fact_fix (hconc F hF)
    have hS : (retheory (regV := regV) rb).sideConditionsHold := by
      intro c hc
      have := hside c hc
      rw [htheory] at this
      exact X.cond_B_to_V this
    exact GTransition.mk' _ frame (X.rules_eq ▸ hmem) rfl hS (hP ▸ hpers)
      (by rw [hP]) (by rw [hC])

theorem retheory_conclusion_eq {rb : GStep Sig} (htheory : rb.theory = regB.theory)
    (hav : rb.exposedAvoid X.ground.hasRule = true) :
    (retheory (regV := regV) rb).conclusion = rb.conclusion := by
  simp only [GStep.exposedAvoid, Bool.and_eq_true, List.all_eq_true, htheory] at hav
  simp only [retheory, GStep.conclusion, htheory]
  congr 1
  exact List.map_congr_left fun F hF => X.fact_fix (hav.2 F hF)

theorem retheory_label_eq {rb : GStep Sig} (htheory : rb.theory = regB.theory)
    (hav : rb.exposedAvoid X.ground.hasRule = true) :
    (retheory (regV := regV) rb).label = rb.label := by
  simp only [GStep.exposedAvoid, Bool.and_eq_true, List.all_eq_true, htheory] at hav
  simp only [retheory, GStep.label, htheory]
  congr 1
  exact List.map_congr_left fun A hA => X.action_fix (hav.1.2 A hA)

theorem steps_B_to_V {s s' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps regB s dt s') (hav : ∀ rb ∈ dt, rb.exposedAvoid X.ground.hasRule = true) :
    GSteps regV s (dt.map (retheory (regV := regV))) s' := by
  induction h with
  | refl => exact .refl _
  | ext _ hlast ih =>
      rw [List.map_append, List.map_cons, List.map_nil]
      exact .ext (ih fun rb hrb => hav rb (List.mem_append_left _ hrb))
        (X.transition_B_to_V hlast (hav _ (List.mem_append_right _ (List.mem_singleton_self _))))

/-- **The witness transfer**: a `regB` trace whose exposed facts avoid the ground-rule heads
is, with its steps evaluated in `regV`'s theory, a `regV` trace with the same labels. -/
theorem traces_B_to_V {dt : GDetailedTrace Sig} (h : regB.DetailedTraces dt)
    (hav : ∀ rb ∈ dt, rb.exposedAvoid X.ground.hasRule = true) :
    regV.DetailedTraces (dt.map (retheory (regV := regV))) ∧
      GDetailedTrace.toTrace (dt.map (retheory (regV := regV))) = dt.toTrace := by
  obtain ⟨s', hs⟩ := h
  refine ⟨⟨s', X.steps_B_to_V hs hav⟩, ?_⟩
  simp only [GDetailedTrace.toTrace, List.map_map]
  exact List.map_congr_left fun rb hrb =>
    X.retheory_label_eq (hs.step_theory rb hrb) (hav rb hrb)

/-- Every label of such a trace is `regV`-normal. -/
theorem label_normal {dt : GDetailedTrace Sig} (h : regB.DetailedTraces dt)
    (hav : ∀ rb ∈ dt, rb.exposedAvoid X.ground.hasRule = true) :
    ∀ rb ∈ dt, ∀ a ∈ rb.label, regV.theory.normAction a = a := by
  obtain ⟨s', hs⟩ := h
  intro rb hrb a ha
  have htheory := hs.step_theory rb hrb
  have hav' := hav rb hrb
  simp only [GStep.exposedAvoid, Bool.and_eq_true, List.all_eq_true, htheory] at hav'
  rw [GStep.label, Multiset.mem_coe, List.mem_map] at ha
  obtain ⟨A, hA, rfl⟩ := ha
  rw [htheory]
  have hfix := X.action_fix (hav'.1.2 A hA)
  rw [← hfix]
  exact regV.theory.normAction_idempotent _

include X in
/-- A positive formula true over `regB` on a trace with `regV`-normal labels is true over
`regV` on any trace with the same labels, at the `regV`-normalized valuation. -/
theorem evalT_positive_imp {dt dt' : GDetailedTrace Sig} (hlab : dt'.toTrace = dt.toTrace)
    (hnorm : ∀ rb ∈ dt, ∀ a ∈ rb.label, regV.theory.normAction a = a) :
    ∀ (φ : TraceFormula Sig), φ.positive = true →
      ∀ (tv : Sig.TermValuation) (iv : TimeValuation),
        φ.evalT regB.theory dt tv iv →
          φ.evalT regV.theory dt' (fun x => regV.theory.normTerm (tv x)) iv := by
  have hVB : ∀ t, regV.theory.normTerm (regB.theory.normTerm t) = regV.theory.normTerm t := by
    intro t; rw [X.normV_eq, X.normB_eq]; exact X.nV_nB t
  have hVBa : ∀ a : GAction Sig,
      regV.theory.normAction (regB.theory.normAction a) = regV.theory.normAction a := by
    intro a
    rw [regV.theory.normAction_eq, regV.theory.normAction_eq, regB.theory.normAction_eq]
    cases a <;> simp [GAction.mapTerms, List.map_map, Function.comp_def, hVB]
  intro φ
  induction φ with
  | tt => intros; trivial
  | ff => intro _ _ _ h; exact h
  | tLt _ _ | tEq _ _ => intro _ _ _ h; exact h
  | action A i =>
      intro _ tv iv h
      obtain ⟨hi, hmem⟩ := h
      have hfix := hnorm _ (List.getElem_mem hi) _ hmem
      have heq : A.evalT regV.theory (fun x => regV.theory.normTerm (tv x)) =
          A.evalT regB.theory tv := by
        rw [GActionPattern.evalT_normTerm_valuation]
        unfold GActionPattern.evalT at hfix ⊢
        rw [← hVBa, hfix]
      simp only [TraceFormula.evalT, heq]
      exact (actionAtIdx_iff_of_toTrace hlab _ _).mpr ⟨hi, hmem⟩
  | mEq a b =>
      intro _ tv iv h
      simp only [TraceFormula.evalT, GTheory.TermEq] at h ⊢
      rw [GTheory.normTerm_eval_normTerm, GTheory.normTerm_eval_normTerm, ← hVB, h, hVB]
  | neg _ _ => intro hφ; simp [TraceFormula.positive] at hφ
  | imp _ _ _ _ => intro hφ; simp [TraceFormula.positive] at hφ
  | allM _ _ _ _ => intro hφ; simp [TraceFormula.positive] at hφ
  | and φ ψ ihφ ihψ =>
      intro hφ tv iv h
      simp only [TraceFormula.positive, Bool.and_eq_true] at hφ
      exact ⟨ihφ hφ.1 tv iv h.1, ihψ hφ.2 tv iv h.2⟩
  | or φ ψ ihφ ihψ =>
      intro hφ tv iv h
      simp only [TraceFormula.positive, Bool.and_eq_true] at hφ
      rcases h with h | h
      · exact .inl (ihφ hφ.1 tv iv h)
      · exact .inr (ihψ hφ.2 tv iv h)
  | exM s x ψ ih =>
      intro hφ tv iv h
      simp only [TraceFormula.positive] at hφ
      obtain ⟨t, hs, hψ⟩ := h
      refine ⟨t, ?_, ?_⟩
      · cases s with
        | msg => trivial
        | fresh =>
            simp only [VarSort.ok] at hs ⊢
            rw [← hVB]
            revert hs
            generalize regB.theory.normTerm t = u
            intro hs
            cases u with
            | fresh n => rw [X.normV_eq]; exact trivial
            | const _ => exact absurd hs id
            | func _ _ => exact absurd hs id
        | pub =>
            simp only [VarSort.ok] at hs ⊢
            rw [← hVB]
            revert hs
            generalize regB.theory.normTerm t = u
            intro hs
            cases u with
            | const _ => rw [X.normV_eq]; exact trivial
            | fresh _ => exact absurd hs id
            | func _ _ => exact absurd hs id
      · have := ih hφ _ iv hψ
        have hval : (fun y => regV.theory.normTerm ((tv.set x (regB.theory.normTerm t)) y)) =
            TermValuation.set (fun y => regV.theory.normTerm (tv y)) x
              (regV.theory.normTerm t) := by
          funext y
          simp only [TermValuation.set]
          split
          · exact hVB t
          · rfl
        rw [hval] at this
        exact this
  | allT i ψ ih =>
      intro hφ tv iv h k
      simp only [TraceFormula.positive] at hφ
      exact ih hφ tv _ (h k)
  | exT i ψ ih =>
      intro hφ tv iv h
      simp only [TraceFormula.positive] at hφ
      obtain ⟨k, hk⟩ := h
      exact ⟨k, ih hφ tv _ hk⟩

/-- **Exists-trace lemmas transfer along a witness.**  A positive formula satisfied over
`regB` by a valid trace whose exposed facts avoid the ground-rule heads is satisfiable over
`regV`.  The side condition is decidable on a concrete trace. -/
theorem sat_of_base {φ : TraceFormula Sig} (hφ : φ.positive = true) {dt : GDetailedTrace Sig}
    (htr : regB.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hav : dt.all (GStep.exposedAvoid X.ground.hasRule) = true)
    (h : φ.evalT regB.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    φ.Sat regV := by
  have hav' : ∀ rb ∈ dt, rb.exposedAvoid X.ground.hasRule = true := List.all_eq_true.mp hav
  obtain ⟨htr', hlab⟩ := X.traces_B_to_V htr hav'
  have hcon :
      (dt.map (retheory (regV := regV))).map GStep.conclusion = dt.map GStep.conclusion := by
    obtain ⟨_, hs⟩ := htr
    rw [List.map_map]
    exact List.map_congr_left fun rb hrb =>
      X.retheory_conclusion_eq (hs.step_theory rb hrb) (hav' rb hrb)
  refine ⟨_, htr', GDetailedTrace.freshUnique_of_conclusions hcon hfu, ?_⟩
  have := X.evalT_positive_imp hlab (X.label_normal htr hav') φ hφ _ _ h
  have hdummy : (fun x => regV.theory.normTerm (TraceFormula.dummyTV Sig x)) =
      TraceFormula.dummyTV Sig := by
    funext x
    show regV.theory.normTerm (.const "") = .const ""
    rw [X.normV_eq]; rfl
  rwa [hdummy] at this

end GroundExtension

end TamaleanCore
