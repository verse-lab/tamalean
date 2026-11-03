module

public import Tamalean.Core.Search.CaseParts
public import Tamalean.Engine.Proof.Invariants.KeyedOrigin
import Tamalean.Core.Search.Invariant.Decompositions

/-!
# The keyed origin keeps the invariant of the completeness statements

The keyed origin as a graph source of `KU(sym(?0, ?1))` (`KeyedOrigin.graphSource`) gives, for
each step at the goal it keeps (`keyedStep`), the step at the goal at `#0` (`goalStepCase`) with a
witness at `#1` before it, and, last, the construction of the keyed term at the goal
(`constructedCase`).  The witnesses:

* **a sender** (`senderCase`): the step of a rule with an output `Out p` that can be the keyed
  term (`keyedSenders`), its premises exploited, with the equation of the keyed term with `p`'s
  instance where `p` is no metavariable;
* **the construction** of the keyed term (`builtWitness`), its `KU` premises logged before it;
* in front, for a step at the goal with a `KD` premise (the `coerce`), **the receipt** of an
  honest output (`directCase`): a step of `irecv` whose `Out` premise stays open, and the edges
  from its `KD` into the step's `KD` premises.

Each case, with the goal `KU(sym(?0, ?1))` logged at `#0` behind it, is built of parts that fit
(`CasePart`), so the source keeps the invariant (`graphSource_keepsInvariant`), on a registry with
the hypotheses of `Reached.invariantOn` and three checks the kernel decides per model:

* **the keyed term passes the shape tests** (`keyedTerm V`): the keyed symbol is no destructor
  and has two arguments, so the goal, the receipt's instance, the step at the goal's and the
  sender's equations pass them, and the registry has the keyed symbol's construction rule;
* **the senders are followed wherever they stand** (`sendersFollowedB`): each rule with an output
  that can be the keyed term logs an action, or neither reads nor concludes a `KD`; a sender's
  case puts no edge or chain after it.  On `dh.spthy`, `Alice_recvAndSend` and `Bob_recvAndSend`;
* **the receipt's edges join identical facts** (`directEdgesJoinB`): each `KD` premise of a step
  at the goal is the keyed term under the step's instance, as the `coerce`'s `KD x` is.  The
  receipt, which logs nothing and concludes a `KD`, is followed by these edges.
-/

@[expose] public section

namespace Tamalean.Core.KeyedOrigin

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-! ## The checks -/

/-- **Every sender is followed wherever it stands**: each rule with an output that can be the
keyed term (`keyedSenders`) logs an action, or neither reads nor concludes a `KD`.  A sender's
case puts no edge or chain after it.  Decided per model. -/
def sendersFollowedB (registry : GRuleRegistry Sig) (V : View Sig) : Bool :=
  (keyedSenders registry V).all fun snd => !snd.1.rule.actions.isEmpty ||
    !(DeconstructionFirst.readsKD snd.1.rule || DeconstructionFirst.concludesKD snd.1.rule)

/-- **The receipt's edges join identical facts**: each `KD` premise of a step at the goal
(`goalSteps` by `keyedStep`) is the keyed term under the step's instance, which is
`irecv`'s conclusion `KD(sym(?0, ?1))` in the direct case (`directCase`).  Decided per model. -/
def directEdgesJoinB (registry : GRuleRegistry Sig) (V : View Sig) (collapse : Bool) : Bool :=
  (goalSteps registry (keyedStep V collapse)).all fun st => st.1.rule.premises.all fun P =>
    match P with
    | .KD u => decide (u.subst (goalStepSubst (keyedTerm V) st.2 2) = keyedTerm V)
    | _ => true

/-! ## The parts of the cases -/

/-- **The edges of the direct case as parts** (`directEdges`): one from the receipt at `#1` into
each `KD` premise of the step at the goal. -/
def directParts (R : GLawfulProtocolRule Sig) : List (CasePart Sig) :=
  R.rule.premises.zipIdx.filterMap fun (P, l) => match P with
    | .KD _ => some (.edge ⟨1⟩ 0 ⟨0⟩ l)
    | _ => none

theorem ctx_directParts (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : GLawfulProtocolRule Sig) : CasePart.ctx registry (directParts R) = directEdges R := by
  unfold directParts directEdges CasePart.ctx
  generalize R.rule.premises.zipIdx = L
  induction L with
  | nil => rfl
  | cons a L ih =>
      obtain ⟨P, l⟩ := a
      cases P <;> simp only [List.filterMap_cons, List.flatMap_cons, ih]
      rfl

theorem mem_directParts {R : GLawfulProtocolRule Sig} {x : CasePart Sig}
    (hx : x ∈ directParts R) :
    ∃ l u, R.rule.premises[l]? = some (.KD u) ∧ x = .edge ⟨1⟩ 0 ⟨0⟩ l := by
  obtain ⟨⟨P, l⟩, hPl, hx⟩ := List.mem_filterMap.mp hx
  cases P with
  | KD u =>
      simp only [Option.some.injEq] at hx
      exact ⟨l, u, List.mk_mem_zipIdx_iff_getElem?.mp hPl, hx.symm⟩
  | _ => simp at hx

/-- An edge of the direct case is from the receipt at `#1` into the step at the goal. -/
theorem mem_directEdges {R : GLawfulProtocolRule Sig} {e : Constraint Sig}
    (h : e ∈ directEdges R) : ∃ l, e = .edge ⟨1⟩ 0 ⟨0⟩ l := by
  obtain ⟨⟨P, l⟩, -, h⟩ := List.mem_filterMap.mp h
  cases P <;> simp at h
  exact ⟨l, h.symm⟩

/-- A sender is a rule of the registry with the output it sends. -/
theorem rule_of_mem_keyedSenders {registry : GRuleRegistry Sig} {V : View Sig}
    {snd : GLawfulProtocolRule Sig × Sig.GTermPattern} (h : snd ∈ keyedSenders registry V) :
    snd.1 ∈ registry.rules ∧ GFactPattern.Out snd.2 ∈ snd.1.rule.conclusions := by
  obtain ⟨R, p⟩ := snd
  simp only [keyedSenders, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨R', hR', F, hF, h⟩ := h
  cases F with
  | Out p' =>
      simp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR', hF⟩
      · cases h
  | _ => simp at h

/-- A step of a rule of the registry at the goal is a step of a rule of the registry. -/
theorem mem_rules_of_goalSteps {registry : GRuleRegistry Sig}
    {keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool}
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} (h : st ∈ goalSteps registry keep) :
    st.1 ∈ registry.rules := by
  obtain ⟨R, p⟩ := st
  simp only [goalSteps, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨R', hR', A, -, h⟩ := h
  cases A with
  | KU p' =>
      simp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hR'
      · cases h
  | _ => simp at h

/-- The construction rule of a symbol logs an action. -/
theorem kuApply_actions (f : Sig.FunSym) :
    (AttackerRules.kuApplyLawful Sig f).rule.actions ≠ [] := by
  simp [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule]

/-! ## The keyed origin keeps the invariant -/

/-- **The keyed origin keeps the invariant of the completeness statements**
(`GraphSource.KeepsInvariant`), with or without its collapsing symbols, where the keyed term passes
the shape tests, the senders are followed wherever they stand (`sendersFollowedB`) and the
receipt's edges join identical facts (`directEdgesJoinB`), on a registry with the hypotheses of
`Reached.invariantOn`: each case, with the goal behind it, is the step at the goal, its equation,
a witness before it (a sender with its equation, the receipt with its edges, or the construction
of the keyed term), and the goal's action, or the construction at the goal and the goal's action
(`CasePart`), which fit; and each has the step at the goal at its slot. -/
theorem graphSource_keepsInvariant (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) (hku : E.kuLogged = true) (V : View Sig)
    (collapse : Bool) (hkey : (keyedTerm V).passes ShapeTest.scope = true)
    (hsend : sendersFollowedB registry V = true)
    (hdirect : directEdgesJoinB registry V collapse = true) :
    (graphSource registry V collapse).KeepsInvariant registry := by
  have hA := AttackerRulesIn.of_attackerRulesB ha
  -- the construction of the keyed term is the registry's
  have hsym : Sig.isDestructor V.sym = false := by
    have := GTermPattern.constructorOnly_of_scope hkey
    simp only [keyedTerm, GTermPattern.constructorOnly_func, Bool.and_eq_true,
      Bool.not_eq_true'] at this
    exact this.1
  have hbuild : AttackerRules.kuApplyLawful Sig V.sym ∈ registry.rules := hA.kuApply _ hsym
  have hgoalFit : ∀ C, (CasePart.observed (.KU (keyedTerm V)) ⟨0⟩).Fits registry C :=
    fun _ => hkey
  have hθkey : SubstPasses ShapeTest.scope fun _ => keyedTerm V := fun _ => hkey
  -- the cases
  have hcases : ∀ u ctx cs, (graphSource registry V collapse).cases u ctx = some cs →
      cs = keyedGraphCases registry V collapse := fun u ctx cs h => by
    simp only [graphSource] at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  refine .ofParts hrules ha hsv hku rfl rfl (fun u ctx cs hcs leaf hl => ?_)
    (fun u ctx cs hcs leaf hl A s hA' => ?_)
  · rw [hcases u ctx cs hcs] at hl
    simp only [keyedGraphCases, List.mem_append, List.mem_flatMap, List.mem_singleton,
      List.mem_map] at hl
    rcases hl with ⟨st, hst, hl | ⟨snd, hsnd, rfl⟩ | rfl⟩ | rfl
    · -- the receipt with the edges into the step's `KD` premises
      cases hes : directEdges st.1 with
      | nil => simp [directCase, hes] at hl
      | cons e es' =>
      simp only [directCase, hes, List.mem_singleton] at hl
      subst hl
      let ps : List (CasePart Sig) :=
        goalStepParts (keyedTerm V) st.2 st.1 2 6 ++
          witnessParts (AttackerRules.irecv Sig) (fun _ => keyedTerm V) ⟨1⟩ 2 ++
          directParts st.1 ++ [.observed (.KU (keyedTerm V)) ⟨0⟩]
      have hctx : CasePart.ctx registry ps =
          goalStepCase registry (keyedTerm V) st.2 st.1 2 6 ++ irecvWitness registry V ++
            (e :: es') ++ kuGoal (keyedTerm V) := by
        simp only [ps, CasePart.ctx_append, goalStepCase_eq, irecvWitness, witnessCase_eq,
          ctx_directParts, hes]
        simp [CasePart.ctx, CasePart.denote, kuGoal]
      have hmem : ∀ {q : CasePart Sig}, q ∈ ps → ∀ {c : Constraint Sig},
          c ∈ q.denote registry → c ∈ CasePart.ctx registry ps :=
        fun hq _ hc => CasePart.mem_ctx hq hc
      have hgoalNode : Constraint.node ⟨0⟩
          (Node.ofSubst st.1 (goalStepSubst (keyedTerm V) st.2 2)) ∈ CasePart.ctx registry ps :=
        hmem (q := .step st.1 (goalStepSubst (keyedTerm V) st.2 2) ⟨0⟩ 6)
          (by simp [ps, goalStepParts]) (CasePart.node_mem_step _ _ _ _)
      have hrecv : Constraint.node ⟨1⟩
          (Node.ofSubst (AttackerRules.irecv Sig) fun _ => keyedTerm V) ∈
          CasePart.ctx registry ps :=
        hmem (q := .step (AttackerRules.irecv Sig) (fun _ => keyedTerm V) ⟨1⟩ 2)
          (by simp [ps, witnessParts]) (CasePart.node_mem_step _ _ _ _)
      refine ⟨ps, hctx.symm, fun x hx => ?_⟩
      simp only [ps, List.mem_append, List.mem_singleton] at hx
      rcases hx with ((hx | hx) | hx) | rfl
      · exact goalStepParts_fit hrules hst hkey _ _ _ x hx
      · refine witnessParts_fit hA.irecv hθkey (fun _ _ => ?_) 2 x hx
        -- the receipt is followed by the first of its edges
        have he : e ∈ directEdges st.1 := by rw [hes]; exact List.mem_cons_self
        obtain ⟨l, rfl⟩ := mem_directEdges he
        refine ⟨0, ⟨0⟩, l, .inl ?_⟩
        rw [hctx]
        simp
      · obtain ⟨l, u, hl, rfl⟩ := mem_directParts hx
        have hj := List.all_eq_true.mp (List.all_eq_true.mp hdirect st hst) _
          (List.mem_of_getElem? hl)
        simp only [decide_eq_true_eq] at hj
        refine ⟨_, _, .KD (keyedTerm V), hrecv, hgoalNode, ?_, ?_⟩
        · rw [Node.conclusion?_ofSubst]
          rfl
        rw [Node.premise?_ofSubst, hl]
        simp [GFactPattern.subst, hj]
      · exact hgoalFit _
    · -- a sender before the step at the goal
      obtain ⟨hR, hout⟩ := rule_of_mem_keyedSenders hsnd
      have hrd := List.all_eq_true.mp hsend snd hsnd
      have hp : snd.2.passes ShapeTest.scope = true := by
        have := (GProtocolRule.passes_iff.mp (hrules _ hR)).2.2.1 _ hout
        simpa using this
      have hθs : SubstPasses ShapeTest.scope (goalStepSubst (keyedTerm V) snd.2 2) :=
        goalStepSubst_passes hkey
      let ps : List (CasePart Sig) :=
        goalStepParts (keyedTerm V) st.2 st.1 (2 + Node.paramCeil snd.1)
            (2 + 2 * snd.1.rule.premises.length) ++
          witnessParts snd.1 (goalStepSubst (keyedTerm V) snd.2 2) ⟨1⟩ 2 ++
          goalStepEqParts (keyedTerm V) snd.2 2 ++ [.observed (.KU (keyedTerm V)) ⟨0⟩]
      refine ⟨ps, ?_, fun x hx => ?_⟩
      · simp only [ps, CasePart.ctx_append, ← goalStepCase_eq, ← witnessCase_eq,
          ← goalStepEquations_eq]
        simp [senderCase, senderWitness, graphSource, kuGoal, CasePart.ctx, CasePart.denote]
      · simp only [ps, List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hx | hx) | hx) | rfl
        · exact goalStepParts_fit hrules hst hkey _ _ _ x hx
        · refine witnessParts_fit hR hθs (fun hnil hk => ?_) 2 x hx
          have hnil : snd.1.rule.actions = [] := hnil
          rw [hnil] at hrd
          have hk : (DeconstructionFirst.readsKD snd.1.rule ||
              DeconstructionFirst.concludesKD snd.1.rule) = true := hk
          rw [hk] at hrd
          cases hrd
        · exact goalStepEqParts_fit hkey hp hθs _ x hx
        · exact hgoalFit _
    · -- the construction of the keyed term before the step at the goal
      let ps : List (CasePart Sig) :=
        goalStepParts (keyedTerm V) st.2 st.1 2 6 ++
          witnessParts (AttackerRules.kuApplyLawful Sig V.sym) (fun x => .metaVar x) ⟨1⟩ 2 ++
          [.observed (.KU (keyedTerm V)) ⟨0⟩]
      refine ⟨ps, ?_, fun x hx => ?_⟩
      · simp only [ps, CasePart.ctx_append, ← goalStepCase_eq, ← witnessCase_eq]
        simp [builtWitness, graphSource, kuGoal, CasePart.ctx, CasePart.denote]
      · simp only [ps, List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | hx) | rfl
        · exact goalStepParts_fit hrules hst hkey _ _ _ x hx
        · exact witnessParts_fit hbuild (fun _ => rfl)
            (fun hnil => absurd hnil (kuApply_actions V.sym)) 2 x hx
        · exact hgoalFit _
    · -- the construction of the keyed term at the goal
      refine ⟨[.step (AttackerRules.kuApplyLawful Sig V.sym) (fun x => .metaVar x) ⟨0⟩ 1,
        .observed (.KU (keyedTerm V)) ⟨0⟩], ?_, fun x hx => ?_⟩
      · simp [constructedCase, graphSource, kuGoal, CasePart.ctx, CasePart.denote]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hbuild, fun _ => rfl, fun hnil => absurd hnil (kuApply_actions V.sym)⟩
        · exact hgoalFit _
  · -- every case has the step at the goal at the goal's slot
    simp only [GraphSource.goalAction?, graphSource, kuGoal, Constraint.observed,
      Option.some.injEq, Prod.mk.injEq] at hA'
    obtain ⟨-, rfl⟩ := hA'
    rw [hcases u ctx cs hcs] at hl
    simp only [keyedGraphCases, List.mem_append, List.mem_flatMap, List.mem_singleton,
      List.mem_map] at hl
    rcases hl with ⟨st, -, hl | ⟨snd, -, rfl⟩ | rfl⟩ | rfl
    · cases hes : directEdges st.1 with
      | nil => simp [directCase, hes] at hl
      | cons e es' =>
      simp only [directCase, hes, List.mem_singleton] at hl
      subst hl
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (node_mem_goalStepCase registry))⟩
    · exact ⟨_, List.mem_append_left _ (node_mem_goalStepCase registry)⟩
    · exact ⟨_, List.mem_append_left _ (node_mem_goalStepCase registry)⟩
    · exact ⟨_, subset_withExploit registry _ _ List.mem_cons_self⟩

end Tamalean.Core.KeyedOrigin
