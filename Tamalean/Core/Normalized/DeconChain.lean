import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Syntax.Deconstruction
import Tamalean.Core.Normalized.Origination

/-!
# Chains of deconstruction steps

Tamarin answers "how did the attacker extract this message?" with a *chain*: the `KD` fact that
the reception of an output concludes, and deconstruction steps from it, each reading the `KD`
that the step before it concluded, down to the `KD` asked for (`ChainG`, and `solvePremise` and
`solveChain` in `lib/theory/src/Theory/Constraint/Solver/Goals.hs`).

* `DeconChain dt i t k u` is that relation on a trace: the step at `i` concludes `KD t`, the step
  at `k` concludes `KD u`, and the steps on the way are instances of deconstruction rules
  (`GProtocolRule.isDeconstruction`).  It is what the constraint `Constraint.kdChain` means.
* `GRuleRegistry.kdFromOutputsB` decides the fact about a registry that makes every `KD` the end
  of such a chain: only the rule that receives an output (`AttackerRules.irecv`) and
  deconstruction rules conclude `KD`.
* `kdChain_of_inState` is the consequence: on a trace of such a registry, a `KD` fact in a state
  is the end of a chain that starts at the reception of an output.  The walk back from the fact
  that Tamarin's solver never makes (it does not end as a search) is made here once, in the
  proof, by induction on the position.

The lemmas on the destruction shape of a rule (`DeconstructionFirst.destruction?`,
`Deconstruction.lean`) are here too.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The destruction shape of a rule -/

namespace DeconstructionFirst

theorem kdArg?_eq_some {P : GFactPattern Sig} {p : Sig.GTermPattern} :
    kdArg? P = some p ↔ P = .KD p := by
  cases P <;> simp [kdArg?]

theorem kuArg?_eq_some {P : GFactPattern Sig} {p : Sig.GTermPattern} :
    kuArg? P = some p ↔ P = .KU p := by
  cases P <;> simp [kuArg?]

/-- **What the destruction shape gives**: no action, no side condition, the one conclusion
`KD ρ`, the `KD` premise `c`, and every other premise a `KU` of one of `keys`. -/
theorem destruction?_spec {r : GProtocolRule Sig} {c ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern} (h : destruction? r = some (c, keys, ρ)) :
    r.actions = [] ∧ r.sideConditions = [] ∧ r.conclusions = [.KD ρ] ∧
      GFactPattern.KD c ∈ r.premises ∧
      (∀ P ∈ r.premises, P = .KD c ∨ ∃ k ∈ keys, P = .KU k) ∧
      ∀ k ∈ keys, GFactPattern.KU k ∈ r.premises := by
  unfold destruction? at h
  split at h
  · rename_i hif
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Bool.or_eq_true] at hif
    obtain ⟨⟨ha, hs⟩, hp⟩ := hif
    split at h
    · rename_i ρ' c' hc hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hcm : c' ∈ r.premises.filterMap kdArg? := by rw [hk]; exact List.mem_singleton_self _
      obtain ⟨P₀, hP₀, hPc⟩ := List.mem_filterMap.mp hcm
      refine ⟨ha, hs, hc, kdArg?_eq_some.mp hPc ▸ hP₀, fun P hP => ?_, fun k hk' => ?_⟩
      · rcases hp P hP with hd | hu
        · obtain ⟨p, hpP⟩ := Option.isSome_iff_exists.mp hd
          have : p ∈ r.premises.filterMap kdArg? := List.mem_filterMap.mpr ⟨P, hP, hpP⟩
          rw [hk, List.mem_singleton] at this
          subst this
          exact .inl (kdArg?_eq_some.mp hpP)
        · obtain ⟨k, hkP⟩ := Option.isSome_iff_exists.mp hu
          exact .inr ⟨k, List.mem_filterMap.mpr ⟨P, hP, hkP⟩, kuArg?_eq_some.mp hkP⟩
      · obtain ⟨P, hP, hkP⟩ := List.mem_filterMap.mp hk'
        exact kuArg?_eq_some.mp hkP ▸ hP
    · cases h
  · cases h

end DeconstructionFirst

/-- A fact pattern whose instance is a `KD` fact is a `KD` pattern, of a pattern with that
value. -/
theorem GFactPattern.eq_KD_of_evalT {T : GTheory Sig} {F : GFactPattern Sig}
    {ρ : Sig.TermValuation} {u : Sig.GTerm} (h : F.evalT T ρ = GFact.KD u) :
    ∃ p, F = .KD p ∧ T.normTerm (p.eval ρ) = u := by
  cases F with
  | KD p =>
      refine ⟨p, rfl, ?_⟩
      simpa [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms] using h
  | In _ | Out _ | Fr _ | KU _ | ProtoFact _ _ =>
      simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms] at h

/-- **A step of a deconstruction rule** reads `KD` of its carrier's value, and that `KD` only,
and concludes `KD` of its conclusion's value, and that `KD` only. -/
theorem GStep.kd_of_destruction {st : GStep Sig} {c ρ : Sig.GTermPattern}
    {keys : List Sig.GTermPattern}
    (hd : DeconstructionFirst.destruction? st.lawfulRule.rule = some (c, keys, ρ))
    (t : Sig.GTerm) :
    (GFact.KD t ∈ st.premise ↔ st.theory.normTerm (c.eval st.valuation) = t) ∧
      (GFact.KD t ∈ st.conclusion ↔ st.theory.normTerm (ρ.eval st.valuation) = t) := by
  obtain ⟨-, -, hconc, hmem, hprems, -⟩ := DeconstructionFirst.destruction?_spec hd
  have hKD : ∀ p : Sig.GTermPattern, (GFactPattern.KD p).evalT st.theory st.valuation =
      GFact.KD (st.theory.normTerm (p.eval st.valuation)) := fun p => by
    simp [GFactPattern.evalT, st.theory.normFact_eq, GFactPattern.eval, GFact.mapTerms]
  constructor
  · rw [GStep.mem_premise]
    constructor
    · rintro ⟨P, hP, hev⟩
      obtain ⟨p, rfl, hp⟩ := GFactPattern.eq_KD_of_evalT hev
      rcases hprems _ hP with h | ⟨k, -, h⟩
      · cases h
        exact hp
      · cases h
    · rintro rfl
      exact ⟨_, hmem, hKD c⟩
  · rw [GStep.mem_conclusion, hconc]
    constructor
    · rintro ⟨P, hP, hev⟩
      rw [List.mem_singleton] at hP
      subst hP
      rw [hKD] at hev
      exact GFact.KD.inj hev
    · rintro rfl
      exact ⟨_, List.mem_singleton_self _, hKD ρ⟩

/-! ## The chain -/

/-- **A chain of deconstruction steps** on the trace `dt`, from the `KD t` that the step at `i`
concludes to the `KD u` that the step at `k` concludes: the two are one step and one term
(`here`), or a later step `j`, an instance of a deconstruction rule, reads `KD t` and concludes
a `KD m` from which the chain goes on (`step`).  Tamarin's chain goal, solved: a path of `KD`
edges through deconstruction nodes. -/
inductive DeconChain (dt : GDetailedTrace Sig) : Nat → Sig.GTerm → Nat → Sig.GTerm → Prop
  | here {i : Nat} {t : Sig.GTerm} (hi : i < dt.length)
      (hc : GFact.KD t ∈ (dt[i]'hi).conclusion) : DeconChain dt i t i t
  | step {i j k : Nat} {t m u : Sig.GTerm} (hi : i < dt.length)
      (hc : GFact.KD t ∈ (dt[i]'hi).conclusion) (hij : i < j) (hj : j < dt.length)
      (hd : (dt[j]'hj).lawfulRule.rule.isDeconstruction = true)
      (hp : GFact.KD t ∈ (dt[j]'hj).premise) (hm : GFact.KD m ∈ (dt[j]'hj).conclusion)
      (rest : DeconChain dt j m k u) : DeconChain dt i t k u

namespace DeconChain

variable {dt : GDetailedTrace Sig} {i k : Nat} {t u : Sig.GTerm}

/-- A chain ends no earlier than it starts. -/
theorem le (h : DeconChain dt i t k u) : i ≤ k := by
  induction h with
  | here => exact Nat.le_refl _
  | step _ _ hij _ _ _ _ _ ih => exact Nat.le_trans (Nat.le_of_lt hij) ih

/-- The step a chain starts at concludes the `KD` it starts with. -/
theorem start_concluded (h : DeconChain dt i t k u) :
    ∃ hi : i < dt.length, GFact.KD t ∈ (dt[i]'hi).conclusion := by
  cases h with
  | here hi hc => exact ⟨hi, hc⟩
  | step hi hc => exact ⟨hi, hc⟩

/-- The step a chain ends at concludes the `KD` it ends with. -/
theorem end_concluded (h : DeconChain dt i t k u) :
    ∃ hk : k < dt.length, GFact.KD u ∈ (dt[k]'hk).conclusion := by
  induction h with
  | here hi hc => exact ⟨hi, hc⟩
  | step _ _ _ _ _ _ _ _ ih => exact ih

/-- **A chain is extended at its end** by a later deconstruction step that reads the `KD` it
ends with. -/
theorem snoc (h : DeconChain dt i t k u) {j : Nat} {m : Sig.GTerm} (hkj : k < j)
    (hj : j < dt.length) (hd : (dt[j]'hj).lawfulRule.rule.isDeconstruction = true)
    (hp : GFact.KD u ∈ (dt[j]'hj).premise) (hm : GFact.KD m ∈ (dt[j]'hj).conclusion) :
    DeconChain dt i t j m := by
  induction h with
  | here hi hc => exact .step hi hc hkj hj hd hp hm (.here hj hm)
  | step hi hc hij hj' hd' hp' hm' _ ih => exact .step hi hc hij hj' hd' hp' hm' (ih hkj hp)

end DeconChain

/-! ## Where a `KD` comes from -/

/-- **Only the rule that receives an output and the deconstruction rules conclude `KD`**: every
rule of the registry with a `KD` conclusion is `irecv`, or has the destruction shape
(`GProtocolRule.isDeconstruction`).  A protocol rule concludes no `KD`, so it is a fact about
the attacker's rules; decided once per model. -/
def GRuleRegistry.kdFromOutputsB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    !DeconstructionFirst.concludesKD lr.rule || decide (lr = AttackerRules.irecv Sig) ||
      lr.rule.isDeconstruction

/-- **A `KD` fact in a state was extracted from a received output**: on a trace of a registry in
which only `irecv` and deconstruction rules conclude `KD` (`kdFromOutputsB`), a `KD u` in the
state after the first `s` steps is the end, before `s`, of a chain of deconstruction steps that
starts at a step of `irecv`, with the output it received. -/
theorem kdChain_of_inState {registry : GRuleRegistry Sig}
    (hB : registry.kdFromOutputsB = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    ∀ (s : Nat) {st : GState Sig}, GSteps registry initialState (dt.take s) st →
      ∀ {u : Sig.GTerm}, GFact.KD u ∈ st →
        ∃ c o k, ∃ hc : c < dt.length, k < s ∧
          (dt[c]'hc).lawfulRule = AttackerRules.irecv Sig ∧
          GFact.Out o ∈ (dt[c]'hc).premise ∧ DeconChain dt c o k u := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro st hst u hu
    -- the step that concluded it
    obtain ⟨j, hj, hjs, hcj, hrule, -⟩ := fact_origin hst hu
    obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp hcj
    obtain ⟨p, rfl, hp⟩ := GFactPattern.eq_KD_of_evalT hev
    have hkd : DeconstructionFirst.concludesKD (dt[j]'hj).lawfulRule.rule = true :=
      List.any_eq_true.mpr ⟨_, hfp, rfl⟩
    have hall := List.all_eq_true.mp hB _ hrule
    simp only [hkd, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with hirecv | hdec
    · -- the reception of an output: the chain starts and ends here
      have hp' : p = AttackerRules.x := by
        have := hfp
        rw [hirecv] at this
        simpa [AttackerRules.irecv] using this
      subst hp'
      refine ⟨j, u, j, hj, hjs, hirecv, ?_, .here hj hcj⟩
      rw [GStep.mem_premise]
      refine ⟨.Out AttackerRules.x, by rw [hirecv]; simp [AttackerRules.irecv], ?_⟩
      rw [← hp]
      simp [GFactPattern.evalT, (dt[j]'hj).theory.normFact_eq, GFactPattern.eval, GFact.mapTerms]
    · -- a deconstruction: its `KD` premise was in the state before it
      obtain ⟨⟨c, keys, ρ⟩, hd⟩ := Option.isSome_iff_exists.mp hdec
      have hprem : GFact.KD ((dt[j]'hj).theory.normTerm (c.eval (dt[j]'hj).valuation)) ∈
          (dt[j]'hj).premise := ((GStep.kd_of_destruction hd _).1).mpr rfl
      obtain ⟨_, hsteps⟩ := htr
      obtain ⟨s₁, _, hpre, htrans⟩ := hsteps.decompose hj
      obtain ⟨c₀, o, k, hc₀, hkj, hir, hout, hchain⟩ :=
        ih j hjs hpre (htrans.premise_avail _ hprem)
      exact ⟨c₀, o, j, hc₀, hjs, hir, hout, hchain.snoc hkj hj hdec hprem hcj⟩

/-- **A registry's evidence that only `irecv` and deconstruction rules conclude `KD`**
(`kdFromOutputsB`), decided by the kernel.  A structure in `Type` holding the proof, so that the
checker's evidence for the built-in criteria can take it as an option. -/
structure KdFromOutputs (registry : GRuleRegistry Sig) : Type where
  ok : registry.kdFromOutputsB = true

end Tamalean.Core
