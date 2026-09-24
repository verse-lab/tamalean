import TamaleanXorExample.Carrier
import TamaleanXorExample.Properties
import TamaleanCore.KnowledgeAtom
import TamaleanTheories.Xor.Atoms

/-!
# LAK06: `helpingSecrecy`

    lemma helpingSecrecy[reuse]: "All k #i. Create(k)@i ==> not(Ex #j. K(k)@j)"

(Tamarin: verified, 2 steps.)

## The argument

`~k` occurs in honest outputs only under `h`: in `h(r0 ⊕ ~r1 ⊕ ~k)` and in
`h(h(~r0 ⊕ r1 ⊕ ~k) ⊕ ~k ⊕ ~r0)`.  So the invariant cannot be "`~k` is not a subterm" (false:
the outputs are public).  It is **exposure**: `Exposed n T` says `~n` is reachable from the
root of `T` without passing through `h` (`pair`, `xor`, `zero` and the destructor symbols all
pass it on).  `knowledge_induction` on `Exposed kn`, case by case:

* **construction** at `pair`/`h` is argument-wise.  At `xor`/`zero` it is the collapse case
  `sec_case_theory`: exposure is transparent through the xor layer (`exposed_iff_atoms`), so
  the xor layer-atom law in the form `theory_head_closure` applies.  Normalization cancels
  exposed summands and never creates one.
* **theory deconstruction** (the attacker's KD-side xor rules, Tamarin's `d_xor`) is the same
  collapse case: the conclusion is the normal form of `xor` applied to arguments that were
  all known (`KU` or `KD`) before.
* **deconstruction** (`fst`/`snd`): the result sits in its `pair` carrier.
* **network receipt**: `initiatereader` sends `~r0`, `tag1` sends `<~r1, h(…)>`, and
  `acceptreader` sends `h(…)`.  Only the fresh names `~r0`/`~r1` are exposed, and neither is
  `~k`: each step consumed its own `Fr` resource, and the step that consumed `Fr(~k)` fired
  `setup` (`Consumes.same_rule`).
* **atoms**: `~k` is exposed in itself, so the base case is closed by `eliminate_logged`.
  The first step logging `KU(~k)` was `coerce` or a construction (the invariant again,
  earlier) or `gen_fresh` (which would consume `Fr(~k)` a second time).

`secrecy_invariant`: once a `setup` step has consumed `Fr(~k)`, no attacker fact at any
position exposes `~k`.  The upstream lemma follows, because `K(k)@j` is logged only by
`isend`, whose premise is `KU(k)`.
-/

open TamaleanCore TamaleanCore.KnowledgeInvariant TamaleanCore.Normalization
open TamaleanTheories.Xor (xorAtoms xorLayer theory_head_closure)
open TamaleanTheories.DHGroup (layerAtoms mem_layerAtoms_func_in layerAtoms_func_out
  layerAtoms_fresh layerAtoms_const)

namespace TamaleanXorExample.LAK06

/-! ## Exposure -/

/-- The xor layer of the model: `xor` and `zero`. -/
abbrev xorL : Fun → Bool := xorLayer (TSig := protocolSig.toGTermSignature) Fun.xor Fun.zero

/-- The xor-layer atoms of a model term. -/
abbrev xorA : Term → List Term := xorAtoms (TSig := protocolSig.toGTermSignature) Fun.xor Fun.zero

/-- **`~n` is exposed in `T`**: reachable from the root without passing through `h`. -/
inductive Exposed (n : Nat) : Term → Prop
  | fresh : Exposed n (.fresh n)
  | func {f : Fun} {args : List Term} {a : Term} :
      f ≠ Fun.h → a ∈ args → Exposed n a → Exposed n (.func f args)

theorem not_exposed_h {n : Nat} (args : List Term) : ¬ Exposed n (.func Fun.h args) := by
  intro h
  cases h with
  | func hf _ _ => exact hf rfl

theorem not_exposed_const {n : Nat} (c : String) : ¬ Exposed n (.const c) := by
  intro h; cases h

theorem exposed_fresh_iff {n m : Nat} : Exposed n (.fresh m) ↔ m = n := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .fresh

/-- An exposed fresh atom is the exposed name. -/
theorem eq_of_exposed_fresh {n : Nat} {t : Term} (h : Exposed n t) (ht : t.IsFresh) :
    t = .fresh n := by
  cases h with
  | fresh => rfl
  | func _ _ _ => exact absurd ht id

/-- Exposure refines containment. -/
theorem Exposed.subterm {n : Nat} {t : Term} (h : Exposed n t) : (GTerm.fresh n).IsSubterm t := by
  induction h with
  | fresh => exact .refl _
  | func _ ha _ ih => exact .func ha ih

theorem xorLayer_ne_h {f : Fun} (hf : xorL f = true) : f ≠ Fun.h := by
  rintro rfl; revert hf; decide

/-- **Exposure is transparent through the xor layer**: `~n` is exposed in `T` iff it is exposed
in one of `T`'s xor-layer atoms. -/
theorem exposed_iff_atoms {n : Nat} {t : Term} :
    Exposed n t ↔ ∃ w ∈ xorA t, Exposed n w := by
  constructor
  · intro h
    induction h with
    | fresh => exact ⟨_, by simp [xorA, xorAtoms], .fresh⟩
    | @func f args a hf ha hae ih =>
        cases hl : xorL f with
        | true =>
            obtain ⟨w, hw, hew⟩ := ih
            exact ⟨w, (mem_layerAtoms_func_in hl).mpr ⟨a, ha, hw⟩, hew⟩
        | false =>
            refine ⟨.func f args, ?_, .func hf ha hae⟩
            show GTerm.func f args ∈ layerAtoms (xorL) (.func f args)
            rw [layerAtoms_func_out hl]
            exact List.mem_singleton_self _
  · induction t using GTerm.inductionOn with
    | fresh m =>
        rintro ⟨w, hw, hew⟩
        simp only [xorA, xorAtoms, layerAtoms_fresh, List.mem_singleton] at hw
        subst hw; exact hew
    | const c =>
        rintro ⟨w, hw, hew⟩
        simp only [xorA, xorAtoms, layerAtoms_const, List.mem_singleton] at hw
        subst hw; exact hew
    | func f args ih =>
        rintro ⟨w, hw, hew⟩
        cases hl : xorL f with
        | true =>
            obtain ⟨a, ha, hwa⟩ := (mem_layerAtoms_func_in hl).mp hw
            exact .func (xorLayer_ne_h hl) ha (ih a ha ⟨w, hwa, hew⟩)
        | false =>
            have hw' : w ∈ layerAtoms (xorL) (.func f args) := hw
            rw [layerAtoms_func_out hl, List.mem_singleton] at hw'
            subst hw'; exact hew

/-- A summand of a term exposing `~n` exposes it in the term. -/
theorem exposed_of_mem_xflat {n : Nat} {t e : Term}
    (he : e ∈ TamaleanTheories.Xor.xflat Fun.xor Fun.zero t) (hexp : Exposed n e) :
    Exposed n t := by
  obtain ⟨w, hw, hew⟩ := exposed_iff_atoms.mp hexp
  exact exposed_iff_atoms.mpr
    ⟨w, TamaleanTheories.Xor.mem_xorAtoms_of_mem_xflat (TSig := protocolSig.toGTermSignature) Fun.xor Fun.zero he hw, hew⟩

/-! ## Closure under the attacker's rules -/

/-- **The collapse case**: at `xor`/`zero`, an exposing normal form had an exposing
normalized argument.  (`theory_head_closure` at the exposure predicate.) -/
theorem exposed_theory_head {n : Nat} {f : Fun} (hf : xorR.isOpaque f = false) (as : List Term)
    (h : Exposed n (nrm (.func f as))) : ∃ a ∈ as, Exposed n (nrm a) :=
  theory_head_closure (TSig := protocolSig.toGTermSignature) Fun.xor Fun.zero destructors
    xor_disjoint (P := Exposed n)
    (fun _ hT => exposed_iff_atoms.mp hT)
    (fun _ w hw hew => exposed_iff_atoms.mpr ⟨w, hw, hew⟩) hf as h

/-- **Construction never invents exposure** (at every non-destructor head). -/
theorem exposed_construct {n : Nat} (f : Fun) (as : List Term)
    (hf : protocolSig.isDestructor f = false) (h : Exposed n (nrm (.func f as))) :
    ∃ a ∈ as, Exposed n (nrm a) := by
  rcases fun_cases f hf with hop | hop
  · rw [nrm_argwise hop] at h
    cases h with
    | func _ ha hae =>
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
        exact ⟨a, ha', hae⟩
  · exact exposed_theory_head hop as h

/-- **Deconstruction**: an exposing projection came from an exposing carrier. -/
theorem exposed_kd {n : Nat} {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) (tv : protocolSig.TermValuation)
    (h : Exposed n (nrm (ax.rule.rhs.eval tv))) :
    ∃ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true ∧ Exposed n (nrm (c.eval tv)) := by
  obtain ⟨ps, hmem, hocc, hrhs⟩ := axiom_carrier ax hax
  refine ⟨_, hmem, hocc, ?_⟩
  rw [nrm_eval_pair]
  exact .func (by decide) (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hrhs, rfl⟩, rfl⟩) h

/-! ## Rule identities -/

theorem rule_ne_of_name {a b : GLawfulProtocolRule protocolSig} (h : a.rule.name ≠ b.rule.name) :
    a ≠ b := fun hab => h (hab ▸ rfl)

/-- A `setup` step: it consumed the freshness resource of the key `k`. -/
def SetupAt (dt : GDetailedTrace protocolSig) (i : Nat) (k : Term) : Prop :=
  ∃ hi : i < dt.length, (dt[i]'hi).lawfulRule = setup ∧ GFact.Fr k ∈ (dt[i]'hi).premise

theorem SetupAt.consumes {dt : GDetailedTrace protocolSig} {i : Nat} {k : Term}
    (h : SetupAt dt i k) : Consumes dt i k := ⟨h.1, h.2.2⟩

/-- If the step consuming `Fr k` fired a rule other than `setup`, contradiction. -/
theorem SetupAt.not_other {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {i j : Nat} {k : Term} (hS : SetupAt dt i k) (hj : Consumes dt j k)
    {R : GLawfulProtocolRule protocolSig} (hR : (dt[j]'hj.1).lawfulRule = R)
    (hne : R.rule.name ≠ "setup") : False := by
  have := Consumes.same_rule registry_frFromFresh htr hfu hj hS.consumes
  rw [hR, hS.2.1] at this
  exact hne (by rw [this]; rfl)

/-! ## The invariant -/

section Invariant

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) {is : Nat} {kn : Nat} (hS : SetupAt dt is (.fresh kn))

/-- The weakened goal `knowledge_induction` runs with. -/
abbrev SecGoal (dt : GDetailedTrace protocolSig) (kn : Nat) (p : Nat) : Prop :=
  False ∨ LoggedBefore dt (.fresh kn) p

theorem SecGoal.mono {dt : GDetailedTrace protocolSig} {kn : Nat} :
    ∀ p p', p ≤ p' → SecGoal dt kn p → SecGoal dt kn p' := by
  rintro p p' hle (h | h)
  · exact h.elim
  · exact .inr (h.mono hle)

/-- **The collapse case**, shared by construction at `xor`/`zero` and by the attacker's KD-side
xor rules (Tamarin's `d_xor`).  The conclusion is the normal form of an xor symbol applied to
arguments all known before, so one of them exposes `~k` (`exposed_theory_head`, i.e.
`theory_head_closure`), and the induction hypothesis applies. -/
theorem sec_case_theory {kn p : Nat} (below : Below registry dt (Exposed kn) (SecGoal dt kn) p)
    {q : Nat} (hqp : q < p) {f : Fun} (hf : xorR.isOpaque f = false) (as : List Term)
    (hknown : ∀ a ∈ as, KnownAt registry dt q (nrm a))
    (hexp : Exposed kn (nrm (.func f as))) : SecGoal dt kn p := by
  obtain ⟨a, ha, hae⟩ := exposed_theory_head hf as hexp
  exact below q hqp _ hae (hknown a ha)

include htr hfu hS in
/-- **Network receipt**: no honest output exposes `~k`. -/
theorem sec_case_out : ∀ p, Below registry dt (Exposed kn) (SecGoal dt kn) p →
    ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → Exposed kn T → SecGoal dt kn p := by
  intro p _below r hr _hrp hmem hside _ T hOut hexp
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · -- setup: no output
    rw [GStep.conclusion, h] at hOut
    simp [setup, setupRule] at hOut
  · -- initiatereader: `Out(~r0)`
    rw [GStep.conclusion, h] at hOut
    simp [initiatereader, initiatereaderRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [initiatereader, initiatereaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hexp
    have heq := eq_of_exposed_fresh hexp hfr
    have hcons : Consumes dt r (.fresh kn) := by
      refine ⟨hr, ?_⟩
      rw [GStep.mem_premise, h]
      refine ⟨.Fr (.metaVar ⟨1⟩), by simp [initiatereader, initiatereaderRule], ?_⟩
      simp [hth, heq]
    exact (hS.not_other htr hfu hcons h (by decide)).elim
  · -- tag1: `Out(<~r1, h(…)>)`
    rw [GStep.conclusion, h] at hOut
    simp [tag1, tag1Rule, hth, nrm_pair, nrm_h] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [tag1, tag1Rule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hexp
    cases hexp with
    | func _ ha hae =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · have heq := eq_of_exposed_fresh hae hfr
          have hcons : Consumes dt r (.fresh kn) := by
            refine ⟨hr, ?_⟩
            rw [GStep.mem_premise, h]
            refine ⟨.Fr (.metaVar ⟨1⟩), by simp [tag1, tag1Rule], ?_⟩
            simp [hth, heq]
          exact (hS.not_other htr hfu hcons h (by decide)).elim
        · exact absurd hae (not_exposed_h _)
  · -- acceptreader: `Out(h(…))`
    rw [GStep.conclusion, h] at hOut
    simp [acceptreader, acceptreaderRule, hth, nrm_h] at hOut
    rw [hOut] at hexp
    exact absurd hexp (not_exposed_h _)
  · -- accepttag: no output
    rw [GStep.conclusion, h] at hOut
    simp [accepttag, accepttagRule] at hOut

include htr in
/-- The invariant with the logged disjunct, by `knowledge_induction`. -/
theorem sec_invariant_logged (hout : ∀ p, Below registry dt (Exposed kn) (SecGoal dt kn) p →
    ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → Exposed kn T → SecGoal dt kn p) :
    ∀ p T, Exposed kn T → KnownAt registry dt p T → SecGoal dt kn p := by
  refine knowledge_induction registry_standard registry_split htr (Exposed kn) (SecGoal dt kn)
    SecGoal.mono ?_ ?_ hout ?_ ?_
  · -- atoms: the only exposing atom is `~k` itself, and it was logged
    intro p q hq hqp T hexp hT hlab
    rcases hT with hc | hf
    · cases hexp with
      | fresh => exact absurd hc id
      | func _ _ _ => exact absurd hc id
    · rw [eq_of_exposed_fresh hexp hf] at hlab
      exact .inr ⟨q, hq, hqp, hlab⟩
  · -- construction: argument-wise at `h`/`pair`, the collapse case at `xor`/`zero`
    intro p below q hq hqp f as hnd hargs _ hexp
    change Exposed kn (nrm (.func f as)) at hexp
    rcases fun_cases f hnd with hop | hop
    · rw [nrm_argwise hop] at hexp
      cases hexp with
      | func _ ha hae =>
          obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
          exact below q hqp _ hae (.inl (hargs a ha'))
    · exact sec_case_theory below hqp hop as (fun a ha => .inl (hargs a ha)) hexp
  · -- deconstruction
    intro p below q hq hqp ax hax _ hcar _ hexp
    obtain ⟨c, hc, hocc, hce⟩ := exposed_kd hax _ hexp
    exact below q hqp _ hce (.inr (hcar c hc hocc))
  · -- theory deconstruction (Tamarin's `d_xor`): the collapse case
    intro p below q _ hqp f hf _ as _ _ _ _ hknown hexp
    exact sec_case_theory below hqp (builtin_theory hf) as hknown hexp

include htr hfu hS in
/-- **The key-secrecy invariant.**  Once a `setup` step consumed `Fr(~k)`, no attacker fact at
any position exposes `~k`. -/
theorem secrecy_invariant : ∀ p T, Exposed kn T → ¬ KnownAt registry dt p T := by
  intro p T hexp hK
  refine eliminate_logged registry_split htr (Exposed kn) (fun _ => False) (fun _ _ _ h => h)
    (t := .fresh kn) .fresh (fun h => h) ?_ ?_ ?_ p T hexp hK
  · exact sec_invariant_logged htr (sec_case_out htr hfu hS)
  · intro f as hnd h
    exact exposed_construct f as hnd h
  · intro q hq hgen hFr
    exact hS.not_other htr hfu ⟨hq, hFr⟩ hgen (by decide)

end Invariant

/-! ## `helpingSecrecy` -/

/-- The upstream lemma's formula. -/
abbrev helpingSecrecyFormula : TraceFormula protocolSig :=
  tamarinFormula
    All k #i. Create(k) @ #i ==> not (Ex #j. K(k) @ #j)

/-- It is the formula of the statement in `Properties.lean`. -/
example : Properties.helpingSecrecy = ModuloTheory.Holds registry helpingSecrecyFormula := rfl

/-- `Create(k)` is emitted only by `setup`, which consumed `Fr(k)` with `k` fresh. -/
theorem create_origin {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {i : Nat} {k : Term} (h : dt.actionAtIdx (GAction.ProtoAction Action.Create [k]) i) :
    SetupAt dt i k ∧ k.IsFresh := by
  obtain ⟨hi, hmem, hrule, hside, _s₁, _hpre, _hprem⟩ := actionAtIdx_origin htr h
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hps := protoAction_emitter registry_split hrule hmem
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with hr | hr | hr | hr | hr
  · rw [GStep.label, hr] at hmem
    simp [setup, setupRule, hth] at hmem
    have hfr := hside (.isFresh (.metaVar ⟨0⟩)) (by rw [hr]; simp [setup, setupRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar, hth] at hfr
    refine ⟨⟨hi, hr, ?_⟩, by rw [hmem]; exact hfr⟩
    rw [GStep.mem_premise, hr]
    exact ⟨.Fr (.metaVar ⟨0⟩), by simp [setup, setupRule], by simp [hth, hmem]⟩
  all_goals (rw [GStep.label, hr] at hmem; simp [initiatereader, initiatereaderRule, tag1,
    tag1Rule, acceptreader, acceptreaderRule, accepttag, accepttagRule] at hmem)

/-- `K(t)` is emitted only by `isend`, whose premise is `KU(t)`. -/
theorem k_origin {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {j : Nat} {t : Term} (h : dt.actionAtIdx (GAction.K t) j) :
    KUAt registry dt j t := by
  obtain ⟨hj, hmem, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr h
  have hth : (dt[j]'hj).theory = registry.theory := registry.step_theory htr hj
  obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hmem
  cases ap with
  | K p =>
      have hisend : (dt[j]'hj).lawfulRule = AttackerRules.isend protocolSig := by
        rcases rule_cases registry_split hrule with
          hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | ⟨f, _, _, i, _, hkdt⟩ | hps
        · rcases hb with hr | hr | hr | hr | hr | hr | hr
          · rw [hr] at hap; simp [AttackerRules.fr] at hap
          · rw [hr] at hap; simp [AttackerRules.coerce] at hap
          · rw [hr] at hap; simp [AttackerRules.pub] at hap
          · rw [hr] at hap; simp [AttackerRules.genFresh] at hap
          · exact hr
          · rw [hr] at hap; simp [AttackerRules.irecv] at hap
          · rw [hr] at hap; simp [AttackerRules.iequality] at hap
        · rw [hku] at hap; simp [AttackerRules.kuApplyRule] at hap
        · rw [hkd] at hap; simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at hap
        · rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
        · obtain ⟨s, args, h⟩ := registry_split.action_shape hps hap; cases h
      have ht : t = registry.theory.normTerm ((dt[j]'hj).valuation ⟨0⟩) := by
        rw [GStep.label, hisend] at hmem
        simpa [AttackerRules.isend, AttackerRules.x, AttackerRules.x_id, hth,
          GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
          GActionPattern.eval] using hmem
      refine ⟨s₁, hpre, hprem _ ?_⟩
      rw [GStep.mem_premise, hisend]
      exact ⟨.KU AttackerRules.x, by simp [AttackerRules.isend], by
        simp [AttackerRules.x, AttackerRules.x_id, ht, hth]⟩
  | _ => simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
      GActionPattern.eval] at hev

/-- **`helpingSecrecy`, in the checker's (normalized) reading.** -/
theorem helpingSecrecy_checker : helpingSecrecyFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro k _ i hCreate ⟨j, hK⟩
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent] at hCreate hK
  obtain ⟨hS, hfr⟩ := create_origin htr hCreate
  obtain ⟨kn, hkn⟩ : ∃ kn, registry.theory.normTerm k = .fresh kn := by
    revert hfr; cases registry.theory.normTerm k <;> simp [GTerm.IsFresh]
  rw [hkn] at hS hK
  exact secrecy_invariant htr hfu hS j _ .fresh (.inl (k_origin htr hK))

/-- **`lemma helpingSecrecy[reuse]` of `LAK06.spthy`, modulo xor and the pair projections.** -/
theorem helpingSecrecy_proved : Properties.helpingSecrecy :=
  ModuloTheory.holds_of_checker registry helpingSecrecy_checker

end TamaleanXorExample.LAK06
