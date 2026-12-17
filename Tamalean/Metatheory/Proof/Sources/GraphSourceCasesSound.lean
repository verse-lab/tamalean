module

public import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
import Tamalean.Metatheory.Proof.Checker.ExploitSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Metatheory.Proof.Sources.GraphSourcesSound
import Tamalean.Metatheory.Proof.Checker.RenameSound
import Tamalean.Metatheory.Proof.Sources.TraceFacts
public import Mathlib.Data.List.GetD

/-!
# The cases of a graph source that an invariant proves: the proofs

**Covering on the goal's names** (`GraphSource.GoalCoversOn`): where the source gives cases at a
use, in a context that holds, and the goal holds under the use's values for its names, one of the
cases holds under valuations that give the goal's names those values.  That is what an invariant
proves of a source: it finds the steps a case names, on the goal's names and the case's local
ones.  It gives the source's certificate (`GraphSource.extendsOn_of_goalCoversOn`): the renaming
lemma puts the case on the using context (`leaf_rename_holds`), as for a table entry
(`SourceEntry.covers_of_goal`).

**The parts of a case**, each as a node with its agreement:

* the step that logs a `KU` (`kuStep_origin`): a rule of the registry with an action `KU p` whose
  instance is the logged term;
* the step at the goal (`goalStepCase_holds`): that rule's node at `#0`, with its side conditions
  and actions by the substitution lemma (`nodeBody_holds_of_builtBefore`), its premises exploited
  (`withExploit_extends`), and the equation of the goal's term with the action's pattern;
* a witness before the goal (`witnessCase_holds`): the node of a step the invariant found, likewise.

Each part's slots are its node's and those from its base of exploitation up
(`withExploit_nodeBody_slot`), so the parts are put together at disjoint slots.  The code they
are about is in `GraphSourceCases.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Covering on the goal's names -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A graph source covers its goal on the goal's names**, over the valid traces `NR` keeps:
where it gives the cases `cs` at the use `u` in a context that holds under `tv`, `iv`, with a
provider assignment of the trace, and the goal holds under the use's values for its names (the
use's pattern for each metavariable, under `tv`, and the use's slot for each slot, under `iv`),
one of the cases holds under valuations that agree with those on the goal's names. -/
def GraphSource.GoalCoversOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (NR : GDetailedTrace Sig → Prop) (g : GraphSource Sig) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
    ∀ {ctx : Ctx Sig} {u : EntryUse Sig} {cs : List (Ctx Sig)}, g.cases u ctx = some cs →
    ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
      (∀ c ∈ ctx, c.holds registry dt tv iv π) →
      (∀ c ∈ g.goal, c.holds registry dt (fun m => (u.termOf m).eval tv)
        (fun x => iv (u.slotOf x)) π) →
      ∃ c ∈ cs, ∃ tv' iv',
        (∀ m : TermMetaId, m.val < ctxTermCeil g.goal → tv' m = (u.termOf m).eval tv) ∧
        (∀ x : TimeMetaId, x.val < ctxSlotCeil g.goal → iv' x = iv (u.slotOf x)) ∧
        ∀ d ∈ c, d.holds registry dt tv' iv' π

/-- **A source that covers its goal on the goal's names is certified** (`GraphSource.ExtendsOn`):
where the check at a use holds, the goal is found in the using context (a node among its nodes,
the rest in its expansion), so it holds at the use (`goal_holds_at_use_of_found`); a case holds on
the goal's names; and the renaming lemma puts it on the using context, under valuations that
agree with the context's below its supply (`leaf_rename_holds`), as for a table entry
(`SourceEntry.covers_of_goal`). -/
theorem GraphSource.extendsOn_of_goalCoversOn {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [E : RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop} {g : GraphSource Sig}
    (h : g.GoalCoversOn registry NR) : g.ExtendsOn registry NR := by
  intro dt hv hn π hπ next ctx hnext u cs hcs happ tv iv henv
  simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
  obtain ⟨⟨hgoalAt, hbelow⟩, hsafe⟩ := happ
  obtain ⟨hknown, hgoal⟩ := goal_holds_at_use_of_found henv
    (fun c => c.foundInCtx ctx)
    (fun _ h => Constraint.foundInCtx_holds henv h) hgoalAt
  obtain ⟨c, hc, tv', iv', htv, hiv, hholds⟩ := h hv hn hπ hcs henv hgoal
  -- the use is below the supply
  simp only [GraphSource.useBelow, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbelow
  have hθ : ∀ m : TermMetaId, m.val < ctxTermCeil g.goal →
      ∀ y ∈ (u.termOf m).metas, y.val < next.term := fun m hm y hy => hbelow.1 m.val hm y hy
  have hς : ∀ x : TimeMetaId, x.val < ctxSlotCeil g.goal → (u.slotOf x).val < next.slot :=
    fun x hx => hbelow.2 x.val hx
  -- the case leaves out the goal's constraints, renamed; the others are safe to rename
  have hsafe' : ∀ d ∈ c.filter (fun d => !g.goal.contains d), d.renameSafe registry.theory
      (useSubst u.termOf (goalMetas g.goal) next.term)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot)
      (knownMetasAt g.goal ctx u.termOf) = true := fun d hd => by
    obtain ⟨hd, hng⟩ := List.mem_filter.mp hd
    have h := List.all_eq_true.mp (List.all_eq_true.mp hsafe c hc) d hd
    have hng' : d ∉ g.goal := by simpa using hng
    simpa [hng'] using h
  -- the case, renamed, holds together with the using context
  obtain ⟨tvU, ivU, htvU, hivU, hall⟩ :=
    leaf_rename_holds henv hnext.1 hnext.2 (fun m hm => hθ m (lt_ctxTermCeil_of_mem_goalMetas hm))
      hς (fun m hm => htv m (lt_ctxTermCeil_of_mem_goalMetas hm)) hiv
      (fun d hd => hholds d (List.mem_filter.mp hd).1)
      (fun m hm _ => (hknown m hm).2) hsafe'
  refine ⟨c, hc, CaseExtends.of_agree hnext ⟨tvU, ivU, htvU, hivU, fun x hx => hall x ?_⟩⟩
  rcases List.mem_append.mp hx with hx | hx
  · -- a record of an opened existential stays behind: the case is a part of the renamed leaf
    obtain ⟨hx₁, hx₂⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true] at hx₂
    exact List.mem_append_left _ (mem_map_filter_of_mem_filter_map
      (List.mem_filter.mpr ⟨hx₁, hx₂.1⟩))
  · exact List.mem_append_right _ hx

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The slots of a node's body and of its exploitation -/

theorem timeMetas_observed' (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).timeMetas = [s] := by
  simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

theorem termMetas_observed' (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).termMetas = A.metas := by
  simp [Constraint.observed, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.termMetas]

/-- **The goal of a `KU` source names the metavariables of its term**: a metavariable below its
ceiling is below a bound above every metavariable of the term. -/
theorem lt_of_lt_ctxTermCeil_kuGoal {q : Sig.GTermPattern} {b : Nat}
    (h : ∀ m ∈ q.metas, m.val < b) {x : TermMetaId} (hx : x.val < ctxTermCeil (kuGoal q)) :
    x.val < b :=
  Nat.lt_of_lt_of_le hx (ctxTermCeil_le_of fun c hc m hm => by
    simp only [kuGoal, List.mem_singleton] at hc
    subst hc
    rw [termMetas_observed', GActionPattern.metas_KU] at hm
    exact h m hm)

/-- **The goal of a `KU` source has the one slot `#0`.** -/
theorem eq_of_lt_ctxSlotCeil_kuGoal {q : Sig.GTermPattern} {x : TimeMetaId}
    (hx : x.val < ctxSlotCeil (kuGoal q)) : x = ⟨0⟩ := by
  have hle : ctxSlotCeil (kuGoal q) ≤ 1 := ctxSlotCeil_le_of fun c hc s hs => by
    simp only [kuGoal, List.mem_singleton] at hc
    subst hc
    rw [timeMetas_observed', List.mem_singleton] at hs
    subst hs
    decide
  obtain ⟨v⟩ := x
  have hv : v = 0 := by
    have := Nat.lt_of_lt_of_le hx hle
    simp only at this
    omega
  subst hv
  rfl

theorem timeMetas_ltIdx' (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).timeMetas = [s, t] := by
  simp [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

/-- Every constraint of a node's body is at the node's slot. -/
theorem nodeBody_slot {n : Node Sig} {p : TimeMetaId} {c : Constraint Sig}
    (hc : c ∈ nodeBody n p) {x : TimeMetaId} (hx : x ∈ c.timeMetas) : x = p := by
  simp only [nodeBody, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩
  · simpa [Constraint.timeMetas] using hx
  · simp [Constraint.timeMetas] at hx
  · rwa [timeMetas_observed', List.mem_singleton] at hx

/-- The slots the exploitation of the premise at position `l` mentions: the node's, and the two
fresh slots of the position. -/
theorem exploitAt_slot (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {s : TimeMetaId} {base : Nat} {P : GFactPattern Sig} {l : Nat} {c : Constraint Sig}
    (hc : c ∈ exploitAt registry s base P l) {x : TimeMetaId} (hx : x ∈ c.timeMetas) :
    x = s ∨ (base + 2 * l ≤ x.val ∧ x.val ≤ base + 2 * l + 1) := by
  cases P <;> simp only [exploitAt] at hc
  all_goals first
    | (cases hc)
    | (split at hc
       · first
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
             rcases hc with rfl | rfl
             · rw [timeMetas_observed', List.mem_singleton] at hx
               subst hx
               exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩
             · rw [timeMetas_ltIdx'] at hx
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl
               · exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩
               · exact .inl rfl)
          | (rcases List.mem_append.mp hc with hc | hc
             · rw [nodeBody_slot hc hx]
               exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
               rcases hc with rfl | rfl | rfl
               · simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil,
                   or_false] at hx
                 rcases hx with rfl | rfl
                 · exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩
                 · exact .inl rfl
               · rw [timeMetas_observed', List.mem_singleton] at hx
                 subst hx
                 exact .inr ⟨Nat.le_succ _, Nat.le_refl _⟩
               · rw [timeMetas_ltIdx'] at hx
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                 rcases hx with rfl | rfl
                 · exact .inr ⟨Nat.le_succ _, Nat.le_refl _⟩
                 · exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩)
          | (rcases List.mem_append.mp hc with hc | hc
             · rw [nodeBody_slot hc hx]
               exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
               subst hc
               simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hx
               rcases hx with rfl | rfl
               · exact .inr ⟨Nat.le_refl _, Nat.le_succ _⟩
               · exact .inl rfl)
       · cases hc)

/-- **The slots of a node's body with its premises exploited**: the node's, and those from the
base of the exploitation up to two per premise. -/
theorem withExploit_nodeBody_slot (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {n : Node Sig} {s : TimeMetaId} {base : Nat} {c : Constraint Sig}
    (hc : c ∈ withExploit registry (nodeBody n s) base) {x : TimeMetaId}
    (hx : x ∈ c.timeMetas) :
    x = s ∨ (base ≤ x.val ∧ x.val < base + 2 * n.rule.rule.premises.length) := by
  have he : withExploit registry (nodeBody n s) base =
      nodeBody n s ++ exploitPremises registry n s base := rfl
  rw [he] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact .inl (nodeBody_slot hc hx)
  · simp only [exploitPremises, List.mem_flatMap] at hc
    obtain ⟨⟨P, l⟩, hPl, hc⟩ := hc
    have hl : l < n.rule.rule.premises.length := by
      have h := List.mk_mem_zipIdx_iff_getElem?.mp hPl
      have : l < n.premises.length := (List.getElem?_eq_some_iff.mp h).1
      simpa [Node.premises] using this
    rcases exploitAt_slot registry hc hx with h | ⟨h₁, h₂⟩
    · exact .inl h
    · exact .inr ⟨by omega, by omega⟩

/-! ## The step that logs a `KU` -/

/-- **The step that logs `KU v`**, on a valid trace: a step of a rule of the registry, under the
registry's theory, whose side conditions hold, with an action `KU p` whose instance is `v`. -/
theorem kuStep_origin {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {v : Sig.GTerm} {i : Nat}
    (h : dt.actionAtIdx (GAction.KU v) i) :
    ∃ hi : i < dt.length, (dt[i]'hi).lawfulRule ∈ registry.rules ∧
      (dt[i]'hi).sideConditionsHold ∧ (dt[i]'hi).theory = registry.theory ∧
      ∃ p, GActionPattern.KU p ∈ (dt[i]'hi).lawfulRule.rule.actions ∧
        registry.theory.normTerm (p.eval (dt[i]'hi).valuation) = v := by
  obtain ⟨hi, hL, hrule, hside, -⟩ := actionAtIdx_origin htr h
  have hT := registry.step_theory htr hi
  rw [GStep.mem_label] at hL
  obtain ⟨ap, hap, hev⟩ := hL
  rw [hT] at hev
  cases ap with
  | KU p =>
      rw [evalT_actKU, GAction.KU.injEq] at hev
      exact ⟨hi, hrule, hside, hT, p, hap, hev⟩
  | Fresh _ | K _ | ProtoAction _ _ =>
      simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval,
        GAction.mapTerms] at hev

/-- **A logged `KU` is attacker knowledge right after its step**, on a valid trace of a registry
that concludes every `KU` it logs (`RegistryEvidence.kuConcluded`). -/
theorem kuLogged_known {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (hkc : E.kuConcluded = true) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {v : Sig.GTerm} {i : Nat} (h : dt.actionAtIdx (GAction.KU v) i) :
    ∃ s, GSteps registry initialState (dt.take (i + 1)) s ∧ GFact.KU v ∈ s := by
  obtain ⟨hi, hrule, -, hT, p, hp, hv⟩ := kuStep_origin htr h
  have hc := E.kuConcluded_sound hkc _ hrule p hp
  exact avail_after htr hi (GStep.mem_conclusion.mpr ⟨.KU p, hc, by rw [hT, evalT_KU, hv]⟩)

/-! ## The step at the goal -/

/-- **The instance of a step at the goal agrees with the step**: where the pattern `p` of the
rule `R` has, under the step's valuation `ρ`, the normal form of `q` under `tv`, and `tv` gives
`ρ`'s value to each local metavariable `?(off + x)` of a parameter `x`, the instance
`goalStepSubst q p off` agrees with `ρ` at every parameter, up to the normalizer. -/
theorem goalStepSubst_agree (T : GTheory Sig) {q p : Sig.GTermPattern}
    {R : GLawfulProtocolRule Sig} {off : Nat} {tv ρ : Sig.TermValuation}
    (hq : T.normTerm (p.eval ρ) = T.normTerm (q.eval tv))
    (hloc : ∀ x ∈ R.rule.params, tv ⟨off + x.val⟩ = ρ x) :
    ∀ x ∈ R.rule.params, T.normTerm (ρ x) = T.normTerm ((goalStepSubst q p off x).eval tv) := by
  intro x hx
  cases p with
  | metaVar y =>
      by_cases hxy : x = y
      · subst hxy
        simp only [goalStepSubst, ↓reduceIte]
        simpa using hq
      · simp only [goalStepSubst, hxy, ↓reduceIte, GTermPattern.eval_metaVar]
        rw [hloc x hx]
  | fresh _ | const _ | func _ _ =>
      simp only [goalStepSubst, GTermPattern.eval_metaVar]
      rw [hloc x hx]

/-- **The equation of a step at the goal holds**: where every metavariable of the pattern `p` is a
parameter of the rule `R`, `p` has, under the step's valuation `ρ`, the normal form of `q` under
`tv`, and `tv` gives `ρ`'s value to each local metavariable `?(off + x)` of a parameter `x`. -/
theorem goalStepEquations_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} {q p : Sig.GTermPattern} {R : GLawfulProtocolRule Sig} {off : Nat}
    {tv ρ : Sig.TermValuation} (iv : TimeValuation)
    (hmetas : ∀ x ∈ p.metas, x ∈ R.rule.params)
    (hq : registry.theory.normTerm (p.eval ρ) = registry.theory.normTerm (q.eval tv))
    (hloc : ∀ x ∈ R.rule.params, tv ⟨off + x.val⟩ = ρ x) :
    ∀ c ∈ goalStepEquations q p off, c.holds registry dt tv iv π := by
  intro c hc
  cases p with
  | metaVar _ => simp [goalStepEquations] at hc
  | fresh _ | const _ | func _ _ =>
      simp only [goalStepEquations, List.mem_singleton] at hc
      subst hc
      simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        GTheory.TermEq]
      rw [GTermPattern.eval_subst, ← hq]
      refine congrArg registry.theory.normTerm (GTermPattern.eval_congr _ fun x hx => ?_).symm
      simp only [goalStepSubst, GTermPattern.eval_metaVar]
      exact hloc x (hmetas x hx)

/-- **The step at the goal holds**: where the step at `iv #0` fires the rule `R` with the action
`KU p`, whose instance is that of `q` under `tv`, and `tv` gives the step's value to each local
metavariable `?(off + x)` of a parameter `x`, the step's node, its side conditions and actions
hold, its premises' exploitation holds under an extension of `iv` at the slots from `base` on, and
so does the equation of `q` with the action's pattern. -/
theorem goalStepCase_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {q p : Sig.GTermPattern} {R : GLawfulProtocolRule Sig} {off base : Nat} (hbase : 0 < base)
    {tv : Sig.TermValuation} {iv : TimeValuation} {i : Nat} (hi : i < dt.length)
    (hs : iv ⟨0⟩ = i) (hrule : (dt[i]'hi).lawfulRule = R)
    (hT : (dt[i]'hi).theory = registry.theory) (hside : (dt[i]'hi).sideConditionsHold)
    (hp : GActionPattern.KU p ∈ R.rule.actions)
    (hq : registry.theory.normTerm (p.eval (dt[i]'hi).valuation) =
      registry.theory.normTerm (q.eval tv))
    (hloc : ∀ x ∈ R.rule.params, tv ⟨off + x.val⟩ = (dt[i]'hi).valuation x) :
    ∃ iv' : TimeValuation, (∀ x : TimeMetaId, x.val < base → iv' x = iv x) ∧
      ∀ c ∈ goalStepCase registry q p R off base, c.holds registry dt tv iv' π := by
  -- the instance at every parameter is the step's value, up to the normalizer
  have hag' : ∀ x ∈ (Node.ofSubst R (goalStepSubst q p off)).rule.rule.params,
      registry.theory.normTerm ((dt[i]'hi).valuation x) =
        registry.theory.normTerm (((Node.ofSubst R (goalStepSubst q p off)).σ x).eval tv) := by
    intro x hx
    rw [Node.ofSubst_σ (lr := R) hx]
    exact goalStepSubst_agree registry.theory hq hloc x hx
  -- the node, its side conditions and actions
  have hbody := nodeBody_holds_of_builtBefore (π := π) (iv := iv) (s := ⟨0⟩) hi hs hT hside
    hrule hag'
  -- its premises exploited, from `base` on
  obtain ⟨iv', hbelow, hex⟩ := withExploit_extends registry htr hπ hbody
    (fun c hc x hx => by rw [nodeBody_slot hc hx]; exact hbase)
  refine ⟨iv', hbelow, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hex c hc
  · -- the equation of `q` with the action's pattern, where that is no metavariable
    exact goalStepEquations_holds registry iv' (Node.mem_params_of_action (n := ⟨R, []⟩) hp) hq
      hloc c hc

/-! ## A witness before the goal -/

/-- **A witness holds**: where the step at `iv s`, before the step at `iv #0`, fires the rule `R`
with values that agree with the instance `θ` under `tv`, up to the normalizer, the node of `R` at
`s`, its side conditions and actions, and the ordering before `#0` hold, and its premises'
exploitation holds under an extension of `iv` at the slots from `base` on. -/
theorem witnessCase_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {R : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern} {s : TimeMetaId}
    {base : Nat} (hs : s.val < base) (h0 : 0 < base) {tv : Sig.TermValuation}
    {iv : TimeValuation} {i : Nat} (hi : i < dt.length) (his : iv s = i)
    (hlt : i < iv ⟨0⟩) (hrule : (dt[i]'hi).lawfulRule = R)
    (hT : (dt[i]'hi).theory = registry.theory) (hside : (dt[i]'hi).sideConditionsHold)
    (hag : ∀ x ∈ R.rule.params, registry.theory.normTerm ((dt[i]'hi).valuation x) =
      registry.theory.normTerm ((θ x).eval tv)) :
    ∃ iv' : TimeValuation, (∀ x : TimeMetaId, x.val < base → iv' x = iv x) ∧
      ∀ c ∈ witnessCase registry R θ s base, c.holds registry dt tv iv' π := by
  have hag' : ∀ x ∈ (Node.ofSubst R θ).rule.rule.params,
      registry.theory.normTerm ((dt[i]'hi).valuation x) =
        registry.theory.normTerm (((Node.ofSubst R θ).σ x).eval tv) := by
    intro x hx
    rw [Node.ofSubst_σ (lr := R) hx]
    exact hag x hx
  have hbody := nodeBody_holds_of_builtBefore (π := π) (iv := iv) (s := s) hi his hT hside hrule
    hag'
  obtain ⟨iv', hbelow, hex⟩ := withExploit_extends registry htr hπ hbody
    (fun c hc x hx => by rw [nodeBody_slot hc hx]; exact hs)
  refine ⟨iv', hbelow, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hex c hc
  · simp only [List.mem_singleton] at hc
    subst hc
    simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    rw [hbelow s hs, hbelow ⟨0⟩ h0, his]
    exact hlt

/-- The slots of a witness: its node's, those of its exploitation from `base` up to two per
premise of its rule, and the goal's `#0`. -/
theorem witnessCase_slot (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {R : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern} {s : TimeMetaId}
    {base : Nat} {c : Constraint Sig} (hc : c ∈ witnessCase registry R θ s base)
    {x : TimeMetaId} (hx : x ∈ c.timeMetas) :
    x = s ∨ x = ⟨0⟩ ∨ (base ≤ x.val ∧ x.val < base + 2 * R.rule.premises.length) := by
  rcases List.mem_append.mp hc with hc | hc
  · rcases withExploit_nodeBody_slot registry hc hx with h | h
    · exact .inl h
    · exact .inr (.inr (by simpa [Node.ofSubst] using h))
  · simp only [List.mem_singleton] at hc
    subst hc
    rw [timeMetas_ltIdx'] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)

end Tamalean.Metatheory.Refutation.Checker
