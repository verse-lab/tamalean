module

import Tamalean.Core.Proof.Sources.GraphSourceCasesSound
public import Tamalean.Core.Proof.Checker.RedundancyNormal
public import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Core.Proof.Sources.SourceCasesSound

/-!
# A graph source for the traces the criteria keep, from one over every trace

A graph source certified over every trace may have cases that no trace the criteria keep
realizes: over every trace a construction at a symbol of the theory can log the goal's term at
the goal (`exp(x, one)` is `x`), and the criteria's normal construction keeps no trace with such
a step where the term is off the theory's layer, such as a name or a signature.  `certify` reads
the source without those cases (`DefaultGraphSourcesUnderCriteria`) and `certify_all_traces` the
source with them (`DefaultGraphSources`).  One certificate, over every trace, gives both:

* **`GraphSource.ExtendsOn.of_union`**: a source `g` is certified over the traces `NR` keeps where
  a source `u` with the same goal is certified over every trace and, at every use where `g` gives
  cases, `u` gives cases each of which is one of `g`'s there or an extra case that no trace `NR`
  keeps realizes together with the using context.  The extra cases have no binder
  (`Constraint.binderFree`), so they rename safely wherever `g`'s cases do, and the check at the
  use holds for `u` where it holds for `g`.
* **`onLayer_of_constructionAtGoal`**: a case of a source of `KU(q)` whose step at the goal's
  slot is a construction at a symbol of the theory (`ConstructionAtGoal`), realized on a trace
  that normal construction keeps, makes the goal's term a term on the theory's layer: the step
  concludes it.  A name and a signature are not on it, so for the exposure analysis and for the
  keyed origin such cases are extra (`ExposureGraphSound.lean`, `KeyedOriginGraphSound.lean`).

The cases the sources build have no binder (`goalStepCase_binderFree`, `witnessCase_binderFree`),
and the steps a source leaves out are constructions at symbols of the theory where a model's
check says so (`stepsAreTheoryConstructions_spec`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Constraints without a binder -/

/-- **A constraint without a binder renames safely**, whatever the renaming. -/
theorem Constraint.renameSafe_of_binderFree {T : GTheory Sig}
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} {known : List TermMetaId}
    {c : Constraint Sig} (h : c.binderFree = true) : c.renameSafe T σ ρ known = true := by
  cases c with
  | formula φ =>
      cases φ with
      | atom _ _ => rfl
      | _ => simp [Constraint.binderFree] at h
  | irreducible _ => simp [Constraint.binderFree] at h
  | irreducibleAC _ => simp [Constraint.binderFree] at h
  | _ => rfl

/-- A node's body has no binder. -/
theorem nodeBody_binderFree {n : Node Sig} {p : TimeMetaId} :
    ∀ c ∈ nodeBody n p, c.binderFree = true := by
  intro c hc
  simp only [nodeBody, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl

/-- The exploitation of a premise has no binder. -/
theorem exploitAt_binderFree (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {s : TimeMetaId} {base : Nat} {P : GFactPattern Sig} {l : Nat} :
    ∀ c ∈ exploitAt registry s base P l, c.binderFree = true := by
  intro c hc
  cases P <;> simp only [exploitAt] at hc
  all_goals first
    | (cases hc)
    | (split at hc
       · first
          | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
             rcases hc with rfl | rfl <;> rfl)
          | (rcases List.mem_append.mp hc with hc | hc
             · exact nodeBody_binderFree c hc
             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
               rcases hc with rfl | rfl | rfl <;> rfl)
       · cases hc)

/-- A node's body with its premises exploited has no binder. -/
theorem withExploit_nodeBody_binderFree (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] {n : Node Sig} {s : TimeMetaId} {base : Nat} :
    ∀ c ∈ withExploit registry (nodeBody n s) base, c.binderFree = true := by
  have he : withExploit registry (nodeBody n s) base =
      nodeBody n s ++ exploitPremises registry n s base := rfl
  intro c hc
  rw [he] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact nodeBody_binderFree c hc
  · simp only [exploitPremises, List.mem_flatMap] at hc
    obtain ⟨_, -, hc⟩ := hc
    exact exploitAt_binderFree registry c hc

/-- The equation of a step at the goal has no binder. -/
theorem goalStepEquations_binderFree {q p : Sig.GTermPattern} {off : Nat} :
    ∀ c ∈ goalStepEquations q p off, c.binderFree = true := by
  intro c hc
  unfold goalStepEquations at hc
  split at hc
  · cases hc
  · simp only [List.mem_singleton] at hc
    subst hc
    rfl

/-- The step at the goal has no binder. -/
theorem goalStepCase_binderFree (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {q p : Sig.GTermPattern} {R : GLawfulProtocolRule Sig} {off base : Nat} :
    ∀ c ∈ goalStepCase registry q p R off base, c.binderFree = true := by
  intro c hc
  unfold goalStepCase at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact withExploit_nodeBody_binderFree registry c hc
  · exact goalStepEquations_binderFree c hc

/-- A witness has no binder. -/
theorem witnessCase_binderFree (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {R : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern} {s : TimeMetaId}
    {base : Nat} : ∀ c ∈ witnessCase registry R θ s base, c.binderFree = true := by
  intro c hc
  unfold witnessCase at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact withExploit_nodeBody_binderFree registry c hc
  · simp only [List.mem_singleton] at hc
    subst hc
    rfl

/-! ## The certificate of the part for the criteria -/

/-- **The goal holds at the use** where it occurs in a context that holds (`GraphSource.goalAt`). -/
theorem GraphSource.goal_holds_of_goalAt {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {g : GraphSource Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {u : EntryUse Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) (h : g.goalAt registry ctx u = true) :
    ∀ c ∈ g.goal,
      c.holds registry dt (fun m => (u.termOf m).eval tv) (fun x => iv (u.slotOf x)) π :=
  (goal_holds_at_use_of_found (fun c => c.foundInCtx ctx)
    (fun _ h => Constraint.foundInCtx_holds henv h) h).2

/-- Two sources with one goal rename a case alike at a use. -/
theorem GraphSource.caseAt_eq_of_goal {g u : GraphSource Sig} (h : u.goal = g.goal)
    (T : GTheory Sig) : u.caseAt T = g.caseAt T := by
  funext next ctx e leaf
  simp only [GraphSource.caseAt, GraphSource.renameAt, h]

/-- **The part of a source for the traces `NR` keeps is certified over them**: `u`, certified over
every trace, has `g`'s goal; at every use where `g` gives the cases `cs`, `u` gives cases each of
which is one of `cs` or an extra case (`extra`); the extra cases have no binder; and no extra case
holds, with the using context, on a valid trace `NR` keeps, where the goal occurs in the context.
Then at a use where the check holds for `g`, it holds for `u`, whose case in the extending form
is no extra one, and so one of `g`'s. -/
theorem GraphSource.ExtendsOn.of_union {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} {g u : GraphSource Sig}
    (extra : EntryUse Sig → Ctx Sig → Ctx Sig → Prop)
    (hU : u.ExtendsOn registry fun _ => True) (hgoal : u.goal = g.goal)
    (hcases : ∀ e ctx cs, g.cases e ctx = some cs →
      ∃ cs', u.cases e ctx = some cs' ∧ ∀ c ∈ cs', c ∈ cs ∨ extra e ctx c)
    (hsafe : ∀ e ctx c, extra e ctx c → ∀ x ∈ c, x.binderFree = true)
    (hX : ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
      ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
      ∀ {next : Supply} {ctx : Ctx Sig} {e : EntryUse Sig} {c : Ctx Sig}, extra e ctx c →
      g.goalAt registry ctx e = true →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ (g.caseAt registry.theory next ctx e c).2, x.holds registry dt tv iv π) →
          False) :
    g.ExtendsOn registry NR := by
  intro dt hv hn π hπ next ctx hnext e cs hcs happ tv iv henv
  obtain ⟨cs', hcs', hsplit⟩ := hcases e ctx cs hcs
  unfold GraphSource.appliesAt at happ
  simp only [Bool.and_eq_true] at happ
  obtain ⟨⟨hgoalAt, hbelow⟩, hsafeg⟩ := happ
  -- the check at the use holds for `u`: its goal is `g`'s, and its extra cases have no binder
  have happ' : u.appliesAt registry next ctx e cs' = true := by
    have hga : u.goalAt registry ctx e = g.goalAt registry ctx e := by
      simp only [GraphSource.goalAt, GraphSource.normalMetas, hgoal]
    have hub : u.useBelow next e = g.useBelow next e := by
      simp only [GraphSource.useBelow, hgoal]
    have hus : u.casesSafe registry.theory next e cs' = true := by
      unfold GraphSource.casesSafe at hsafeg ⊢
      rw [List.all_eq_true] at hsafeg ⊢
      intro c hc
      rcases hsplit c hc with hc | hc
      · have := hsafeg c hc
        simpa only [GraphSource.normalMetas, hgoal] using this
      · rw [List.all_eq_true]
        exact fun x hx => Constraint.renameSafe_of_binderFree (hsafe e ctx c hc x hx)
    unfold GraphSource.appliesAt
    rw [hga, hub, hus, hgoalAt, hbelow]
    rfl
  obtain ⟨c, hc, hext⟩ := hU hv trivial hπ hnext hcs' happ' henv
  rw [GraphSource.caseAt_eq_of_goal hgoal registry.theory] at hext
  rcases hsplit c hc with hc | hc
  · exact ⟨c, hc, hext⟩
  · exfalso
    obtain ⟨-, -, -, tv', iv', -, -, hall⟩ := hext
    exact hX hv hn hπ hc hgoalAt hall

/-! ## A construction at the goal -/

/-- **A case whose step at the goal's slot `#0` is a construction at a symbol of `inT`**: a node
there of the construction rule of `f`, for `f` of `inT`. -/
def ConstructionAtGoal (inT : Sig.FunSym → Bool) (c : Ctx Sig) : Prop :=
  ∃ f n, inT f = true ∧ n.rule.rule = AttackerRules.kuApplyRule Sig f ∧ Constraint.node ⟨0⟩ n ∈ c

/-- The goal of a `KU` source has the one slot `#0`, below its ceiling. -/
theorem ctxSlotCeil_kuGoal (q : Sig.GTermPattern) : ctxSlotCeil (kuGoal q) = 1 := by
  simp [ctxSlotCeil, kuGoal, timeMetas_observed']

/-- **A construction at the goal concludes the goal's term, on the theory's layer**, on a trace
that normal construction keeps: where a case of a source of `KU(q)` at `#0` has a construction at
a symbol of the theory at `#0`, and the case holds with the using context, where the goal
occurs, the step at the use's slot logs the goal's term, which it then concludes, on the layer. -/
theorem onLayer_of_constructionAtGoal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {inT : Sig.FunSym → Bool} {q : Sig.GTermPattern} {g : GraphSource Sig}
    (hgoal : g.goal = kuGoal q) {dt : GDetailedTrace Sig}
    (hn : normalConstructionCriterion inT dt) {next : Supply} {ctx : Ctx Sig} {e : EntryUse Sig}
    {c : Ctx Sig} (hc : ConstructionAtGoal inT c) (hgoalAt : g.goalAt registry ctx e = true)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hall : ∀ x ∈ (g.caseAt registry.theory next ctx e c).2, x.holds registry dt tv iv π) :
    onLayer inT (registry.theory.normTerm (q.eval fun m => (e.termOf m).eval tv)) = true := by
  obtain ⟨f, n, hf, hrule, hnode⟩ := hc
  unfold GraphSource.caseAt at hall
  -- the context holds: it is the end of the case
  have henv : ∀ x ∈ ctx, x.holds registry dt tv iv π := Supply.case_holds_ctx hall
  -- the goal at the use: the step at the use's slot logs the goal's term
  have hobs := GraphSource.goal_holds_of_goalAt henv hgoalAt _
    (by rw [hgoal]; exact List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    KnowledgeInvariant.evalT_actKU] at hobs
  obtain ⟨hi, hL⟩ := hobs
  -- the case's node at the goal's slot, renamed to the use's slot
  have hnode' : g.renameAt next e (.node ⟨0⟩ n) ∈
      (c.map (g.renameAt next e)).filter fun x => !(g.goal.map (g.renameAt next e)).contains x := by
    refine List.mem_filter.mpr ⟨List.mem_map_of_mem hnode, ?_⟩
    simp [hgoal, kuGoal, GraphSource.renameAt, Constraint.rename, Constraint.observed]
  have hh := Supply.case_holds_new hall _ hnode'
  have hslot : useSlots e.slotOf (ctxSlotCeil g.goal) next.slot ⟨0⟩ = e.slotOf ⟨0⟩ := by
    simp [useSlots, hgoal, ctxSlotCeil_kuGoal]
  simp only [GraphSource.renameAt, Constraint.rename, hslot, Constraint.holds] at hh
  obtain ⟨hi', hR, -⟩ := hh
  -- the step is a construction at `f`, whose label is the `KU` it concludes
  have hr : (dt[iv (e.slotOf ⟨0⟩)]'hi).lawfulRule.rule = AttackerRules.kuApplyRule Sig f := by
    rw [hR]
    exact hrule
  have hconcl : GFact.KU (registry.theory.normTerm (q.eval fun m => (e.termOf m).eval tv)) ∈
      (dt[iv (e.slotOf ⟨0⟩)]'hi).conclusion := by
    have hl := (construction_mem_label hr).mp hL
    rw [construction_mem_conclusion hr]
    rw [GAction.KU.injEq] at hl
    rw [hl]
  exact hn _ (List.getElem_mem hi) f hf hr _ hconcl

/-! ## The steps a source leaves out -/

/-- **What a model's check says**: every step `keep` keeps at the goal is an action `KU(f(…))` of
the construction rule of `f`, for `f` of `inT`. -/
theorem stepsAreTheoryConstructions_spec {registry : GRuleRegistry Sig}
    {keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool} {inT : Sig.FunSym → Bool}
    (h : stepsAreTheoryConstructions registry keep inT = true)
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} (hst : st ∈ goalSteps registry keep) :
    ∃ f ps, st.2 = .func f ps ∧ inT f = true ∧ st.1.rule = AttackerRules.kuApplyRule Sig f := by
  have := List.all_eq_true.mp h st hst
  obtain ⟨R, p⟩ := st
  cases p with
  | func f ps =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨f, ps, rfl, this.1, this.2⟩
  | _ => simp at this

/-- A step at the goal is one its test keeps. -/
theorem keep_of_mem_goalSteps {registry : GRuleRegistry Sig}
    {keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool}
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} (hst : st ∈ goalSteps registry keep) :
    keep st.1 st.2 = true := by
  simp only [goalSteps, List.mem_flatMap, List.mem_filterMap] at hst
  obtain ⟨R, -, A, -, hst⟩ := hst
  cases A with
  | KU p =>
      simp only at hst
      split at hst
      · rename_i hk
        cases hst
        exact hk
      · cases hst
  | _ => cases hst

/-- **A step one test keeps is among another's steps** where the other keeps it too. -/
theorem mem_goalSteps_of_keep {registry : GRuleRegistry Sig}
    {keep keep' : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool}
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} (hst : st ∈ goalSteps registry keep)
    (hk : keep' st.1 st.2 = true) : st ∈ goalSteps registry keep' := by
  simp only [goalSteps, List.mem_flatMap, List.mem_filterMap] at hst ⊢
  obtain ⟨R, hR, A, hA, hst⟩ := hst
  refine ⟨R, hR, A, hA, ?_⟩
  cases A with
  | KU p =>
      simp only at hst ⊢
      split at hst
      · cases hst
        simp only at hk
        simp [hk]
      · cases hst
  | _ => cases hst

/-- **A case whose step at the goal is a construction a model's check names**: the step at the goal
of a step that `keep` keeps, where every such step is a construction at a symbol of `inT`. -/
theorem constructionAtGoal_of_goalStep {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool} {inT : Sig.FunSym → Bool}
    (h : stepsAreTheoryConstructions registry keep inT = true)
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} (hst : st ∈ goalSteps registry keep)
    {q : Sig.GTermPattern} {off base : Nat} {rest : Ctx Sig} :
    ConstructionAtGoal inT (goalStepCase registry q st.2 st.1 off base ++ rest) := by
  obtain ⟨f, -, -, hf, hr⟩ := stepsAreTheoryConstructions_spec h hst
  refine ⟨f, Node.ofSubst st.1 (goalStepSubst q st.2 off), hf, hr, ?_⟩
  exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

end Tamalean.Core.Refutation.Checker
