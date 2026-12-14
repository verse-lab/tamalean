module

public import Tamalean.Engine.Proof.Checker.RedundancyPatterns
public import Tamalean.Core.NonRedundant.Redundancy
public import Tamalean.Core.Normalized.Origination
public import Tamalean.Core.Proof.Constraints.OpenEqualitySound
public import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Normalized.NodeNormalSound

/-!
# Forbidden patterns for the three criterion shapes

A criterion contributes forbidden patterns to the checker over non-redundant traces
(`RedundancyCriteria.patterns`, used by `checkCloserR`): decidable properties of a refutation
context that no trace meeting the criteria realizes.  Their soundness is a statement about
realized contexts; the constructors here reduce it to a statement about steps, in the shapes the
criteria come in (`TraceSurgery.lean`):

* `ForbiddenPattern.ofStep`, for a criterion on single steps (`StepLocal`): the context names a
  step (a node at `j`) whose rule, with the premises its nodes at the same slot take from the
  state and their conclusions, has a shape the criterion rules out;
  `ForbiddenPattern.ofStepResolved` is the same for a shape that reads terms after the context's
  definitions;
* `ForbiddenPattern.ofFact`, for a fact no reachable state of a non-redundant trace holds: a node of
  the context has it as a premise, in the state before its step; `ForbiddenPattern.ofFactResolved`,
  for a fact no step of a non-redundant trace concludes: a node has it as a premise or as a
  conclusion, and the shape reads the fact's terms after the context's definitions, with the
  context's public-sorted metavariables;
* `ForbiddenPattern.ofLoggedResolved`, for a criterion on what single steps log: the context
  names a step and logs at its slot the `KU` of a term (`KU t @ #j`) that the criterion rules
  out for a step of that rule; the shape reads the term after the context's definitions, and the
  terms its equations equate it with, and is told which terms the context sorts;
* `ForbiddenPattern.ofPair`, for a criterion on ordered pairs of steps (`PairwiseOrdered`): two
  named steps of shapes the criterion rules out, at slots the context orders (`ltIdx i j`);
* `ForbiddenPattern.ofNode`, for a criterion on single steps that reads the argument at a
  position of the step's rule: the context has a node (`node j n`) of a shape the criterion
  rules out; the shape reads the node's instance after the context's definitions, and is told
  which terms the context sorts;
* `ForbiddenPattern.ofEdge`, for a criterion on two steps one of which reads what the other
  concluded: the context has an edge (`edge s k t l`) between two named steps whose rules and
  positions the criterion rules out.  A realized edge is the provider assignment's
  (`Providers`): the two facts are one, and the source is the earlier step.

`ForbiddenPattern.ofValid` gives an author's proof the trace's validity, and
`ForbiddenPattern.any` puts several patterns under one name.

Each takes a shape test `bad`, evaluated by the kernel, and the author's proof that no trace
meeting the criteria has a step (a fact, a pair of steps) of that shape.  `StepMatches` says what
"of that shape" means for a step.  Each reads a step's rule, premises and conclusions off its
node, whatever its rule (`Node.premise_mem`, `Node.conclusion_mem`), and the rest off the
context's expansion (`Ctx.expand`), which a realized context realizes (`Ctx.expand_holds`).

The definitions it is about are in `RedundancyPatterns.lean`.
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig} [RegistryCarrier registry]
variable {π : Nat → Nat → Option (Nat × Nat)}
  {NR : GDetailedTrace Sig → Prop}

namespace ForbiddenPattern

theorem mem_premisesAt {ctx : Ctx Sig} {j : TimeMetaId} {P : GFactPattern Sig}
    (h : P ∈ premisesAt ctx j) : ∃ n, Constraint.node j n ∈ ctx ∧ P ∈ n.premises := by
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp h
  cases c with
  | node j' n =>
      dsimp only at he
      split at he
      · rename_i hj
        subst hj
        exact ⟨n, hc, (List.mem_filter.mp he).1⟩
      · cases he
  | _ => cases he

theorem mem_conclusionsAt {ctx : Ctx Sig} {j : TimeMetaId} {C : GFactPattern Sig}
    (h : C ∈ conclusionsAt ctx j) : ∃ n, Constraint.node j n ∈ ctx ∧ C ∈ n.conclusions := by
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp h
  cases c with
  | node j' n =>
      dsimp only at he
      split at he
      · rename_i hj
        subst hj
        exact ⟨n, hc, he⟩
      · cases he
  | _ => cases he

/-- The step fires `r`, and has the premises `Ps` and the conclusions `Cs` under `tv`. -/
@[expose] def StepMatches (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (st : GStep Sig) (tv : Sig.TermValuation)
    (r : GLawfulProtocolRule Sig) (Ps Cs : List (GFactPattern Sig)) : Prop :=
  st.lawfulRule = r ∧ (∀ P ∈ Ps, P.evalT registry.theory tv ∈ st.premise) ∧
    ∀ C ∈ Cs, C.evalT registry.theory tv ∈ st.conclusion

/-- A step a realized node names, with the premises the nodes of a realized context take at its
slot and their conclusions. -/
theorem stepMatches_of_holds {ctx : Ctx Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (htr : registry.DetailedTraces dt)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {n : Node Sig} {j : TimeMetaId} (hn : (Constraint.node j n).holds registry dt tv iv π) :
    ∃ h : iv j < dt.length,
      StepMatches registry dt[iv j] tv n.rule (premisesAt ctx j) (conclusionsAt ctx j) := by
  obtain ⟨h, hrule, -⟩ := hn
  refine ⟨h, hrule, fun P hP => ?_, fun C hC => ?_⟩
  · obtain ⟨n', hn', hP'⟩ := mem_premisesAt hP
    obtain ⟨_, hm⟩ := Node.premise_mem htr (henv _ hn') hP'
    exact hm
  · obtain ⟨n', hn', hC'⟩ := mem_conclusionsAt hC
    obtain ⟨_, hm⟩ := Node.conclusion_mem htr (henv _ hn') hC'
    exact hm

/-! ### The checks given the nodes at each slot

Each check that reads a slot's steps has a copy that is given the nodes at each slot
(`SlotNodes`) instead of finding them by a pass over the context (`stepCheckAt` and the others),
which the search calls with the nodes off its index of the leaf.  At a context's own nodes
(`SlotNodes.of`), each is the check (`stepCheckAt_of` and the others): a pattern carries that
law (`ForbiddenPattern.checkAt_eq`). -/

/-- **A pass over a context for its nodes at a slot is a pass over those nodes**: a test `F` of
the constraints that is `P` of a node at `s` and false on every other constraint. -/
theorem any_nodes_at (ctx : Ctx Sig) (s : TimeMetaId) (P : Node Sig → Bool)
    (F : Constraint Sig → Bool) (hF : ∀ s' n, F (.node s' n) = (s' == s && P n))
    (hF' : ∀ c, c.isNode = false → F c = false) :
    ctx.any F = ((SlotNodes.of ctx).nodesAt s).any P := by
  induction ctx with
  | nil => rfl
  | cons c ctx ih =>
      simp only [SlotNodes.of, List.any_cons, List.filterMap_cons] at ih ⊢
      rw [ih]
      cases c with
      | node s' n =>
          rw [hF]
          by_cases h : s' = s
          · subst h; simp
          · simp [h]
      | _ => rw [hF' _ rfl]; simp

theorem premisesIn_of (ctx : Ctx Sig) (j : TimeMetaId) :
    premisesIn (SlotNodes.of ctx) j = premisesAt ctx j := by
  induction ctx with
  | nil => rfl
  | cons c ctx ih =>
      simp only [premisesIn, premisesAt, SlotNodes.of, List.flatMap_cons,
        List.filterMap_cons] at ih ⊢
      rw [← ih]
      cases c with
      | node s' n =>
          by_cases h : s' = j
          · subst h; simp
          · simp [h]
      | _ => simp

theorem conclusionsIn_of (ctx : Ctx Sig) (j : TimeMetaId) :
    conclusionsIn (SlotNodes.of ctx) j = conclusionsAt ctx j := by
  induction ctx with
  | nil => rfl
  | cons c ctx ih =>
      simp only [conclusionsIn, conclusionsAt, SlotNodes.of, List.flatMap_cons,
        List.filterMap_cons] at ih ⊢
      rw [← ih]
      cases c with
      | node s' n =>
          by_cases h : s' = j
          · subst h; simp
          · simp [h]
      | _ => simp

theorem stepCheckAt_of (bad : StepShape Sig) (ctx : Ctx Sig) :
    stepCheckAt bad (SlotNodes.of ctx) ctx = stepCheck bad ctx := by
  simp only [stepCheckAt, stepCheck, premisesIn_of, conclusionsIn_of]

theorem resolvedStepCheckAt_of (T : GTheory Sig) (bad : ResolvedStepShape Sig) (ctx : Ctx Sig) :
    resolvedStepCheckAt T bad (SlotNodes.of ctx) ctx = resolvedStepCheck T bad ctx := by
  simp only [resolvedStepCheckAt, resolvedStepCheck, premisesIn_of, conclusionsIn_of]

theorem edgeCheckAt_of (bad : EdgeShape Sig) (ctx : Ctx Sig) :
    edgeCheckAt bad (SlotNodes.of ctx) ctx = edgeCheck bad ctx := by
  unfold edgeCheckAt edgeCheck
  congr 1
  funext c
  cases c with
  | edge s k t l =>
      symm
      refine any_nodes_at ctx s _ _ (fun s' n₁ => ?_) (fun c hc => ?_)
      · show (s' == s && _) = (s' == s && _)
        rw [any_nodes_at ctx t _ _ (fun _ _ => rfl)
          (fun c hc => by cases c <;> simp_all [Constraint.isNode])]
      · cases c <;> simp_all [Constraint.isNode]
  | _ => rfl

theorem pairCheckAt_of (bad : PairShape Sig) (ctx : Ctx Sig) :
    pairCheckAt bad (SlotNodes.of ctx) ctx = pairCheck bad ctx := by
  unfold pairCheckAt pairCheck
  congr 1
  funext c
  split
  · rename_i i j
    symm
    refine any_nodes_at ctx i _ _ (fun s' n₁ => ?_) (fun c hc => ?_)
    · show (s' == i && _) = (s' == i && _)
      rw [any_nodes_at ctx j _ _ (fun _ _ => rfl)
        (fun c hc => by cases c <;> simp_all [Constraint.isNode])]
      simp only [premisesIn_of, conclusionsIn_of]
    · cases c <;> simp_all [Constraint.isNode]
  · rfl

/-- The expansion of a context logs the terms it logs. -/
theorem loggedKUAt_expand (ctx : Ctx Sig) (j : TimeMetaId) :
    loggedKUAt ctx.expand j = loggedKUAt ctx j := by
  have h : ∀ l : Ctx Sig, loggedKUAt (l.flatMap Constraint.expandOne) j = loggedKUAt l j := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
        simp only [loggedKUAt, List.flatMap_cons, List.filterMap_append,
          List.filterMap_cons] at ih ⊢
        rw [ih]
        cases c with
        | formula φ =>
            simp only [Constraint.expandOne, List.filterMap_cons, List.filterMap_nil]
            split <;> simp_all
        | _ => simp [Constraint.expandOne, Constraint.ltIdx]
  unfold Ctx.expand
  split
  · exact h ctx
  · rfl

theorem resolvedLogCheckAt_of (T : GTheory Sig) (rule : GLawfulProtocolRule Sig → Bool)
    (bad : SortedTermShape Sig) (ctx : Ctx Sig) :
    resolvedLogCheckAt T rule bad (SlotNodes.of ctx) ctx = resolvedLogCheck T rule bad ctx := by
  have h : ∀ j, (SlotNodes.of ctx).loggedKU j = loggedKUAt ctx.expand j := fun j => by
    rw [loggedKUAt_expand]; rfl
  simp only [resolvedLogCheckAt, resolvedLogCheck, h]

theorem anyCheckAt_of (checks : List (PatternCheck Sig))
    (h : ∀ c ∈ checks, ∀ ctx, c.runAt (SlotNodes.of ctx) ctx = c.run ctx) (ctx : Ctx Sig) :
    anyCheckAt checks (SlotNodes.of ctx) ctx = anyCheck checks ctx := by
  unfold anyCheckAt anyCheck
  induction checks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.any_cons]
      rw [h c List.mem_cons_self, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

/-- **A forbidden step**, for a criterion on single steps: a context that names a step whose
shape `bad` accepts.  The author proves that no trace meeting the criteria has a step of such a
shape. -/
@[expose] def ofStep (name : String) (bad : StepShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ st ∈ dt, ∀ tv r Ps Cs,
      bad r Ps Cs = true → StepMatches registry st tv r Ps Cs → False) :
    ForbiddenPattern registry NR where
  name := name
  check := stepCheck bad
  checkAt := stepCheckAt bad
  checkAt_eq := stepCheckAt_of bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        obtain ⟨h, hm⟩ := stepMatches_of_holds hv.1 henv (henv _ hc)
        exact sound hn _ (List.getElem_mem h) tv n.rule _ _ hb hm
    | _ => simp at hb

/-- **A forbidden step, read after the context's definitions**, for a criterion on single steps:
as `ofStep`, with a shape test that is given the substitution of the context's definitions
(`resolvedStepCheck`).  The author proves that no trace meeting the criteria has a step of a shape
`bad` accepts under a substitution `res` that keeps the value of every pattern; the substitution
of a realized context's definitions does (`resolveN_sound`). -/
@[expose] def ofStepResolved (name : String) (bad : ResolvedStepShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ st ∈ dt, ∀ tv res r Ps Cs,
      (∀ p : Sig.GTermPattern,
        registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv)) →
      bad res r Ps Cs = true → StepMatches registry st tv r Ps Cs → False) :
    ForbiddenPattern registry NR where
  name := name
  check := resolvedStepCheck registry.theory bad
  checkAt := resolvedStepCheckAt registry.theory bad
  checkAt_eq := resolvedStepCheckAt_of registry.theory bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    have hreal := Ctx.expand_holds henv
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        obtain ⟨h, hm⟩ := stepMatches_of_holds hv.1 henv (henv _ hc)
        exact sound hn _ (List.getElem_mem h) tv _ n.rule _ _
          (normTerm_eval_resolveNorm _ (resolveN_sound registry.theory tv
            (ctxDefs_sound registry hreal) _)) hb hm
    | _ => simp at hb

/-- **A forbidden fact**: a context with a node that has as a premise, in the state before its
step, a fact `bad` accepts.  The author proves that no state reached on a trace meeting the
criteria holds such a fact. -/
def ofFact (name : String) (bad : GFactPattern Sig → Bool)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ F tv k s, bad F = true →
      GSteps registry initialState (dt.take k) s → F.evalT registry.theory tv ∈ s → False) :
    ForbiddenPattern registry NR where
  name := name
  check := factCheck bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        obtain ⟨F, hF, hbF⟩ := List.any_eq_true.mp hb
        obtain ⟨s, hs, hm⟩ := Node.premise_inState hv.1 (henv _ hc) hF
        exact sound hn F tv _ s hbF hs hm
    | _ => simp at hb

/-- A realization of a context values its public-sorted metavariables as public constants. -/
theorem constMetas_sound {ctx : Ctx Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hreal : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ m ∈ constMetas ctx, (registry.theory.normTerm (tv m)).IsConst := by
  intro m hm
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hm
  split at he
  · cases he
    exact hreal _ hc
  · simp at he

/-- **A forbidden fact, read after the context's definitions**: a context with a node that has as
a premise, in the state before its step, or as a conclusion, a fact `bad` accepts; the shape test
is given the substitution of the context's definitions and the test of its public-sorted
metavariables (`resolvedFactCheck`).  The author proves that no step of a trace meeting the criteria concludes
a fact `bad` accepts under a substitution `res` that keeps the value of every pattern and a test
`isPub` of metavariables valued as public constants; those of a realized context are such
(`resolveN_sound`, `constMetas_sound`).  A fact in a state was concluded by a step
(`fact_origin`), so the statement about steps covers both. -/
@[expose] def ofFactResolved (name : String) (bad : ResolvedFactShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ tv res isPub,
      (∀ p : Sig.GTermPattern,
        registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv)) →
      (∀ m, isPub m = true → (registry.theory.normTerm (tv m)).IsConst) →
      ∀ F, bad res isPub F = true → ∀ st ∈ dt, F.evalT registry.theory tv ∈ st.conclusion →
        False) :
    ForbiddenPattern registry NR where
  name := name
  check := resolvedFactCheck registry.theory bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    have hreal := Ctx.expand_holds henv
    have hdefs := ctxDefs_sound registry hreal
    have hpub : ∀ m, (closeUnderDefs (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) (constMetas ctx.expand)).contains m =
          true →
        (registry.theory.normTerm (tv m)).IsConst := fun m hmem =>
      closeUnderDefs_sound registry.theory tv hdefs _
        (fun a => (registry.theory.normTerm a).IsConst) (fun _ _ hab ha => hab ▸ ha)
        (constMetas_sound hreal) m (List.contains_iff_mem.mp hmem)
    have hres := normTerm_eval_resolveNorm registry.theory
      (resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx.expand).length + 1))
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        rcases Bool.or_eq_true_iff.mp hb with hb | hb
        · -- a premise of a node, in the state before its step: a step concluded it
          obtain ⟨F, hF, hbF⟩ := List.any_eq_true.mp hb
          obtain ⟨s, hs, hm⟩ := Node.premise_inState hv.1 (henv _ hc) hF
          obtain ⟨k, hk, -, hck, -, -⟩ := fact_origin hs hm
          exact sound hn tv _ _ hres hpub F hbF _ (List.getElem_mem hk) hck
        · -- a conclusion of a node: one of its step
          obtain ⟨F, hF, hbF⟩ := List.any_eq_true.mp hb
          obtain ⟨h, hm⟩ := Node.conclusion_mem hv.1 (henv _ hc) hF
          exact sound hn tv _ _ hres hpub F hbF _ (List.getElem_mem h) hm
    | _ => simp at hb

theorem mem_loggedKUAt {ctx : Ctx Sig} {j : TimeMetaId} {t : Sig.GTermPattern}
    (h : t ∈ loggedKUAt ctx j) : Constraint.observed (.KU t) j ∈ ctx := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  split at he
  · rename_i t' s
    split at he
    · rename_i hs
      cases he
      exact hs ▸ hc
    · cases he
  · cases he

/-- A realization of a context values the terms it sorts as fresh names or public constants. -/
theorem sortedTerms_sound {ctx : Ctx Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hreal : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ p ∈ sortedTerms ctx, (registry.theory.normTerm (p.eval tv)).IsFresh ∨
      (registry.theory.normTerm (p.eval tv)).IsConst := by
  intro p hp
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hp
  split at he
  · cases he
    exact .inl (hreal _ hc)
  · cases he
    exact .inr (hreal _ hc)
  · cases he

/-- **A forbidden logged term, read after the context's definitions**, for a criterion on what
single steps log: a context that names a step of a rule `rule` accepts and logs at its slot the
`KU` of a term `bad` accepts after the substitution of the context's definitions, or of a term
that one of its equations equates with such a term (`resolvedLogCheck`).  The author proves that
no step of such a rule on a trace meeting the criteria logs the `KU` of the value of a term `bad`
accepts under a test `sorted` of terms valued as fresh names or public constants; the terms a
realized context sorts are such (`sortedTerms_sound`), its definitions keep the value of every
pattern (`resolveN_sound`), and its equations hold (`ctxEqPairs_sound`). -/
@[expose] def ofLoggedResolved (name : String) (rule : GLawfulProtocolRule Sig → Bool)
    (bad : SortedTermShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ st ∈ dt, ∀ tv sorted t,
      (∀ p, sorted p = true → (registry.theory.normTerm (p.eval tv)).IsFresh ∨
        (registry.theory.normTerm (p.eval tv)).IsConst) →
      rule st.lawfulRule = true → bad sorted t = true →
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ st.label → False) :
    ForbiddenPattern registry NR where
  name := name
  check := resolvedLogCheck registry.theory rule bad
  checkAt := resolvedLogCheckAt registry.theory rule bad
  checkAt_eq := resolvedLogCheckAt_of registry.theory rule bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    have hreal := Ctx.expand_holds henv
    have hres := normTerm_eval_resolveNorm registry.theory (resolveN_sound registry.theory tv
      (ctxDefs_sound registry hreal) ((ctxDefs registry.theory ctx.expand).length + 1))
    have hsorted : ∀ p, (((sortedTerms ctx.expand).map fun p =>
          resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) p).contains p) = true →
        (registry.theory.normTerm (p.eval tv)).IsFresh ∨
          (registry.theory.normTerm (p.eval tv)).IsConst := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
      rw [hres q]
      exact sortedTerms_sound hreal q hq
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hrule, t, ht, hb⟩ := hb
        obtain ⟨h, hr, -⟩ := henv _ hc
        -- the step logs `KU` of the value of `t`
        have hlog : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'h).label := by
          have ho := hreal _ (mem_loggedKUAt ht)
          simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
            at ho
          obtain ⟨_, ho⟩ := ho
          simpa [GActionPattern.evalT, registry.theory.normAction_eq, GActionPattern.eval,
            GAction.mapTerms] using ho
        have key : ∀ u, registry.theory.normTerm (u.eval tv) =
            registry.theory.normTerm (t.eval tv) → bad _ u = true → False := fun u hu hbad =>
          sound hn _ (List.getElem_mem h) tv _ u hsorted (hr ▸ hrule) hbad (hu ▸ hlog)
        rcases hb with hb | ⟨e, he, hb⟩
        · exact key _ (hres t) hb
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
          have heq := ctxEqPairs_sound registry hreal _ hab
          have hval : ∀ {x y : Sig.GTermPattern}, x = y → registry.theory.normTerm (x.eval tv) =
              registry.theory.normTerm (y.eval tv) := fun h => h ▸ rfl
          rcases hb with ⟨hl, hb⟩ | ⟨hl, hb⟩
          · exact key _ ((hres b).trans (heq.symm.trans ((hres a).symm.trans
              ((hval hl).trans (hres t))))) hb
          · exact key _ ((hres a).trans (heq.trans ((hres b).symm.trans
              ((hval hl).trans (hres t))))) hb
    | _ => simp at hb

/-- **A forbidden pair of steps**, for a criterion on ordered pairs of steps: a context that names
two steps at slots it orders (`ltIdx i j`), whose shapes `bad` accepts together.  The author
proves that no trace meeting the criteria has an earlier and a later step of such shapes. -/
def ofPair (name : String)
    (bad : GLawfulProtocolRule Sig × List (GFactPattern Sig) × List (GFactPattern Sig) →
      GLawfulProtocolRule Sig × List (GFactPattern Sig) × List (GFactPattern Sig) → Bool)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ (k₁ k₂ : Nat) (h₁ : k₁ < dt.length)
      (h₂ : k₂ < dt.length), k₁ < k₂ → ∀ tv r₁ Ps₁ Cs₁ r₂ Ps₂ Cs₂,
      bad (r₁, Ps₁, Cs₁) (r₂, Ps₂, Cs₂) = true → StepMatches registry dt[k₁] tv r₁ Ps₁ Cs₁ →
        StepMatches registry dt[k₂] tv r₂ Ps₂ Cs₂ → False) :
    ForbiddenPattern registry NR where
  name := name
  check := pairCheck bad
  checkAt := pairCheckAt bad
  checkAt_eq := pairCheckAt_of bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    have hreal := Ctx.expand_holds henv
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | formula phi =>
      rcases phi with _ | _ | ⟨_ | _, _ | ⟨i, j⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> simp at hb
      obtain ⟨c₁, hc₁, hb₁⟩ := hb
      cases c₁ with
      | node i' n₁ =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hb₁
        obtain ⟨rfl, c₂, hc₂, hb₂⟩ := hb₁
        cases c₂ with
        | node j' n₂ =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb₂
          obtain ⟨rfl, hbad⟩ := hb₂
          have hlt : iv i' < iv j' := hreal _ hc
          obtain ⟨h₁, hm₁⟩ := stepMatches_of_holds hv.1 henv (henv _ hc₁)
          obtain ⟨h₂, hm₂⟩ := stepMatches_of_holds hv.1 henv (henv _ hc₂)
          exact sound hn _ _ h₁ h₂ hlt tv n₁.rule _ _ n₂.rule _ _ hbad hm₁ hm₂
        | _ => simp at hb₂
      | _ => simp at hb₁
    | _ => simp at hb

/-- **A forbidden node, read after the context's definitions**, for a criterion on single steps
that reads the argument at a position of the step's rule: a context with a node `bad` accepts,
under the substitution of the context's definitions and the test of the terms it sorts
(`resolvedNodeCheck`).  The author proves that no step of a valid trace meeting the criteria
fires the rule of a node `bad` accepts with a valuation that agrees with the node's instance at
every parameter, under a substitution `res` that keeps the value of every pattern and a test
`sorted` of terms valued as fresh names or public constants; those of a realized context are
such (`resolveN_sound`, `sortedTerms_sound`), and that is what a realized node means. -/
@[expose] def ofNode (name : String) (bad : ResolvedNodeShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt → ∀ st ∈ dt,
      ∀ tv res sorted n,
      (∀ p : Sig.GTermPattern,
        registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv)) →
      (∀ p, sorted p = true → (registry.theory.normTerm (p.eval tv)).IsFresh ∨
        (registry.theory.normTerm (p.eval tv)).IsConst) →
      bad res sorted n = true → st.lawfulRule = n.rule →
      (∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
        registry.theory.normTerm ((n.σ x).eval tv)) → False) :
    ForbiddenPattern registry NR where
  name := name
  check := resolvedNodeCheck registry.theory bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    have hex := Ctx.expand_holds hreal
    have hres := normTerm_eval_resolveNorm registry.theory (resolveN_sound registry.theory tv
      (ctxDefs_sound registry hex) ((ctxDefs registry.theory ctx.expand).length + 1))
    have hsorted : ∀ p, (((sortedTerms ctx).map fun p =>
          resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) p).contains p) = true →
        (registry.theory.normTerm (p.eval tv)).IsFresh ∨
          (registry.theory.normTerm (p.eval tv)).IsConst := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
      rw [hres q]
      exact sortedTerms_sound hreal q hq
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | node j n =>
        obtain ⟨h, hrule, hparams⟩ := hreal _ hc
        exact sound hv hn _ (List.getElem_mem h) tv _ _ n hres hsorted hb hrule hparams
    | _ => simp at hb

/-- **A forbidden edge**, for a criterion on two steps one of which reads what the other
concluded: a context with an edge between two steps it names, whose rules and positions `bad`
accepts (`edgeCheck`).  The author proves that no trace meeting the criteria has an earlier and
a later step of such rules with one fact at the conclusion position of the first and at the
premise position of the second; a realized edge says that of its two steps. -/
@[expose] def ofEdge (name : String) (bad : EdgeShape Sig)
    (sound : ∀ {dt : GDetailedTrace Sig}, NR dt → ∀ (k₁ k₂ : Nat) (h₁ : k₁ < dt.length)
      (h₂ : k₂ < dt.length), k₁ < k₂ → ∀ k l f,
      bad (dt[k₁].lawfulRule, k) (dt[k₂].lawfulRule, l) = true →
      dt[k₁].conclusion? k = some f → dt[k₂].premise? l = some f → False) :
    ForbiddenPattern registry NR where
  name := name
  check := edgeCheck bad
  checkAt := edgeCheckAt bad
  checkAt_eq := edgeCheckAt_of bad
  sound {dt} hv hn ctx hchk hreal := by
    obtain ⟨tv, iv, π, hπ, hreal⟩ := hreal
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hchk
    cases c with
    | edge s k t l =>
        obtain ⟨c₁, hc₁, hb₁⟩ := List.any_eq_true.mp hb
        cases c₁ with
        | node s' n₁ =>
            simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hb₁
            obtain ⟨rfl, c₂, hc₂, hb₂⟩ := hb₁
            cases c₂ with
            | node t' n₂ =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hb₂
                obtain ⟨rfl, hbad⟩ := hb₂
                obtain ⟨f, hlt, hcf, hpf, -⟩ := hreal _ hc
                obtain ⟨h₁, hr₁, -⟩ := hreal _ hc₁
                obtain ⟨h₂, hr₂, -⟩ := hreal _ hc₂
                obtain ⟨_, hcf⟩ := GDetailedTrace.conclusion?_eq_some.mp hcf
                obtain ⟨_, hpf⟩ := GDetailedTrace.premise?_eq_some.mp hpf
                exact sound hn _ _ h₁ h₂ hlt k l f (by rw [hr₁, hr₂]; exact hbad) hcf hpf
            | _ => simp at hb₂
        | _ => simp at hb₁
    | _ => simp at hb

/-- **A pattern forbidden on the valid traces meeting `NR`** is forbidden on the traces meeting
`NR`: a pattern is only asked about valid traces.  So a constructor whose author's proof is not
given the trace's validity gets it as part of the criteria. -/
@[expose] def ofValid (p : ForbiddenPattern registry fun dt => registry.ValidTrace dt ∧ NR dt) :
    ForbiddenPattern registry NR where
  name := p.name
  check := p.check
  checkAt := p.checkAt
  checkAt_eq := p.checkAt_eq
  sound hv hn := p.sound hv ⟨hv, hn⟩

/-- **One pattern for several**: a context one of `ps` accepts, under one name. -/
@[expose] def any (name : String) (ps : List (ForbiddenPattern registry NR)) : ForbiddenPattern registry NR
    where
  name := name
  check := anyCheck (ps.map fun p => { run := p.check, runAt := p.checkAt })
  checkAt := anyCheckAt (ps.map fun p => { run := p.check, runAt := p.checkAt })
  checkAt_eq := anyCheckAt_of _ fun c hc ctx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
    exact p.checkAt_eq ctx
  sound hv hn ctx hchk hreal := by
    obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp hchk
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hcm
    exact p.sound hv hn ctx hc hreal

end ForbiddenPattern

end Tamalean.Core
