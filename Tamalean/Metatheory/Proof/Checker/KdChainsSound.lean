module

public import Tamalean.Engine.Proof.Checker.KdChains
import Tamalean.Metatheory.Normalized.DeconChain
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Checker.ExploitSound
public import Tamalean.Metatheory.Proof.Checker.NodeBindingSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Normalized.NodeNormalSound
public import Mathlib.Data.List.GetD

/-!
# Where a `KD` comes from: the proofs

The soundness of the reductions on chains of deconstruction steps between two positions
(`KdChains.lean`), on every trace of the registry: no hypothesis on fresh names, and none on
redundancy.

Each is proved in the form that **extends the valuation**: from a valuation under which the
context holds, a valuation that agrees with it below the context's supply (`Supply`) and under
which a branch holds (`kdPremiseBranch_extends`, `chainStepAtBranches_extends`).  Every branch
adds constraints to the context, with its supply above their names, so the reductions' cases are
in the extending form (`chainStep_caseExtends`).  A refutation needs less, that a branch is
realized by some valuation (`checkChainStepAtReduction_sound`, a corollary).  The stronger form is
for a use on a part of a context: what it gives then holds together with the rest of the
context, under the one valuation.

* `stepRecord_holds`: the record of a step holds at a step of its rule, under a valuation that
  gives the instance;
* `unifyParts_sound`: the equations between the parts of two patterns with one value hold, and
  the two do not clash;
* `kdPremiseBranch_extends`: a `KD` premise of a node is reached by a chain from the conclusion
  of a step of `irecv` (`deconPath_of_premise`, which follows the trace's provider assignment
  back and needs that only `irecv` and deconstruction rules conclude `KD`,
  `GRuleRegistry.kdFromOutputs`, which the registry's evidence records); the new slot is that
  step, the new metavariable the output it received;
* `chainStepAtBranches_extends`: by cases on the chain between two positions (`DeconPath`).  Its
  first link is an edge into its end, and the equations of the two `KD` terms hold; or an edge
  into the `KD` premise of a step of a deconstruction rule of the registry, whose node, unified
  with the chain's start (`unifyTerm_sound`), holds there, with its `KU` premises logged before
  it (`withExploit_extends`), and the chain goes on from its conclusion.  It needs no fact about
  the registry.
* `chainLinkCase_extends`: the case of such a step, from any unification of its premise that holds
  of the step, which the chain step over non-redundant traces reads at a union too.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The record of a step -/

/-- **The record of a step holds at a step of its rule**, under a valuation that gives the
instance: one under which `σ`'s pattern of each parameter of the rule has the step's value,
up to the normalizer.  The record is the step's node. -/
theorem stepRecord_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation) {j : Nat} (hj : j < dt.length)
    (hivd : iv d = j)
    (hag : ∀ x ∈ (dt[j]'hj).lawfulRule.rule.params,
      registry.theory.normTerm ((dt[j]'hj).valuation x) =
        registry.theory.normTerm ((σ x).eval tv)) :
    ∀ x ∈ stepRecord (dt[j]'hj).lawfulRule σ d, x.holds registry dt tv iv π := by
  subst hivd
  have hn : (Constraint.node d (Node.ofSubst (dt[iv d]'hj).lawfulRule σ)).holds
      registry dt tv iv π :=
    ⟨hj, rfl, fun x hx => by
      rw [Node.ofSubst_σ (lr := (dt[iv d]'hj).lawfulRule) hx]; exact hag x hx⟩
  intro x hx
  rw [stepRecord, List.mem_singleton] at hx
  subst hx
  exact hn

/-! ## The equation of two patterns -/

private theorem map_eq_of_zip {α β : Type _} (g : α → β) : ∀ {as bs : List α},
    as.map g = bs.map g → ∀ {x y}, (x, y) ∈ as.zip bs → g x = g y
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, h, x, y, hm => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1
      · exact map_eq_of_zip g h.2 hm

/-- Every equation between parts holds whenever the equation of the two patterns does. -/
theorem unifyPartsN_sound (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ n (l r : Sig.GTermPattern), T.normTerm (l.eval tv) = T.normTerm (r.eval tv) →
      ∀ e ∈ unifyPartsN T.splitsArgs n l r,
        T.normTerm (e.1.eval tv) = T.normTerm (e.2.eval tv) := by
  intro n
  induction n with
  | zero =>
      intro l r h e he
      simp only [unifyPartsN] at he
      split at he
      · simp at he
      · rw [List.mem_singleton] at he
        subst he
        exact h
  | succ n ih =>
      intro l r h e he
      simp only [unifyPartsN] at he
      split at he
      · simp at he
      · split at he
        · rename_i f as g bs _
          split at he
          · rename_i hc
            obtain ⟨rfl, hop, hl⟩ := hc
            rw [List.mem_flatMap] at he
            obtain ⟨⟨x, y⟩, hxy, he⟩ := he
            apply ih x y _ e he
            simp only [GTermPattern.eval_func] at h
            rw [T.splitsArgs_sound (by rwa [List.length_map]),
              T.splitsArgs_sound (by rwa [List.length_map, ← hl])] at h
            simp only [GTerm.func.injEq, true_and, List.map_map] at h
            exact map_eq_of_zip _ h hxy
          · rw [List.mem_singleton] at he
            subst he
            exact h
        · rw [List.mem_singleton] at he
          subst he
          exact h

/-- **`unifyParts` is sound and loses no case**: two patterns with one value modulo the theory
do not clash, and the equations between their parts hold. -/
theorem unifyParts_sound (T : GTheory Sig) (tv : Sig.TermValuation) {l r : Sig.GTermPattern}
    (h : T.normTerm (l.eval tv) = T.normTerm (r.eval tv)) :
    ∃ eqs, unifyParts T l r = some eqs ∧
      ∀ e ∈ eqs, T.normTerm (e.1.eval tv) = T.normTerm (e.2.eval tv) := by
  have hno : T.clashTerm l r = false := by
    by_contra hcl
    simp only [Bool.not_eq_false] at hcl
    exact T.clashTerm_sound hcl tv tv h
  exact ⟨unifyPartsN T.splitsArgs alignDepth l r, by simp [unifyParts, hno],
    unifyPartsN_sound T tv alignDepth l r h⟩

/-! ## Chains by positions -/

/-- The premise of a node at a position, in normal form, is under the valuation the step's
premise there: the normal form evaluates like the premise (`GFactPattern.evalT_normNode`). -/
theorem node_premise_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} {l : Nat} {P : GFactPattern Sig}
    (hn : (Constraint.node slot n).holds registry dt tv iv π)
    (hP : n.premiseN? registry.theory l = some P) :
    dt.premise? (iv slot) l = some (P.evalT registry.theory tv) := by
  obtain ⟨P₀, hP₀, rfl⟩ := Node.premiseN?_eq hP
  obtain ⟨ht, _, hprem⟩ := node_premise? hn
  have htheory := registry.step_theory htr ht
  refine GDetailedTrace.premise?_eq_some.mpr ⟨ht, ?_⟩
  have := hprem l
  rw [hP₀] at this
  rw [GFactPattern.evalT_normNode]
  simpa [GStep.premise?, htheory] using this

/-- The conclusion of a node at a position, in normal form, is under the valuation the step's
conclusion there. -/
theorem node_conclusion_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} {k : Nat} {C : GFactPattern Sig}
    (hn : (Constraint.node slot n).holds registry dt tv iv π)
    (hC : n.conclusionN? registry.theory k = some C) :
    dt.conclusion? (iv slot) k = some (C.evalT registry.theory tv) := by
  obtain ⟨C₀, hC₀, rfl⟩ := Node.conclusionN?_eq hC
  obtain ⟨ht, _, hconc⟩ := node_conclusion? hn
  have htheory := registry.step_theory htr ht
  refine GDetailedTrace.conclusion?_eq_some.mpr ⟨ht, ?_⟩
  have := hconc k
  rw [hC₀] at this
  rw [GFactPattern.evalT_normNode]
  simpa [GStep.conclusion?, htheory] using this

/-- **The case of `solvePremise` on a `KD` premise, extending the valuation**: on a trace of a
registry in which only `irecv` and deconstruction rules conclude `KD` (`kdFromOutputs`), with a
provider assignment `π`, a valuation under which the context holds, with a node at `#t` whose
premise `l` is a `KD`, extends to one under which the case holds: the new slot is the step of
`irecv` from whose conclusion a chain reaches the premise (`deconPath_of_premise`), the new
metavariable the output it received.  The two agree below the context's supply. -/
theorem kdPremiseBranch_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hB : registry.kdFromOutputs)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {t : TimeMetaId} {l : Nat} {n : Node Sig} {u : Sig.GTermPattern}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) (hn : Constraint.node t n ∈ ctx)
    (hP : n.premiseN? registry.theory l = some (.KD u)) :
    ∃ tv' iv', (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
      ∀ c ∈ (kdPremiseBranch registry.theory next ctx t l).2,
        c.holds registry dt tv' iv' π := by
  -- the premise is reached by a chain from the conclusion of a step `r` of `irecv`
  have hpl := node_premise_eq registry htr (henv _ hn) hP
  rw [evalT_KD] at hpl
  obtain ⟨r, hr, hir, hpath⟩ := deconPath_of_premise hB htr hπ _ hpl
  -- the output it received, as a normal form
  obtain ⟨o, ho⟩ : ∃ o : Sig.GTerm,
      o = registry.theory.normTerm ((dt[r]'hr).valuation GTermPattern.x_id) := ⟨_, rfl⟩
  have hon : registry.theory.normTerm o = o := by
    rw [ho, registry.theory.normTerm_idempotent]
  -- the new metavariable is the output, the new slot the receiving step
  obtain ⟨tv', htv'⟩ : ∃ tv' : Sig.TermValuation,
      tv' = fun id => if id = ⟨next.term⟩ then o else tv id := ⟨_, rfl⟩
  obtain ⟨iv', hiv'⟩ : ∃ iv' : TimeValuation,
      iv' = fun x => if x = ⟨next.slot⟩ then r else iv x := ⟨_, rfl⟩
  have htvm : tv' ⟨next.term⟩ = o := by
    rw [htv']
    exact ite_eq_left rfl
  have hivr : iv' ⟨next.slot⟩ = r := by
    rw [hiv']
    exact ite_eq_left rfl
  have htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m := by
    intro m hm
    have hne : m ≠ ⟨next.term⟩ := fun heq => by
      rw [heq] at hm
      exact Nat.lt_irrefl _ hm
    rw [htv']
    exact ite_eq_right hne
  have hiv : ∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x := by
    intro x hx
    have hne : x ≠ ⟨next.slot⟩ := fun heq => by
      rw [heq] at hx
      exact Nat.lt_irrefl _ hx
    rw [hiv']
    exact ite_eq_right hne
  refine ⟨tv', iv', htv, hiv, ?_⟩
  have hivt : iv' t = iv t :=
    hiv t (hnext.slot_lt hn (by simp [Constraint.timeMetas]))
  simp only [kdPremiseBranch]
  refine Supply.case_holds (fun x hx => ?_) fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · -- the receiving step's node and conclusion: its parameter is the output
    rw [← hir] at hx
    refine stepRecord_holds registry _ _ tv' iv' hr hivr (fun y hy => ?_) x hx
    rw [hir] at hy
    simp only [AttackerRules.irecv, List.mem_singleton] at hy
    subst hy
    rw [GTermPattern.eval_metaVar, htvm, hon, ho]
  · -- the chain from its conclusion to the premise
    rw [List.mem_singleton.mp hx]
    simp only [Constraint.holds]
    rw [hivr, hivt]
    exact hpath
  · exact (Constraint.holds_congr registry dt iv' x
        (fun id hid => htv id (hnext.term_lt hx hid))).mpr
      ((Constraint.holds_congr_iv registry dt tv x
        (fun y hy => hiv y (hnext.slot_lt hx hy))).mpr (henv x hx))

/-- **The case in which the chain ends, extending the valuation**: where the chain from
conclusion `k` of `#s` (at `i`) to premise `l` of `#t` (at `j`) is an edge from the one to the
other, the two `KD` terms have one value, so the equations between the parts of the two after the
context's definitions hold (`unifyParts_sound`), and the case of the edge holds under the
context's valuations. -/
theorem chainEnd_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s t : TimeMetaId} {k l : Nat} {a b : Sig.GTermPattern}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    {i j : Nat} (hi : iv s = i) (hj : iv t = j) (hlt : i < j) (hπ' : π j l = some (i, k))
    (hca : dt.conclusion? i k = some (.KD (registry.theory.normTerm (a.eval tv))))
    (hpu : dt.premise? j l = some (.KD (registry.theory.normTerm (b.eval tv))))
    (hp : dt.premise? j l = some (.KD (registry.theory.normTerm (a.eval tv)))) :
    ∃ eqs, unifyParts registry.theory
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b) =
          some eqs ∧
      CaseExtends registry dt π next tv iv (next.case registry.theory
        (Constraint.edge s k t l :: eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx) := by
  rw [hpu] at hp
  have hAU : registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv) :=
    (GFact.KD.inj (Option.some.inj hp)).symm
  have heq : registry.theory.normTerm
        ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          a).eval tv) =
      registry.theory.normTerm
        ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
          b).eval tv) := by
    rw [resolveN_sound registry.theory tv (ctxDefs_sound registry henv),
      resolveN_sound registry.theory tv (ctxDefs_sound registry henv), hAU]
  obtain ⟨eqs, heqs, hsound⟩ := unifyParts_sound registry.theory tv heq
  refine ⟨eqs, heqs, .of_agree hnext ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · -- the edge from the chain's start to its end
    refine ⟨GFact.KD (registry.theory.normTerm (a.eval tv)), ?_, ?_, ?_, ?_⟩
    · rw [hi, hj]; exact hlt
    · rw [hi]; exact hca
    · rw [hj, hpu, hAU]
    · rw [hi, hj]; exact hπ'
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    exact hsound e he
  · exact henv x hx

/-- **A case of a chain's first link into a step, extending the valuation**: on a trace of the
registry, with a provider assignment `π`, a valuation under which the context holds, where the
chain from conclusion `k` of `#s` (at `i`) to premise `l` of `#t` (at `j`) goes first into the
premise `kd` of the step at `d` (the edge from `i`, and a deconstruction path on from the step's
conclusion), extends to one under which the case holds whose unification `found` holds of a
valuation `ρ` that agrees with the step's at each parameter of its rule.  The new slot is the
step, and the new metavariables have the values `ρ` gives (`freshVal`).  The two valuations agree
below the context's supply. -/
theorem chainLinkCase_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s t : TimeMetaId} {k l : Nat} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π)
    (hsl : s.val < next.slot) (htl : t.val < next.slot)
    {i j d kd : Nat} (hi : iv s = i) (hj : iv t = j) (hd : d < dt.length) {F : GFact Sig}
    (hlt : i < d) (hπ' : π d kd = some (i, k)) (hc : dt.conclusion? i k = some F)
    (hp : dt.premise? d kd = some F) (rest : DeconPath dt π d 0 j l)
    (ρ : Sig.TermValuation)
    (hρ : ∀ x ∈ (dt[d]'hd).lawfulRule.rule.params, ρ x = (dt[d]'hd).valuation x)
    {found : Unified Sig}
    (hholds : Unified.Holds registry.theory ρ (freshVal next.term tv ρ) found) :
    CaseExtends registry dt π next tv iv
      (chainLinkCase registry next ctx s k t l (dt[d]'hd).lawfulRule kd found) := by
  -- the new slot is the step, the new metavariables have the values `ρ` gives
  obtain ⟨tv', htv'⟩ : ∃ tv' : Sig.TermValuation, tv' = freshVal next.term tv ρ := ⟨_, rfl⟩
  obtain ⟨iv', hiv'⟩ : ∃ iv' : TimeValuation,
      iv' = fun x => if x = ⟨next.slot⟩ then d else iv x := ⟨_, rfl⟩
  have hivd : iv' ⟨next.slot⟩ = d := by
    rw [hiv']
    exact ite_eq_left rfl
  have htv : ∀ m : TermMetaId, m.val < next.term → tv' m = tv m := by
    intro m hm
    rw [htv']
    exact freshVal_lt hm
  have hiv : ∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x := by
    intro x hx
    have hne : x ≠ ⟨next.slot⟩ := fun heq => by
      rw [heq] at hx
      exact Nat.lt_irrefl _ hx
    rw [hiv']
    exact ite_eq_right hne
  have henv' : ∀ x ∈ ctx, x.holds registry dt tv' iv' π := fun x hx =>
    (Constraint.holds_congr registry dt iv' x
        (fun id hid => htv id (hnext.term_lt hx hid))).mpr
      ((Constraint.holds_congr_iv registry dt tv x
        (fun y hy => hiv y (hnext.slot_lt hx hy))).mpr (henv x hx))
  have hivs : iv' s = i := by rw [hiv s hsl, hi]
  have hivt : iv' t = j := by rw [hiv t htl, hj]
  -- a pattern of the rule, its parameters replaced by what the unification bound them to or
  -- renamed, has under `tv'` the value it has under `ρ` (the binding lemma)
  have hrenT : ∀ q : Sig.GTermPattern,
      registry.theory.normTerm ((q.subst (found.1.toSubstOffset next.term)).eval tv') =
        registry.theory.normTerm (q.eval ρ) := fun q => by
    rw [htv']
    exact Unified.subst_term registry.theory hholds q
  -- the step's record, with its `KU` premises logged before it at the slots after `#d`
  have hrec := stepRecord_holds (π := π) registry
    (found.1.toSubstOffset next.term) _ tv' iv' hd hivd (fun y hy => by
      rw [← hρ y hy]
      simpa using (hrenT (.metaVar y)).symm)
  have hrecSlots : ∀ x ∈ stepRecord (dt[d]'hd).lawfulRule
      (found.1.toSubstOffset next.term) ⟨next.slot⟩,
      ∀ y ∈ x.timeMetas, y.val < next.slot + 1 := by
    intro x hx y hy
    rw [stepRecord, List.mem_singleton] at hx
    subst hx
    simp only [Constraint.timeMetas, List.mem_singleton] at hy
    subst hy
    exact Nat.lt_succ_self _
  obtain ⟨iv'', hagree, hex⟩ := withExploit_extends registry htr hπ hrec hrecSlots
  have hivs' : iv'' s = i := by rw [hagree s (by omega), hivs]
  have hivt' : iv'' t = j := by rw [hagree t (by omega), hivt]
  have hivd' : iv'' ⟨next.slot⟩ = d := by
    rw [hagree ⟨next.slot⟩ (Nat.lt_succ_self _), hivd]
  unfold chainLinkCase
  refine .of_agree hnext ⟨tv', iv'', htv,
    fun x hx => by rw [hagree x (by omega)]; exact hiv x hx, ?_⟩
  intro x hx
  simp only [List.cons_append, List.mem_cons] at hx
  rcases hx with rfl | hx
  · -- the edge from the chain's start into the step's `KD` premise
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · rw [hivs', hivd']; exact hlt
    · rw [hivs']; exact hc
    · rw [hivd']; exact hp
    · rw [hivs', hivd']; exact hπ'
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with ((hx | hx) | rfl) | hx
  · -- the step's record, and its `KU` premises logged before it
    exact hex x hx
  · -- the equations the unification kept
    rw [htv']
    exact Unified.equations_holds registry hholds x hx
  · -- the chain goes on from the step's conclusion
    simp only [Constraint.holds]
    rw [hivd', hivt']
    exact rest
  · exact (Constraint.holds_congr_iv registry dt tv' x fun y hy => hagree y
      (Nat.lt_succ_of_lt (hnext.slot_lt hx hy))).mpr (henv' x hx)

/-- **One link of a chain between two positions, extending the valuation**: on a trace of the
registry, with a provider assignment `π`, a valuation under which the context holds, with the
chain from conclusion `k` of the node `ns` at `#s`, `KD a`, to premise `l` of the node `nt` at
`#t`, `KD u`, extends to one under which one of the cases holds.  Either the chain's first link
is an edge into its end: the edge holds, the two `KD` terms have one value, and the valuation is
the same; or it is an edge into the `KD` premise of a step of a deconstruction rule of the
registry: the new slot is that step and the new metavariables its parameters, renamed.  The two
valuations agree below the context's supply, and the case, which adds to the context, has its
supply above what it adds.  No fact about the registry is needed. -/
theorem chainStepAtBranches_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s t : TimeMetaId} {k l : Nat} {ns nt : Node Sig} {a u : Sig.GTermPattern}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) (hmem : Constraint.chain s k t l ∈ ctx)
    (hns : Constraint.node s ns ∈ ctx) (ha : ns.conclusionN? registry.theory k = some (.KD a))
    (hnt : Constraint.node t nt ∈ ctx) (hu : nt.premiseN? registry.theory l = some (.KD u)) :
    ∃ c' ∈ chainStepAtBranches registry next ctx s k t l a u,
      CaseExtends registry dt π next tv iv c' := by
  have hpath : DeconPath dt π (iv s) k (iv t) l := henv _ hmem
  have hca := node_conclusion_eq registry htr (henv _ hns) ha
  have hpu := node_premise_eq registry htr (henv _ hnt) hu
  rw [evalT_KD] at hca hpu
  have hsl : s.val < next.slot := hnext.slot_lt hmem (by simp [Constraint.timeMetas])
  have htl : t.val < next.slot := hnext.slot_lt hmem (by simp [Constraint.timeMetas])
  generalize hi : iv s = i at hpath hca
  generalize hj : iv t = j at hpath hpu
  cases hpath with
  | here hlt hπ' hc hp =>
      -- the chain ends: the two `KD` terms have one value
      rw [hca] at hc
      cases hc
      obtain ⟨eqs, heqs, hext⟩ := chainEnd_extends registry hnext henv hi hj hlt hπ' hca hpu hp
      exact ⟨_, by simp only [chainStepAtBranches, heqs, List.mem_append, List.mem_singleton,
        true_or], hext⟩
  | @step _ _ d kd _ _ m hlt hπ' hc hp hd hdec rest =>
      -- its first link goes into the `KD` premise `kd` of the step at `d`, of a deconstruction rule
      rw [hca] at hc
      cases hc
      obtain ⟨⟨carrier, _, _⟩, hdes⟩ := Option.isSome_iff_exists.mp hdec
      obtain ⟨-, -, -, -, hprems, -⟩ := DeconstructionFirst.destruction?_spec hdes
      have htheory := registry.step_theory htr hd
      -- the premise at `kd` is the rule's `KD` premise, with the value of the chain's start
      obtain ⟨_, hpd⟩ := GDetailedTrace.premise?_eq_some.mp hp
      simp only [GStep.premise?, Option.map_eq_some_iff] at hpd
      obtain ⟨P, hPkd, hPev⟩ := hpd
      obtain ⟨p, rfl, hpv⟩ := GFactPattern.eq_KD_of_evalT hPev
      have hpc : p = carrier := by
        rcases hprems _ (List.mem_of_getElem? hPkd) with h | ⟨_, -, h⟩
        · exact GFact.KD.inj h
        · cases h
      rw [hpc] at hPkd hpv
      rw [htheory] at hpv
      -- under the valuation that values the new metavariables as the step's parameters, the
      -- chain's start has the value it has at the step's premise
      have henv' : ∀ x ∈ ctx, x.holds registry dt (freshVal next.term tv (dt[d]'hd).valuation) iv
          π := fun x hx =>
        (Constraint.holds_congr registry dt iv x
          (fun id hid => freshVal_lt (hnext.term_lt hx hid))).mpr (henv x hx)
      have hca' := node_conclusion_eq registry htr (henv' _ hns) ha
      rw [evalT_KD, hi, hca] at hca'
      have ha' : registry.theory.normTerm (a.eval tv) = registry.theory.normTerm
          (a.eval (freshVal next.term tv (dt[d]'hd).valuation)) :=
        GFact.KD.inj (Option.some.inj hca')
      have heq : registry.theory.normTerm (carrier.eval (dt[d]'hd).valuation) =
          registry.theory.normTerm
            ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
              a).eval (freshVal next.term tv (dt[d]'hd).valuation)) := by
        rw [resolveN_sound registry.theory _ (ctxDefs_sound registry henv'), ← ha', hpv]
      have hno : registry.theory.clashTerm carrier
          (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a) =
            false := by
        by_contra hcl
        simp only [Bool.not_eq_false] at hcl
        exact registry.theory.clashTerm_sound hcl _ _ heq
      obtain ⟨found, hfound, hholds⟩ := unifyTerm_sound registry.theory
        (sortedParams (dt[d]'hd).lawfulRule) (dt[d]'hd).valuation
        (freshVal next.term tv (dt[d]'hd).valuation) carrier _ ([], [])
        (Unified.holds_nil _ _ _) heq
      obtain ⟨_, hsteps⟩ := id htr
      obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hd
      -- the case of the step, from the unification
      refine ⟨chainLinkCase registry next ctx s k t l (dt[d]'hd).lawfulRule kd found,
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨(dt[d]'hd).lawfulRule,
          htrans.rule_mem, ?_⟩),
        chainLinkCase_extends registry htr hπ hnext henv hsl htl hi hj hd hlt hπ' hca hp rest _
          (fun _ _ => rfl) hholds⟩
      simp only [hdec, ↓reduceIte]
      refine List.mem_filterMap.mpr ⟨(.KD carrier, kd), List.mk_mem_zipIdx_iff_getElem?.mpr hPkd,
        ?_⟩
      simp only [hno, hfound, Bool.false_eq_true, ↓reduceIte, Option.map_some, chainLinkCase]

/-- **`chainStep`, extending the valuation, with its supply**: one of the cases of the first
link of the chain between two positions (`chainStepAtBranches_extends`). -/
theorem chainStep_caseExtends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} {cases : List (Supply × Ctx Sig)}
    (hred : checkChainStepAtReduction registry next ctx s k t l = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkChainStepAtReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [List.contains_iff_mem] at hg
  split at hred
  · rename_i a u ha hu
    simp only [Option.some.injEq] at hred
    subst hred
    obtain ⟨ns, hns, ha'⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨nt, hnt, hu'⟩ := Option.bind_eq_some_iff.mp hu
    exact chainStepAtBranches_extends registry htr hπ hnext henv hg
      (mem_nodesAt (List.mem_of_mem_head? hns)) ha' (mem_nodesAt (List.mem_of_mem_head? hnt)) hu'
  · simp at hred

/-- **`chainStep` on a chain between two positions is sound on every trace of the registry**: a
context realized on it, with the chain, stays realized in one of the cases of the chain's first
link (`chainStep_caseExtends`). -/
theorem checkChainStepAtReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {next : Supply} (ctx : Ctx Sig)
    (hnext : next.Bounds ctx)
    (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) (cases : List (Supply × Ctx Sig))
    (hred : checkChainStepAtReduction registry next ctx s k t l = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (chainStep_caseExtends registry htr hπ hnext hred henv)

end Tamalean.Metatheory.Refutation.Checker
