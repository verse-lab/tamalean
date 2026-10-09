import Tamalean.Engine.Proof.Checker.KdChains
import Tamalean.Core.Normalized.DeconChain
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Checker.ExploitSound

/-!
# Where a `KD` comes from: the proofs

The soundness of the two reductions on chains of deconstruction steps (`KdChains.lean`), on
every trace of the registry: no hypothesis on fresh names, and none on redundancy.

Each is proved in the form that **extends the valuation**: from a valuation under which the
context holds, a valuation that agrees with it below the context's ceilings (`ctxTermCeil`,
`ctxSlotCeil`) and under which a branch holds (`kdSource_extends`,
`chainStepBranches_extends`).  The checker needs less, that a branch is realized by some
valuation (`checkKdSourceReduction_sound`, `checkChainStepReduction_sound`, corollaries).  The
stronger form is for a use on a part of a context: what it gives then holds together with the
rest of the context, under the one valuation.

* `stepRecord_holds`: the record of a step holds at a step of its rule, under a valuation that
  gives the instance;
* `kdSource_extends`: a `KD` in a state (in the context, or in the loose record of one of its
  nodes, `Ctx.expand`) is the end of a chain from a received output
  (`kdChain_of_inState`, which needs that only `irecv` and deconstruction rules conclude `KD`,
  `GRuleRegistry.kdFromOutputs`, which the registry's evidence records); the new slot is the
  receiving step's position and the new metavariable the output;
* `chainStepBranches_extends`: by cases on the chain.  It ends at its start, and the equations
  between the parts of its two ends hold (`unifyParts_sound`); or its first step is a step of a
  deconstruction rule of the registry, whose record holds there with the rule's parameters
  renamed above the context's metavariables, and the step's `KU` premises are logged before it
  (`withExploit_extends`, at the slots after the step's).  It needs no fact about the registry.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The record of a step -/

/-- **The record of a step holds at a step of its rule**, under a valuation that gives the
instance: one under which `σ`'s pattern of each parameter of the rule has the step's value,
up to the normalizer.  The record is the step's node. -/
theorem stepRecord_holds (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId)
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
  simp only [stepRecord, Node.conclusions, List.map_map, List.mem_cons, List.mem_map,
    Function.comp_apply] at hx
  rcases hx with rfl | ⟨C, hC, rfl⟩
  · exact hn
  · exact Node.conclusion_holds htr hn hC

/-! ## Where a `KD` comes from -/

/-- **`kdSource`, extending the valuation**: on a trace of a registry in which only `irecv` and
deconstruction rules conclude `KD` (`kdFromOutputs`), a valuation under which the context
holds, with a `KD u` in the state at `#s`, extends to one under which the branch holds: the new
metavariable is the output received, the new slot the step that received it.  The two agree
below the context's ceilings. -/
theorem kdSource_extends (registry : GRuleRegistry Sig) (hB : registry.kdFromOutputs)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {ctx : Ctx Sig}
    {u : Sig.GTermPattern} {s : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hmem : Constraint.factInState (.KD u) s ∈ ctx.expand) :
    ∃ tv' iv', (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ c ∈ kdSourceBranch ctx u s, c.holds registry dt tv' iv' π := by
  -- the `KD` in the state at `#s` ends a chain from a received output `o`, at the step `c₀`
  obtain ⟨st, hst, hkd⟩ := Ctx.expand_holds htr henv _ hmem
  rw [evalT_KD] at hkd
  obtain ⟨c₀, o, k, hc₀, hks, hir, hout, hchain⟩ := kdChain_of_inState hB htr _ hst hkd
  have htheory := registry.step_theory htr hc₀
  -- the output is the value of `irecv`'s parameter at that step, so it is normalized
  have hval : registry.theory.normTerm ((dt[c₀]'hc₀).valuation AttackerRules.x_id) = o := by
    obtain ⟨fp, hfp, hev⟩ := GStep.mem_premise.mp hout
    rw [hir] at hfp
    simp only [AttackerRules.irecv, List.mem_singleton] at hfp
    subst hfp
    rw [htheory, evalT_Out, GTermPattern.eval_metaVar] at hev
    exact GFact.Out.inj hev
  have ho : registry.theory.normTerm o = o := by
    rw [← hval, registry.theory.normTerm_idempotent]
  -- the new metavariable is the output, the new slot the receiving step
  obtain ⟨tv', htv'⟩ : ∃ tv' : Sig.TermValuation,
      tv' = fun id => if id = ⟨ctxTermCeil ctx⟩ then o else tv id := ⟨_, rfl⟩
  obtain ⟨iv', hiv'⟩ : ∃ iv' : TimeValuation,
      iv' = fun x => if x = ⟨ctxSlotCeil ctx⟩ then c₀ else iv x := ⟨_, rfl⟩
  have htvm : tv' ⟨ctxTermCeil ctx⟩ = o := by
    rw [htv']
    exact ite_eq_left rfl
  have hivc : iv' ⟨ctxSlotCeil ctx⟩ = c₀ := by
    rw [hiv']
    exact ite_eq_left rfl
  have htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m := by
    intro m hm
    have hne : m ≠ ⟨ctxTermCeil ctx⟩ := fun heq => by
      rw [heq] at hm
      exact Nat.lt_irrefl _ hm
    rw [htv']
    exact ite_eq_right hne
  have hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x := by
    intro x hx
    have hne : x ≠ ⟨ctxSlotCeil ctx⟩ := fun heq => by
      rw [heq] at hx
      exact Nat.lt_irrefl _ hx
    rw [hiv']
    exact ite_eq_right hne
  refine ⟨tv', iv', htv, hiv, ?_⟩
  have hivs : iv' s = iv s :=
    hiv s (slot_lt_ctxSlotCeil_expand hmem (by simp [Constraint.timeMetas]))
  have hu : registry.theory.normTerm (u.eval tv') = registry.theory.normTerm (u.eval tv) := by
    rw [GTermPattern.eval_congr u fun id hid =>
      htv id (le_ctxTermCeil_of_mem_expand hmem (by simpa [Constraint.termMetas] using hid))]
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s₁, _, hpre, htrans⟩ := hsteps.decompose hc₀
  intro x hx
  simp only [kdSourceBranch, recvRecord, List.mem_append, List.mem_singleton] at hx
  rcases hx with ((hx | rfl) | rfl) | hx
  · -- the receiving step's record: `Out ?t` and `KD ?t` are the step's `Out o` and `KD o`
    rw [← hir] at hx
    refine stepRecord_holds registry htr _ _ tv' iv' hc₀ hivc (fun y hy => ?_) x hx
    rw [hir] at hy
    simp only [AttackerRules.irecv, List.mem_singleton] at hy
    subst hy
    rw [GTermPattern.eval_metaVar, htvm, ho, hval]
  · -- the receiving step comes before `#s`
    simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    rw [hivc, hivs]
    exact Nat.lt_of_le_of_lt hchain.le hks
  · -- the chain from the output to the `KD` of the state
    simp only [Constraint.holds, GTermPattern.evalT, GTermPattern.eval_metaVar, htvm, ho, hu,
      hivs]
    rw [hivc]
    exact ⟨k, hchain, hks⟩
  · exact (Constraint.holds_congr registry dt iv' x
        (fun id hid => htv id (le_ctxTermCeil_of_mem hx hid))).mpr
      ((Constraint.holds_congr_iv registry dt tv x
        (fun y hy => hiv y (slot_lt_ctxSlotCeil hx hy))).mpr (henv x hx))

/-- **`kdSource` is sound on every trace**: the reduction is accepted only when the registry's
evidence records that only `irecv` and deconstruction rules conclude `KD`
(`RegistryEvidence.kdFromOutputs_sound`), and then a context realized on a trace stays realized
with the receiving step, its output and the chain from it (`kdSource_extends`). -/
theorem checkKdSourceReduction_sound (registry : GRuleRegistry Sig)
    [E : RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (ctx : Ctx Sig)
    (u : Sig.GTermPattern) (s : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKdSourceReduction registry ctx u s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  simp only [checkKdSourceReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨tv', iv', -, -, h⟩ :=
    kdSource_extends registry (E.kdFromOutputs_sound hg.1) htr henv hg.2
  exact ⟨_, List.mem_singleton_self _, tv', iv', π, hπ, h⟩

/-! ## One step of a chain -/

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
      ∀ e ∈ unifyPartsN T.argwise n l r,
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
            obtain ⟨rfl, hop, _⟩ := hc
            rw [List.mem_flatMap] at he
            obtain ⟨⟨x, y⟩, hxy, he⟩ := he
            apply ih x y _ e he
            simp only [GTermPattern.eval_func] at h
            rw [T.argwise_sound f hop, T.argwise_sound f hop] at h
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
  exact ⟨unifyPartsN T.argwise alignDepth l r, by simp [unifyParts, hno],
    unifyPartsN_sound T tv alignDepth l r h⟩

/-- A rule's fact with its parameters renamed above `off` has, under the valuation that reads a
step's values there, the value it has under the step's valuation. -/
theorem evalT_renamed (T : GTheory Sig) (off : Nat) (qv val : Sig.TermValuation)
    (P : GFactPattern Sig) :
    (P.subst (Bindings.toSubstOffset ([] : Bindings Sig) off)).evalT T (freshVal off qv val) =
      P.evalT T val := by
  unfold GFactPattern.evalT
  rw [toSubstOffset_eval ([] : Bindings Sig) off qv val P
    (fun _ _ hsome => by simp [Bindings.lookup] at hsome)]

/-- A parameter, renamed above `off`, has under the extended valuation the value it has at the
step. -/
theorem toSubstOffset_eval_meta (off : Nat) (qv val : Sig.TermValuation) (y : TermMetaId) :
    ((Bindings.toSubstOffset ([] : Bindings Sig) off) y).eval (freshVal off qv val) = val y := by
  simp only [Bindings.toSubstOffset, Bindings.lookup, List.find?_nil, Option.map_none,
    Option.getD_none, GTermPattern.eval_metaVar]
  exact freshVal_offset y

/-- **`chainStep`, extending the valuation**: on a trace of the registry, a valuation under which
the context holds, with the chain from `KD t` at `#c` to `KD u` before `#s`, extends to one
under which one of the cases holds.  Either the chain ends at its start, its two ends have one
value, and the valuation is the same; or its first step is an instance of a deconstruction rule
of the registry, the new slot is that step and the new metavariables its parameters.  The two
valuations agree below the context's ceilings.  No fact about the registry is needed: a chain's
steps are of deconstruction rules by what a chain is. -/
theorem chainStepBranches_extends (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {ctx : Ctx Sig} {t u : Sig.GTermPattern}
    {c s : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) (hmem : Constraint.kdChain t c u s ∈ ctx) :
    ∃ ctx' ∈ chainStepBranches registry ctx t c u s, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π := by
  obtain ⟨k, hchain, hks⟩ := henv _ hmem
  simp only [GTermPattern.evalT] at hchain
  generalize hi : iv c = i at hchain
  generalize hT : registry.theory.normTerm (t.eval tv) = T at hchain
  generalize hU : registry.theory.normTerm (u.eval tv) = U at hchain
  cases hchain with
  | here hi' hc =>
      -- the chain ends at its start: the two ends have one value
      have heq : registry.theory.normTerm
            ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
              t).eval tv) =
          registry.theory.normTerm
            ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
              u).eval tv) := by
        rw [resolveN_sound registry.theory tv (ctxDefs_sound registry henv),
          resolveN_sound registry.theory tv (ctxDefs_sound registry henv), hT, hU]
      obtain ⟨eqs, heqs, hsound⟩ := unifyParts_sound registry.theory tv heq
      refine ⟨eqs.map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx, ?_, tv, iv,
        fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      · simp only [chainStepBranches, heqs, List.mem_append, List.mem_singleton, true_or]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
          exact hsound e he
        · exact henv x hx
  | @step _ j _ _ M _ hi' hc hij hj hd hp hm rest =>
      -- its first step is the step at `j`, of a deconstruction rule of the registry
      obtain ⟨⟨carrier, keys, ρ⟩, hdes⟩ := Option.isSome_iff_exists.mp hd
      have htheory := registry.step_theory htr hj
      have hcarrier := ((GStep.kd_of_destruction hdes T).1).mp hp
      have hconcl := ((GStep.kd_of_destruction hdes M).2).mp hm
      rw [htheory] at hcarrier hconcl
      -- the new slot is the step, the new metavariables the step's parameters
      obtain ⟨tv', htv'⟩ : ∃ tv' : Sig.TermValuation,
          tv' = freshVal (ctxTermCeil ctx) tv (dt[j]'hj).valuation := ⟨_, rfl⟩
      obtain ⟨iv', hiv'⟩ : ∃ iv' : TimeValuation,
          iv' = fun x => if x = ⟨ctxSlotCeil ctx⟩ then j else iv x := ⟨_, rfl⟩
      have hivd : iv' ⟨ctxSlotCeil ctx⟩ = j := by
        rw [hiv']
        exact ite_eq_left rfl
      have htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m := by
        intro m hm
        rw [htv']
        exact freshVal_lt hm
      have hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x := by
        intro x hx
        have hne : x ≠ ⟨ctxSlotCeil ctx⟩ := fun heq => by
          rw [heq] at hx
          exact Nat.lt_irrefl _ hx
        rw [hiv']
        exact ite_eq_right hne
      have henv' : ∀ x ∈ ctx, x.holds registry dt tv' iv' π := fun x hx =>
        (Constraint.holds_congr registry dt iv' x
            (fun id hid => htv id (le_ctxTermCeil_of_mem hx hid))).mpr
          ((Constraint.holds_congr_iv registry dt tv x
            (fun y hy => hiv y (slot_lt_ctxSlotCeil hx hy))).mpr (henv x hx))
      have hivc : iv' c = iv c :=
        hiv c (slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas]))
      have hivs : iv' s = iv s :=
        hiv s (slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas]))
      have ht' : registry.theory.normTerm (t.eval tv') = T := by
        rw [GTermPattern.eval_congr t fun id hid =>
          htv id (le_ctxTermCeil_of_mem hmem (by simp [Constraint.termMetas, hid])), hT]
      have hu' : registry.theory.normTerm (u.eval tv') = U := by
        rw [GTermPattern.eval_congr u fun id hid =>
          htv id (le_ctxTermCeil_of_mem hmem (by simp [Constraint.termMetas, hid])), hU]
      -- a pattern of the rule, renamed, has under `tv'` the value it has at the step
      have hren : ∀ P : GFactPattern Sig,
          (P.subst (Bindings.toSubstOffset ([] : Bindings Sig) (ctxTermCeil ctx))).evalT
              registry.theory tv' = P.evalT registry.theory (dt[j]'hj).valuation := fun P => by
        rw [htv']
        exact evalT_renamed registry.theory _ tv _ P
      have hrenT : ∀ p : Sig.GTermPattern,
          registry.theory.normTerm
              ((p.subst (Bindings.toSubstOffset ([] : Bindings Sig) (ctxTermCeil ctx))).eval
                tv') =
            registry.theory.normTerm (p.eval (dt[j]'hj).valuation) := fun p => by
        have h := hren (.KD p)
        simp only [GFactPattern.subst, evalT_KD] at h
        exact GFact.KD.inj h
      -- the rule's `KD` premise, renamed, has the value of the chain's start
      have heq : registry.theory.normTerm
            ((carrier.subst (Bindings.toSubstOffset ([] : Bindings Sig) (ctxTermCeil ctx))).eval
              tv') =
          registry.theory.normTerm
            ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
              t).eval tv') := by
        rw [resolveN_sound registry.theory tv' (ctxDefs_sound registry henv'), ht', hrenT,
          hcarrier]
      obtain ⟨eqs, heqs, hsound⟩ := unifyParts_sound registry.theory tv' heq
      obtain ⟨_, hsteps⟩ := id htr
      obtain ⟨s₁, _, hpre, htrans⟩ := hsteps.decompose hj
      -- the step's record, with its `KU` premises logged before it at the slots after `#d`
      have hrec := stepRecord_holds (π := π) registry htr _ _ tv' iv' hj hivd (fun y _ => by
          rw [htv', toSubstOffset_eval_meta])
      have hrecSlots : ∀ x ∈ stepRecord (dt[j]'hj).lawfulRule
          (Bindings.toSubstOffset ([] : Bindings Sig) (ctxTermCeil ctx)) ⟨ctxSlotCeil ctx⟩,
          ∀ y ∈ x.timeMetas, y.val < ctxSlotCeil ctx + 1 := by
        intro x hx y hy
        simp only [stepRecord, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨_, _, rfl⟩ <;>
          simp only [Constraint.timeMetas, List.mem_singleton] at hy <;> subst hy <;>
          exact Nat.lt_succ_self _
      obtain ⟨iv'', hagree, hex⟩ := withExploit_extends registry htr hπ hrec hrecSlots
      -- the slots of the branch other than the exploitation's are below `#d + 1`
      have hcl : c.val < ctxSlotCeil ctx :=
        slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas])
      have hsl : s.val < ctxSlotCeil ctx :=
        slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas])
      have hmove : ∀ x : Constraint Sig, (∀ y ∈ x.timeMetas, y = c ∨ y.val = ctxSlotCeil ctx ∨
          y = s) → x.holds registry dt tv' iv' π → x.holds registry dt tv' iv'' π :=
        fun x hy h => (Constraint.holds_congr_iv registry dt tv' x fun y hy' => hagree y (by
          rcases hy y hy' with rfl | h | rfl <;> omega)).mpr h
      refine ⟨_, List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨(dt[j]'hj).lawfulRule, htrans.rule_mem, by simp only [hdes, heqs]; rfl⟩), tv', iv'',
        htv, fun x hx => by rw [hagree x (by omega)]; exact hiv x hx, ?_⟩
      intro x hx
      simp only [chainNode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hx
      rcases hx with ((((rfl | rfl) | hx) | ⟨e, he, rfl⟩) | rfl) | hx
      · -- the chain's start comes before the step
        refine hmove _ (fun y hy => ?_) ?_
        · simp [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
          rcases hy with rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
        simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        rw [hivc, hivd, hi]
        exact hij
      · -- and the step before the stop
        refine hmove _ (fun y hy => ?_) ?_
        · simp [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
          rcases hy with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
        simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        rw [hivd, hivs]
        exact Nat.lt_of_le_of_lt rest.le hks
      · -- the step's record, and its `KU` premises logged before it
        exact hex x hx
      · refine hmove _ (fun y hy => ?_) ?_
        · simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
        simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        exact hsound e he
      · -- the chain goes on from the step's conclusion
        refine hmove _ (fun y hy => ?_) ?_
        · simp only [Constraint.timeMetas, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
        simp only [Constraint.holds, GTermPattern.evalT, hrenT, hconcl, hu', hivs]
        rw [hivd]
        exact ⟨k, rest, hks⟩
      · exact (Constraint.holds_congr_iv registry dt tv' x fun y hy => hagree y
          (Nat.lt_succ_of_lt (slot_lt_ctxSlotCeil hx hy))).mpr (henv' x hx)

/-- **`chainStep` is sound on every trace of the registry**: a context realized on it, with a
chain, stays realized in one of the cases of the chain's first step
(`chainStepBranches_extends`). -/
theorem checkChainStepReduction_sound (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (c : TimeMetaId) (u : Sig.GTermPattern) (s : TimeMetaId)
    (ctxs : List (Ctx Sig))
    (hred : checkChainStepReduction registry ctx t c u s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  simp only [checkChainStepReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [List.contains_iff_mem] at hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨ctx', hctx', tv', iv', -, -, h⟩ := chainStepBranches_extends registry htr hπ henv hg
  exact ⟨ctx', hctx', tv', iv', π, hπ, h⟩

end Tamalean.Core.Refutation.Checker
