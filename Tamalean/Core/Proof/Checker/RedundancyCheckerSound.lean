import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Core.Proof.Checker.RefutationCheckerSound
import Tamalean.Core.Proof.Checker.KdChainsSound
import Tamalean.Core.NonRedundant.TraceSurgery
import Tamalean.Core.Theory.UnionNormalForm

/-!
# The plan checker over non-redundant traces: the proofs

The evidence of the reductions that need non-redundant traces (`ReductionEvidence`, its certificate
`ReductionEvidenceSound`), the data the checker reads off the criteria
(`RedundancyCriteria.checkerData`), `LeavesClosedR`, and the soundness of the checker over
non-redundant traces (`checkPlanR_sound`, `checkReductionPrunedR_step`, `leavesClosedR_sound`).  The
code they are about is in `RedundancyChecker.lean`.

The soundness theorems take sources certified over the traces the criteria keep
(`SourceRefinement.SoundOn R.NonRedundant`): sources certified over every trace are
(`SourceRefinement.Sound.soundOn`), and so is a source that leaves out the cases the criteria rule
out.  The checker over every trace takes sources certified over every trace only
(`checkPlan_sound`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## The evidence of the reductions that need non-redundant traces -/

/-- **What eager splitting of `f`-applications needs**: on every valid trace meeting `NR`, a
logged `KU (f(a₁, …, aₙ))` with `n` arguments has each `KU aₖ` logged strictly earlier.  It
holds when the criteria rule out that such a term was coerced from deconstruction knowledge
(Tamarin's normal-form condition N2) and nothing but `f`'s construction rule builds one. -/
def TransparentSplit (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop)
    (f : Sig.FunSym) (n : Nat) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (j : Nat) (hj : j < dt.length)
    (args : List Sig.GTerm), args.length = n → GAction.KU (.func f args) ∈ (dt[j]'hj).label →
      ∀ a ∈ args, ∃ k, ∃ hk : k < dt.length, k < j ∧ GAction.KU a ∈ (dt[k]'hk).label

/-- Splitting that is sound on the traces meeting `NR` is sound on those meeting anything
stronger. -/
theorem TransparentSplit.weaken {registry : GRuleRegistry Sig}
    {NR NR' : GDetailedTrace Sig → Prop} {f : Sig.FunSym} {n : Nat}
    (h : TransparentSplit registry NR f n) (hw : ∀ dt, NR' dt → NR dt) :
    TransparentSplit registry NR' f n :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **Elements first**: every step that logs `KU t` for a union `t` at `u` comes after steps that
log the `KU` of each element of `t` (`unionElements`: the arguments of the flattened union).  It
is what Tamarin's `insertAction` reads of a `KU` action of a union, the redundancy criterion for
unions (`RedundancyUnion.lean`), and what eager splitting of a union needs (`UnionSplit`). -/
def ElementsFirst (u : Sig.FunSym) (dt : GDetailedTrace Sig) : Prop :=
  ∀ (j : Nat) (hj : j < dt.length) (t : Sig.GTerm), GAction.KU t ∈ (dt[j]'hj).label →
    ∀ e ∈ unionElements u t, ∃ k, ∃ hk : k < dt.length, k < j ∧ GAction.KU e ∈ (dt[k]'hk).label

/-- **What eager splitting of a union at `u` needs**: `u` is a union of the registry's carrier
(`GTheory.UnionCarrier`: the elements of an instance are those of its parts' normal forms), and
on every valid trace meeting `NR` the elements of a union are known before it
(`ElementsFirst`). -/
structure UnionSplit (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop)
    (u : Sig.FunSym) : Prop where
  carrier : registry.theory.UnionCarrier u
  elementsFirst : ∀ dt, registry.ValidTrace dt → NR dt → ElementsFirst u dt

theorem UnionSplit.weaken {registry : GRuleRegistry Sig} {NR NR' : GDetailedTrace Sig → Prop}
    {u : Sig.FunSym} (h : UnionSplit registry NR u) (hw : ∀ dt, NR' dt → NR dt) :
    UnionSplit registry NR' u :=
  ⟨h.carrier, fun dt hv hn => h.elementsFirst dt hv (hw dt hn)⟩

/-- **What merging two logged `KU` needs**: on every valid trace meeting `NR`, two steps that log
the same `KU u` are one step.  It holds on the traces where the attacker derives each `KU` fact
once (Tamarin's normal-form condition N5↑). -/
def KUUnique (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
    (u : Sig.GTerm), GAction.KU u ∈ (dt[i]'hi).label → GAction.KU u ∈ (dt[j]'hj).label → i = j

/-- **What merging two conclusions `KD` needs**: on every valid trace meeting `NR`, two steps that
conclude the same `KD u` are one step (Tamarin's normal-form condition N5↓). -/
def KDUnique (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
    (u : Sig.GTerm), GFact.KD u ∈ (dt[i]'hi).conclusion → GFact.KD u ∈ (dt[j]'hj).conclusion →
      i = j

theorem KUUnique.weaken {registry : GRuleRegistry Sig} {NR NR' : GDetailedTrace Sig → Prop}
    (h : KUUnique registry NR) (hw : ∀ dt, NR' dt → NR dt) : KUUnique registry NR' :=
  fun dt hv hn => h dt hv (hw dt hn)

theorem KDUnique.weaken {registry : GRuleRegistry Sig} {NR NR' : GDetailedTrace Sig → Prop}
    (h : KDUnique registry NR) (hw : ∀ dt, NR' dt → NR dt) : KDUnique registry NR' :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **What ordering a deconstruction before a construction needs**: on every valid trace meeting
`NR`, a step concluding `KD u` comes before a step logging `KU u`, and that step is a `coerce`
unless `u` is an application of one of the heads `heads`, with its arity.  It holds on the traces
where the attacker deconstructs a message before he constructs it (Tamarin's normal-form
condition N6). -/
def KDBeforeKU (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop)
    (heads : List (Sig.FunSym × Nat)) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
    (u : Sig.GTerm), GFact.KD u ∈ (dt[i]'hi).conclusion → GAction.KU u ∈ (dt[j]'hj).label →
      i < j ∧ ((dt[j]'hj).lawfulRule = AttackerRules.coerce Sig ∨
        ∃ p ∈ heads, ∃ args : List Sig.GTerm, args.length = p.2 ∧ u = .func p.1 args)

theorem KDBeforeKU.weaken {registry : GRuleRegistry Sig} {NR NR' : GDetailedTrace Sig → Prop}
    {heads : List (Sig.FunSym × Nat)} (h : KDBeforeKU registry NR heads)
    (hw : ∀ dt, NR' dt → NR dt) : KDBeforeKU registry NR' heads :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **The evidence the checker's reductions that need non-redundant traces take from the criteria
`R`**, kept on the checker's side: the criteria themselves know no checker.  It is the data the
kernel evaluates when it checks a plan; its certificate is `ReductionEvidenceSound`.
`transparent` names the transparent constructors, with their arity, whose applications the
checker splits eagerly (`Reduction.kuImplicit`); `kuUnique` and `kdUnique` enable the merges of
two slots that log one `KU` (`Reduction.kuUnique`) or conclude one `KD` (`Reduction.kdUnique`);
`kdBeforeKu` enables the ordering of a deconstruction before a construction
(`Reduction.kdBeforeKu`); `unions` names the union symbols whose logged `KU` the checker splits
into the elements' (`Reduction.kuImplicit` at a union); `kdChains` records a fact about the
registry, not about the criteria: only the rule that receives an output and the deconstruction
rules conclude `KD` (`GRuleRegistry.kdFromOutputsB`), decided once per model and carried here so
that no reduction evaluates it again.  Every criteria have evidence (`ReductionEvidence.none`); a
model registers its own for its criteria (the frontend does, `Builtin.evidence`,
`Builtin.mergeEvidence`, `Builtin.unionEvidence`). -/
class ReductionEvidence {registry : GRuleRegistry Sig} (R : RedundancyCriteria registry) where
  /-- The heads, with their arity, whose logged `KU` the checker splits into the arguments'. -/
  transparent : List (Sig.FunSym × Nat) := []
  /-- The checker merges two slots logging one `KU`. -/
  kuUnique : Bool := false
  /-- The checker merges two slots concluding one `KD`. -/
  kdUnique : Bool := false
  /-- The checker orders a deconstruction before a construction of one term. -/
  kdBeforeKu : Bool := false
  /-- The criteria include the fresh-names criterion: no step concludes `KD` of a term without a
  fresh name.  It enables no reduction, and has no certificate: only what builds or checks a
  concrete trace reads it (`CriteriaData.freshNames`). -/
  freshNames : Bool := false
  /-- The union symbols whose logged `KU` the checker splits into the elements'. -/
  unions : List Sig.FunSym := []
  /-- In the registry only `irecv` and the deconstruction rules conclude `KD`, so that a `KD` is
  the end of a chain of deconstruction steps from a received output: the checker takes a `KD`
  back to an output (`Reduction.kdSource`) and unfolds the chain (`Reduction.chainStep`). -/
  kdChains : Bool := false

/-- **The certificate of the evidence**: on the traces the criteria keep, every head it names
splits (`TransparentSplit`), the merges and the ordering it enables hold (`KUUnique`,
`KDUnique`, and `KDBeforeKU` with the evidence's transparent heads), and every union symbol it
names splits into its elements (`UnionSplit`); and the registry has the fact `kdChains` records
(`GRuleRegistry.kdFromOutputsB`).  The
soundness of the checker over non-redundant traces takes it; every evidence below has one, and a
model registers one for its own (the frontend does, `Builtin.evidence_sound`,
`Builtin.mergeEvidence_sound`, `Builtin.unionEvidence_sound`). -/
class ReductionEvidenceSound {registry : GRuleRegistry Sig} (R : RedundancyCriteria registry)
    [e : ReductionEvidence R] : Prop where
  transparent_sound : ∀ p ∈ e.transparent, TransparentSplit registry R.NonRedundant p.1 p.2
  kuUnique_sound : e.kuUnique = true → KUUnique registry R.NonRedundant
  kdUnique_sound : e.kdUnique = true → KDUnique registry R.NonRedundant
  kdBeforeKu_sound : e.kdBeforeKu = true → KDBeforeKU registry R.NonRedundant e.transparent
  unions_sound : ∀ u ∈ e.unions, UnionSplit registry R.NonRedundant u
  kdChains_sound : e.kdChains = true → registry.kdFromOutputsB = true

/-- **No evidence**, which every criteria have: it enables no reduction. -/
instance (priority := low) ReductionEvidence.none {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) : ReductionEvidence R := {}

instance (priority := low) ReductionEvidence.none_sound {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) :
    @ReductionEvidenceSound Sig registry R (ReductionEvidence.none R) :=
  ⟨fun _ hp => (nomatch hp), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun _ hu => (nomatch hu), fun h => (nomatch h)⟩

/-- The evidence of criteria is evidence of the criteria that extend them. -/
instance ReductionEvidence.extend {registry : GRuleRegistry Sig} {R : RedundancyCriteria registry}
    [e : ReductionEvidence R] {S : RedundancyStep registry R.NonRedundant} :
    ReductionEvidence (R.extend S) where
  transparent := e.transparent
  kuUnique := e.kuUnique
  kdUnique := e.kdUnique
  kdBeforeKu := e.kdBeforeKu
  freshNames := e.freshNames
  unions := e.unions
  kdChains := e.kdChains

instance ReductionEvidence.extend_sound {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} [e : ReductionEvidence R] [h : ReductionEvidenceSound R]
    {S : RedundancyStep registry R.NonRedundant} :
    @ReductionEvidenceSound Sig registry (R.extend S) ReductionEvidence.extend :=
  ⟨fun p hp => (h.transparent_sound p hp).weaken fun _ h => h.1,
    fun hk => (h.kuUnique_sound hk).weaken fun _ h => h.1,
    fun hk => (h.kdUnique_sound hk).weaken fun _ h => h.1,
    fun hk => (h.kdBeforeKu_sound hk).weaken fun _ h => h.1,
    fun u hu => (h.unions_sound u hu).weaken fun _ h => h.1, h.kdChains_sound⟩

/-- …and of the same criteria without their forbidden patterns, which keep the same traces. -/
instance ReductionEvidence.withoutPatterns {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} [e : ReductionEvidence R] :
    ReductionEvidence R.withoutPatterns where
  transparent := e.transparent
  kuUnique := e.kuUnique
  kdUnique := e.kdUnique
  kdBeforeKu := e.kdBeforeKu
  freshNames := e.freshNames
  unions := e.unions
  kdChains := e.kdChains

instance ReductionEvidence.withoutPatterns_sound {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} [e : ReductionEvidence R] [h : ReductionEvidenceSound R] :
    @ReductionEvidenceSound Sig registry R.withoutPatterns ReductionEvidence.withoutPatterns :=
  ⟨h.transparent_sound, h.kuUnique_sound, h.kdUnique_sound, h.kdBeforeKu_sound, h.unions_sound,
    h.kdChains_sound⟩

/-- The criteria contribute to the checker over non-redundant traces: a forbidden pattern, or
evidence for a reduction. -/
def _root_.Tamalean.Core.RedundancyCriteria.hasHooks {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) [e : ReductionEvidence R] : Bool :=
  !R.patterns.isEmpty || !e.transparent.isEmpty || e.kuUnique || e.kdUnique || e.kdBeforeKu ||
    !e.unions.isEmpty || e.kdChains

/-! ## What the checker reads from the criteria -/

/-- **The data the checker reads from the criteria `R`** and their evidence: the checks of their
forbidden patterns, the heads and the union symbols the evidence names, the merges and the
ordering it enables, and the registry fact it records. -/
def _root_.Tamalean.Core.RedundancyCriteria.checkerData {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) [e : ReductionEvidence R] : CriteriaData Sig where
  patterns := R.patterns.map (·.check)
  transparent := e.transparent
  kuUnique := e.kuUnique
  kdUnique := e.kdUnique
  kdBeforeKu := e.kdBeforeKu
  freshNames := e.freshNames
  unions := e.unions
  kdChains := e.kdChains

/-! ## Reading a context after its definitions -/

section Resolved

variable {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
  {iv : TimeValuation} {ctx : Ctx Sig}

/-- **What a logged `KU` read after the definitions gives**: for a `res` that keeps the value of
every pattern under the realization, as the substitution of the context's definitions does
(`resolveN_sound`), the step at `#j` logs `KU` of the value of `t`. -/
theorem logsKUAfter_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {t : Sig.GTermPattern} {j : TimeMetaId} (h : logsKUAfter res ctx (res t) j = true) :
    ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  split at hb
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨rfl, ha⟩ := hb
    have ho := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, evalT_actKU] at ho
    rw [← hres t, ← ha, hres a]
    exact ho
  · simp at hb

/-- A logging read after the definitions is at a slot of the context. -/
theorem logsKUAfter_slot {res : Sig.GTermPattern → Sig.GTermPattern} {t : Sig.GTermPattern}
    {j : TimeMetaId} (h : logsKUAfter res ctx t j = true) : ∃ c ∈ ctx, j ∈ c.timeMetas := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  split at hb
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact ⟨_, hc, by
      simp [Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
        TraceFormula.timeMetas]⟩
  · simp at hb

/-- The same for a recorded conclusion `KD`: the step at `#i` concludes `KD` of the value of
`t`. -/
theorem concludesKDAfter_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {t : Sig.GTermPattern} {i : TimeMetaId} (h : concludesKDAfter res ctx (res t) i = true) :
    ∃ hi : iv i < dt.length,
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  split at hb
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨rfl, ha⟩ := hb
    have ho := henv _ hc
    simp only [Constraint.holds, evalT_KD] at ho
    rw [← hres t, ← ha, hres a]
    exact ho
  · simp at hb

/-- The same for a `KD` in a state: the state before `#i` holds `KD` of the value of `t`. -/
theorem holdsKDAfter_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {t : Sig.GTermPattern} {i : TimeMetaId} (h : holdsKDAfter res ctx (res t) i = true) :
    ∃ s, GSteps registry initialState (dt.take (iv i)) s ∧
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ s := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  split at hb
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨rfl, ha⟩ := hb
    have ho := henv _ hc
    simp only [Constraint.holds, evalT_KD] at ho
    rw [← hres t, ← ha, hres a]
    exact ho
  · simp at hb

/-- The substitution of a realized context's definitions keeps the value of every pattern. -/
theorem resolveN_ctxDefs_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) (n : Nat)
    (p : Sig.GTermPattern) :
    registry.theory.normTerm ((resolveN (ctxDefs registry.theory ctx) n p).eval tv) =
      registry.theory.normTerm (p.eval tv) :=
  resolveN_sound registry.theory tv (ctxDefs_sound registry henv) n p

end Resolved

/-! ## Eager splitting of transparent constructor applications -/

theorem mem_kuImplicitAdded {c : Nat} {j : TimeMetaId} :
    ∀ {k : Nat} {as : List Sig.GTermPattern} {x : Constraint Sig},
      x ∈ kuImplicitAdded c j k as → ∃ m, ∃ hm : m < as.length,
        x = Constraint.observed (.KU as[m]) ⟨c + k + m⟩ ∨ x = Constraint.ltIdx ⟨c + k + m⟩ j
  | _, [], _, h => by simp [kuImplicitAdded] at h
  | k, a :: as, x, h => by
      simp only [kuImplicitAdded, List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact ⟨0, by simp, .inl (by simp)⟩
      · exact ⟨0, by simp, .inr (by simp)⟩
      · obtain ⟨m, hm, hx⟩ := mem_kuImplicitAdded h
        refine ⟨m + 1, by simpa using hm, ?_⟩
        have hcm : c + (k + 1) + m = c + k + (m + 1) := by omega
        simpa [hcm] using hx

/-- **The context with the logged `KU` of `as` at fresh slots before `#j` is realized**, when each
was logged before the step of `#j`: the fresh slots take the positions of those steps. -/
theorem realized_kuImplicitAdded {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {j : TimeMetaId} {x : Constraint Sig}
    (hx : x ∈ ctx) (hjx : j ∈ x.timeMetas) (as : List Sig.GTermPattern)
    (hw : ∀ m (hm : m < as.length), ∃ k, ∃ hk : k < dt.length, k < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[k]'hk).label) :
    CtxRealized registry dt (kuImplicitAdded (ctxSlotCeil ctx) j 0 as ++ ctx) := by
  let w : Nat → Nat := fun m => if h : m < as.length then Classical.choose (hw m h) else 0
  have hwspec : ∀ m (hm : m < as.length), ∃ hk : w m < dt.length, w m < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[w m]'hk).label := by
    intro m hm
    simp only [w, hm, ↓reduceDIte]
    exact Classical.choose_spec (hw m hm)
  let c := ctxSlotCeil ctx
  let iv' : TimeValuation := fun s => if c ≤ s.val then w (s.val - c) else iv s
  have hold : ∀ x ∈ ctx, ∀ u ∈ x.timeMetas, iv' u = iv u := by
    intro x hx u hu
    have := slot_lt_ctxSlotCeil hx hu
    simp only [iv', c]
    rw [ite_eq_right (by omega)]
  have hjv : iv' j = iv j := hold _ hx j hjx
  refine ⟨tv, iv', ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨m, hm, hx⟩ := mem_kuImplicitAdded hx
    have hiv' : iv' ⟨c + 0 + m⟩ = w m := by
      simp only [iv']
      rw [ite_eq_left (by simp)]
      congr 1
      omega
    obtain ⟨hk, hlt, hl⟩ := hwspec m hm
    rcases hx with rfl | rfl
    · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU]
      rw [hiv']
      exact ⟨hk, hl⟩
    · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      rw [hiv', hjv]
      exact hlt
  · exact (Constraint.holds_congr_iv registry dt tv x (hold x hx)).mpr (henv x hx)

/-- The slot of an observation occurs in it. -/
theorem mem_timeMetas_observed (A : GActionPattern Sig) (j : TimeMetaId) :
    j ∈ (Constraint.observed A j).timeMetas := by
  simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

/-- **Eager splitting is sound on the traces the evidence covers**: a context realized on a valid
trace meeting `NR` stays realized with the arguments' logged `KU`, when every head of
`transparent` splits on those traces (`TransparentSplit`). -/
theorem checkKuImplicitReduction_sound (registry : GRuleRegistry Sig)
    (transparent : List (Sig.FunSym × Nat)) {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ p ∈ transparent, TransparentSplit registry NR p.1 p.2)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKuImplicitReduction registry transparent ctx t j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  cases t with
  | metaVar _ => simp [checkKuImplicitReduction] at hred
  | concrete _ => simp [checkKuImplicitReduction] at hred
  | func f as =>
    simp only [checkKuImplicitReduction] at hred
    split at hred
    case isFalse => simp at hred
    case isTrue hg =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hg
    obtain ⟨⟨⟨p, hp, hpf, hpn⟩, harg⟩, hobs⟩ := hg
    simp only [Option.some.injEq] at hred
    subst hred
    -- the logged `KU (f(…))` at `#j`, as recorded or after the definitions, with its arguments
    -- normalized one by one
    have hobs' : ∃ hj : iv j < dt.length,
        GAction.KU (registry.theory.normTerm ((GTermPattern.func f as).eval tv)) ∈
          (dt[iv j]'hj).label := by
      rcases hobs with hobs | hobs
      · have ho := henv _ hobs
        simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          evalT_actKU] at ho
        exact ho
      · exact logsKUAfter_sound henv (resolveN_ctxDefs_sound henv _) hobs
    have hslot : ∃ x ∈ ctx, j ∈ x.timeMetas := by
      rcases hobs with hobs | hobs
      · exact ⟨_, hobs, by
          simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas,
            NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]⟩
      · exact logsKUAfter_slot hobs
    obtain ⟨hj, hlab⟩ := hobs'
    have hnorm : registry.theory.normTerm ((GTermPattern.func f as).eval tv) =
        .func f (as.map fun a => registry.theory.normTerm (a.eval tv)) := by
      rw [GTermPattern.eval_func, registry.theory.argwise_sound f harg, List.map_map]
      rfl
    rw [hnorm] at hlab
    rw [← hpf] at hlab
    have hsplit := hev p hp dt hv hn (iv j) hj _ (by simp [hpn]) hlab
    -- a slot for every argument
    obtain ⟨x, hx, hjx⟩ := hslot
    exact ⟨_, List.mem_singleton_self _, realized_kuImplicitAdded henv hx hjx as fun m hm =>
      hsplit _ (List.mem_map.mpr ⟨as[m], List.getElem_mem hm, rfl⟩)⟩

/-! ## Eager splitting of a union -/

theorem isUnion_iff {u : Sig.FunSym} {t : Sig.GTerm} : isUnion u t = true ↔ Spine.IsApp u t := by
  constructor
  · intro h
    unfold isUnion at h
    split at h
    · rename_i f a b
      exact ⟨a, b, by rw [of_decide_eq_true h]⟩
    · cases h
  · rintro ⟨a, b, rfl⟩
    simp [isUnion]

/-- The elements of a union are its flattened arguments. -/
theorem unionElements_of_isApp {u : Sig.FunSym} {t : Sig.GTerm} (h : Spine.IsApp u t) :
    unionElements u t = AC.bag u t := by
  simp [unionElements, isUnion_iff.mpr h]

/-- A term that is no union has no elements. -/
theorem unionElements_of_not_isApp {u : Sig.FunSym} {t : Sig.GTerm} (h : ¬ Spine.IsApp u t) :
    unionElements u t = [] := by
  have hu : isUnion u t = false := by
    cases hb : isUnion u t with
    | false => rfl
    | true => exact absurd (isUnion_iff.mp hb) h
  simp [unionElements, hu]

/-- **The elements of a part are elements of the whole**: under a carrier with the union `u`, the
elements of the normal form of a part of a pattern (`unionPatternParts`) are elements of the
normal form of the pattern, at every valuation. -/
theorem mem_bag_of_unionPatternParts {T : GTheory Sig} {u : Sig.FunSym} (hc : T.UnionCarrier u)
    (tv : Sig.TermValuation) :
    ∀ (q p : Sig.GTermPattern), p ∈ unionPatternParts u q →
      ∀ e ∈ AC.bag u (T.normTerm (p.eval tv)), e ∈ AC.bag u (T.normTerm (q.eval tv)) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar id =>
      intro p hp e he
      simp only [unionPatternParts, List.mem_singleton] at hp
      exact hp ▸ he
  | concrete c =>
      intro p hp e he
      simp only [unionPatternParts, List.mem_singleton] at hp
      exact hp ▸ he
  | func f args ih =>
      intro p hp e he
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp only [unionPatternParts, List.mem_singleton] at hp
        exact hp ▸ he
      · simp only [unionPatternParts, List.mem_singleton] at hp
        exact hp ▸ he
      · by_cases hf : f = u
        · subst hf
          simp only [unionPatternParts, ↓reduceIte, List.mem_append] at hp
          rw [GTermPattern.eval_func]
          refine (hc.mem_bag _ _ e).mpr ?_
          rcases hp with hp | hp
          · exact .inl (ih a (by simp) p hp e he)
          · exact .inr (ih b (by simp) p hp e he)
        · simp only [unionPatternParts, hf, ↓reduceIte, List.mem_singleton] at hp
          exact hp ▸ he
      · simp only [unionPatternParts, List.mem_singleton] at hp
        exact hp ▸ he

/-- **A pattern that denotes an element is no union** at a valuation that realizes the
context. -/
theorem not_isApp_of_elementPattern {registry : GRuleRegistry Sig} {u : Sig.FunSym}
    {ctx : Ctx Sig} {p : Sig.GTermPattern} (h : elementPattern registry u ctx p = true)
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ¬ Spine.IsApp u (registry.theory.normTerm (p.eval tv)) := by
  rintro ⟨a, b, heq⟩
  simp only [elementPattern, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · have := henv _ h
    simp only [Constraint.holds, GTermCondition.evalT, heq] at this
    exact this
  · have := henv _ h
    simp only [Constraint.holds, GTermCondition.evalT, heq] at this
    exact this
  · cases p with
    | metaVar _ => simp at h
    | concrete t =>
        simp only [Bool.not_eq_true'] at h
        rw [GTermPattern.eval_concrete] at heq
        rw [heq] at h
        simp [isUnion] at h
    | func f ps =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [GTermPattern.eval_func, registry.theory.argwise_sound f h.2] at heq
        injection heq with hf _
        exact h.1 hf

/-- **Eager splitting of a union is sound on the traces the evidence covers**: a context realized
on a valid trace meeting `NR` stays realized with the logged `KU` of the parts of the union that
denote elements, when every symbol of `unions` splits on those traces (`UnionSplit`). -/
theorem checkKuUnionReduction_sound (registry : GRuleRegistry Sig) (unions : List Sig.FunSym)
    {NR : GDetailedTrace Sig → Prop} (hev : ∀ u ∈ unions, UnionSplit registry NR u)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKuUnionReduction registry unions ctx t j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  unfold checkKuUnionReduction at hred
  split at hred
  case h_2 => simp at hred
  case h_1 u a b =>
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hu, hobs⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨hcar, hsplit⟩ := hev u hu
  -- the logged `KU` of the union's normal form at `#j`, as recorded or after the definitions, a
  -- union whose elements were logged before
  have hobs' : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm ((GTermPattern.func u [a, b]).eval tv)) ∈
        (dt[iv j]'hj).label := by
    rcases hobs with hobs | hobs
    · have ho := henv _ hobs
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU] at ho
      exact ho
    · exact logsKUAfter_sound henv (resolveN_ctxDefs_sound henv _) hobs
  have hslot : ∃ x ∈ ctx, j ∈ x.timeMetas := by
    rcases hobs with hobs | hobs
    · exact ⟨_, hobs, mem_timeMetas_observed _ j⟩
    · exact logsKUAfter_slot hobs
  obtain ⟨hj, hlab⟩ := hobs'
  have happ : Spine.IsApp u (registry.theory.normTerm ((GTermPattern.func u [a, b]).eval tv)) := by
    rw [GTermPattern.eval_func]
    exact hcar.isApp _ _
  have hfirst := hsplit dt hv hn (iv j) hj _ hlab
  rw [unionElements_of_isApp happ] at hfirst
  obtain ⟨x, hx, hjx⟩ := hslot
  refine ⟨_, List.mem_singleton_self _, realized_kuImplicitAdded henv hx hjx _ fun m hm =>
    hfirst _ ?_⟩
  -- a part that denotes an element is its own one element, and an element of the union
  obtain ⟨hpart, hel⟩ := List.mem_filter.mp (List.getElem_mem hm)
  refine mem_bag_of_unionPatternParts hcar tv _ _ hpart _ ?_
  rw [AC.bag_of_not_app u (not_isApp_of_elementPattern hel henv)]
  exact List.mem_singleton_self _

/-! ## The merges of repeated knowledge -/

/-- An equality of slots holds when the slots are valued alike, in either orientation. -/
theorem Constraint.eqIdx_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {i j : TimeMetaId} (h : iv i = iv j) :
    (Constraint.eqIdx i j : Constraint Sig).holds registry dt tv iv := by
  unfold Constraint.eqIdx
  split <;> simp [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, h]

/-- **The merge of two logged `KU` is sound on the traces the evidence covers** (`KUUnique`),
for two loggings the context records under the reduction's pattern or under patterns that are it
after the context's definitions. -/
theorem checkKuUniqueReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KUUnique registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKuUniqueReduction registry enabled ctx t i j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkKuUniqueReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  obtain ⟨⟨hen, -⟩, hlog⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  -- both slots log `KU` of the value of `t`
  have hboth : (∃ hi : iv i < dt.length,
        GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).label) ∧
      ∃ hj : iv j < dt.length,
        GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label := by
    rcases hlog with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hoi := henv _ hi
      have hoj := henv _ hj
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU] at hoi hoj
      exact ⟨hoi, hoj⟩
    · exact ⟨logsKUAfter_sound henv (resolveN_ctxDefs_sound henv _) hi,
        logsKUAfter_sound henv (resolveN_ctxDefs_sound henv _) hj⟩
  obtain ⟨⟨hi', hli⟩, hj', hlj⟩ := hboth
  have heq := hev hen dt hv hn _ _ hi' hj' _ hli hlj
  refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact Constraint.eqIdx_holds heq
  · exact henv c hc

/-- **The merge of two conclusions `KD` is sound on the traces the evidence covers**
(`KDUnique`), for two conclusions the context records under the reduction's pattern or under
patterns that are it after the context's definitions. -/
theorem checkKdUniqueReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KDUnique registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKdUniqueReduction registry enabled ctx t i j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkKdUniqueReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  obtain ⟨⟨hen, -⟩, hrec⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  -- both steps conclude `KD` of the value of `t`
  have hboth : (∃ hi : iv i < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion) ∧
      ∃ hj : iv j < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).conclusion := by
    rcases hrec with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hci := henv _ hi
      have hcj := henv _ hj
      simp only [Constraint.holds, evalT_KD] at hci hcj
      exact ⟨hci, hcj⟩
    · exact ⟨concludesKDAfter_sound henv (resolveN_ctxDefs_sound henv _) hi,
        concludesKDAfter_sound henv (resolveN_ctxDefs_sound henv _) hj⟩
  obtain ⟨⟨hi', hki⟩, hj', hkj⟩ := hboth
  have heq := hev hen dt hv hn _ _ hi' hj' _ hki hkj
  refine ⟨_, List.mem_singleton_self _, tv, iv, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact Constraint.eqIdx_holds heq
  · exact henv c hc

/-! ## Deconstruction before construction -/

theorem coerceAtSlot_holds {registry : GRuleRegistry Sig} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hj : iv j < dt.length)
    (h : (dt[iv j]'hj).lawfulRule = AttackerRules.coerce Sig ∨ ∃ p ∈ heads, ∃ args : List Sig.GTerm,
      args.length = p.2 ∧ registry.theory.normTerm (t.eval tv) = .func p.1 args) :
    ∀ c ∈ coerceAtSlot registry heads t j, c.holds registry dt tv iv := by
  intro c hc
  unfold coerceAtSlot at hc
  split at hc
  · rename_i hnt
    rw [List.mem_singleton] at hc
    subst hc
    refine ⟨hj, ?_⟩
    rcases h with h | ⟨p, hp, args, hlen, heq⟩
    · exact h
    · exfalso
      cases t with
      | func f ps =>
          simp only [nonTransparentHead, Bool.and_eq_true, Bool.not_eq_true'] at hnt
          rw [GTermPattern.eval_func, registry.theory.argwise_sound f hnt.1, GTerm.func.injEq] at heq
          obtain ⟨hf, hargs⟩ := heq
          have hp' : (f, ps.length) = p := by
            have := congrArg List.length hargs
            simp only [List.length_map] at this
            rw [Prod.ext_iff]
            exact ⟨hf, by omega⟩
          rw [hp'] at hnt
          have := List.contains_iff_mem.mpr hp
          rw [hnt.2] at this
          cases this
      | metaVar _ => simp [nonTransparentHead] at hnt
      | concrete _ => simp [nonTransparentHead] at hnt
  · simp at hc

section Ordering

variable {registry : GRuleRegistry Sig} {heads : List (Sig.FunSym × Nat)}
  {NR : GDetailedTrace Sig → Prop} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
  {iv : TimeValuation} {ctx : Ctx Sig} {t : Sig.GTermPattern} {i j : TimeMetaId}

/-- What the ordering gives for a step that concludes `KD` of the value of `t`, when the step at
`#j` logs `KU` of it: it comes before `#j`, and the step at `#j` is a `coerce` when `t` is no
transparent application. -/
theorem kdBeforeKu_key (hord : KDBeforeKU registry NR heads) (hv : registry.ValidTrace dt)
    (hn : NR dt) (hj : iv j < dt.length)
    (hlj : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (m : Nat) (hm : m < dt.length)
    (hcm : GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[m]'hm).conclusion) :
    m < iv j ∧ ∀ c ∈ coerceAtSlot registry heads t j, c.holds registry dt tv iv := by
  obtain ⟨hlt, hco⟩ := hord dt hv hn _ _ hm hj _ hcm hlj
  exact ⟨hlt, coerceAtSlot_holds hj (hco.imp_right fun ⟨p, hp, args, hl, he⟩ =>
    ⟨p, hp, args, hl, he⟩)⟩

/-- The branch for a `KD` the step at `#i` concludes: the `KU` comes after it. -/
theorem kdBeforeKu_concluded (hord : KDBeforeKU registry NR heads) (hv : registry.ValidTrace dt)
    (hn : NR dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    (hku : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (hkd : ∃ hi : iv i < dt.length,
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion) :
    ∀ c ∈ (Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ++ ctx,
      c.holds registry dt tv iv := by
  obtain ⟨hj, hlj⟩ := hku
  obtain ⟨hi, hki⟩ := hkd
  obtain ⟨hlt, hcoe⟩ := kdBeforeKu_key hord hv hn hj hlj _ hi hki
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · simp [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, hlt]
    · exact hcoe c hc
  · exact henv c hc

/-- The branch for a `KD` in the state at `#i`: it was concluded before, hence before the `KU`,
and is in the state there. -/
theorem kdBeforeKu_inState (hord : KDBeforeKU registry NR heads) (hv : registry.ValidTrace dt)
    (hn : NR dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    (hku : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (hkd : ∃ s, GSteps registry initialState (dt.take (iv i)) s ∧
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ s) :
    ∀ c ∈ (Constraint.factInState (.KD t) j :: coerceAtSlot registry heads t j) ++ ctx,
      c.holds registry dt tv iv := by
  obtain ⟨hj, hlj⟩ := hku
  obtain ⟨s, hs, hks⟩ := hkd
  obtain ⟨m, hm, -, hcm, -, -⟩ := fact_origin hs hks
  obtain ⟨hlt, hcoe⟩ := kdBeforeKu_key hord hv hn hj hlj _ hm hcm
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨_, hsteps⟩ := hv.1
      obtain ⟨s₁, -, hpre, -⟩ := hsteps.decompose hj
      refine ⟨s₁, hpre, ?_⟩
      rw [evalT_KD]
      have hmem : dt[m] ∈ dt.take (iv j) := by
        rw [List.mem_iff_getElem]
        exact ⟨m, by simp; omega, by simp⟩
      exact GState.mem_def.mpr (.inr (hpre.concluded_mem hmem hcm rfl))
    · exact hcoe c hc
  · exact henv c hc

end Ordering

/-- **The ordering of a deconstruction before a construction is sound on the traces the evidence
covers** (`KDBeforeKU`), for a `KU` and a `KD` the context records under the reduction's pattern
or under patterns that are it after the context's definitions. -/
theorem checkKdBeforeKuReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {NR : GDetailedTrace Sig → Prop}
    (hev : enabled = true → KDBeforeKU registry NR heads)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKdBeforeKuReduction registry enabled heads ctx t i j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkKdBeforeKuReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hen =>
  have hord := hev hen
  -- the `KU` and the `KD` read after the definitions
  have hafter : ∀ ctxs, kdBeforeKuAfter registry heads ctx t i j = some ctxs →
      ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
    intro ctxs h
    simp only [kdBeforeKuAfter] at h
    split at h
    case isFalse => simp at h
    case isTrue hku =>
    have hku' := logsKUAfter_sound henv (resolveN_ctxDefs_sound henv _) hku
    split at h
    · rename_i hkd
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, List.mem_singleton_self _, tv, iv, kdBeforeKu_concluded hord hv hn henv hku'
        (concludesKDAfter_sound henv (resolveN_ctxDefs_sound henv _) hkd)⟩
    · split at h
      · rename_i hkd
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨_, List.mem_singleton_self _, tv, iv, kdBeforeKu_inState hord hv hn henv hku'
          (holdsKDAfter_sound henv (resolveN_ctxDefs_sound henv _) hkd)⟩
      · simp at h
  split at hred
  · -- the `KU` as recorded
    rename_i hobs
    have ho := henv _ (List.contains_iff_mem.mp hobs)
    simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      evalT_actKU] at ho
    split at hred
    · -- a recorded conclusion `KD t` at `#i`
      rename_i hci
      simp only [Option.some.injEq] at hred
      subst hred
      have hc := henv _ (List.contains_iff_mem.mp hci)
      simp only [Constraint.holds, evalT_KD] at hc
      exact ⟨_, List.mem_singleton_self _, tv, iv, kdBeforeKu_concluded hord hv hn henv ho hc⟩
    · split at hred
      · -- `KD t` in the state at `#i`
        rename_i hfi
        simp only [Option.some.injEq] at hred
        subst hred
        have hf := henv _ (List.contains_iff_mem.mp hfi)
        simp only [Constraint.holds, evalT_KD] at hf
        exact ⟨_, List.mem_singleton_self _, tv, iv, kdBeforeKu_inState hord hv hn henv ho hf⟩
      · exact hafter _ hred
  · exact hafter _ hred

/-! ## The checker -/

/-- The hybrid obligation over non-redundant traces, with the criteria's data `D`: the spine
checks, and every open leaf's realization on the non-redundant trace `dt` is contradictory.
Reduces (by evaluating `checkPlanLeavesR`) to one `CtxRealized … → False` goal per open leaf. -/
def LeavesClosedR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (dt : GDetailedTrace Sig)
    (ctx : Ctx Sig) (plan : Plan Sig) : Prop :=
  match checkPlanLeavesR registry refs D ctx plan with
  | none => False
  | some leaves => ∀ l ∈ leaves, CtxRealized registry dt l → False

/-! ## A reduction that needs no non-redundant traces is checked as over every trace -/

section Plain

variable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
  (D : CriteriaData Sig)

theorem checkReductionR_eq {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r.needsNonRedundant = false) :
    checkReductionR registry refs D ctx r = checkReduction registry refs ctx r := by
  cases r <;> first | rfl | simp [Reduction.needsNonRedundant] at h

end Plain

/-! ## Soundness over non-redundant traces -/

section Sound

variable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry) (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
  [ReductionEvidence R] [ReductionEvidenceSound R]

include hrefs

/-- A reduction over non-redundant traces keeps a context realized on a valid non-redundant trace
realized: some case is.  An arm for a reduction that needs non-redundant traces uses `hn` with
the criteria's evidence for it; `producer` and `producerAt` use it with the sources' certificate
(`checkReduction_soundOn`). -/
theorem checkReductionR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig)
    (ctxs : List (Ctx Sig)) (hred : checkReductionR registry refs R.checkerData ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) : ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  by_cases hk : r.needsNonRedundant = true
  · cases r with
    | kuImplicit t j =>
        -- a transparent head first, a union otherwise
        cases hk : checkKuImplicitReduction registry (ReductionEvidence.transparent (R := R)) ctx
            t j with
        | some cs =>
            have hred' : (some cs : Option (List (Ctx Sig))) = some ctxs := by
              simpa [checkReductionR, RedundancyCriteria.checkerData, hk] using hred
            exact checkKuImplicitReduction_sound registry (ReductionEvidence.transparent (R := R))
              ReductionEvidenceSound.transparent_sound hv hn ctx t j ctxs (hk.trans hred') hreal
        | none =>
            have hred' : checkKuUnionReduction registry (ReductionEvidence.unions (R := R)) ctx
                t j = some ctxs := by
              simpa [checkReductionR, RedundancyCriteria.checkerData, hk] using hred
            exact checkKuUnionReduction_sound registry (ReductionEvidence.unions (R := R))
              ReductionEvidenceSound.unions_sound hv hn ctx t j ctxs hred' hreal
    | kuUnique t i j =>
        exact checkKuUniqueReduction_sound registry ReductionEvidenceSound.kuUnique_sound hv hn
          ctx t i j ctxs hred hreal
    | kdUnique t i j =>
        exact checkKdUniqueReduction_sound registry ReductionEvidenceSound.kdUnique_sound hv hn
          ctx t i j ctxs hred hreal
    | kdBeforeKu t i j =>
        exact checkKdBeforeKuReduction_sound registry ReductionEvidenceSound.kdBeforeKu_sound hv
          hn ctx t i j ctxs hred hreal
    | kdSource u s =>
        exact checkKdSourceReduction_sound registry
          (ReductionEvidenceSound.kdChains_sound (R := R)) hv.1 ctx u s ctxs hred hreal
    | chainStep t c u s =>
        exact checkChainStepReduction_sound registry hv.1 ctx t c u s ctxs hred hreal
    | _ => simp [Reduction.needsNonRedundant] at hk
  · rw [checkReductionR_eq registry refs R.checkerData (by simpa using hk)] at hred
    exact checkReduction_soundOn registry refs hrefs hv.1 hv.2 hn ctx r ctxs hred hreal

omit hrefs [ReductionEvidenceSound R] in
/-- The leaf closer over non-redundant traces is sound on them: `checkCloserT` on every trace, a
forbidden pattern on the traces the criteria keep. -/
theorem checkCloserR_sound {dt : GDetailedTrace Sig} (hn : R.NonRedundant dt)
    (ctx : Ctx Sig) (hchk : checkCloserR registry R.checkerData ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  simp only [checkCloserR, Bool.or_eq_true, List.any_eq_true] at hchk
  rcases hchk with h | ⟨c, hc, hp⟩
  · exact checkCloserT_contra_sound registry ctx h hreal
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
    exact p.sound hn ctx hp hreal

/-- Pruned-branch soundness over non-redundant traces, as `checkReductionPruned_sound`. -/
theorem checkReductionPrunedR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionPrunedR registry refs R.checkerData ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  rw [checkReductionPrunedR] at hred
  rcases hfull : checkReductionR registry refs R.checkerData ctx r with _ | full <;>
    rw [hfull] at hred
  · exact Option.noConfusion rfl (heq_of_eq hred)
  simp only [Option.map_some, Option.some.injEq] at hred
  subst hred
  obtain ⟨ctx', hmem, hreal'⟩ :=
    checkReductionR_sound registry refs R hrefs hv hn ctx r full hfull hreal
  refine ⟨ctx', List.mem_filter.mpr ⟨hmem, ?_⟩, hreal'⟩
  by_contra hcl
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hcl
  exact checkCloserF_contra_sound registry ctx' hcl hreal'

/-- The branch form of `checkReductionPrunedR_sound`, for the per-step tactics on a goal entered
over non-redundant traces. -/
theorem checkReductionPrunedR_step {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionPrunedR registry refs R.checkerData ctx r = some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False :=
  fun hreal =>
    let ⟨ctx', hmem, hreal'⟩ :=
      checkReductionPrunedR_sound registry refs R hrefs hv hn ctx r ctxs hred hreal
    hcases ctx' hmem hreal'

-- the companion theorem uses `hrefs` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **The checker over non-redundant traces is sound**, for sources certified over the traces the
criteria keep: if `checkPlanR` accepts a plan in a context realized on a valid trace that the
criteria keep, the context is contradictory. -/
theorem checkPlanR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig),
      checkPlanR registry refs R.checkerData ctx plan = true →
        CtxRealized registry dt ctx → False
  | .close .contra, ctx, hchk, hreal =>
      checkCloserR_sound registry R hn ctx (by simpa [checkPlanR] using hchk) hreal
  | .reduce r cases, ctx, hchk, hreal => by
    simp only [checkPlanR] at hchk
    cases hred : checkReductionPrunedR registry refs R.checkerData ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hlen, hlist⟩ := hchk
      exact checkPlanListR_sound hv hn ctxs cases hlist hlen
        (checkReductionPrunedR_sound registry refs R hrefs hv hn ctx r ctxs hred hreal)
/-- Companion induction for `checkPlanR_sound`. -/
theorem checkPlanListR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      checkPlanListR registry refs R.checkerData ctxs cases = true →
      ctxs.length = cases.length →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, hchk, hlen, hex => by
    simp only [checkPlanListR, Bool.and_eq_true] at hchk
    obtain ⟨ctx', hmem, hreal'⟩ := hex
    rcases List.mem_cons.mp hmem with h | h
    · exact checkPlanR_sound hv hn plan ctx hchk.1 (h ▸ hreal')
    · exact checkPlanListR_sound hv hn rest plans hchk.2
        (by simpa using hlen) ⟨ctx', h, hreal'⟩
  | [], [], _, _, hex => by obtain ⟨_, hmem, _⟩ := hex; exact absurd hmem (by simp)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
end

-- the companion theorem uses `hrefs` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **Open-leaf soundness over non-redundant traces.**  If the spine checks and every collected
open leaf's realization is contradictory, a realized root is contradictory.  A closed leaf is one
`checkCloserR` discharges (`checkCloserR_sound`); an open leaf is the hypothesis. -/
theorem checkPlanLeavesR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkPlanLeavesR registry refs R.checkerData ctx plan = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      CtxRealized registry dt ctx → False
  | .close .contra, ctx, leaves, hchk, hleaves, hreal => by
    simp only [checkPlanLeavesR] at hchk
    by_cases hc : checkCloserR registry R.checkerData ctx = true
    · exact checkCloserR_sound registry R hn ctx hc hreal
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      exact hleaves ctx (List.mem_singleton.mpr rfl) hreal
  | .reduce r cases, ctx, leaves, hchk, hleaves, hreal => by
    simp only [checkPlanLeavesR] at hchk
    cases hred : checkReductionPrunedR registry refs R.checkerData ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      have hchk' : (if ctxs.length == cases.length then
          checkPlanLeavesListR registry refs R.checkerData ctxs cases else none) = some leaves :=
        hchk
      by_cases hlen : (ctxs.length == cases.length) = true
      · simp only [hlen, ↓reduceIte] at hchk'
        exact checkPlanLeavesListR_sound hv hn ctxs cases leaves hchk'
          (by simpa using hlen) hleaves
          (checkReductionPrunedR_sound registry refs R hrefs hv hn ctx r ctxs hred hreal)
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hchk'
/-- Companion induction for `checkPlanLeavesR_sound`: locate the realized branch; its plan's
open leaves are a sublist of the collected leaves, so the restricted hypothesis applies. -/
theorem checkPlanLeavesListR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)) (leaves : List (Ctx Sig)),
      checkPlanLeavesListR registry refs R.checkerData ctxs cases = some leaves →
      ctxs.length = cases.length →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, leaves, hchk, hlen, hleaves, hex => by
    simp only [checkPlanLeavesListR] at hchk
    cases h₁ : checkPlanLeavesR registry refs R.checkerData ctx plan with
    | none => rw [h₁] at hchk; simp at hchk
    | some l₁ =>
      cases h₂ : checkPlanLeavesListR registry refs R.checkerData rest plans with
      | none => rw [h₁, h₂] at hchk; simp at hchk
      | some l₂ =>
        rw [h₁, h₂] at hchk
        simp only [Option.some.injEq] at hchk
        subst hchk
        obtain ⟨ctx', hmem, hreal'⟩ := hex
        rcases List.mem_cons.mp hmem with h | h
        · exact checkPlanLeavesR_sound hv hn plan ctx l₁ h₁
            (fun l hl => hleaves l (List.mem_append.mpr (.inl hl))) (h ▸ hreal')
        · exact checkPlanLeavesListR_sound hv hn rest plans l₂ h₂
            (by simpa using hlen)
            (fun l hl => hleaves l (List.mem_append.mpr (.inr hl))) ⟨ctx', h, hreal'⟩
  | [], [], _, _, _, _, hex => by
    obtain ⟨_, hmem, _⟩ := hex
    exact absurd hmem (by simp)
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
end

/-- The tactic-facing entry over non-redundant traces: the spine plus per-leaf Lean proofs refute a
realized seed on a valid non-redundant trace. -/
theorem leavesClosedR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (plan : Plan Sig)
    (hclosed : LeavesClosedR registry refs R.checkerData dt ctx plan)
    (hreal : CtxRealized registry dt ctx) : False := by
  rw [LeavesClosedR] at hclosed
  cases hchk : checkPlanLeavesR registry refs R.checkerData ctx plan with
  | none => rw [hchk] at hclosed; exact hclosed
  | some leaves =>
    rw [hchk] at hclosed
    exact checkPlanLeavesR_sound registry refs R hrefs hv hn plan ctx leaves hchk hclosed hreal

end Sound

end Tamalean.Core.Refutation.Checker
