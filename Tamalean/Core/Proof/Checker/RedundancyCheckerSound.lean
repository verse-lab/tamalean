import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Core.Proof.Checker.RefutationCheckerSound
import Tamalean.Core.Proof.Sources.GraphSourcesSound
import Tamalean.Core.NonRedundant.TraceSurgery
import Tamalean.Core.Theory.UnionNormalForm

/-!
# The plan checker over non-redundant traces: the proofs

The evidence of the reductions that need non-redundant traces (`ReductionEvidence`, its certificate
`ReductionEvidenceSound`), the data the checker reads off the criteria
(`RedundancyCriteria.checkerData`), and the soundness of a reduction over non-redundant traces
(`checkReductionR_sound`), which the plan checker's soundness takes (`checkLeafPlan_sound`,
`LeafPlanCheckerSound.lean`).  The code they are about is in `RedundancyChecker.lean`.

The reductions that need non-redundant traces are proved in the form that extends the valuation
(`Extending.lean`), as every reduction is: eager splitting (`kuImplicit`, of a transparent
application or of a union) logs the arguments' `KU` at new slots from the context's supply; the
merges (`kuUnique`, `kdUnique`) and the ordering (`kdBeforeKu`) add what holds under the
context's valuations.  So one reduction over non-redundant traces has a case in that form
(`checkReductionFromR_caseExtends`, `checkReductionR_extends`), under the hypothesis of
`checkReductionFrom_caseExtendsOn` for the sources; that a realized context has a realized case
(`checkReductionFromR_sound`, `checkReductionR_sound`) does not need it.

A reduction is checked from a supply, which a plan carries (`checkReductionFromR`), or on a
context by itself, from the context's ceilings (`checkReductionR`): the theorems about the second
are those about the first at that supply (`checkReductionR_eq_some`).

`solveAction` takes the cases of the source table of the data first, where an entry applies
(`tableSolveActionCases?`): the theorems about a reduction from a supply are stated for the
criteria's data with a table `T` (`CriteriaData.withTable`), and take that the table covers its
goals (`TableCoversOn`), what the covering theorem gives of a table whose entries are certified.
The criteria's own data has no table (`RedundancyCriteria.checkerData_withTable_nil`).

The soundness theorems take sources certified over the traces the criteria keep
(`SourceRefinement.SoundOn R.NonRedundant`): sources certified over every trace are
(`SourceRefinement.Sound.soundOn`), and so is a source that leaves out the cases the criteria rule
out.  Over every trace, the plan checker takes sources certified over every trace only
(`checkLeafPlan_sound_all`).

The plan checker's reduction reads the data's graph sources first at `solveAction` and
`solvePremise` (`checkReductionFromG`): its theorems are stated for the criteria's data with a
table `T` and graph sources `S` (`CriteriaData.withGraphSources`), and take that each source is
certified (`GraphSource.ExtendsOn`), which covers the cases it gives
(`graphActionCases?_extends`, `graphPremiseCases?_extends`); where no source applies, the
reduction is `checkReductionFromR`'s, which reads no graph source
(`checkReductionFromR_withGraphSources`), and its theorems apply
(`checkReductionFromG_caseExtends`, `checkReductionFromG_sound`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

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

/-- **What marking a construction node of `g` irreducible needs**: on every valid trace meeting
`NR`, a step of `g`'s construction rule applies `g` to normal forms whose application is its own
normal form.  It holds where the criteria keep only constructions that are normal applications
(normal deduction's `NormalApplication`) and the theory's normal applications of `g` are
irreducible: Diffie–Hellman's at `exp` and at `inv`, not at `mult`, whose normal products are
products only up to the arrangement of their factors (`ConstructionIrreducibleAC`). -/
def ConstructionIrreducible (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop)
    (g : Sig.FunSym) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i : Nat) (hi : i < dt.length),
    (dt[i]'hi).lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
      registry.theory.normTerm (.func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))) =
        .func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))

theorem ConstructionIrreducible.weaken {registry : GRuleRegistry Sig}
    {NR NR' : GDetailedTrace Sig → Prop} {g : Sig.FunSym} (h : ConstructionIrreducible registry NR g)
    (hw : ∀ dt, NR' dt → NR dt) : ConstructionIrreducible registry NR' g :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **What marking a construction node of `g` irreducible up to the arrangement of AC factors
needs**: on every valid trace meeting `NR`, a step of `g`'s construction rule applies `g` to
normal forms whose application has its canonical arrangement for its normal form
(`GTheory.acCanon`).  It holds where the criteria keep only constructions that are normal
applications and the theory's normal applications of `g` are normal forms up to the arrangement
of AC factors: Diffie–Hellman's at `mult`, where nothing cancels and the normalizer only sorts
the factors. -/
def ConstructionIrreducibleAC (registry : GRuleRegistry Sig) (NR : GDetailedTrace Sig → Prop)
    (g : Sig.FunSym) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i : Nat) (hi : i < dt.length),
    (dt[i]'hi).lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
      registry.theory.normTerm (.func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))) =
        registry.theory.acCanon (.func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩)))

theorem ConstructionIrreducibleAC.weaken {registry : GRuleRegistry Sig}
    {NR NR' : GDetailedTrace Sig → Prop} {g : Sig.FunSym}
    (h : ConstructionIrreducibleAC registry NR g) (hw : ∀ dt, NR' dt → NR dt) :
    ConstructionIrreducibleAC registry NR' g :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **The evidence the checker's reductions that need non-redundant traces take from the criteria
`R`**, kept on the checker's side: the criteria themselves know no checker.  It is the data the
kernel evaluates when it checks a plan; its certificate is `ReductionEvidenceSound`.
`transparent` names the transparent constructors, with their arity, whose applications the
checker splits eagerly (`Reduction.kuImplicit`); `kuUnique` and `kdUnique` enable the merges of
two slots that log one `KU` (`Reduction.kuUnique`) or conclude one `KD` (`Reduction.kdUnique`);
`kdBeforeKu` enables the ordering of a deconstruction before a construction
(`Reduction.kdBeforeKu`); `unions` names the union symbols whose logged `KU` the checker splits
into the elements' (`Reduction.kuImplicit` at a union); `constructionNormal` names the symbols
whose construction nodes the checker marks irreducible (`Reduction.constructionNormal`), and
`constructionNormalAC` those whose construction nodes it marks irreducible up to the arrangement
of AC factors.  Every criteria have evidence (`ReductionEvidence.none`); a model registers its
own for its criteria (the frontend does, `Builtin.evidence`, `Builtin.mergeEvidence`,
`Builtin.unionEvidence`).  Facts about the registry's
rules are not here but in the registry's evidence (`RegistryEvidence`), which the checker over
every trace takes too. -/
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
  /-- The symbols whose construction nodes the checker marks irreducible. -/
  constructionNormal : List Sig.FunSym := []
  /-- The symbols whose construction nodes the checker marks irreducible up to the arrangement
  of AC factors (`Constraint.irreducibleAC`). -/
  constructionNormalAC : List Sig.FunSym := []

/-- **The certificate of the evidence**: on the traces the criteria keep, every head it names
splits (`TransparentSplit`), the merges and the ordering it enables hold (`KUUnique`,
`KDUnique`, and `KDBeforeKU` with the evidence's transparent heads), every union symbol it
names splits into its elements (`UnionSplit`), every construction at a symbol it names for the
normal-form condition is irreducible (`ConstructionIrreducible`), and every one at a symbol it
names for the condition up to the arrangement of AC factors is so (`ConstructionIrreducibleAC`).
The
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
  constructionNormal_sound : ∀ g ∈ e.constructionNormal,
      ConstructionIrreducible registry R.NonRedundant g
  constructionNormalAC_sound : ∀ g ∈ e.constructionNormalAC,
      ConstructionIrreducibleAC registry R.NonRedundant g

/-- **No evidence**, which every criteria have: it enables no reduction. -/
instance (priority := low) ReductionEvidence.none {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) : ReductionEvidence R := {}

instance (priority := low) ReductionEvidence.none_sound {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) :
    @ReductionEvidenceSound Sig registry R (ReductionEvidence.none R) :=
  ⟨fun _ hp => (nomatch hp), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun _ hu => (nomatch hu), fun _ hg => (nomatch hg), fun _ hg => (nomatch hg)⟩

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
  constructionNormal := e.constructionNormal
  constructionNormalAC := e.constructionNormalAC

instance ReductionEvidence.extend_sound {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} [e : ReductionEvidence R] [h : ReductionEvidenceSound R]
    {S : RedundancyStep registry R.NonRedundant} :
    @ReductionEvidenceSound Sig registry (R.extend S) ReductionEvidence.extend :=
  ⟨fun p hp => (h.transparent_sound p hp).weaken fun _ h => h.1,
    fun hk => (h.kuUnique_sound hk).weaken fun _ h => h.1,
    fun hk => (h.kdUnique_sound hk).weaken fun _ h => h.1,
    fun hk => (h.kdBeforeKu_sound hk).weaken fun _ h => h.1,
    fun u hu => (h.unions_sound u hu).weaken fun _ h => h.1,
    fun g hg => (h.constructionNormal_sound g hg).weaken fun _ h => h.1,
    fun g hg => (h.constructionNormalAC_sound g hg).weaken fun _ h => h.1⟩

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
  constructionNormal := e.constructionNormal
  constructionNormalAC := e.constructionNormalAC

instance ReductionEvidence.withoutPatterns_sound {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} [e : ReductionEvidence R] [h : ReductionEvidenceSound R] :
    @ReductionEvidenceSound Sig registry R.withoutPatterns ReductionEvidence.withoutPatterns :=
  ⟨h.transparent_sound, h.kuUnique_sound, h.kdUnique_sound, h.kdBeforeKu_sound, h.unions_sound,
    h.constructionNormal_sound, h.constructionNormalAC_sound⟩

/-- The criteria contribute to the checker over non-redundant traces: a forbidden pattern, or
evidence for a reduction. -/
def _root_.Tamalean.Core.RedundancyCriteria.hasHooks {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) [e : ReductionEvidence R] : Bool :=
  !R.patterns.isEmpty || !e.transparent.isEmpty || e.kuUnique || e.kdUnique || e.kdBeforeKu ||
    !e.unions.isEmpty || !e.constructionNormal.isEmpty || !e.constructionNormalAC.isEmpty

/-! ## What the checker reads from the criteria -/

/-- **The data the checker reads from the criteria `R`** and their evidence: the checks of their
forbidden patterns, the heads, the union symbols and the symbols of irreducible constructions
(strictly, or up to the arrangement of AC factors) the evidence names, and the merges and the
ordering it enables. -/
def _root_.Tamalean.Core.RedundancyCriteria.checkerData {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) [e : ReductionEvidence R] : CriteriaData Sig where
  patterns := R.patterns.map (·.check)
  transparent := e.transparent
  kuUnique := e.kuUnique
  kdUnique := e.kdUnique
  kdBeforeKu := e.kdBeforeKu
  freshNames := e.freshNames
  unions := e.unions
  constructionNormal := e.constructionNormal
  constructionNormalAC := e.constructionNormalAC

/-! ## Reading a context after its definitions -/

section Resolved

variable {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
  {iv : TimeValuation} {ctx : Ctx Sig}

/-- **What a logged `KU` read after the definitions gives**: for a `res` that keeps the value of
every pattern under the realization, as the substitution of the context's definitions does
(`resolveN_sound`), the step at `#j` logs `KU` of the value of `t`. -/
theorem logsKUAfter_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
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
theorem concludesKDAfter_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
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
theorem holdsKDAfter_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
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
theorem resolveN_ctxDefs_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) (n : Nat)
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

/-- **The logged `KU` of `as` at fresh slots before `#j`, extending the valuation**, when each
was logged before the step of `#j`: the fresh slots take the positions of those steps. -/
theorem kuImplicitAdded_extends {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {tv : Sig.TermValuation}
    {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {j : TimeMetaId} {x : Constraint Sig}
    (hx : x ∈ ctx) (hjx : j ∈ x.timeMetas) (as : List Sig.GTermPattern)
    (hw : ∀ m (hm : m < as.length), ∃ k, ∃ hk : k < dt.length, k < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[k]'hk).label) :
    CaseExtends registry dt π next tv iv (next.case (kuImplicitAdded next.slot j 0 as) ctx) := by
  let w : Nat → Nat := fun m => if h : m < as.length then Classical.choose (hw m h) else 0
  have hwspec : ∀ m (hm : m < as.length), ∃ hk : w m < dt.length, w m < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[w m]'hk).label := by
    intro m hm
    simp only [w, hm, ↓reduceDIte]
    exact Classical.choose_spec (hw m hm)
  let c := next.slot
  let iv' : TimeValuation := fun s => if c ≤ s.val then w (s.val - c) else iv s
  have hold : ∀ s : TimeMetaId, s.val < next.slot → iv' s = iv s := by
    intro s hs
    simp only [iv', c]
    rw [ite_eq_right (by omega)]
  have hjv : iv' j = iv j := hold j (hnext.slot_lt hx hjx)
  refine .append_agree hnext henv (fun _ _ => rfl) hold fun x hx => ?_
  obtain ⟨m, hm, hx⟩ := mem_kuImplicitAdded hx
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

/-- **The context with the logged `KU` of `as` at fresh slots before `#j` is realized**, when each
was logged before the step of `#j` (`kuImplicitAdded_extends`). -/
theorem realized_kuImplicitAdded {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {tv : Sig.TermValuation}
    {iv : TimeValuation} (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {j : TimeMetaId} {x : Constraint Sig}
    (hx : x ∈ ctx) (hjx : j ∈ x.timeMetas) (as : List Sig.GTermPattern)
    (hw : ∀ m (hm : m < as.length), ∃ k, ∃ hk : k < dt.length, k < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[k]'hk).label) :
    CtxRealized registry dt (kuImplicitAdded next.slot j 0 as ++ ctx) :=
  (kuImplicitAdded_extends hnext henv hx hjx as hw).realized hπ

/-- The slot of an observation occurs in it. -/
theorem mem_timeMetas_observed (A : GActionPattern Sig) (j : TimeMetaId) :
    j ∈ (Constraint.observed A j).timeMetas := by
  simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

/-- **Eager splitting, extending the valuation**, on the traces the evidence covers: the case of
a context that holds on a valid trace meeting `NR` holds with the arguments' logged `KU` at the
new slots, when every head of `transparent` splits on those traces (`TransparentSplit`). -/
theorem kuImplicit_extends (registry : GRuleRegistry Sig)
    (transparent : List (Sig.FunSym × Nat)) {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ p ∈ transparent, TransparentSplit registry NR p.1 p.2)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    {next : Supply} {ctx : Ctx Sig} {t : Sig.GTermPattern} {j : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkKuImplicitReduction registry transparent next ctx t j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  cases t with
  | metaVar _ => simp [checkKuImplicitReduction] at hred
  | fresh _ | const _ => simp [checkKuImplicitReduction] at hred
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
    -- the reduction reads the context's expansion
    have hex := Ctx.expand_holds hv.1 henv
    -- the logged `KU (f(…))` at `#j`, as recorded or after the definitions, with its arguments
    -- normalized one by one
    have hobs' : ∃ hj : iv j < dt.length,
        GAction.KU (registry.theory.normTerm ((GTermPattern.func f as).eval tv)) ∈
          (dt[iv j]'hj).label := by
      rcases hobs with hobs | hobs
      · have ho := hex _ hobs
        simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          evalT_actKU] at ho
        exact ho
      · exact logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hobs
    have hslot : ∃ x ∈ ctx, j ∈ x.timeMetas := by
      rcases hobs with hobs | hobs
      · exact Ctx.slot_of_mem_expand hobs (by
          simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas,
            NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      · obtain ⟨x, hx, hjx⟩ := logsKUAfter_slot hobs
        exact Ctx.slot_of_mem_expand hx hjx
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
    exact ⟨_, List.mem_singleton_self _, kuImplicitAdded_extends hnext henv hx hjx as fun m hm =>
      hsplit _ (List.mem_map.mpr ⟨as[m], List.getElem_mem hm, rfl⟩)⟩

/-- **Eager splitting is sound on the traces the evidence covers**: a realized context has a
realized case (`kuImplicit_extends`). -/
theorem checkKuImplicitReduction_sound (registry : GRuleRegistry Sig)
    (transparent : List (Sig.FunSym × Nat)) {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ p ∈ transparent, TransparentSplit registry NR p.1 p.2)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    {next : Supply} (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId)
    (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkKuImplicitReduction registry transparent next ctx t j = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (kuImplicit_extends registry transparent hev hv hn hnext hred henv)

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
  | fresh _ | const _ =>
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
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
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
    | fresh n => rw [GTermPattern.eval_fresh, registry.theory.atomsFixed.1] at heq; cases heq
    | const c => rw [GTermPattern.eval_const, registry.theory.atomsFixed.2] at heq; cases heq
    | func f ps =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [GTermPattern.eval_func, registry.theory.argwise_sound f h.2] at heq
        injection heq with hf _
        exact h.1 hf

/-- **Eager splitting of a union, extending the valuation**, on the traces the evidence covers:
the case of a context that holds on a valid trace meeting `NR` holds with the logged `KU` of the
parts of the union that denote elements at the new slots, when every symbol of `unions` splits on
those traces (`UnionSplit`). -/
theorem kuUnion_extends (registry : GRuleRegistry Sig) (unions : List Sig.FunSym)
    {NR : GDetailedTrace Sig → Prop} (hev : ∀ u ∈ unions, UnionSplit registry NR u)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    {next : Supply} {ctx : Ctx Sig} {t : Sig.GTermPattern} {j : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkKuUnionReduction registry unions next ctx t j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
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
  -- the reduction reads the context's expansion
  have hex := Ctx.expand_holds hv.1 henv
  -- the logged `KU` of the union's normal form at `#j`, as recorded or after the definitions, a
  -- union whose elements were logged before
  have hobs' : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm ((GTermPattern.func u [a, b]).eval tv)) ∈
        (dt[iv j]'hj).label := by
    rcases hobs with hobs | hobs
    · have ho := hex _ hobs
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU] at ho
      exact ho
    · exact logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hobs
  have hslot : ∃ x ∈ ctx, j ∈ x.timeMetas := by
    rcases hobs with hobs | hobs
    · exact Ctx.slot_of_mem_expand hobs (mem_timeMetas_observed _ j)
    · obtain ⟨x, hx, hjx⟩ := logsKUAfter_slot hobs
      exact Ctx.slot_of_mem_expand hx hjx
  obtain ⟨hj, hlab⟩ := hobs'
  have happ : Spine.IsApp u (registry.theory.normTerm ((GTermPattern.func u [a, b]).eval tv)) := by
    rw [GTermPattern.eval_func]
    exact hcar.isApp _ _
  have hfirst := hsplit dt hv hn (iv j) hj _ hlab
  rw [unionElements_of_isApp happ] at hfirst
  obtain ⟨x, hx, hjx⟩ := hslot
  refine ⟨_, List.mem_singleton_self _, kuImplicitAdded_extends hnext henv hx hjx _ fun m hm =>
    hfirst _ ?_⟩
  -- a part that denotes an element is its own one element, and an element of the union
  obtain ⟨hpart, hel⟩ := List.mem_filter.mp (List.getElem_mem hm)
  refine mem_bag_of_unionPatternParts hcar tv _ _ hpart _ ?_
  rw [AC.bag_of_not_app u (not_isApp_of_elementPattern hel hex)]
  exact List.mem_singleton_self _

/-- **Eager splitting of a union is sound on the traces the evidence covers**: a realized context
has a realized case (`kuUnion_extends`). -/
theorem checkKuUnionReduction_sound (registry : GRuleRegistry Sig) (unions : List Sig.FunSym)
    {NR : GDetailedTrace Sig → Prop} (hev : ∀ u ∈ unions, UnionSplit registry NR u)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    {next : Supply} (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId)
    (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkKuUnionReduction registry unions next ctx t j = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (kuUnion_extends registry unions hev hv hn hnext hred henv)

/-! ## The merges of repeated knowledge -/

/-- An equality of slots holds when the slots are valued alike, in either orientation. -/
theorem Constraint.eqIdx_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {i j : TimeMetaId} (h : iv i = iv j) :
    (Constraint.eqIdx i j : Constraint Sig).holds registry dt tv iv π := by
  unfold Constraint.eqIdx
  split <;> simp [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, h]

/-- **The merge of two logged `KU`, extending the valuation**, on the traces the evidence covers
(`KUUnique`), for two loggings the context records under the reduction's pattern or under
patterns that are it after the context's definitions: the two slots are one time point under the
context's valuations. -/
theorem kuUnique_extends (registry : GRuleRegistry Sig) {enabled : Bool}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KUUnique registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    {ctx : Ctx Sig}
    {t : Sig.GTermPattern} {i j : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkKuUniqueReduction registry enabled next ctx t i j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkKuUniqueReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  obtain ⟨⟨hen, -⟩, hlog⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  -- the reduction reads the context's expansion
  have hex := Ctx.expand_holds hv.1 henv
  -- both slots log `KU` of the value of `t`
  have hboth : (∃ hi : iv i < dt.length,
        GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).label) ∧
      ∃ hj : iv j < dt.length,
        GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label := by
    rcases hlog with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hoi := hex _ hi
      have hoj := hex _ hj
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU] at hoi hoj
      exact ⟨hoi, hoj⟩
    · exact ⟨logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hi,
        logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hj⟩
  obtain ⟨⟨hi', hli⟩, hj', hlj⟩ := hboth
  have heq := hev hen dt hv hn _ _ hi' hj' _ hli hlj
  exact ⟨_, List.mem_singleton_self _, .cons hnext henv (Constraint.eqIdx_holds heq)⟩

/-- **The merge of two logged `KU` is sound on the traces the evidence covers**: a realized
context has a realized case (`kuUnique_extends`). -/
theorem checkKuUniqueReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KUUnique registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkKuUniqueReduction registry enabled next ctx t i j = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (kuUnique_extends registry hev hv hn hnext hred henv)

/-- **The merge of two conclusions `KD`, extending the valuation**, on the traces the evidence
covers (`KDUnique`), for two conclusions the context records under the reduction's pattern or
under patterns that are it after the context's definitions: the two steps are one under the
context's valuations. -/
theorem kdUnique_extends (registry : GRuleRegistry Sig) {enabled : Bool}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KDUnique registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    {ctx : Ctx Sig}
    {t : Sig.GTermPattern} {i j : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkKdUniqueReduction registry enabled next ctx t i j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkKdUniqueReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  obtain ⟨⟨hen, -⟩, hrec⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  -- the reduction reads the context's expansion
  have hex := Ctx.expand_holds hv.1 henv
  -- both steps conclude `KD` of the value of `t`
  have hboth : (∃ hi : iv i < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion) ∧
      ∃ hj : iv j < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).conclusion := by
    rcases hrec with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hci := hex _ hi
      have hcj := hex _ hj
      simp only [Constraint.holds, evalT_KD] at hci hcj
      exact ⟨hci, hcj⟩
    · exact ⟨concludesKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hi,
        concludesKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hj⟩
  obtain ⟨⟨hi', hki⟩, hj', hkj⟩ := hboth
  have heq := hev hen dt hv hn _ _ hi' hj' _ hki hkj
  exact ⟨_, List.mem_singleton_self _, .cons hnext henv (Constraint.eqIdx_holds heq)⟩

/-- **The merge of two conclusions `KD` is sound on the traces the evidence covers**: a realized
context has a realized case (`kdUnique_extends`). -/
theorem checkKdUniqueReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KDUnique registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkKdUniqueReduction registry enabled next ctx t i j = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (kdUnique_extends registry hev hv hn hnext hred henv)

/-! ## Deconstruction before construction -/

theorem coerceAtSlot_holds {registry : GRuleRegistry Sig} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hj : iv j < dt.length)
    (htheory : (dt[iv j]'hj).theory = registry.theory)
    (hlj : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (h : (dt[iv j]'hj).lawfulRule = AttackerRules.coerce Sig ∨ ∃ p ∈ heads, ∃ args : List Sig.GTerm,
      args.length = p.2 ∧ registry.theory.normTerm (t.eval tv) = .func p.1 args) :
    ∀ c ∈ coerceAtSlot registry heads t j, c.holds registry dt tv iv π := by
  intro c hc
  unfold coerceAtSlot at hc
  split at hc
  · rename_i hnt
    rw [List.mem_singleton] at hc
    subst hc
    rcases h with h | ⟨p, hp, args, hlen, heq⟩
    · -- the step is a `coerce`, whose one action is the `KU` of its parameter
      refine ⟨hj, h, fun x hx => ?_⟩
      rw [Node.ofSubst_σ (lr := AttackerRules.coerce Sig) hx]
      have hx' : x = AttackerRules.x_id := by
        simpa [Node.ofSubst, AttackerRules.coerce] using hx
      subst hx'
      obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hlj
      rw [h] at hap
      simp only [AttackerRules.coerce, List.mem_singleton] at hap
      subst hap
      rw [htheory] at hev
      simpa [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
        GAction.mapTerms, AttackerRules.x] using hev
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
      | fresh _ | const _ => simp [nonTransparentHead] at hnt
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
    m < iv j ∧ ∀ c ∈ coerceAtSlot registry heads t j, c.holds registry dt tv iv π := by
  obtain ⟨hlt, hco⟩ := hord dt hv hn _ _ hm hj _ hcm hlj
  exact ⟨hlt, coerceAtSlot_holds hj (registry.step_theory hv.1 hj) hlj
    (hco.imp_right fun ⟨p, hp, args, hl, he⟩ => ⟨p, hp, args, hl, he⟩)⟩

/-- The branch for a `KD` the step at `#i` concludes: the `KU` comes after it. -/
theorem kdBeforeKu_concluded (hord : KDBeforeKU registry NR heads) (hv : registry.ValidTrace dt)
    (hn : NR dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hku : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (hkd : ∃ hi : iv i < dt.length,
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion) :
    ∀ c ∈ (Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ++ ctx,
      c.holds registry dt tv iv π := by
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
    (hn : NR dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hku : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (hkd : ∃ s, GSteps registry initialState (dt.take (iv i)) s ∧
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ s) :
    ∀ c ∈ (Constraint.factInState (.KD t) j :: coerceAtSlot registry heads t j) ++ ctx,
      c.holds registry dt tv iv π := by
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

/-- **The ordering of a deconstruction before a construction, extending the valuation**, on the
traces the evidence covers (`KDBeforeKU`), for a `KU` and a `KD` the context records under the
reduction's pattern or under patterns that are it after the context's definitions: its case holds
under the context's valuations (`kdBeforeKu_concluded`, `kdBeforeKu_inState`). -/
theorem kdBeforeKu_extends (registry : GRuleRegistry Sig) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {NR : GDetailedTrace Sig → Prop}
    (hev : enabled = true → KDBeforeKU registry NR heads)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    {ctx : Ctx Sig}
    {t : Sig.GTermPattern} {i j : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkKdBeforeKuReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hen =>
  have hord := hev hen
  -- the reduction reads the context's expansion
  have hex := Ctx.expand_holds hv.1 henv
  -- a case that holds under the context's valuations, with every constraint of the context
  have hcase : ∀ new : Ctx Sig, (∀ c ∈ new ++ ctx, c.holds registry dt tv iv π) →
      ∃ c ∈ [next.case new ctx], CaseExtends registry dt π next tv iv c := fun new h =>
    ⟨_, List.mem_singleton_self _,
      .of_agree hnext ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, h⟩⟩
  -- the `KU` and the `KD` read after the definitions
  have hafter : ∀ cases, kdBeforeKuAfter registry heads next ctx t i j = some cases →
      ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
    intro cases h
    simp only [kdBeforeKuAfter] at h
    split at h
    case isFalse => simp at h
    case isTrue hku =>
    have hku' := logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hku
    split at h
    · rename_i hkd
      simp only [Option.some.injEq] at h
      subst h
      exact hcase _ (kdBeforeKu_concluded hord hv hn henv hku'
        (concludesKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hkd))
    · split at h
      · rename_i hkd
        simp only [Option.some.injEq] at h
        subst h
        exact hcase _ (kdBeforeKu_inState hord hv hn henv hku'
          (holdsKDAfter_sound hex (resolveN_ctxDefs_sound hex _)
            ((Bool.and_eq_true _ _).mp hkd).2))
      · simp at h
  split at hred
  · -- the `KU` as recorded
    rename_i hobs
    have ho := hex _ (List.contains_iff_mem.mp hobs)
    simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      evalT_actKU] at ho
    split at hred
    · -- a recorded conclusion `KD t` at `#i`
      rename_i hci
      simp only [Option.some.injEq] at hred
      subst hred
      have hc := hex _ (List.contains_iff_mem.mp hci)
      simp only [Constraint.holds, evalT_KD] at hc
      exact hcase _ (kdBeforeKu_concluded hord hv hn henv ho hc)
    · split at hred
      · -- `KD t` in the state at `#i`, for a term of a `coerce`
        rename_i hfi
        simp only [Option.some.injEq] at hred
        subst hred
        have hf := hex _ (List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hfi).2)
        simp only [Constraint.holds, evalT_KD] at hf
        exact hcase _ (kdBeforeKu_inState hord hv hn henv ho hf)
      · exact hafter _ hred
  · exact hafter _ hred

/-- **The ordering of a deconstruction before a construction is sound on the traces the evidence
covers**: a realized context has a realized case (`kdBeforeKu_extends`). -/
theorem checkKdBeforeKuReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    {heads : List (Sig.FunSym × Nat)} {NR : GDetailedTrace Sig → Prop}
    (hev : enabled = true → KDBeforeKU registry NR heads)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (kdBeforeKu_extends registry hev hv hn hnext hred henv)

/-! ## Construction nodes in normal form -/

/-- The symbol `constructionSymbol?` finds is one of the list, and the rule is its construction
rule. -/
theorem constructionSymbol?_eq_some {syms : List Sig.FunSym} {r : GProtocolRule Sig}
    {g : Sig.FunSym} (h : constructionSymbol? syms r = some g) :
    g ∈ syms ∧ r = AttackerRules.kuApplyRule Sig g := by
  unfold constructionSymbol? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
      exact hc
    · cases h
  · cases h

/-- **The condition `constructionNormalAt?` finds holds**, on the traces the evidence covers:
the node's step applies `g` to the normal forms of its arguments, which are the instances of the
node's argument patterns under normal values (`evalNormal`), and that application is its own
normal form (`ConstructionIrreducible`), or its own normal form up to the arrangement of AC
factors (`ConstructionIrreducibleAC`). -/
theorem constructionNormalAt?_holds (registry : GRuleRegistry Sig)
    {syms symsAC : List Sig.FunSym} {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ g ∈ syms, ConstructionIrreducible registry NR g)
    (hevAC : ∀ g ∈ symsAC, ConstructionIrreducibleAC registry NR g)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {ctx : Ctx Sig}
    {s : TimeMetaId} {c : Constraint Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (h : constructionNormalAt? registry syms symsAC ctx s = some c) :
    c.holds registry dt tv iv π := by
  unfold constructionNormalAt? at h
  obtain ⟨d, hd, hdc⟩ := List.exists_of_findSome?_eq_some h
  cases d with
  | node t n =>
      simp only at hdc
      split at hdc
      · cases hsym : constructionSymbol? (syms ++ symsAC) n.rule.rule with
        | none => rw [hsym] at hdc; cases hdc
        | some g =>
            rw [hsym] at hdc
            simp only at hdc
            split at hdc
            · rename_i hall
              cases hdc
              obtain ⟨hgs, hrg⟩ := constructionSymbol?_eq_some hsym
              obtain ⟨hlt, hrule, hparams⟩ := henv _ hd
              have hstep : (dt[iv t]'hlt).lawfulRule.rule = AttackerRules.kuApplyRule Sig g := by
                rw [hrule]; exact hrg
              have hargs : (constructionArgPats n g).map
                  (fun p => p.eval fun x => registry.theory.normTerm (tv x)) =
                  (List.range (Sig.funArity g)).map fun k =>
                    registry.theory.normTerm ((dt[iv t]'hlt).valuation ⟨k⟩) := by
                unfold constructionArgPats
                rw [List.map_map]
                refine List.map_congr_left fun k hk => ?_
                have hen : evalNormal registry.theory (n.σ ⟨k⟩) = true :=
                  List.all_eq_true.mp hall _ (List.mem_map_of_mem hk)
                have hk' : (⟨k⟩ : TermMetaId) ∈ n.rule.rule.params := by
                  rw [hrg]
                  simp only [AttackerRules.kuApplyRule, List.mem_map]
                  exact ⟨k, hk, rfl⟩
                simp only [Function.comp_apply]
                rw [hparams _ hk', ← normTerm_eval_normVal registry.theory tv (n.σ ⟨k⟩)]
                exact (Irreducible.of_evalNormal registry.theory hen tv).symm
              unfold constructionCondition
              by_cases hgc : syms.contains g = true
              · rw [ite_eq_left hgc]
                have hirr := hev g (List.contains_iff_mem.mp hgc) dt hv hn (iv t) hlt hstep
                show Irreducible registry.theory _ tv
                unfold Irreducible
                rw [GTermPattern.eval_func, hargs]
                exact hirr
              · rw [ite_eq_right hgc]
                have hgAC : g ∈ symsAC := by
                  rcases List.mem_append.mp hgs with h' | h'
                  · exact absurd (List.contains_iff_mem.mpr h') hgc
                  · exact h'
                have hirr := hevAC g hgAC dt hv hn (iv t) hlt hstep
                show IrreducibleAC registry.theory _ tv
                unfold IrreducibleAC
                rw [GTermPattern.eval_func, hargs]
                exact hirr
            · cases hdc
      · cases hdc
  | _ => simp at hdc

/-- **The normal-form condition of a construction node, extending the valuation**, on the traces
the evidence covers (`ConstructionIrreducible` for each symbol it names, and
`ConstructionIrreducibleAC` for each it names for the condition up to the arrangement of AC
factors): its one case holds under the context's valuations (`constructionNormalAt?_holds`). -/
theorem constructionNormal_extends (registry : GRuleRegistry Sig)
    {syms symsAC : List Sig.FunSym} {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ g ∈ syms, ConstructionIrreducible registry NR g)
    (hevAC : ∀ g ∈ symsAC, ConstructionIrreducibleAC registry NR g)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    {ctx : Ctx Sig} {s : TimeMetaId} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkConstructionNormalReduction registry syms symsAC next ctx s = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkConstructionNormalReduction at hred
  split at hred
  · cases hred
  cases hc : constructionNormalAt? registry syms symsAC ctx s with
  | none => rw [hc] at hred; cases hred
  | some c =>
      rw [hc] at hred
      simp only [Option.map_some, Option.some.injEq] at hred
      subst hred
      refine ⟨_, List.mem_singleton_self _,
        .of_agree hnext ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, fun x hx => ?_⟩⟩
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact constructionNormalAt?_holds registry hev hevAC hv hn henv hc
      · exact henv x hx

/-! ## A reduction that needs no non-redundant traces is checked as over every trace -/

section Plain

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)

/-- **A reduction that needs no non-redundant traces is checked as over every trace**, with data
that has no source table (with one, `solveAction` takes the table's cases first). -/
theorem checkReductionFromR_eq {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    (hD : D.table = []) (h : r.needsNonRedundant = false) :
    checkReductionFromR registry refs D next ctx r =
      checkReductionFrom registry refs next ctx r := by
  cases r with
  | solveAction s A => simp only [checkReductionFromR, hD, tableSolveActionCases?]; rfl
  | _ => first | rfl | simp [Reduction.needsNonRedundant] at h

theorem checkReductionR_eq {ctx : Ctx Sig} {r : Reduction Sig} (hD : D.table = [])
    (h : r.needsNonRedundant = false) :
    checkReductionR registry refs D ctx r = checkReduction registry refs ctx r := by
  rw [checkReductionR, checkReduction, checkReductionFromR_eq registry refs D hD h]

/-- **A reduction other than `solveAction` reads no source table**: it is checked with the data
and a table as with the data. -/
theorem checkReductionFromR_withTable {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    (T : List (SourceEntry Sig)) (h : ∀ s A, r ≠ .solveAction s A) :
    checkReductionFromR registry refs (D.withTable T) next ctx r =
      checkReductionFromR registry refs D next ctx r := by
  cases r <;> first | rfl | exact absurd rfl (h _ _)

/-- **The table and the rules read no graph source**: a reduction is checked with the data and
graph sources as with the data, by `checkReductionFromR`. -/
theorem checkReductionFromR_withGraphSources {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    (S : List (GraphSource Sig)) :
    checkReductionFromR registry refs (D.withGraphSources S) next ctx r =
      checkReductionFromR registry refs D next ctx r := by
  cases r <;> rfl

end Plain

/-- The criteria's own data has no source table. -/
theorem RedundancyCriteria.checkerData_withTable_nil {registry : GRuleRegistry Sig}
    (R : RedundancyCriteria registry) [ReductionEvidence R] :
    R.checkerData.withTable [] = R.checkerData :=
  rfl

/-- What `tableSolveActionCases?` gives are the table's cases at the goal. -/
theorem tableCasesAt?_of_tableSolveActionCases? {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {T : List (SourceEntry Sig)} {next : Supply} {ctx : Ctx Sig}
    {s : TimeMetaId} {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)}
    (h : tableSolveActionCases? registry T next ctx s A = some cases) :
    tableCasesAt? registry T next ctx s A = some cases := by
  unfold tableSolveActionCases? at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact h
    · exact absurd h (by simp)

/-! ## The certificate of a source table -/

/-- **A source table covers its goals** on the valid traces `NR` keeps: where it gives cases for
an action goal (`tableCasesAt?`) in a context that its supply bounds and that holds, with a
provider assignment of the trace, one of them is in the extending form (`CaseExtends`).  The
checker's soundness takes this of the table it reads (`CriteriaData.table`), and the covering
theorem gives it of a table whose entries are certified (`SourceEntry.tableCoversOn`,
`SourceCasesSound.lean`).  It names no checker: an entry's certificate is about the plan checker,
whose soundness is what takes it. -/
def TableCoversOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (NR : GDetailedTrace Sig → Prop) (T : List (SourceEntry Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
    ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
    ∀ {next : Supply} {ctx : Ctx Sig}, next.Bounds ctx →
    ∀ {s : TimeMetaId} {A : GActionPattern Sig} {cases : List (Supply × Ctx Sig)},
      tableCasesAt? registry T next ctx s A = some cases →
    ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
      (∀ c ∈ ctx, c.holds registry dt tv iv π) → ∃ c ∈ cases, CaseExtends registry dt π next tv iv c

/-- The empty table gives no cases. -/
theorem TableCoversOn.nil {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {NR : GDetailedTrace Sig → Prop} : TableCoversOn registry NR [] :=
  by intro _ _ _ _ _ _ _ _ _ _ _ h; simp [tableCasesAt?] at h

/-- A table that covers its goals on the traces `NR` keeps covers them on fewer traces. -/
theorem TableCoversOn.weaken {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {NR NR' : GDetailedTrace Sig → Prop} {T : List (SourceEntry Sig)}
    (h : TableCoversOn registry NR T) (hw : ∀ dt, NR' dt → NR dt) : TableCoversOn registry NR' T :=
  fun hv hn => h hv (hw _ hn)

/-- **A reduction checked on a context by itself is the reduction checked from the context's
ceilings**, the cases without their supplies (`checkReduction_eq_some`, over non-redundant
traces). -/
theorem checkReductionR_eq_some {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} {ctxs : List (Ctx Sig)}
    (h : checkReductionR registry refs D ctx r = some ctxs) :
    ∃ cases, checkReductionFromR registry refs D (Supply.ofCtx ctx) ctx r = some cases ∧
      caseCtxs cases = ctxs :=
  Option.map_eq_some_iff.mp h

/-! ## Soundness over non-redundant traces -/

section Sound

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry) (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
  [ReductionEvidence R] [ReductionEvidenceSound R]

/-- **A reduction that needs non-redundant traces has a case in the extending form**, on a valid
trace the criteria keep, by the criteria's evidence for it. -/
theorem checkReductionFromR_caseExtends_of_needs {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hk : r.needsNonRedundant = true)
    (hred : checkReductionFromR registry refs R.checkerData next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  cases r with
  | kuImplicit t j =>
      -- a transparent head first, a union otherwise
      cases hki : checkKuImplicitReduction registry (ReductionEvidence.transparent (R := R)) next
          ctx t j with
      | some cs =>
          have hred' : (some cs : Option (List (Supply × Ctx Sig))) = some cases := by
            simpa [checkReductionFromR, RedundancyCriteria.checkerData, hki] using hred
          exact kuImplicit_extends registry (ReductionEvidence.transparent (R := R))
            ReductionEvidenceSound.transparent_sound hv hn hnext (hki.trans hred') henv
      | none =>
          have hred' : checkKuUnionReduction registry (ReductionEvidence.unions (R := R)) next ctx
              t j = some cases := by
            simpa [checkReductionFromR, RedundancyCriteria.checkerData, hki] using hred
          exact kuUnion_extends registry (ReductionEvidence.unions (R := R))
            ReductionEvidenceSound.unions_sound hv hn hnext hred' henv
  | kuUnique t i j =>
      exact kuUnique_extends registry ReductionEvidenceSound.kuUnique_sound hv hn hnext hred henv
  | kdUnique t i j =>
      exact kdUnique_extends registry ReductionEvidenceSound.kdUnique_sound hv hn hnext hred henv
  | kdBeforeKu t i j =>
      exact kdBeforeKu_extends registry ReductionEvidenceSound.kdBeforeKu_sound hv hn hnext hred
        henv
  | constructionNormal s =>
      exact constructionNormal_extends registry ReductionEvidenceSound.constructionNormal_sound
        ReductionEvidenceSound.constructionNormalAC_sound hv hn hnext hred henv
  | _ => simp [Reduction.needsNonRedundant] at hk

include hrefs

/-- **A reduction over non-redundant traces has a case in the extending form**: on a valid trace
the criteria keep, from valuations under which the context holds with a provider assignment of
the trace, where the context's supply bounds it, one of its cases has a supply that is at least
the context's and bounds the case, and holds under valuations that agree with them below the
context's supply (`CaseExtends`).  The sources are certified over the traces the criteria keep,
in the extending form too (`checkReductionFrom_caseExtendsOn`).  The reduction is checked with
the criteria's data and the source table `T`, which covers its goals there (`TableCoversOn`):
the cases `solveAction` takes from the table are covered by that, the others as without it. -/
theorem checkReductionFromR_caseExtends (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    (T : List (SourceEntry Sig)) (htable : TableCoversOn registry R.NonRedundant T)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromR registry refs (R.checkerData.withTable T) next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  by_cases hs : ∃ s A, r = .solveAction s A
  · obtain ⟨s, A, rfl⟩ := hs
    cases htc : tableSolveActionCases? registry T next ctx s A with
    | some cs =>
        -- the table's cases
        have hcs : cs = cases := by
          simpa [checkReductionFromR, CriteriaData.withTable, htc, checkReductionFrom] using hred
        subst hcs
        exact htable hv hn hπ hnext (tableCasesAt?_of_tableSolveActionCases? htc) henv
    | none =>
        -- the rules', where no entry applies
        have hred' : checkReductionFrom registry refs next ctx (.solveAction s A) = some cases := by
          simpa [checkReductionFromR, CriteriaData.withTable, htc, checkReductionFrom] using hred
        exact checkReductionFrom_caseExtendsOn registry refs hrefs hext hv.1 hv.2 hn hπ hnext
          hred' henv
  rw [checkReductionFromR_withTable registry refs R.checkerData T
    fun s A h => hs ⟨s, A, h⟩] at hred
  by_cases hk : r.needsNonRedundant = true
  · exact checkReductionFromR_caseExtends_of_needs registry refs R hv hn hnext hk hred henv
  · rw [checkReductionFromR_eq registry refs R.checkerData rfl (by simpa using hk)] at hred
    exact checkReductionFrom_caseExtendsOn registry refs hrefs hext hv.1 hv.2 hn hπ hnext hred
      henv

/-- **Reduction soundness over non-redundant traces in the extending form**, for a reduction
checked on a context by itself: on a valid trace the criteria keep, valuations under which the
context holds, with a provider assignment of the trace, extend to valuations under which one of
the cases holds, with the same provider assignment; the two agree below the context's ceilings,
the supply the reduction is checked from (`checkReductionFromR_caseExtends`). -/
theorem checkReductionR_extends (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {ctx : Ctx Sig} {r : Reduction Sig}
    {ctxs : List (Ctx Sig)} (hred : checkReductionR registry refs R.checkerData ctx r = some ctxs)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π :=
  let ⟨_, hred, hctxs⟩ := checkReductionR_eq_some hred
  let ⟨c, hmem, _, _, _, h⟩ :=
    checkReductionFromR_caseExtends registry refs R hrefs hext [] TableCoversOn.nil hv hn hπ
      (Supply.ofCtx_bounds ctx) hred henv
  ⟨c.2, hctxs ▸ mem_caseCtxs hmem, h⟩

/-- **A reduction over non-redundant traces, from a supply, keeps a context realized** on a valid
trace the criteria keep: a realized context that its supply bounds has a realized case that its
supply bounds.  A reduction that needs non-redundant traces has a case in the extending form, by
`hn` with the criteria's evidence for it (`checkReductionFromR_caseExtends_of_needs`); `producer`
and `producerAt` use `hn` with the sources' certificate (`checkReductionFrom_soundOn`); the cases
`solveAction` takes from the source table `T`, the table's certificate (`TableCoversOn`). -/
theorem checkReductionFromR_sound (T : List (SourceEntry Sig))
    (htable : TableCoversOn registry R.NonRedundant T) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromR registry refs (R.checkerData.withTable T) next ctx r = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  by_cases hs : ∃ s A, r = .solveAction s A
  · obtain ⟨s, A, rfl⟩ := hs
    cases htc : tableSolveActionCases? registry T next ctx s A with
    | some cs =>
        have hcs : cs = cases := by
          simpa [checkReductionFromR, CriteriaData.withTable, htc, checkReductionFrom] using hred
        subst hcs
        obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
        obtain ⟨c, hmem, h⟩ :=
          htable hv hn hπ hnext (tableCasesAt?_of_tableSolveActionCases? htc) henv
        exact ⟨c, hmem, h.bounds_realized hπ⟩
    | none =>
        have hred' : checkReductionFrom registry refs next ctx (.solveAction s A) = some cases := by
          simpa [checkReductionFromR, CriteriaData.withTable, htc, checkReductionFrom] using hred
        exact checkReductionFrom_soundOn registry refs hrefs hv.1 hv.2 hn hnext hred' hreal
  rw [checkReductionFromR_withTable registry refs R.checkerData T
    fun s A h => hs ⟨s, A, h⟩] at hred
  by_cases hk : r.needsNonRedundant = true
  · obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    obtain ⟨c, hmem, h⟩ :=
      checkReductionFromR_caseExtends_of_needs registry refs R hv hn hnext hk hred henv
    exact ⟨c, hmem, h.bounds_realized hπ⟩
  · rw [checkReductionFromR_eq registry refs R.checkerData rfl (by simpa using hk)] at hred
    exact checkReductionFrom_soundOn registry refs hrefs hv.1 hv.2 hn hnext hred hreal

/-- A reduction over non-redundant traces keeps a context realized on a valid non-redundant trace
realized: some case is (`checkReductionFromR_sound`, from the context's ceilings). -/
theorem checkReductionR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig)
    (ctxs : List (Ctx Sig)) (hred : checkReductionR registry refs R.checkerData ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) : ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReductionR_eq_some hred
  realized_caseCtxs hctxs
    ((checkReductionFromR_sound registry refs R hrefs [] TableCoversOn.nil hv hn
      (Supply.ofCtx_bounds ctx) hred hreal).imp fun _ h => ⟨h.1, h.2.2⟩)

/-! ## The plan checker's reduction, with graph sources first -/

/-- **A plan's reduction over non-redundant traces has a case in the extending form**, with the
criteria's data, the source table `T` and the graph sources `S`: the cases `solveAction` and
`solvePremise` take from a graph source are covered by its certificate
(`graphActionCases?_extends`, `graphPremiseCases?_extends`), the others are
`checkReductionFromR`'s, which reads no graph source (`checkReductionFromR_withGraphSources`,
`checkReductionFromR_caseExtends`). -/
theorem checkReductionFromG_caseExtends (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
    (T : List (SourceEntry Sig)) (htable : TableCoversOn registry R.NonRedundant T)
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry refs ((R.checkerData.withTable T).withGraphSources S)
      next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  -- the table's and the rules' cases, as without graph sources
  have hrest : ∀ r', checkReductionFromR registry refs
      ((R.checkerData.withTable T).withGraphSources S) next ctx r' = some cases →
      ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := fun r' h => by
    rw [checkReductionFromR_withGraphSources] at h
    exact checkReductionFromR_caseExtends registry refs R hrefs hext T htable hv hn hπ hnext h henv
  by_cases hs : ∃ s A, r = .solveAction s A
  · obtain ⟨s, A, rfl⟩ := hs
    cases hg : graphActionCases? registry S next ctx s A with
    | some cs =>
        -- a graph source's cases
        have hcs : cs = cases := by
          simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred
        subst hcs
        exact graphActionCases?_extends hsources hv hn hπ hnext hg henv
    | none =>
        exact hrest (.solveAction s A)
          (by simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred)
  by_cases hp : ∃ t l, r = .solvePremise t l
  · obtain ⟨t, l, rfl⟩ := hp
    cases hg : graphPremiseCases? registry S next ctx t l with
    | some cs =>
        have hcs : cs = cases := by
          simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred
        subst hcs
        exact graphPremiseCases?_extends hsources hv hn hπ hnext hg henv
    | none =>
        exact hrest (.solvePremise t l)
          (by simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred)
  rw [checkReductionFromG_of_ne (fun s A h => hs ⟨s, A, h⟩) (fun t l h => hp ⟨t, l, h⟩)] at hred
  exact hrest r hred

/-- **A plan's reduction over non-redundant traces, from a supply, keeps a context realized**,
with the criteria's data, the source table `T` and the graph sources `S`: a realized context that
its supply bounds has a realized case that its supply bounds.  The cases a graph source gives, by
its certificate (`graphActionCases?_extends`, `graphPremiseCases?_extends`); the others, as
`checkReductionFromR_sound` has them. -/
theorem checkReductionFromG_sound (T : List (SourceEntry Sig))
    (htable : TableCoversOn registry R.NonRedundant T) (S : List (GraphSource Sig))
    (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry refs ((R.checkerData.withTable T).withGraphSources S)
      next ctx r = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  have hrest : ∀ r', checkReductionFromR registry refs
      ((R.checkerData.withTable T).withGraphSources S) next ctx r' = some cases →
      ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := fun r' h => by
    rw [checkReductionFromR_withGraphSources] at h
    exact checkReductionFromR_sound registry refs R hrefs T htable hv hn hnext h hreal
  by_cases hs : ∃ s A, r = .solveAction s A
  · obtain ⟨s, A, rfl⟩ := hs
    cases hg : graphActionCases? registry S next ctx s A with
    | some cs =>
        have hcs : cs = cases := by
          simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred
        subst hcs
        obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
        obtain ⟨c, hmem, h⟩ := graphActionCases?_extends hsources hv hn hπ hnext hg henv
        exact ⟨c, hmem, h.bounds_realized hπ⟩
    | none =>
        exact hrest (.solveAction s A)
          (by simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred)
  by_cases hp : ∃ t l, r = .solvePremise t l
  · obtain ⟨t, l, rfl⟩ := hp
    cases hg : graphPremiseCases? registry S next ctx t l with
    | some cs =>
        have hcs : cs = cases := by
          simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred
        subst hcs
        obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
        obtain ⟨c, hmem, h⟩ := graphPremiseCases?_extends hsources hv hn hπ hnext hg henv
        exact ⟨c, hmem, h.bounds_realized hπ⟩
    | none =>
        exact hrest (.solvePremise t l)
          (by simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred)
  rw [checkReductionFromG_of_ne (fun s A h => hs ⟨s, A, h⟩) (fun t l h => hp ⟨t, l, h⟩)] at hred
  exact hrest r hred

end Sound

/-- **Reduction soundness over every trace in the extending form**: with the data of no criteria,
for sources certified over every trace, in the extending form over every trace too. -/
theorem checkReductionR_extends_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    (hext : ∀ r ∈ refs, r.ExtendsOn fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hπ : Providers dt π)
    {ctx : Ctx Sig} {r : Reduction Sig} {ctxs : List (Ctx Sig)}
    (hred : checkReductionR registry refs
      (RedundancyCriteria.none (registry := registry)).checkerData ctx r = some ctxs)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π :=
  checkReductionR_extends registry refs RedundancyCriteria.none
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) hext hv trivial hπ hred henv

end Tamalean.Core.Refutation.Checker
