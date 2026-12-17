module

public import Tamalean.Engine.Proof.Checker.RedundancyPatterns
public import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Metatheory.Proof.Sources.GraphSourcesSound
import Tamalean.Metatheory.NonRedundant.TraceSurgery
public import Tamalean.Metatheory.Theory.UnionNormalForm
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Metatheory.Proof.Checker.KdChainsSound
import Tamalean.Metatheory.Normalized.DeconChain
import Tamalean.Metatheory.Proof.Matching.UnifySound
public import Tamalean.Metatheory.Proof.Checker.NodeBindingSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
public import Mathlib.Data.List.GetD
public import Tamalean.Metatheory.NonRedundant.GroupSplit
import Tamalean.Metatheory.Proof.Constraints.GroupSplitSound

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
context's valuations; the chain step takes, at a union, one element out of the chain's start: the
step of the trace concludes an element (one element out), which is one of its parts, and the
union cancels, so the step's second part is the rest of the start (`takeOutUnifiers_holds`,
`checkChainStepR_extends`).  So one reduction over non-redundant traces has a case in that form
(`checkReductionFromR_caseExtends`), under the hypothesis of
`checkReductionFrom_caseExtendsOn` for the sources; that a realized context has a realized case
(`checkReductionFromR_sound`, `checkReductionR_sound`) does not need it.

A reduction is checked from a supply, which a plan carries (`checkReductionFromR`), or on a
context by itself, from the context's ceilings (`checkReductionR`): the theorems about the second
are those about the first at that supply (`checkReductionR_eq_some`).

The plan checker's reduction reads the data's graph sources first at `solveAction` and
`solvePremise` (`checkReductionFromG`), a model's source table among them: its theorems are
stated for the criteria's data with graph sources `S` (`CriteriaData.withGraphSources`), and take
that each source is certified (`GraphSource.ExtendsOn`), which covers the cases it gives
(`graphActionCases?_extends`, `graphPremiseCases?_extends`); where no source applies, the
reduction is `checkReductionFromR`'s, which reads no graph source
(`checkReductionFromR_withGraphSources`), and its theorems apply
(`checkReductionFromG_caseExtends`, `checkReductionFromG_sound`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The evidence of the reductions that need non-redundant traces -/

/-- **What eager splitting of `f`-applications needs**: on every valid trace meeting `NR`, a
logged `KU (f(a₁, …, aₙ))` with `n` arguments has each `KU aₖ` logged strictly earlier.  It
holds when the criteria rule out that such a term was coerced from deconstruction knowledge
(Tamarin's normal-form condition N2) and nothing but `f`'s construction rule builds one. -/
def TransparentSplit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (f : Sig.FunSym) (n : Nat) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (j : Nat) (hj : j < dt.length)
    (args : List Sig.GTerm), args.length = n → GAction.KU (.func f args) ∈ (dt[j]'hj).label →
      ∀ a ∈ args, ∃ k, ∃ hk : k < dt.length, k < j ∧ GAction.KU a ∈ (dt[k]'hk).label

/-- Splitting that is sound on the traces meeting `NR` is sound on those meeting anything
stronger. -/
theorem TransparentSplit.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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

/-- **What the reductions at a union `u` need**, eager splitting of a logged union and the chain
step at its union deconstruction: `u` is a union of the registry's carrier
(`GTheory.UnionCarrier`: the elements of an instance are those of its parts' normal forms), on
every valid trace meeting `NR` the elements of a union are known before it (`ElementsFirst`), and
every step of the union deconstruction at `u` concludes an element of the union it reads, no union
(the redundancy criterion *one element out*, `OneElementOut`, stated on the step's valuation:
the rule concludes its first part). -/
structure UnionSplit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (u : Sig.FunSym) : Prop where
  carrier : registry.theory.UnionCarrier u
  elementsFirst : ∀ dt, registry.ValidTrace dt → NR dt → ElementsFirst u dt
  oneOut : ∀ dt, registry.ValidTrace dt → NR dt → ∀ st ∈ dt,
    st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u →
      ¬ Spine.IsApp u (st.theory.normTerm (st.valuation ⟨0⟩))

theorem UnionSplit.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR NR' : GDetailedTrace Sig → Prop}
    {u : Sig.FunSym} (h : UnionSplit registry NR u) (hw : ∀ dt, NR' dt → NR dt) :
    UnionSplit registry NR' u :=
  ⟨h.carrier, fun dt hv hn => h.elementsFirst dt hv (hw dt hn),
    fun dt hv hn => h.oneOut dt hv (hw dt hn)⟩

/-- **What eager splitting of a product or an inverse in the group `G` needs**: the carrier's
coefficient law for `G`, an inverse, and, on every valid trace meeting `NR`, the atoms of a product
or an inverse known before it (`GroupSplit.need`, the product split). -/
structure ProductSplitSound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (G : SymbolGroup Sig.toGTermSignature) : Prop where
  law : G.CoeffLaw registry.theory.normTerm
  inv : ∃ i, G.inv = some i
  atomsFirst : ∀ dt, registry.ValidTrace dt → NR dt → KUBefore (GroupSplit.need G) dt

theorem ProductSplitSound.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR NR' : GDetailedTrace Sig → Prop} {G : SymbolGroup Sig.toGTermSignature}
    (h : ProductSplitSound registry NR G) (hw : ∀ dt, NR' dt → NR dt) :
    ProductSplitSound registry NR' G :=
  ⟨h.law, h.inv, fun dt hv hn => h.atomsFirst dt hv (hw dt hn)⟩

/-- **What merging two logged `KU` needs**: on every valid trace meeting `NR`, two steps that log
the same `KU u` are one step.  It holds on the traces where the attacker derives each `KU` fact
once (Tamarin's normal-form condition N5↑). -/
def KUUnique (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
    (u : Sig.GTerm), GAction.KU u ∈ (dt[i]'hi).label → GAction.KU u ∈ (dt[j]'hj).label → i = j

/-- **What merging two conclusions `KD` needs**: on every valid trace meeting `NR`, two steps that
conclude the same `KD u` are one step (Tamarin's normal-form condition N5↓). -/
def KDUnique (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
    (u : Sig.GTerm), GFact.KD u ∈ (dt[i]'hi).conclusion → GFact.KD u ∈ (dt[j]'hj).conclusion →
      i = j

theorem KUUnique.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR NR' : GDetailedTrace Sig → Prop}
    (h : KUUnique registry NR) (hw : ∀ dt, NR' dt → NR dt) : KUUnique registry NR' :=
  fun dt hv hn => h dt hv (hw dt hn)

theorem KDUnique.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR NR' : GDetailedTrace Sig → Prop}
    (h : KDUnique registry NR) (hw : ∀ dt, NR' dt → NR dt) : KDUnique registry NR' :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **What ordering a deconstruction before a construction needs**: on every valid trace meeting
`NR`, a step concluding `KD u` comes before a step logging `KU u`, and that step is a `coerce`
unless `u` is an application of one of the heads `heads`, with its arity, or of a symbol at which
the carrier is not argument-wise (`GTheory.argwise`).  It holds on the traces where the attacker
deconstructs a message before he constructs it (Tamarin's normal-form condition N6, at the
carrier's gate, `DeconstructionFirst`).  The reduction puts the `coerce` only at an application of
a symbol at which the carrier is argument-wise (`nonTransparentHead`), so it reads neither
exception. -/
def KDBeforeKU (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (heads : List (Sig.FunSym × Nat)) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i j : Nat) (hi : i < dt.length) (hj : j < dt.length)
    (u : Sig.GTerm), GFact.KD u ∈ (dt[i]'hi).conclusion → GAction.KU u ∈ (dt[j]'hj).label →
      i < j ∧ ((dt[j]'hj).lawfulRule = AttackerRules.coerce Sig ∨
        (∃ p ∈ heads, ∃ args : List Sig.GTerm, args.length = p.2 ∧ u = .func p.1 args) ∨
        ∃ f args, u = .func f args ∧ registry.theory.argwise f = false)

theorem KDBeforeKU.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR NR' : GDetailedTrace Sig → Prop}
    {heads : List (Sig.FunSym × Nat)} (h : KDBeforeKU registry NR heads)
    (hw : ∀ dt, NR' dt → NR dt) : KDBeforeKU registry NR' heads :=
  fun dt hv hn => h dt hv (hw dt hn)

/-- **What marking a construction node of `g` irreducible needs**: on every valid trace meeting
`NR`, a step of `g`'s construction rule applies `g` to normal forms whose application is its own
normal form.  It holds where the criteria keep only constructions that are normal applications
(normal deduction's `NormalApplication`) and the theory's normal applications of `g` are
irreducible: Diffie–Hellman's at `exp` and at `inv`, not at `mult`, whose normal products are
products only up to the arrangement of their factors (`ConstructionIrreducibleAC`). -/
def ConstructionIrreducible (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (g : Sig.FunSym) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i : Nat) (hi : i < dt.length),
    (dt[i]'hi).lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
      registry.theory.normTerm (.func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))) =
        .func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))

theorem ConstructionIrreducible.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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
def ConstructionIrreducibleAC (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (g : Sig.FunSym) : Prop :=
  ∀ dt, registry.ValidTrace dt → NR dt → ∀ (i : Nat) (hi : i < dt.length),
    (dt[i]'hi).lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
      registry.theory.normTerm (.func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩))) =
        registry.theory.acCanon (.func g ((List.range (Sig.funArity g)).map fun k =>
          registry.theory.normTerm ((dt[i]'hi).valuation ⟨k⟩)))

theorem ConstructionIrreducibleAC.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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
own for its criteria (the frontend does, `Builtin.evidence`,
`Builtin.unionEvidence`).  Facts about the registry's
rules are not here but in the registry's evidence (`RegistryEvidence`), which the checker over
every trace takes too. -/
class ReductionEvidence {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RedundancyCriteria registry) where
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
  /-- The union symbols whose logged `KU` the checker splits into the elements', and whose
  union deconstruction takes one element out in a chain step. -/
  unions : List Sig.FunSym := []
  /-- The groups whose products' and inverses' logged `KU` the checker splits into the `KU` of
  their atoms. -/
  splitGroups : List (SymbolGroup Sig.toGTermSignature) := []
  /-- The symbols whose construction nodes the checker marks irreducible. -/
  constructionNormal : List Sig.FunSym := []
  /-- The symbols whose construction nodes the checker marks irreducible up to the arrangement
  of AC factors (`Constraint.irreducibleAC`). -/
  constructionNormalAC : List Sig.FunSym := []

/-- **The certificate of the evidence**: on the traces the criteria keep, every head it names
splits (`TransparentSplit`), the merges and the ordering it enables hold (`KUUnique`,
`KDUnique`, and `KDBeforeKU` with the evidence's transparent heads), every union symbol it
names splits into its elements and has its union deconstruction take one element out
(`UnionSplit`), every construction at a symbol it names for the
normal-form condition is irreducible (`ConstructionIrreducible`), and every one at a symbol it
names for the condition up to the arrangement of AC factors is so (`ConstructionIrreducibleAC`).
The
soundness of the checker over non-redundant traces takes it; every evidence below has one, and a
model registers one for its own (the frontend does, `Builtin.evidence_sound`,
`Builtin.unionEvidence_sound`). -/
class ReductionEvidenceSound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RedundancyCriteria registry)
    [e : ReductionEvidence R] : Prop where
  transparent_sound : ∀ p ∈ e.transparent, TransparentSplit registry R.NonRedundant p.1 p.2
  kuUnique_sound : e.kuUnique = true → KUUnique registry R.NonRedundant
  kdUnique_sound : e.kdUnique = true → KDUnique registry R.NonRedundant
  kdBeforeKu_sound : e.kdBeforeKu = true → KDBeforeKU registry R.NonRedundant e.transparent
  unions_sound : ∀ u ∈ e.unions, UnionSplit registry R.NonRedundant u
  splitGroups_sound : ∀ G ∈ e.splitGroups, ProductSplitSound registry R.NonRedundant G
  constructionNormal_sound : ∀ g ∈ e.constructionNormal,
      ConstructionIrreducible registry R.NonRedundant g
  constructionNormalAC_sound : ∀ g ∈ e.constructionNormalAC,
      ConstructionIrreducibleAC registry R.NonRedundant g

/-- **No evidence**, which every criteria have: it enables no reduction. -/
instance (priority := low) ReductionEvidence.none {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (R : RedundancyCriteria registry) : ReductionEvidence R := {}

instance (priority := low) ReductionEvidence.none_sound {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (R : RedundancyCriteria registry) :
    @ReductionEvidenceSound Sig _ registry _ R (ReductionEvidence.none R) :=
  ⟨fun _ hp => (nomatch hp), fun h => (nomatch h), fun h => (nomatch h), fun h => (nomatch h),
    fun _ hu => (nomatch hu), fun _ hg => (nomatch hg), fun _ hg => (nomatch hg),
    fun _ hg => (nomatch hg)⟩

/-- The evidence of criteria is evidence of the criteria that extend them. -/
instance ReductionEvidence.extend {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry}
    [e : ReductionEvidence R] {S : RedundancyStep registry R.NonRedundant} :
    ReductionEvidence (R.extend S) where
  transparent := e.transparent
  kuUnique := e.kuUnique
  kdUnique := e.kdUnique
  kdBeforeKu := e.kdBeforeKu
  freshNames := e.freshNames
  unions := e.unions
  splitGroups := e.splitGroups
  constructionNormal := e.constructionNormal
  constructionNormalAC := e.constructionNormalAC

instance ReductionEvidence.extend_sound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} [e : ReductionEvidence R] [h : ReductionEvidenceSound R]
    {S : RedundancyStep registry R.NonRedundant} :
    @ReductionEvidenceSound Sig _ registry _ (R.extend S) ReductionEvidence.extend :=
  ⟨fun p hp => (h.transparent_sound p hp).weaken fun _ h => h.1,
    fun hk => (h.kuUnique_sound hk).weaken fun _ h => h.1,
    fun hk => (h.kdUnique_sound hk).weaken fun _ h => h.1,
    fun hk => (h.kdBeforeKu_sound hk).weaken fun _ h => h.1,
    fun u hu => (h.unions_sound u hu).weaken fun _ h => h.1,
    fun G hG => (h.splitGroups_sound G hG).weaken fun _ h => h.1,
    fun g hg => (h.constructionNormal_sound g hg).weaken fun _ h => h.1,
    fun g hg => (h.constructionNormalAC_sound g hg).weaken fun _ h => h.1⟩

/-! ## What the checker reads from the criteria -/

/-- **The data the checker reads from the criteria `R`** and their evidence: the checks of their
forbidden patterns, the heads, the union symbols and the symbols of irreducible constructions
(strictly, or up to the arrangement of AC factors) the evidence names, and the merges and the
ordering it enables. -/
def _root_.Tamalean.Metatheory.RedundancyCriteria.checkerData {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (R : RedundancyCriteria registry) [e : ReductionEvidence R] : CriteriaData Sig where
  -- boxed, so that the checks the search calls are the patterns' own (`PatternCheck`)
  patterns := PatternCheck.runs (R.patterns.map fun p => ⟨p.check⟩)
  transparent := e.transparent
  kuUnique := e.kuUnique
  kdUnique := e.kdUnique
  kdBeforeKu := e.kdBeforeKu
  freshNames := e.freshNames
  unions := e.unions
  splitGroups := e.splitGroups
  constructionNormal := e.constructionNormal
  constructionNormalAC := e.constructionNormalAC

/-- The checks of the checker's data are those of the criteria's patterns. -/
theorem _root_.Tamalean.Metatheory.RedundancyCriteria.checkerData_patterns
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] :
    R.checkerData.patterns = R.patterns.map (·.check) := by
  simp [RedundancyCriteria.checkerData, Function.comp_def]

/-! ## Reading a context after its definitions -/

section Resolved

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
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

/-- The same for a conclusion `KD` of a node, whatever its rule: the step at `#i` concludes `KD`
of the value of `t` (`Node.conclusion_mem`). -/
theorem concludesKDAfter_sound (htr : registry.DetailedTraces dt)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {t : Sig.GTermPattern} {i : TimeMetaId} (h : concludesKDAfter res ctx (res t) i = true) :
    ∃ hi : iv i < dt.length,
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨F, hF, hb⟩ := List.any_eq_true.mp hb
      cases F with
      | KD a =>
          simp only [decide_eq_true_eq] at hb
          have ho := Node.conclusion_mem htr (henv _ hc) hF
          simp only [evalT_KD] at ho
          rw [← hres t, ← hb, hres a]
          exact ho
      | _ => simp at hb
  | _ => simp at hb

/-- The same for a `KD` in a state: the state before `#i` holds `KD` of the value of `t`, a
premise of a node at `#i`. -/
theorem holdsKDAfter_sound (htr : registry.DetailedTraces dt)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {res : Sig.GTermPattern → Sig.GTermPattern}
    (hres : ∀ p, registry.theory.normTerm ((res p).eval tv) = registry.theory.normTerm (p.eval tv))
    {t : Sig.GTermPattern} {i : TimeMetaId} (h : holdsKDAfter res ctx (res t) i = true) :
    ∃ s, GSteps registry initialState (dt.take (iv i)) s ∧
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ s := by
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  split at hb
  · rename_i s n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨rfl, hany⟩ := hb
    obtain ⟨F, hF, hFb⟩ := List.any_eq_true.mp hany
    split at hFb
    · rename_i a
      simp only [decide_eq_true_eq] at hFb
      obtain ⟨st, hst, hmem⟩ := Node.premise_inState htr (henv _ hc) hF
      refine ⟨st, hst, ?_⟩
      simp only [evalT_KD] at hmem
      rw [← hres t, ← hFb, hres a]
      exact hmem
    · simp at hFb
  · simp at hb

/-- The substitution of a realized context's definitions keeps the value of every pattern. -/
theorem resolveN_ctxDefs_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) (n : Nat)
    (p : Sig.GTermPattern) :
    registry.theory.normTerm ((resolveN (ctxDefs registry.theory ctx) n p).eval tv) =
      registry.theory.normTerm (p.eval tv) :=
  resolveN_sound registry.theory tv (ctxDefs_sound registry henv) n p

/-- The same read in normal form (`resolveNorm`), as the merges, the ordering and the eager splits
read it. -/
theorem resolveNorm_ctxDefs_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (p : Sig.GTermPattern) :
    registry.theory.normTerm
        ((resolveNorm registry.theory (ctxDefs registry.theory ctx) p).eval tv) =
      registry.theory.normTerm (p.eval tv) :=
  normTerm_eval_resolveNorm _ (resolveN_ctxDefs_sound henv _) p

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
theorem kuImplicitAdded_extends {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {tv : Sig.TermValuation}
    {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {j : TimeMetaId} {x : Constraint Sig}
    (hx : x ∈ ctx) (hjx : j ∈ x.timeMetas) (as : List Sig.GTermPattern)
    (hw : ∀ m (hm : m < as.length), ∃ k, ∃ hk : k < dt.length, k < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[k]'hk).label) :
    CaseExtends registry dt π next tv iv
      (next.case registry.theory (kuImplicitAdded next.slot j 0 as) ctx) := by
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

/-- The slot of an observation occurs in it. -/
theorem mem_timeMetas_observed (A : GActionPattern Sig) (j : TimeMetaId) :
    j ∈ (Constraint.observed A j).timeMetas := by
  simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

/-- **Eager splitting, extending the valuation**, on the traces the evidence covers: the case of
a context that holds on a valid trace meeting `NR` holds with the arguments' logged `KU` at the
new slots, when every head of `transparent` splits on those traces (`TransparentSplit`). -/
theorem kuImplicit_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
    have hex := Ctx.expand_holds henv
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
theorem checkKuImplicitReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
theorem not_isApp_of_elementPattern {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {u : Sig.FunSym}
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
theorem kuUnion_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (unions : List Sig.FunSym)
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
  have hex := Ctx.expand_holds henv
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
theorem checkKuUnionReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (unions : List Sig.FunSym)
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

/-! ## The chain step at a union: one element out -/

/-- A pattern has one part at least. -/
theorem unionPatternParts_ne_nil (u : Sig.FunSym) :
    ∀ q : Sig.GTermPattern, unionPatternParts u q ≠ [] := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ => simp [unionPatternParts]
  | fresh _ => simp [unionPatternParts]
  | const _ => simp [unionPatternParts]
  | func f args ih =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [unionPatternParts]
      · simp [unionPatternParts]
      · by_cases hf : f = u
        · subst hf
          simp only [unionPatternParts, ↓reduceIte, ne_eq, List.append_eq_nil_iff, not_and]
          exact fun h => absurd h (ih a (by simp))
        · simp [unionPatternParts, hf]
      · simp [unionPatternParts]

/-- A pattern with fewer than two parts is its own one part. -/
theorem unionPatternParts_of_length_lt (u : Sig.FunSym) {q : Sig.GTermPattern}
    (h : (unionPatternParts u q).length < 2) : unionPatternParts u q = [q] := by
  cases q with
  | metaVar _ => simp [unionPatternParts]
  | fresh _ => simp [unionPatternParts]
  | const _ => simp [unionPatternParts]
  | func f args =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [unionPatternParts]
      · simp [unionPatternParts]
      · by_cases hf : f = u
        · subst hf
          simp only [unionPatternParts, ↓reduceIte, List.length_append] at h
          have ha := List.length_pos_of_ne_nil (unionPatternParts_ne_nil f a)
          have hb := List.length_pos_of_ne_nil (unionPatternParts_ne_nil f b)
          omega
        · simp [unionPatternParts, hf]
      · simp [unionPatternParts]

/-- **An element of the whole is an element of a part**: under a carrier with the union `u`, an
element of the normal form of a pattern is an element of the normal form of one of its parts
(`unionPatternParts`), at every valuation; the converse of `mem_bag_of_unionPatternParts`. -/
theorem exists_part_of_mem_bag {T : GTheory Sig} {u : Sig.FunSym} (hc : T.UnionCarrier u)
    (tv : Sig.TermValuation) :
    ∀ (q : Sig.GTermPattern) (e : Sig.GTerm), e ∈ AC.bag u (T.normTerm (q.eval tv)) →
      ∃ p ∈ unionPatternParts u q, e ∈ AC.bag u (T.normTerm (p.eval tv)) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ => exact fun e he => ⟨_, by simp [unionPatternParts], he⟩
  | fresh _ => exact fun e he => ⟨_, by simp [unionPatternParts], he⟩
  | const _ => exact fun e he => ⟨_, by simp [unionPatternParts], he⟩
  | func f args ih =>
      intro e he
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · exact ⟨_, by simp [unionPatternParts], he⟩
      · exact ⟨_, by simp [unionPatternParts], he⟩
      · by_cases hf : f = u
        · subst hf
          rw [GTermPattern.eval_func] at he
          rcases (hc.mem_bag _ _ e).mp he with h | h
          · obtain ⟨p, hp, hep⟩ := ih a (by simp) e h
            refine ⟨p, ?_, hep⟩
            simp only [unionPatternParts, ↓reduceIte]
            exact List.mem_append_left _ hp
          · obtain ⟨p, hp, hep⟩ := ih b (by simp) e h
            refine ⟨p, ?_, hep⟩
            simp only [unionPatternParts, ↓reduceIte]
            exact List.mem_append_right _ hp
        · exact ⟨_, by simp [unionPatternParts, hf], he⟩
      · exact ⟨_, by simp [unionPatternParts], he⟩

/-- **The elements of a pattern's normal form, with their multiplicities, are those of its
parts'** (`unionPatternParts`), at every valuation. -/
theorem bag_perm_parts {T : GTheory Sig} {u : Sig.FunSym} (hc : T.UnionCarrier u)
    (tv : Sig.TermValuation) :
    ∀ q : Sig.GTermPattern, (AC.bag u (T.normTerm (q.eval tv))).Perm
      ((unionPatternParts u q).flatMap fun p => AC.bag u (T.normTerm (p.eval tv))) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ => simp [unionPatternParts]
  | fresh _ => simp [unionPatternParts]
  | const _ => simp [unionPatternParts]
  | func f args ih =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [unionPatternParts]
      · simp [unionPatternParts]
      · by_cases hf : f = u
        · subst hf
          simp only [unionPatternParts, ↓reduceIte, List.flatMap_append]
          rw [GTermPattern.eval_func]
          exact (hc.bag_perm _ _).trans ((ih a (by simp)).append (ih b (by simp)))
        · simp [unionPatternParts, hf]
      · simp [unionPatternParts]

/-- **The elements of the union of patterns, with their multiplicities, are theirs.** -/
theorem bag_perm_unionOfParts {T : GTheory Sig} {u : Sig.FunSym} (hc : T.UnionCarrier u)
    (tv : Sig.TermValuation) :
    ∀ ps : List Sig.GTermPattern, ps ≠ [] →
      (AC.bag u (T.normTerm ((unionOfParts u ps).eval tv))).Perm
        (ps.flatMap fun p => AC.bag u (T.normTerm (p.eval tv)))
  | [], h => absurd rfl h
  | [p], _ => by simp [unionOfParts]
  | p :: q :: ps, _ => by
      simp only [unionOfParts, List.flatMap_cons]
      rw [GTermPattern.eval_func]
      refine (hc.bag_perm _ _).trans (List.Perm.append_left _ ?_)
      simpa [List.flatMap_cons] using bag_perm_unionOfParts hc tv (q :: ps) (by simp)

/-- **A step of the union deconstruction that concludes an element takes it out of the chain's
start in one of the ways `takeOutUnifiers` lists.**  The step reads the union of its two
parts `val ⟨0⟩ ++ val ⟨1⟩`, which `w` is under the valuations that extend `tv` above `off`
(`hw`), and concludes the first part, an element (`hone`).  The element is an element of a part
`p` of `w` (`exists_part_of_mem_bag`): `p` is the element, where `p` is no union (and then `w` has
two parts at least, since an element is no union), or `p` is a union, which no pattern that
denotes an element is, and the element with the rest of `p` is `p` (`GTheory.UnionCarrier.takeOut`).
The second part is the rest of the start: the union cancels (`GTheory.UnionCarrier.cancel`).  The
unification holds of the step's valuation, with the rest of `p` as the value of `x₂`. -/
theorem takeOutUnifiers_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {u : Sig.FunSym}
    (hc : registry.theory.UnionCarrier u) {ctx : Ctx Sig} {w : Sig.GTermPattern} {off : Nat}
    {dt : GDetailedTrace Sig} {tv val : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt (freshVal off tv val) iv π)
    (hw : ∀ ρ : Sig.TermValuation, registry.theory.normTerm (w.eval (freshVal off tv ρ)) =
      registry.theory.normTerm (.func u [val ⟨0⟩, val ⟨1⟩]))
    (hone : ¬ Spine.IsApp u (registry.theory.normTerm (val ⟨0⟩))) :
    ∃ found ∈ takeOutUnifiers registry u ctx off w, ∃ ρ : Sig.TermValuation,
      (∀ x : TermMetaId, x ≠ ⟨2⟩ → ρ x = val x) ∧
        Unified.Holds registry.theory ρ (freshVal off tv ρ) found := by
  -- the premise `x₀ ++ x₁` is `w` under a valuation that agrees with the step's at `x₀`, `x₁`
  have hprem : ∀ ρ : Sig.TermValuation, ρ ⟨0⟩ = val ⟨0⟩ → ρ ⟨1⟩ = val ⟨1⟩ →
      registry.theory.normTerm ((GTermPattern.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).eval ρ) =
        registry.theory.normTerm (w.eval (freshVal off tv ρ)) := by
    intro ρ h0 h1
    rw [hw ρ]
    simp [GTermPattern.eval_func, h0, h1]
  -- the step's second part is a pattern `R` where the first part with `R` has the start's elements
  have hrest : ∀ (ρ : Sig.TermValuation) (R : Sig.GTermPattern),
      (AC.bag u (registry.theory.normTerm (val ⟨0⟩)) ++
          AC.bag u (registry.theory.normTerm (R.eval (freshVal off tv ρ)))).Perm
        (AC.bag u (registry.theory.normTerm (w.eval (freshVal off tv ρ)))) →
      registry.theory.normTerm (val ⟨1⟩) =
        registry.theory.normTerm (R.eval (freshVal off tv ρ)) := by
    intro ρ R hR
    refine hc.cancel ((hw ρ).symm.trans ?_)
    exact hc.eq_of_perm _ _ (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _) (hR.symm.trans (hc.bag_perm _ _).symm)
  -- the element the step concludes is an element of the union it reads, so of a part of `w`
  have heA : registry.theory.normTerm (val ⟨0⟩) ∈
      AC.bag u (registry.theory.normTerm (.func u [val ⟨0⟩, val ⟨1⟩])) := by
    refine (hc.mem_bag _ _ _).mpr (.inl ?_)
    rw [AC.bag_of_not_app u hone]
    exact List.mem_singleton_self _
  rw [← hw val] at heA
  obtain ⟨p, hp, hep⟩ := exists_part_of_mem_bag hc _ w _ heA
  by_cases hpu : Spine.IsApp u (registry.theory.normTerm (p.eval (freshVal off tv val)))
  · -- the part is a union: the step takes an element of it out
    have hel : elementPattern registry u ctx p = false := by
      cases h : elementPattern registry u ctx p
      · rfl
      · exact absurd hpu (not_isApp_of_elementPattern h henv)
    by_cases hg : p ≠ w ∧ (p.metas.all fun m => decide (m.val < off)) = true
    · -- `p = x₀ ++ x₂`, with the rest of the part as `x₂`, and `x₁` the rest of the start
      obtain ⟨P, hP⟩ : ∃ P, P = registry.theory.normTerm (p.eval (freshVal off tv val)) :=
        ⟨_, rfl⟩
      rw [← hP] at hpu hep
      obtain ⟨r, hr⟩ : ∃ r, r = AC.comb u ((AC.bag u P).erase
          (registry.theory.normTerm (val ⟨0⟩))) := ⟨_, rfl⟩
      obtain ⟨ρ, hρ⟩ : ∃ ρ : Sig.TermValuation, ρ = fun x => if x = ⟨2⟩ then r else val x :=
        ⟨_, rfl⟩
      have hρ0 : ρ ⟨0⟩ = val ⟨0⟩ := by rw [hρ]; rfl
      have hρ1 : ρ ⟨1⟩ = val ⟨1⟩ := by rw [hρ]; rfl
      have hρ2 : freshVal off tv ρ ⟨off + 2⟩ = r := by
        simp [freshVal, hρ]
      -- the part has its value under the new valuation
      have hpv : p.eval (freshVal off tv ρ) = p.eval (freshVal off tv val) := by
        refine GTermPattern.eval_congr p fun id hid => ?_
        have := of_decide_eq_true (List.all_eq_true.mp hg.2 id hid)
        rw [freshVal_lt this, freshVal_lt this]
      -- the element with the rest of the part is the part
      have htake : registry.theory.normTerm
          (.func u [registry.theory.normTerm (val ⟨0⟩), r]) = P := by
        rw [hr]
        exact hc.takeOut _ _ (by rw [hP]; exact registry.theory.normTerm_idempotent _) hpu hep
      have he : registry.theory.normTerm (registry.theory.normTerm (val ⟨0⟩)) =
          registry.theory.normTerm (val ⟨0⟩) := registry.theory.normTerm_idempotent _
      -- the rest of the part has the part's other elements
      have hbr : (AC.bag u (registry.theory.normTerm r)).Perm
          ((AC.bag u P).erase (registry.theory.normTerm (val ⟨0⟩))) := by
        have h1 := hc.bag_perm (registry.theory.normTerm (val ⟨0⟩)) r
        rw [htake, he, AC.bag_of_not_app u hone] at h1
        exact (List.Perm.cons_inv (h1.symm.trans (List.perm_cons_erase hep))
          : (AC.bag u (registry.theory.normTerm r)).Perm _)
      refine ⟨([(⟨1⟩, unionOfParts u (.metaVar ⟨off + 2⟩ :: (unionPatternParts u w).erase p))],
          [(.func u [.metaVar ⟨0⟩, .metaVar ⟨2⟩], p),
            (.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w)]), ?_, ρ, fun x hx => by simp [hρ, hx],
        fun x q hq => ?_, ?_⟩
      · refine List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ ?_⟩
        simp [hel, hg]
      · -- `x₁`: the rest of the part, and the start's other parts
        have hx : x = ⟨1⟩ ∧ q = unionOfParts u
            (.metaVar ⟨off + 2⟩ :: (unionPatternParts u w).erase p) := by
          unfold Bindings.lookup at hq
          by_cases h : (⟨1⟩ : TermMetaId) = x
          · simp only [List.find?_cons, h, decide_true, Option.map_some,
              Option.some.injEq] at hq
            exact ⟨h.symm, hq.symm⟩
          · simp [h] at hq
        obtain ⟨rfl, rfl⟩ := hx
        rw [hρ1]
        refine hrest ρ _ ?_
        refine (List.Perm.append_left _ (bag_perm_unionOfParts hc _ _ (by simp))).trans ?_
        refine List.Perm.trans ?_ (bag_perm_parts hc _ w).symm
        simp only [List.flatMap_cons, GTermPattern.eval_metaVar, hρ2]
        rw [AC.bag_of_not_app u hone]
        refine (List.Perm.append_left _ (hbr.append_right _)).trans ?_
        refine List.Perm.trans ?_ ((List.perm_cons_erase hp).flatMap_right _).symm
        rw [List.flatMap_cons, hpv, ← hP]
        exact ((List.perm_cons_erase hep).symm.append_right _)
      · intro e he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl
        · -- the element with the rest of the part is the part
          dsimp only
          rw [hpv, ← hP, ← htake]
          have hρ2' : ρ ⟨2⟩ = r := by rw [hρ]; simp
          simp only [GTermPattern.eval_func, List.map_cons, List.map_nil,
            GTermPattern.eval_metaVar, hρ0, hρ2']
          exact registry.theory.normFunc_congr u _ _ (by simp [he])
        · exact hprem _ hρ0 hρ1
    · -- `p` is `w`, or has a metavariable at or above `off`: the premise's equation alone
      refine ⟨([], [(.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w)]), ?_, val, fun _ _ => rfl,
        fun x q hq => by simp [Bindings.lookup] at hq, fun e he => ?_⟩
      · refine List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ ?_⟩
        simp only [hel, Bool.false_eq_true, ↓reduceIte]
        simp only [hg, ↓reduceIte, List.mem_singleton]
      · rw [List.mem_singleton] at he
        subst he
        exact hprem val rfl rfl
  · -- the part is no union: it is the element, and `w` has two parts at least
    rw [AC.bag_of_not_app u hpu, List.mem_singleton] at hep
    have h2 : 2 ≤ (unionPatternParts u w).length := by
      by_contra hlt
      have h1 := unionPatternParts_of_length_lt u (q := w) (by omega)
      rw [h1, List.mem_singleton] at hp
      subst hp
      rw [hw val] at hep
      exact hone (hep ▸ hc.isApp _ _)
    refine ⟨([(⟨0⟩, p), (⟨1⟩, unionOfParts u ((unionPatternParts u w).erase p))],
        [(.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w)]), ?_, val, fun _ _ => rfl,
      fun x q hq => ?_, fun e he => ?_⟩
    · refine List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ ?_⟩
      simp [h2]
    · unfold Bindings.lookup at hq
      by_cases h0 : (⟨0⟩ : TermMetaId) = x
      · -- `x₀`: the part, the element
        simp only [List.find?_cons, h0, decide_true, Option.map_some,
          Option.some.injEq] at hq
        subst h0 hq
        exact hep
      · by_cases h1 : (⟨1⟩ : TermMetaId) = x
        · -- `x₁`: the start's other parts
          simp only [List.find?_cons, h0, h1, decide_false, decide_true, Option.map_some,
            Option.some.injEq] at hq
          subst h1 hq
          refine hrest val _ ?_
          have hne : (unionPatternParts u w).erase p ≠ [] := by
            intro hnil
            have := List.length_erase_of_mem hp
            rw [hnil] at this
            simp at this
            omega
          refine (List.Perm.append_left _ (bag_perm_unionOfParts hc _ _ hne)).trans ?_
          refine List.Perm.trans ?_ (bag_perm_parts hc _ w).symm
          refine List.Perm.trans ?_ ((List.perm_cons_erase hp).flatMap_right _).symm
          rw [List.flatMap_cons, hep]
        · simp [h0, h1] at hq
    · rw [List.mem_singleton] at he
      subst he
      exact hprem val rfl rfl

/-- **One link of a chain over the traces the criteria keep, extending the valuation**: as
`chainStepAtBranches_extends`, on a valid trace meeting `NR`, where every union symbol of `unions`
has the evidence `UnionSplit`.  At the union deconstruction of such a symbol, the step concludes
an element (one element out), so it takes it out of the chain's start in one of the ways
`takeOutUnifiers` lists (`takeOutUnifiers_holds`); at any other deconstruction rule, the step's
case is the plain checker's (`unifyTerm_sound`).  Either way the case holds
(`chainLinkCase_extends`). -/
theorem chainStepAtBranchesR_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (unions : List Sig.FunSym) {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ u ∈ unions, UnionSplit registry NR u)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s t : TimeMetaId} {k l : Nat} {ns nt : Node Sig} {a b : Sig.GTermPattern}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) (hmem : Constraint.chain s k t l ∈ ctx)
    (hns : Constraint.node s ns ∈ ctx) (ha : ns.conclusionN? registry.theory k = some (.KD a))
    (hnt : Constraint.node t nt ∈ ctx) (hb : nt.premiseN? registry.theory l = some (.KD b)) :
    ∃ c' ∈ chainStepAtBranchesR registry unions next ctx s k t l a b,
      CaseExtends registry dt π next tv iv c' := by
  have htr : registry.DetailedTraces dt := hv.1
  have hpath : DeconPath dt π (iv s) k (iv t) l := henv _ hmem
  have hca := node_conclusion_eq registry htr (henv _ hns) ha
  have hpu := node_premise_eq registry htr (henv _ hnt) hb
  rw [evalT_KD] at hca hpu
  have hsl : s.val < next.slot := hnext.slot_lt hmem (by simp [Constraint.timeMetas])
  have htl : t.val < next.slot := hnext.slot_lt hmem (by simp [Constraint.timeMetas])
  -- the chain's start after the definitions has its value under every valuation that agrees
  -- with `tv` below the supply
  have hstart : ∀ tv' : Sig.TermValuation, (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) →
      registry.theory.normTerm
          ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
            a).eval tv') = registry.theory.normTerm (a.eval tv) := by
    intro tv' htv
    have henv' : ∀ x ∈ ctx, x.holds registry dt tv' iv π := fun x hx =>
      (Constraint.holds_congr registry dt iv x
        (fun id hid => htv id (hnext.term_lt hx hid))).mpr (henv x hx)
    have hca' := node_conclusion_eq registry htr (henv' _ hns) ha
    rw [evalT_KD, hca] at hca'
    rw [resolveN_sound registry.theory tv' (ctxDefs_sound registry henv')]
    exact (GFact.KD.inj (Option.some.inj hca')).symm
  generalize hi : iv s = i at hpath hca
  generalize hj : iv t = j at hpath hpu
  cases hpath with
  | here hlt hπ' hc hp =>
      -- the chain ends: the two `KD` terms have one value
      rw [hca] at hc
      cases hc
      obtain ⟨eqs, heqs, hext⟩ := chainEnd_extends registry hnext henv hi hj hlt hπ' hca hpu hp
      exact ⟨_, by simp only [chainStepAtBranchesR, heqs, List.mem_append, List.mem_singleton,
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
      obtain ⟨_, hsteps⟩ := id htr
      obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hd
      -- every case of the step's rule is a case of the link
      have hmemR : ∀ c, c ∈ chainLinkCasesR registry unions next ctx s k t l
          (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a)
          (dt[d]'hd).lawfulRule → c ∈ chainStepAtBranchesR registry unions next ctx s k t l a b :=
        fun c hc => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, htrans.rule_mem, hc⟩)
      -- the start after the definitions has the value of the step's premise
      have hw : ∀ ρ : Sig.TermValuation,
          registry.theory.normTerm (carrier.eval (dt[d]'hd).valuation) =
            registry.theory.normTerm
              ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
                a).eval (freshVal next.term tv ρ)) := fun ρ => by
        rw [hstart _ (fun m hm => freshVal_lt hm), hpv]
      have hno : registry.theory.clashTerm carrier
          (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a) =
            false := by
        by_contra hcl
        simp only [Bool.not_eq_false] at hcl
        exact registry.theory.clashTerm_sound hcl _ _ (hw (dt[d]'hd).valuation)
      cases hU : unionDeconstructionOf? unions (dt[d]'hd).lawfulRule with
      | none =>
          -- the plain checker's case: the unification of the premise with the start
          obtain ⟨found, hfound, hholds⟩ := unifyTerm_sound registry.theory
            (sortedParams (dt[d]'hd).lawfulRule) (dt[d]'hd).valuation
            (freshVal next.term tv (dt[d]'hd).valuation)
            carrier _ ([], []) (Unified.holds_nil _ _ _) (hw (dt[d]'hd).valuation)
          refine ⟨_, hmemR _ ?_, chainLinkCase_extends registry htr hπ hnext henv hsl htl hi hj hd
            hlt hπ' hca hp rest _ (fun _ _ => rfl) hholds⟩
          simp only [chainLinkCasesR, hU, hdec, ↓reduceIte]
          refine List.mem_filterMap.mpr ⟨(.KD carrier, kd),
            List.mk_mem_zipIdx_iff_getElem?.mpr hPkd, ?_⟩
          simp only [hno, hfound, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      | some u =>
          -- the union deconstruction at a union symbol of the evidence: one element out
          obtain ⟨hu, hrule⟩ := unionDeconstructionOf?_some hU
          obtain ⟨hcar, -, hone⟩ := hev u hu
          -- its premise is `x₀ ++ x₁`, at position `0`
          have hkd : kd = 0 ∧ carrier = .func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩] := by
            rw [hrule] at hPkd
            simp only [AttackerRules.kdUnionRule] at hPkd
            match kd, hPkd with
            | 0, h => exact ⟨rfl, (GFact.KD.inj (Option.some.inj h)).symm⟩
            | _ + 1, h => simp at h
          obtain ⟨rfl, rfl⟩ := hkd
          -- the step concludes an element
          have hel : ¬ Spine.IsApp u (registry.theory.normTerm ((dt[d]'hd).valuation ⟨0⟩)) := by
            have := hone dt hv hn (dt[d]'hd) (List.getElem_mem hd) hrule
            rwa [htheory] at this
          have henvX : ∀ c ∈ ctx.expand, c.holds registry dt
              (freshVal next.term tv (dt[d]'hd).valuation) iv π :=
            Ctx.expand_holds fun x hx =>
              (Constraint.holds_congr registry dt iv x
                (fun id hid => freshVal_lt (hnext.term_lt hx hid))).mpr (henv x hx)
          obtain ⟨found, hfm, ρ, hρ, hholds⟩ := takeOutUnifiers_holds hcar henvX
            (fun ρ => by rw [← hw ρ]; simp [GTermPattern.eval_func]) hel
          refine ⟨_, hmemR _ ?_, chainLinkCase_extends registry htr hπ hnext henv hsl htl hi hj
            hd hlt hπ' hca hp rest ρ (fun x hx => hρ x ?_) hholds⟩
          · simp only [chainLinkCasesR, hU, hno, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_map_of_mem hfm
          · rw [hrule] at hx
            simp only [AttackerRules.kdUnionRule, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> decide

/-- **The chain step over non-redundant traces, extending the valuation, with its supply**: one of
its cases (`chainStepAtBranchesR_extends`), on a valid trace meeting `NR`, where every union symbol
of `unions` has the evidence `UnionSplit`. -/
theorem checkChainStepR_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (unions : List Sig.FunSym) {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ u ∈ unions, UnionSplit registry NR u)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat} {cases : List (Supply × Ctx Sig)}
    (hred : checkChainStepR registry unions next ctx s k t l = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkChainStepR] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [List.contains_iff_mem] at hg
  split at hred
  · rename_i a b ha hb
    simp only [Option.some.injEq] at hred
    subst hred
    obtain ⟨ns, hns, ha'⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨nt, hnt, hb'⟩ := Option.bind_eq_some_iff.mp hb
    exact chainStepAtBranchesR_extends registry unions hev hv hn hπ hnext henv hg
      (mem_nodesAt (List.mem_of_mem_head? hns)) ha' (mem_nodesAt (List.mem_of_mem_head? hnt)) hb'
  · simp at hred

/-! ## Eager splitting of a product or an inverse -/

/-- **Eager splitting of a product or an inverse, extending the valuation**, on the traces the
evidence covers: the case of a context that holds on a valid trace meeting `NR` holds with the
logged `KU` of the atoms of the product that survive in every instance (`splitPatternAtoms`) at the
new slots, when every group of `groups` splits on those traces (`ProductSplitSound`). -/
theorem kuGroup_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (groups : List (SymbolGroup Sig.toGTermSignature))
    {NR : GDetailedTrace Sig → Prop} (hev : ∀ G ∈ groups, ProductSplitSound registry NR G)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    {next : Supply} {ctx : Ctx Sig} {t : Sig.GTermPattern} {j : TimeMetaId}
    {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkKuGroupReduction registry groups next ctx t j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkKuGroupReduction at hred
  split at hred
  · cases hred
  split at hred
  · cases hred
  rename_i G hG
  split at hred
  case isFalse => cases hred
  case isTrue hobs =>
  have hGm := List.mem_of_find?_eq_some hG
  obtain ⟨hlaw, ⟨i, hi⟩, hsplit⟩ := hev G hGm
  have hex := Ctx.expand_holds henv
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hobs
  have hobs' : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label := by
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
  have hfirst := KUBefore.iff_index.mp (hsplit dt hv hn) (iv j) hj
  obtain ⟨x, hx, hjx⟩ := hslot
  generalize hA : splitPatternAtoms registry G ctx t = atoms at hred
  cases atoms with
  | nil => cases hred
  | cons a as =>
  simp only [Option.some.injEq] at hred
  subst hred
  refine ⟨_, List.mem_singleton_self _, kuImplicitAdded_extends hnext henv hx hjx _ fun m hm =>
    ?_⟩
  have hmem : (a :: as)[m] ∈ splitPatternAtoms registry G ctx t := by
    rw [hA]; exact List.getElem_mem hm
  obtain ⟨k, hk, hkj, hl⟩ := hfirst _ ⟨_, hlab, splitPatternAtoms_sound registry henv hlaw hi
    hmem⟩
  exact ⟨k, hk, hkj, hl⟩

/-- **Eager splitting of a product or an inverse is sound on the traces the evidence covers**: a
realized context has a realized case (`kuGroup_extends`). -/
theorem checkKuGroupReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (groups : List (SymbolGroup Sig.toGTermSignature))
    {NR : GDetailedTrace Sig → Prop} (hev : ∀ G ∈ groups, ProductSplitSound registry NR G)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt)
    {next : Supply} (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId)
    (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkKuGroupReduction registry groups next ctx t j = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  let ⟨_, _, _, hπ, henv⟩ := hreal
  realized_of_caseExtends hπ (kuGroup_extends registry groups hev hv hn hnext hred henv)

/-! ## The merges of repeated knowledge -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- An equality of slots holds when the slots are valued alike, in either orientation. -/
theorem Constraint.eqIdx_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {i j : TimeMetaId} (h : iv i = iv j) :
    (Constraint.eqIdx i j : Constraint Sig).holds registry dt tv iv π := by
  unfold Constraint.eqIdx
  split <;> simp [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, h]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The merge of two logged `KU`, extending the valuation**, on the traces the evidence covers
(`KUUnique`), for two loggings the context records under the reduction's pattern or under
patterns that are it after the context's definitions: the two slots are one time point under the
context's valuations. -/
theorem kuUnique_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry] {enabled : Bool}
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
  have hex := Ctx.expand_holds henv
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
    · exact ⟨logsKUAfter_sound hex (resolveNorm_ctxDefs_sound hex) hi,
        logsKUAfter_sound hex (resolveNorm_ctxDefs_sound hex) hj⟩
  obtain ⟨⟨hi', hli⟩, hj', hlj⟩ := hboth
  have heq := hev hen dt hv hn _ _ hi' hj' _ hli hlj
  exact ⟨_, List.mem_singleton_self _, .cons hnext henv (Constraint.eqIdx_holds heq)⟩

/-- **The merge of two logged `KU` is sound on the traces the evidence covers**: a realized
context has a realized case (`kuUnique_extends`). -/
theorem checkKuUniqueReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {enabled : Bool}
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
covers (`KDUnique`), for two conclusions of nodes of the context, whatever their rules, under the
reduction's pattern or under patterns that are it after the context's definitions: the two steps
are one under the context's valuations.  `KDUnique` is about every two steps of the trace, so it
needs nothing about the rules that conclude `KD`. -/
theorem kdUnique_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry] {enabled : Bool}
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
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hen, -⟩, hrec⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  -- the reduction reads the context's expansion
  have hex := Ctx.expand_holds henv
  -- both steps conclude `KD` of the value of `t`
  have hboth : (∃ hi : iv i < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion) ∧
      ∃ hj : iv j < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).conclusion := by
    rcases hrec with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hci := Ctx.hasConclusion_mem hv.1 henv hi
      have hcj := Ctx.hasConclusion_mem hv.1 henv hj
      simp only [evalT_KD] at hci hcj
      exact ⟨hci, hcj⟩
    · exact ⟨concludesKDAfter_sound hv.1 henv (resolveNorm_ctxDefs_sound hex) hi,
        concludesKDAfter_sound hv.1 henv (resolveNorm_ctxDefs_sound hex) hj⟩
  obtain ⟨⟨hi', hki⟩, hj', hkj⟩ := hboth
  have heq := hev hen dt hv hn _ _ hi' hj' _ hki hkj
  exact ⟨_, List.mem_singleton_self _, .cons hnext henv (Constraint.eqIdx_holds heq)⟩

/-- **The merge of two conclusions `KD` is sound on the traces the evidence covers**: a realized
context has a realized case (`kdUnique_extends`). -/
theorem checkKdUniqueReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {enabled : Bool}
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

theorem coerceAtSlot_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {j : TimeMetaId} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation} (hj : iv j < dt.length)
    (htheory : (dt[iv j]'hj).theory = registry.theory)
    (hlj : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (h : (dt[iv j]'hj).lawfulRule = AttackerRules.coerce Sig ∨ (∃ p ∈ heads, ∃ args : List Sig.GTerm,
      args.length = p.2 ∧ registry.theory.normTerm (t.eval tv) = .func p.1 args) ∨
      ∃ f args, registry.theory.normTerm (t.eval tv) = .func f args ∧
        registry.theory.argwise f = false) :
    ∀ c ∈ coerceAtSlot registry heads t j, c.holds registry dt tv iv π := by
  intro c hc
  unfold coerceAtSlot at hc
  split at hc
  · rename_i hnt
    rw [List.mem_singleton] at hc
    subst hc
    rcases h with h | ⟨p, hp, args, hlen, heq⟩ | ⟨g, args, heq, hg⟩
    · -- the step is a `coerce`, whose one action is the `KU` of its parameter
      refine ⟨hj, h, fun x hx => ?_⟩
      rw [Node.ofSubst_σ (lr := AttackerRules.coerce Sig) hx]
      have hx' : x = GTermPattern.x_id := by
        simpa [Node.ofSubst, AttackerRules.coerce] using hx
      subst hx'
      obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hlj
      rw [h] at hap
      simp only [AttackerRules.coerce, List.mem_singleton] at hap
      subst hap
      rw [htheory] at hev
      simpa [GActionPattern.evalT, GTheory.normAction_eq, GAction.eval,
        GAction.mapTerms, GTermPattern.x] using hev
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
    · -- the term is an application of a symbol at which the carrier is argument-wise, so its
      -- value is an application of that symbol
      exfalso
      cases t with
      | func f ps =>
          simp only [nonTransparentHead, Bool.and_eq_true] at hnt
          rw [GTermPattern.eval_func, registry.theory.argwise_sound f hnt.1, GTerm.func.injEq] at heq
          rw [← heq.1, hnt.1] at hg
          cases hg
      | metaVar _ => simp [nonTransparentHead] at hnt
      | fresh _ | const _ => simp [nonTransparentHead] at hnt
  · simp at hc

section Ordering

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {heads : List (Sig.FunSym × Nat)}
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
  exact ⟨hlt, coerceAtSlot_holds hj (registry.step_theory hv.1 hj) hlj hco⟩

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

/-- The branch for a `KD` in the state at `#i`: it was concluded before, hence the step at `#j`
is a `coerce` when `t` is no transparent application. -/
theorem kdBeforeKu_inState (hord : KDBeforeKU registry NR heads) (hv : registry.ValidTrace dt)
    (hn : NR dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hku : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label)
    (hkd : ∃ s, GSteps registry initialState (dt.take (iv i)) s ∧
      GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ s) :
    ∀ c ∈ coerceAtSlot registry heads t j ++ ctx, c.holds registry dt tv iv π := by
  obtain ⟨hj, hlj⟩ := hku
  obtain ⟨s, hs, hks⟩ := hkd
  obtain ⟨m, hm, -, hcm, -, -⟩ := fact_origin hs hks
  obtain ⟨-, hcoe⟩ := kdBeforeKu_key hord hv hn hj hlj _ hm hcm
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hcoe c hc
  · exact henv c hc

end Ordering

/-- **The ordering of a deconstruction before a construction, extending the valuation**, on the
traces the evidence covers (`KDBeforeKU`), for a `KU` the context logs and a `KD` a node of it
has, as a conclusion whatever its rule or in the state, under the reduction's pattern or under
patterns that are it after the context's definitions: its case holds under the context's
valuations (`kdBeforeKu_concluded`, `kdBeforeKu_inState`).  `KDBeforeKU` is about every two steps
of the trace, so it needs nothing about the rules that conclude `KD`. -/
theorem kdBeforeKu_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {enabled : Bool}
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
  have hex := Ctx.expand_holds henv
  -- a case that holds under the context's valuations, with every constraint of the context
  have hcase : ∀ new : Ctx Sig, (∀ c ∈ new ++ ctx, c.holds registry dt tv iv π) →
      ∃ c ∈ [next.case registry.theory new ctx], CaseExtends registry dt π next tv iv c :=
    fun new h =>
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
        (concludesKDAfter_sound hv.1 henv (resolveNorm_ctxDefs_sound hex) hkd))
    · split at h
      · rename_i hkd
        simp only [Option.some.injEq] at h
        subst h
        exact hcase _ (kdBeforeKu_inState hord hv hn henv hku'
          (holdsKDAfter_sound hv.1 henv (resolveNorm_ctxDefs_sound hex)
            ((Bool.and_eq_true _ _).mp hkd).2))
      · simp at h
  split at hred
  · -- the `KU` as recorded
    rename_i hobs
    have ho := hex _ (List.contains_iff_mem.mp hobs)
    simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      evalT_actKU] at ho
    split at hred
    · -- a conclusion `KD t` of a node at `#i`
      rename_i hci
      simp only [Option.some.injEq] at hred
      subst hred
      have hc := Ctx.hasConclusion_mem hv.1 henv hci
      simp only [evalT_KD] at hc
      exact hcase _ (kdBeforeKu_concluded hord hv hn henv ho hc)
    · split at hred
      · -- `KD t` in the state at `#i`, for a term of a `coerce`
        rename_i hfi
        simp only [Option.some.injEq] at hred
        subst hred
        have hf := Ctx.hasPremise_inState hv.1 henv ((Bool.and_eq_true _ _).mp hfi).2
        simp only [evalT_KD] at hf
        exact hcase _ (kdBeforeKu_inState hord hv hn henv ho hf)
      · exact hafter _ hred
  · exact hafter _ hred

/-- **The ordering of a deconstruction before a construction is sound on the traces the evidence
covers**: a realized context has a realized case (`kdBeforeKu_extends`). -/
theorem checkKdBeforeKuReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {enabled : Bool}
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
theorem constructionNormalAt?_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
theorem constructionNormal_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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

/-! ## A construction node inserted with its normal-form condition -/

/-- **The first node the context records at `s` gives `constructionNormalAt?` its condition**,
where it is of the construction rule of a symbol of the lists with arguments normal under normal
values: every constraint before it is no node at `s`. -/
theorem constructionNormalAt?_of_firstNodeAt? (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    {syms symsAC : List Sig.FunSym} {ctx : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : firstNodeAt? ctx s = some n) {g : Sig.FunSym}
    (hg : constructionSymbol? (syms ++ symsAC) n.rule.rule = some g)
    (hall : (constructionArgPats n g).all (evalNormal registry.theory) = true) :
    constructionNormalAt? registry syms symsAC ctx s =
      some (constructionCondition syms g (constructionArgPats n g)) := by
  unfold firstNodeAt? at h
  unfold constructionNormalAt?
  induction ctx with
  | nil => simp at h
  | cons c cs ih =>
      rw [List.findSome?_cons] at h ⊢
      cases c with
      | node t m =>
          by_cases hts : t = s
          · simp only [hts, ite_true, Option.some.injEq] at h
            subst h
            simp only [hts, ite_true, hg, hall]
          · simp only [hts, ite_false] at h ⊢
            exact ih h
      | _ => exact ih h

/-- **What `insertedCondition?` finds** is the condition `constructionNormalAt?` finds at the
slot, for the symbols `syms` alone: `irreducible (g(args))` at a symbol `g` that heads a normal-form
pattern of one of the carrier's tables, and not in the context. -/
theorem insertedCondition?_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {syms : List Sig.FunSym}
    {ctx : Ctx Sig} {s : TimeMetaId} {d : Constraint Sig}
    (h : insertedCondition? registry syms ctx s = some d) :
    constructionNormalAt? registry syms [] ctx s = some d ∧
      ∃ g args, d = .irreducible (.func g args) ∧ registry.theory.tableNormalHeadB g = true ∧
        d ∉ ctx := by
  unfold insertedCondition? at h
  split at h
  · rename_i n hn
    split at h
    · rename_i g hg
      split at h
      · rename_i hb
        split at h
        · cases h
        · rename_i hnin
          cases h
          simp only [Bool.and_eq_true] at hb
          have hg' : constructionSymbol? (syms ++ []) n.rule.rule = some g := by
            rw [List.append_nil]; exact hg
          have hgs := (constructionSymbol?_eq_some hg).1
          refine ⟨?_, g, _, rfl, hb.1, fun hm => hnin (List.contains_iff_mem.mpr hm)⟩
          rw [constructionNormalAt?_of_firstNodeAt? registry hn hg' hb.2]
          simp [constructionCondition, hgs]
      · cases h
    · cases h
  · cases h

/-- **Over a carrier without a table of variants no inserted node gets a condition**: no symbol
heads a normal-form pattern of a table. -/
theorem insertedCondition?_of_variants_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hv : registry.theory.variants = []) (syms : List Sig.FunSym) (ctx : Ctx Sig)
    (s : TimeMetaId) : insertedCondition? registry syms ctx s = none := by
  unfold insertedCondition?
  split
  · split
    · simp [GTheory.tableNormalHeadB, hv]
    · rfl
  · rfl

/-- **Over a carrier without a table of variants a case keeps its context**
(`insertedCondition?_of_variants_nil`). -/
theorem withConstructionNormal_of_variants_nil {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hv : registry.theory.variants = []) (syms : List Sig.FunSym) (s : TimeMetaId) :
    withConstructionNormal registry syms s = id := by
  funext c
  unfold withConstructionNormal
  rw [insertedCondition?_of_variants_nil hv]
  rfl

/-- **The case with the normal-form condition of the node inserted at `s` stays in the extending
form**, on the traces the evidence covers (`ConstructionIrreducible` for each symbol of `syms`):
the condition holds under the case's valuations (`constructionNormalAt?_holds`), and the supply,
raised above it, still bounds the case. -/
theorem withConstructionNormal_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {syms : List Sig.FunSym} {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ g ∈ syms, ConstructionIrreducible registry NR g)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    {tv : Sig.TermValuation} {iv : TimeValuation} {s : TimeMetaId} {c : Supply × Ctx Sig}
    (h : CaseExtends registry dt π next tv iv c) :
    CaseExtends registry dt π next tv iv (withConstructionNormal registry syms s c) := by
  unfold withConstructionNormal
  cases hd : insertedCondition? registry syms c.2 s with
  | none => exact h
  | some d =>
      have hcn := (insertedCondition?_spec hd).1
      obtain ⟨h1, h2, hb, tv', iv', htv, hiv, hall⟩ := h
      refine ⟨Nat.le_trans h1 (c.1.le_over [d]).1, Nat.le_trans h2 (c.1.le_over [d]).2,
        hb.case registry.theory [d], tv', iv', htv, hiv, Supply.case_holds ?_ hall⟩
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact constructionNormalAt?_holds registry hev (fun _ h => by simp at h) hv hn hall hcn

/-- **A reduction that inserts a node, over the traces the criteria keep, has a case in the
extending form** where its plain cases have one: the case with the normal-form condition of the
node it inserts (`withConstructionNormal_extends`). -/
theorem map_withConstructionNormal_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {syms : List Sig.FunSym} {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ g ∈ syms, ConstructionIrreducible registry NR g)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : NR dt) {next : Supply}
    {tv : Sig.TermValuation} {iv : TimeValuation} {s : TimeMetaId}
    {cs : List (Supply × Ctx Sig)} (h : ∃ c ∈ cs, CaseExtends registry dt π next tv iv c) :
    ∃ c ∈ cs.map (withConstructionNormal registry syms s),
      CaseExtends registry dt π next tv iv c :=
  let ⟨_, hc, hext⟩ := h
  ⟨_, List.mem_map_of_mem hc, withConstructionNormal_extends registry hev hv hn hext⟩

/-! ## A reduction that needs no non-redundant traces is checked as over every trace -/

section Plain

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  (D : CriteriaData Sig)

/-- **A reduction that needs no non-redundant traces is checked as over every trace**. -/
theorem checkReductionFromR_eq {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r.needsNonRedundant = false) :
    checkReductionFromR registry D next ctx r =
      checkReductionFrom registry next ctx r := by
  cases r <;> first | rfl | simp [Reduction.needsNonRedundant] at h

/-- **The rules read no graph source**: a reduction is checked with the data and
graph sources as with the data, by `checkReductionFromR`. -/
theorem checkReductionFromR_withGraphSources {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    (S : List (GraphSource Sig)) :
    checkReductionFromR registry (D.withGraphSources S) next ctx r =
      checkReductionFromR registry D next ctx r := by
  cases r <;> rfl

end Plain

/-- **A reduction checked on a context by itself is the reduction checked from the context's
ceilings**, the cases without their supplies (`checkReduction_eq_some`, over non-redundant
traces). -/
theorem checkReductionR_eq_some {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {r : Reduction Sig} {ctxs : List (Ctx Sig)}
    (h : checkReductionR registry D ctx r = some ctxs) :
    ∃ cases, checkReductionFromR registry D (Supply.ofCtx ctx) ctx r = some cases ∧
      caseCtxs cases = ctxs :=
  Option.map_eq_some_iff.mp h

/-! ## Soundness over non-redundant traces -/

section Sound

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]

/-- **A reduction that needs non-redundant traces has a case in the extending form**, on a valid
trace the criteria keep, by the criteria's evidence for it. -/
theorem checkReductionFromR_caseExtends_of_needs {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) (hπ : Providers dt π) {next : Supply}
    {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hk : r.needsNonRedundant = true)
    (hred : checkReductionFromR registry R.checkerData next ctx r = some cases)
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
          cases hku : checkKuUnionReduction registry (ReductionEvidence.unions (R := R)) next ctx
              t j with
          | some cs =>
              have hred' : (some cs : Option (List (Supply × Ctx Sig))) = some cases := by
                simpa [checkReductionFromR, RedundancyCriteria.checkerData, hki, hku] using hred
              exact kuUnion_extends registry (ReductionEvidence.unions (R := R))
                ReductionEvidenceSound.unions_sound hv hn hnext (hku.trans hred') henv
          | none =>
              have hred' : checkKuGroupReduction registry (ReductionEvidence.splitGroups (R := R))
                  next ctx t j = some cases := by
                simpa [checkReductionFromR, RedundancyCriteria.checkerData, hki, hku] using hred
              exact kuGroup_extends registry (ReductionEvidence.splitGroups (R := R))
                ReductionEvidenceSound.splitGroups_sound hv hn hnext hred' henv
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
  | chainStep s k t l =>
      exact checkChainStepR_extends registry (ReductionEvidence.unions (R := R))
        ReductionEvidenceSound.unions_sound hv hn hπ hnext hred henv
  | solveAction s A =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hred
      exact map_withConstructionNormal_extends registry
        ReductionEvidenceSound.constructionNormal_sound hv hn
        (checkReductionFrom_caseExtendsOn registry hv.1 hv.2 hn hπ hnext hcs henv)
  | solvePremise t l =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hred
      exact map_withConstructionNormal_extends registry
        ReductionEvidenceSound.constructionNormal_sound hv hn
        (checkReductionFrom_caseExtendsOn registry hv.1 hv.2 hn hπ hnext hcs henv)
  | _ => simp [Reduction.needsNonRedundant] at hk

/-- **A reduction over non-redundant traces has a case in the extending form**: on a valid trace
the criteria keep, from valuations under which the context holds with a provider assignment of
the trace, where the context's supply bounds it, one of its cases has a supply that is at least
the context's and bounds the case, and holds under valuations that agree with them below the
context's supply (`CaseExtends`).  The sources are certified over the traces the criteria keep,
in the extending form too (`checkReductionFrom_caseExtendsOn`). -/
theorem checkReductionFromR_caseExtends
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromR registry R.checkerData next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  by_cases hk : r.needsNonRedundant = true
  · exact checkReductionFromR_caseExtends_of_needs registry R hv hn hπ hnext hk hred henv
  · rw [checkReductionFromR_eq registry R.checkerData (by simpa using hk)] at hred
    exact checkReductionFrom_caseExtendsOn registry hv.1 hv.2 hn hπ hnext hred
      henv

/-- **A reduction over non-redundant traces, from a supply, keeps a context realized** on a valid
trace the criteria keep: a realized context that its supply bounds has a realized case that its
supply bounds.  A reduction that needs non-redundant traces has a case in the extending form, by
`hn` with the criteria's evidence for it (`checkReductionFromR_caseExtends_of_needs`). -/
theorem checkReductionFromR_sound {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromR registry R.checkerData next ctx r = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  by_cases hk : r.needsNonRedundant = true
  · obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
    obtain ⟨c, hmem, h⟩ :=
      checkReductionFromR_caseExtends_of_needs registry R hv hn hπ hnext hk hred henv
    exact ⟨c, hmem, h.bounds_realized hπ⟩
  · rw [checkReductionFromR_eq registry R.checkerData (by simpa using hk)] at hred
    exact checkReductionFrom_soundOn registry hv.1 hv.2 hn hnext hred hreal

/-- A reduction over non-redundant traces keeps a context realized on a valid non-redundant trace
realized: some case is (`checkReductionFromR_sound`, from the context's ceilings). -/
theorem checkReductionR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig)
    (ctxs : List (Ctx Sig)) (hred : checkReductionR registry R.checkerData ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) : ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  let ⟨_, hred, hctxs⟩ := checkReductionR_eq_some hred
  realized_caseCtxs hctxs
    ((checkReductionFromR_sound registry R hv hn
      (Supply.ofCtx_bounds ctx) hred hreal).imp fun _ h => ⟨h.1, h.2.2⟩)

/-! ## The plan checker's reduction, with graph sources first -/

/-- **A plan's reduction over non-redundant traces has a case in the extending form**, with the
criteria's data and the graph sources `S`: the cases `solveAction` and
`solvePremise` take from a graph source are covered by its certificate
(`graphActionCases?_extends`, `graphPremiseCases?_extends`), the others are
`checkReductionFromR`'s, which reads no graph source (`checkReductionFromR_withGraphSources`,
`checkReductionFromR_caseExtends`).  The graph sources are certified over the traces `NR` keeps,
and the trace is one `NR` keeps (`hnr`) as well as one the criteria keep (`hn`). -/
theorem checkReductionFromG_caseExtendsOn
    (S : List (GraphSource Sig)) {NR : GDetailedTrace Sig → Prop}
    (hsources : ∀ g ∈ S, g.ExtendsOn registry NR)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry (R.checkerData.withGraphSources S)
      next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  -- the rules' cases, as without graph sources
  have hrest : ∀ r', checkReductionFromR registry
      (R.checkerData.withGraphSources S) next ctx r' = some cases →
      ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := fun r' h => by
    rw [checkReductionFromR_withGraphSources] at h
    exact checkReductionFromR_caseExtends registry R hv hn hπ hnext h henv
  by_cases hs : ∃ s A, r = .solveAction s A
  · obtain ⟨s, A, rfl⟩ := hs
    cases hg : graphActionCases? registry S next ctx s A with
    | some cs =>
        -- a graph source's cases
        have hcs : cs = cases := by
          simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred
        subst hcs
        exact graphActionCases?_extends hsources hv hnr hπ hnext hg henv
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
        exact graphPremiseCases?_extends hsources hv hnr hπ hnext hg henv
    | none =>
        exact hrest (.solvePremise t l)
          (by simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred)
  rw [checkReductionFromG_of_ne (fun s A h => hs ⟨s, A, h⟩) (fun t l h => hp ⟨t, l, h⟩)] at hred
  exact hrest r hred

/-- **A plan's reduction over non-redundant traces, from a supply, keeps a context realized**,
with the criteria's data and the graph sources `S`: a realized context that
its supply bounds has a realized case that its supply bounds.  The cases a graph source gives, by
its certificate (`graphActionCases?_extends`, `graphPremiseCases?_extends`); the others, as
`checkReductionFromR_sound` has them.  The graph sources are certified over the traces `NR`
keeps, which keeps the trace (`hnr`). -/
theorem checkReductionFromG_soundOn (S : List (GraphSource Sig)) {NR : GDetailedTrace Sig → Prop}
    (hsources : ∀ g ∈ S, g.ExtendsOn registry NR) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) (hnr : NR dt) {next : Supply}
    {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry (R.checkerData.withGraphSources S)
      next ctx r = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := by
  have hrest : ∀ r', checkReductionFromR registry
      (R.checkerData.withGraphSources S) next ctx r' = some cases →
      ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 := fun r' h => by
    rw [checkReductionFromR_withGraphSources] at h
    exact checkReductionFromR_sound registry R hv hn hnext h hreal
  by_cases hs : ∃ s A, r = .solveAction s A
  · obtain ⟨s, A, rfl⟩ := hs
    cases hg : graphActionCases? registry S next ctx s A with
    | some cs =>
        have hcs : cs = cases := by
          simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred
        subst hcs
        obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
        obtain ⟨c, hmem, h⟩ := graphActionCases?_extends hsources hv hnr hπ hnext hg henv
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
        obtain ⟨c, hmem, h⟩ := graphPremiseCases?_extends hsources hv hnr hπ hnext hg henv
        exact ⟨c, hmem, h.bounds_realized hπ⟩
    | none =>
        exact hrest (.solvePremise t l)
          (by simpa [checkReductionFromG, CriteriaData.withGraphSources, hg] using hred)
  rw [checkReductionFromG_of_ne (fun s A h => hs ⟨s, A, h⟩) (fun t l h => hp ⟨t, l, h⟩)] at hred
  exact hrest r hred

/-- **A plan's reduction over non-redundant traces has a case in the extending form**, with the
criteria's data and the graph sources `S` certified over the traces the criteria keep:
`checkReductionFromG_caseExtendsOn` at those traces. -/
theorem checkReductionFromG_caseExtends
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry (R.checkerData.withGraphSources S)
      next ctx r = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c :=
  checkReductionFromG_caseExtendsOn registry R S hsources hv hn hn hπ hnext hred henv

/-- **A plan's reduction over non-redundant traces, from a supply, keeps a context realized**, with
the criteria's data and the graph sources `S` certified over the traces the criteria keep:
`checkReductionFromG_soundOn` at those traces. -/
theorem checkReductionFromG_sound (S : List (GraphSource Sig))
    (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry (R.checkerData.withGraphSources S)
      next ctx r = some cases)
    (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds c.2 ∧ CtxRealized registry dt c.2 :=
  checkReductionFromG_soundOn registry R S hsources hv hn hn hnext hred hreal

end Sound

end Tamalean.Metatheory.Refutation.Checker
