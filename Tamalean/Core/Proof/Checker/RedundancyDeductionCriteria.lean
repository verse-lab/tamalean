module

public import Tamalean.Core.Proof.Checker.RedundancyDeductionSimulation
public import Tamalean.Core.Proof.Checker.RedundancyCommutativeSound

/-!
# Normal deduction among a model's criteria

Normal deduction at a theory's symbols (`normalDeduction`, `RedundancyDeduction.lean`) as a
redundancy criterion of a model, for a registry with its requirements
(`NormalDeduction.Requirements`, which a theory supplies):

* **the criterion's place** (`NormalDeduction.step`): right after normal construction, which its
  elimination keeps (`NormalDeduction.eliminate_normalConstruction`), and before pairing;
* **the later eliminations keep it**: pairing's inserts `coerce`s, projections and constructions
  of transparent heads, which are steps outside the theory
  (`normalDeduction_pairingEliminate`); the merges remove steps (`normalDeduction.sublist`); and
  the elimination of deconstruction at the second argument of a commutative symbol changes no
  step at a theory symbol, since the theory admits none there
  (`normalDeduction_commutativeEliminate`);
* **the forbidden patterns**, each with its proof from the criterion, generic in the theory's
  tests on patterns (`NormalDeduction.PatternTests`):
  - `kdUnadmittedRule`: a step of a deconstruction rule of the theory that has no admitted
    instance;
  - `kdUnadmittedPremise`: a node of a deconstruction rule of the theory whose `KD` premise,
    after the context's definitions, has no admitted instance;
  - `kdTwice`: an edge from the conclusion of a deconstruction at a symbol whose deconstruction
    does not follow itself into the `KD` premise of another at that symbol (Tamarin's
    `forbiddenEdge` for `d_exp`);
  - `kuCancels`: a node of a construction rule of the theory whose arguments, after the
    context's definitions, are those of no normal application, or a step of one that logs a
    term no normal application of its symbol has as normal form (Tamarin's N1 for the
    instances of a construction rule);
* **the built-in criteria with it** (`Builtin.deductionCriteria`): normal construction, normal
  deduction, pairing, the merges, and deconstruction at the first argument of a commutative
  symbol, with the checker's evidence for them (`Builtin.deductionEvidence`: eager splitting and
  the merges) and its certificate (`Builtin.deductionEvidence_sound`).

Nothing here names a theory: Diffie–Hellman's instance is in
`Tamalean/Theories/DHGroup/NormalDeduction.lean`.

A pattern rejects only what the criterion excludes under every valuation that realizes the
context.  A pattern of a context stands for its instances' normal forms, and an application of a
theory symbol to open terms may normalize to anything, so the theory's tests on patterns decide
what they can and accept nothing else.
-/

@[expose] public section

namespace Tamalean.Core

open Refutation.Checker
open Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig}

/-! ## The later eliminations keep the criterion -/

section Compose

variable {D : TheoryDeduction Sig}

/-- A step of pairing's derivation is outside a theory whose symbols are not argument-wise: a
`coerce`, a projection, or a construction at a transparent head, which is argument-wise. -/
theorem DerivedStep.outsideTheory {heads : List (TransparentHead registry)}
    (hna : ∀ g, D.inT g = true → registry.theory.argwise g = false) {st : GStep Sig}
    (hd : DerivedStep registry heads st) : OutsideTheory D st := by
  cases hd with
  | coerce v _ _ => exact outsideTheory_of_coerce rfl
  | proj h _ i hi whole =>
      have hc : (projStep registry h i whole).lawfulRule.rule.conclusions =
          [.KD (.metaVar ⟨i⟩)] := by
        simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.2.1]
      refine ⟨fun g _ hr => ?_, fun g k _ _ hr => ?_⟩
      · have := congrArg GProtocolRule.conclusions hr
        rw [hc] at this
        simp [AttackerRules.kuApplyRule] at this
      · have := congrArg GProtocolRule.conclusions hr
        rw [hc] at this
        simp [AttackerRules.kdTheoryRule] at this
  | construct h _ whole =>
      have hhr : (constructStep registry h whole).lawfulRule.rule =
          AttackerRules.kuApplyRule Sig h.f := h.ok'.2.2.2.2.1
      refine ⟨fun g hg hr => ?_, fun g k _ _ hr => ?_⟩
      · obtain rfl : g = h.f := kuApplyRule_inj (hr.symm.trans hhr)
        have := hna _ hg
        rw [h.ok'.2.1] at this
        cases this
      · exact absurd (hhr.symm.trans hr).symm kdTheoryRule_ne_kuApplyRule

/-- **Pairing's elimination keeps normal deduction**: it inserts `coerce`s, projections and
constructions of transparent heads, anywhere in the trace, and they are steps outside the
theory. -/
theorem normalDeduction_pairingEliminate (hr : NormalDeduction.Requirements registry)
    (heads : List (TransparentHead registry)) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : normalDeduction hr.deduction dt) :
    normalDeduction hr.deduction (pairingEliminate registry heads dt) := by
  have key : ∀ pre st, pre ++ [st] <+: dt → pairingBlock registry heads st = [st] ∨
      ∀ x ∈ pairingBlock registry heads st, OutsideTheory hr.deduction x := by
    intro pre st hp
    by_cases hk : transparentCoerce registry heads st = true
    · right
      simp only [pairingBlock, hk, ↓reduceIte]
      have hth : st.theory = registry.theory := by
        obtain ⟨_, hs⟩ := htr
        exact hs.step_theory st (hp.subset (by simp))
      have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
        simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
      exact fun x hx => (derivedStep_of_mem registry heads _ hnorm x hx).outsideTheory
        fun g hg => hr.normal.not_argwise hg
    · left
      simp [pairingBlock, hk]
  refine ⟨StepLocal.rewrite h.1 fun pre st hp st' hst' => ?_,
    PairwiseOrdered.rewrite h.2 fun pre st hp => ?_⟩
  · rcases key pre st hp with heq | hout
    · left
      rw [heq] at hst'
      exact List.mem_singleton.mp hst'
    · exact .inr (hout st' hst').normal
  · exact (key pre st hp).imp_right fun hout x hx y =>
      (hout x hx).single (fun g hg => hr.single_spec hg) y

/-- **The elimination of deconstruction at the second argument of a commutative symbol keeps
normal deduction**: the theory admits no deconstruction there, so a step the elimination
changes is at a symbol outside the theory, and so is what it becomes. -/
theorem normalDeduction_commutativeEliminate (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) {dt : GDetailedTrace Sig}
    (h : normalDeduction hr.deduction dt) :
    normalDeduction hr.deduction (CommutativeDeconstruction.eliminate registry dt) := by
  refine normalDeduction_map (fun g hg => hr.single_spec hg) (fun st hst => ?_) h
  rcases CommutativeDeconstruction.commuteStep_cases registry.theory.commutative st with
    ⟨f, hf, hd, hrule, heq⟩ | ⟨heq, -⟩
  · right
    rw [heq]
    have ha := hc.arity hf
    refine ⟨fun g _ hr' => absurd hr' kdTheoryRule_ne_kuApplyRule, fun g i hg _ hr' => ?_⟩
    obtain ⟨rfl, -⟩ := kdTheoryRule_inj (by omega : 0 < Sig.funArity f) hr'
    have hadm := (h.1 st hst).2 f 1 hg (by omega) hrule
    rw [hr.commutative f hf hg] at hadm
    cases hadm
  · exact .inl heq

end Compose

/-! ## The forbidden patterns -/

namespace NormalDeduction

/-- The theory symbol whose construction rule (`ku_g`) the rule is, if any. -/
def constructionRule? (inT : Sig.FunSym → Bool) (r : GProtocolRule Sig) : Option Sig.FunSym :=
  match r.conclusions with
  | [.KU (.func g _)] =>
      if inT g && decide (r = AttackerRules.kuApplyRule Sig g) then some g else none
  | _ => none

theorem constructionRule?_eq_some {inT : Sig.FunSym → Bool} {r : GProtocolRule Sig}
    {g : Sig.FunSym} (h : constructionRule? inT r = some g) :
    inT g = true ∧ r = AttackerRules.kuApplyRule Sig g := by
  unfold constructionRule? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
    · cases h
  · cases h

section Patterns

variable {D : TheoryDeduction Sig} (tests : PatternTests registry D)
  (Pre : GDetailedTrace Sig → Prop)

/-- The rule is a deconstruction rule of the theory that has no admitted instance. -/
def unadmittedRuleShape (D : TheoryDeduction Sig) (never : Sig.FunSym → Nat → Bool) :
    ForbiddenPattern.StepShape Sig := fun r _ _ =>
  match theoryDeconstruction? D.inT r.rule with
  | some (g, i) => never g i
  | none => false

/-- **The forbidden pattern `kdUnadmittedRule`**: a context that names a step of a deconstruction
rule of the theory that has no admitted instance (`PatternTests.never`).  Every deconstruction
at a theory symbol is admitted on the traces the criterion keeps. -/
def unadmittedRule : ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofStep "kdUnadmittedRule" (unadmittedRuleShape D tests.never)
    fun hn st hst _ r _ _ hb hm => by
      unfold unadmittedRuleShape at hb
      split at hb
      · rename_i g i hd
        obtain ⟨hg, hi, hr⟩ := theoryDeconstruction?_eq_some hd
        have hadm := (hn.2.1 st hst).2 g i hg hi (hm.1 ▸ hr)
        rw [tests.never_sound hb] at hadm
        cases hadm
      · cases hb

/-- The node is of a deconstruction rule of the theory, and no instance of the pattern at the
rule's `KD` premise, after the definitions, is admitted. -/
def unadmittedPremiseShape (D : TheoryDeduction Sig)
    (unadmitted : Sig.FunSym → Nat → (Sig.GTermPattern → Bool) → Sig.GTermPattern → Bool) :
    ForbiddenPattern.ResolvedNodeShape Sig := fun res sorted n =>
  match theoryDeconstruction? D.inT n.rule.rule with
  | some (g, i) => unadmitted g i sorted (res (n.σ ⟨i⟩))
  | none => false

/-- **The forbidden pattern `kdUnadmittedPremise`**: a context with a node of a deconstruction
rule of the theory whose `KD` premise, read after the context's definitions, has no admitted
instance (`PatternTests.unadmitted`).  A step that realizes the node reads `KD` of an instance
of that pattern, and is admitted on the traces the criterion keeps. -/
def unadmittedPremise : ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofNode "kdUnadmittedPremise" (unadmittedPremiseShape D tests.unadmitted)
    fun hv hn st hst tv res sorted n hres hsorted hb hrule hparams => by
      unfold unadmittedPremiseShape at hb
      split at hb
      · rename_i g i hd
        obtain ⟨hg, hi, hr⟩ := theoryDeconstruction?_eq_some hd
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        have hadm := (hn.2.1 st hst).2 g i hg hi (hrule ▸ hr)
        have hx : (⟨i⟩ : TermMetaId) ∈ n.rule.rule.params := by
          rw [hr]
          simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
          exact ⟨i, hi, rfl⟩
        rw [hth, hparams _ hx, ← hres, tests.unadmitted_sound hsorted hb] at hadm
        cases hadm
      · cases hb

/-- The edge leaves the conclusion of a deconstruction at the first argument of a symbol of
`single` and enters the `KD` premise of another at that symbol. -/
def twiceShape (D : TheoryDeduction Sig) : ForbiddenPattern.EdgeShape Sig := fun a b =>
  a.2 == 0 && b.2 == 0 &&
    D.single.any fun g =>
      decide (a.1.rule = AttackerRules.kdTheoryRule Sig g 0) &&
        decide (b.1.rule = AttackerRules.kdTheoryRule Sig g 0)

/-- **The forbidden pattern `kdTwice`**: a context with an edge from the conclusion of a
deconstruction at a symbol of `single` into the `KD` premise of another at that symbol.  The
edge's fact is the `KD` the earlier step concluded and the later one reads, which the criterion
excludes.  Tamarin's `forbiddenEdge` for two `d_exp` rules (`solveChain`,
`lib/theory/src/Theory/Constraint/Solver/Goals.hs`). -/
def twice (D : TheoryDeduction Sig) (hsingle : ∀ g ∈ D.single, 0 < Sig.funArity g) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofEdge "kdTwice" (twiceShape D)
    @fun dt hn k₁ k₂ h₁ h₂ hlt k l f hb hcf hpf => by
      simp only [twiceShape, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
        decide_eq_true_eq] at hb
      obtain ⟨⟨rfl, rfl⟩, g, hg, ha, hbr⟩ := hb
      refine List.pairwise_iff_getElem.mp hn.2.2 k₁ k₂ h₁ h₂ hlt g hg ha hbr ?_
      have hf : f = GFact.KD ((dt[k₂]).theory.normTerm ((dt[k₂]).valuation ⟨0⟩)) := by
        have := hpf
        simp only [GStep.premise?, hbr, AttackerRules.kdTheoryRule, List.getElem?_map,
          List.getElem?_range (hsingle g hg), Option.map_some, ↓reduceIte, Option.some.injEq,
          evalT_KD] at this
        exact this.symm
      rw [← hf]
      exact GStep.mem_conclusion_iff.mpr ⟨0, hcf⟩

/-- The node is of a construction rule of the theory, and the patterns at its arguments, after
the definitions, are those of no normal application. -/
def cancelsShape (D : TheoryDeduction Sig)
    (cancels : Sig.FunSym → (Sig.GTermPattern → Bool) → List Sig.GTermPattern → Bool) :
    ForbiddenPattern.ResolvedNodeShape Sig := fun res sorted n =>
  match constructionRule? D.inT n.rule.rule with
  | some g => cancels g sorted ((List.range (Sig.funArity g)).map fun k => res (n.σ ⟨k⟩))
  | none => false

/-- **A construction whose arguments cancel**: a context with a node of a construction rule of
the theory whose arguments, read after the context's definitions, are those of no normal
application (`PatternTests.cancels`).  A step that realizes the node applies the symbol to
instances of those patterns, and every construction at a theory symbol is a normal application
on the traces the criterion keeps.  It reads the arguments of the node; the term the step logs
may be the normal form of another, normal application. -/
def cancellingArguments : ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofNode "kuCancels" (cancelsShape D tests.cancels)
    fun hv hn st hst tv res sorted n hres hsorted hb hrule hparams => by
      unfold cancelsShape at hb
      split at hb
      · rename_i g hd
        obtain ⟨hg, hr⟩ := constructionRule?_eq_some hd
        have hth : st.theory = registry.theory := by
          obtain ⟨_, hs⟩ := hv.1
          exact hs.step_theory st hst
        have hnorm := (hn.2.1 st hst).1 g hg (hrule ▸ hr)
        have hc := tests.cancels_sound (tv := tv) hsorted hb
        have heq : ((List.range (Sig.funArity g)).map fun k => res (n.σ ⟨k⟩)).map
            (fun p => registry.theory.normTerm (p.eval tv)) =
            (constructionArgs st.valuation g).map st.theory.normTerm := by
          rw [constructionArgs, List.map_map, List.map_map]
          refine List.map_congr_left fun k hk => ?_
          have hx : (⟨k⟩ : TermMetaId) ∈ n.rule.rule.params := by
            rw [hr]
            simp only [AttackerRules.kuApplyRule, List.mem_map, List.mem_range]
            exact ⟨k, List.mem_range.mp hk, rfl⟩
          simp only [Function.comp_apply]
          rw [hth, hparams _ hx, hres]
        rw [heq, hnorm] at hc
        cases hc
      · cases hb

/-- **A construction at `g` that concludes no application of `g`**: a context that names a step
of the construction rule of `g` and logs at its slot the `KU` of a term that no normal
application of `g` has as its normal form (`PatternTests.cancelsTo`), read after the context's
definitions, or of a term that one of its equations equates with such a term.  The step logs
the `KU` of the normal form of its application, which is normal on the traces the criterion
keeps. -/
def cancellingConclusion (g : Sig.FunSym) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.ofValid <| ForbiddenPattern.ofLoggedResolved "kuCancels"
    (fun r => D.inT g && decide (r.rule = AttackerRules.kuApplyRule Sig g)) (tests.cancelsTo g)
    fun hn st hst tv sorted t hsorted hrule hbad hlog => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
      obtain ⟨hg, hr⟩ := hrule
      have hth : st.theory = registry.theory := by
        obtain ⟨_, hs⟩ := hn.1.1
        exact hs.step_theory st hst
      have hnorm := (hn.2.2.1 st hst).1 g hg hr
      rw [construction_mem_label hr, GAction.KU.injEq, hth] at hlog
      rw [hth] at hnorm
      refine tests.cancelsTo_sound hsorted hbad _ (by simp [constructionArgs])
        (fun a ha => ?_) hnorm ?_
      · obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        exact registry.theory.normTerm_idempotent b
      · rw [hlog]
        exact registry.theory.normFunc_congr g _ _
          (by simp [registry.theory.normTerm_idempotent])

/-- **The forbidden pattern `kuCancels`**: a construction at a theory symbol that is no normal
application, read off its arguments (`cancellingArguments`) or off the term it concludes
(`cancellingConclusion`, for each symbol `syms` lists).  Tamarin's N1 for the instances of a
construction rule. -/
def cancelling (syms : List Sig.FunSym) :
    ForbiddenPattern registry fun dt => Pre dt ∧ normalDeduction D dt :=
  ForbiddenPattern.any "kuCancels"
    (cancellingArguments tests Pre :: syms.map (cancellingConclusion tests Pre))

end Patterns

/-! ## The package -/

/-- **Normal deduction as a redundancy criterion**, for a registry that passes its requirements,
on top of normal construction for the theory's symbols, which its elimination keeps: the
elimination's result meets the criterion, which implies normal construction's.  Its forbidden
patterns are `kdUnadmittedRule`, `kdUnadmittedPremise`, `kdTwice` and `kuCancels`. -/
def step (hr : Requirements registry) :
    RedundancyStep registry
      (RedundancyCriteria.none.extend (normalConstruction registry hr.normal)).NonRedundant where
  criterion := normalDeduction hr.deduction
  eliminate := eliminate hr
  valid _ hv _ := eliminate_valid hr hv
  establishes _ hv _ := eliminate_criterion hr hv.1
  preserves _ hv _ := ⟨trivial, eliminate_normalConstruction hr hv.1⟩
  labels _ hv _ := kuFreeLabels_eliminate hr hv.1
  patterns := [unadmittedRule hr.patterns _, unadmittedPremise hr.patterns _,
    twice _ hr.deduction fun _ hg => (hr.single_spec hg).2,
    cancelling hr.patterns _ (Sig.funSymbols.filter hr.deduction.inT)]

end NormalDeduction

/-! ## The built-in criteria with normal deduction -/

/-- **The built-in redundancy criteria of a model whose theory has normal deduction**: normal
construction, normal deduction, pairing for the transparent heads `heads`, the merges of `KU`
facts and of `KD` facts, and deconstruction at the first argument of a commutative symbol, for a
registry that passes the requirements of normal deduction (`hr`) and of the last (`hc`).  A
model over Diffie–Hellman whose rules pass the multiplication restriction has them.  Each
elimination keeps the criteria before it: pairing's and the commutative one's keep normal
deduction (`normalDeduction_pairingEliminate`, `normalDeduction_commutativeEliminate`), and the
merges remove steps.  Fresh names need every deconstruction to conclude a subterm of its `KD`
premise, which a theory with normal deduction has not (`d_exp`); deconstruction before
construction comes on top of these criteria, with another elimination
(`Builtin.deductionOrderCriteria`, `RedundancyDeductionOrder.lean`). -/
def Builtin.deductionCriteria (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) : RedundancyCriteria registry :=
  (((((RedundancyCriteria.none.extend (normalConstruction registry hr.normal)).extend
      (NormalDeduction.step hr)).extend
      (pairingStep registry heads _ fun _ hv h =>
        ⟨⟨trivial, normalConstructionCriterion_pairingEliminate hr.normal.inT heads hv.1 h.1.2⟩,
          normalDeduction_pairingEliminate hr heads hv.1 h.2⟩)).extend
      (kuMerges registry fun hs h =>
        ⟨⟨⟨trivial, StepLocal.sublist h.1.1.2 hs⟩, h.1.2.sublist hs⟩, StepLocal.sublist h.2 hs⟩)).extend
      (kdMerges registry fun hs h =>
        ⟨⟨⟨⟨trivial, StepLocal.sublist h.1.1.1.2 hs⟩, h.1.1.2.sublist hs⟩,
          StepLocal.sublist h.1.2 hs⟩, MergedBy.sublist h.2 hs⟩)).extend
    (CommutativeDeconstruction.step hc _ fun _ hv h =>
      have hf := CommutativeDeconstruction.eliminate_facts hc hv.1
      have hku := keepsKU_of_map hf fun st _ => CommutativeDeconstruction.commuteStep_eq_or st
      ⟨⟨⟨⟨⟨trivial, normalConstructionCriterion_map hku h.1.1.1.1.2⟩,
            normalDeduction_commutativeEliminate hr hc h.1.1.1.2⟩,
          pairingCriterion_map hku h.1.1.2⟩,
        ConclusionOnly.map (MergedBy.conclusionOnly _) hf h.1.2⟩,
        ConclusionOnly.map (MergedBy.conclusionOnly _) hf h.2⟩)

section Deduction

variable {heads : List (TransparentHead registry)} {hr : NormalDeduction.Requirements registry}
  {hc : CommutativeDeconstruction.Requirements registry} {dt : GDetailedTrace Sig}

/-- The traces the built-in criteria with normal deduction keep: no construction at a symbol of
the theory concludes a layer atom, normal deduction, no pair is coerced, the merges, and no step
of the deconstruction rule at the second argument of a commutative symbol. -/
theorem Builtin.nonRedundant_iff_deduction :
    (Builtin.deductionCriteria registry heads hr hc).NonRedundant dt ↔
      normalConstructionCriterion hr.normal.inT dt ∧ normalDeduction hr.deduction dt ∧
        pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
          CommutativeDeconstruction.criterion registry dt :=
  ⟨fun h => ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩⟩

end Deduction

/-- **A construction at a symbol of `irreducibleAt` is its own normal form** on the traces that
meet normal deduction: the step's construction is a normal application (`NormalApplication`), and
the theory's normal applications at that symbol are irreducible
(`NormalDeduction.Requirements.irreducibleAt_sound`).  The certificate the checker's
`Reduction.constructionNormal` takes (`ConstructionIrreducible`). -/
theorem NormalDeduction.Requirements.constructionIrreducible
    (hr : NormalDeduction.Requirements registry) {NR : GDetailedTrace Sig → Prop}
    (hND : ∀ dt, registry.ValidTrace dt → NR dt → normalDeduction hr.deduction dt)
    {g : Sig.FunSym} (hg : g ∈ hr.irreducibleAt) :
    Refutation.Checker.ConstructionIrreducible registry NR g := by
  intro dt hv hn i hi hrule
  have hst : dt[i]'hi ∈ dt := List.getElem_mem hi
  have hth : (dt[i]'hi).theory = registry.theory := by
    obtain ⟨_, hs⟩ := hv.1
    exact hs.step_theory _ hst
  obtain ⟨hinT, hlaw⟩ := hr.irreducibleAt_sound g hg
  have hnorm := ((hND dt hv hn).1 _ hst).1 g hinT hrule
  rw [hth] at hnorm
  have h := hlaw ((constructionArgs (dt[i]'hi).valuation g).map registry.theory.normTerm)
    (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b) hnorm
  simpa [constructionArgs, List.map_map, Function.comp_def] using h

/-- **A construction at a symbol of `irreducibleACAt` is its own normal form up to the
arrangement of AC factors** on the traces that meet normal deduction: the step's construction is a
normal application (`NormalApplication`), and the theory's normal applications at that symbol
have their canonical arrangement for their normal form
(`NormalDeduction.Requirements.irreducibleACAt_sound`).  The certificate the checker's
`Reduction.constructionNormal` takes at such a symbol (`ConstructionIrreducibleAC`). -/
theorem NormalDeduction.Requirements.constructionIrreducibleAC
    (hr : NormalDeduction.Requirements registry) {NR : GDetailedTrace Sig → Prop}
    (hND : ∀ dt, registry.ValidTrace dt → NR dt → normalDeduction hr.deduction dt)
    {g : Sig.FunSym} (hg : g ∈ hr.irreducibleACAt) :
    Refutation.Checker.ConstructionIrreducibleAC registry NR g := by
  intro dt hv hn i hi hrule
  have hst : dt[i]'hi ∈ dt := List.getElem_mem hi
  have hth : (dt[i]'hi).theory = registry.theory := by
    obtain ⟨_, hs⟩ := hv.1
    exact hs.step_theory _ hst
  obtain ⟨hinT, hlaw⟩ := hr.irreducibleACAt_sound g hg
  have hnorm := ((hND dt hv hn).1 _ hst).1 g hinT hrule
  rw [hth] at hnorm
  have h := hlaw ((constructionArgs (dt[i]'hi).valuation g).map registry.theory.normTerm)
    (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b) hnorm
  simpa [constructionArgs, List.map_map, Function.comp_def] using h

/-- **The checker's evidence for the built-in criteria with normal deduction**, with
`MergeFacts`: eager splitting of every transparent head (`Reduction.kuImplicit`), the merges
(`Reduction.kuUnique`, `Reduction.kdUnique`), and the normal-form condition on the construction
nodes of the symbols the theory names (`Reduction.constructionNormal`,
`NormalDeduction.Requirements.irreducibleAt`), strict or up to the arrangement of AC factors
(`NormalDeduction.Requirements.irreducibleACAt`).  It is data; its certificate is
`Builtin.deductionEvidence_sound`. -/
@[instance_reducible]
def Builtin.deductionEvidence (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (_hm : MergeFacts registry)
    (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) :
    Refutation.Checker.ReductionEvidence (Builtin.deductionCriteria registry heads hr hc) where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  constructionNormal := hr.irreducibleAt
  constructionNormalAC := hr.irreducibleACAt

/-- **The certificate of `Builtin.deductionEvidence`**: on the traces the criteria keep, a
construction at a symbol of the theory concludes no pair, so eager splitting is sound
(`transparentSplit_normal`), the merges hold, a construction at a symbol of `irreducibleAt` is its
own normal form (`NormalDeduction.Requirements.constructionIrreducible`), and one at a symbol of
`irreducibleACAt` is so up to the arrangement of AC factors
(`NormalDeduction.Requirements.constructionIrreducibleAC`). -/
theorem Builtin.deductionEvidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (hr : NormalDeduction.Requirements registry)
    (hc : CommutativeDeconstruction.Requirements registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry
      (Builtin.deductionCriteria registry heads hr hc)
      (Builtin.deductionEvidence registry heads hm hr hc) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.deductionEvidence registry heads hm hr hc) (fun p hp => ?_)
    (fun _ _ hv hn _ _ hi hj _ hli hlj => kuLogged_unique hm.ku hv.1 hn.1.1.2 hi hj hli hlj)
    (fun _ _ hv hn _ _ hi hj _ hci hcj => kdConcluded_unique hm.kd hv.1 hn.1.2 hi hj hci hcj)
    (fun hk => absurd hk Bool.false_ne_true) (fun _ hu => nomatch hu) (fun _ hG => nomatch hG)
    (fun _ hg => hr.constructionIrreducible
      (fun _ _ hn => (Builtin.nonRedundant_iff_deduction.mp hn).2.1) hg)
    (fun _ hg => hr.constructionIrreducibleAC
      (fun _ _ hn => (Builtin.nonRedundant_iff_deduction.mp hn).2.1) hg)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
  exact transparentSplit_normal hr.normal (fun _ h => h.1.1.1.2) (fun _ h => h.1.1.1.1.1.2) hh

end Tamalean.Core
