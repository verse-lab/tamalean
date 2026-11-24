module

public import Tamalean.Engine.Proof.Checker.RedundancyCommutative
public import Tamalean.Core.Proof.Checker.RedundancyBuiltin

/-!
# Deconstruction at a commutative symbol: the proofs

The criterion that no step is an instance of the deconstruction rule at the second argument of a
commutative symbol (`CommutativeDeconstruction.criterion`), what it needs of a registry
(`CommutativeDeconstruction.Requirements`), its redundancy elimination
(`CommutativeDeconstruction.eliminate`) and the proofs that it keeps traces valid, establishes
the criterion and keeps the labels without `KU` actions and each built-in criterion
(`normalConstructionCriterion_map`, `pairingCriterion_map`, `deconstructionFirst_map`, and
`ConclusionOnly.map` for the merges and fresh names), the forbidden pattern `kdSecondArgument`,
and the criteria with it on top of the built-in ones (`Builtin.withCommutative`).  The code they are about is in
`RedundancyCommutative.lean`.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The rules at a symbol with two arguments -/

section Rules

variable {f : Sig.FunSym} (ha : Sig.funArity f = 2)
include ha

theorem kdTheoryRule_premises_zero :
    (AttackerRules.kdTheoryRule Sig f 0).premises = [.KD (.metaVar ⟨0⟩), .KU (.metaVar ⟨1⟩)] := by
  simp [AttackerRules.kdTheoryRule, ha, List.range_succ]

theorem kdTheoryRule_premises_one :
    (AttackerRules.kdTheoryRule Sig f 1).premises = [.KU (.metaVar ⟨0⟩), .KD (.metaVar ⟨1⟩)] := by
  simp [AttackerRules.kdTheoryRule, ha, List.range_succ]

theorem kdTheoryRule_conclusions (i : Nat) :
    (AttackerRules.kdTheoryRule Sig f i).conclusions =
      [.KD (.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩])] := by
  simp [AttackerRules.kdTheoryRule, ha, List.range_succ]

/-- The rule at the first argument is not the one at the second. -/
theorem kdTheoryRule_zero_ne_one {g : Sig.FunSym} (hg : Sig.funArity g = 2) :
    AttackerRules.kdTheoryRule Sig g 0 ≠ AttackerRules.kdTheoryRule Sig f 1 := by
  intro h
  have := congrArg (fun r => r.premises.head?) h
  simp [kdTheoryRule_premises_zero hg, kdTheoryRule_premises_one ha] at this

end Rules

namespace CommutativeDeconstruction

/-! ## The criterion -/

/-- **The step is no instance of the deconstruction rule at the second argument** of a symbol
of `syms`. -/
def FirstArgument (syms : List Sig.FunSym) (st : GStep Sig) : Prop :=
  ∀ f ∈ syms, st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig f 1

/-- **The criterion**: no step is an instance of the deconstruction rule at the second argument
of a symbol the carrier records as commutative. -/
def criterion (registry : GRuleRegistry Sig) : GDetailedTrace Sig → Prop :=
  StepLocal (FirstArgument registry.theory.commutative)

/-! ## What it needs of a registry -/

/-- **The decidable requirements**: every symbol the carrier records as commutative is a
constructor with two arguments whose deconstruction rule at the first argument is a rule of the
registry.  Decided once per model by the kernel. -/
def okB (registry : GRuleRegistry Sig) : Bool :=
  registry.theory.commutative.all fun f =>
    match h : Sig.isDestructor f with
    | true => false
    | false => Sig.funArity f == 2 && decide (AttackerRules.kdTheory Sig f 0 h ∈ registry.rules)

/-- **A registry's evidence that it passes the requirements.** -/
structure Requirements (registry : GRuleRegistry Sig) : Prop where
  ok : okB registry = true

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)
include hr

private theorem parts {f : Sig.FunSym} (hf : f ∈ registry.theory.commutative) :
    ∃ hd : Sig.isDestructor f = false, Sig.funArity f = 2 ∧
      AttackerRules.kdTheory Sig f 0 hd ∈ registry.rules := by
  have h := List.all_eq_true.mp hr.ok f hf
  split at h
  · cases h
  · rename_i hd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨hd, h⟩

/-- A commutative symbol is a constructor. -/
theorem not_destructor {f : Sig.FunSym} (hf : f ∈ registry.theory.commutative) :
    Sig.isDestructor f = false :=
  (hr.parts hf).1

/-- A commutative symbol has two arguments. -/
theorem arity {f : Sig.FunSym} (hf : f ∈ registry.theory.commutative) : Sig.funArity f = 2 :=
  (hr.parts hf).2.1

/-- The registry has the deconstruction rule at the first argument of a commutative symbol. -/
theorem kdTheory_mem {f : Sig.FunSym} (hf : f ∈ registry.theory.commutative)
    (hd : Sig.isDestructor f = false) : AttackerRules.kdTheory Sig f 0 hd ∈ registry.rules :=
  (hr.parts hf).2.2

end Requirements

/-! ## The redundancy elimination -/

/-- A valuation with the values of the first two metavariables swapped. -/
def swapArgs (σ : Sig.TermValuation) : Sig.TermValuation := fun m =>
  if m.val = 0 then σ ⟨1⟩ else if m.val = 1 then σ ⟨0⟩ else σ m

/-- **One step of the elimination**: a step of the deconstruction rule at the second argument of
a symbol of `syms` becomes the step of the rule at the first argument, with the values of the two
arguments swapped; every other step stays. -/
def commuteStep (syms : List Sig.FunSym) (st : GStep Sig) : GStep Sig :=
  match syms.find? (fun f => decide (st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig f 1)) with
  | some f =>
      if hf : Sig.isDestructor f = false then
        { st with lawfulRule := AttackerRules.kdTheory Sig f 0 hf,
                  valuation := swapArgs st.valuation }
      else st
  | none => st

/-- **The redundancy elimination**: every step through `commuteStep`, for the symbols the carrier
records as commutative. -/
def eliminate (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.map (commuteStep registry.theory.commutative)

/-! ### The swapped step is the same transition -/

section Swap

variable {f : Sig.FunSym} {st : GStep Sig} (ha : Sig.funArity f = 2)
  (hrule : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig f 1) (hd : Sig.isDestructor f = false)
include ha hrule

/-- The swapped step has the step's premises. -/
theorem swap_premise :
    ({ st with lawfulRule := AttackerRules.kdTheory Sig f 0 hd,
               valuation := swapArgs st.valuation } : GStep Sig).premise = st.premise := by
  simp only [GStep.premise, AttackerRules.kdTheory, hrule, kdTheoryRule_premises_zero ha,
    kdTheoryRule_premises_one ha, List.map_cons, List.map_nil]
  rw [Multiset.coe_eq_coe]
  simp only [GFactPattern.evalT, GFactPattern.eval, GTermPattern.eval, swapArgs]
  exact List.Perm.swap _ _ _

omit ha in
/-- The swapped step has the step's label: none. -/
theorem swap_label :
    ({ st with lawfulRule := AttackerRules.kdTheory Sig f 0 hd,
               valuation := swapArgs st.valuation } : GStep Sig).label = st.label := by
  simp [GStep.label, AttackerRules.kdTheory, hrule, AttackerRules.kdTheoryRule]

/-- The swapped step has the step's conclusion, at a commutative symbol. -/
theorem swap_conclusion (hc : f ∈ st.theory.commutative) :
    ({ st with lawfulRule := AttackerRules.kdTheory Sig f 0 hd,
               valuation := swapArgs st.valuation } : GStep Sig).conclusion = st.conclusion := by
  simp only [GStep.conclusion, AttackerRules.kdTheory, hrule, kdTheoryRule_conclusions ha,
    List.map_cons, List.map_nil, GFactPattern.evalT, st.theory.normFact_eq]
  simp only [GFactPattern.eval, GTermPattern.eval, GTermPattern.evalList, swapArgs,
    GFact.mapTerms]
  simp [st.theory.commutative_sound f hc]

end Swap

/-! ### What every step of the elimination keeps -/

/-- `commuteStep` of a step of the rule at the second argument of one of `syms`, and of any
other step. -/
theorem commuteStep_cases (syms : List Sig.FunSym) (st : GStep Sig) :
    (∃ f ∈ syms, ∃ hd : Sig.isDestructor f = false,
      st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig f 1 ∧
      commuteStep syms st = { st with lawfulRule := AttackerRules.kdTheory Sig f 0 hd,
                                      valuation := swapArgs st.valuation }) ∨
    commuteStep syms st = st ∧
      (∀ f ∈ syms, Sig.isDestructor f = false →
        st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig f 1) := by
  unfold commuteStep
  split
  · rename_i f hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    split
    · rename_i hd
      exact .inl ⟨f, hmem, hd, hp, rfl⟩
    · rename_i hd
      refine .inr ⟨rfl, fun g hg hgd hgr => ?_⟩
      have hfg : f = g := by
        have := congrArg (fun r => r.conclusions) (hp.symm.trans hgr)
        simp [AttackerRules.kdTheoryRule] at this
        exact this.1
      exact hd (hfg ▸ hgd)
  · rename_i hfind
    refine .inr ⟨rfl, fun g hg _ hgr => ?_⟩
    have := List.find?_eq_none.mp hfind g hg
    simp [hgr] at this

variable {registry : GRuleRegistry Sig}

/-- The elimination keeps a step's premises, conclusion and label, on a step of the registry's
theory. -/
theorem commuteStep_facts (hr : Requirements registry) {st : GStep Sig}
    (ht : st.theory = registry.theory) :
    (commuteStep registry.theory.commutative st).premise = st.premise ∧
      (commuteStep registry.theory.commutative st).conclusion = st.conclusion ∧
      (commuteStep registry.theory.commutative st).label = st.label := by
  rcases commuteStep_cases registry.theory.commutative st with
    ⟨f, hf, hd, hrule, heq⟩ | ⟨heq, -⟩
  · rw [heq]
    have ha := hr.arity hf
    exact ⟨swap_premise ha hrule hd, swap_conclusion ha hrule hd (ht ▸ hf),
      swap_label hrule hd⟩
  · rw [heq]
    exact ⟨rfl, rfl, rfl⟩

/-- **The elimination changes only steps that conclude no `KU` fact**: a deconstruction step
concludes a `KD` fact. -/
theorem commuteStep_eq_or (st : GStep Sig) :
    commuteStep registry.theory.commutative st = st ∨ ∀ t, GFact.KU t ∉ st.conclusion := by
  rcases commuteStep_cases registry.theory.commutative st with ⟨f, -, -, hrule, -⟩ | ⟨heq, -⟩
  · refine .inr fun t ht => ?_
    simp only [GStep.conclusion, hrule, AttackerRules.kdTheoryRule, List.map_cons,
      List.map_nil, Multiset.mem_coe, List.mem_singleton, GFactPattern.evalT,
      st.theory.normFact_eq] at ht
    cases ht
  · exact .inl heq

/-- **A transition of a step is a transition of its image.** -/
theorem transition_commuteStep (hr : Requirements registry) {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') :
    GTransition registry s (commuteStep registry.theory.commutative st) s' := by
  rcases commuteStep_cases registry.theory.commutative st with
    ⟨f, hf, hd, hrule, heq⟩ | ⟨heq, -⟩
  · rw [heq]
    cases h with
    | mk _ frame _ htheory _ hpers =>
        have ha := hr.arity hf
        have hp := swap_premise ha hrule hd
        have hc := swap_conclusion ha hrule hd (htheory ▸ hf)
        have h' := GTransition.mk (registry := registry)
          ({ st with lawfulRule := AttackerRules.kdTheory Sig f 0 hd,
                     valuation := swapArgs st.valuation })
          frame (hr.kdTheory_mem hf hd) htheory
          (by simp [GStep.sideConditionsHold, AttackerRules.kdTheory, AttackerRules.kdTheoryRule])
          (hp ▸ hpers)
        rwa [hp, hc] at h'
  · rw [heq]
    exact h

/-- The image of a run is a run. -/
theorem steps_map (hr : Requirements registry) {s s' : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s dt s') :
    GSteps registry s (dt.map (commuteStep registry.theory.commutative)) s' := by
  induction h with
  | refl => exact .refl _
  | ext _ ht ih =>
      rw [List.map_append, List.map_singleton]
      exact .ext ih (transition_commuteStep hr ht)

/-! ### The specification -/

variable (hr : Requirements registry) {dt : GDetailedTrace Sig}
include hr

/-- On a valid trace every step keeps its conclusion and label. -/
theorem eliminate_facts (htr : registry.DetailedTraces dt) :
    ∀ st ∈ dt, (commuteStep registry.theory.commutative st).conclusion = st.conclusion ∧
      (commuteStep registry.theory.commutative st).label = st.label := by
  intro st hst
  obtain ⟨_, hsteps⟩ := htr
  have := commuteStep_facts hr (hsteps.step_theory st hst)
  exact ⟨this.2.1, this.2.2⟩

/-- **The elimination keeps the labels without `KU` actions.** -/
theorem kuFreeLabels_eliminate (htr : registry.DetailedTraces dt) :
    (eliminate registry dt).kuFreeLabels = dt.kuFreeLabels := by
  unfold eliminate GDetailedTrace.kuFreeLabels
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun st hst => by
    simp [Function.comp, (eliminate_facts hr htr st hst).2]

/-- **The elimination keeps a trace valid.** -/
theorem eliminate_valid (hv : registry.ValidTrace dt) : registry.ValidTrace (eliminate registry dt) :=
  have htr : registry.DetailedTraces (eliminate registry dt) :=
    let ⟨s, hs⟩ := hv.1
    ⟨s, steps_map hr hs⟩
  hv.of_kuFreeLabels htr (kuFreeLabels_eliminate hr hv.1)

/-- **The elimination establishes the criterion.** -/
theorem eliminate_criterion : criterion registry (eliminate registry dt) := by
  intro st' hst' g hg
  obtain ⟨st, -, rfl⟩ := List.mem_map.mp hst'
  rcases commuteStep_cases registry.theory.commutative st with
    ⟨f, hf, hd, -, heq⟩ | ⟨heq, hne⟩
  · rw [heq]
    exact kdTheoryRule_zero_ne_one (hr.arity hg) (hr.arity hf)
  · rw [heq]
    exact hne g hg (hr.not_destructor hg)

end CommutativeDeconstruction

/-! ## The built-in criteria survive the elimination

Each built-in criterion reads, of a step that concludes no `KU` fact, only its conclusion and its
label, and the elimination keeps both and changes no other step.  One lemma per criterion; the
criteria with normal deduction use those of normal construction, pairing and the merges
(`Builtin.deductionCriteria`). -/

section Keep

variable {registry : GRuleRegistry Sig} {heads : List (TransparentHead registry)}
  {dt : GDetailedTrace Sig} {m : GStep Sig → GStep Sig}

/-- **A map that keeps conclusions, and changes only steps without a `KU` conclusion, keeps every
step with a `KU` conclusion.** -/
theorem keepsKU_of_map
    (hfacts : ∀ st ∈ dt, (m st).conclusion = st.conclusion ∧ (m st).label = st.label)
    (hsame : ∀ st ∈ dt, m st = st ∨ ∀ t, GFact.KU t ∉ st.conclusion) :
    ∀ st ∈ dt, ∀ t, GFact.KU t ∈ (m st).conclusion → m st = st := by
  intro st hst t ht
  rcases hsame st hst with heq | hno
  · exact heq
  · exact absurd ((hfacts st hst).1 ▸ ht) (hno t)

/-- **Such a map keeps normal construction**: it reads construction steps only, which conclude
a `KU`, and those the map keeps. -/
theorem normalConstructionCriterion_map {inT : Sig.FunSym → Bool}
    (hku : ∀ st ∈ dt, ∀ t, GFact.KU t ∈ (m st).conclusion → m st = st)
    (h : normalConstructionCriterion inT dt) : normalConstructionCriterion inT (dt.map m) := by
  intro b hb g hg hrule t ht
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hb
  have heq := hku st hst t ht
  rw [heq] at hrule ht
  exact h st hst g hg hrule t ht

/-- **Such a map keeps pairing**: it reads `coerce` steps that conclude a `KU` only. -/
theorem pairingCriterion_map
    (hku : ∀ st ∈ dt, ∀ t, GFact.KU t ∈ (m st).conclusion → m st = st)
    (h : pairingCriterion registry heads dt) : pairingCriterion registry heads (dt.map m) := by
  intro b hb hco hh hhm args hlen hk
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hb
  have heq := hku st hst _ hk
  rw [heq] at hco hk
  exact h st hst hco hh hhm args hlen hk

/-- **Such a map keeps deconstruction before construction**: it reads conclusions, and of a
step that concludes a `KU`, its rule, which the map keeps. -/
theorem deconstructionFirst_map
    (hfacts : ∀ st ∈ dt, (m st).conclusion = st.conclusion ∧ (m st).label = st.label)
    (hku : ∀ st ∈ dt, ∀ t, GFact.KU t ∈ (m st).conclusion → m st = st)
    (h : DeconstructionFirst (transparentTerm registry heads) dt) :
    DeconstructionFirst (transparentTerm registry heads) (dt.map m) := by
  have hd : dt.Pairwise (DeconstructionFirstPair (transparentTerm registry heads)) := h
  show (dt.map m).Pairwise (DeconstructionFirstPair (transparentTerm registry heads))
  rw [List.pairwise_map]
  refine hd.imp_of_mem fun {a b} ha hb hab => ⟨fun t ht => ?_, fun t ht hk => ?_⟩
  · rw [(hfacts b hb).1]
    exact hab.1 t ((hfacts a ha).1 ▸ ht)
  · have heq := hku b hb t hk
    rw [heq] at hk ⊢
    exact hab.2 t ((hfacts a ha).1 ▸ ht) hk

variable {fresh : Option (FreshNames.Requirements registry)}
  {order : Option (DeconstructionFirst.Requirements registry)}
  {normal : Option (NormalConstruction.Requirements registry)}

/-- **A map that keeps conclusions and labels and changes only steps without a `KU`
conclusion** keeps the built-in criteria. -/
theorem Builtin.criteria_map
    (hfacts : ∀ st ∈ dt, (m st).conclusion = st.conclusion ∧ (m st).label = st.label)
    (hsame : ∀ st ∈ dt, m st = st ∨ ∀ t, GFact.KU t ∉ st.conclusion)
    (h : (Builtin.criteria registry heads fresh order normal).NonRedundant dt) :
    (Builtin.criteria registry heads fresh order normal).NonRedundant (dt.map m) := by
  have hku := keepsKU_of_map hfacts hsame
  have hth : (Builtin.theory registry normal).NonRedundant dt →
      (Builtin.theory registry normal).NonRedundant (dt.map m) := by
    cases normal with
    | none => exact fun _ => trivial
    | some _ => exact fun h' => ⟨trivial, normalConstructionCriterion_map hku h'.2⟩
  have hfresh : freshNamesCriterion dt → freshNamesCriterion (dt.map m) :=
    ConclusionOnly.map freshNamesCriterion_conclusionOnly hfacts
  have hmku : MergedBy GFact.isKU dt → MergedBy GFact.isKU (dt.map m) :=
    ConclusionOnly.map (MergedBy.conclusionOnly _) hfacts
  have hmkd : MergedBy GFact.isKD dt → MergedBy GFact.isKD (dt.map m) :=
    ConclusionOnly.map (MergedBy.conclusionOnly _) hfacts
  have hins : (Builtin.inserting registry heads fresh normal).NonRedundant dt →
      (Builtin.inserting registry heads fresh normal).NonRedundant (dt.map m) := by
    cases fresh with
    | none => exact fun h' => ⟨hth h'.1, pairingCriterion_map hku h'.2⟩
    | some _ => exact fun h' => ⟨⟨hth h'.1.1, pairingCriterion_map hku h'.1.2⟩, hfresh h'.2⟩
  have hmerge : (Builtin.withMerges registry heads fresh normal).NonRedundant dt →
      (Builtin.withMerges registry heads fresh normal).NonRedundant (dt.map m) :=
    fun h' => ⟨⟨hins h'.1.1, hmku h'.1.2⟩, hmkd h'.2⟩
  cases order with
  | none => exact hmerge h
  | some _ => exact ⟨hmerge h.1, deconstructionFirst_map hfacts hku h.2⟩

end Keep

/-! ## The package -/

namespace CommutativeDeconstruction

variable {registry : GRuleRegistry Sig}

/-- **The forbidden pattern `kdSecondArgument`**: a context that names a step of the
deconstruction rule at the second argument of a commutative symbol.  No trace the criterion
keeps has one. -/
def secondArgument (Pre : GDetailedTrace Sig → Prop) :
    ForbiddenPattern registry fun dt => Pre dt ∧ criterion registry dt :=
  ForbiddenPattern.ofStep "kdSecondArgument" (secondArgumentShape registry.theory.commutative)
    fun hn st hst _ r _ _ hb hm => by
      obtain ⟨f, hf, hr⟩ := List.any_eq_true.mp hb
      simp only [decide_eq_true_eq] at hr
      exact hn.2 st hst f hf (hm.1 ▸ hr)

/-- **Deconstruction at the first argument of a commutative symbol, as a redundancy criterion**,
on top of the criteria `Pre`, which the elimination keeps (`hpre`). -/
def step (hr : Requirements registry) (Pre : GDetailedTrace Sig → Prop)
    (hpre : ∀ dt, registry.ValidTrace dt → Pre dt → Pre (eliminate registry dt)) :
    RedundancyStep registry Pre where
  criterion := criterion registry
  eliminate := eliminate registry
  valid _ hv _ := eliminate_valid hr hv
  establishes _ _ _ := eliminate_criterion hr
  preserves := hpre
  labels _ hv _ := kuFreeLabels_eliminate hr hv.1
  patterns := [secondArgument Pre]

end CommutativeDeconstruction

/-- **The built-in criteria with deconstruction at the first argument of a commutative symbol on
top**, for a registry that passes its requirements (`hc`): a model over Diffie–Hellman or xor. -/
def Builtin.withCommutative (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry) := none)
    (order : Option (DeconstructionFirst.Requirements registry) := none)
    (normal : Option (NormalConstruction.Requirements registry) := none)
    (hc : CommutativeDeconstruction.Requirements registry) : RedundancyCriteria registry :=
  (Builtin.criteria registry heads fresh order normal).extend
    (CommutativeDeconstruction.step hc _ fun _ hv h =>
      Builtin.criteria_map (CommutativeDeconstruction.eliminate_facts hc hv.1)
        (fun st _ => CommutativeDeconstruction.commuteStep_eq_or st) h)

/-- The traces the built-in criteria keep with normal construction and this criterion on top:
no construction at a symbol of the theory concludes a layer atom, no pair is coerced, the
merges, and no step of the deconstruction rule at the second argument of a commutative
symbol. -/
theorem Builtin.nonRedundant_iff_commutative {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {hn : NormalConstruction.Requirements registry}
    {hc : CommutativeDeconstruction.Requirements registry} {dt : GDetailedTrace Sig} :
    (Builtin.withCommutative registry heads (normal := some hn) (hc := hc)).NonRedundant dt ↔
      normalConstructionCriterion hn.inT dt ∧ pairingCriterion registry heads dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
          CommutativeDeconstruction.criterion registry dt :=
  ⟨fun h => ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩⟩

end Tamalean.Core
