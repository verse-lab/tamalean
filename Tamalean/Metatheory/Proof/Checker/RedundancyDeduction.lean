module

public import Tamalean.Metatheory.Proof.Checker.RedundancyNormal
public import Tamalean.Metatheory.Proof.Checker.RedundancyFreshSound
public import Tamalean.Metatheory.NonRedundant.Known
public import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyOneElementOut
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# Normal deduction at a theory's symbols: the criterion, and what a theory supplies

Tamarin's attacker does not have Tamalean's rules at the symbols of an equational theory.  Its
construction rules are instantiated in normal form only (CSF'12, §V-C, N1), its deconstruction
rules are the non-trivial variants of the rule with a `KD` first premise (`variantsIntruder`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`), and no exponentiation follows another directly
(`forbiddenEdge` in `solveChain`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`).  The papers
call the rules so restricted *normal message deduction* (CSF'12, §V-C; CSF'18, §IV).  Tamalean's
attacker has a construction rule and a deconstruction rule at every argument of every theory
symbol, with every instance (`AttackerRules.kuApplyRule`, `AttackerRules.kdTheoryRule`).

Here the restriction is one redundancy criterion per theory, **normal deduction**
(`normalDeduction`), generic in the tests a theory supplies (`TheoryDeduction`):

* **a construction at a theory symbol does not cancel** (`NormalApplication`): the application
  to its normalized arguments passes the theory's test `normalApp`, which says that it is its
  own normal form up to the arrangement of an associative-commutative symbol's arguments;
* **a deconstruction at a theory symbol is one Tamarin has a variant for**
  (`AdmittedDeconstruction`): the term it reads as `KD` and its keys pass the theory's test
  `admits`;
* **a deconstruction at the first argument of `h` reads what one at the first argument of `g`
  concluded only where `h` follows `g`** (`FollowsDeconstruction`, the pairs `notFollows` of the
  theory's tests), stated on facts: no earlier such step concludes the `KD` a later one reads.
  Tamarin's case is `exp` after `exp` (`TheoryDeduction.notItself`); a theory proves its pairs
  safe in its closure (`TheoryClosure`), whose blocks meet the criterion.

The criterion is decidable.  This file has it and the vocabulary its elimination is proved
with, for every theory:

* **attacker steps as data** (`deconstructionStep`, with `coerceStep` and `kuStep`), each
  with the facts that it runs where its premises are and what it concludes;
* **extending a run** (`Extends`): a block of attacker steps that runs from the state the run
  ends in, only adds facts, logs only `KU`, and with which the run still meets the criterion;
* **a run that derives nothing twice** (`DerivedOnce`, the merges of `KU` and of `KD`), and
  appending a block without the steps that would (`appendNew`);
* **how a term known only by construction was built** (`ku_only_cases`, `ku_only_argwise`,
  `ku_only_onLayer`): by `pub`, by `gen_fresh`, or by a construction whose arguments are known;
* **what a theory proves** (`TheoryClosure`): from a run that meets the criterion and derives
  nothing twice, in which the arguments of an application of a theory symbol are known, a block
  after which the application's normal form is known;
* **a theory's tests on the patterns of a context** (`NormalDeduction.PatternTests`), which the
  criterion's forbidden patterns run;
* **what a registry must satisfy** (`NormalDeduction.Requirements`).

The elimination itself, a simulation of the attacker step by step, is in
`RedundancyDeductionSimulation.lean`; the criterion among a model's criteria, with its forbidden
patterns, in `RedundancyDeductionCriteria.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff kuConcludedIn_iff kdConcludedIn_iff readsKD coverRule? walkFuel)
open Tamalean.Engine.DeconstructionFirst (destruction?)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests of a theory, and the criterion -/

section Criterion

variable (D : TheoryDeduction Sig)

/-- **A construction at a theory symbol does not cancel**: its normalized arguments pass the
theory's test. -/
def NormalApplication (st : GStep Sig) : Prop :=
  ∀ g, D.inT g = true → st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
    D.normalApp g ((constructionArgs st.valuation g).map st.theory.normTerm) = true

/-- **A deconstruction at a theory symbol is one the theory admits**: the term it reads as `KD`
and its keys pass the theory's test. -/
def AdmittedDeconstruction (st : GStep Sig) : Prop :=
  ∀ g i, D.inT g = true → i < Sig.funArity g →
    st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i →
    D.admits g i (st.theory.normTerm (st.valuation ⟨i⟩))
      (((List.range (Sig.funArity g)).erase i).map fun k => st.theory.normTerm (st.valuation ⟨k⟩))
      = true

/-- **The later step `b` follows the earlier step `a`**: where `a` deconstructs at the first
argument of `g`, `b` at the first argument of `h`, and `h` does not follow `g`, `b` reads no `KD`
that `a` concluded. -/
def FollowsDeconstruction (a b : GStep Sig) : Prop :=
  ∀ p ∈ D.notFollows, a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
    b.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.2 0 →
    GFact.KD (b.theory.normTerm (b.valuation ⟨0⟩)) ∉ a.conclusion

/-- **Normal deduction at the theory's symbols**: every construction at a theory symbol is a
normal application, every deconstruction at one is admitted, and every step follows the earlier
ones. -/
def normalDeduction : GDetailedTrace Sig → Prop := fun dt =>
  StepLocal (fun st => NormalApplication D st ∧ AdmittedDeconstruction D st) dt ∧
    PairwiseOrdered (FollowsDeconstruction D) dt

variable {D}

theorem normalDeduction_nil : normalDeduction D [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

/-- A removal keeps the criterion. -/
theorem normalDeduction.sublist {dt dt' : GDetailedTrace Sig} (h : normalDeduction D dt)
    (hs : List.Sublist dt' dt) : normalDeduction D dt' :=
  ⟨h.1.sublist hs, h.2.sublist hs⟩

/-- The criterion on a run and a block after it. -/
theorem normalDeduction_append {acc blk : GDetailedTrace Sig} :
    normalDeduction D (acc ++ blk) ↔ normalDeduction D acc ∧ normalDeduction D blk ∧
      ∀ a ∈ acc, ∀ b ∈ blk, FollowsDeconstruction D a b := by
  simp only [normalDeduction, StepLocal, PairwiseOrdered, List.mem_append, List.pairwise_append]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨fun st hst => h₁ st (.inl hst), h₂⟩, ⟨fun st hst => h₁ st (.inr hst), h₃⟩, h₄⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
    exact ⟨fun st hst => hst.elim (h₁ st) (h₃ st), h₂, h₄, h₅⟩

theorem normalDeduction_singleton {st : GStep Sig} :
    normalDeduction D [st] ↔ NormalApplication D st ∧ AdmittedDeconstruction D st := by
  simp [normalDeduction, StepLocal, PairwiseOrdered]

end Criterion

/-! ## The rules at a theory symbol -/

section Rules

/-- A deconstruction rule at an argument position determines its symbol and the position. -/
theorem kdTheoryRule_inj {g g' : Sig.FunSym} {i i' : Nat} (hi : i < Sig.funArity g)
    (h : AttackerRules.kdTheoryRule Sig g i = AttackerRules.kdTheoryRule Sig g' i') :
    g = g' ∧ i = i' := by
  have hc := congrArg GProtocolRule.conclusions h
  simp only [AttackerRules.kdTheoryRule, List.cons.injEq, GFact.KD.injEq,
    GTerm.func.injEq, and_true] at hc
  obtain rfl := hc.1
  refine ⟨rfl, ?_⟩
  have hp := congrArg (fun r => r.premises[i]?) h
  simp only [AttackerRules.kdTheoryRule, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, ↓reduceIte, Option.some.injEq] at hp
  by_contra hne
  rw [ite_eq_right hne] at hp
  cases hp

/-- A deconstruction rule is no construction rule. -/
theorem kdTheoryRule_ne_kuApplyRule {g g' : Sig.FunSym} {i : Nat} :
    AttackerRules.kdTheoryRule Sig g i ≠ AttackerRules.kuApplyRule Sig g' := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [AttackerRules.kdTheoryRule, AttackerRules.kuApplyRule] at this

/-- `coerce` is no deconstruction rule of a theory. -/
theorem coerce_ne_kdTheoryRule {g : Sig.FunSym} {i : Nat} :
    (AttackerRules.coerce Sig).rule ≠ AttackerRules.kdTheoryRule Sig g i := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [AttackerRules.coerce, AttackerRules.kdTheoryRule] at this

/-- A union deconstruction is no deconstruction rule of a theory. -/
theorem kdUnionRule_ne_kdTheoryRule {u g : Sig.FunSym} {i : Nat} :
    AttackerRules.kdUnionRule Sig u ≠ AttackerRules.kdTheoryRule Sig g i := by
  intro h
  have := congrArg GProtocolRule.conclusions h
  simp [AttackerRules.kdUnionRule, AttackerRules.kdTheoryRule] at this

variable {st : GStep Sig} {g : Sig.FunSym} {i : Nat}
  (hr : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i)
include hr

/-- A deconstruction at `g` concludes `KD` of the normal form of `g` applied to its arguments… -/
theorem deconstruction_mem_conclusion {f : GFact Sig} :
    f ∈ st.conclusion ↔
      f = GFact.KD (st.theory.normTerm (.func g (constructionArgs st.valuation g))) := by
  rw [GStep.conclusion, hr]
  simp [AttackerRules.kdTheoryRule, evalT_KD, constructionArgs, Function.comp_def]

/-- …logs nothing… -/
theorem deconstruction_label : st.label = 0 := by
  rw [GStep.label, hr]
  simp [AttackerRules.kdTheoryRule]

/-- …and reads `KD` of the normalized argument at its position, and `KU` of the others. -/
theorem deconstruction_mem_premise {k : Nat} (hk : k < Sig.funArity g) :
    (if k = i then GFact.KD (st.theory.normTerm (st.valuation ⟨k⟩))
      else GFact.KU (st.theory.normTerm (st.valuation ⟨k⟩))) ∈ st.premise := by
  rw [GStep.mem_premise, hr]
  refine ⟨if k = i then .KD (.metaVar ⟨k⟩) else .KU (.metaVar ⟨k⟩), ?_, ?_⟩
  · simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
    exact ⟨k, hk, rfl⟩
  · split <;> simp [evalT_KD, evalT_KU]

end Rules

/-! ### Reading the rule off a step -/

section Decode

variable (inT : Sig.FunSym → Bool)

/-- The theory symbol at which the step is a construction or a deconstruction, if any. -/
def theorySymbol? (st : GStep Sig) : Option Sig.FunSym :=
  match theoryConstruction? inT st with
  | some g => some g
  | none => (theoryDeconstruction? inT st.lawfulRule.rule).map (·.1)

variable {inT}

theorem theoryDeconstruction?_eq_some {r : GProtocolRule Sig} {g : Sig.FunSym} {i : Nat}
    (h : theoryDeconstruction? inT r = some (g, i)) :
    inT g = true ∧ i < Sig.funArity g ∧ r = AttackerRules.kdTheoryRule Sig g i := by
  unfold theoryDeconstruction? at h
  split at h
  · rename_i g' _ _
    split at h
    · rename_i hg
      obtain ⟨j, hj, hji⟩ := Option.map_eq_some_iff.mp h
      cases hji
      have hm := List.mem_of_find?_eq_some hj
      have hp := List.find?_some hj
      exact ⟨hg, List.mem_range.mp hm, by simpa using hp⟩
    · cases h
  · cases h

theorem theoryDeconstruction?_isSome {r : GProtocolRule Sig} {g : Sig.FunSym} {i : Nat}
    (hg : inT g = true) (hi : i < Sig.funArity g)
    (hr : r = AttackerRules.kdTheoryRule Sig g i) : (theoryDeconstruction? inT r).isSome := by
  subst hr
  simp only [theoryDeconstruction?, AttackerRules.kdTheoryRule, hg, ↓reduceIte,
    Option.isSome_map, List.find?_isSome]
  exact ⟨i, List.mem_range.mpr hi, by simp⟩

/-- A step at a theory symbol is a construction at it or a deconstruction at one of its
positions. -/
theorem theorySymbol?_eq_some {st : GStep Sig} {g : Sig.FunSym}
    (h : theorySymbol? inT st = some g) :
    inT g = true ∧ (st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g ∨
      ∃ i < Sig.funArity g, st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig g i) := by
  unfold theorySymbol? at h
  split at h
  · rename_i g' hc
    cases h
    obtain ⟨hg, hr⟩ := theoryConstruction?_eq_some.mp hc
    exact ⟨hg, .inl hr⟩
  · obtain ⟨⟨g', i⟩, hd, hgi⟩ := Option.map_eq_some_iff.mp h
    cases hgi
    obtain ⟨hg, hi, hr⟩ := theoryDeconstruction?_eq_some hd
    exact ⟨hg, .inr ⟨i, hi, hr⟩⟩

/-- A step at no theory symbol is neither a construction nor a deconstruction at one. -/
theorem theorySymbol?_eq_none {st : GStep Sig} (h : theorySymbol? inT st = none) :
    (∀ g, inT g = true → st.lawfulRule.rule ≠ AttackerRules.kuApplyRule Sig g) ∧
      ∀ g i, inT g = true → i < Sig.funArity g →
        st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig g i := by
  unfold theorySymbol? at h
  split at h
  · cases h
  · rename_i hc
    refine ⟨fun g hg hr => ?_, fun g i hg hi hr => ?_⟩
    · rw [theoryConstruction?_eq_some.mpr ⟨hg, hr⟩] at hc
      cases hc
    · have := theoryDeconstruction?_isSome hg hi hr
      rw [Option.map_eq_none_iff] at h
      rw [h] at this
      cases this

end Decode

/-! ### The criterion is decidable -/

section Decide

variable (D : TheoryDeduction Sig)

/-- A normal application, as a test on the step. -/
def normalApplicationB (st : GStep Sig) : Bool :=
  match theoryConstruction? D.inT st with
  | some g => D.normalApp g ((constructionArgs st.valuation g).map st.theory.normTerm)
  | none => true

/-- An admitted deconstruction, as a test on the step. -/
def admittedDeconstructionB (st : GStep Sig) : Bool :=
  match theoryDeconstruction? D.inT st.lawfulRule.rule with
  | some (g, i) =>
      D.admits g i (st.theory.normTerm (st.valuation ⟨i⟩))
        (((List.range (Sig.funArity g)).erase i).map fun k =>
          st.theory.normTerm (st.valuation ⟨k⟩))
  | none => true

theorem normalApplication_iff (st : GStep Sig) :
    NormalApplication D st ↔ normalApplicationB D st = true := by
  unfold normalApplicationB
  constructor
  · intro h
    split
    · rename_i g hc
      obtain ⟨hg, hr⟩ := theoryConstruction?_eq_some.mp hc
      exact h g hg hr
    · rfl
  · intro h g hg hr
    rw [theoryConstruction?_eq_some.mpr ⟨hg, hr⟩] at h
    exact h

theorem admittedDeconstruction_iff (st : GStep Sig) :
    AdmittedDeconstruction D st ↔ admittedDeconstructionB D st = true := by
  unfold admittedDeconstructionB
  constructor
  · intro h
    split
    · rename_i g i hd
      obtain ⟨hg, hi, hr⟩ := theoryDeconstruction?_eq_some hd
      exact h g i hg hi hr
    · rfl
  · intro h g i hg hi hr
    obtain ⟨⟨g', i'⟩, hd⟩ := Option.isSome_iff_exists.mp (theoryDeconstruction?_isSome hg hi hr)
    obtain ⟨-, -, hr'⟩ := theoryDeconstruction?_eq_some hd
    obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi (hr.symm.trans hr')
    rw [hd] at h
    exact h

instance (st : GStep Sig) : Decidable (NormalApplication D st) :=
  decidable_of_iff _ (normalApplication_iff D st).symm

instance (st : GStep Sig) : Decidable (AdmittedDeconstruction D st) :=
  decidable_of_iff _ (admittedDeconstruction_iff D st).symm

instance (a b : GStep Sig) : Decidable (FollowsDeconstruction D a b) := by
  unfold FollowsDeconstruction
  infer_instance

instance (dt : GDetailedTrace Sig) : Decidable (normalDeduction D dt) := by
  unfold normalDeduction StepLocal PairwiseOrdered
  infer_instance

end Decide

/-! ## Steps outside the theory, and the criterion on an extension -/

section Outside

variable {D : TheoryDeduction Sig}

/-- **The step is outside the theory**: no construction and no deconstruction at one of its
symbols.  The criterion asks nothing of it. -/
def OutsideTheory (D : TheoryDeduction Sig) (st : GStep Sig) : Prop :=
  (∀ g, D.inT g = true → st.lawfulRule.rule ≠ AttackerRules.kuApplyRule Sig g) ∧
    ∀ g i, D.inT g = true → i < Sig.funArity g →
      st.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig g i

theorem OutsideTheory.normal {st : GStep Sig} (h : OutsideTheory D st) :
    NormalApplication D st ∧ AdmittedDeconstruction D st :=
  ⟨fun g hg hr => absurd hr (h.1 g hg), fun g i hg hi hr => absurd hr (h.2 g i hg hi)⟩

/-- A `coerce` is outside every theory. -/
theorem outsideTheory_of_coerce {st : GStep Sig} (hc : st.lawfulRule = AttackerRules.coerce Sig) :
    OutsideTheory D st := by
  refine ⟨fun g _ hr => ?_, fun g i _ _ hr => ?_⟩
  · rw [hc] at hr; exact coerce_not_construction hr
  · rw [hc] at hr; exact coerce_ne_kdTheoryRule hr

/-- **The criterion with one more step**: the step is good, and follows every earlier one. -/
theorem normalDeduction_snoc {acc : GDetailedTrace Sig} {st : GStep Sig}
    (hacc : normalDeduction D acc)
    (hst : NormalApplication D st ∧ AdmittedDeconstruction D st)
    (hnf : ∀ a ∈ acc, FollowsDeconstruction D a st) : normalDeduction D (acc ++ [st]) :=
  normalDeduction_append.mpr ⟨hacc, normalDeduction_singleton.mpr hst, fun a ha b hb => by
    rw [List.mem_singleton.mp hb]; exact hnf a ha⟩

/-- A step that is no deconstruction at the first argument of a symbol that does not follow
another follows every earlier step. -/
theorem followsDeconstruction_of_not {a b : GStep Sig}
    (h : ∀ p ∈ D.notFollows, b.lawfulRule.rule ≠ AttackerRules.kdTheoryRule Sig p.2 0) :
    FollowsDeconstruction D a b :=
  fun p hp _ hb => absurd hb (h p hp)

/-- **The pairs of `notFollows` are of theory symbols with an argument**, whose deconstruction
rules at the first argument are the theory's. -/
def NotFollowsOk (D : TheoryDeduction Sig) : Prop :=
  ∀ p ∈ D.notFollows, (D.inT p.1 = true ∧ 0 < Sig.funArity p.1) ∧
    (D.inT p.2 = true ∧ 0 < Sig.funArity p.2)

/-- The criterion with one more step outside the theory. -/
theorem normalDeduction_snoc_outside {acc : GDetailedTrace Sig} {st : GStep Sig}
    (hnf : NotFollowsOk D)
    (hacc : normalDeduction D acc) (hst : OutsideTheory D st) :
    normalDeduction D (acc ++ [st]) :=
  normalDeduction_snoc hacc hst.normal fun _ _ =>
    followsDeconstruction_of_not fun p hp => hst.2 p.2 0 (hnf p hp).2.1 (hnf p hp).2.2

/-- A step outside the theory follows every step and is followed by every step. -/
theorem OutsideTheory.follows (hnf : NotFollowsOk D)
    {x : GStep Sig} (hx : OutsideTheory D x) (y : GStep Sig) :
    FollowsDeconstruction D x y ∧ FollowsDeconstruction D y x :=
  ⟨fun p hp ha _ => absurd ha (hx.2 p.1 0 (hnf p hp).1.1 (hnf p hp).1.2),
    fun p hp _ hb => absurd hb (hx.2 p.2 0 (hnf p hp).2.1 (hnf p hp).2.2)⟩

/-- **A map that changes a step only into a step outside the theory keeps the criterion.** -/
theorem normalDeduction_map (hnf : NotFollowsOk D)
    {m : GStep Sig → GStep Sig} {dt : GDetailedTrace Sig}
    (hm : ∀ st ∈ dt, m st = st ∨ OutsideTheory D (m st)) (h : normalDeduction D dt) :
    normalDeduction D (dt.map m) := by
  refine ⟨fun st' hst' => ?_, ?_⟩
  · obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hst'
    rcases hm st hst with heq | hout
    · rw [heq]
      exact h.1 st hst
    · exact hout.normal
  · unfold PairwiseOrdered
    rw [List.pairwise_map]
    refine h.2.imp_of_mem fun {a b} ha hb hab => ?_
    rcases hm a ha with heqa | houta
    · rcases hm b hb with heqb | houtb
      · rw [heqa, heqb]
        exact hab
      · exact (houtb.follows hnf _).2
    · exact (houta.follows hnf _).1

end Outside

/-! ## Attacker steps as data -/

section Steps

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- `d_g_i(args)`, as a step: `KD` of the `i`-th of `args` and `KU` of the others. -/
def deconstructionStep (g : Sig.FunSym) (i : Nat) (hg : Sig.isDestructor g = false)
    (args : List Sig.GTerm) : GStep Sig :=
  kdTheoryStep registry g i hg (argVal args)

variable {registry}

/-- The valuation of a list of arguments gives the list back. -/
theorem constructionArgs_argVal {g : Sig.FunSym} {args : List Sig.GTerm}
    (h : args.length = Sig.funArity g) : constructionArgs (argVal args) g = args := by
  apply List.ext_getElem
  · simp [constructionArgs, h]
  · intro k h₁ h₂
    simp [constructionArgs, argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-- A registry with the default attacker has the construction rule of every constructor. -/
theorem kuApply_mem_of_split {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys unions : List Sig.FunSym}
    (hs : ProtocolSplit registry axioms ps thys unions) {g : Sig.FunSym}
    (hg : Sig.isDestructor g = false) : AttackerRules.kuApply Sig g hg ∈ registry.rules := by
  rw [hs.rules_eq, defaultAttackerRules]
  simp only [List.mem_append]
  refine .inl (.inl (.inl (.inl (.inr ?_))))
  unfold AttackerRules.kuApplyRules
  exact List.mem_map.mpr ⟨⟨g, List.mem_filter.mpr ⟨Sig.funSymbols_complete g, by simp [hg]⟩⟩,
    List.mem_attach _ _, rfl⟩

/-- A `coerce` fires where `KD` of its normal term is, and concludes `KU` of it. -/
theorem coerceStep_fires (hco : AttackerRules.coerce Sig ∈ registry.rules) {v : Sig.GTerm}
    (hv : registry.theory.normTerm v = v) {t : GState Sig} (hKD : GFact.KD v ∈ t.persistent) :
    ∃ t', GTransition registry t (coerceStep registry v) t' ∧ t.Le t' ∧
      GFact.KU v ∈ t'.persistent := by
  obtain ⟨t', htr, hle, hconc⟩ := fire_available registry (st := coerceStep registry v) hco rfl
    rfl
    (by
      apply Multiset.filter_eq_nil.mpr
      intro f hf
      rw [coerce_mem_premise_iff rfl] at hf
      subst hf
      simp)
    (by
      intro f hf
      rw [coerce_mem_premise_iff rfl] at hf
      subst hf
      simpa [coerceTerm, coerceStep, hv] using hKD)
  refine ⟨t', htr, hle, hconc _ ?_ rfl⟩
  rw [coerce_mem_conclusion rfl]
  simp [coerceTerm, coerceStep, hv]

/-- A construction fires where `KU` of its normalized arguments is, and concludes `KU` of the
normal form of the application. -/
theorem kuStep_fires {g : Sig.FunSym} {hg : Sig.isDestructor g = false}
    (hmem : AttackerRules.kuApply Sig g hg ∈ registry.rules) {args : List Sig.GTerm}
    (hlen : args.length = Sig.funArity g) {t : GState Sig}
    (hargs : ∀ a ∈ args, GFact.KU (registry.theory.normTerm a) ∈ t.persistent) :
    ∃ t', GTransition registry t (kuStep registry g hg args) t' ∧ t.Le t' ∧
      GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent := by
  have hprem : ∀ f ∈ (kuStep registry g hg args).premise, ∃ a ∈ args,
      f = GFact.KU (registry.theory.normTerm a) := by
    intro f hf
    rw [GStep.premise] at hf
    simp only [kuStep, AttackerRules.kuApply, AttackerRules.kuApplyRule,
      Multiset.mem_coe, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hf
    obtain ⟨k, hk, rfl⟩ := hf
    refine ⟨args[k]'(hlen ▸ hk), List.getElem_mem _, ?_⟩
    simp [evalT_KU, argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk)]
  obtain ⟨t', htr, hle, hconc⟩ := fire_available registry
    (st := kuStep registry g hg args) hmem rfl rfl
    (by
      apply Multiset.filter_eq_nil.mpr
      intro f hf
      obtain ⟨a, -, rfl⟩ := hprem f hf
      simp)
    (by
      intro f hf
      obtain ⟨a, ha, rfl⟩ := hprem f hf
      exact hargs a ha)
  refine ⟨t', htr, hle, hconc _ ?_ rfl⟩
  rw [construction_mem_conclusion (g := g) rfl]
  change _ = GFact.KU (registry.theory.normTerm (.func g (constructionArgs (argVal args) g)))
  rw [constructionArgs_argVal hlen]

/-- A deconstruction fires where `KD` of its normalized argument at the position and `KU` of
the others are, and concludes `KD` of the normal form of the application. -/
theorem deconstructionStep_fires {g : Sig.FunSym} {i : Nat} {hg : Sig.isDestructor g = false}
    (hmem : AttackerRules.kdTheory Sig g i hg ∈ registry.rules) {args : List Sig.GTerm}
    (hlen : args.length = Sig.funArity g) {t : GState Sig}
    (hargs : ∀ k (hk : k < args.length),
      (if k = i then GFact.KD (registry.theory.normTerm args[k])
        else GFact.KU (registry.theory.normTerm args[k])) ∈ t.persistent) :
    ∃ t', GTransition registry t (deconstructionStep registry g i hg args) t' ∧ t.Le t' ∧
      GFact.KD (registry.theory.normTerm (.func g args)) ∈ t'.persistent := by
  obtain ⟨t', htr, hle, hconc⟩ := fire_available registry
    (st := deconstructionStep registry g i hg args) hmem rfl
    (by simp [deconstructionStep, kdTheoryStep, AttackerRules.kdTheory,
      AttackerRules.kdTheoryRule])
    kdTheoryStep_noLinear
    (by
      intro f hf
      obtain ⟨k, hk, rfl⟩ := kdTheoryStep_premise.mp hf
      have hk' : k < args.length := hlen ▸ hk
      have := hargs k hk'
      simpa [argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using this)
  refine ⟨t', htr, hle, hconc _ ?_ rfl⟩
  rw [deconstructionStep, kdTheoryStep_conclusion, constructionArgs_argVal hlen]

end Steps

/-! ## Extending a run -/

section Extend

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : TheoryDeduction Sig)

/-- **The block `blk` extends the run `acc`**, which ends in `t`, to `t'`: it runs from `t`,
only adds facts, logs only `KU`, and with it the run still meets the criterion. -/
structure Extends (acc : GDetailedTrace Sig) (t : GState Sig) (blk : GDetailedTrace Sig)
    (t' : GState Sig) : Prop where
  run : GSteps registry t blk t'
  le : t.Le t'
  criterion : normalDeduction D (acc ++ blk)
  silent : ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true

variable {registry D}

theorem Extends.refl {acc : GDetailedTrace Sig} (h : normalDeduction D acc) (t : GState Sig) :
    Extends registry D acc t [] t :=
  ⟨.refl t, .refl t, by simpa using h, fun _ h => absurd h List.not_mem_nil⟩

theorem Extends.trans {acc b₁ b₂ : GDetailedTrace Sig} {t t₁ t₂ : GState Sig}
    (h₁ : Extends registry D acc t b₁ t₁) (h₂ : Extends registry D (acc ++ b₁) t₁ b₂ t₂) :
    Extends registry D acc t (b₁ ++ b₂) t₂ :=
  ⟨h₁.run.append h₂.run, h₁.le.trans h₂.le, by simpa [List.append_assoc] using h₂.criterion,
    fun st hst => (List.mem_append.mp hst).elim (h₁.silent st) (h₂.silent st)⟩

/-- The run before a block is a run that meets the criterion. -/
theorem Extends.criterion_left {acc blk : GDetailedTrace Sig} {t t' : GState Sig}
    (h : Extends registry D acc t blk t') : normalDeduction D acc :=
  (normalDeduction_append.mp h.criterion).1

/-- A block extends the run it is appended to. -/
theorem Extends.steps {acc blk : GDetailedTrace Sig} {t t' : GState Sig}
    (h : Extends registry D acc t blk t') (hacc : GSteps registry initialState acc t) :
    GSteps registry initialState (acc ++ blk) t' :=
  hacc.append h.run

/-- One step extends a run. -/
theorem Extends.single {acc : GDetailedTrace Sig} {t t' : GState Sig} {st : GStep Sig}
    (hacc : normalDeduction D acc) (htr : GTransition registry t st t') (hle : t.Le t')
    (hst : NormalApplication D st ∧ AdmittedDeconstruction D st)
    (hnf : ∀ a ∈ acc, FollowsDeconstruction D a st)
    (hsilent : ∀ a ∈ st.label, a.isKU = true) : Extends registry D acc t [st] t' :=
  ⟨GSteps.single htr, hle, normalDeduction_snoc hacc hst hnf, fun st' hst' => by
    rw [List.mem_singleton.mp hst']; exact hsilent⟩

/-- **A `coerce` extends a run** that has `KD` of its normal term, to one with `KU` of it. -/
theorem Extends.coerce (hco : AttackerRules.coerce Sig ∈ registry.rules)
    {acc : GDetailedTrace Sig} (hacc : normalDeduction D acc) {v : Sig.GTerm}
    (hv : registry.theory.normTerm v = v) {t : GState Sig} (hKD : GFact.KD v ∈ t.persistent) :
    ∃ t', Extends registry D acc t [coerceStep registry v] t' ∧ GFact.KU v ∈ t'.persistent := by
  obtain ⟨t', htr, hle, hKU⟩ := coerceStep_fires hco hv hKD
  have hout : OutsideTheory D (coerceStep registry v) := outsideTheory_of_coerce rfl
  refine ⟨t', Extends.single hacc htr hle hout.normal (fun a _ g _ _ hb => ?_)
    (coerce_label_isKU rfl), hKU⟩
  exact absurd hb coerce_ne_kdTheoryRule

/-- `coerce v`, unless a step of `acc` concluded `KU v`. -/
def coerceTo (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (acc : GDetailedTrace Sig) (v : Sig.GTerm) :
    GDetailedTrace Sig :=
  if kuConcludedIn acc v then [] else [coerceStep registry v]

/-- **A `coerce` where it is needed**: for a term known after `acc`, `coerceTo` extends every
later run to one with `KU` of it. -/
theorem coerceTo_extends (hco : AttackerRules.coerce Sig ∈ registry.rules)
    {acc : GDetailedTrace Sig} {t : GState Sig} (hacc : GSteps registry initialState acc t)
    {v : Sig.GTerm} (hk : Known t v) {cur : GDetailedTrace Sig} {t₁ : GState Sig}
    (hcur : normalDeduction D cur) (hsub : t.persistent ⊆ t₁.persistent) :
    ∃ t', Extends registry D cur t₁ (coerceTo registry acc v) t' ∧
      GFact.KU v ∈ t'.persistent := by
  unfold coerceTo
  by_cases hku : kuConcludedIn acc v = true
  · rw [ite_eq_left hku]
    exact ⟨t₁, Extends.refl hcur t₁, hsub ((ku_mem_iff hacc).mpr hku)⟩
  · rw [ite_eq_right hku]
    refine Extends.coerce hco hcur (hk.normal hacc) ?_
    rcases hk with h | h
    · exact absurd ((ku_mem_iff hacc).mp h) hku
    · exact hsub h

/-- **A construction extends a run** that has `KU` of its arguments, when it is a normal
application at a theory symbol, to one with `KU` of the application's normal form. -/
theorem Extends.construction {g : Sig.FunSym} {hg : Sig.isDestructor g = false}
    (hmem : AttackerRules.kuApply Sig g hg ∈ registry.rules) {acc : GDetailedTrace Sig}
    (hacc : normalDeduction D acc) {args : List Sig.GTerm} (hlen : args.length = Sig.funArity g)
    {t : GState Sig}
    (hargs : ∀ a ∈ args, GFact.KU (registry.theory.normTerm a) ∈ t.persistent)
    (hnormal : D.inT g = true → D.normalApp g (args.map registry.theory.normTerm) = true) :
    ∃ t', Extends registry D acc t [kuStep registry g hg args] t' ∧
      GFact.KU (registry.theory.normTerm (.func g args)) ∈ t'.persistent := by
  obtain ⟨t', htr, hle, hKU⟩ := kuStep_fires hmem hlen hargs
  have hrule : (kuStep registry g hg args).lawfulRule.rule =
      AttackerRules.kuApplyRule Sig g := rfl
  refine ⟨t', Extends.single hacc htr hle ⟨fun g' hg' hr => ?_, fun g' i _ _ hr => ?_⟩
    (fun a _ g' _ _ hb => ?_) (construction_label_isKU hrule), hKU⟩
  · obtain rfl : g = g' := kuApplyRule_inj (hrule.symm.trans hr)
    change D.normalApp g ((constructionArgs (argVal args) g).map registry.theory.normTerm) = true
    rw [constructionArgs_argVal hlen]
    exact hnormal hg'
  · exact absurd (hrule.symm.trans hr).symm kdTheoryRule_ne_kuApplyRule
  · exact absurd (hrule.symm.trans hb).symm kdTheoryRule_ne_kuApplyRule

/-- **A deconstruction extends a run** that has its premises, when the theory admits it and it
follows every earlier step: at the first position, no deconstruction at a symbol it does not
follow concluded the `KD` it reads.  The run then has `KD` of the application's normal form. -/
theorem Extends.deconstruction {g : Sig.FunSym} {i : Nat} {hg : Sig.isDestructor g = false}
    (hmem : AttackerRules.kdTheory Sig g i hg ∈ registry.rules) {acc : GDetailedTrace Sig}
    (hacc : normalDeduction D acc) {args : List Sig.GTerm} (hlen : args.length = Sig.funArity g)
    (hi : i < Sig.funArity g) {t : GState Sig}
    (hargs : ∀ k (hk : k < args.length),
      (if k = i then GFact.KD (registry.theory.normTerm args[k])
        else GFact.KU (registry.theory.normTerm args[k])) ∈ t.persistent)
    (hadmits : D.admits g i (registry.theory.normTerm (argVal args ⟨i⟩))
      (((List.range (Sig.funArity g)).erase i).map fun k =>
        registry.theory.normTerm (argVal args ⟨k⟩)) = true)
    (hnf : i = 0 → ∀ p ∈ D.notFollows, p.2 = g → ∀ a ∈ acc,
      a.lawfulRule.rule = AttackerRules.kdTheoryRule Sig p.1 0 →
        GFact.KD (registry.theory.normTerm (argVal args ⟨0⟩)) ∉ a.conclusion) :
    ∃ t', Extends registry D acc t [deconstructionStep registry g i hg args] t' ∧
      GFact.KD (registry.theory.normTerm (.func g args)) ∈ t'.persistent := by
  obtain ⟨t', htr, hle, hKD⟩ := deconstructionStep_fires hmem hlen hargs
  have hrule : (deconstructionStep registry g i hg args).lawfulRule.rule =
      AttackerRules.kdTheoryRule Sig g i := rfl
  refine ⟨t', Extends.single hacc htr hle ⟨fun g' _ hr => ?_, fun g' i' _ _ hr => ?_⟩
    (fun a ha p hp hra hb => ?_) (by simp [deconstructionStep, kdTheoryStep_label]), hKD⟩
  · exact absurd (hrule.symm.trans hr) kdTheoryRule_ne_kuApplyRule
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi (hrule.symm.trans hr)
    exact hadmits
  · obtain ⟨rfl, rfl⟩ := kdTheoryRule_inj hi (hrule.symm.trans hb)
    exact hnf rfl p hp rfl a ha hra

end Extend

/-! ## A run that derives nothing twice -/

section Once

/-- **The run derives no knowledge twice**: no step derives a `KU` or a `KD` fact that an
earlier step concluded (the merges of both kinds, `MergedBy`). -/
def DerivedOnce (dt : GDetailedTrace Sig) : Prop :=
  MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt

theorem derivedOnce_nil : DerivedOnce ([] : GDetailedTrace Sig) :=
  ⟨List.Pairwise.nil, List.Pairwise.nil⟩

/-- The step derives a `KU` or a `KD` fact that a step of `acc` concluded. -/
def rederives (acc : GDetailedTrace Sig) (st : GStep Sig) : Bool :=
  mergeRedundant GFact.isKU acc st || mergeRedundant GFact.isKD acc st

/-- **Append the steps of a block that derive nothing known**: a step that derives a `KU` or a
`KD` fact which an earlier step concluded, of the run or of the block, is left out. -/
def appendNew (acc blk : GDetailedTrace Sig) : GDetailedTrace Sig :=
  blk.foldl (fun acc st => if rederives acc st then acc else acc ++ [st]) acc

@[simp] theorem appendNew_nil (acc : GDetailedTrace Sig) : appendNew acc [] = acc := rfl

theorem appendNew_snoc (acc blk : GDetailedTrace Sig) (st : GStep Sig) :
    appendNew acc (blk ++ [st]) =
      if rederives (appendNew acc blk) st then appendNew acc blk
      else appendNew acc blk ++ [st] := by
  unfold appendNew
  rw [List.foldl_append]
  rfl

/-- What is appended is a sublist of the block. -/
theorem appendNew_eq (acc blk : GDetailedTrace Sig) :
    ∃ kept, List.Sublist kept blk ∧ appendNew acc blk = acc ++ kept := by
  induction blk using List.reverseRecOn with
  | nil => exact ⟨[], List.Sublist.refl _, by simp⟩
  | append_singleton blk st ih =>
      obtain ⟨kept, hsub, heq⟩ := ih
      rw [appendNew_snoc]
      split
      · exact ⟨kept, hsub.trans (List.sublist_append_left _ _), heq⟩
      · exact ⟨kept ++ [st], hsub.append (List.Sublist.refl _), by rw [heq, List.append_assoc]⟩

theorem appendNew_sublist (acc blk : GDetailedTrace Sig) :
    List.Sublist (appendNew acc blk) (acc ++ blk) := by
  obtain ⟨kept, hsub, heq⟩ := appendNew_eq acc blk
  rw [heq]
  exact (List.Sublist.refl acc).append hsub

/-- A redundant step derives a `KU` or a `KD` fact that a step before it concluded. -/
theorem of_rederives {acc : GDetailedTrace Sig} {st : GStep Sig} (h : rederives acc st = true) :
    ∃ f, f.isPersistent = true ∧ st.Derives f ∧ ∃ a ∈ acc, f ∈ a.conclusion := by
  rw [rederives, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨f, hP, hd, ha⟩ := of_mergeRedundant _ h
    exact ⟨f, GFact.isPersistent_of_isKU hP, hd, ha⟩
  · obtain ⟨f, hP, hd, ha⟩ := of_mergeRedundant _ h
    exact ⟨f, GFact.isPersistent_of_isKD hP, hd, ha⟩

/-- **Appending so derives nothing twice.** -/
theorem DerivedOnce.appendNew {acc : GDetailedTrace Sig} (h : DerivedOnce acc)
    (blk : GDetailedTrace Sig) : DerivedOnce (appendNew acc blk) := by
  induction blk using List.reverseRecOn with
  | nil => exact h
  | append_singleton blk st ih =>
      rw [appendNew_snoc]
      by_cases hr : rederives (Tamalean.Metatheory.appendNew acc blk) st = true
      · rw [ite_eq_left hr]; exact ih
      · rw [ite_eq_right hr]
        simp only [rederives, Bool.or_eq_true, not_or, Bool.not_eq_true] at hr
        have key : ∀ P : GFact Sig → Bool,
            mergeRedundant P (Tamalean.Metatheory.appendNew acc blk) st = false →
            MergedBy P (Tamalean.Metatheory.appendNew acc blk) →
            MergedBy P (Tamalean.Metatheory.appendNew acc blk ++ [st]) := by
          intro P hP hm
          unfold MergedBy PairwiseOrdered
          rw [List.pairwise_append]
          refine ⟨hm, by simp, fun a ha b hb f hf hPf hd hfa => ?_⟩
          rw [List.mem_singleton] at hb
          subst hb
          have : mergeRedundant P (Tamalean.Metatheory.appendNew acc blk) b = true := by
            simp only [mergeRedundant, decide_eq_true_eq]
            exact ⟨f, hf, hPf, hd, a, ha, hfa⟩
          rw [hP] at this
          cases this
        exact ⟨key _ hr.1 ih.1, key _ hr.2 ih.2⟩

section Run

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The block still runs**: what is appended runs from the run's end, to a state that offers
at least what the whole block leads to. -/
theorem appendNew_runs {acc blk : GDetailedTrace Sig} {t t' : GState Sig}
    (hacc : GSteps registry initialState acc t) (hblk : GSteps registry t blk t') :
    ∃ u, GSteps registry initialState (appendNew acc blk) u ∧ t'.Le u := by
  induction hblk with
  | refl => exact ⟨t, hacc, .refl t⟩
  | @ext _ _ blk st _ hlast ih =>
      obtain ⟨u, hu, hle⟩ := ih
      rw [appendNew_snoc]
      by_cases hr : rederives (appendNew acc blk) st = true
      · rw [ite_eq_left hr]
        obtain ⟨f, hp, ⟨-, hall, -⟩, a, ha, hfa⟩ := of_rederives hr
        obtain ⟨u', hu', hle'⟩ := hlast.mono hle
        refine ⟨u, hu, hle'.trans (hu'.le_of_concluded fun g hg => ?_)⟩
        rw [hall g hg]
        exact ⟨hp, hu.concluded_mem ha hfa hp⟩
      · rw [ite_eq_right hr]
        obtain ⟨u', hu', hle'⟩ := hlast.mono hle
        exact ⟨u', .ext hu hu', hle'⟩

end Run

/-- **The labels of what is appended** are the block's, once `KU` actions and silent steps are
dropped: a step left out logs only `KU`. -/
theorem kuFreeLabels_appendNew (acc blk : GDetailedTrace Sig) :
    (appendNew acc blk).kuFreeLabels = acc.kuFreeLabels ++ blk.kuFreeLabels := by
  induction blk using List.reverseRecOn with
  | nil => simp
  | append_singleton blk st ih =>
      rw [appendNew_snoc, GDetailedTrace.kuFreeLabels_append, ← List.append_assoc, ← ih]
      by_cases hr : rederives (appendNew acc blk) st = true
      · rw [ite_eq_left hr]
        obtain ⟨f, -, ⟨-, -, hlab⟩, -⟩ := of_rederives hr
        rw [GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab, List.append_nil]
      · rw [ite_eq_right hr, GDetailedTrace.kuFreeLabels_append]

end Once

/-- A persistent fact of the state a prefix of a run reaches is in the state the run reaches. -/
theorem GSteps.persistent_of_take {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t) {j : Nat} {s₁ : GState Sig}
    (hpre : GSteps registry initialState (acc.take j) s₁) {f : GFact Sig}
    (hf : f ∈ s₁.persistent) (hp : f.isPersistent = true) : f ∈ t.persistent := by
  obtain ⟨st, hst, hc⟩ :=
    DeconstructionFirst.concluded_of_mem hpre (GState.mem_def.mpr (.inr hf))
  exact hacc.concluded_mem (List.mem_of_mem_take hst) hc hp

/-! ## How a term known only by construction was built -/

section KuOnlyOf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **A term known only by construction** (`KU` of it is in the state, `KD` of it is not), in a
registry of the default shape, is a public name, a fresh name, or the conclusion of a construction
step of the run, whose arguments are therefore known by construction.  A `coerce` would have read
`KD` of it. -/
theorem ku_only_cases_of
    (hsplit : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions)
    (hpay : registry.freshPayloadCheck = true) {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {u : Sig.GTerm}
    (hku : GFact.KU u ∈ t.persistent) (hkd : GFact.KD u ∉ t.persistent) :
    (∃ c, u = .const c) ∨ (∃ n, u = .fresh n) ∨
      ∃ st ∈ acc, ∃ g, Sig.isDestructor g = false ∧
        st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g ∧ st.theory = registry.theory ∧
        u = registry.theory.normTerm (.func g (constructionArgs st.valuation g)) ∧
        ∀ k < Sig.funArity g,
          GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent := by
  obtain ⟨axioms, ps, thys, unions, hs⟩ := hsplit
  induction acc using List.reverseRecOn generalizing t with
  | nil => rw [hacc.nil_inv] at hku; simp at hku
  | append_singleton dt ra ih =>
      obtain ⟨s₁, hdt, hra⟩ := hacc.snoc_inv
      have hth : ra.theory = registry.theory := hra.theory_eq
      rcases hra.persistent_origin hku with hku₁ | hc
      · rcases ih hdt hku₁ (fun h => hkd (hra.persistent_subset h)) with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · obtain ⟨st, hst, g, hgd, hr, hT, hu, hprem⟩ := h
          exact .inr (.inr ⟨st, List.mem_append_left _ hst, g, hgd, hr, hT, hu,
            fun k hk => hra.persistent_subset (hprem k hk)⟩)
      · rcases ku_producer hs hra.rule_mem hc with hco | hp | hgf | ⟨g, hgd, hr⟩
        · -- a `coerce` reads `KD` of the term
          exfalso
          rw [coerce_mem_conclusion hco, GFact.KU.injEq] at hc
          subst hc
          exact hkd (hra.persistent_subset (hra.persistent_premise (coerce_mem_premise hco) rfl))
        · -- `pub`: a constant
          refine .inl ?_
          have := AttackerRules.pub_concludes_const (dt := [ra]) (p := 0) (by simp) hp hc hra.side
          rcases u with e | _ | c | ⟨_, _⟩
          · exact e.elim
          · simp [GTerm.IsConst] at this
          · exact ⟨c, rfl⟩
          · simp [GTerm.IsConst] at this
        · -- `gen_fresh`: a fresh name
          refine .inr (.inl ?_)
          have hFr := AttackerRules.genFresh_consumes_fresh (dt := [ra]) (p := 0) (by simp) hgf hc
          have hFrs : GFact.Fr u ∈ s₁ := hra.premise_avail _ (Multiset.mem_of_mem_filter hFr)
          have := reachable_Fr_isFresh registry hpay (dt := dt) (i := dt.length)
            (by rwa [List.take_length]) hFrs
          rcases u with e | n | _ | ⟨_, _⟩
          · exact e.elim
          · exact ⟨n, rfl⟩
          · simp [GTerm.IsFresh] at this
          · simp [GTerm.IsFresh] at this
        · -- a construction: its arguments were known by construction
          refine .inr (.inr ⟨ra, by simp, g, hgd, hr, hth, ?_, fun k hk => ?_⟩)
          · rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hc
            exact hc
          · have := construction_mem_premise hr hk
            rw [hth] at this
            exact hra.persistent_subset (hra.persistent_premise this rfl)

end KuOnlyOf

section KuOnly

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hn : NormalConstruction.Requirements registry)
include hn

/-- **A term known only by construction**: `ku_only_cases_of`. -/
theorem ku_only_cases {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {u : Sig.GTerm}
    (hku : GFact.KU u ∈ t.persistent) (hkd : GFact.KD u ∉ t.persistent) :
    (∃ c, u = .const c) ∨ (∃ n, u = .fresh n) ∨
      ∃ st ∈ acc, ∃ g, Sig.isDestructor g = false ∧
        st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g ∧ st.theory = registry.theory ∧
        u = registry.theory.normTerm (.func g (constructionArgs st.valuation g)) ∧
        ∀ k < Sig.funArity g,
          GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent :=
  ku_only_cases_of hn.split hn.payload hacc hku hkd

/-- **A term on the theory's layer known only by construction** was concluded by a construction
at a theory symbol, whose arguments are known by construction: the other constructors keep
their root off the layer. -/
theorem ku_only_onLayer {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) {u : Sig.GTerm}
    (hku : GFact.KU u ∈ t.persistent) (hkd : GFact.KD u ∉ t.persistent)
    (hl : onLayer hn.inT u = true) :
    ∃ st ∈ acc, ∃ g, hn.inT g = true ∧
      st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g ∧ st.theory = registry.theory ∧
      u = registry.theory.normTerm (.func g (constructionArgs st.valuation g)) ∧
      ∀ k < Sig.funArity g,
        GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ t.persistent := by
  rcases ku_only_cases hn hacc hku hkd with ⟨c, rfl⟩ | ⟨n, rfl⟩ | ⟨st, hst, g, hgd, hr, hT, hu, hp⟩
  · cases hl
  · cases hl
  · cases hgT : hn.inT g with
    | true => exact ⟨st, hst, g, hgT, hr, hT, hu, hp⟩
    | false =>
        rw [hu, (hn.roots g hgd hgT _).1] at hl
        cases hl

/-- **An application of an argument-wise symbol known only by construction** was built from its
arguments by that symbol's construction rule, on a run whose constructions at theory symbols
conclude terms on the layer: the arguments are known by construction. -/
theorem ku_only_argwise {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t)
    (hcrit : normalConstructionCriterion hn.inT acc) {f : Sig.FunSym} {as : List Sig.GTerm}
    (hku : GFact.KU (.func f as) ∈ t.persistent) (hkd : GFact.KD (.func f as) ∉ t.persistent)
    (hf : registry.theory.argwise f = true) : ∀ a ∈ as, GFact.KU a ∈ t.persistent := by
  rcases ku_only_cases hn hacc hku hkd with ⟨c, h⟩ | ⟨n, h⟩ | ⟨st, hst, g, hgd, hr, hT, hu, hp⟩
  · cases h
  · cases h
  · cases hgT : hn.inT g with
    | true =>
        exfalso
        have hon := hcrit st hst g hgT hr (.func f as) (by
          rw [construction_mem_conclusion hr, hT, ← hu])
        have := hn.not_argwise (g := f) hon
        rw [hf] at this
        cases this
    | false =>
        obtain rfl : g = f := (hn.roots g hgd hgT _).2 f hf as hu.symm
        rw [registry.theory.argwise_sound g hf, GTerm.func.injEq] at hu
        intro a ha
        rw [hu.2, constructionArgs, List.map_map, List.mem_map] at ha
        obtain ⟨k, hk, rfl⟩ := ha
        exact hp k (List.mem_range.mp hk)

/-- **An element of a term known by construction** is known by construction, or is an element of
a union that the run knows by deconstruction, on a run whose constructions at theory symbols
conclude terms on the layer. -/
theorem ku_only_union {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t)
    (hcrit : normalConstructionCriterion hn.inT acc) {u : Sig.FunSym}
    (har : Sig.funArity u = 2) (huT : hn.inT u = false)
    (hhead : ∀ g, Sig.isDestructor g = false → hn.inT g = false → ∀ vs : List Sig.GTerm,
      Spine.IsApp u (registry.theory.normTerm (.func g vs)) → g = u)
    (hperm : ∀ x y : Sig.GTerm, (AC.bag u (registry.theory.normTerm (.func u [x, y]))).Perm
      (AC.bag u (registry.theory.normTerm x) ++ AC.bag u (registry.theory.normTerm y)))
    {w : Sig.GTerm} (hku : GFact.KU w ∈ t.persistent) :
    ∀ e ∈ AC.bag u w, GFact.KU e ∈ t.persistent ∨
      ∃ z, Spine.IsApp u z ∧ GFact.KD z ∈ t.persistent ∧ e ∈ AC.bag u z := by
  suffices h : ∀ n (w : Sig.GTerm), (AC.bag u w).length ≤ n →
      GFact.KU w ∈ t.persistent → ∀ e ∈ AC.bag u w, GFact.KU e ∈ t.persistent ∨
        ∃ z, Spine.IsApp u z ∧ GFact.KD z ∈ t.persistent ∧ e ∈ AC.bag u z from
    h _ w le_rfl hku
  intro n
  induction n with
  | zero => intro w hlen; simp [AC.bag] at hlen
  | succ n ih =>
    intro w hlen hku e he
    by_cases hw : Spine.IsApp u w
    swap
    · rw [AC.bag_of_not_app u hw, List.mem_singleton] at he
      exact .inl (he ▸ hku)
    by_cases hkd : GFact.KD w ∈ t.persistent
    · exact .inr ⟨w, hw, hkd, he⟩
    obtain ⟨a, b, rfl⟩ := hw
    rcases ku_only_cases hn hacc hku hkd with ⟨c, h⟩ | ⟨m, h⟩ | ⟨st, hst, g, hgd, hr, hT, hwu, hp⟩
    · cases h
    · cases h
    cases hgT : hn.inT g with
    | true =>
        -- a construction at a theory symbol concludes a term on the layer, which a union is not
        have hon := hcrit st hst g hgT hr _ (by rw [construction_mem_conclusion hr, hT, ← hwu])
        simp [onLayer, huT] at hon
    | false =>
        -- a construction at `u`, from two arguments with fewer elements each
        obtain rfl : g = u := hhead g hgd hgT _ (by rw [← hwu]; exact ⟨a, b, rfl⟩)
        have hargs : constructionArgs st.valuation g = [st.valuation ⟨0⟩, st.valuation ⟨1⟩] := by
          simp [constructionArgs, har, List.range_succ]
        rw [hargs] at hwu
        have hp' := (hperm (st.valuation ⟨0⟩) (st.valuation ⟨1⟩)).length_eq
        rw [← hwu, List.length_append] at hp'
        have hpos : ∀ v : Sig.GTerm, 0 < (AC.bag g v).length := fun v => by simp [AC.bag]
        have part : ∀ k < 2, (AC.bag g (registry.theory.normTerm (st.valuation ⟨k⟩))).length ≤ n →
            ∀ e ∈ AC.bag g (registry.theory.normTerm (st.valuation ⟨k⟩)),
              GFact.KU e ∈ t.persistent ∨
                ∃ z, Spine.IsApp g z ∧ GFact.KD z ∈ t.persistent ∧ e ∈ AC.bag g z := by
          intro k hk hlk e he
          exact ih _ hlk (hp k (by rw [har]; exact hk)) e he
        have he' := (hperm (st.valuation ⟨0⟩) (st.valuation ⟨1⟩)).mem_iff.mp (hwu ▸ he)
        have h₀ := hpos (registry.theory.normTerm (st.valuation ⟨0⟩))
        have h₁ := hpos (registry.theory.normTerm (st.valuation ⟨1⟩))
        rcases List.mem_append.mp he' with he' | he'
        · exact part 0 (by omega) (by omega) e he'
        · exact part 1 (by omega) (by omega) e he'

end KuOnly

/-! ## What a theory proves, and what a registry must satisfy -/

/-- What `TheoryClosure.spec` states of the block `block`. -/
abbrev TheoryClosure.Spec (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig) : Prop :=
  ∀ {acc : GDetailedTrace Sig} {t : GState Sig} {g : Sig.FunSym} {args : List Sig.GTerm},
    GSteps registry initialState acc t → normalDeduction D acc → DerivedOnce acc →
    D.inT g = true → args.length = Sig.funArity g →
    (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
    ¬ Known t (registry.theory.normTerm (.func g args)) →
    ∃ t', Extends registry D acc t (block acc g args) t' ∧
      Known t' (registry.theory.normTerm (.func g args))

/-- **The closure of the known terms under a theory's symbols**: what a theory proves for its
criterion's elimination.  From a run that meets the criterion and derives nothing twice, in
which the normal arguments of an application of a theory symbol are known and the application's
normal form is not, `block` extends the run to one in which it is. -/
structure TheoryClosure (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig) : Type where
  /-- A block exists, with `Spec`. -/
  exists_block : ∃ block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig,
    TheoryClosure.Spec registry D block

/-- The block, from the run so far, the symbol and its normal arguments, chosen (`exists_block`). -/
noncomputable def TheoryClosure.block {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    (c : TheoryClosure registry D) :
    GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig :=
  Classical.choose c.exists_block

/-- What `TheoryClosure.block` does. -/
theorem TheoryClosure.spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : TheoryDeduction Sig}
    (c : TheoryClosure registry D) :
    TheoryClosure.Spec registry D c.block :=
  Classical.choose_spec c.exists_block

namespace NormalDeduction
open Tamalean.Engine.NormalDeduction

/-- **The walk down a destruction's carrier is closed**, from the `KD` premise `p` of a
destruction with `KU` premises `keys` and conclusion `KD ρ`: `p` is an application of an
argument-wise symbol, and the first argument `q` of `p` on the path to `ρ` is `ρ`; or `ρ` is
among the `KU` premises of the rule one level down (`keys` and the other arguments of `p`); or
a rule of the registry that is no deconstruction rule of a theory symbol covers the rule one
level down, and the walk is closed from `q`.  A carrier known only by construction was built
from its arguments by its head's rule, so the conclusion's term is known, or the covering rule
concludes it from an argument the attacker has as `KD`.  It is `DeconstructionFirst.walkClosed`
for a normalizer that is argument-wise on the path only. -/
def walkOk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (inT : Sig.FunSym → Bool) (ρ : Sig.GTermPattern) :
    Nat → Sig.GTermPattern → List Sig.GTermPattern → Bool
  | 0, _, _ => false
  | n + 1, p, keys =>
      match p with
      | .func f cs =>
          registry.theory.argwise f &&
            match cs.findIdx? (ρ.occursIn ·) with
            | some i =>
                match cs[i]? with
                | some q =>
                    decide (q = ρ) || (keys ++ cs.eraseIdx i).contains ρ ||
                      match coverRule? registry.rules q (keys ++ cs.eraseIdx i) ρ with
                      | some lr =>
                          (theoryDeconstruction? inT lr.rule).isNone &&
                            walkOk registry inT ρ n q (keys ++ cs.eraseIdx i)
                      | none => false
                | none => false
            | none => false
      | _ => false

/-- One level of a closed walk. -/
theorem walkOk_succ {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {inT : Sig.FunSym → Bool}
    {ρ p : Sig.GTermPattern} {n : Nat} {keys : List Sig.GTermPattern}
    (h : walkOk registry inT ρ (n + 1) p keys = true) :
    ∃ f cs i q, p = .func f cs ∧ registry.theory.argwise f = true ∧
      cs.findIdx? (ρ.occursIn ·) = some i ∧ cs[i]? = some q ∧
      (q = ρ ∨ (keys ++ cs.eraseIdx i).contains ρ = true ∨
        ∃ lr, coverRule? registry.rules q (keys ++ cs.eraseIdx i) ρ = some lr ∧
          (theoryDeconstruction? inT lr.rule).isNone = true ∧
          walkOk registry inT ρ n q (keys ++ cs.eraseIdx i) = true) := by
  unfold walkOk at h
  split at h
  · rename_i f cs
    rw [Bool.and_eq_true] at h
    obtain ⟨hf, h⟩ := h
    split at h
    · rename_i i hi
      split at h
      · rename_i q hq
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        refine ⟨f, cs, i, q, rfl, hf, hi, hq, ?_⟩
        rcases h with (h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · split at h
          · rename_i lr hlr
            rw [Bool.and_eq_true] at h
            exact .inr (.inr ⟨lr, hlr, h.1, h.2⟩)
          · cases h
      · cases h
    · cases h
  · cases h

/-- **What the criterion needs of a rule that reads `KD`**: it is `coerce`,
a destruction that concludes its own `KD` premise (which the criterion's elimination keeps where
the run has the premise as `KD`, and skips where it has it as `KU`: the conclusion is then known),
a deconstruction rule of a theory symbol, or a destruction whose walk is closed. -/
def readerOkB (registry : GRuleRegistry Sig) [RegistryCarrier registry] (inT : Sig.FunSym → Bool)
    (lr : GLawfulProtocolRule Sig) : Bool :=
  !readsKD lr.rule || decide (lr = AttackerRules.coerce Sig) ||
    match destruction? lr.rule with
    | some (c, keys, ρ) =>
        decide (c = ρ) || (theoryDeconstruction? inT lr.rule).isSome ||
          walkOk registry inT ρ walkFuel c keys
    | none => false

/-- **A theory's tests on the patterns of a context**, which the forbidden patterns of its
normal deduction run: each says of a rule, or of patterns, that no instance passes the test of
`D`, under every valuation that values the terms `sorted` accepts as fresh names or public
constants (the terms a context sorts are such).  Data, with the proofs that it is sound; a
theory that tests nothing supplies `PatternTests.none`. -/
structure PatternTests (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig) where
  /-- The deconstruction rule of the symbol at this position has no admitted instance. -/
  never : Sig.FunSym → Nat → Bool
  /-- No instance of the pattern is admitted as the `KD` premise of the deconstruction rule of
  the symbol at this position. -/
  unadmitted : Sig.FunSym → Nat → (Sig.GTermPattern → Bool) → Sig.GTermPattern → Bool
  /-- No instance of the application of the symbol to these patterns is a normal application. -/
  cancels : Sig.FunSym → (Sig.GTermPattern → Bool) → List Sig.GTermPattern → Bool
  /-- No instance of the pattern is the normal form of a normal application of the symbol. -/
  cancelsTo : Sig.FunSym → (Sig.GTermPattern → Bool) → Sig.GTermPattern → Bool
  never_sound : ∀ {g i}, never g i = true → ∀ t keys, D.admits g i t keys = false
  unadmitted_sound : ∀ {g i sorted p} {tv : Sig.TermValuation},
    (∀ q, sorted q = true → (registry.theory.normTerm (q.eval tv)).IsFresh ∨
      (registry.theory.normTerm (q.eval tv)).IsConst) →
    unadmitted g i sorted p = true →
    ∀ keys, D.admits g i (registry.theory.normTerm (p.eval tv)) keys = false
  cancels_sound : ∀ {g sorted ps} {tv : Sig.TermValuation},
    (∀ q, sorted q = true → (registry.theory.normTerm (q.eval tv)).IsFresh ∨
      (registry.theory.normTerm (q.eval tv)).IsConst) →
    cancels g sorted ps = true →
    D.normalApp g (ps.map fun p => registry.theory.normTerm (p.eval tv)) = false
  cancelsTo_sound : ∀ {g sorted p} {tv : Sig.TermValuation},
    (∀ q, sorted q = true → (registry.theory.normTerm (q.eval tv)).IsFresh ∨
      (registry.theory.normTerm (q.eval tv)).IsConst) →
    cancelsTo g sorted p = true →
    ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
      (∀ a ∈ args, registry.theory.normTerm a = a) → D.normalApp g args = true →
      registry.theory.normTerm (.func g args) ≠ registry.theory.normTerm (p.eval tv)
  /-- The theory's own forbidden patterns of the criterion.  They read only that every step is
  normal at the theory's symbols, which a union of theories keeps. -/
  more : List (ForbiddenPattern registry
    (StepLocal fun st => NormalApplication D st ∧ AdmittedDeconstruction D st)) := []

/-- The tests that accept nothing. -/
def PatternTests.none (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : TheoryDeduction Sig) :
    PatternTests registry D where
  never := constFalse₂
  unadmitted := constFalse₄
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound h := absurd h Bool.false_ne_true
  unadmitted_sound _ h := absurd h Bool.false_ne_true
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-- **At `g`, an admitted deconstruction reads a term headed by a symbol of `heads g`**, where the
term is normal. -/
def HeadLaw (T : GTheory Sig) (D₀ : TheoryDeduction Sig) (heads : Sig.FunSym → List Sig.FunSym) :
    Prop :=
  ∀ g t keys, T.normTerm t = t → D₀.admits g 0 t keys = true →
    ∃ h args, t = .func h args ∧ h ∈ heads g

/-- **No instance of a pattern `wrongHead` accepts at `heads g` is admitted at `g`**, under a
theory's `HeadLaw`, with the metavariables in `atoms` standing for atoms. -/
theorem wrongHead_sound {T : GTheory Sig} {D₀ : TheoryDeduction Sig}
    {heads : Sig.FunSym → List Sig.FunSym} (law : HeadLaw T D₀ heads) {g : Sig.FunSym}
    {atoms : List TermMetaId} {tv : Sig.TermValuation} {p : Sig.GTermPattern}
    (hat : ∀ m ∈ atoms, Refutation.Checker.IsAtomNorm T (tv m))
    (h : Refutation.Checker.wrongHead T (heads g) atoms p = true) :
    ∀ keys, D₀.admits g 0 (T.normTerm (p.eval tv)) keys = false := by
  intro keys
  rw [Bool.eq_false_iff]
  intro hadm
  obtain ⟨f, args, heq, hf⟩ := law g _ keys (T.normTerm_idempotent _) hadm
  have hm := List.all_eq_true.mp h f hf
  rw [Bool.not_eq_true'] at hm
  exact Refutation.Checker.mayBeHeaded_sound T hat f p hm args heq

/-- **At `g`, an admitted deconstruction rewrites its application**: where the tests admit the
deconstruction at position `i` that reads `t` with the keys `keys`, the application of `g` to its
normal arguments (`t` at position `i`, the keys around it) is not its own normal form.  Tamarin
keeps no deconstruction variant whose conclusion is the application as it stands
(`variantsIntruder`, `ruvariant /= ru`). -/
def AdmitsRewritesAt (T : GTheory Sig) (D : TheoryDeduction Sig) (g : Sig.FunSym) : Prop :=
  D.inT g = true → ∀ (i : Nat) (t : Sig.GTerm) (keys : List Sig.GTerm),
    (∀ a ∈ keys.take i ++ t :: keys.drop i, T.normTerm a = a) → D.admits g i t keys = true →
      T.normTerm (.func g (keys.take i ++ t :: keys.drop i)) ≠
        .func g (keys.take i ++ t :: keys.drop i)

/-- **An atom of the group `G`**: an application of a symbol other than the group's three, at a
head the group does not merge (`SymbolGroup.keyed`), or a name. -/
def GroupAtomT (G : SymbolGroup Sig.toGTermSignature) : Sig.GTerm → Prop
  | .func f _ => f ≠ G.op ∧ G.inv ≠ some f ∧ f ≠ G.unit ∧ G.keyed.contains f = false
  | _ => True

/-- **At the group `G`, no deconstruction of a single atom is admitted**, at the first argument
of its operation or of its inverse: an atom of the group has one part, of which a key cannot both
cancel some and keep some.  Tamarin's deconstruction rules at xor read a sum on top. -/
structure OnePartAt (T : GTheory Sig) (D : TheoryDeduction Sig)
    (G : SymbolGroup Sig.toGTermSignature) : Prop where
  never : ∀ g, (g = G.op ∨ G.inv = some g) → ∀ (t : Sig.GTerm) (keys : List Sig.GTerm),
    T.normTerm t = t → GroupAtomT G t → D.admits g 0 t keys = false

/-- `OnePartAt` reads the tests only at the group's operation and inverse. -/
theorem OnePartAt.of_admits {T : GTheory Sig} {D D' : TheoryDeduction Sig}
    {G : SymbolGroup Sig.toGTermSignature} (h : OnePartAt T D G)
    (hadm : ∀ g, (g = G.op ∨ G.inv = some g) → ∀ t keys,
      D'.admits g 0 t keys = D.admits g 0 t keys) :
    OnePartAt T D' G :=
  ⟨fun g hg t keys ht hat => by rw [hadm g hg]; exact h.never g hg t keys ht hat⟩

/-- `(List.range n).erase i`, for `i < n`: the numbers below `i`, then those above. -/
theorem range_erase_split : ∀ (n i : Nat), i < n →
    (List.range n).erase i = List.range i ++ (List.range (n - i - 1)).map (· + (i + 1))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
      rw [List.range_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · rw [List.erase_append_left _ (List.mem_range.mpr h), range_erase_split n i h]
        have : n + 1 - i - 1 = (n - i - 1) + 1 := by omega
        rw [this, List.range_succ, List.map_append, List.append_assoc]
        simp only [List.map_cons, List.map_nil]
        congr 3
        omega
      · rw [List.erase_append_right _ (by simp), List.erase_cons_head, List.append_nil]
        simp

/-- **A deconstruction's arguments**: its keys at the positions but `i` (`AdmittedDeconstruction`),
with the term it reads put back at `i`, are the arguments at every position. -/
theorem keys_put_back {α : Type} (f : Nat → α) {n i : Nat} (hi : i < n) :
    (((List.range n).erase i).map f).take i ++ f i :: (((List.range n).erase i).map f).drop i =
      (List.range n).map f := by
  rw [range_erase_split n i hi, List.map_append]
  have hl : ((List.range i).map f).length = i := by simp
  rw [List.take_left' hl, List.drop_left' hl]
  conv => rhs; rw [show n = i + 1 + (n - i - 1) by omega, List.range_add, List.range_succ]
  simp [List.map_map, Function.comp_def, Nat.add_comm]

/-- **What the answer to the deconstruction of the union symbol `u` reads**, next to the theory
symbols `inT`: `u` is a binary constructor off the theory, the registry has its deconstruction
rule, no other constructor off the theory has an application that normalizes to a union, and
three laws of the carrier at `u` (`GTheory.UnionCarrier`: `args_normal`, `takeOut`,
`bag_perm`). -/
structure UnionFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (inT : Sig.FunSym → Bool) (u : Sig.FunSym) : Prop where
  isConstructor : Sig.isDestructor u = false
  binary : Sig.funArity u = 2
  offTheory : inT u = false
  deconstruct : AttackerRules.kdUnion Sig u isConstructor binary ∈ registry.rules
  roots : ∀ g, Sig.isDestructor g = false → inT g = false → ∀ vs : List Sig.GTerm,
    Spine.IsApp u (registry.theory.normTerm (.func g vs)) → g = u
  args_normal : ∀ b e : Sig.GTerm, registry.theory.normTerm (.func u [b, e]) = .func u [b, e] →
    registry.theory.normTerm b = b ∧ registry.theory.normTerm e = e
  takeOut : ∀ t e : Sig.GTerm, registry.theory.normTerm t = t → Spine.IsApp u t →
    e ∈ AC.bag u t → registry.theory.normTerm (.func u [e, AC.comb u ((AC.bag u t).erase e)]) = t
  bag_perm : ∀ x y : Sig.GTerm, (AC.bag u (registry.theory.normTerm (.func u [x, y]))).Perm
    (AC.bag u (registry.theory.normTerm x) ++ AC.bag u (registry.theory.normTerm y))

/-- The elements of a term in normal form are in normal form. -/
theorem UnionFacts.elem_normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {inT : Sig.FunSym → Bool} {u : Sig.FunSym} (hU : UnionFacts registry inT u) :
    ∀ z : Sig.GTerm, registry.theory.normTerm z = z → ∀ e ∈ AC.bag u z,
      registry.theory.normTerm e = e := by
  intro z
  induction z using GTerm.inductionOn with
  | func f args ih =>
      intro hz e he
      by_cases happ : Spine.IsApp u (.func f args)
      · obtain ⟨b, c, hbc⟩ := happ
        injection hbc with hf hargs
        subst hf hargs
        obtain ⟨hb, hc⟩ := hU.args_normal b c hz
        rw [bag_union, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact ih b (by simp) hb e he
        · exact hc
      · rw [AC.bag_of_not_app u happ, List.mem_singleton] at he
        exact he ▸ hz
  | fresh n =>
      intro hz e he
      rw [AC.bag_of_not_app u (Spine.not_expApp_fresh n), List.mem_singleton] at he
      exact he ▸ hz
  | const c =>
      intro hz e he
      rw [AC.bag_of_not_app u (Spine.not_expApp_const c), List.mem_singleton] at he
      exact he ▸ hz

/-- **A registry's evidence that it passes the criterion's requirements**:

* the theory's tests (`deduction`), whose symbols are normal construction's;
* normal construction's requirements for those symbols (`split`, `ok`, `layer`, `roots`:
  `NormalConstruction.Requirements`, as `normal`);
* every rule that reads `KD` is `coerce`, a deconstruction rule of a theory
  symbol or a destruction whose walk is closed (`readers`, `walkOk`, decided by the kernel);
* the pairs at which a symbol does not follow another are of theory symbols with an argument
  (`notFollows`, decided by the kernel);
* a normal application at a theory symbol concludes a term on the theory's layer (`onLayer`),
  proved once per theory;
* the theory's closure (`closure`);
* the theory admits no deconstruction at the second argument of a commutative theory symbol
  (`commutative`), so that the elimination of the criterion on those rules
  (`CommutativeDeconstruction`) changes no step at a theory symbol;
* the theory's tests on the patterns of a context (`patterns`), for the criterion's forbidden
  patterns;
* the theory symbols at which a normal application is its own normal form, with its arguments
  as they stand (`irreducibleAt`), whose construction nodes the checker marks irreducible
  (`Reduction.constructionNormal`); none by default;
* the theory symbols at which a normal application is its own normal form up to the arrangement
  of AC factors (`irreducibleACAt`): its normal form is its canonical arrangement
  (`GTheory.acCanon`), whose construction nodes the checker marks irreducible up to that
  arrangement (`Constraint.irreducibleAC`); none by default;
* the theory symbols at which an admitted deconstruction rewrites its application (`rewrites`,
  `AdmitsRewritesAt`), at which the criterion's pattern `kdTrivial` closes a deconstruction whose
  application is its own normal form; none by default;
* the groups the carrier records at which no deconstruction of a single atom is admitted
  (`onePart`, `OnePartAt`), at which the criterion's pattern `kdOnePart` closes a deconstruction
  whose received term is an atom; none by default. -/
structure Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Type where
  deduction : TheoryDeduction Sig
  split : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions
  ok : NormalConstruction.okB registry deduction.inT = true
  layer : registry.theory.LayerAtomsLaw deduction.inT
  roots : registry.theory.OffLayerRoots deduction.inT
  readers : registry.rules.all (readerOkB registry deduction.inT) = true
  notFollows : deduction.notFollows.all (fun p => (deduction.inT p.1 && decide (0 < Sig.funArity p.1))
    && (deduction.inT p.2 && decide (0 < Sig.funArity p.2))) = true
  onLayer : ∀ (g : Sig.FunSym) (args : List Sig.GTerm), deduction.inT g = true →
    args.length = Sig.funArity g → (∀ a ∈ args, registry.theory.normTerm a = a) →
    deduction.normalApp g args = true →
    Tamalean.Engine.onLayer deduction.inT (registry.theory.normTerm (.func g args)) = true
  closure : TheoryClosure registry deduction
  commutative : ∀ g ∈ registry.theory.commutative, deduction.inT g = true →
    ∀ t keys, deduction.admits g 1 t keys = false
  patterns : PatternTests registry deduction
  irreducibleAt : List Sig.FunSym := []
  irreducibleAt_sound : ∀ g ∈ irreducibleAt, deduction.inT g = true ∧
      ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
        (∀ a ∈ args, registry.theory.normTerm a = a) → deduction.normalApp g args = true →
          registry.theory.normTerm (.func g args) = .func g args := by
    intro g hg
    cases hg
  irreducibleACAt : List Sig.FunSym := []
  irreducibleACAt_sound : ∀ g ∈ irreducibleACAt, deduction.inT g = true ∧
      ∀ args : List Sig.GTerm, args.length = Sig.funArity g →
        (∀ a ∈ args, registry.theory.normTerm a = a) → deduction.normalApp g args = true →
          registry.theory.normTerm (.func g args) = registry.theory.acCanon (.func g args) := by
    intro g hg
    cases hg
  rewrites : Sig.FunSym → Bool := constFalse
  rewrites_sound : ∀ g, rewrites g = true → AdmitsRewritesAt registry.theory deduction g := by
    intro _ h
    cases h
  onePart : SymbolGroup Sig.toGTermSignature → Bool := constFalse
  onePart_sound : ∀ G, onePart G = true → OnePartAt registry.theory deduction G := by
    intro _ h
    cases h

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (hr : Requirements registry)

/-- Normal construction's requirements, for the theory's symbols. -/
def normal : NormalConstruction.Requirements registry :=
  ⟨hr.deduction.inT, hr.split, hr.ok, hr.layer, hr.roots⟩

theorem notFollows_spec : NotFollowsOk hr.deduction := fun p hp => by
  simpa using List.all_eq_true.mp hr.notFollows p hp

/-- **A rule that reads `KD`** is `coerce`, a destruction that concludes its
own `KD` premise, a deconstruction rule of a theory symbol, or a destruction whose walk is
closed. -/
theorem reader {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules)
    (hrd : readsKD lr.rule = true) :
    lr = AttackerRules.coerce Sig ∨
      ∃ c keys ρ, destruction? lr.rule = some (c, keys, ρ) ∧
        (c = ρ ∨ (theoryDeconstruction? hr.deduction.inT lr.rule).isSome = true ∨
          walkOk registry hr.deduction.inT ρ walkFuel c keys = true) := by
  have h := List.all_eq_true.mp hr.readers lr hmem
  simp only [readerOkB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · rw [h] at hrd; cases hrd
  · exact .inl h
  · refine .inr ?_
    split at h
    · rename_i c keys ρ hd
      exact ⟨c, keys, ρ, hd, by simpa [or_assoc] using h⟩
    · cases h

/-- **The criterion implies normal construction's**: a normal application at a theory symbol
concludes a term on the theory's layer. -/
theorem normalConstruction_of_normalDeduction {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (h : normalDeduction hr.deduction dt) :
    normalConstructionCriterion hr.normal.inT dt := by
  intro st hst g hgT hrule t ht
  have hth : st.theory = registry.theory := by
    obtain ⟨_, hs⟩ := htr
    exact hs.step_theory st hst
  rw [construction_mem_conclusion hrule, hth, GFact.KU.injEq] at ht
  subst ht
  have hn := (h.1 st hst).1 g hgT hrule
  rw [hth] at hn
  have := hr.onLayer g _ hgT (by simp [constructionArgs])
    (fun a ha => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact registry.theory.normTerm_idempotent b) hn
  rwa [registry.theory.normFunc_congr g _ (constructionArgs st.valuation g)
    (by simp [registry.theory.normTerm_idempotent])] at this

end Requirements

/-! ## The answer to the deconstruction of a union -/

section UnionAnswer

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- The union `z` in a fact `KD z`, if it holds `e` among its elements. -/
def holdingKD (u : Sig.FunSym) (e : Sig.GTerm) : GFact Sig → Option Sig.GTerm
  | .KD z => if Refutation.Checker.isUnion u z && (AC.bag u z).contains e then some z else none
  | _ => none

/-- **A union that a step of `acc` concludes `KD` of and that holds `e`**, if any. -/
def unionHolding? (u : Sig.FunSym) (acc : GDetailedTrace Sig) (e : Sig.GTerm) :
    Option Sig.GTerm :=
  (acc.flatMap fun a => a.lawfulRule.rule.conclusions.map (·.evalT a.theory a.valuation)).findSome?
    (holdingKD u e)

/-- **The construction of a union in normal form from the `KU` of its elements**, part by part
with the construction rule at `u` (`unionBuild` starts from their `KD`). -/
def unionConstruct (u : Sig.FunSym) (hu : Sig.isDestructor u = false) :
    Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match args with
      | [b, e] => if f = u then unionConstruct u hu b ++ [kuStep registry u hu [b, e]] else []
      | _ => []
  | _ => []

/-- **The block that gives `KU x`** for `x` in normal form, a part of a union the run knows: each
element of `x` not known by construction is taken out of a union the run has as `KD`
(`unionHolding?`, `takeOutStep`) and coerced, then `x` is built from its elements. -/
def unionAnswer (u : Sig.FunSym) (acc : GDetailedTrace Sig) (x : Sig.GTerm) :
    GDetailedTrace Sig :=
  if hu : Sig.isDestructor u = false then
    if har : Sig.funArity u = 2 then
      (AC.bag u x).flatMap (fun e =>
        if kuConcludedIn acc e then []
        else
          match unionHolding? u acc e with
          | some z => [takeOutStep registry u hu har z e, coerceStep registry e]
          | none => []) ++ unionConstruct registry u hu x
    else []
  else []

variable {registry}

/-- What `unionHolding?` finds, and that it finds one where there is one. -/
theorem unionHolding?_spec {u : Sig.FunSym} {acc : GDetailedTrace Sig} {e : Sig.GTerm} :
    (∀ z, unionHolding? u acc e = some z →
      (∃ a ∈ acc, GFact.KD z ∈ a.conclusion) ∧ Spine.IsApp u z ∧ e ∈ AC.bag u z) ∧
    ((∃ z, (∃ a ∈ acc, GFact.KD z ∈ a.conclusion) ∧ Spine.IsApp u z ∧ e ∈ AC.bag u z) →
      (unionHolding? u acc e).isSome) := by
  have hiff : ∀ (f : GFact Sig) (z : Sig.GTerm), holdingKD u e f = some z ↔
      f = GFact.KD z ∧ Spine.IsApp u z ∧ e ∈ AC.bag u z := by
    intro f z
    cases f <;> simp only [holdingKD, reduceCtorEq, false_and, Option.ite_none_right_eq_some,
      Option.some.injEq, Bool.and_eq_true, Refutation.Checker.isUnion_iff, List.contains_iff_mem,
      GFact.KD.injEq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩
  have hmem : ∀ f, f ∈ (acc.flatMap fun a =>
      a.lawfulRule.rule.conclusions.map (·.evalT a.theory a.valuation)) ↔
      ∃ a ∈ acc, f ∈ a.conclusion := by
    intro f
    simp [GStep.mem_conclusion]
  refine ⟨fun z h => ?_, fun ⟨z, ⟨a, ha, hz⟩, happ, he⟩ => ?_⟩
  · obtain ⟨f, hf, hfz⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨rfl, happ, he⟩ := (hiff f z).mp hfz
    exact ⟨(hmem _).mp hf, happ, he⟩
  · rw [Option.isSome_iff_ne_none]
    intro hn
    have := List.findSome?_eq_none_iff.mp hn _ ((hmem _).mpr ⟨a, ha, hz⟩)
    rw [(hiff _ z).mpr ⟨rfl, happ, he⟩] at this
    cases this

/-- At a union: its first part, then the construction. -/
theorem unionConstruct_union {u : Sig.FunSym} {hu : Sig.isDestructor u = false}
    (b e : Sig.GTerm) :
    unionConstruct registry u hu (.func u [b, e]) =
      unionConstruct registry u hu b ++ [kuStep registry u hu [b, e]] := by
  simp [unionConstruct]

/-- At a term that is no union: nothing. -/
theorem unionConstruct_of_not_app {u : Sig.FunSym} {hu : Sig.isDestructor u = false}
    {x : Sig.GTerm} (h : ¬ Spine.IsApp u x) : unionConstruct registry u hu x = [] := by
  match x with
  | .func f [b, e] =>
      have hf : f ≠ u := by rintro rfl; exact h ⟨b, e, rfl⟩
      simp [unionConstruct, hf]
  | .func _ [] | .func _ [_] | .func _ (_ :: _ :: _ :: _) | .fresh _ | .const _ =>
      simp [unionConstruct]

/-- **A union deconstruction extends a run** that has `KD` of a union in normal form, to one with
`KD` of an element of it. -/
theorem Extends.takeOut {D : TheoryDeduction Sig} {u : Sig.FunSym}
    {hu : Sig.isDestructor u = false} {har : Sig.funArity u = 2}
    (hmem : AttackerRules.kdUnion Sig u hu har ∈ registry.rules) {acc : GDetailedTrace Sig}
    (hacc : normalDeduction D acc) {z e : Sig.GTerm}
    (htake : registry.theory.normTerm (.func u [e, AC.comb u ((AC.bag u z).erase e)]) = z)
    {t : GState Sig} (hKD : GFact.KD z ∈ t.persistent) :
    ∃ t', Extends registry D acc t [takeOutStep registry u hu har z e] t' ∧
      GFact.KD (registry.theory.normTerm e) ∈ t'.persistent := by
  have htr := AttackerRules.kdUnionStep_transition (registry := registry) (x := e)
    (y := AC.comb u ((AC.bag u z).erase e)) hmem (by rw [htake]; exact hKD)
  have hrule := takeOutStep_rule (registry := registry) (hu := hu) (har := har) z e
  refine ⟨_, Extends.single hacc htr ⟨le_rfl, fun _ h => Finset.mem_union_left _ h⟩
    (OutsideTheory.normal ⟨fun g _ hr => ?_, fun g i _ _ hr => ?_⟩)
    (fun _ _ => followsDeconstruction_of_not fun p _ hr => ?_) ?_, ?_⟩
  · exact kuApplyRule_ne_kdUnion g u (hr.symm.trans hrule)
  · exact kdUnionRule_ne_kdTheoryRule (hrule.symm.trans hr)
  · exact kdUnionRule_ne_kdTheoryRule (hrule.symm.trans hr)
  · intro a ha
    rw [takeOutStep_label] at ha
    cases ha
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

variable (hr : Requirements registry) {u : Sig.FunSym} (hU : UnionFacts registry hr.deduction.inT u)
include hr hU

/-- **The construction of a union extends a run** that has `KU` of each of its elements. -/
theorem unionConstruct_extends : ∀ x : Sig.GTerm, registry.theory.normTerm x = x →
    ∀ {acc : GDetailedTrace Sig} {t : GState Sig}, normalDeduction hr.deduction acc →
      (∀ e ∈ AC.bag u x, GFact.KU e ∈ t.persistent) →
      ∃ t', Extends registry hr.deduction acc t (unionConstruct registry u hU.isConstructor x) t' ∧
        GFact.KU x ∈ t'.persistent := by
  intro x
  induction x using GTerm.inductionOn with
  | func f args ih =>
      intro hx acc t hacc hel
      by_cases happ : Spine.IsApp u (.func f args)
      · obtain ⟨b, c, hbc⟩ := happ
        injection hbc with hf hargs
        subst hf hargs
        obtain ⟨hb, hc⟩ := hU.args_normal b c hx
        rw [bag_union] at hel
        obtain ⟨t₁, ext₁, hKUb⟩ := ih b (by simp) hb hacc
          fun e he => hel e (List.mem_append_left _ he)
        obtain ⟨_, _, _, _, hs⟩ := hr.split
        obtain ⟨t₂, ext₂, hKU⟩ := Extends.construction
          (kuApply_mem_of_split hs hU.isConstructor) ext₁.criterion
          (args := [b, c]) (by simp [hU.binary]) (t := t₁)
          (fun a ha => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · rw [hb]; exact hKUb
            · rw [hc]; exact ext₁.le.2 (hel a (by simp)))
          (fun h => absurd h (by rw [hU.offTheory]; decide))
        rw [unionConstruct_union]
        exact ⟨t₂, ext₁.trans ext₂, by rwa [hx] at hKU⟩
      · rw [unionConstruct_of_not_app happ]
        exact ⟨t, Extends.refl hacc t, hel _ (by rw [AC.bag_of_not_app u happ]; simp)⟩
  | fresh n =>
      intro _ acc t hacc hel
      have happ := Spine.not_expApp_fresh (TSig := Sig.toGTermSignature) (exp := u) n
      rw [unionConstruct_of_not_app happ]
      exact ⟨t, Extends.refl hacc t, hel _ (by rw [AC.bag_of_not_app u happ]; simp)⟩
  | const c =>
      intro _ acc t hacc hel
      have happ := Spine.not_expApp_const (TSig := Sig.toGTermSignature) (exp := u) c
      rw [unionConstruct_of_not_app happ]
      exact ⟨t, Extends.refl hacc t, hel _ (by rw [AC.bag_of_not_app u happ]; simp)⟩

/-- **The block extends a run** that knows the union of `x` and `y` by construction, to one with
`KU` of the normal form of `x`. -/
theorem unionAnswer_extends {acc : GDetailedTrace Sig} {t : GState Sig}
    (hacc : GSteps registry initialState acc t) (hcrit : normalDeduction hr.deduction acc)
    {x y : Sig.GTerm} (hku : GFact.KU (registry.theory.normTerm (.func u [x, y])) ∈ t.persistent) :
    ∃ t', Extends registry hr.deduction acc t
        (unionAnswer registry u acc (registry.theory.normTerm x)) t' ∧
      GFact.KU (registry.theory.normTerm x) ∈ t'.persistent := by
  have hperm := hU.bag_perm x y
  have hel := ku_only_union hr.normal hacc
    (hr.normalConstruction_of_normalDeduction ⟨t, hacc⟩ hcrit) hU.binary hU.offTheory hU.roots
    hU.bag_perm hku
  -- each element of `x`: known by construction, or taken out of a union and coerced
  have key : ∀ es : List Sig.GTerm, (∀ e ∈ es, e ∈ AC.bag u (registry.theory.normTerm x)) →
      ∀ {acc' : GDetailedTrace Sig} {t₀ : GState Sig}, normalDeduction hr.deduction acc' →
        t.persistent ⊆ t₀.persistent →
        ∃ t₁, Extends registry hr.deduction acc' t₀ (es.flatMap fun e =>
            if kuConcludedIn acc e then []
            else
              match unionHolding? u acc e with
              | some z => [takeOutStep registry u hU.isConstructor hU.binary z e,
                  coerceStep registry e]
              | none => []) t₁ ∧
          ∀ e ∈ es, GFact.KU e ∈ t₁.persistent := by
    intro es
    induction es with
    | nil => intro _ acc' t₀ hc _; exact ⟨t₀, Extends.refl hc t₀, by simp⟩
    | cons e es ih =>
        intro hes acc' t₀ hc hsub
        have hex := hes e (List.mem_cons_self ..)
        obtain ⟨t₁, ext₁, hKU₁⟩ : ∃ t₁, Extends registry hr.deduction acc' t₀
            (if kuConcludedIn acc e then []
              else
                match unionHolding? u acc e with
                | some z => [takeOutStep registry u hU.isConstructor hU.binary z e,
                    coerceStep registry e]
                | none => []) t₁ ∧ GFact.KU e ∈ t₁.persistent := by
          by_cases hk : kuConcludedIn acc e = true
          · rw [ite_eq_left hk]
            exact ⟨t₀, Extends.refl hc t₀, hsub ((ku_mem_iff hacc).mpr hk)⟩
          · rw [ite_eq_right hk]
            obtain ⟨z, happ, hKDz, hez⟩ :=
              (hel e (hperm.mem_iff.mpr (List.mem_append_left _ hex))).resolve_left
                fun h => hk ((ku_mem_iff hacc).mp h)
            obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp
              (unionHolding?_spec.2 ⟨z, (kd_mem_iff hacc).mp hKDz |> kdConcludedIn_iff.mp,
                happ, hez⟩)
            obtain ⟨⟨a, ha, hKDa⟩, happ', hez'⟩ := unionHolding?_spec.1 z' hz'
            rw [hz']
            have hKDz' : GFact.KD z' ∈ t.persistent := hacc.concluded_mem ha hKDa rfl
            have hz'n := Known.normal hacc (.inr hKDz')
            have hen := hU.elem_normal z' hz'n e hez'
            obtain ⟨t', ext', hKDe⟩ := Extends.takeOut hU.deconstruct hc
              (hU.takeOut z' e hz'n happ' hez') (hsub hKDz')
            rw [hen] at hKDe
            obtain ⟨t₁, ext₁, hKU⟩ := Extends.coerce hr.normal.coerce_mem ext'.criterion hen hKDe
            exact ⟨t₁, ext'.trans ext₁, hKU⟩
        obtain ⟨t₂, ext₂, hall⟩ := ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
          ext₁.criterion (fun _ h => ext₁.le.2 (hsub h))
        refine ⟨t₂, by simpa using ext₁.trans ext₂, fun e' he' => ?_⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact ext₂.le.2 hKU₁
        · exact hall e' he'
  obtain ⟨t₁, ext₁, hKU₁⟩ := key _ (fun _ h => h) hcrit (fun _ h => h)
  obtain ⟨t₂, ext₂, hKU₂⟩ := unionConstruct_extends hr hU _
    (registry.theory.normTerm_idempotent x) ext₁.criterion hKU₁
  unfold unionAnswer
  rw [dite_eq_left hU.isConstructor, dite_eq_left hU.binary]
  exact ⟨t₂, ext₁.trans ext₂, hKU₂⟩

end UnionAnswer

end NormalDeduction

end Tamalean.Metatheory
