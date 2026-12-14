module

public import Tamalean.Core.Proof.Checker.RedundancyBuiltin
public import Tamalean.Core.Normalized.UnionDeconstruction
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound

/-!
# One element out: the union deconstruction concludes an element

Tamarin extends a chain at a union one element at a time.  From `KD(a₁ ++ … ++ aₙ)` the next link
is one instance of the union deconstruction per flattened argument,
`[KD(a₁ ++ … ++ aₙ)] --> [KD(aₖ)]` (`solveChain`, `mkDUnionRule args`, in
`lib/theory/src/Theory/Constraint/Solver/Goals.hs`:307-318).  Each step of a chain at a union
concludes one flattened argument of it.

Tamalean's union deconstruction (`AttackerRules.kdUnionRule`) reads a union and concludes any
non-empty proper sub-multiset of it (`Tamalean/Theories/Multiset/Attacker.lean`).  This file
states Tamarin's chain step as a redundancy criterion for a union symbol `u` of the model's
carrier (`GTheory.UnionCarrier`), on top of pairing and the merges (`UnionElements.below`):

* **The criterion** (`OneElementOut u`): every step of the union deconstruction at `u` concludes
  an element of the union it reads, never a union (`concludesUnion`).
* **The redundancy elimination** (`oneOutEliminate`).  A step that concludes a union `z` from a
  union `w` is answered by its readers, and only `coerce`, `iequality` and the union
  deconstruction read `KD` of a union (`unionReaderOkB`).  The pass (`oneOutInsert`) replaces the
  step by the steps that take each element of `z` out of `w` itself (`takeOutStep`, by the
  carrier's law `GTheory.UnionCarrier.takeOut`).  A union deconstruction that reads `z` concludes
  an element of `z`, which is then known already, or a union of such elements: it goes.  A
  `coerce` of `z` becomes the construction of `z` from its elements (`unionBuild`), each element's
  `KU` derived from its `KD` without coercing a pair; and an `iequality` on `z` goes.  The pass
  logs only `KU` actions in place of what it removes, and the merges run again after it.
* **Composition**: the pass coerces no pair, and the merges run last, so pairing and the merges
  hold after it.  Union elements' elimination, which runs after it, takes the elements of a union
  out one at a time too (`RedundancyUnion.lean`), and fresh names' elimination puts in
  constructions only, so both keep the criterion.

The criteria of a union share their requirements (`UnionElements.Requirements`); this one adds
the check of the rules that read `KD` (`unionReaderOkB`) and the construction rule at `u`.  It is
a condition on single steps, so every prefix of a trace that meets it meets it.

The chain step over the traces the criteria keep reads it: at the union deconstruction it takes
one element out of the chain's start, one case per element, as Tamarin's does
(`checkChainStepR`, `checkChainStepR_extends`; `LIMITATIONS.md`, §3.2).  The criteria's evidence
for the checker carries it (`UnionSplit.oneOut`, `Builtin.unionEvidence_sound`).
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core

open Tamalean.Core.KnowledgeInvariant Tamalean.Core.StandardRegistry
  Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## What the criteria of a union ask of a registry -/

/-- **A rule reads `KD` of a union only where `coerce`, `iequality` and the union deconstruction
at `u` read it**: each `KD` premise of any other rule is an atom or an application of a
constructor other than `u`, whose instances normalize to no union (`GTheory.UnionRoots`).  The
default attacker's destruction rules read applications of the constructors their equations take
apart, and protocol rules read no `KD`. -/
@[expose] def unionReaderOkB (u : Sig.FunSym) (lr : GLawfulProtocolRule Sig) : Bool :=
  decide (lr = AttackerRules.coerce Sig) || decide (lr = AttackerRules.iequality Sig) ||
    decide (lr.rule = AttackerRules.kdUnionRule Sig u) ||
    lr.rule.premises.all fun
      | .KD (.metaVar _) => false
      | .KD (.func g _) => !Sig.isDestructor g && decide (g ≠ u)
      | _ => true

/-- **What the criteria of a union ask of a registry**, for the transparent heads `heads` and
the union symbol `u`, decided once per model: what eager splitting of the heads asks
(`SplitFacts`: the default attacker followed by protocol rules, `Fr` facts that hold fresh names,
a normalizer that brings no argument-wise head to the root), `u` a binary constructor with its
union deconstruction and its construction rule, `coerce`, no transparent head at `u`, the
carrier's law for `u` (`GTheory.UnionCarrier`), and the check that only `coerce`, `iequality`
and the union deconstruction read `KD` of a union (`unionReaderOkB`).  The frontend declares it
for a model over multiset union. -/
structure UnionElements.Requirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (u : Sig.FunSym) : Prop where
  facts : SplitFacts registry
  isConstructor : Sig.isDestructor u = false
  binary : Sig.funArity u = 2
  coerce : AttackerRules.coerce Sig ∈ registry.rules
  deconstruct : AttackerRules.kdUnion Sig u isConstructor binary ∈ registry.rules
  heads_ne : ∀ h ∈ heads, h.f ≠ u
  carrier : registry.theory.UnionCarrier u
  construct : AttackerRules.kuApply Sig u isConstructor ∈ registry.rules
  readers : registry.rules.all (unionReaderOkB u) = true

/-- **What the criteria of a union sit on**: pairing for the transparent heads `heads`, then the
merges of `KU` facts and of `KD` facts.  A model over multiset union has one element out,
union elements and fresh names on top of them (`Builtin.unionCriteria`). -/
@[expose] def UnionElements.below (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) : RedundancyCriteria registry :=
  ((RedundancyCriteria.none.extend (pairingStep registry heads _ fun _ _ _ => trivial)).extend
      (kuMerges registry fun hs h => ⟨trivial, StepLocal.sublist h.2 hs⟩)).extend
    (kdMerges registry fun hs h => ⟨⟨trivial, StepLocal.sublist h.1.2 hs⟩, MergedBy.sublist h.2 hs⟩)

/-- The traces pairing and the merges keep: no `coerce` of a transparent application, and the
merges. -/
theorem UnionElements.below_iff {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {dt : GDetailedTrace Sig} :
    (UnionElements.below registry heads).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt :=
  ⟨fun h => ⟨h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2⟩⟩

/-! ## The criterion -/

/-- The union a step of the union deconstruction at `u` reads: the normal form of the union of
its two parts.  The term it concludes `KD` of is the normal form of the first (`coerceTerm`). -/
@[expose] def unionPremiseTerm (u : Sig.FunSym) (st : GStep Sig) : Sig.GTerm :=
  st.theory.normTerm (.func u [st.valuation ⟨0⟩, st.valuation ⟨1⟩])

/-- **The step concludes a union with the union deconstruction at `u`.** -/
@[expose] def concludesUnion (u : Sig.FunSym) (st : GStep Sig) : Bool :=
  decide (st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u) && isUnion u (coerceTerm st)

/-- **One element out** (Tamarin's chain step at a union, `mkDUnionRule args`): every step of the
union deconstruction at `u` concludes an element of the union it reads, never a union. -/
@[expose] def OneElementOut (u : Sig.FunSym) : GDetailedTrace Sig → Prop :=
  StepLocal fun st => concludesUnion u st = false

instance (u : Sig.FunSym) (dt : GDetailedTrace Sig) : Decidable (OneElementOut u dt) :=
  inferInstanceAs (Decidable (∀ st ∈ dt, concludesUnion u st = false))

section KdUnion

variable {u : Sig.FunSym} {st : GStep Sig}

/-- A step of the union deconstruction reads the union of its two parts… -/
theorem kdUnion_premise (hd : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u) :
    st.premise = {GFact.KD (unionPremiseTerm u st)} := by
  simp [GStep.premise, hd, AttackerRules.kdUnionRule, unionPremiseTerm]

/-- …concludes its first part… -/
theorem kdUnion_conclusion (hd : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u) :
    st.conclusion = {GFact.KD (coerceTerm st)} := by
  simp [GStep.conclusion, hd, AttackerRules.kdUnionRule, coerceTerm]

/-- …and logs nothing. -/
theorem kdUnion_label (hd : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u) :
    st.label = 0 := by
  simp [GStep.label, hd, AttackerRules.kdUnionRule]

/-- A step of another rule concludes no union with the union deconstruction. -/
theorem concludesUnion_of_ne (hd : st.lawfulRule.rule ≠ AttackerRules.kdUnionRule Sig u) :
    concludesUnion u st = false := by
  simp [concludesUnion, hd]

end KdUnion

/-- `coerce` is not the union deconstruction: it concludes a `KU` fact. -/
theorem coerce_ne_kdUnion (u : Sig.FunSym) :
    (AttackerRules.coerce Sig).rule ≠ AttackerRules.kdUnionRule Sig u := by
  intro h
  have := congrArg (·.conclusions) h
  simp [AttackerRules.coerce, AttackerRules.kdUnionRule] at this

/-- `iequality` is not the union deconstruction: it concludes nothing. -/
theorem iequality_ne_kdUnion (u : Sig.FunSym) :
    (AttackerRules.iequality Sig).rule ≠ AttackerRules.kdUnionRule Sig u := by
  intro h
  have := congrArg (·.conclusions) h
  simp [AttackerRules.iequality, AttackerRules.kdUnionRule] at this

/-- `iequality` is not `coerce`: it concludes nothing. -/
theorem iequality_ne_coerce : AttackerRules.iequality Sig ≠ AttackerRules.coerce Sig := by
  intro h
  have := congrArg (·.rule.conclusions) h
  simp [AttackerRules.iequality, AttackerRules.coerce] at this

/-- A construction rule is not the union deconstruction: it concludes a `KU` fact. -/
theorem kuApplyRule_ne_kdUnion (f u : Sig.FunSym) :
    AttackerRules.kuApplyRule Sig f ≠ AttackerRules.kdUnionRule Sig u := by
  intro h
  have := congrArg (·.conclusions) h
  simp [AttackerRules.kuApplyRule, AttackerRules.kdUnionRule] at this

/-! ## Taking an element out of a union -/

section TakeOut

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (u : Sig.FunSym) (hu : Sig.isDestructor u = false)
  (har : Sig.funArity u = 2)

/-- **The union deconstruction at `u` that takes the element `e` out of the union `w`**, as a
step: its other part is the union of the other elements of `w`. -/
@[expose] def takeOutStep (w e : Sig.GTerm) : GStep Sig :=
  AttackerRules.kdUnionStep registry u hu har e (AC.comb u ((AC.bag u w).erase e))

end TakeOut

section TakeOutSpec

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {u : Sig.FunSym} {hu : Sig.isDestructor u = false}
  {har : Sig.funArity u = 2}

/-- The step is one of the union deconstruction. -/
theorem takeOutStep_rule (w e : Sig.GTerm) :
    (takeOutStep registry u hu har w e).lawfulRule.rule = AttackerRules.kdUnionRule Sig u := rfl

/-- It concludes the normal form of the element. -/
theorem coerceTerm_takeOutStep (w e : Sig.GTerm) :
    coerceTerm (takeOutStep registry u hu har w e) = registry.theory.normTerm e := by
  simp [coerceTerm, takeOutStep, AttackerRules.kdUnionStep, AttackerRules.unionVal]

/-- It logs nothing. -/
theorem takeOutStep_label (w e : Sig.GTerm) : (takeOutStep registry u hu har w e).label = 0 :=
  AttackerRules.kdUnionStep_label

/-- It has no linear premise. -/
theorem takeOutStep_noLinearPremise (w e : Sig.GTerm) :
    filterLinear (takeOutStep registry u hu har w e).premise = 0 := by
  rw [takeOutStep, AttackerRules.kdUnionStep_premise]
  simp [filterLinear, Multiset.filter_singleton]

variable (hc : registry.theory.UnionCarrier u) {w e : Sig.GTerm}
  (hw : registry.theory.normTerm w = w)
include hc hw

/-- **It reads the union itself**, when `e` is one of its elements… -/
theorem takeOutStep_premise (happ : Spine.IsApp u w) (he : e ∈ AC.bag u w) :
    (takeOutStep registry u hu har w e).premise = {GFact.KD w} := by
  rw [takeOutStep, AttackerRules.kdUnionStep_premise, hc.takeOut w e hw happ he]

/-- …and concludes the element. -/
theorem takeOutStep_conclusion (he : e ∈ AC.bag u w) :
    (takeOutStep registry u hu har w e).conclusion = {GFact.KD e} := by
  rw [takeOutStep, AttackerRules.kdUnionStep_conclusion, (hc.elem w e hw he).1]

/-- **It concludes no union**: the elements of a normal form are none. -/
theorem concludesUnion_takeOutStep (he : e ∈ AC.bag u w) :
    concludesUnion u (takeOutStep registry u hu har w e) = false := by
  have hel := hc.elem w e hw he
  rw [concludesUnion, coerceTerm_takeOutStep, hel.1]
  cases hb : isUnion u e with
  | false => simp
  | true => exact absurd (isUnion_iff.mp hb) hel.2

end TakeOutSpec

/-- **The steps that take the elements `es` of the union `w` out of it run** from every state with
`KD w`, and end with `KD` of each of them. -/
theorem takeOuts_runs {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
    {u : Sig.FunSym} (req : UnionElements.Requirements registry heads u) {w : Sig.GTerm}
    (hw : registry.theory.normTerm w = w) (happ : Spine.IsApp u w) :
    ∀ (es : List Sig.GTerm), (∀ e ∈ es, e ∈ AC.bag u w) → ∀ t : GState Sig,
      GFact.KD w ∈ t.persistent →
      ∃ t', GSteps registry t (es.map (takeOutStep registry u req.isConstructor req.binary w)) t' ∧
        t.Le t' ∧ ∀ e ∈ es, GFact.KD e ∈ t'.persistent := by
  intro es
  induction es with
  | nil => intro _ t _; exact ⟨t, .refl t, .refl t, by simp⟩
  | cons e es ih =>
      intro hes t hKD
      have he := hes e (List.mem_cons_self ..)
      have htr := AttackerRules.kdUnionStep_transition (registry := registry) (x := e)
        (y := AC.comb u ((AC.bag u w).erase e)) req.deconstruct
        (by rw [req.carrier.takeOut w e hw happ he]; exact hKD)
      have hle₁ : t.Le ⟨t.linear, t.persistent ∪ {GFact.KD (registry.theory.normTerm e)}⟩ :=
        ⟨le_rfl, fun _ h => Finset.mem_union_left _ h⟩
      obtain ⟨t₂, g₂, le₂, hall⟩ := ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) _
        (hle₁.2 hKD)
      refine ⟨t₂, ?_, hle₁.trans le₂, ?_⟩
      · have := (GSteps.single htr).append g₂
        simpa [takeOutStep] using this
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · refine le₂.2 (Finset.mem_union_right _ ?_)
          rw [(req.carrier.elem w e' hw he).1]
          exact Finset.mem_singleton_self _
        · exact hall e' he'

/-! ## The readers of a union's `KD` -/

section Readers

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)
include req

/-- **Only `coerce`, `iequality` and the union deconstruction read `KD` of a union**: a step of
any other rule of the registry reads `KD` of no union. -/
theorem kdPremise_not_union {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules)
    (hth : st.theory = registry.theory)
    (hco : st.lawfulRule ≠ AttackerRules.coerce Sig)
    (hie : st.lawfulRule ≠ AttackerRules.iequality Sig)
    (hd : st.lawfulRule.rule ≠ AttackerRules.kdUnionRule Sig u) {x : Sig.GTerm}
    (hx : GFact.KD x ∈ st.premise) : isUnion u x = false := by
  have hok : unionReaderOkB u st.lawfulRule = true :=
    List.all_eq_true.mp req.readers _ hmem
  simp only [unionReaderOkB, hco, hie, hd, decide_false, Bool.false_or,
    List.all_eq_true] at hok
  obtain ⟨P, hP, hev⟩ := GStep.mem_premise.mp hx
  have hokP := hok P hP
  cases hb : isUnion u x with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨a, b, hab⟩ := isUnion_iff.mp hb
      cases P with
      | KD p =>
          rw [evalT_KD, GFact.KD.injEq] at hev
          cases p with
          | metaVar _ => simp at hokP
          | fresh n =>
              rw [GTermPattern.eval_fresh, hth, registry.theory.atomsFixed.1] at hev
              rw [← hev] at hab; cases hab
          | const c =>
              rw [GTermPattern.eval_const, hth, registry.theory.atomsFixed.2] at hev
              rw [← hev] at hab; cases hab
          | func g args =>
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hokP
              rw [GTermPattern.eval_func, hth] at hev
              exact hokP.2 (req.carrier.roots g hokP.1 _ ⟨a, b, by rw [hev, hab]⟩)
      | In p => simp at hev
      | Out p => simp at hev
      | Fr p => simp at hev
      | KU p => simp at hev
      | K p => simp at hev
      | ProtoFact s ps => simp at hev

end Readers

/-! ## The construction of a union from its elements -/

section Build

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (u : Sig.FunSym)
  (hu : Sig.isDestructor u = false)

/-- **The construction of `KU t` for a union `t` in normal form from the `KD` of its elements**:
along the normal form, each element's `KU` is derived from its `KD` without coercing a pair
(`deriveKU`), and the union is built by the construction rule at `u`, part by part, each partial
union of the normal form once.  The last step logs `KU t`. -/
@[expose] def unionBuild : Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match args with
      | [b, e] =>
          if f = u then
            (if isUnion u b then unionBuild b else deriveKU registry heads b) ++
              (deriveKU registry heads e ++ [kuStep registry u hu [b, e]])
          else deriveKU registry heads (.func f [b, e])
      | args => deriveKU registry heads (.func f args)
  | t => deriveKU registry heads t

end Build

section BuildSpec

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)

/-- At a union: its first part, then its second, then the construction. -/
theorem unionBuild_union (b e : Sig.GTerm) :
    unionBuild registry heads u req.isConstructor (.func u [b, e]) =
      (if isUnion u b then unionBuild registry heads u req.isConstructor b
        else deriveKU registry heads b) ++
        (deriveKU registry heads e ++ [kuStep registry u req.isConstructor [b, e]]) := by
  simp [unionBuild]

/-- The elements of a union are those of its first part, and its second part. -/
theorem bag_union (b e : Sig.GTerm) : AC.bag u (.func u [b, e]) = AC.bag u b ++ [e] := by
  simp [AC.bag, Spine.spineOf_exp]

/-- **Every step of a construction is a step of a derivation or the construction rule at `u`.** -/
theorem unionBuild_steps :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t →
      ∀ st ∈ unionBuild registry heads u req.isConstructor t,
        DerivedStep registry heads st ∨ ∃ args, st = kuStep registry u req.isConstructor args := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro hn st hst
      exact .inl (derivedStep_of_mem registry heads _ hn st (by simpa [unionBuild] using hst))
  | const c =>
      intro hn st hst
      exact .inl (derivedStep_of_mem registry heads _ hn st (by simpa [unionBuild] using hst))
  | func f args ih =>
      intro hn st hst
      match args, ih, hn, hst with
      | [b, e], ih, hn, hst =>
          by_cases hf : f = u
          · subst hf
            obtain ⟨hb, he⟩ := req.carrier.args_normal b e hn
            rw [unionBuild_union req] at hst
            simp only [List.mem_append, List.mem_singleton] at hst
            rcases hst with hst | hst | rfl
            · by_cases hbu : isUnion f b = true
              · simp only [hbu, ↓reduceIte] at hst
                exact ih b (by simp) hb st hst
              · simp only [hbu, Bool.false_eq_true, ↓reduceIte] at hst
                exact .inl (derivedStep_of_mem registry heads _ hb st hst)
            · exact .inl (derivedStep_of_mem registry heads _ he st hst)
            · exact .inr ⟨_, rfl⟩
          · simp only [unionBuild, hf, ↓reduceIte] at hst
            exact .inl (derivedStep_of_mem registry heads _ hn st hst)
      | [], _, hn, hst =>
          exact .inl (derivedStep_of_mem registry heads _ hn st (by simpa [unionBuild] using hst))
      | [a], _, hn, hst =>
          exact .inl (derivedStep_of_mem registry heads _ hn st (by simpa [unionBuild] using hst))
      | a :: b :: c :: rest, _, hn, hst =>
          exact .inl (derivedStep_of_mem registry heads _ hn st (by simpa [unionBuild] using hst))

include req in
/-- A derived step is no union deconstruction. -/
theorem DerivedStep.rule_ne_kdUnion {st : GStep Sig} (hd : DerivedStep registry heads st) :
    st.lawfulRule.rule ≠ AttackerRules.kdUnionRule Sig u := by
  cases hd with
  | coerce v _ _ => exact coerce_ne_kdUnion u
  | proj h hh i hi whole =>
      intro heq
      have hp := congrArg (·.premises) heq
      simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.1, AttackerRules.kdUnionRule,
        List.cons.injEq, GFactPattern.KD.injEq, GTermPattern.func.injEq, and_true] at hp
      exact req.heads_ne h hh hp.1
  | construct h _ whole =>
      intro heq
      exact kuApplyRule_ne_kdUnion h.f u (h.ok'.2.2.2.2.1.symm.trans heq)

/-- The construction rule at `u`, as a step, is no `coerce`. -/
theorem kuStep_ne_coerce (args : List Sig.GTerm) :
    (kuStep registry u req.isConstructor args).lawfulRule ≠ AttackerRules.coerce Sig :=
  (ConstructStep.ku u req.isConstructor args).rule_ne_coerce

/-- **The construction of a union runs** from every state with the `KD` of each of its elements,
and ends with its `KU`. -/
theorem unionBuild_runs :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t → isUnion u t = true →
      ∀ s : GState Sig, (∀ e ∈ AC.bag u t, GFact.KD e ∈ s.persistent) →
      ∃ s', GSteps registry s (unionBuild registry heads u req.isConstructor t) s' ∧ s.Le s' ∧
        GFact.KU t ∈ s'.persistent := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _ h; simp [isUnion] at h
  | const c => intro _ h; simp [isUnion] at h
  | func f args ih =>
      intro hn hu s hKD
      obtain ⟨b, e, heq⟩ := isUnion_iff.mp hu
      injection heq with hf hargs
      subst hargs
      have hf' := hf.symm
      subst hf'
      obtain ⟨hb, he⟩ := req.carrier.args_normal b e hn
      rw [unionBuild_union req]
      rw [bag_union] at hKD
      -- the first part
      obtain ⟨s₁, g₁, le₁, hKUb⟩ : ∃ s₁, GSteps registry s
          (if isUnion u b then unionBuild registry heads u req.isConstructor b
            else deriveKU registry heads b) s₁ ∧ s.Le s₁ ∧ GFact.KU b ∈ s₁.persistent := by
        by_cases hbu : isUnion u b = true
        · simp only [hbu, ↓reduceIte]
          exact ih b (by simp) hb hbu s fun x hx => hKD x (List.mem_append_left _ hx)
        · simp only [hbu, Bool.false_eq_true, ↓reduceIte]
          have hna : ¬ Spine.IsApp u b := fun h => hbu (isUnion_iff.mpr h)
          exact deriveKU_runs registry heads req.coerce b hb s
            (hKD b (List.mem_append_left _ (by rw [AC.bag_of_not_app u hna]; simp)))
      -- the second part
      obtain ⟨s₂, g₂, le₂, hKUe⟩ := deriveKU_runs registry heads req.coerce e he s₁
        (le₁.2 (hKD e (by simp)))
      -- the construction
      have hcr : (kuStep registry u req.isConstructor [b, e]).lawfulRule.rule =
          AttackerRules.kuApplyRule Sig u := rfl
      have hargs : ((List.range (Sig.funArity u)).map fun i => GTermPattern.metaVar ⟨i⟩).map
          (GTermPattern.eval · (argVal [b, e])) = [b, e] := by
        rw [req.binary]
        exact argPats_eval [b, e]
      obtain ⟨s₃, g₃, le₃, hc₃⟩ := fire_available registry
        (st := kuStep registry u req.isConstructor [b, e]) req.construct rfl
        (by rw [hcr]; rfl) (ConstructStep.ku u req.isConstructor [b, e]).noLinearPremise
        (by
          intro F hF
          rw [GStep.premise, hcr] at hF
          simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
            List.mem_map, List.mem_range] at hF
          obtain ⟨k, hk, rfl⟩ := hF
          rw [req.binary] at hk
          simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, kuStep]
          match k, hk with
          | 0, _ =>
              simp only [argVal, List.getD_cons_zero]
              rw [hb]; exact le₂.2 hKUb
          | 1, _ =>
              simp only [argVal, List.getD_cons_succ, List.getD_cons_zero]
              rw [he]; exact hKUe)
      refine ⟨s₃, g₁.append (g₂.append (GSteps.single g₃)), le₁.trans (le₂.trans le₃), ?_⟩
      refine hc₃ _ ?_ (by simp)
      rw [GStep.conclusion, hcr]
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
      simp only [kuStep] at hargs ⊢
      rw [hargs, hn]

/-- A construction logs only `KU` actions. -/
theorem unionBuild_label {t : Sig.GTerm} (hn : registry.theory.normTerm t = t) :
    ∀ st ∈ unionBuild registry heads u req.isConstructor t, ∀ a ∈ st.label, a.isKU = true := by
  intro st hst
  rcases unionBuild_steps req t hn st hst with hd | ⟨args, rfl⟩
  · exact hd.label_isKU
  · exact (ConstructStep.ku u req.isConstructor args).label_isKU

/-- A construction has no step with a linear premise. -/
theorem unionBuild_noLinearPremise {t : Sig.GTerm} (hn : registry.theory.normTerm t = t) :
    ∀ st ∈ unionBuild registry heads u req.isConstructor t, filterLinear st.premise = 0 := by
  intro st hst
  rcases unionBuild_steps req t hn st hst with hd | ⟨args, rfl⟩
  · exact hd.noLinearPremise
  · exact (ConstructStep.ku u req.isConstructor args).noLinearPremise

end BuildSpec

/-! ## The pass -/

/-- **`pre` concludes `KD x` with a step the pass keeps**: one that concludes no union with the
union deconstruction.  The pass keeps every such `KD`, and drops the others. -/
@[expose] def keptKD (u : Sig.FunSym) (pre : GDetailedTrace Sig) (x : Sig.GTerm) : Bool :=
  pre.any fun st => !concludesUnion u st && decide (GFact.KD x ∈ st.conclusion)

theorem keptKD_append (u : Sig.FunSym) (pre : GDetailedTrace Sig) (st : GStep Sig)
    (x : Sig.GTerm) :
    keptKD u (pre ++ [st]) x =
      (keptKD u pre x || (!concludesUnion u st && decide (GFact.KD x ∈ st.conclusion))) := by
  simp [keptKD, List.any_append]

/-- The step reads `KD` of a term with `coerce` or `iequality`. -/
@[expose] def readsAsCoerce (st : GStep Sig) : Bool :=
  decide (st.lawfulRule = AttackerRules.coerce Sig) ||
    decide (st.lawfulRule = AttackerRules.iequality Sig)

section Insert

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (u : Sig.FunSym)
  (hu : Sig.isDestructor u = false) (har : Sig.funArity u = 2)

/-- **What the pass puts in the place of a step**, after the steps `pre`:
* a union deconstruction that reads a union `w` whose `KD` the pass keeps: if it concludes a union,
  the steps that take each element of it out of `w` (`takeOutStep`); else the step itself;
* a union deconstruction that reads a union whose `KD` the pass drops: nothing, since what it
  concludes is an element of that union, or a union of such elements, all known;
* a `coerce` of a union whose `KD` the pass drops: the union's construction from its elements
  (`unionBuild`); an `iequality` on one: nothing;
* any other step: itself. -/
@[expose] def oneOutBlock (pre : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u then
    if keptKD u pre (unionPremiseTerm u st) then
      if isUnion u (coerceTerm st) then
        (AC.bag u (coerceTerm st)).map (takeOutStep registry u hu har (unionPremiseTerm u st))
      else [st]
    else []
  else if readsAsCoerce st && isUnion u (coerceTerm st) && !keptKD u pre (coerceTerm st) then
    if st.lawfulRule = AttackerRules.coerce Sig then unionBuild registry heads u hu (coerceTerm st)
    else []
  else [st]

/-- **The pass of one element out**: every step becomes its block (`oneOutBlock`). -/
@[expose] def oneOutInsert (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite (oneOutBlock registry heads u hu har)

/-- **The redundancy elimination of one element out**: the pass, then the merges of `KU` facts and
of `KD` facts again, which drop what the pass derives a second time. -/
@[expose] def oneOutEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  mergeEliminate GFact.isKD (mergeEliminate GFact.isKU (oneOutInsert registry heads u hu har dt))

end Insert

/-! ### `iequality` -/

section IEquality

variable {st : GStep Sig} (hi : st.lawfulRule = AttackerRules.iequality Sig)
include hi

theorem iequality_mem_premise_iff {f : GFact Sig} :
    f ∈ st.premise ↔ f = GFact.KU (coerceTerm st) ∨ f = GFact.KD (coerceTerm st) := by
  rw [GStep.premise, hi]
  simp [AttackerRules.iequality, TextbookAttacker.x, TextbookAttacker.x_id, coerceTerm]

theorem iequality_conclusion : st.conclusion = 0 := by
  rw [GStep.conclusion, hi]
  simp [AttackerRules.iequality]

theorem iequality_label : st.label = 0 := by
  rw [GStep.label, hi]
  simp [AttackerRules.iequality]

end IEquality

/-! ### The pass runs -/

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The simulation lemma, with the steps passed**: as `GSteps.rewrite`, for a relation that also
reads the steps of the original trace before the states. -/
theorem GSteps.rewrite_withPrefix {f : GDetailedTrace Sig → GStep Sig → GDetailedTrace Sig}
    (Inv : GDetailedTrace Sig → GState Sig → GState Sig → Prop) {s₀ t₀ s : GState Sig}
    {dt : GDetailedTrace Sig}
    (hsim : ∀ pre st s s' t, pre ++ [st] <+: dt → GSteps registry s₀ pre s →
      GTransition registry s st s' → Inv pre s t →
      ∃ t', GSteps registry t (f pre st) t' ∧ Inv (pre ++ [st]) s' t')
    (h : GSteps registry s₀ dt s) (h₀ : Inv [] s₀ t₀) :
    ∃ t, GSteps registry t₀ (dt.rewrite f) t ∧ Inv dt s t := by
  revert hsim
  induction h with
  | refl => exact fun _ => ⟨t₀, .refl t₀, h₀⟩
  | @ext _ _ dt ra hpre hlast ih =>
      intro hsim
      obtain ⟨t₁, g₁, r₁⟩ :=
        ih fun pre st s s' t hp => hsim pre st s s' t (hp.trans (List.prefix_append _ _))
      obtain ⟨t₂, g₂, r₂⟩ := hsim dt ra _ _ _ (List.prefix_refl _) hpre hlast r₁
      exact ⟨t₂, by rw [GDetailedTrace.rewrite_append_singleton]; exact g₁.append g₂, r₂⟩

/-- A persistent premise of a step is in the state it fires from. -/
theorem GTransition.persistent_of_premise {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ st.premise)
    (hp : f.isPersistent = true) : f ∈ s.persistent := by
  cases h with
  | mk _ frame _ _ _ hpers => exact hpers (by simp [filterPersistent, hf, hp])

/-- A persistent fact after a step was there before, or the step concluded it. -/
theorem GTransition.persistent_cases {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {f : GFact Sig} (hf : f ∈ s'.persistent) :
    f ∈ s.persistent ∨ (f ∈ st.conclusion ∧ f.isPersistent = true) := by
  cases h with
  | mk _ frame _ _ _ _ =>
      simpa [filterPersistent] using hf

/-- A step without linear premises and conclusions keeps the linear facts. -/
theorem GTransition.linear_eq {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') (hp : filterLinear st.premise = 0)
    (hc : filterLinear st.conclusion = 0) : s'.linear = s.linear := by
  cases h with
  | mk _ frame _ _ _ _ => simp [hp, hc]

/-- **What the run of the pass offers**, against the run of the steps `pre` themselves in state
`s`: at least its linear facts and its persistent facts other than `KD`; `KD x` for every `x` that
`pre` concludes with a step the pass keeps (`keptKD`); and, for every other `KD x` of `s`, `x` is a
union and the pass offers `KD` of each of its elements. -/
structure OneOutInv (u : Sig.FunSym) (pre : GDetailedTrace Sig) (s t : GState Sig) : Prop where
  linear : s.linear ≤ t.linear
  nonKD : ∀ f ∈ s.persistent, f.isKD = false → f ∈ t.persistent
  kept : ∀ x, keptKD u pre x = true → GFact.KD x ∈ t.persistent
  dropped : ∀ x, GFact.KD x ∈ s.persistent → keptKD u pre x = false →
    isUnion u x = true ∧ ∀ e ∈ AC.bag u x, GFact.KD e ∈ t.persistent

/-- The invariant at the start. -/
theorem OneOutInv.initial (u : Sig.FunSym) : OneOutInv u [] (initialState (Sig := Sig))
    initialState :=
  ⟨le_rfl, fun _ h _ => h, fun _ h => by simp [keptKD] at h, fun _ h => by simp at h⟩

/-- **A step the pass keeps** runs from the state the pass offers, when the `KD` it reads is kept
or of no union. -/
theorem OneOutInv.keep {u : Sig.FunSym} {pre : GDetailedTrace Sig} {st : GStep Sig}
    {s s' t : GState Sig} (hinv : OneOutInv u pre s t) (hst : GTransition registry s st s')
    (hnd : concludesUnion u st = false)
    (hkd : ∀ x, GFact.KD x ∈ st.premise → keptKD u pre x = true ∨ isUnion u x = false) :
    ∃ t', GTransition registry t st t' ∧ OneOutInv u (pre ++ [st]) s' t' := by
  have hP : filterPersistent st.premise ⊆ t.persistent := by
    intro f hf
    simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
    have hfs := hst.persistent_of_premise hf.1 hf.2
    cases hfk : f.isKD with
    | false => exact hinv.nonKD f hfs hfk
    | true =>
        obtain ⟨x, rfl⟩ : ∃ x, f = GFact.KD x := by cases f <;> simp_all [GFact.isKD]
        cases hk : keptKD u pre x with
        | true => exact hinv.kept x hk
        | false =>
            rcases hkd x hf.1 with h | h
            · rw [hk] at h; cases h
            · rw [(hinv.dropped x hfs hk).1] at h; cases h
  -- the step from the state with `t`'s persistent facts
  have hre : GTransition registry ⟨s.linear, t.persistent⟩ st
      ⟨s'.linear, t.persistent ∪ filterPersistent st.conclusion⟩ := by
    cases hst with
    | mk _ frame hmem hth hside _ => exact .mk st ⟨frame.linear, t.persistent⟩ hmem hth hside hP
  obtain ⟨t', htr, hle⟩ := hre.mono (t := t) ⟨hinv.linear, fun _ h => h⟩
  have hconc : ∀ f ∈ st.conclusion, f.isPersistent = true → f ∈ t'.persistent :=
    fun f hf hp => hle.2 (Finset.mem_union_right _ (by simp [filterPersistent, hf, hp]))
  have ht : ∀ f ∈ t.persistent, f ∈ t'.persistent := fun f hf => hle.2 (Finset.mem_union_left _ hf)
  refine ⟨t', htr, ⟨hle.1, ?_, ?_, ?_⟩⟩
  · intro f hf hfk
    rcases hst.persistent_cases hf with hf | ⟨hf, hp⟩
    · exact ht f (hinv.nonKD f hf hfk)
    · exact hconc f hf hp
  · intro x hx
    rw [keptKD_append, hnd, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact ht _ (hinv.kept x hx)
    · exact hconc _ (by simpa using hx) rfl
  · intro x hx hk
    rw [keptKD_append, hnd, Bool.or_eq_false_iff] at hk
    rcases hst.persistent_cases hx with hx | ⟨hx, -⟩
    · obtain ⟨h₁, h₂⟩ := hinv.dropped x hx hk.1
      exact ⟨h₁, fun e he => ht _ (h₂ e he)⟩
    · simp [hx] at hk

variable {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)
include req

/-- **The block of a step runs** from the state the pass offers, to the state the pass offers
after the step. -/
theorem oneOutBlock_spec {pre : GDetailedTrace Sig} {st : GStep Sig} {s s' t : GState Sig}
    (hst : GTransition registry s st s') (hinv : OneOutInv u pre s t) :
    ∃ t', GSteps registry t
        (oneOutBlock registry heads u req.isConstructor req.binary pre st) t' ∧
      OneOutInv u (pre ++ [st]) s' t' := by
  have hth := hst.theory_eq
  have hmem := hst.rule_mem
  have hz : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
    simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
  by_cases hd : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u
  · -- a union deconstruction, reading `w` and concluding `z`
    have hprem := kdUnion_premise hd
    have hconc := kdUnion_conclusion hd
    have hw : registry.theory.normTerm (unionPremiseTerm u st) = unionPremiseTerm u st := by
      simp only [unionPremiseTerm, hth, registry.theory.normTerm_idempotent]
    have happ : Spine.IsApp u (unionPremiseTerm u st) := by
      simp only [unionPremiseTerm, hth]
      exact req.carrier.isApp _ _
    have hsub : ∀ e ∈ AC.bag u (coerceTerm st), e ∈ AC.bag u (unionPremiseTerm u st) := by
      intro e he
      simp only [unionPremiseTerm, coerceTerm, hth] at he ⊢
      exact (req.carrier.mem_bag _ _ e).mpr (.inl he)
    have hwKD : GFact.KD (unionPremiseTerm u st) ∈ s.persistent :=
      hst.persistent_of_premise (by rw [hprem]; exact Multiset.mem_singleton_self _) rfl
    have hlin : s'.linear = s.linear :=
      hst.linear_eq (by rw [hprem]; simp [filterLinear, Multiset.filter_singleton])
        (by rw [hconc]; simp [filterLinear, Multiset.filter_singleton])
    have hpost : ∀ f ∈ s'.persistent, f ∈ s.persistent ∨ f = GFact.KD (coerceTerm st) := by
      intro f hf
      rcases hst.persistent_cases hf with hf | ⟨hf, -⟩
      · exact .inl hf
      · rw [hconc] at hf; exact .inr (Multiset.mem_singleton.mp hf)
    by_cases hk : keptKD u pre (unionPremiseTerm u st) = true
    · have hwt := hinv.kept _ hk
      by_cases hzu : isUnion u (coerceTerm st) = true
      · -- it concludes a union: take each of its elements out of `w`
        have hblock : oneOutBlock registry heads u req.isConstructor req.binary pre st =
            (AC.bag u (coerceTerm st)).map
              (takeOutStep registry u req.isConstructor req.binary (unionPremiseTerm u st)) := by
          simp [oneOutBlock, hd, hk, hzu]
        rw [hblock]
        obtain ⟨t', g, le, hall⟩ := takeOuts_runs req hw happ _ hsub t hwt
        have hcu : concludesUnion u st = true := by simp [concludesUnion, hd, hzu]
        refine ⟨t', g, ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hlin]; exact le_trans hinv.linear le.1
        · intro f hf hfk
          rcases hpost f hf with hf | rfl
          · exact le.2 (hinv.nonKD f hf hfk)
          · simp [GFact.isKD] at hfk
        · intro x hx
          rw [keptKD_append, hcu] at hx
          simp only [Bool.not_true, Bool.false_and, Bool.or_false] at hx
          exact le.2 (hinv.kept x hx)
        · intro x hx hkx
          rw [keptKD_append, hcu] at hkx
          simp only [Bool.not_true, Bool.false_and, Bool.or_false] at hkx
          rcases hpost _ hx with hx | hx
          · obtain ⟨h₁, h₂⟩ := hinv.dropped x hx hkx
            exact ⟨h₁, fun e he => le.2 (h₂ e he)⟩
          · obtain rfl : x = coerceTerm st := by simpa using hx
            exact ⟨hzu, hall⟩
      · -- it concludes an element: the step itself
        have hblock : oneOutBlock registry heads u req.isConstructor req.binary pre st = [st] := by
          simp [oneOutBlock, hd, hk, hzu]
        rw [hblock]
        obtain ⟨t', htr, hinv'⟩ := hinv.keep hst (by simp [concludesUnion, hzu])
          fun x hx => by
            rw [hprem, Multiset.mem_singleton, GFact.KD.injEq] at hx
            exact .inl (hx ▸ hk)
        exact ⟨t', GSteps.single htr, hinv'⟩
    · -- it reads a union the pass drops: the elements of that union are known
      have hk0 : keptKD u pre (unionPremiseTerm u st) = false := by simpa using hk
      obtain ⟨-, hel⟩ := hinv.dropped _ hwKD hk0
      have hblock : oneOutBlock registry heads u req.isConstructor req.binary pre st = [] := by
        simp [oneOutBlock, hd, hk0]
      rw [hblock]
      refine ⟨t, .refl t, ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [hlin]; exact hinv.linear
      · intro f hf hfk
        rcases hpost f hf with hf | rfl
        · exact hinv.nonKD f hf hfk
        · simp [GFact.isKD] at hfk
      · intro x hx
        rw [keptKD_append, Bool.or_eq_true] at hx
        rcases hx with hx | hx
        · exact hinv.kept x hx
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hconc,
            Multiset.mem_singleton, GFact.KD.injEq] at hx
          obtain ⟨hcu, rfl⟩ := hx
          have hzu : isUnion u (coerceTerm st) = false := by simpa [concludesUnion, hd] using hcu
          have hna : ¬ Spine.IsApp u (coerceTerm st) := fun h => by
            rw [isUnion_iff.mpr h] at hzu; cases hzu
          exact hel _ (hsub _ (by rw [AC.bag_of_not_app u hna]; simp))
      · intro x hx hkx
        rw [keptKD_append, Bool.or_eq_false_iff] at hkx
        rcases hpost _ hx with hx | hx
        · exact hinv.dropped x hx hkx.1
        · obtain rfl : x = coerceTerm st := by simpa using hx
          have hzu : isUnion u (coerceTerm st) = true := by
            have := hkx.2
            simp only [hconc, Multiset.mem_singleton, decide_true, Bool.and_true,
              Bool.not_eq_false'] at this
            simpa [concludesUnion, hd] using this
          exact ⟨hzu, fun e he => hel e (hsub e he)⟩
  · -- another rule
    have hcu : concludesUnion u st = false := concludesUnion_of_ne hd
    by_cases hdrop : (readsAsCoerce st && isUnion u (coerceTerm st) &&
        !keptKD u pre (coerceTerm st)) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
      obtain ⟨⟨hrc, hzu⟩, hk0⟩ := hdrop
      have hrc' : st.lawfulRule = AttackerRules.coerce Sig ∨
          st.lawfulRule = AttackerRules.iequality Sig := by
        simpa [readsAsCoerce] using hrc
      -- `KD z` is a premise
      have hzKD : GFact.KD (coerceTerm st) ∈ s.persistent := by
        refine hst.persistent_of_premise ?_ rfl
        rcases hrc' with hc | hi
        · exact coerce_mem_premise hc
        · exact (iequality_mem_premise_iff hi).mpr (.inr rfl)
      obtain ⟨-, hel⟩ := hinv.dropped _ hzKD hk0
      by_cases hc : st.lawfulRule = AttackerRules.coerce Sig
      · -- a `coerce` of a dropped union: its construction from its elements
        have hblock : oneOutBlock registry heads u req.isConstructor req.binary pre st =
            unionBuild registry heads u req.isConstructor (coerceTerm st) := by
          simp [oneOutBlock, hc, hzu, hk0, readsAsCoerce, coerce_ne_kdUnion]
        rw [hblock]
        obtain ⟨t', g, le, hKU⟩ := unionBuild_runs req _ hz hzu t hel
        have hlin : s'.linear = s.linear :=
          hst.linear_eq (Multiset.filter_eq_nil.mpr fun f hf => by
              rw [coerce_mem_premise_iff hc] at hf; subst hf; simp)
            (Multiset.filter_eq_nil.mpr fun f hf => by
              rw [coerce_mem_conclusion hc] at hf; subst hf; simp)
        refine ⟨t', g, ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hlin]; exact le_trans hinv.linear le.1
        · intro f hf hfk
          rcases hst.persistent_cases hf with hf | ⟨hf, -⟩
          · exact le.2 (hinv.nonKD f hf hfk)
          · rw [coerce_mem_conclusion hc] at hf; subst hf; exact hKU
        · intro x hx
          rw [keptKD_append, hcu, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · exact le.2 (hinv.kept x hx)
          · simp [coerce_mem_conclusion hc] at hx
        · intro x hx hkx
          rw [keptKD_append, hcu, Bool.or_eq_false_iff] at hkx
          rcases hst.persistent_cases hx with hx | ⟨hx, -⟩
          · obtain ⟨h₁, h₂⟩ := hinv.dropped x hx hkx.1
            exact ⟨h₁, fun e he => le.2 (h₂ e he)⟩
          · simp [coerce_mem_conclusion hc] at hx
      · -- an `iequality` on a dropped union: nothing
        have hi : st.lawfulRule = AttackerRules.iequality Sig := hrc'.resolve_left hc
        have hblock : oneOutBlock registry heads u req.isConstructor req.binary pre st = [] := by
          simp [oneOutBlock, hzu, hk0, readsAsCoerce, hi, iequality_ne_kdUnion, iequality_ne_coerce]
        rw [hblock]
        have hlin : s'.linear = s.linear :=
          hst.linear_eq (Multiset.filter_eq_nil.mpr fun f hf => by
              rcases (iequality_mem_premise_iff hi).mp hf with rfl | rfl <;> simp)
            (by rw [iequality_conclusion hi]; simp [filterLinear])
        refine ⟨t, .refl t, ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hlin]; exact hinv.linear
        · intro f hf hfk
          rcases hst.persistent_cases hf with hf | ⟨hf, -⟩
          · exact hinv.nonKD f hf hfk
          · rw [iequality_conclusion hi] at hf; cases hf
        · intro x hx
          rw [keptKD_append, hcu, iequality_conclusion hi] at hx
          simpa using hinv.kept x (by simpa using hx)
        · intro x hx hkx
          rw [keptKD_append, hcu, iequality_conclusion hi] at hkx
          rcases hst.persistent_cases hx with hx | ⟨hx, -⟩
          · exact hinv.dropped x hx (by simpa using hkx)
          · rw [iequality_conclusion hi] at hx; cases hx
    · -- the step itself
      have hblock : oneOutBlock registry heads u req.isConstructor req.binary pre st = [st] := by
        simp only [Bool.not_eq_true] at hdrop
        simp [oneOutBlock, hd, hdrop]
      rw [hblock]
      obtain ⟨t', htr, hinv'⟩ := hinv.keep hst hcu fun x hx => by
        by_cases hrc : readsAsCoerce st = true
        · -- `coerce` or `iequality` reads `KD z`
          have hx' : x = coerceTerm st := by
            have hrc' : st.lawfulRule = AttackerRules.coerce Sig ∨
                st.lawfulRule = AttackerRules.iequality Sig := by
              simpa [readsAsCoerce] using hrc
            rcases hrc' with hc | hi
            · simpa using (coerce_mem_premise_iff hc).mp hx
            · simpa using (iequality_mem_premise_iff hi).mp hx
          subst hx'
          simp only [hrc, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
            not_and, Bool.not_eq_false] at hdrop
          cases hzu : isUnion u (coerceTerm st) with
          | false => exact .inr rfl
          | true =>
              cases hk : keptKD u pre (coerceTerm st) with
              | true => exact .inl rfl
              | false => exact absurd (hdrop hzu) (by simp [hk])
        · -- another reader reads `KD` of no union
          have hrc' : st.lawfulRule ≠ AttackerRules.coerce Sig ∧
              st.lawfulRule ≠ AttackerRules.iequality Sig := by
            simpa [readsAsCoerce] using hrc
          exact .inr (kdPremise_not_union req hmem hth hrc'.1 hrc'.2 hd hx)
      exact ⟨t', GSteps.single htr, hinv'⟩

/-- **The pass keeps a trace a trace of the registry.** -/
theorem oneOutInsert_traces {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (oneOutInsert registry heads u req.isConstructor req.binary dt) := by
  obtain ⟨s, hs⟩ := htr
  obtain ⟨t, ht, -⟩ := GSteps.rewrite_withPrefix (OneOutInv u) (t₀ := initialState)
    (fun _ _ _ _ _ _ _ hst hinv => oneOutBlock_spec req hst hinv) hs (OneOutInv.initial u)
  exact ⟨t, ht⟩

end Runs

/-! ### What the pass keeps -/

/-- A list of steps that log only `KU` actions adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_of_isKU {dt : GDetailedTrace Sig}
    (h : ∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) : dt.kuFreeLabels = [] := by
  induction dt with
  | nil => rfl
  | cons st dt ih =>
      rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
        ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]


section Keeps

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {u : Sig.FunSym}
  (req : UnionElements.Requirements registry heads u)
include req

/-- Every step of a block is the step itself, a step that takes an element of a union in normal
form out of it, or a step of the construction of a union in normal form. -/
theorem oneOutBlock_cases {pre : GDetailedTrace Sig} {st : GStep Sig}
    (hth : st.theory = registry.theory) {st' : GStep Sig}
    (hst' : st' ∈ oneOutBlock registry heads u req.isConstructor req.binary pre st) :
    (st' = st ∧ concludesUnion u st = false) ∨
      (st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u ∧ ∃ e ∈ AC.bag u (coerceTerm st),
        st' = takeOutStep registry u req.isConstructor req.binary (unionPremiseTerm u st) e) ∨
      (st.lawfulRule = AttackerRules.coerce Sig ∧
        (DerivedStep registry heads st' ∨ ∃ args, st' = kuStep registry u req.isConstructor args))
      := by
  have hz : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
    simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
  unfold oneOutBlock at hst'
  by_cases hd : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u
  · simp only [hd, ↓reduceIte] at hst'
    by_cases hk : keptKD u pre (unionPremiseTerm u st) = true
    · simp only [hk, ↓reduceIte] at hst'
      by_cases hzu : isUnion u (coerceTerm st) = true
      · simp only [hzu, ↓reduceIte, List.mem_map] at hst'
        obtain ⟨e, he, rfl⟩ := hst'
        exact .inr (.inl ⟨hd, e, he, rfl⟩)
      · simp only [hzu, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hst'
        exact .inl ⟨hst', by simp [concludesUnion, hzu]⟩
    · simp [hk] at hst'
  · simp only [hd, ↓reduceIte] at hst'
    split at hst'
    · split at hst'
      · rename_i hc
        exact .inr (.inr ⟨hc, unionBuild_steps req _ hz st' hst'⟩)
      · cases hst'
    · exact .inl ⟨List.mem_singleton.mp hst', concludesUnion_of_ne hd⟩

/-- **The pass establishes the criterion.** -/
theorem oneElementOut_oneOutInsert {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    OneElementOut u (oneOutInsert registry heads u req.isConstructor req.binary dt) := by
  obtain ⟨_, hs⟩ := htr
  intro st' hst'
  obtain ⟨pre, st, hp, hm⟩ := GDetailedTrace.mem_rewrite hst'
  have hth : st.theory = registry.theory := hs.step_theory st (hp.subset (by simp))
  rcases oneOutBlock_cases req hth hm with ⟨rfl, h⟩ | ⟨hd, e, he, rfl⟩ | ⟨-, hd | ⟨args, rfl⟩⟩
  · exact h
  · have hw : registry.theory.normTerm (unionPremiseTerm u st) = unionPremiseTerm u st := by
      simp only [unionPremiseTerm, hth, registry.theory.normTerm_idempotent]
    refine concludesUnion_takeOutStep req.carrier hw ?_
    simp only [unionPremiseTerm, coerceTerm, hth] at he ⊢
    exact (req.carrier.mem_bag _ _ e).mpr (.inl he)
  · exact concludesUnion_of_ne (DerivedStep.rule_ne_kdUnion req hd)
  · exact concludesUnion_of_ne (kuApplyRule_ne_kdUnion u u)

/-- **The pass keeps the pairing criterion**: it coerces no transparent application. -/
theorem pairingCriterion_oneOutInsert {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hp : pairingCriterion registry heads dt) :
    pairingCriterion registry heads
      (oneOutInsert registry heads u req.isConstructor req.binary dt) := by
  obtain ⟨_, hs⟩ := htr
  refine StepLocal.rewrite hp fun pre st hpre st' hst' => ?_
  have hth : st.theory = registry.theory := hs.step_theory st (hpre.subset (by simp))
  rcases oneOutBlock_cases req hth hst' with ⟨rfl, -⟩ | ⟨-, e, -, rfl⟩ | ⟨-, hd | ⟨args, rfl⟩⟩
  · exact .inl rfl
  · exact .inr fun hc => absurd (congrArg (·.rule) hc) fun h =>
      coerce_ne_kdUnion u (h.symm.trans (takeOutStep_rule _ e))
  · exact .inr hd.good
  · exact .inr fun hc => absurd hc (kuStep_ne_coerce req args)

/-- **The pass keeps the trace's `kuFreeLabels`**: every block logs only `KU` actions in place of
a step that logs only `KU` actions, or is the step itself. -/
theorem kuFreeLabels_oneOutInsert {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    (oneOutInsert registry heads u req.isConstructor req.binary dt).kuFreeLabels =
      dt.kuFreeLabels := by
  obtain ⟨_, hs⟩ := htr
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st hp => ?_
  have hth : st.theory = registry.theory := hs.step_theory st (hp.subset (by simp))
  by_cases hkept : oneOutBlock registry heads u req.isConstructor req.binary pre st = [st]
  · rw [hkept]
  · -- the step logs only `KU` actions, and so does its block
    have hsilent : ∀ a ∈ st.label, a.isKU = true := by
      by_cases hd : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u
      · rw [kdUnion_label hd]; intro a ha; cases ha
      · by_cases hc : st.lawfulRule = AttackerRules.coerce Sig
        · exact coerce_label_isKU hc
        · by_cases hi : st.lawfulRule = AttackerRules.iequality Sig
          · rw [iequality_label hi]; intro a ha; cases ha
          · exfalso
            apply hkept
            simp [oneOutBlock, hd, hc, hi, readsAsCoerce]
    rw [GDetailedTrace.kuFreeLabels_singleton_eq_nil hsilent]
    refine kuFreeLabels_of_isKU fun st' hst' => ?_
    rcases oneOutBlock_cases req hth hst' with ⟨rfl, -⟩ | ⟨-, e, -, rfl⟩ | ⟨-, hd | ⟨args, rfl⟩⟩
    · exact hsilent
    · rw [takeOutStep_label]; intro a ha; cases ha
    · exact hd.label_isKU
    · exact (ConstructStep.ku u req.isConstructor args).label_isKU

/-- **The pass keeps a trace valid.** -/
theorem oneOutInsert_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (oneOutInsert registry heads u req.isConstructor req.binary dt) :=
  hv.of_kuFreeLabels (oneOutInsert_traces req hv.1) (kuFreeLabels_oneOutInsert req hv.1)

end Keeps

/-! ## The package -/

section Package

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (u : Sig.FunSym)
  (req : UnionElements.Requirements registry heads u)

/-- **One element out as a redundancy criterion**, on top of pairing and the merges: Tamarin's
chain step at a union (`mkDUnionRule args`), with its redundancy elimination.  Its elimination
keeps pairing (it coerces no transparent application) and re-establishes the merges, which it
runs last.  It has no forbidden pattern. -/
@[expose] def oneElementOutStep :
    RedundancyStep registry (UnionElements.below registry heads).NonRedundant where
  criterion := OneElementOut u
  eliminate := oneOutEliminate registry heads u req.isConstructor req.binary
  valid _ hv _ :=
    mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKD)
      (mergeEliminate_valid _ (fun _ => GFact.isPersistent_of_isKU) (oneOutInsert_valid req hv))
  establishes _ hv _ :=
    StepLocal.sublist (oneElementOut_oneOutInsert req hv.1)
      ((mergeEliminate_sublist _ _).trans (mergeEliminate_sublist _ _))
  preserves _ hv hn :=
    UnionElements.below_iff.mpr
      ⟨StepLocal.sublist
          (pairingCriterion_oneOutInsert req hv.1 (UnionElements.below_iff.mp hn).1)
          ((mergeEliminate_sublist _ _).trans (mergeEliminate_sublist _ _)),
        (mergeEliminate_mergedBy GFact.isKU _).sublist (mergeEliminate_sublist _ _),
        mergeEliminate_mergedBy GFact.isKD _⟩
  labels _ hv _ :=
    (kuFreeLabels_mergeEliminate _ _).trans
      ((kuFreeLabels_mergeEliminate _ _).trans (kuFreeLabels_oneOutInsert req hv.1))

variable {registry heads u req} in
/-- The traces one element out keeps on top of pairing and the merges, as conjunctions. -/
theorem oneElementOut_iff {dt : GDetailedTrace Sig} :
    ((UnionElements.below registry heads).extend
        (oneElementOutStep registry heads u req)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        OneElementOut u dt :=
  ⟨fun h => ⟨(UnionElements.below_iff.mp h.1).1, (UnionElements.below_iff.mp h.1).2.1,
      (UnionElements.below_iff.mp h.1).2.2, h.2⟩,
    fun h => ⟨UnionElements.below_iff.mpr ⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

end Package

end Tamalean.Core
