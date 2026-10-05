import TamaleanCore.NonRedundant.TraceSurgery
import TamaleanCore.Proof.Checker.RedundancyPatterns
import TamaleanCore.Proof.Checker.RedundancyChecker
import TamaleanCore.Proof.Invariants.KnowledgeAtom

/-!
# Pairing: the redundancy criterion of transparent constructors

Tamarin's normal-form condition N2 (CSF'12, §V-C): no `COERCE` deduces a pair.  A pair the
attacker knows by deconstruction he can as well take apart and rebuild from its components, so
a derivation that coerces `KD(<a, b>)` to `KU(<a, b>)` is redundant.  Tamarin's constraint solver
relies on it twice:

* `illegalCoerce` (in `solveChain`, `Theory/Constraint/Solver/Goals.hs`) kills a deconstruction
  chain that ends in a `coerce` of a pair ("contradicts normal form condition N2");
* `insertAction` (`Theory/Constraint/Solver/Reduction.hs`) splits a `KU` action of a pair at
  once into `KU` actions of its components at earlier nodes (`requiresKU`), and `openGoals`
  (`Goals.hs`) never solves the pair's own `KU` ("handled by `insertAction`").

This file generalizes the condition from `pair` to any **transparent constructor**: a
constructor `f` with a projection rule `[KD f(x₁, …, xₙ)] --> [KD xᵢ]` for every argument
(`TransparentHead`), such as implicit pairing's `pair` with `fst` and `snd`.

* **The criterion** (`pairingCriterion`, step-local): no `coerce` step concludes
  `KU (f(a₁, …, aₙ))` for a transparent `f`.
* **The redundancy elimination** (`pairingEliminate`, a local rewriting): each such `coerce` is
  replaced by its derivation from the components (`deriveKU`): project with the projection
  rules, derive each component the same way (split again if it is transparent, `coerce`
  otherwise), and rebuild with the construction rule `ku_f`, whose label is the replaced step's,
  `KU (f(a₁, …, aₙ))`.  The replacement concludes what the `coerce` concluded from facts it had,
  and logs only `KU` actions, so the trace stays valid with the same `kuFreeLabels`
  (`TraceSurgery`), and every step it emits meets the criterion.
* **The checker hooks.**  The forbidden pattern `illegalCoerce` (a named `coerce` step concluding
  `KU` of a transparent application), part of the criterion; and what the checker's evidence for
  eager splitting (`kuImplicit`, `ReductionEvidence`, `Builtin.evidence`) is proved from: on a
  non-redundant trace a logged `KU (f(a₁, …, aₙ))` has each `KU aₖ` logged earlier
  (`transparentSplit`).  It holds when nothing but `ku_f` builds an `f`-application
  (`SplitFacts`: a split registry whose normalizer is structural); under Diffie-Hellman or xor a
  construction can cancel to a pair (`(<a, b>^x)^(x⁻¹)`, `<a, b> ⊕ c ⊕ c`), and the evidence
  waits for those theories' own criteria.

The package comes first among the built-in criteria (`Builtin.criteria`), so its elimination has
no earlier criterion to keep.
-/

namespace TamaleanCore

open TamaleanCore.KnowledgeInvariant TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## Transparent constructors -/

/-- The argument patterns `?0, …, ?(n-1)` of a construction rule (`AttackerRules.kuApplyRule`). -/
def argPats (Sig : GProtocolSignature) (n : Nat) : List Sig.GTermPattern :=
  (List.range n).map fun k => .metaVar ⟨k⟩

/-- The valuation sending `?k` to the `k`-th of `args`. -/
def argVal (args : List Sig.GTerm) : Sig.TermValuation :=
  fun id => args.getD id.val (.const "")

theorem argPats_eval (args : List Sig.GTerm) :
    (argPats Sig args.length).map (·.eval (argVal args)) = args := by
  apply List.ext_getElem (by simp [argPats])
  intro k h₁ h₂
  simp [argPats, argVal, GTermPattern.eval_metaVar, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h₂]

/-- The construction rule of the constructor `f`, as the default attacker has it
(`AttackerRules.kuApplyRules`). -/
def AttackerRules.kuApply (Sig : GProtocolSignature) (f : Sig.FunSym)
    (hf : Sig.isDestructor f = false) : GLawfulProtocolRule Sig where
  rule := AttackerRules.kuApplyRule Sig f
  role := .attacker
  valid := AttackerRules.kuApplyRule_valid Sig f hf

/-- The requirements on a transparent head, decided once per model: the head is argument-wise
under the registry's normalizer, the registry has `coerce`, the construction rule `ku_f` and
one projection rule per argument, `[KD f(?0, …, ?(n-1))] --> [KD ?i]`, with no action and no
side condition. -/
def TransparentHead.okB (registry : GRuleRegistry Sig) (f : Sig.FunSym)
    (projs : List (GLawfulProtocolRule Sig)) (construct : GLawfulProtocolRule Sig) : Bool :=
  decide (Sig.funArity f = projs.length) && registry.theory.argwise f &&
    decide (AttackerRules.coerce Sig ∈ registry.rules) && decide (construct ∈ registry.rules) &&
    decide (construct.rule = AttackerRules.kuApplyRule Sig f) &&
    projs.zipIdx.all fun (p, i) => decide (p ∈ registry.rules) &&
      decide (p.rule.premises = [.KD (.func f (argPats Sig projs.length))]) &&
      decide (p.rule.conclusions = [.KD (.metaVar ⟨i⟩)]) &&
      p.rule.actions.isEmpty && p.rule.sideConditions.isEmpty

/-- **A transparent constructor of a registry**: a constructor `f` the attacker can take apart
completely, with a projection rule per argument, and its construction rule.  Implicit pairing's
`pair`, with `fst` and `snd`, is one in every model. -/
structure TransparentHead (registry : GRuleRegistry Sig) where
  f : Sig.FunSym
  /-- The projection rules, one per argument, in order. -/
  projs : List (GLawfulProtocolRule Sig)
  /-- The construction rule `ku_f`. -/
  construct : GLawfulProtocolRule Sig
  ok : TransparentHead.okB registry f projs construct = true

namespace TransparentHead

variable {registry : GRuleRegistry Sig} (h : TransparentHead registry)

/-- The head's arity: the number of its projections. -/
abbrev arity : Nat := h.projs.length

theorem ok' : Sig.funArity h.f = h.arity ∧ registry.theory.argwise h.f = true ∧
    AttackerRules.coerce Sig ∈ registry.rules ∧ h.construct ∈ registry.rules ∧
    h.construct.rule = AttackerRules.kuApplyRule Sig h.f ∧
    ∀ i (hi : i < h.arity), h.projs[i] ∈ registry.rules ∧
      h.projs[i].rule.premises = [.KD (.func h.f (argPats Sig h.arity))] ∧
      h.projs[i].rule.conclusions = [.KD (.metaVar ⟨i⟩)] ∧
      h.projs[i].rule.actions = [] ∧ h.projs[i].rule.sideConditions = [] := by
  have hok := h.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨ha, harg⟩, hco⟩, hcm⟩, hcr⟩, hps⟩ := hok
  refine ⟨ha, harg, hco, hcm, hcr, fun i hi => ?_⟩
  have := hps (h.projs[i], i) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp))
  simp only [List.isEmpty_iff] at this
  obtain ⟨⟨⟨⟨hm, hp⟩, hc⟩, ha⟩, hs⟩ := this
  exact ⟨hm, hp, hc, ha, hs⟩

/-- The construction rule is not `coerce`: it concludes an application. -/
theorem construct_ne_coerce : h.construct ≠ AttackerRules.coerce Sig := by
  intro heq
  have := congrArg (·.rule.conclusions) heq
  simp only [h.ok'.2.2.2.2.1, AttackerRules.kuApplyRule, AttackerRules.coerce,
    List.cons.injEq, and_true] at this
  cases this

/-- No projection rule is `coerce`: it concludes a `KD` fact. -/
theorem proj_ne_coerce {i : Nat} (hi : i < h.arity) : h.projs[i] ≠ AttackerRules.coerce Sig := by
  intro heq
  have := congrArg (·.rule.conclusions) heq
  simp only [(h.ok'.2.2.2.2.2 i hi).2.2.1, AttackerRules.coerce, List.cons.injEq,
    and_true] at this
  cases this

end TransparentHead

/-! ## The criterion -/

section Criterion

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))

/-- The transparent head for `f` applied to `n` arguments, if any. -/
def headFor (f : Sig.FunSym) (n : Nat) : Option (TransparentHead registry) :=
  heads.find? fun h => h.f == f && h.arity == n

/-- `t` is an application of a transparent head, with its arity. -/
def transparentTerm : Sig.GTerm → Bool
  | .func f args => (headFor registry heads f args.length).isSome
  | _ => false

theorem headFor_isSome {h : TransparentHead registry} (hh : h ∈ heads) {args : List Sig.GTerm}
    (hlen : args.length = h.arity) : (headFor registry heads h.f args.length).isSome := by
  rw [headFor, List.find?_isSome]
  exact ⟨h, hh, by simp [hlen]⟩

theorem headFor_spec {f : Sig.FunSym} {n : Nat} {h : TransparentHead registry}
    (hs : headFor registry heads f n = some h) : h ∈ heads ∧ h.f = f ∧ h.arity = n := by
  have hm := List.mem_of_find?_eq_some hs
  have hp := List.find?_some hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- **The step does not coerce a transparent application**: if it is a `coerce`, it concludes no
`KU (f(a₁, …, aₙ))` for a transparent head `f` of arity `n`. -/
def NoTransparentCoerce (st : GStep Sig) : Prop :=
  st.lawfulRule = AttackerRules.coerce Sig →
    ∀ h ∈ heads, ∀ args : List Sig.GTerm, args.length = h.arity →
      GFact.KU (.func h.f args) ∉ st.conclusion

/-- **The pairing criterion**, Tamarin's normal-form condition N2 for the heads `heads`: no step
coerces a transparent application. -/
def pairingCriterion : GDetailedTrace Sig → Prop :=
  StepLocal (NoTransparentCoerce registry heads)

end Criterion

/-! ## A `coerce` step -/

section Coerce

/-- The term a `coerce` step concludes `KU` of (and has `KD` of as its premise). -/
def coerceTerm (st : GStep Sig) : Sig.GTerm := st.theory.normTerm (st.valuation ⟨0⟩)

variable {st : GStep Sig} (hc : st.lawfulRule = AttackerRules.coerce Sig)
include hc

theorem coerce_mem_conclusion {f : GFact Sig} :
    f ∈ st.conclusion ↔ f = GFact.KU (coerceTerm st) := by
  rw [GStep.conclusion, hc]
  simp [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id, evalT_KU, coerceTerm]

theorem coerce_mem_premise : GFact.KD (coerceTerm st) ∈ st.premise := by
  rw [GStep.premise, hc]
  simp [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id, evalT_KD, coerceTerm]

theorem coerce_label_isKU : ∀ a ∈ st.label, a.isKU = true := by
  intro a ha
  rw [GStep.label, hc] at ha
  simp only [AttackerRules.coerce, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton] at ha
  subst ha
  simp [evalT_actKU, GAction.isKU]

end Coerce

/-! ## The derivation of a `KU` from its `KD` -/

section Derive

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))

/-- `coerce t`, as a step. -/
def coerceStep (t : Sig.GTerm) : GStep Sig :=
  ⟨AttackerRules.coerce Sig, fun _ => t, registry.theory⟩

/-- The `i`-th projection of `f(args)`, as a step. -/
def projStep (h : TransparentHead registry) (i : Nat) (args : List Sig.GTerm) : GStep Sig :=
  ⟨h.projs.getD i (AttackerRules.coerce Sig), argVal args, registry.theory⟩

/-- `ku_f(args)`, as a step. -/
def constructStep (h : TransparentHead registry) (args : List Sig.GTerm) : GStep Sig :=
  ⟨h.construct, argVal args, registry.theory⟩

mutual
/-- **The derivation of `KU t` from `KD t` without coercing a transparent application**: a
transparent application is projected, its components are derived, and it is rebuilt; any other
term is coerced.  The last step logs `KU t`. -/
def deriveKU : Sig.GTerm → GDetailedTrace Sig
  | .func f args =>
      match headFor registry heads f args.length with
      | some h => deriveArgs h args 0 args ++ [constructStep registry h args]
      | none => [coerceStep registry (.func f args)]
  | t => [coerceStep registry t]

/-- For the components `as` of `f(whole)`, the first of them the `i`-th: project it, and derive
its `KU`. -/
def deriveArgs (h : TransparentHead registry) (whole : List Sig.GTerm) :
    Nat → List Sig.GTerm → GDetailedTrace Sig
  | _, [] => []
  | i, a :: as => projStep registry h i whole :: (deriveKU a ++ deriveArgs h whole (i + 1) as)
end

/-- The kinds of steps a derivation emits: a `coerce` of a normalized term that is no transparent
application, a projection of a transparent head, and a construction by one. -/
inductive DerivedStep : GStep Sig → Prop
  | coerce (v : Sig.GTerm) (hv : registry.theory.normTerm v = v)
      (hnt : transparentTerm registry heads v = false) : DerivedStep (coerceStep registry v)
  | proj (h : TransparentHead registry) (hh : h ∈ heads) (i : Nat) (hi : i < h.arity)
      (whole : List Sig.GTerm) : DerivedStep (projStep registry h i whole)
  | construct (h : TransparentHead registry) (hh : h ∈ heads) (whole : List Sig.GTerm) :
      DerivedStep (constructStep registry h whole)

private theorem map_eq_self_mem {α : Type} {f : α → α} :
    ∀ {l : List α}, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: l, h, a, ha => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact map_eq_self_mem h.2 a ha

/-- A normalized application at an argument-wise head has normalized arguments. -/
theorem args_normalized {f : Sig.FunSym} {args : List Sig.GTerm}
    (harg : registry.theory.argwise f = true)
    (hn : registry.theory.normTerm (.func f args) = .func f args) :
    ∀ a ∈ args, registry.theory.normTerm a = a := by
  rw [registry.theory.argwise_sound f harg] at hn
  have hmap : args.map registry.theory.normTerm = args := by injection hn
  exact map_eq_self_mem hmap

/-- **Every step of a derivation is of one of the three kinds.** -/
theorem derivedStep_of_mem :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t →
      ∀ st ∈ deriveKU registry heads t, DerivedStep registry heads st := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro hn st hst
      simp only [deriveKU, List.mem_singleton] at hst
      subst hst
      exact .coerce _ hn rfl
  | const c =>
      intro hn st hst
      simp only [deriveKU, List.mem_singleton] at hst
      subst hst
      exact .coerce _ hn rfl
  | func f args ih =>
      intro hn st hst
      simp only [deriveKU] at hst
      split at hst
      · rename_i h hs
        obtain ⟨hh, hf, hlen⟩ := headFor_spec registry heads hs
        subst hf
        have hargs := args_normalized registry h.ok'.2.1 hn
        -- the components' derivations, one by one
        have key : ∀ (as : List Sig.GTerm) (i : Nat), i + as.length = args.length →
            (∀ a ∈ as, a ∈ args) → ∀ st ∈ deriveArgs registry heads h args i as,
              DerivedStep registry heads st := by
          intro as
          induction as with
          | nil => intro _ _ _ st hst; simp [deriveArgs] at hst
          | cons a as iha =>
              intro i hi hsub st hst
              simp only [deriveArgs, List.mem_cons, List.mem_append] at hst
              rcases hst with rfl | hst | hst
              · exact .proj h hh i (by simp at hi; omega) args
              · have ha := hsub a (List.mem_cons_self ..)
                exact ih a ha (hargs a ha) st hst
              · exact iha (i + 1) (by simp at hi; omega)
                  (fun b hb => hsub b (List.mem_cons_of_mem _ hb)) st hst
        rcases List.mem_append.mp hst with hst | hst
        · exact key args 0 (by simp) (fun _ h => h) st hst
        · simp only [List.mem_singleton] at hst
          subst hst
          exact .construct h hh args
      · rename_i hs
        simp only [List.mem_singleton] at hst
        subst hst
        exact .coerce _ hn (by simp [transparentTerm, hs])

namespace DerivedStep

variable {registry heads}

theorem label_isKU {st : GStep Sig} (hd : DerivedStep registry heads st) :
    ∀ a ∈ st.label, a.isKU = true := by
  cases hd with
  | coerce v _ _ => exact coerce_label_isKU rfl
  | proj h _ i hi whole =>
      intro a ha
      rw [GStep.label] at ha
      simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.2.2.1, List.map_nil] at ha
      simp at ha
  | construct h _ whole =>
      intro a ha
      rw [GStep.label] at ha
      simp only [constructStep, h.ok'.2.2.2.2.1, AttackerRules.kuApplyRule, List.map_cons,
        List.map_nil, Multiset.mem_coe, List.mem_singleton] at ha
      subst ha
      simp [evalT_actKU, GAction.isKU]

theorem noLinearPremise {st : GStep Sig} (hd : DerivedStep registry heads st) :
    filterLinear st.premise = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro f hf
  cases hd with
  | coerce v _ _ =>
      rw [GStep.premise] at hf
      simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
        Multiset.mem_coe, List.mem_singleton] at hf
      subst hf
      simp [evalT_KD]
  | proj h _ i hi whole =>
      rw [GStep.premise] at hf
      simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, (h.ok'.2.2.2.2.2 i hi).2.1, List.map_cons, List.map_nil,
        Multiset.mem_coe, List.mem_singleton] at hf
      subst hf
      simp [evalT_KD]
  | construct h _ whole =>
      rw [GStep.premise] at hf
      simp only [constructStep, h.ok'.2.2.2.2.1, AttackerRules.kuApplyRule, Multiset.mem_coe,
        List.map_map, List.mem_map] at hf
      obtain ⟨_, _, rfl⟩ := hf
      simp [Function.comp_def, evalT_KU]

/-- A derived step coerces no transparent application. -/
theorem good {st : GStep Sig} (hd : DerivedStep registry heads st) :
    NoTransparentCoerce registry heads st := by
  cases hd with
  | coerce v hv hnt =>
      intro hc h hh args hlen hmem
      rw [coerce_mem_conclusion hc] at hmem
      simp only [coerceTerm, coerceStep, hv, GFact.KU.injEq] at hmem
      subst hmem
      simp [transparentTerm, headFor_isSome registry heads hh hlen] at hnt
  | proj h _ i hi whole =>
      intro hc
      simp only [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some] at hc
      exact absurd hc (h.proj_ne_coerce hi)
  | construct h _ whole =>
      intro hc
      exact absurd hc h.construct_ne_coerce

end DerivedStep

/-- A derivation logs only `KU` actions: it adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_deriveKU {t : Sig.GTerm} (hn : registry.theory.normTerm t = t) :
    (deriveKU registry heads t).kuFreeLabels = [] := by
  have key : ∀ dt : GDetailedTrace Sig, (∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) →
      dt.kuFreeLabels = [] := by
    intro dt h
    induction dt with
    | nil => rfl
    | cons st dt ih =>
        rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
          GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
          ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]
  exact key _ fun st hst => (derivedStep_of_mem registry heads t hn st hst).label_isKU

/-! ### The derivation runs -/

/-- A step whose rule is registered, with no side condition and no linear premise, and whose
persistent premises the state has, fires, and adds its persistent conclusions. -/
theorem fire_available {st : GStep Sig} {t : GState Sig} (hmem : st.lawfulRule ∈ registry.rules)
    (htheory : st.theory = registry.theory) (hside : st.lawfulRule.rule.sideConditions = [])
    (hl : filterLinear st.premise = 0) (hpers : ∀ f ∈ st.premise, f ∈ t.persistent) :
    ∃ t', GTransition registry t st t' ∧ t.Le t' ∧
      ∀ f ∈ st.conclusion, f.isPersistent = true → f ∈ t'.persistent := by
  obtain ⟨t', htr, hle⟩ := GTransition.of_available (registry := registry) hmem htheory
    (by intro c hc; rw [hside] at hc; simp at hc) hl (by
      intro f hf
      simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
      exact hpers f hf.1)
  exact ⟨t', htr, hle, fun f hf hp => htr.concluded_mem hf hp⟩

/-- **The derivation runs** from any state with `KD t`, for a normalized `t`, and ends with
`KU t`. -/
theorem deriveKU_runs (hco : AttackerRules.coerce Sig ∈ registry.rules) :
    ∀ (t : Sig.GTerm), registry.theory.normTerm t = t → ∀ s : GState Sig,
      GFact.KD t ∈ s.persistent →
      ∃ s', GSteps registry s (deriveKU registry heads t) s' ∧ s.Le s' ∧
        GFact.KU t ∈ s'.persistent := by
  -- `coerce v` from a state with `KD v`
  have coerceRuns : ∀ (v : Sig.GTerm), registry.theory.normTerm v = v → ∀ s : GState Sig,
      GFact.KD v ∈ s.persistent → ∃ s', GSteps registry s [coerceStep registry v] s' ∧
        s.Le s' ∧ GFact.KU v ∈ s'.persistent := by
    intro v hv s hKD
    have hcs : (coerceStep registry v).lawfulRule = AttackerRules.coerce Sig := rfl
    obtain ⟨s', htr, hle, hconc⟩ := fire_available registry (st := coerceStep registry v)
      hco rfl rfl
      (by
        apply Multiset.filter_eq_nil.mpr
        intro f hf
        rw [GStep.premise] at hf
        simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
          Multiset.mem_coe, List.mem_singleton] at hf
        subst hf
        simp [evalT_KD])
      (by
        intro f hf
        rw [GStep.premise] at hf
        simp only [coerceStep, AttackerRules.coerce, List.map_cons, List.map_nil,
          Multiset.mem_coe, List.mem_singleton] at hf
        subst hf
        simpa [evalT_KD, AttackerRules.x, hv] using hKD)
    refine ⟨s', GSteps.single htr, hle, hconc _ ?_ (by simp)⟩
    rw [coerce_mem_conclusion hcs]
    simp [coerceTerm, coerceStep, hv]
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro hn s hKD
      simpa only [deriveKU] using coerceRuns _ hn s hKD
  | const c =>
      intro hn s hKD
      simpa only [deriveKU] using coerceRuns _ hn s hKD
  | func f args ih =>
      intro hn s hKD
      simp only [deriveKU]
      split
      · rename_i h hs
        obtain ⟨hh, hf, hlen⟩ := headFor_spec registry heads hs
        subst hf
        obtain ⟨harity, harg, -, hcm, hcr, hps⟩ := h.ok'
        have hargs := args_normalized registry harg hn
        -- the components' projections and derivations
        have key : ∀ (as : List Sig.GTerm) (i : Nat), as = args.drop i →
            ∀ s : GState Sig, GFact.KD (.func h.f args) ∈ s.persistent →
              ∃ s', GSteps registry s (deriveArgs registry heads h args i as) s' ∧ s.Le s' ∧
                ∀ a ∈ as, GFact.KU a ∈ s'.persistent := by
          intro as
          induction as with
          | nil =>
              intro i _ s _
              exact ⟨s, by simpa [deriveArgs] using GSteps.refl s, GState.Le.refl s,
                by simp⟩
          | cons a as iha =>
              intro i hdrop s hKDs
              have hi : i < args.length := by
                by_contra hge
                rw [List.drop_eq_nil_of_le (by omega)] at hdrop
                cases hdrop
              rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdrop
              obtain ⟨rfl, hrest⟩ := hdrop
              have hi' : i < h.arity := hlen ▸ hi
              obtain ⟨hpm, hpp, hpc, _, hpsc⟩ := hps i hi'
              have hpr : (projStep registry h i args).lawfulRule = h.projs[i] := by
                simp [projStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
              -- project the `i`-th component
              obtain ⟨s₁, g₁, le₁, hc₁⟩ := fire_available registry
                (st := projStep registry h i args) (hpr ▸ hpm) rfl (by rw [hpr]; exact hpsc)
                (DerivedStep.proj h hh i hi' args).noLinearPremise
                (by
                  intro F hF
                  rw [GStep.premise, hpr, hpp] at hF
                  simp only [List.map_cons, List.map_nil, Multiset.mem_coe,
                    List.mem_singleton] at hF
                  subst hF
                  simp only [projStep]
                  rw [evalT_KD, GTermPattern.eval_func, hlen, argPats_eval args, hn]
                  exact hKDs)
              have hKDa : GFact.KD args[i] ∈ s₁.persistent := by
                refine hc₁ _ ?_ (by simp)
                rw [GStep.conclusion, hpr, hpc]
                simp [evalT_KD, projStep, argVal, GTermPattern.eval_metaVar,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hargs _
                    (List.getElem_mem hi)]
              -- derive its `KU`
              obtain ⟨s₂, g₂, le₂, hKUa⟩ :=
                ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi)) s₁ hKDa
              -- and the others
              obtain ⟨s₃, g₃, le₃, hKUs⟩ := iha (i + 1) hrest s₂
                ((le₁.trans le₂).2 hKDs)
              refine ⟨s₃, ?_, le₁.trans (le₂.trans le₃), ?_⟩
              · have := (GSteps.single g₁).append (g₂.append g₃)
                simpa [deriveArgs] using this
              · intro b hb
                rcases List.mem_cons.mp hb with rfl | hb
                · exact le₃.2 hKUa
                · exact hKUs b hb
        obtain ⟨s₃, g₃, le₃, hKUs⟩ := key args 0 (by simp) s hKD
        -- rebuild the application
        have hcr' : (constructStep registry h args).lawfulRule.rule =
            AttackerRules.kuApplyRule Sig h.f := hcr
        obtain ⟨s₄, g₄, le₄, hc₄⟩ := fire_available registry
          (st := constructStep registry h args) hcm rfl
          (by rw [hcr']; rfl)
          (DerivedStep.construct h hh args).noLinearPremise
          (by
            intro F hF
            rw [GStep.premise, hcr'] at hF
            simp only [AttackerRules.kuApplyRule, Multiset.mem_coe, List.map_map,
              List.mem_map, List.mem_range] at hF
            obtain ⟨k, hk, rfl⟩ := hF
            have hk' : k < args.length := by omega
            simp only [Function.comp_def, evalT_KU, GTermPattern.eval_metaVar, constructStep,
              argVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
            rw [hargs _ (List.getElem_mem hk')]
            exact hKUs _ (List.getElem_mem hk'))
        refine ⟨s₄, g₃.append (GSteps.single g₄), le₃.trans le₄, hc₄ _ ?_ (by simp)⟩
        rw [GStep.conclusion, hcr']
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GTermPattern.eval_func, GFact.KU.injEq]
        have : ((List.range (Sig.funArity h.f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
            (GTermPattern.eval · (argVal args)) = args := by
          rw [harity, hlen]
          exact argPats_eval args
        simp only [constructStep] at this ⊢
        rw [this, hn]
      · exact coerceRuns _ hn s hKD

end Derive

/-! ## The redundancy elimination -/

section Eliminate

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))

/-- The step is a `coerce` of a transparent application. -/
def transparentCoerce (st : GStep Sig) : Bool :=
  decide (st.lawfulRule = AttackerRules.coerce Sig) && transparentTerm registry heads (coerceTerm st)

/-- What the elimination puts in the place of a step: the derivation of a coerced transparent
application from its components, and any other step itself. -/
def pairingBlock (st : GStep Sig) : GDetailedTrace Sig :=
  if transparentCoerce registry heads st then deriveKU registry heads (coerceTerm st) else [st]

/-- **The pairing elimination**: every `coerce` of a transparent application is replaced by its
derivation from the components (`deriveKU`). -/
def pairingEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.rewrite fun _ st => pairingBlock registry heads st

/-- A step of a valid run that the elimination keeps coerces no transparent application. -/
theorem noTransparentCoerce_of_kept {st : GStep Sig}
    (hk : transparentCoerce registry heads st = false) : NoTransparentCoerce registry heads st := by
  intro hc h hh args hlen hmem
  rw [coerce_mem_conclusion hc, GFact.KU.injEq] at hmem
  simp only [transparentCoerce, hc, decide_true, Bool.true_and, ← hmem, transparentTerm,
    headFor_isSome registry heads hh hlen] at hk
  cases hk

/-- On a coerced transparent application of a valid run, the derivation replaces the step: it
runs from any state offering what the step starts from, to one offering what the step leads to,
logs only `KU` actions, and every step of it meets the criterion. -/
theorem pairingBlock_spec {s s' t : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (hle : s.Le t) :
    ∃ t', GSteps registry t (pairingBlock registry heads st) t' ∧ s'.Le t' := by
  by_cases hk : transparentCoerce registry heads st = true
  · simp only [pairingBlock, hk, ↓reduceIte]
    simp only [transparentCoerce, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hc, htt⟩ := hk
    -- the coerced term is normalized, and some head is transparent at it
    have hth := hst.theory_eq
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    have hco : AttackerRules.coerce Sig ∈ registry.rules := hc ▸ hst.rule_mem
    have hKD : GFact.KD (coerceTerm st) ∈ t.persistent := by
      have := hst.premise_avail _ (coerce_mem_premise hc)
      rcases this with h | h
      · -- `KD` is persistent: it is never linear
        cases hst with
        | mk _ frame _ _ _ hpers =>
          exact hle.2 (hpers (by
            simp [filterPersistent, coerce_mem_premise hc]))
      · exact hle.2 h
    obtain ⟨t', g, le, hKU⟩ := deriveKU_runs registry heads hco _ hnorm t hKD
    refine ⟨t', g, hst.le_of_replacement hle g
      (fun st' hst' => (derivedStep_of_mem registry heads _ hnorm st' hst').noLinearPremise) ?_⟩
    intro f hf
    rw [coerce_mem_conclusion hc] at hf
    subst hf
    exact ⟨rfl, hKU⟩
  · simp only [pairingBlock, Bool.not_eq_true] at hk ⊢
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t', g, le⟩ := hst.mono hle
    exact ⟨t', GSteps.single g, le⟩

/-- The block of a step has the step's `kuFreeLabels`. -/
theorem kuFreeLabels_pairingBlock {st : GStep Sig} (hth : st.theory = registry.theory) :
    (pairingBlock registry heads st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  by_cases hk : transparentCoerce registry heads st = true
  · simp only [pairingBlock, hk, ↓reduceIte]
    simp only [transparentCoerce, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    rw [kuFreeLabels_deriveKU registry heads hnorm,
      GDetailedTrace.kuFreeLabels_singleton_eq_nil (coerce_label_isKU hk.1)]
  · simp [pairingBlock, hk]

/-- Every step of the elimination's result meets the criterion. -/
theorem pairingEliminate_criterion {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    pairingCriterion registry heads (pairingEliminate registry heads dt) := by
  intro st' hst'
  obtain ⟨pre, st, hp, hm⟩ := GDetailedTrace.mem_rewrite hst'
  have hst : st ∈ dt := hp.subset (by simp)
  by_cases hk : transparentCoerce registry heads st = true
  · simp only [pairingBlock, hk, ↓reduceIte] at hm
    simp only [transparentCoerce, Bool.and_eq_true, decide_eq_true_eq] at hk
    have hth : st.theory = registry.theory := by
      obtain ⟨_, hs⟩ := htr
      exact hs.step_theory st hst
    have hnorm : registry.theory.normTerm (coerceTerm st) = coerceTerm st := by
      simp only [coerceTerm, hth, registry.theory.normTerm_idempotent]
    exact (derivedStep_of_mem registry heads _ hnorm st' hm).good
  · simp only [pairingBlock, Bool.not_eq_true] at hk hm
    simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm
    subst hm
    exact noTransparentCoerce_of_kept registry heads hk

/-- The elimination keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_pairingEliminate {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    (pairingEliminate registry heads dt).kuFreeLabels = dt.kuFreeLabels := by
  refine GDetailedTrace.kuFreeLabels_rewrite fun pre st hp => ?_
  have hth : st.theory = registry.theory := by
    obtain ⟨_, hs⟩ := htr
    exact hs.step_theory st (hp.subset (by simp))
  exact kuFreeLabels_pairingBlock registry heads hth

/-- The elimination keeps a trace a trace of the registry. -/
theorem pairingEliminate_traces {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (pairingEliminate registry heads dt) :=
  htr.rewrite fun _ _ _ _ _ _ _ hst hle => pairingBlock_spec registry heads hst hle

/-- The elimination keeps a trace valid. -/
theorem pairingEliminate_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (pairingEliminate registry heads dt) :=
  hv.of_kuFreeLabels (pairingEliminate_traces registry heads hv.1)
    (kuFreeLabels_pairingEliminate registry heads hv.1)

end Eliminate

/-! ## The forbidden pattern `illegalCoerce` -/

section Pattern

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))

/-- The step shape Tamarin's `illegalCoerce` rejects: a `coerce` concluding `KU` of a transparent
application. -/
def illegalCoerceShape : ForbiddenPattern.StepShape Sig := fun r _ Cs =>
  decide (r = AttackerRules.coerce Sig) && Cs.any fun C => match C with
    | .KU (.func f as) => heads.any fun h => h.f == f && h.arity == as.length
    | _ => false

/-- **Tamarin's `illegalCoerce`** (in `solveChain`, `Theory/Constraint/Solver/Goals.hs`: "contradicts
normal form condition N2"): a context that names a `coerce` step concluding `KU` of a
transparent application is realized by no trace the criterion keeps. -/
def illegalCoerce :
    ForbiddenPattern registry (fun dt => True ∧ pairingCriterion registry heads dt) :=
  ForbiddenPattern.ofStep "illegalCoerce" (illegalCoerceShape registry heads)
    fun {dt} hn st hst tv r Ps Cs hbad hm => by
      simp only [illegalCoerceShape, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hbad
      obtain ⟨hr, C, hC, hCb⟩ := hbad
      subst hr
      rcases C with _ | _ | _ | _ | p | _
      all_goals try simp at hCb
      rcases p with _ | _ | ⟨f, as⟩
      all_goals try simp at hCb
      obtain ⟨h, hh, hf, hlen⟩ := hCb
      subst hf
      have hmemC := hm.2.2 _ hC
      rw [evalT_KU, GTermPattern.eval_func, registry.theory.argwise_sound _ h.ok'.2.1] at hmemC
      exact hn.2 st hst hm.1 h hh _ (by simp [hlen]) hmemC

end Pattern

/-! ## Eager splitting: what its evidence is proved from -/

section Evidence

variable {registry : GRuleRegistry Sig}

/-- A step of a split registry that concludes `KU t` logs `KU t`. -/
theorem ku_logged_of_concluded {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {thys : List Sig.FunSym}
    (hs : ProtocolSplit registry axioms ps thys) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KU t ∈ step.conclusion) : GAction.KU t ∈ step.label := by
  rcases ku_producer hs hmem hC with h | h | h | ⟨f, _, h⟩
  · exact ku_label_of_conclusion (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hC
  · exact ku_label_of_conclusion (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hC
  · exact ku_label_of_conclusion (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hC
  · exact ku_label_of_conclusion (by rw [h]; rfl) (by rw [h]; rfl) hC

variable (registry)

/-- **What eager splitting needs of the registry, besides the criterion**: the registry is the
default attacker followed by protocol rules (so the steps that log `KU` are `coerce`, `pub`,
`gen_fresh` and the construction rules), a reachable `Fr` holds a fresh name, and the normalizer
is structural, so that no construction but `ku_f` builds an `f`-application.  Decided once per
model.  A model over Diffie-Hellman or xor has no structural normalizer: there a construction can
cancel to a pair (`(<a, b>^x)^(x⁻¹)`, `<a, b> ⊕ c ⊕ c`), which Tamarin's normal-form conditions
for those theories rule out. -/
structure SplitFacts : Prop where
  split : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys
  payload : registry.freshPayloadCheck = true
  structural : registry.theory.constructorStructural = true

variable (heads : List (TransparentHead registry))

/-- **Eager splitting is sound on the traces the pairing criterion keeps** (with `SplitFacts`): a
logged `KU (f(a₁, …, aₙ))` was logged by `ku_f` itself, whose premises `KU aₖ` were logged
earlier.  The other steps that log `KU` cannot: `coerce` of a transparent application is what the
criterion rules out, `pub` logs a public name, `gen_fresh` a fresh one, and another construction
an application of its own head. -/
theorem transparentSplit (hf : SplitFacts registry) {Pre : GDetailedTrace Sig → Prop}
    {h : TransparentHead registry} (hh : h ∈ heads) :
    Refutation.Checker.TransparentSplit registry
      (fun dt => Pre dt ∧ pairingCriterion registry heads dt)
      h.f h.arity := by
  intro dt hv hn j hj args hlen hlab a ha
  obtain ⟨axioms, ps, thys, hs⟩ := hf.split
  obtain ⟨_final, hsteps⟩ := hv.1
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hj
  have hrule := htrans.rule_mem
  have hconcl := ku_label_conclusion hs hrule hlab
  have hth : (dt[j]'hj).theory = registry.theory := registry.step_theory hv.1 hj
  have hcs := registry.theory.constructorStructural_sound hf.structural
  rcases ku_producer hs hrule hconcl with hc | hp | hg | ⟨g, hnd, hku⟩
  · -- `coerce`: what the criterion rules out
    exact absurd hconcl (hn.2 _ (List.getElem_mem hj) hc h hh args hlen)
  · -- `pub`: a public name
    have := AttackerRules.pub_concludes_const hj hp hconcl htrans.side
    simp [GTerm.IsConst] at this
  · -- `gen_fresh`: a fresh name
    have hFr := AttackerRules.genFresh_consumes_fresh hj hg hconcl
    have hFrs : GFact.Fr (.func h.f args) ∈ s0 :=
      htrans.premise_avail _ (Multiset.mem_of_mem_filter hFr)
    have := reachable_Fr_isFresh registry hf.payload hpre0 hFrs
    simp [GTerm.IsFresh] at this
  · -- a construction: `ku_f` itself, since the normalizer keeps heads
    set vs : List Sig.GTerm :=
      (List.range (Sig.funArity g)).map fun n => (dt[j]'hj).valuation ⟨n⟩ with hvs
    have hT : GTerm.func h.f args = registry.theory.normTerm (.func g vs) := by
      rw [GStep.conclusion, hku] at hconcl
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func,
        List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
      rw [hconcl, hth]
    rw [hcs.2.2 g hnd, GTerm.func.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp ha
    rw [hvs, List.mem_map] at hv'
    obtain ⟨n, hn', rfl⟩ := hv'
    -- the premise `KU aₖ` was available, hence concluded, hence logged, earlier
    have hprem : GFact.KU (registry.theory.normTerm ((dt[j]'hj).valuation ⟨n⟩)) ∈ s0 := by
      refine htrans.premise_avail _ ?_
      rw [GStep.mem_premise, hku]
      refine ⟨.KU (.metaVar ⟨n⟩), ?_, by simp [hth]⟩
      simp only [AttackerRules.kuApplyRule, List.mem_map]
      exact ⟨.metaVar ⟨n⟩, ⟨n, hn', rfl⟩, rfl⟩
    obtain ⟨k, hk, hkj, hconc', hrule', -⟩ := fact_origin hpre0 hprem
    exact ⟨k, hk, hkj, ku_logged_of_concluded hs hrule' hconc'⟩

end Evidence

/-! ## The package -/

section Package

variable (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))

/-- **The pairing criterion as a redundancy criterion**, for the transparent heads `heads`, as the
first criterion: Tamarin's normal-form condition N2, its redundancy elimination and the forbidden
pattern `illegalCoerce`.  (The evidence for eager splitting is the checker's,
`Builtin.evidence`.) -/
def pairing : RedundancyStep registry (fun _ => True) where
  criterion := pairingCriterion registry heads
  eliminate := pairingEliminate registry heads
  valid _ hv _ := pairingEliminate_valid registry heads hv
  establishes _ hv _ := pairingEliminate_criterion registry heads hv.1
  preserves _ _ _ := trivial
  labels _ hv _ := kuFreeLabels_pairingEliminate registry heads hv.1
  patterns := [illegalCoerce registry heads]

end Package

end TamaleanCore
