module

public import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
import Tamalean.Metatheory.Normalized.StandardRegistrySound
import Tamalean.Metatheory.Proof.Sources.TraceFacts
import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Normalized.FreshnessSound
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Normalized.Semantics
public import Tamalean.Engine.Normalized.StandardRegistry
public import Mathlib.Data.List.GetD

/-!
# Strong induction over attacker knowledge

A Tamarin `[sources]` lemma is usually proved by a loop in the constraint solver: the source
of a `KU`/`KD` goal is another `KU`/`KD` goal, whose source is another one, and so on.  A hand
proof does not need to follow the loop.  It proves an **invariant quantified over every term
that satisfies a predicate `P`**:

    ∀ p T, P T → (KU T or KD T is available after the first p steps) → G p

by strong induction on the position `p`.  The attacker fact `KU T` / `KD T` was concluded by
an earlier step `q < p`, and in a standard registry that step is one of the attacker rules.
Each rule either hands the invariant back at an earlier position — its premises are
available after the first `q` steps — or is a base case the instance closes itself.

`knowledge_induction` is that induction, with one hypothesis per way an attacker fact can
arise:

* **construction** `kuApply f` at a non-destructor head, with every argument known before
  (`hctor`);
* **coercion** `KD T → KU T` — closed here, since the premise `KD T` is known before;
* **network receipt** `irecv` of an `Out T` — the instance gets the *protocol* step that
  produced `Out T`, with its premises, so it can use that step's own `In` premises (`hout`);
* **deconstruction** by a destruction rule of one of the registry's destructor axioms: the
  outermost one, `kdApply` (`hkd`), or one further down, a `kdRule` (`hkdPath`; vacuous, by
  `kdPath_vacuous`, when the axioms have none, as every builtin's equation);
* **theory deconstruction** `kdTheory f i` at a symbol `f` of the equational builtin: `KD` of
  the normal form of `f(as)` from `KD` of the `i`-th argument and `KU` of the others, all
  known before (`hkdTheory`; vacuous for a free-algebra registry, whose `thys` is `[]`);
* **union deconstruction** `kdUnion u` at a union symbol `u` of the equational builtin: `KD` of
  the normal form of `a` from `KD` of the normal form of `u(a, b)`, known before (`hkdUnion`;
  vacuous unless the builtin is multiset union, since `unions` is `[]` otherwise);
* **public names** `pub` and **attacker-generated names** `gen_fresh`, whose conclusion is an
  atom (`hatom`).

`G` must be monotone in the position.  Each case hypothesis receives the induction hypothesis
as `Below`, already lifted to the current position.  `knowledge_induction_steps` is the same
induction for a goal that names steps: its construction case also gets the step's rule and
instance, and its receipt case the step of `irecv`.

Two consequences of the trace discipline that almost every instance needs are proved here
too, generically: a reachable `KU t` was *logged* as a `KU t` action at an earlier step
(`ku_logged`) — every rule that concludes `KU` labels its step with it, as in Tamarin — and a
reachable `In t` was preceded by a reachable `KU t` (`in_ku`), because `isend` is the only
producer of `In`.

Finally `withDestructors_alien_subterm` is the carrier fact an instance uses at a
construction step whose head belongs to the equational theory: for a base theory combined
with destructor rules, an alien-headed subterm of the normal form sits inside the normal
form of some argument.

Nothing in this file mentions a protocol or a particular theory.

The definitions it is about are in `KnowledgeInvariant.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.KnowledgeInvariant
open Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

open Tamalean.Metatheory Tamalean.Metatheory.StandardRegistry Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Availability of attacker facts -/

/-- `KU t` is available in the state reached after the first `p` steps. -/
def KUAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (p : Nat)
    (t : Sig.GTerm) : Prop :=
  ∃ s, GSteps registry initialState (dt.take p) s ∧ GFact.KU t ∈ s

/-- `KD t` is available in the state reached after the first `p` steps. -/
def KDAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (p : Nat)
    (t : Sig.GTerm) : Prop :=
  ∃ s, GSteps registry initialState (dt.take p) s ∧ GFact.KD t ∈ s

/-- `t` is attacker knowledge — construction or deconstruction — after the first `p` steps. -/
def KnownAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (p : Nat)
    (t : Sig.GTerm) : Prop :=
  KUAt registry dt p t ∨ KDAt registry dt p t

/-! ## The registry split -/

end Tamalean.Metatheory.KnowledgeInvariant

namespace Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory Tamalean.Metatheory.KnowledgeInvariant
open Tamalean.Metatheory Tamalean.Metatheory.StandardRegistry Tamalean.Engine.StandardRegistry
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ProtocolSplit

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {thys unions : List Sig.FunSym}

/-- A conclusion of a protocol-role rule is an `Out` or a protocol fact. -/
theorem conclusion_shape (hs : ProtocolSplit registry axioms ps thys unions)
    {R : GLawfulProtocolRule Sig} (hR : R ∈ ps) {fp : GFactPattern Sig}
    (hfp : fp ∈ R.rule.conclusions) :
    (∃ t, fp = .Out t) ∨ (∃ s args, fp = .ProtoFact s args) := by
  have hv : R.rule.valid .protocol = true := by
    have := R.valid; rwa [(hs.protocol_role R hR).1] at this
  have hC := GProtocolRule.conclusionsProtocolOnly_of_valid hv
  have hcheck := List.all_eq_true.mp hC fp hfp
  cases fp with
  | Out t => exact .inl ⟨t, rfl⟩
  | ProtoFact s args => exact .inr ⟨s, args, rfl⟩
  | In _ | Fr _ | KD _ | KU _ | K _ => simp at hcheck

/-- **No rule of the registry concludes `K`**, the textbook attacker's knowledge
(`GRuleRegistry.noKB_of_default`): every registry the frontend builds, from its split. -/
theorem noKB (hs : ProtocolSplit registry axioms ps thys unions) : registry.noKB = true :=
  GRuleRegistry.noKB_of_default hs.rules_eq fun R hR => (hs.protocol_role R hR).1

/-- An action of a protocol-role rule is a protocol action. -/
theorem action_shape (hs : ProtocolSplit registry axioms ps thys unions)
    {R : GLawfulProtocolRule Sig} (hR : R ∈ ps) {ap : GActionPattern Sig}
    (hap : ap ∈ R.rule.actions) :
    ∃ s args, ap = .ProtoAction s args := by
  have hv : R.rule.valid .protocol = true := by
    have := R.valid; rwa [(hs.protocol_role R hR).1] at this
  have hA := GProtocolRule.actionsProtocolOnly_of_valid hv
  have hcheck := List.all_eq_true.mp hA ap hap
  cases ap with
  | ProtoAction s args => exact ⟨s, args, rfl⟩
  | Fresh _ | K _ | KU _ => simp at hcheck

end ProtocolSplit

end Tamalean.Engine.KnowledgeInvariant

namespace Tamalean.Metatheory.KnowledgeInvariant
open Tamalean.Engine Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory Tamalean.Metatheory.StandardRegistry Tamalean.Engine.StandardRegistry
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Evaluating one fact or action pattern -/

section Eval

variable (T : GTheory Sig) (ρ : Sig.TermValuation)

@[simp] theorem evalT_KU (p : Sig.GTermPattern) :
    (GFactPattern.KU p).evalT T ρ = GFact.KU (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_KD (p : Sig.GTermPattern) :
    (GFactPattern.KD p).evalT T ρ = GFact.KD (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_K (p : Sig.GTermPattern) :
    (GFactPattern.K p).evalT T ρ = GFact.K (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_In (p : Sig.GTermPattern) :
    (GFactPattern.In p).evalT T ρ = GFact.In (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_Out (p : Sig.GTermPattern) :
    (GFactPattern.Out p).evalT T ρ = GFact.Out (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_Fr (p : Sig.GTermPattern) :
    (GFactPattern.Fr p).evalT T ρ = GFact.Fr (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_ProtoFact (s : Sig.FactSym) (ps : List Sig.GTermPattern) :
    (GFactPattern.ProtoFact s ps).evalT T ρ =
      GFact.ProtoFact s (ps.map fun p => T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    Function.comp_def]

@[simp] theorem evalT_actKU (p : Sig.GTermPattern) :
    (GActionPattern.KU p).evalT T ρ = GAction.KU (T.normTerm (p.eval ρ)) := by
  simp [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms]

@[simp] theorem evalT_actProto (s : Sig.ActionSym) (ps : List Sig.GTermPattern) :
    (GActionPattern.ProtoAction s ps).evalT T ρ =
      GAction.ProtoAction s (ps.map fun p => T.normTerm (p.eval ρ)) := by
  simp [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms,
    Function.comp_def]

end Eval

/-- A rule whose only conclusion is `KU pat` and whose only action is `KU pat` logs
exactly what it concludes. -/
theorem ku_label_of_conclusion {step : GStep Sig} {pat : Sig.GTermPattern}
    (hC : step.lawfulRule.rule.conclusions = [.KU pat])
    (hA : step.lawfulRule.rule.actions = [.KU pat]) {t : Sig.GTerm}
    (h : GFact.KU t ∈ step.conclusion) : GAction.KU t ∈ step.label := by
  rw [GStep.conclusion, hC] at h
  rw [GStep.label, hA]
  simp only [List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton,
    evalT_KU, GFact.KU.injEq] at h
  simp [h]

/-! ## Producer classification over a split registry -/

section Classification

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {thys unions : List Sig.FunSym}

/-- The six fixed attacker rules. -/
private theorem mem_base {lr : GLawfulProtocolRule Sig}
    (h : lr ∈ [TextbookAttacker.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
      AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig]) :
    lr = TextbookAttacker.fr Sig ∨ lr = AttackerRules.coerce Sig ∨ lr = AttackerRules.pub Sig ∨
      lr = AttackerRules.genFresh Sig ∨ lr = AttackerRules.isend Sig ∨
      lr = AttackerRules.irecv Sig := by
  simpa using h

/-- A registry rule of a split registry is a fixed attacker rule, a construction rule at a
non-destructor, a destruction rule for one of the axioms (`AttackerRules.kdRulesOf`), a
theory-deconstruction rule at one of the theory symbols, the union-deconstruction rule of one of
the union symbols, or a protocol rule. -/
theorem rule_cases (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules) :
    (lr = TextbookAttacker.fr Sig ∨ lr = AttackerRules.coerce Sig ∨ lr = AttackerRules.pub Sig ∨
      lr = AttackerRules.genFresh Sig ∨ lr = AttackerRules.isend Sig ∨
      lr = AttackerRules.irecv Sig) ∨
    (∃ f, Sig.isDestructor f = false ∧ lr.rule = AttackerRules.kuApplyRule Sig f) ∨
    (∃ ax ∈ axioms, lr ∈ AttackerRules.kdRulesOf Sig ax) ∨
    (∃ f ∈ thys, Sig.isDestructor f = false ∧ ∃ i < Sig.funArity f,
      lr.rule = AttackerRules.kdTheoryRule Sig f i) ∨
    (∃ u ∈ unions, Sig.isDestructor u = false ∧ Sig.funArity u = 2 ∧
      lr.rule = AttackerRules.kdUnionRule Sig u) ∨
    lr ∈ ps := by
  rw [hs.rules_eq, List.mem_append, defaultAttackerRules, List.mem_append, List.mem_append,
    List.mem_append, List.mem_append] at hmem
  rcases hmem with ((((hBase | hKu) | hKd) | hKdT) | hKdU) | hPs
  · exact .inl (mem_base hBase)
  · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
    obtain ⟨⟨g, hg⟩, _, hgeq⟩ := hKu
    refine .inr (.inl ⟨g, ?_, by rw [← hgeq]⟩)
    simpa using (List.mem_filter.mp hg).2
  · exact .inr (.inr (.inl (AttackerRules.mem_kdApplyRules Sig hKd)))
  · obtain ⟨f, hf, hnd, i, hi, hr, -⟩ := AttackerRules.mem_kdTheoryRules Sig hKdT
    exact .inr (.inr (.inr (.inl ⟨f, hf, hnd, i, hi, hr⟩)))
  · obtain ⟨u, hu, hnd, har, hr, -⟩ := AttackerRules.mem_kdUnionRules Sig hKdU
    exact .inr (.inr (.inr (.inr (.inl ⟨u, hu, hnd, har, hr⟩))))
  · exact .inr (.inr (.inr (.inr (.inr hPs))))

/-- The fact pattern a step's conclusion came from. -/
private theorem conclusion_pattern {step : GStep Sig} {f : GFact Sig}
    (h : f ∈ step.conclusion) :
    ∃ fp ∈ step.lawfulRule.rule.conclusions, fp.evalT step.theory step.valuation = f :=
  GStep.mem_conclusion.mp h

/-- **`KU` producers.**  A step concluding `KU t` fired `coerce`, `pub`, `gen_fresh`, or a
construction rule at a non-destructor. -/
theorem ku_producer (hs : ProtocolSplit registry axioms ps thys unions) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KU t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.coerce Sig ∨ step.lawfulRule = AttackerRules.pub Sig ∨
      step.lawfulRule = AttackerRules.genFresh Sig ∨
      ∃ f, Sig.isDestructor f = false ∧
        step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f := by
  obtain ⟨fp, hfp, hev⟩ := conclusion_pattern hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KU p := by
    cases fp with
    | KU p => exact ⟨p, rfl⟩
    | _ => simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFact.eval] at hev
  rcases rule_cases hs hmem with
    hb | ⟨f, hf, hku⟩ | ⟨ax, _, hkd⟩ | ⟨f, _, _, i, _, hkdt⟩ | ⟨u, _, _, _, hkdu⟩ | hps
  · rcases hb with h | h | h | h | h | h
    · rw [h] at hfp; simp [TextbookAttacker.fr] at hfp
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · rw [h] at hfp; simp [AttackerRules.isend] at hfp
    · rw [h] at hfp; simp [AttackerRules.irecv] at hfp
  · exact .inr (.inr (.inr ⟨f, hf, hku⟩))
  · rw [AttackerRules.kdRulesOf_conclusions Sig hkd] at hfp; simp at hfp
  · rw [hkdt] at hfp; simp [AttackerRules.kdTheoryRule] at hfp
  · rw [hkdu] at hfp; simp [AttackerRules.kdUnionRule] at hfp
  · rcases hs.conclusion_shape hps hfp with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- **`KD` producers.**  A step concluding `KD t` fired `irecv`, a destruction rule of one of
the axioms — the outermost, `kdApply`, or one further down, a `kdRule` — the
theory-deconstruction rule of a theory symbol at one position, or the union-deconstruction rule
of a union symbol. -/
theorem kd_producer (hs : ProtocolSplit registry axioms ps thys unions) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KD t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.irecv Sig ∨
      (∃ ax ∈ axioms, step.lawfulRule = AttackerRules.kdApply Sig ax) ∨
      (∃ ax ∈ axioms, ∃ d ∈ AttackerRules.pathDestructions Sig ax.rule,
        step.lawfulRule.rule = AttackerRules.kdRule Sig ax.rule.rhs d) ∨
      (∃ f ∈ thys, Sig.isDestructor f = false ∧ ∃ i < Sig.funArity f,
        step.lawfulRule.rule = AttackerRules.kdTheoryRule Sig f i) ∨
      ∃ u ∈ unions, Sig.isDestructor u = false ∧ Sig.funArity u = 2 ∧
        step.lawfulRule.rule = AttackerRules.kdUnionRule Sig u := by
  obtain ⟨fp, hfp, hev⟩ := conclusion_pattern hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KD p := by
    cases fp with
    | KD p => exact ⟨p, rfl⟩
    | _ => simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFact.eval] at hev
  rcases rule_cases hs hmem with hb | ⟨f, _, hku⟩ | ⟨ax, hax, hkd⟩ | hkdt | hkdu | hps
  · rcases hb with h | h | h | h | h | h
    · rw [h] at hfp; simp [TextbookAttacker.fr] at hfp
    · rw [h] at hfp; simp [AttackerRules.coerce] at hfp
    · rw [h] at hfp; simp [AttackerRules.pub] at hfp
    · rw [h] at hfp; simp [AttackerRules.genFresh] at hfp
    · rw [h] at hfp; simp [AttackerRules.isend] at hfp
    · exact .inl h
  · rw [hku] at hfp; simp [AttackerRules.kuApplyRule] at hfp
  · rcases AttackerRules.mem_kdRulesOf Sig hkd with ⟨-, h⟩ | ⟨d, hd, h, -⟩
    · exact .inr (.inl ⟨ax, hax, h⟩)
    · exact .inr (.inr (.inl ⟨ax, hax, d, hd, h⟩))
  · exact .inr (.inr (.inr (.inl hkdt)))
  · exact .inr (.inr (.inr (.inr hkdu)))
  · rcases hs.conclusion_shape hps hfp with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- **`In` producers.**  Only `isend` concludes an `In` fact. -/
theorem in_producer (hs : ProtocolSplit registry axioms ps thys unions) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.In t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.isend Sig := by
  obtain ⟨fp, hfp, hev⟩ := conclusion_pattern hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.In p := by
    cases fp with
    | In p => exact ⟨p, rfl⟩
    | _ => simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFact.eval] at hev
  rcases rule_cases hs hmem with
    hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | ⟨f, _, _, i, _, hkdt⟩ | ⟨u, _, _, _, hkdu⟩ | hps
  · rcases hb with h | h | h | h | h | h
    · rw [h] at hfp; simp [TextbookAttacker.fr] at hfp
    · rw [h] at hfp; simp [AttackerRules.coerce] at hfp
    · rw [h] at hfp; simp [AttackerRules.pub] at hfp
    · rw [h] at hfp; simp [AttackerRules.genFresh] at hfp
    · exact h
    · rw [h] at hfp; simp [AttackerRules.irecv] at hfp
  · rw [hku] at hfp; simp [AttackerRules.kuApplyRule] at hfp
  · rw [AttackerRules.kdRulesOf_conclusions Sig hkd] at hfp; simp at hfp
  · rw [hkdt] at hfp; simp [AttackerRules.kdTheoryRule] at hfp
  · rw [hkdu] at hfp; simp [AttackerRules.kdUnionRule] at hfp
  · rcases hs.conclusion_shape hps hfp with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- **`Out` producers.**  Only protocol rules conclude an `Out` fact. -/
theorem out_producer (hs : ProtocolSplit registry axioms ps thys unions) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.Out t ∈ step.conclusion) :
    step.lawfulRule ∈ ps := by
  obtain ⟨fp, hfp, hev⟩ := conclusion_pattern hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.Out p := by
    cases fp with
    | Out p => exact ⟨p, rfl⟩
    | _ => simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFact.eval] at hev
  rcases rule_cases hs hmem with
    hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | ⟨f, _, _, i, _, hkdt⟩ | ⟨u, _, _, _, hkdu⟩ | hps
  · rcases hb with h | h | h | h | h | h
    · rw [h] at hfp; simp [TextbookAttacker.fr] at hfp
    · rw [h] at hfp; simp [AttackerRules.coerce] at hfp
    · rw [h] at hfp; simp [AttackerRules.pub] at hfp
    · rw [h] at hfp; simp [AttackerRules.genFresh] at hfp
    · rw [h] at hfp; simp [AttackerRules.isend] at hfp
    · rw [h] at hfp; simp [AttackerRules.irecv] at hfp
  · rw [hku] at hfp; simp [AttackerRules.kuApplyRule] at hfp
  · rw [AttackerRules.kdRulesOf_conclusions Sig hkd] at hfp; simp at hfp
  · rw [hkdt] at hfp; simp [AttackerRules.kdTheoryRule] at hfp
  · rw [hkdu] at hfp; simp [AttackerRules.kdUnionRule] at hfp
  · exact hps

/-- **Protocol-action emitters.**  Only protocol rules emit a protocol action. -/
theorem protoAction_emitter (hs : ProtocolSplit registry axioms ps thys unions) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {a : Sig.ActionSym} {args : List Sig.GTerm}
    (hL : GAction.ProtoAction a args ∈ step.label) :
    step.lawfulRule ∈ ps := by
  obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hL
  obtain ⟨s, pats, rfl⟩ : ∃ s pats, ap = GActionPattern.ProtoAction s pats := by
    cases ap with
    | ProtoAction s pats => exact ⟨s, pats, rfl⟩
    | _ => simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GAction.eval] at hev
  rcases rule_cases hs hmem with
    hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | ⟨f, _, _, i, _, hkdt⟩ | ⟨u, _, _, _, hkdu⟩ | hps
  · rcases hb with h | h | h | h | h | h
    · rw [h] at hap; simp [TextbookAttacker.fr] at hap
    · rw [h] at hap; simp [AttackerRules.coerce] at hap
    · rw [h] at hap; simp [AttackerRules.pub] at hap
    · rw [h] at hap; simp [AttackerRules.genFresh] at hap
    · rw [h] at hap; simp [AttackerRules.isend] at hap
    · rw [h] at hap; simp [AttackerRules.irecv] at hap
  · rw [hku] at hap; simp [AttackerRules.kuApplyRule] at hap
  · rw [AttackerRules.kdRulesOf_actions Sig hkd] at hap; simp at hap
  · rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
  · rw [hkdu] at hap; simp [AttackerRules.kdUnionRule] at hap
  · exact hps

end Classification

/-! ## Two consequences every instance needs -/

section Consequences

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {thys unions : List Sig.FunSym}

/-- **Every reachable `KU` fact was logged.**  The rules concluding `KU` — `coerce`, `pub`,
`gen_fresh` and every construction rule — label their step with `KU` of the conclusion, as
Tamarin's do, so a `KU t` available after `q` steps was a `KU t` action at an earlier step. -/
theorem ku_logged (hs : ProtocolSplit registry axioms ps thys unions) {dt : GDetailedTrace Sig}
    {q : Nat} {t : Sig.GTerm} (h : KUAt registry dt q t) :
    ∃ j, ∃ hj : j < dt.length, j < q ∧ GAction.KU t ∈ (dt[j]'hj).label := by
  obtain ⟨s, hpre, hKU⟩ := h
  obtain ⟨j, hj, hjq, hconcl, hrule, _⟩ := fact_origin hpre hKU
  refine ⟨j, hj, hjq, ?_⟩
  rcases ku_producer hs hrule hconcl with h | h | h | ⟨f, _, h⟩
  · exact ku_label_of_conclusion (pat := GTermPattern.x) (by rw [h]; rfl) (by rw [h]; rfl)
      hconcl
  · exact ku_label_of_conclusion (pat := GTermPattern.x) (by rw [h]; rfl) (by rw [h]; rfl)
      hconcl
  · exact ku_label_of_conclusion (pat := GTermPattern.x) (by rw [h]; rfl) (by rw [h]; rfl)
      hconcl
  · exact ku_label_of_conclusion (by rw [h]; rfl) (by rw [h]; rfl) hconcl

/-- **Network input is attacker knowledge.**  `isend` is the only producer of `In t`, and it
consumes `KU t`; so a reachable `In t` after `r` steps had a reachable `KU t` strictly
earlier. -/
theorem in_ku (hs : ProtocolSplit registry axioms ps thys unions) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {r : Nat} {s : GState Sig}
    (hpre : GSteps registry initialState (dt.take r) s) {t : Sig.GTerm}
    (hIn : GFact.In t ∈ s) :
    ∃ j, j < r ∧ KUAt registry dt j t := by
  obtain ⟨j, hj, hjr, hconcl, hrule, _⟩ := fact_origin hpre hIn
  have hisend := in_producer hs hrule hconcl
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨s0, _, hpre0, htrans⟩ := hsteps.decompose hj
  refine ⟨j, hjr, s0, hpre0, htrans.premise_avail _ ?_⟩
  have ht : t = (dt[j]'hj).theory.normTerm ((dt[j]'hj).valuation ⟨0⟩) := by
    rw [GStep.conclusion, hisend] at hconcl
    simpa [AttackerRules.isend, GTermPattern.x, GTermPattern.x_id] using hconcl
  rw [GStep.mem_premise, hisend]
  exact ⟨.KU GTermPattern.x, by simp [AttackerRules.isend], by
    simp [GTermPattern.x, ht]⟩

end Consequences

/-! ## The induction -/

/-- The induction hypothesis handed to each case: every `P`-term known strictly before `p`
already yields the goal at `p` (the monotone lift of the strong induction hypothesis). -/
def Below (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) (P : Sig.GTerm → Prop)
    (G : Nat → Prop) (p : Nat) : Prop :=
  ∀ q, q < p → ∀ T, P T → KnownAt registry dt q T → G p

/-- **Strong induction over attacker knowledge.**  For a standard registry split as the
default attacker for `axioms`, theory symbols `thys` and union symbols `unions` followed by
protocol rules `ps`, a term predicate `P` and a goal `G` monotone in the position: if every way
a `KU`/`KD` fact about a `P`-term can arise yields the goal — given that every `P`-term known
*earlier* does — then every `P`-term known after `p` steps yields the goal at `p`.

The cases, one per attacker rule that concludes `KU` or `KD` (the step is `q < p`):

* `hatom` — `pub` or `gen_fresh` concluded `KU T` for an atom `T` (a public constant, or a
  fresh name by the registry's fresh-payload discipline), and logged it at `q`;
* `hctor` — a construction rule `kuApply f` at a non-destructor `f` concluded
  `KU (norm (f as))` from `KU (norm a)` for every `a ∈ as`, all known after `q` steps, and
  logged it at `q`;
* `hout` — `irecv` turned an `Out T` into `KD T`; the hypothesis gets the **protocol step**
  `r < p` that concluded `Out T`, its side conditions, and its premises, available after
  `r` steps;
* `hkd` — the outermost destruction rule of axiom `ax`, `kdApply ax`, concluded
  `KD (norm (rhs ρ))` from `KD (norm (carrier ρ))` for the argument(s) containing the rhs and
  `KU` of the others, all known after `q` steps;
* `hkdTheory` — the theory-deconstruction rule of a theory symbol `f ∈ thys` at position `i`
  concluded `KD (norm (f as))` (no label) from `KD (norm as[i])` and `KU (norm as[j])` for
  `j ≠ i`, all known after `q` steps; the hypothesis also gets the summary "every argument was
  known", which is all an instance whose argument at a theory head is "the `P`-subterm sits
  in some argument" needs — the very argument of its `hctor` case at a theory head.  For
  `thys = []` it is vacuous: pass `(by simp)`;
* `hkdPath` — a destruction rule of axiom `ax` below the root, `kdRule` of one of its
  `pathDestructions` (Tamarin's `d_0_0_dec_enc`), concluded `KD (norm (rhs ρ))` from `KD` of
  its carrier, a subterm of an argument containing the rhs, and `KU` of its keys, all known
  after `q` steps.  For axioms with no such rule it is vacuous: pass
  `(kdPath_vacuous (by decide))`;
* `hkdUnion` — the union-deconstruction rule of a union symbol `u ∈ unions` concluded
  `KD (norm a)` (no label) from `KD (norm (u(a, b)))`, known after `q` steps.  The premise is a
  normal form, so `a` ranges over every non-empty proper sub-multiset of the union: an instance
  closes the case with `Below` once its `P` passes from `norm a` to `norm (u(a, b))`.  For
  `unions = []` it is vacuous: pass `(by simp)`.

`coerce` (`KD T` to `KU T`) is closed here: its premise is the same term, known earlier.

`knowledge_induction_steps` is the same induction, with more of the steps given to two cases:
`hctor` also gets the rule of the construction step and its instance, and `hout` gets the step of
`irecv` that received the output.  An instance needs them when its goal names a step, such as
the construction of a term or the receipt of an honest output. -/
theorem knowledge_induction_steps {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {thys unions : List Sig.FunSym}
    (hstd : registry.StandardWith thys unions)
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hs : ProtocolSplit registry axioms ps thys unions)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (P : Sig.GTerm → Prop) (G : Nat → Prop)
    (hmono : ∀ p p', p ≤ p' → G p → G p')
    (hatom : ∀ p q (hq : q < dt.length), q < p → ∀ T, P T → (T.IsConst ∨ T.IsFresh) →
      GAction.KU T ∈ (dt[q]'hq).label → G p)
    (hctor : ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ (f : Sig.FunSym) (as : List Sig.GTerm), Sig.isDestructor f = false →
      (∀ a ∈ as, KUAt registry dt q (registry.theory.normTerm a)) →
      GAction.KU (registry.theory.normTerm (.func f as)) ∈ (dt[q]'hq).label →
      P (registry.theory.normTerm (.func f as)) →
      (dt[q]'hq).lawfulRule.rule = AttackerRules.kuApplyRule Sig f →
      as = (List.range (Sig.funArity f)).map (fun n => (dt[q]'hq).valuation ⟨n⟩) → G p)
    (hout : ∀ p, Below registry dt P G p → ∀ r (hr : r < dt.length), r < p →
      (dt[r]'hr).lawfulRule ∈ ps → (dt[r]'hr).sideConditionsHold →
      (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
      ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → P T →
      (∃ q, ∃ hq : q < dt.length, r < q ∧ q < p ∧
        (dt[q]'hq).lawfulRule = AttackerRules.irecv Sig ∧ GFact.KD T ∈ (dt[q]'hq).conclusion) →
      G p)
    (hkd : ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ ax ∈ axioms, (dt[q]'hq).lawfulRule = AttackerRules.kdApply Sig ax →
      (∀ a ∈ ax.rule.args, ax.rule.rhs.occursIn a = true →
        KDAt registry dt q (registry.theory.normTerm (a.eval (dt[q]'hq).valuation))) →
      (∀ a ∈ ax.rule.args, ax.rule.rhs.occursIn a = false →
        KUAt registry dt q (registry.theory.normTerm (a.eval (dt[q]'hq).valuation))) →
      P (registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p)
    (hkdTheory : ∀ p, Below registry dt P G p → ∀ q, q < dt.length → q < p →
      ∀ f ∈ thys, Sig.isDestructor f = false →
      ∀ (as : List Sig.GTerm) (i : Nat) (hi : i < as.length),
      KDAt registry dt q (registry.theory.normTerm (as[i]'hi)) →
      (∀ j (hj : j < as.length), j ≠ i →
        KUAt registry dt q (registry.theory.normTerm (as[j]'hj))) →
      (∀ a ∈ as, KnownAt registry dt q (registry.theory.normTerm a)) →
      P (registry.theory.normTerm (.func f as)) → G p)
    (hkdPath : ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ ax ∈ axioms, ∀ d ∈ AttackerRules.pathDestructions Sig ax.rule,
      (dt[q]'hq).lawfulRule.rule = AttackerRules.kdRule Sig ax.rule.rhs d →
      KDAt registry dt q (registry.theory.normTerm (d.carrier.eval (dt[q]'hq).valuation)) →
      (∀ k ∈ d.keys,
        KUAt registry dt q (registry.theory.normTerm (k.eval (dt[q]'hq).valuation))) →
      P (registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p)
    (hkdUnion : ∀ p, Below registry dt P G p → ∀ q, q < dt.length → q < p →
      ∀ u ∈ unions, Sig.isDestructor u = false → ∀ a b : Sig.GTerm,
      KDAt registry dt q (registry.theory.normTerm (.func u [a, b])) →
      P (registry.theory.normTerm a) → G p) :
    ∀ p T, P T → KnownAt registry dt p T → G p := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
  have below : Below registry dt P G p :=
    fun q hq T hP hK => hmono q p (Nat.le_of_lt hq) (ih q hq T hP hK)
  intro T hP hK
  obtain ⟨_final, hsteps⟩ := htr
  rcases hK with ⟨s, hpre, hKU⟩ | ⟨s, hpre, hKD⟩
  · -- a `KU T` fact
    obtain ⟨q, hq, hqp, hconcl, hrule, hside⟩ := fact_origin hpre hKU
    obtain ⟨s0, _, hpre0, htrans⟩ := hsteps.decompose hq
    have hth : (dt[q]'hq).theory = registry.theory :=
      registry.step_theory ⟨_final, hsteps⟩ hq
    rcases ku_producer hs hrule hconcl with h | h | h | ⟨f, hnd, h⟩
    · -- `coerce`: the premise `KD T` was known after `q` steps
      have hT : T = (dt[q]'hq).theory.normTerm ((dt[q]'hq).valuation ⟨0⟩) := by
        rw [GStep.conclusion, h] at hconcl
        simpa [AttackerRules.coerce, GTermPattern.x, GTermPattern.x_id] using hconcl
      have hKD : GFact.KD T ∈ s0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise, h]
        exact ⟨.KD GTermPattern.x, by simp [AttackerRules.coerce], by
          simp [GTermPattern.x, hT]⟩
      exact below q hqp T hP (.inr ⟨s0, hpre0, hKD⟩)
    · -- `pub`: a public constant
      have hlab := ku_label_of_conclusion (pat := GTermPattern.x) (by rw [h]; rfl)
        (by rw [h]; rfl) hconcl
      exact hatom p q hq hqp T hP (.inl (AttackerRules.pub_concludes_const hq h hconcl hside))
        hlab
    · -- `gen_fresh`: a fresh name, by the fresh-payload discipline
      have hlab := ku_label_of_conclusion (pat := GTermPattern.x) (by rw [h]; rfl)
        (by rw [h]; rfl) hconcl
      have hFr : GFact.Fr T ∈ s0 := htrans.premise_avail _
        (Multiset.mem_filter.mp (AttackerRules.genFresh_consumes_fresh hq h hconcl)).1
      exact hatom p q hq hqp T hP (.inr (reachable_Fr_isFresh registry hstd.1 hpre0 hFr)) hlab
    · -- `kuApply f`: every argument was known after `q` steps
      have hlab := ku_label_of_conclusion (by rw [h]; rfl) (by rw [h]; rfl) hconcl
      set as : List Sig.GTerm :=
        (List.range (Sig.funArity f)).map fun n => (dt[q]'hq).valuation ⟨n⟩ with has
      have hT : T = registry.theory.normTerm (.func f as) := by
        rw [GStep.conclusion, h] at hconcl
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func,
          List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
        rw [hconcl, hth]
      have hargs : ∀ a ∈ as, KUAt registry dt q (registry.theory.normTerm a) := by
        intro a ha
        rw [has, List.mem_map] at ha
        obtain ⟨n, hn, rfl⟩ := ha
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        refine ⟨.KU (.metaVar ⟨n⟩), ?_, by simp [hth]⟩
        simp only [AttackerRules.kuApplyRule, List.mem_map]
        exact ⟨.metaVar ⟨n⟩, ⟨n, hn, rfl⟩, rfl⟩
      rw [hT] at hP hlab
      exact hctor p below q hq hqp f as hnd hargs hlab hP h has
  · -- a `KD T` fact
    obtain ⟨q, hq, hqp, hconcl, hrule, _⟩ := fact_origin hpre hKD
    obtain ⟨s0, _, hpre0, htrans⟩ := hsteps.decompose hq
    have hth : (dt[q]'hq).theory = registry.theory :=
      registry.step_theory ⟨_final, hsteps⟩ hq
    rcases kd_producer hs hrule hconcl with
      h | ⟨ax, hax, h⟩ | ⟨ax, hax, d, hd, h⟩ | ⟨f, hf, hnd, i, hi, h⟩ | ⟨u, hu, hnd, -, h⟩
    · -- `irecv`: the protocol step that sent `Out T`
      have hT : T = (dt[q]'hq).theory.normTerm ((dt[q]'hq).valuation ⟨0⟩) := by
        rw [GStep.conclusion, h] at hconcl
        simpa [AttackerRules.irecv, GTermPattern.x, GTermPattern.x_id] using hconcl
      have hOut : GFact.Out T ∈ s0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise, h]
        exact ⟨.Out GTermPattern.x, by simp [AttackerRules.irecv], by
          simp [GTermPattern.x, hT]⟩
      obtain ⟨r, hr, hrq, hOutC, hrrule, hrside⟩ := fact_origin hpre0 hOut
      obtain ⟨sr, _, hprer, htransr⟩ := hsteps.decompose hr
      exact hout p below r hr (Nat.lt_trans hrq hqp) (out_producer hs hrrule hOutC) hrside
        ⟨sr, hprer, htransr.premise_avail⟩ T hOutC hP ⟨q, hq, hrq, hqp, h, hconcl⟩
    · -- `kdApply ax`: the carrier was known after `q` steps
      have hT : T = registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation) := by
        rw [GStep.conclusion, h] at hconcl
        simpa [AttackerRules.kdApply, AttackerRules.kdApplyRule, hth] using hconcl
      have hcar : ∀ a ∈ ax.rule.args, ax.rule.rhs.occursIn a = true →
          KDAt registry dt q (registry.theory.normTerm (a.eval (dt[q]'hq).valuation)) := by
        intro a ha hocc
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        refine ⟨.KD a, ?_, by simp [hth]⟩
        simp only [AttackerRules.kdApply, AttackerRules.kdApplyRule, List.mem_map]
        exact ⟨a, ha, by rw [ite_eq_left hocc]⟩
      have hkey : ∀ a ∈ ax.rule.args, ax.rule.rhs.occursIn a = false →
          KUAt registry dt q (registry.theory.normTerm (a.eval (dt[q]'hq).valuation)) := by
        intro a ha hocc
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        refine ⟨.KU a, ?_, by simp [hth]⟩
        simp only [AttackerRules.kdApply, AttackerRules.kdApplyRule, List.mem_map]
        exact ⟨a, ha, by rw [ite_eq_right (by simp [hocc])]⟩
      rw [hT] at hP
      exact hkd p below q hq hqp ax hax h hcar hkey hP
    · -- a destruction rule below the root: its carrier `KD`, its keys `KU`, after `q` steps
      have hT : T = registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation) := by
        rw [GStep.conclusion, h] at hconcl
        simpa [AttackerRules.kdRule, hth] using hconcl
      have hcar : KDAt registry dt q
          (registry.theory.normTerm (d.carrier.eval (dt[q]'hq).valuation)) := by
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        exact ⟨.KD d.carrier, by simp [AttackerRules.kdRule], by simp [hth]⟩
      have hkey : ∀ k ∈ d.keys,
          KUAt registry dt q (registry.theory.normTerm (k.eval (dt[q]'hq).valuation)) := by
        intro k hk
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        exact ⟨.KU k, by simp [AttackerRules.kdRule, hk], by simp [hth]⟩
      rw [hT] at hP
      exact hkdPath p below q hq hqp ax hax d hd h hcar hkey hP
    · -- `kdTheory f i`: argument `i` was `KD`, the others `KU`, after `q` steps
      set as : List Sig.GTerm :=
        (List.range (Sig.funArity f)).map fun n => (dt[q]'hq).valuation ⟨n⟩ with has
      have hlen : as.length = Sig.funArity f := by simp [has]
      have hget : ∀ j (hj : j < as.length), as[j]'hj = (dt[q]'hq).valuation ⟨j⟩ := by
        intro j hj; simp [has]
      have hT : T = registry.theory.normTerm (.func f as) := by
        rw [GStep.conclusion, h] at hconcl
        simp only [AttackerRules.kdTheoryRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KD, GFact.KD.injEq, GTermPattern.eval_func,
          List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
        rw [hconcl, hth]
      have hprem : ∀ j (hj : j < as.length),
          (if j = i then GFact.KD (registry.theory.normTerm (as[j]'hj))
            else GFact.KU (registry.theory.normTerm (as[j]'hj))) ∈ s0 := by
        intro j hj
        refine htrans.premise_avail _ ?_
        rw [GStep.mem_premise, h]
        refine ⟨if j = i then .KD (.metaVar ⟨j⟩) else .KU (.metaVar ⟨j⟩), ?_, ?_⟩
        · simp only [AttackerRules.kdTheoryRule, List.mem_map, List.mem_range]
          exact ⟨j, hlen ▸ hj, rfl⟩
        · by_cases hji : j = i <;> simp [hji, hth, hget]
      have hi' : i < as.length := hlen ▸ hi
      have hKD : KDAt registry dt q (registry.theory.normTerm (as[i]'hi')) :=
        ⟨s0, hpre0, by simpa using hprem i hi'⟩
      have hKU : ∀ j (hj : j < as.length), j ≠ i →
          KUAt registry dt q (registry.theory.normTerm (as[j]'hj)) := by
        intro j hj hji
        exact ⟨s0, hpre0, by simpa [hji] using hprem j hj⟩
      have hknown : ∀ a ∈ as, KnownAt registry dt q (registry.theory.normTerm a) := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
        by_cases hji : j = i
        · subst hji; exact .inr hKD
        · exact .inl (hKU j hj hji)
      rw [hT] at hP
      exact hkdTheory p below q hq hqp f hf hnd as i hi' hKD hKU hknown hP
    · -- `kdUnion u`: the union was `KD` after `q` steps
      have hT : T = registry.theory.normTerm ((dt[q]'hq).valuation ⟨0⟩) := by
        rw [GStep.conclusion, h] at hconcl
        simpa [AttackerRules.kdUnionRule, hth] using hconcl
      have hKD : KDAt registry dt q (registry.theory.normTerm
          (.func u [(dt[q]'hq).valuation ⟨0⟩, (dt[q]'hq).valuation ⟨1⟩])) := by
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        exact ⟨.KD (.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩]), by simp [AttackerRules.kdUnionRule],
          by simp [hth]⟩
      rw [hT] at hP
      exact hkdUnion p below q hq hqp u hu hnd _ _ hKD hP

/-- **Strong induction over attacker knowledge** (`knowledge_induction_steps`, whose docstring
lists the cases), for an instance that needs neither the rule of a construction step nor the
receipt of an output. -/
theorem knowledge_induction {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {thys unions : List Sig.FunSym}
    (hstd : registry.StandardWith thys unions)
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    (hs : ProtocolSplit registry axioms ps thys unions)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (P : Sig.GTerm → Prop) (G : Nat → Prop)
    (hmono : ∀ p p', p ≤ p' → G p → G p')
    (hatom : ∀ p q (hq : q < dt.length), q < p → ∀ T, P T → (T.IsConst ∨ T.IsFresh) →
      GAction.KU T ∈ (dt[q]'hq).label → G p)
    (hctor : ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ (f : Sig.FunSym) (as : List Sig.GTerm), Sig.isDestructor f = false →
      (∀ a ∈ as, KUAt registry dt q (registry.theory.normTerm a)) →
      GAction.KU (registry.theory.normTerm (.func f as)) ∈ (dt[q]'hq).label →
      P (registry.theory.normTerm (.func f as)) → G p)
    (hout : ∀ p, Below registry dt P G p → ∀ r (hr : r < dt.length), r < p →
      (dt[r]'hr).lawfulRule ∈ ps → (dt[r]'hr).sideConditionsHold →
      (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
      ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → P T → G p)
    (hkd : ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ ax ∈ axioms, (dt[q]'hq).lawfulRule = AttackerRules.kdApply Sig ax →
      (∀ a ∈ ax.rule.args, ax.rule.rhs.occursIn a = true →
        KDAt registry dt q (registry.theory.normTerm (a.eval (dt[q]'hq).valuation))) →
      (∀ a ∈ ax.rule.args, ax.rule.rhs.occursIn a = false →
        KUAt registry dt q (registry.theory.normTerm (a.eval (dt[q]'hq).valuation))) →
      P (registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p)
    (hkdTheory : ∀ p, Below registry dt P G p → ∀ q, q < dt.length → q < p →
      ∀ f ∈ thys, Sig.isDestructor f = false →
      ∀ (as : List Sig.GTerm) (i : Nat) (hi : i < as.length),
      KDAt registry dt q (registry.theory.normTerm (as[i]'hi)) →
      (∀ j (hj : j < as.length), j ≠ i →
        KUAt registry dt q (registry.theory.normTerm (as[j]'hj))) →
      (∀ a ∈ as, KnownAt registry dt q (registry.theory.normTerm a)) →
      P (registry.theory.normTerm (.func f as)) → G p)
    (hkdPath : ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ ax ∈ axioms, ∀ d ∈ AttackerRules.pathDestructions Sig ax.rule,
      (dt[q]'hq).lawfulRule.rule = AttackerRules.kdRule Sig ax.rule.rhs d →
      KDAt registry dt q (registry.theory.normTerm (d.carrier.eval (dt[q]'hq).valuation)) →
      (∀ k ∈ d.keys,
        KUAt registry dt q (registry.theory.normTerm (k.eval (dt[q]'hq).valuation))) →
      P (registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p)
    (hkdUnion : ∀ p, Below registry dt P G p → ∀ q, q < dt.length → q < p →
      ∀ u ∈ unions, Sig.isDestructor u = false → ∀ a b : Sig.GTerm,
      KDAt registry dt q (registry.theory.normTerm (.func u [a, b])) →
      P (registry.theory.normTerm a) → G p) :
    ∀ p T, P T → KnownAt registry dt p T → G p :=
  knowledge_induction_steps hstd hs htr P G hmono hatom
    (fun p below q hq hqp f as hnd hargs hlab hP _ _ =>
      hctor p below q hq hqp f as hnd hargs hlab hP)
    (fun p below r hr hrp hmem hside hpre T hOut hP _ =>
      hout p below r hr hrp hmem hside hpre T hOut hP)
    hkd hkdTheory hkdPath hkdUnion

/-- `knowledge_induction`'s case for destruction rules below the root holds vacuously when no
axiom has such a rule: when the rhs of every axiom sits directly below the root of its one
carrier, as in every builtin's equation. -/
theorem kdPath_vacuous {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {P : Sig.GTerm → Prop} {G : Nat → Prop}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    (h : axioms.all (fun ax => (AttackerRules.pathDestructions Sig ax.rule).isEmpty) = true) :
    ∀ p, Below registry dt P G p → ∀ q (hq : q < dt.length), q < p →
      ∀ ax ∈ axioms, ∀ d ∈ AttackerRules.pathDestructions Sig ax.rule,
      (dt[q]'hq).lawfulRule.rule = AttackerRules.kdRule Sig ax.rule.rhs d →
      KDAt registry dt q (registry.theory.normTerm (d.carrier.eval (dt[q]'hq).valuation)) →
      (∀ k ∈ d.keys,
        KUAt registry dt q (registry.theory.normTerm (k.eval (dt[q]'hq).valuation))) →
      P (registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p := by
  intro _ _ _ _ _ ax hax d hd
  have hnil := List.all_eq_true.mp h ax hax
  rw [List.isEmpty_iff] at hnil
  rw [hnil] at hd
  simp at hd

/-! ## Subterms of atoms and applications -/

/-- The only subterm of an atom is the atom. -/
theorem eq_of_isSubterm_atom {TSig : GTermSignature} {u t : GTerm TSig}
    (h : u.IsSubterm t) (ht : t.IsConst ∨ t.IsFresh) : u = t := by
  cases h with
  | refl => rfl
  | func _ _ => rcases ht with ht | ht <;> exact absurd ht id

/-- A subterm of an application is the application or a subterm of an argument. -/
theorem isSubterm_func_cases {TSig : GTermSignature} {u : GTerm TSig} {f : TSig.FunSym}
    {args : List (GTerm TSig)} (h : u.IsSubterm (.func f args)) :
    u = .func f args ∨ ∃ a ∈ args, u.IsSubterm a := by
  cases h with
  | refl => exact .inl rfl
  | func ha h => exact .inr ⟨_, ha, h⟩

/-! ## The carrier fact for theory heads -/

/-- **Alien subterms of a theory-headed normal form, over `builtin ⊎ destructors`.**  At a
symbol `f` of the base theory `R`, a subterm of the combined normal form of `f(args)` whose
head is foreign to `R` (or which is an atom) occurs inside the normal form of some argument.
This is `RTheory.Composable.alien_subterm` pushed through the destructor layer, which never
fires at a theory symbol. -/
theorem withDestructors_alien_subterm {TSig : GTermSignature} (R : RTheory TSig)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R)
    {f : TSig.FunSym} (hf : R.isOpaque f = false) (args : List (GTerm TSig)) {u : GTerm TSig}
    (hu : u.IsSubterm ((RTheory.withDestructors R D hc hd).rNorm (.func f args)))
    (hhead : ∀ g bs, u = .func g bs → R.isOpaque g = true) :
    ∃ a ∈ args, u.IsSubterm ((RTheory.withDestructors R D hc hd).rNorm a) := by
  have hnone : D.ruleFor f = none := by
    cases h : D.ruleFor f with
    | none => rfl
    | some r =>
        obtain ⟨hr, hhd⟩ := D.ruleFor_some h
        have := hd.head_opaque r hr
        rw [hhd, hf] at this
        exact absurd this (by simp)
  rw [withDestructors_rNorm R D hc hd, Normalization.norm_func,
    destrTop_of_none R D hnone] at hu
  obtain ⟨c, hc', hsub⟩ := hc.alien_subterm f hf _ u hu hhead
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc'
  exact ⟨a, ha, hsub⟩

end Tamalean.Metatheory.KnowledgeInvariant
