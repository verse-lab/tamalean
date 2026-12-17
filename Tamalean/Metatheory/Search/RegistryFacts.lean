module

public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
public import Tamalean.Engine.Search.Reachable
public import Tamalean.Engine.Normalized.RegistryEvidence
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Metatheory.Normalized.RegistrySound

/-!
# The facts about a registry the frontend builds, proved once

Every registry the frontend builds is the default attacker followed by the model's rules, each of
protocol role (`KnowledgeInvariant.ProtocolSplit`).  Several checks the proofs read of a registry
(that only `isend` concludes `In`, that every rule concluding a `KU` logs it, that the registry has
the attacker's rules, that every side condition is a sort condition on a variable, …) hold of every
such registry, whatever its signature, its equations and its rules: of the default attacker's
rules by their definition, and of a protocol rule by the validity it passed where it was declared
(`GProtocolRule.valid`), or by the split, which says that every protocol rule is constructor-only,
as validity does not.  This file proves each of them once (`ProtocolSplit.kuLoggedB`, …), so
that no model decides them again:

* **the record of facts the completeness statements' scope asks of a registry** (`RegistryFacts`,
  the registry's part of `Refutation.Search.ModelScope`), which every split registry has
  (`RegistryFacts.ofSplit`);
* **the registry's evidence** (`RegistryEvidence.ofSplit`), whose Booleans are literals, every one
  `true` but the one about the rules that conclude `KD`, which a model decides (a destructor
  equation with a ground right-hand side gives a rule outside it); it is the checks' own record
  (`RegistryEvidence.ofSplit_eq_ofChecks`);
* **what the merges' evidence needs** (`MergeFacts.ofSplit`), and the part of a transparent
  head's requirements that the default attacker's rules meet (`TransparentHead.okB_of_split`).

The frontend emits the split once per registry (`<registry>_split`), and these from it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace KnowledgeInvariant.ProtocolSplit

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {thys unions : List Sig.FunSym}

/-! ## The kinds of rule -/

/-- **A rule of a split registry is of one of four kinds**: one of the six fixed attacker rules,
a construction rule (`AttackerRules.kuApplyRule`), a rule that concludes one `KD` and logs nothing
under no side condition (a deconstruction rule of the attacker: of an equation, of a theory symbol
or of a union), or a protocol rule. -/
theorem rule_kinds (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules) :
    (lr = TextbookAttacker.fr Sig ∨ lr = AttackerRules.coerce Sig ∨ lr = AttackerRules.pub Sig ∨
      lr = AttackerRules.genFresh Sig ∨ lr = AttackerRules.isend Sig ∨
      lr = AttackerRules.irecv Sig) ∨
    (∃ f, lr.rule = AttackerRules.kuApplyRule Sig f) ∨
    (lr.rule.actions = [] ∧ lr.rule.sideConditions = [] ∧
      ∃ q, lr.rule.conclusions = [.KD q]) ∨
    lr ∈ ps := by
  rcases rule_cases hs hmem with hb | ⟨f, -, hf⟩ | ⟨ax, -, hkd⟩ | ⟨f, -, -, i, -, hr⟩ |
    ⟨u, -, -, -, hr⟩ | hp
  · exact .inl hb
  · exact .inr (.inl ⟨f, hf⟩)
  · refine .inr (.inr (.inl ⟨AttackerRules.kdRulesOf_actions Sig hkd, ?_, _,
      AttackerRules.kdRulesOf_conclusions Sig hkd⟩))
    rcases AttackerRules.mem_kdRulesOf Sig hkd with ⟨-, rfl⟩ | ⟨d, -, hr, -⟩
    · rfl
    · rw [hr]; rfl
  · exact .inr (.inr (.inl ⟨by rw [hr]; rfl, by rw [hr]; rfl, _, by rw [hr]; rfl⟩))
  · exact .inr (.inr (.inl ⟨by rw [hr]; rfl, by rw [hr]; rfl, _, by rw [hr]; rfl⟩))
  · exact .inr (.inr (.inr hp))

/-- **A check of every rule passes on a split registry** where it passes on each kind of rule
(`rule_kinds`). -/
theorem all_rules (hs : ProtocolSplit registry axioms ps thys unions)
    {p : GLawfulProtocolRule Sig → Bool}
    (hbase : ∀ lr ∈ [TextbookAttacker.fr Sig, AttackerRules.coerce Sig, AttackerRules.pub Sig,
      AttackerRules.genFresh Sig, AttackerRules.isend Sig, AttackerRules.irecv Sig],
      p lr = true)
    (hku : ∀ lr f, lr.rule = AttackerRules.kuApplyRule Sig f → p lr = true)
    (hkd : ∀ lr q, lr.rule.actions = [] → lr.rule.sideConditions = [] →
      lr.rule.conclusions = [.KD q] → p lr = true)
    (hproto : ∀ lr ∈ ps, p lr = true) : registry.rules.all p = true :=
  List.all_eq_true.mpr fun lr hlr => by
    rcases hs.rule_kinds hlr with hb | ⟨f, hf⟩ | ⟨ha, hsc, q, hc⟩ | hp
    · exact hbase lr (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hb)
    · exact hku lr f hf
    · exact hkd lr q ha hsc hc
    · exact hproto lr hp

/-- A protocol rule of a split registry concludes `Out` and protocol facts only. -/
theorem conclusions_protocol (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hp : lr ∈ ps) : lr.rule.conclusionsProtocolOnly = true := by
  have hv := lr.valid
  rw [(hs.protocol_role lr hp).1] at hv
  exact GProtocolRule.conclusionsProtocolOnly_of_valid hv

/-- A protocol rule of a split registry logs protocol actions only. -/
theorem actions_protocol (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hp : lr ∈ ps) : lr.rule.actionsProtocolOnly = true := by
  have hv := lr.valid
  rw [(hs.protocol_role lr hp).1] at hv
  exact GProtocolRule.actionsProtocolOnly_of_valid hv

/-- A protocol rule of a split registry has side conditions on variables only. -/
theorem sides_protocol (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hp : lr ∈ ps) : lr.rule.sidesOnVariables = true := by
  have hv := lr.valid
  rw [(hs.protocol_role lr hp).1] at hv
  exact GProtocolRule.sidesOnVariables_of_valid_protocol hv

/-- A check of each conclusion that passes on `Out` and protocol facts passes on a protocol rule
of a split registry. -/
theorem conclusions_all (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hp : lr ∈ ps) {q : GFactPattern Sig → Bool}
    (hout : ∀ t, q (.Out t) = true) (hfact : ∀ s args, q (.ProtoFact s args) = true) :
    lr.rule.conclusions.all q = true :=
  List.all_eq_true.mpr fun fp hfp => by
    have := List.all_eq_true.mp (hs.conclusions_protocol hp) fp hfp
    cases fp <;> simp_all

/-- A check of each action that passes on protocol actions passes on a protocol rule of a split
registry. -/
theorem actions_all (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hp : lr ∈ ps) {q : GActionPattern Sig → Bool}
    (hact : ∀ s args, q (.ProtoAction s args) = true) : lr.rule.actions.all q = true :=
  List.all_eq_true.mpr fun ap hap => by
    have := List.all_eq_true.mp (hs.actions_protocol hp) ap hap
    cases ap <;> simp_all

/-! ## The checks, one by one -/

/-- **Every rule of a split registry is constructor-only** (`GRuleRegistry.constructorOnlyB`). -/
theorem constructorOnlyB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.constructorOnlyB = true := by
  have h := GRuleRegistry.rules_constructorOnly_of_default_protocol (axioms := axioms)
    (thys := thys) (unions := unions)
    (List.all_eq_true.mpr fun lr hlr => (hs.protocol_role lr hlr).2)
  rw [← hs.rules_eq] at h
  exact List.all_eq_true.mpr h

/-- **Every side condition of a rule of a split registry is a sort condition on a variable**
(`GRuleRegistry.sidesOnVariablesB`): the default attacker's are `isFresh ?0` of `fr` and
`isConst ?0` of `pub`, and a protocol rule's are by its validity (`sides_protocol`). -/
theorem sidesOnVariablesB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.sidesOnVariablesB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv, GTermPattern.x,
      GTermCondition.onVariable])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q _ hsc _ => by simp [hsc])
    (fun lr hp => hs.sides_protocol hp)

/-- **A sort condition on a variable applies no destructor.** -/
theorem _root_.Tamalean.Spec.GTermCondition.constructorOnly_of_onVariable
    {c : GTermCondition Sig.toGTermSignature} (h : c.onVariable = true) :
    c.constructorOnly = true := by
  cases c with
  | isFresh t => cases t <;> simp_all [GTermCondition.onVariable, GTermCondition.constructorOnly,
      GTerm.constructorOnly]
  | isConst t => cases t <;> simp_all [GTermCondition.onVariable, GTermCondition.constructorOnly,
      GTerm.constructorOnly]

/-- **Side conditions on variables apply no destructor**, on every registry:
`GRuleRegistry.sidesOnVariablesB` gives `GRuleRegistry.sidesConstructorOnlyB`. -/
theorem _root_.Tamalean.Engine.GRuleRegistry.sidesConstructorOnlyB_of_sidesOnVariablesB
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : registry.sidesOnVariablesB = true) :
    registry.sidesConstructorOnlyB = true :=
  List.all_eq_true.mpr fun lr hlr => List.all_eq_true.mpr fun c hc =>
    GTermCondition.constructorOnly_of_onVariable
      (List.all_eq_true.mp (List.all_eq_true.mp h lr hlr) c hc)

/-- **A split registry has the attacker's rules the checker builds nodes of**
(`GRuleRegistry.attackerRulesB`): `fr`, `isend`, `irecv`, `coerce` and every construction rule
are among the default attacker's. -/
theorem attackerRulesB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.attackerRulesB = true := by
  simp only [GRuleRegistry.attackerRulesB, hs.rules_eq, defaultAttackerRules, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_append, List.mem_cons, true_or, or_true,
    and_true, true_and]
  exact fun lr hlr => .inl (.inl (.inl (.inl (.inr hlr))))

/-- **A split registry has the attacker's rules that derive a name**
(`GRuleRegistry.nameRulesB`): `pub` and `gen_fresh`. -/
theorem nameRulesB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.nameRulesB = true := by
  simp [GRuleRegistry.nameRulesB, hs.rules_eq, defaultAttackerRules]

/-- **Every rule of a split registry that concludes `KU p` logs `KU p`**
(`GRuleRegistry.kuLoggedB`): `coerce`, `pub`, `gen_fresh` and the construction rules do, and no
other rule concludes a `KU`. -/
theorem kuLoggedB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.kuLoggedB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q _ _ hc => by simp [hc])
    (fun lr hp => hs.conclusions_all hp (fun _ => rfl) (fun _ _ => rfl))

/-- **Every rule of a split registry that logs `KU p` concludes `KU p`**
(`GRuleRegistry.kuConcludedB`). -/
theorem kuConcludedB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.kuConcludedB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q ha _ _ => by simp [ha])
    (fun lr hp => hs.actions_all hp (fun _ _ => rfl))

/-- **Every rule of a split registry that concludes an `In` is `isend`**
(`GRuleRegistry.inOnlyFromSendB`). -/
theorem inOnlyFromSendB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.inOnlyFromSendB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q _ _ hc => by simp [hc])
    (fun lr hp => hs.conclusions_all hp (fun _ => rfl) (fun _ _ => rfl))

/-- **Every rule of a split registry that concludes an `Fr` is `fr`**
(`GRuleRegistry.frOnlyFromFrB`). -/
theorem frOnlyFromFrB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.frOnlyFromFrB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q _ _ hc => by simp [hc])
    (fun lr hp => hs.conclusions_all hp (fun _ => rfl) (fun _ _ => rfl))

/-- **Only `fr` concludes an `Fr` or logs `Fresh` in a split registry, with its shape**
(`GRuleRegistry.frFromFreshB`). -/
theorem frFromFreshB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.frFromFreshB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv, GProtocolRule.isFrShapeB])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q ha _ hc => by simp [ha, hc])
    (fun lr hp => by
      rw [Bool.and_eq_true]
      exact ⟨hs.conclusions_all hp (fun _ => rfl) (fun _ _ => rfl),
        hs.actions_all hp (fun _ _ => rfl)⟩)

/-- **Every rule of a split registry that logs a `KU` or a `K` logs no other action**
(`GRuleRegistry.attackerActionsAloneB`). -/
theorem attackerActionsAloneB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.attackerActionsAloneB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule])
    (fun lr q ha _ _ => by simp [ha])
    (fun lr hp => hs.actions_all hp (fun _ _ => rfl))

/-- **Every rule of a split registry that logs `KU p` derives it alone**
(`GRuleRegistry.kuLogDerivesB`): its only conclusion is `KU p`, and it logs only `KU`. -/
theorem kuLogDerivesB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.kuLogDerivesB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv, GAction.isKU])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule, GAction.isKU])
    (fun lr q ha _ _ => by simp [ha])
    (fun lr hp => hs.actions_all hp (fun _ _ => rfl))

/-- **Every rule of a split registry with a `KD` conclusion derives it alone**
(`GRuleRegistry.kdDerivesB`): its only conclusion is the `KD`, and it logs nothing. -/
theorem kdDerivesB (hs : ProtocolSplit registry axioms ps thys unions) :
    registry.kdDerivesB = true :=
  hs.all_rules
    (by simp [TextbookAttacker.fr, AttackerRules.coerce, AttackerRules.pub, AttackerRules.genFresh,
      AttackerRules.isend, AttackerRules.irecv, GFact.isKD])
    (fun lr f hf => by simp [hf, AttackerRules.kuApplyRule, GFact.isKD])
    (fun lr q ha _ hc => by simp [ha, hc, GFact.isKD])
    (fun lr hp => hs.conclusions_all hp (fun _ => rfl) (fun _ _ => rfl))

end KnowledgeInvariant.ProtocolSplit

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The scope's facts -/

/-- **The facts about a registry's rules that the completeness statements' scope asks**, the
registry's part of `Refutation.Search.ModelScope`, which names what each is for.  Every registry
the frontend builds has them, from its shape and its rules' validity (`RegistryFacts.ofSplit`,
emitted as `<registry>_facts`): no model decides any of them. -/
structure RegistryFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  /-- No rule applies a destructor, in its facts and actions and in its side conditions. -/
  rules : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true
  /-- Every side condition of a rule is a sort condition on a variable. -/
  sides : registry.sidesOnVariablesB = true
  /-- The registry has the attacker's rules the checker builds nodes of. -/
  attacker : registry.attackerRulesB = true
  /-- Only `isend` concludes `In`. -/
  inFromSend : registry.inOnlyFromSendB = true
  /-- Only `fr` concludes `Fr` or logs `Fresh`. -/
  frFromFresh : registry.frFromFreshB = true
  /-- The registry has `pub` and `gen_fresh`. -/
  nameRules : registry.nameRulesB = true
  /-- Every rule that concludes `KU p` logs `KU p`. -/
  kuLogged : registry.kuLoggedB = true
  /-- Every rule that logs `KU p` concludes `KU p`. -/
  kuConcluded : registry.kuConcludedB = true
  /-- Every rule that concludes an `Fr` is `fr` itself. -/
  frOnlyFromFr : registry.frOnlyFromFrB = true
  /-- Every rule that logs a `KU` or a `K` logs no other action. -/
  actionsAlone : registry.attackerActionsAloneB = true

/-- **A split registry has the scope's facts**: each is a fact of every split registry, the
default attacker's by its definition and a protocol rule's by its validity, side conditions on
variables among them (`GProtocolRule.sidesOnVariables`, Tamarin's `~x` and `$x`). -/
theorem RegistryFacts.ofSplit {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions) :
    RegistryFacts registry where
  rules := ⟨hs.constructorOnlyB, GRuleRegistry.sidesConstructorOnlyB_of_sidesOnVariablesB
    hs.sidesOnVariablesB⟩
  sides := hs.sidesOnVariablesB
  attacker := hs.attackerRulesB
  inFromSend := hs.inOnlyFromSendB
  frFromFresh := hs.frFromFreshB
  nameRules := hs.nameRulesB
  kuLogged := hs.kuLoggedB
  kuConcluded := hs.kuConcludedB
  frOnlyFromFr := hs.frOnlyFromFrB
  actionsAlone := hs.attackerActionsAloneB

/-! ## A transparent head's requirements -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What is left of a transparent head's requirements on a split registry**
(`TransparentHead.okB`), at a constructor `f` with its construction rule as the default attacker
has it: `coerce` and `ku_f` are among the default attacker's rules, so what is left reads the
arity of `f`, the carrier at `f`, and the projection rules, which come from the model's
equations.  The frontend's pairing head (`<registry>PairingHead`) is built so. -/
theorem TransparentHead.okB_of_split {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions)
    {f : Sig.FunSym} {hf : Sig.isDestructor f = false} {projs : List (GLawfulProtocolRule Sig)}
    (h : (decide (Sig.funArity f = projs.length) && registry.theory.argwise f &&
      projs.zipIdx.all fun (p, i) => decide (p ∈ registry.rules) &&
        decide (p.rule.premises = [.KD (.func f (argPats Sig projs.length))]) &&
        decide (p.rule.conclusions = [.KD (.metaVar ⟨i⟩)]) &&
        p.rule.actions.isEmpty && p.rule.sideConditions.isEmpty) = true) :
    TransparentHead.okB registry f projs (AttackerRules.kuApply Sig f hf) = true := by
  have hco : AttackerRules.coerce Sig ∈ registry.rules := by
    rw [hs.rules_eq]; simp [defaultAttackerRules]
  have hku : AttackerRules.kuApply Sig f hf ∈ registry.rules := by
    rw [hs.rules_eq, defaultAttackerRules]
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (.inr ?_))))
    unfold AttackerRules.kuApplyRules
    exact List.mem_map.mpr ⟨⟨f, List.mem_filter.mpr ⟨Sig.funSymbols_complete f, by simp [hf]⟩⟩,
      List.mem_attach _ _, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [TransparentHead.okB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨h.1.1, h.1.2⟩, hco⟩, hku⟩, rfl⟩, h.2⟩

/-! ## The evidence and the merges' facts -/

/-- **The evidence of a split registry**: its Booleans are literals, `kd` for the rules that
conclude `KD`, which the model decides (`hkd`), and `true` for the other five, which every split
registry passes (`ProtocolSplit.kuLoggedB`, …).  The frontend registers it for every model
(`<registry>Evidence`). -/
@[instance_reducible]
def RegistryEvidence.ofSplit {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions)
    (kd : Bool) (hkd : kd = registry.kdFromOutputsB) : RegistryEvidence registry where
  kdFromOutputs := kd
  kuLogged := true
  kuConcluded := true
  inOnlyFromSend := true
  frFromFresh := true
  frOnlyFromFr := true
  kdFromOutputs_sound h := GRuleRegistry.kdFromOutputs_of_B (hkd ▸ h)
  kuLogged_sound _ := GRuleRegistry.kuLogged_of_B hs.kuLoggedB
  kuConcluded_sound _ := GRuleRegistry.kuConcluded_of_B hs.kuConcludedB
  inOnlyFromSend_sound _ := GRuleRegistry.inOnlyFromSend_of_B hs.inOnlyFromSendB
  frFromFresh_sound _ := GRuleRegistry.frFromFresh_of_B hs.frFromFreshB
  frOnlyFromFr_sound _ := GRuleRegistry.frOnlyFromFr_of_B hs.frOnlyFromFrB

/-- **The evidence of a split registry is the checks' own record** (`RegistryEvidence.ofChecks`),
which the completeness statements read: each Boolean is the check's value. -/
theorem RegistryEvidence.ofSplit_eq_ofChecks {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions)
    (kd : Bool) (hkd : kd = registry.kdFromOutputsB) :
    RegistryEvidence.ofSplit hs kd hkd = RegistryEvidence.ofChecks registry := by
  have h1 := hs.kuLoggedB
  have h2 := hs.kuConcludedB
  have h3 := hs.inOnlyFromSendB
  have h4 := hs.frFromFreshB
  have h5 := hs.frOnlyFromFrB
  subst hkd
  simp only [RegistryEvidence.ofSplit, RegistryEvidence.ofChecks, h1, h2, h3, h4, h5]

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What the merges' evidence needs holds of every split registry** (`MergeFacts`): the
attacker's rules derive the knowledge they log or conclude alone, and protocol rules log no `KU`
and conclude no `KD`. -/
theorem MergeFacts.ofSplit {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
    {thys unions : List Sig.FunSym} (hs : ProtocolSplit registry axioms ps thys unions) :
    MergeFacts registry :=
  ⟨hs.kuLogDerivesB, hs.kdDerivesB⟩

end Tamalean.Metatheory
