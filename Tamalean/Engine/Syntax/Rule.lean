module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Spec.Syntax.Rule

/-!
# Protocol rules

A protocol *rule* is the parameterized description of one step kind: premises,
actions, conclusions, and side conditions, all as patterns over the protocol's
signature (`GProtocolRule`); its parameters are the metavariables of these
(`GProtocolRule.params`).  A *step* is then an instantiation of a rule inside a
concrete trace (`GStep`, in `Tamalean.Core.Normalized.Semantics`).  The rule is
the single source of truth — the forward semantics, the backward-search
sources, and their completeness lemmas are all derived from it (plan Steps 1e
and 3).

A protocol author declares one `GLawfulProtocolRule` per rule (containing only
the rule data; validity is checked by `rfl`) and lists the rules in a
`GRuleRegistry` (`Registry.lean`).  The registry *is* the protocol.

Validity is a decidable check `GProtocolRule.valid` combining:

* `wellFormed` — all fact/action/function symbols are applied at their
  declared arities;
* `constructorOnly` — protocol rules apply no destructor symbol, in any pattern;
* `premisesProtocolOnly` — protocol rules consume only `In`, `Fr` and protocol facts;
* `conclusionsProtocolOnly` — protocol rules produce only `Out` and protocol
  facts (`In`/`Fr`/`KD`/`KU`/`K` are framework-managed, which is what makes
  guarantees like "only the built-in `fr` rule produces freshness" provable
  generically);
* `actionsProtocolOnly` — protocol rules emit only protocol actions
  (`Fresh`/`K`/`KU` labels belong to built-in rules);
* `sidesOnVariables` — every side condition of a protocol rule is a sort condition on a
  variable (`isFresh ?x`, `isConst ?x`), as in Tamarin, where a sort belongs to a variable
  (`~x`, `$x`) and no side condition is on a term.

An attacker rule passes the first check only.  That every rule of a *registry* is
constructor-only is a property of the registry (`GRuleRegistry.constructorOnlyB`), not of rule
validity: the invariants that every term of a trace is destructor-free and well-formed rest on it,
and the attacker the frontend generates has it (`AttackerRules.defaultAttackerRules_constructorOnly`),
but an attacker rule that applies a destructor symbol, as Tamarin's attacker may, is a lawful rule.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

-- The specification does not decide the equality of side conditions, nor print roles.
deriving instance DecidableEq for GTermCondition
deriving instance Repr for RuleRole

-- ============================================================================
-- Side conditions
-- ============================================================================

end Tamalean.Core

namespace Tamalean.Spec.Syntax

open Tamalean.Core

namespace GTermCondition

variable {TSig : GTermSignature}

instance (c : GTermCondition TSig) (tv : TermValuation TSig) : Decidable (c.eval tv) :=
  match c with
  | .isFresh t => inferInstanceAs (Decidable (t.eval tv).IsFresh)
  | .isConst t => inferInstanceAs (Decidable (t.eval tv).IsConst)

/-- The condition's pattern applies no destructor symbol (`GTermPattern.constructorOnly`). -/
def constructorOnly : GTermCondition TSig → Bool
  | .isFresh t | .isConst t => t.constructorOnly

def toString : GTermCondition TSig → String
  | .isFresh t => s!"isFresh({t})"
  | .isConst t => s!"isConst({t})"

instance : ToString (GTermCondition TSig) := ⟨toString⟩

@[simp] theorem metas_isFresh (t : GTermPattern TSig) : (isFresh t).metas = t.metas := rfl

@[simp] theorem metas_isConst (t : GTermPattern TSig) : (isConst t).metas = t.metas := rfl

end GTermCondition

-- ============================================================================
-- Rules
-- ============================================================================

namespace GProtocolRule

variable {Sig : GProtocolSignature}

/-! ### Parameters -/

/-- `x` inserted into `l`, a list of metavariables sorted by id, unless `l` has it. -/
def insertParam (x : TermMetaId) : List TermMetaId → List TermMetaId
  | [] => [x]
  | y :: l =>
      if x.val < y.val then x :: y :: l
      else if x.val = y.val then y :: l
      else y :: insertParam x l

/-- **The rule's parameters**: the metavariables it uses (`metas`), each once, sorted by id
(`mem_params`, `pairwise_params`).  A node of the rule has a pattern for each (`Node`), the
parameter `⟨k⟩`'s at position `k` of its instance, and a source renames `⟨k⟩` to `⟨off + k⟩`:
the ids number the parameters, not their order in this list. -/
def params (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.metas.foldr insertParam []

theorem mem_insertParam {x z : TermMetaId} :
    ∀ {l : List TermMetaId}, z ∈ insertParam x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertParam]
  | y :: l => by
      unfold insertParam
      split
      · simp
      · split
        · rename_i h
          obtain rfl : x = y := by cases x; cases y; simp_all
          simp
        · simp only [List.mem_cons, mem_insertParam (l := l)]
          exact or_left_comm

theorem pairwise_insertParam (x : TermMetaId) :
    ∀ {l : List TermMetaId}, l.Pairwise (·.val < ·.val) →
      (insertParam x l).Pairwise (·.val < ·.val)
  | [], _ => by simp [insertParam]
  | y :: l, h => by
      rw [List.pairwise_cons] at h
      unfold insertParam
      split
      · rename_i hxy
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr h⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Nat.lt_trans hxy (h.1 z hz)
      · split
        · exact List.pairwise_cons.mpr h
        · rename_i h₁ h₂
          refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_insertParam x h.2⟩
          rcases mem_insertParam.mp hz with rfl | hz
          · omega
          · exact h.1 z hz

/-- **The parameters of a rule written out**, which `simp` reads off its lists with the equations
of `insertParam`. -/
@[simp] theorem params_mk (name : String) (prems : List (GFactPattern Sig))
    (acts : List (GActionPattern Sig)) (concls : List (GFactPattern Sig))
    (sides : List (GTermCondition Sig.toGTermSignature)) :
    (GProtocolRule.mk name prems acts concls sides).params =
      (prems.flatMap GFactPattern.metas ++ acts.flatMap GActionPattern.metas
        ++ concls.flatMap GFactPattern.metas ++ sides.flatMap GTermCondition.metas).foldr
        insertParam [] := rfl

attribute [simp] insertParam

/-- **A metavariable is a parameter of the rule exactly when the rule uses it.** -/
theorem mem_params {rule : GProtocolRule Sig} {x : TermMetaId} :
    x ∈ rule.params ↔ x ∈ rule.metas := by
  unfold params
  generalize rule.metas = l
  induction l with
  | nil => simp
  | cons m l ih => rw [List.foldr_cons, mem_insertParam, ih, List.mem_cons]

/-- **The parameters are sorted by id**, so each is listed once. -/
theorem pairwise_params (rule : GProtocolRule Sig) : rule.params.Pairwise (·.val < ·.val) := by
  unfold params
  generalize rule.metas = l
  induction l with
  | nil => exact .nil
  | cons m l ih => exact pairwise_insertParam m ih

theorem wellFormed_of_valid {step : GProtocolRule Sig} {role : RuleRole}
    (h : step.valid role = true) : step.wellFormed = true := by
  cases role <;> simp only [valid, Bool.and_eq_true] at h
  · exact h.1
  · exact h.1

/-- A valid *protocol* rule is constructor-only.  An attacker rule need not be. -/
theorem constructorOnly_of_valid_protocol {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.constructorOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.1.1

theorem premisesProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.premisesProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.1.2

theorem conclusionsProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.conclusionsProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.1.2

theorem actionsProtocolOnly_of_valid {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.actionsProtocolOnly = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.1.2

/-- A valid *protocol* rule has side conditions on variables only.  An attacker rule need not. -/
theorem sidesOnVariables_of_valid_protocol {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.sidesOnVariables = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.2.2

/-- **The rule concludes no `K`**, the textbook attacker's knowledge fact (`GFact.K`).  Every rule
of a registry below the textbook attacker has it (`GRuleRegistry.noKB`): a protocol rule by
validity (`noKB_of_valid_protocol`), a rule of the split attacker by its shape. -/
def noKB (rule : GProtocolRule Sig) : Bool :=
  rule.conclusions.all fun fp => !fp.isK

/-- A valid *protocol* rule concludes no `K`: it concludes only `Out` and protocol facts
(`conclusionsProtocolOnly`). -/
theorem noKB_of_valid_protocol {step : GProtocolRule Sig}
    (h : step.valid .protocol = true) : step.noKB = true := by
  have hC := conclusionsProtocolOnly_of_valid h
  simp only [conclusionsProtocolOnly, noKB, List.all_eq_true] at hC ⊢
  intro fp hfp
  have := hC fp hfp
  cases fp <;> simp_all [GFactPattern.isK]

def toString (rule : GProtocolRule Sig) : String :=
  let prems := joinSep ", " (rule.premises.map GFactPattern.toString)
  let acts := joinSep ", " (rule.actions.map GActionPattern.toString)
  let concls := joinSep ", " (rule.conclusions.map GFactPattern.toString)
  s!"{rule.name}: [{prems}] --[{acts}]-> [{concls}]"

instance : ToString (GProtocolRule Sig) := ⟨toString⟩

end GProtocolRule

-- ============================================================================
-- Lawful protocol rules
-- ============================================================================

namespace GLawfulProtocolRule

variable {Sig : GProtocolSignature}

def name (lawfulRule : GLawfulProtocolRule Sig) : String :=
  lawfulRule.rule.name

end GLawfulProtocolRule

end Tamalean.Spec.Syntax

/-! Decidable equality of rules and lawful rules.  These two instances sit in namespace
`Refutation.Checker`, where the constraint language first needed them, so they keep their names. -/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/- `GLawfulProtocolRule` contains a proof field, so its computational equality
is equality of the underlying rule and role; proof irrelevance closes validity. -/
instance : DecidableEq (GProtocolRule Sig) := fun a b =>
  if h : a.name = b.name ∧
      a.premises = b.premises ∧
      a.actions = b.actions ∧
      a.conclusions = b.conclusions ∧
      a.sideConditions = b.sideConditions then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro hab; subst b; exact h ⟨rfl, rfl, rfl, rfl, rfl⟩)

instance : DecidableEq (GLawfulProtocolRule Sig) := fun a b =>
  if h : a.rule = b.rule ∧ a.role = b.role then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro hab; subst b; exact h ⟨rfl, rfl⟩)

end Tamalean.Core.Refutation.Checker
