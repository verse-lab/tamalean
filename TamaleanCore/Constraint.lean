import TamaleanCore.TraceFormula
import TamaleanCore.Unify

/-!
# Reified refutation constraints

This module contains the single constraint representation shared by refutation
plans, source analyses, and the verified checker.  It deliberately sits below
`Sources` and `RefutationChecker`: a proof-carrying source refinement may therefore
describe a context reduction without introducing a parallel `SourceAnalysis`
layer or a second logical language.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/- `GLawfulProtocolRule` contains a proof field, so its computational equality
is equality of the underlying rule and role; proof irrelevance closes validity. -/
instance : DecidableEq (GProtocolRule Sig) := fun a b =>
  if h : a.name = b.name ∧
      a.params = b.params ∧
      a.premises = b.premises ∧
      a.actions = b.actions ∧
      a.conclusions = b.conclusions ∧
      a.sideConditions = b.sideConditions then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro hab; subst b; exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

instance : DecidableEq (GLawfulProtocolRule Sig) := fun a b =>
  if h : a.rule = b.rule ∧ a.role = b.role then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro hab; subst b; exact h ⟨rfl, rfl⟩)

/-- A reified hypothesis about the trace, parameterised over abstract step slots.
Trace-level propositions use NNF; the remaining constructors expose semantic
facts needed by protocol and source reductions. -/
inductive Constraint (Sig : GProtocolSignature) where
  | formula (phi : NNFFormula Sig)
  | frPremise (nPat : Sig.GTermPattern) (slot : TimeMetaId)
  | factInState (F : GFactPattern Sig) (slot : TimeMetaId)
  | premiseAt (F : GFactPattern Sig) (slot : TimeMetaId)
  | termCondition (c : GTermCondition Sig.toGTermSignature)
  | ruleAt (rule : GLawfulProtocolRule Sig) (slot : TimeMetaId)
  /-- `F` is a conclusion of the step at `slot`.  Recorded for every conclusion of a rule
  instance the producer and action-origin reductions introduce, so that two instances
  later identified as the same step (`conclusionEq`) can be merged. -/
  | conclusionAt (F : GFactPattern Sig) (slot : TimeMetaId)
  deriving DecidableEq

namespace Constraint

variable {Sig : GProtocolSignature}

/-- Common trace constraints are abbreviations in the single NNF representation. -/
def observed (A : GActionPattern Sig) (slot : TimeMetaId) : Constraint Sig :=
  .formula (.atom true (.action A slot))

def noAction (A : GActionPattern Sig) : Constraint Sig :=
  let bound : TimeMetaId := ⟨0⟩
  .formula (.allT bound (.atom false (.action A bound)))

def eqIdx (s t : TimeMetaId) : Constraint Sig :=
  if s.val ≤ t.val then .formula (.atom true (.tEq s t))
  else .formula (.atom true (.tEq t s))

def neIdx (s t : TimeMetaId) : Constraint Sig :=
  if s.val ≤ t.val then .formula (.atom false (.tEq s t))
  else .formula (.atom false (.tEq t s))

/-- A strict index ordering `s < t`.  Unlike `eqIdx`/`neIdx` the slot order is
meaningful, so there is no canonicalization. -/
def ltIdx (s t : TimeMetaId) : Constraint Sig :=
  .formula (.atom true (.tLt s t))

/-- A conditional free-term equation.  Producer splitting uses this when a
structured conclusion can equal an open query but directional projection
matching cannot instantiate the query metavariables. -/
def eqTerm (a b : Sig.GTermPattern) : Constraint Sig :=
  .formula (.atom true (.mEq a b))

/-- The proposition denoted by a constraint under one shared term/time valuation. -/
def holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    Constraint Sig → Prop
  | .formula phi => phi.evalT registry.theory dt tv iv
  | .frPremise n slot =>
      ∃ h : iv slot < dt.length,
        (GFactPattern.Fr n).evalT registry.theory tv ∈
          filterLinear (dt[iv slot]'h).premise
  | .factInState F slot =>
      ∃ s, GSteps registry initialState (dt.take (iv slot)) s ∧
        F.evalT registry.theory tv ∈ s
  | .premiseAt F slot =>
      ∃ h : iv slot < dt.length,
        F.evalT registry.theory tv ∈ (dt[iv slot]'h).premise
  | .termCondition c => c.evalT registry.theory tv
  | .ruleAt rule slot =>
      ∃ h : iv slot < dt.length, (dt[iv slot]'h).lawfulRule = rule
  | .conclusionAt F slot =>
      ∃ h : iv slot < dt.length,
        F.evalT registry.theory tv ∈ (dt[iv slot]'h).conclusion

def termMetas : Constraint Sig → List TermMetaId
  | .formula phi => phi.termMetas
  | .frPremise n _ => n.metas
  | .factInState F _ => F.metas
  | .premiseAt F _ => F.metas
  | .termCondition c => c.metas
  | .ruleAt _ _ => []
  | .conclusionAt F _ => F.metas

def timeMetas : Constraint Sig → List TimeMetaId
  | .formula phi => phi.timeMetas
  | .frPremise _ s | .factInState _ s | .premiseAt _ s => [s]
  | .termCondition _ => []
  | .ruleAt _ s => [s]
  | .conclusionAt _ s => [s]

theorem holds_congr_iv (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation} (c : Constraint Sig)
    (h : ∀ s ∈ c.timeMetas, iv₁ s = iv₂ s) :
    c.holds registry dt tv iv₁ ↔ c.holds registry dt tv iv₂ := by
  cases c with
  | formula phi => exact phi.evalT_congr_iv registry.theory dt tv h
  | frPremise n slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | factInState F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | premiseAt F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | termCondition _ => simp [holds]
  | ruleAt rule slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | conclusionAt F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]

theorem holds_congr (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation} (c : Constraint Sig)
    (h : ∀ id ∈ c.termMetas, tv₁ id = tv₂ id) :
    c.holds registry dt tv₁ iv ↔ c.holds registry dt tv₂ iv := by
  cases c with
  | formula phi => exact phi.evalT_congr_tv registry.theory dt iv h
  | frPremise n slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory (.Fr n) h]
  | factInState F slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory F h]
  | premiseAt F slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory F h]
  | termCondition condition => exact condition.evalT_congr registry.theory h
  | ruleAt _ _ => simp [holds]
  | conclusionAt F slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory F h]

end Constraint

abbrev Ctx (Sig : GProtocolSignature) := List (Constraint Sig)

/-- One valuation pair realises every hypothesis in a branch context. -/
def CtxRealized (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (ctx : Ctx Sig) : Prop :=
  ∃ (tv : Sig.TermValuation) (iv : TimeValuation),
    ∀ c ∈ ctx, c.holds registry dt tv iv

def ctxSlotCeil (ctx : Ctx Sig) : Nat :=
  (ctx.flatMap (fun c => c.timeMetas.map TimeMetaId.val)).foldr
    (fun v acc => max (v + 1) acc) 0

theorem foldr_max_gt {l : List Nat} {v : Nat} (h : v ∈ l) :
    v < l.foldr (fun v acc => max (v + 1) acc) 0 := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h') (Nat.le_max_right _ _)

theorem slot_lt_ctxSlotCeil {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {s : TimeMetaId} (hs : s ∈ c.timeMetas) : s.val < ctxSlotCeil ctx :=
  foldr_max_gt
    (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)

def ctxTermCeil (ctx : Ctx Sig) : Nat :=
  metaCeil (ctx.flatMap Constraint.termMetas)

theorem le_ctxTermCeil_of_mem {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {id : TermMetaId} (hid : id ∈ c.termMetas) : id.val < ctxTermCeil ctx :=
  metaCeil_gt (List.mem_flatMap.mpr ⟨c, hc, hid⟩)

end TamaleanCore.Refutation.Checker
