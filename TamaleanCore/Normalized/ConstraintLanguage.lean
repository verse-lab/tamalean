import TamaleanCore.Normalized.TraceFormula

/-!
# Reified refutation constraints

This module contains the single constraint representation shared by refutation
plans, source analyses, and the verified checker, and what a constraint means on a trace
(`Constraint.holds`, and `CtxRealized` for a context).  It deliberately sits below `SourceSets`
and `RefutationChecker`: a proof-carrying source refinement may therefore describe a context
reduction without introducing a parallel `SourceAnalysis` layer or a second logical language.
It needs only the formulas and traces of layer 2, so it sits in that layer, below the
redundancy criteria, whose forbidden patterns are properties of contexts (`ForbiddenPattern`).

The ceilings of a context, from which reductions take fresh slots and metas, are in
`Constraint.lean`.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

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

end TamaleanCore.Refutation.Checker
