module

public import Tamalean.Engine.Syntax.Pattern
public import Tamalean.Spec.Model.Formula

/-!
# Trace formulas (deep embedding): the syntax

Tamarin's property logic: a two-sorted first-order logic over traces.  This is
the *deep* embedding — formulas as data — that the soundness/completeness
meta-theory quantifies over (`∀ φ, …`, which a shallow `Prop` cannot express).

Message variables are `TermMetaId`s (as in `GTermPattern`); timepoint variables
are `TimeMetaId`s interpreted as trace positions (`Nat`); quantifiers update the
respective valuation, sort-restricted for message variables.

This module holds the formulas, their negation normal form, and the valuations the
quantifiers update.  They are read over normalized traces (`eval`, `evalT`, `Holds`, `Sat`)
in `TraceFormula.lean`, and over `E`-classes of traces (`evalE`, `HoldsE`, `SatE`) in
`QuotientSemantics.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

-- The specification decides only the equality of time point IDs.
deriving instance Repr, Hashable, Ord for TimeMetaId
deriving instance DecidableEq, Repr for VarSort
deriving instance DecidableEq for TraceFormula

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Valuations
-- ============================================================================

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Term metavariables occurring in a trace formula.  Bound variables are kept
in this conservative support set; this is harmless for congruence and makes the
definition compositional. -/
def TraceFormula.termMetas : TraceFormula Sig → List TermMetaId
  | .tt | .ff | .tLt _ _ | .tEq _ _ => []
  | .action A _ => A.metas
  | .mEq a b => a.metas ++ b.metas
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.termMetas
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.termMetas ++ ψ.termMetas

/-- Time metavariables occurring in a trace formula.  As for `termMetas`, the
support conservatively includes bound identifiers. -/
def TraceFormula.timeMetas : TraceFormula Sig → List TimeMetaId
  | .tt | .ff | .mEq _ _ => []
  | .action _ i => [i]
  | .tLt i j | .tEq i j => [i, j]
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.timeMetas
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.timeMetas ++ ψ.timeMetas

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Negation normal form
-- ============================================================================

/-- Atomic trace propositions.  Negation normal form stores negation only as a
polarity on these atoms. -/
inductive FormulaAtom (Sig : GProtocolSignature) where
  | action : GActionPattern Sig → TimeMetaId → FormulaAtom Sig
  | tLt : TimeMetaId → TimeMetaId → FormulaAtom Sig
  | tEq : TimeMetaId → TimeMetaId → FormulaAtom Sig
  | mEq : Sig.GTermPattern → Sig.GTermPattern → FormulaAtom Sig
  deriving DecidableEq

/-- Trace formulas in negation normal form.  `atom true a` is `a`; `atom false a`
is `¬a`.  There is no general negation constructor. -/
inductive NNFFormula (Sig : GProtocolSignature) where
  | tt | ff
  | atom : Bool → FormulaAtom Sig → NNFFormula Sig
  | and : NNFFormula Sig → NNFFormula Sig → NNFFormula Sig
  | or : NNFFormula Sig → NNFFormula Sig → NNFFormula Sig
  | allM : VarSort → TermMetaId → NNFFormula Sig → NNFFormula Sig
  | exM : VarSort → TermMetaId → NNFFormula Sig → NNFFormula Sig
  | allT : TimeMetaId → NNFFormula Sig → NNFFormula Sig
  | exT : TimeMetaId → NNFFormula Sig → NNFFormula Sig
  deriving DecidableEq

def FormulaAtom.toTrace : FormulaAtom Sig → TraceFormula Sig
  | .action A i => .action A i
  | .tLt i j => .tLt i j
  | .tEq i j => .tEq i j
  | .mEq a b => .mEq a b

/-- Rename one time slot in an atom (used when opening a bound slot at a fresh
witness slot). -/
def FormulaAtom.renameSlot (src dst : TimeMetaId) : FormulaAtom Sig → FormulaAtom Sig
  | .action A s => .action A (if s = src then dst else s)
  | .tLt s t => .tLt (if s = src then dst else s) (if t = src then dst else t)
  | .tEq s t => .tEq (if s = src then dst else s) (if t = src then dst else t)
  | .mEq a b => .mEq a b

/-- Forget the NNF invariant, yielding an equivalent ordinary trace formula. -/
def NNFFormula.toTrace : NNFFormula Sig → TraceFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom true a => a.toTrace
  | .atom false a => .neg a.toTrace
  | .and a b => .and a.toTrace b.toTrace
  | .or a b => .or a.toTrace b.toTrace
  | .allM s x body => .allM s x body.toTrace
  | .exM s x body => .exM s x body.toTrace
  | .allT i body => .allT i body.toTrace
  | .exT i body => .exT i body.toTrace

def NNFFormula.termMetas (phi : NNFFormula Sig) : List TermMetaId :=
  phi.toTrace.termMetas

def NNFFormula.timeMetas (phi : NNFFormula Sig) : List TimeMetaId :=
  phi.toTrace.timeMetas

end Tamalean.Engine

namespace Tamalean.Engine

/-- Two atoms compared, borrowing them. -/
def FormulaAtom.beqB {Sig : GProtocolSignature} : (a b : @& FormulaAtom Sig) → Bool
  | .action A i, .action B j => GAction.beqB A B && decide (i = j)
  | .tLt i j, .tLt i' j' | .tEq i j, .tEq i' j' => decide (i = i') && decide (j = j')
  | .mEq p q, .mEq p' q' => termBeqB p p' && termBeqB q q'
  | _, _ => false

theorem FormulaAtom.beqB_iff {Sig : GProtocolSignature} (a b : FormulaAtom Sig) :
    FormulaAtom.beqB a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [FormulaAtom.beqB, termBeqB_iff, GAction.beqB_iff]

def FormulaAtom.decEqB {Sig : GProtocolSignature} (a b : @& FormulaAtom Sig) :
    Decidable (a = b) :=
  decidable_of_iff _ (FormulaAtom.beqB_iff a b)

@[csimp] theorem instDecidableEqFormulaAtom_eq_decEqB :
    @instDecidableEqFormulaAtom = @FormulaAtom.decEqB := by
  funext Sig a b; exact Subsingleton.elim _ _

/-- Two formulas compared, borrowing them. -/
def NNFFormula.beqB {Sig : GProtocolSignature} : (a b : @& NNFFormula Sig) → Bool
  | .tt, .tt | .ff, .ff => true
  | .atom s a, .atom s' a' => s == s' && FormulaAtom.beqB a a'
  | .and φ ψ, .and φ' ψ' | .or φ ψ, .or φ' ψ' => NNFFormula.beqB φ φ' && NNFFormula.beqB ψ ψ'
  | .allM s x φ, .allM s' x' φ' | .exM s x φ, .exM s' x' φ' =>
      decide (s = s') && decide (x = x') && NNFFormula.beqB φ φ'
  | .allT i φ, .allT i' φ' | .exT i φ, .exT i' φ' => decide (i = i') && NNFFormula.beqB φ φ'
  | _, _ => false

theorem NNFFormula.beqB_iff {Sig : GProtocolSignature} :
    ∀ a b : NNFFormula Sig, NNFFormula.beqB a b = true ↔ a = b := by
  intro a
  induction a with
  | tt | ff => intro b; cases b <;> simp [NNFFormula.beqB]
  | atom s a => intro b; cases b <;> simp [NNFFormula.beqB, FormulaAtom.beqB_iff]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ => intro b; cases b <;> simp [NNFFormula.beqB, ihφ, ihψ]
  | allM s x φ ih | exM s x φ ih | allT i φ ih | exT i φ ih =>
      intro b; cases b <;> simp [NNFFormula.beqB, ih, and_assoc]

def NNFFormula.decEqB {Sig : GProtocolSignature} (a b : @& NNFFormula Sig) :
    Decidable (a = b) :=
  decidable_of_iff _ (NNFFormula.beqB_iff a b)

@[csimp] theorem instDecidableEqNNFFormula_eq_decEqB :
    @instDecidableEqNNFFormula = @NNFFormula.decEqB := by
  funext Sig a b; exact Subsingleton.elim _ _

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Normalize `phi` under a polarity.  `positive = true` preserves `phi`; false
normalizes its negation. -/
def TraceFormula.toNNF (positive : Bool) : TraceFormula Sig → NNFFormula Sig
  | .tt => if positive then .tt else .ff
  | .ff => if positive then .ff else .tt
  | .action A i => .atom positive (.action A i)
  | .tLt i j => .atom positive (.tLt i j)
  | .tEq i j => .atom positive (.tEq i j)
  | .mEq a b => .atom positive (.mEq a b)
  | .neg body => body.toNNF (!positive)
  | .and a b => if positive then .and (a.toNNF true) (b.toNNF true)
      else .or (a.toNNF false) (b.toNNF false)
  | .or a b => if positive then .or (a.toNNF true) (b.toNNF true)
      else .and (a.toNNF false) (b.toNNF false)
  | .imp a b => if positive then .or (a.toNNF false) (b.toNNF true)
      else .and (a.toNNF true) (b.toNNF false)
  | .allM s x body => if positive then .allM s x (body.toNNF true)
      else .exM s x (body.toNNF false)
  | .exM s x body => if positive then .exM s x (body.toNNF true)
      else .allM s x (body.toNNF false)
  | .allT i body => if positive then .allT i (body.toNNF true)
      else .exT i (body.toNNF false)
  | .exT i body => if positive then .exT i (body.toNNF true)
      else .allT i (body.toNNF false)

-- ============================================================================
-- Destructors in a formula
-- ============================================================================

/-- Every term pattern of the formula is constructor-only (`GTerm.constructorOnly`): no
destructor symbol in a pattern, nor in a concrete term it holds. -/
def TraceFormula.constructorOnly : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.constructorOnly
  | .mEq a b => a.constructorOnly && b.constructorOnly
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.constructorOnly
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.constructorOnly && ψ.constructorOnly

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every term pattern of the formula is constructor-only. -/
def NNFFormula.constructorOnly : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ a => a.toTrace.constructorOnly
  | .and a b | .or a b => a.constructorOnly && b.constructorOnly
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.constructorOnly

end Tamalean.Engine

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every application of the formula is at its symbol's arity. -/
def NNFFormula.wellFormed : NNFFormula Sig → Bool
  | .tt | .ff => true
  | .atom _ a => a.toTrace.wellFormed
  | .and a b | .or a b => a.wellFormed && b.wellFormed
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.wellFormed

-- ============================================================================
-- Closed formulas
-- ============================================================================

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Dummy valuations for interpreting a *closed* formula (its value does not
depend on them). -/
def TraceFormula.dummyTV (Sig : GProtocolSignature) : TermValuation Sig.toGTermSignature :=
  fun _ => .const ""
def TraceFormula.dummyIV : TimeValuation := fun _ => 0

end Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Guardedness
-- ============================================================================

/-- The variables of `ug` still unguarded once the equalities `eqs` are read, in order, each
given by the variables of its two sides: an equality one side of which mentions no unguarded
variable guards the variables of its other side.  This is Tamarin's `remainingUnguarded`
(`Theory/Constraint/System/Guarded.hs`), which reads the equalities of a quantifier's guard once,
in order, after its actions have guarded their variables; the property DSL and the search's
reading of guarded universals both use it. -/
def remainingUnguarded {α : Type} [BEq α] : List α → List (List α × List α) → List α
  | ug, [] => ug
  | ug, (s, t) :: eqs =>
      let covered := fun (vs : List α) => !vs.any ug.contains
      let ug :=
        if covered s then ug.filter (!t.contains ·)
        else if covered t then ug.filter (!s.contains ·)
        else ug
      remainingUnguarded ug eqs

end Tamalean.Engine
