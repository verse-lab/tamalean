module

public import Tamalean.Spec.Syntax.Pattern

/-!
# Trace formulas

The formulas of Tamarin's property language (`TraceFormula`), the sorts of message variables
(`VarSort`), the valuations the quantifiers update, and the valuations a closed formula is read
at (`TraceFormula.dummyTV`, `TraceFormula.dummyIV`).  Moved from `Engine/Syntax/Formula.lean`,
which keeps the rest.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- Opaque ID for timepoint variables (distinct from term meta variables). -/
structure TimeMetaId where
  val : Nat
  deriving DecidableEq, Repr, Hashable, Ord

/-- The sort of a quantified message variable (Tamarin's `x` / `~x` / `$x`). -/
inductive VarSort
  | msg    -- any term
  | fresh  -- fresh names (`~x`)
  | pub    -- public constants (`$x`)
  deriving DecidableEq, Repr

/-- A term satisfies a sort constraint. -/
def VarSort.ok : VarSort → GTerm Sig.toGTermSignature → Prop
  | .msg, _ => True
  | .fresh, t => t.IsFresh
  | .pub, t => t.IsConst

-- ============================================================================
-- The formula AST
-- ============================================================================

/-- Trace formulas: action atoms `F(t⃗) @ i`, the ordering and equality of time points, message
equality, the connectives (implication included), and quantifiers over sorted message variables
and over time points.  There is no last-time-point atom `last(#i)`, which the `.spthy` reader
rejects.

`mEq` is message equality: `eval` reads it syntactically; `TraceFormula.evalE`, the reading a
`tamarinProperty` is stated in (`HoldsE`, over `E`-classes), as equality modulo the equations,
as Tamarin reads `=` between messages; and `evalT`, the checker's reading over normalized
traces, as equality of normal forms (`GTheory.TermEq`).  Subterm, naturals, and user
predicates are deferred extensions. -/
inductive TraceFormula (Sig : GProtocolSignature) where
  | tt | ff
  | action : GActionPattern Sig → TimeMetaId → TraceFormula Sig        -- F(t⃗) @ i
  | tLt : TimeMetaId → TimeMetaId → TraceFormula Sig                   -- i < j
  | tEq : TimeMetaId → TimeMetaId → TraceFormula Sig                   -- i = j
  | mEq : Sig.GTermPattern → Sig.GTermPattern → TraceFormula Sig       -- t₁ = t₂
  | neg : TraceFormula Sig → TraceFormula Sig
  | and : TraceFormula Sig → TraceFormula Sig → TraceFormula Sig
  | or : TraceFormula Sig → TraceFormula Sig → TraceFormula Sig
  | imp : TraceFormula Sig → TraceFormula Sig → TraceFormula Sig
  | allM : VarSort → TermMetaId → TraceFormula Sig → TraceFormula Sig  -- ∀ (x : sort)
  | exM : VarSort → TermMetaId → TraceFormula Sig → TraceFormula Sig   -- ∃ (x : sort)
  | allT : TimeMetaId → TraceFormula Sig → TraceFormula Sig            -- ∀ #i
  | exT : TimeMetaId → TraceFormula Sig → TraceFormula Sig             -- ∃ #i
  deriving DecidableEq

/-- Valuation of timepoint variables to trace positions. -/
abbrev TimeValuation := TimeMetaId → Nat

/-- Update a term valuation at one meta variable. -/
def TermValuation.set (tv : TermValuation Sig.toGTermSignature) (x : TermMetaId)
    (t : GTerm Sig.toGTermSignature) : TermValuation Sig.toGTermSignature :=
  fun y => if y = x then t else tv y

/-- Update a time valuation at one timepoint variable. -/
def TimeValuation.set (iv : TimeValuation) (i : TimeMetaId) (k : Nat) : TimeValuation :=
  fun j => if j = i then k else iv j

-- ============================================================================
-- Closed formulas
-- ============================================================================

/-- Dummy valuations for interpreting a *closed* formula (its value does not
depend on them). -/
def TraceFormula.dummyTV (Sig : GProtocolSignature) : TermValuation Sig.toGTermSignature :=
  fun _ => .const ""
def TraceFormula.dummyIV : TimeValuation := fun _ => 0

end Tamalean.Core
