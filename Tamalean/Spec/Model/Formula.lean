module

public import Tamalean.Spec.Model.Pattern

/-!
# Trace formulas

The formulas of Tamarin's property language (`TraceFormula`), their well-formedness, the sorts of
message variables (`VarSort`), and the valuations the quantifiers update.
-/

@[expose] public section

namespace Tamalean.Spec

/-- Opaque ID for timepoint variables (distinct from term meta variables). -/
structure TimeMetaId where
  val : Nat
  deriving DecidableEq

/-- The sort of a quantified message variable (Tamarin's `x` / `~x` / `$x`). -/
inductive VarSort
  | msg    -- any term
  | fresh  -- fresh names (`~x`)
  | pub    -- public constants (`$x`)

/-- A term satisfies a sort constraint. -/
def VarSort.ok {Sig : GProtocolSignature} : VarSort → GTerm Sig.toGTermSignature → Prop
  | .msg, _ => True
  | .fresh, t => t.IsFresh
  | .pub, t => t.IsConst

-- ============================================================================
-- The formula AST
-- ============================================================================

/-- Trace formulas: action atoms `F(t⃗) @ i`, the ordering and equality of time points, message
equality, the connectives (implication included), and quantifiers over sorted message variables
and over time points.

`mEq` is message equality: `eval` reads it syntactically; `TraceFormula.evalE`, the reading a
lemma is stated in (`HoldsE`, over `E`-classes), as equality modulo the equations,
as Tamarin reads `=` between messages. -/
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

/-- **Every application of the formula is at its symbol's arity**: every action's, with its
arguments well formed (`GAction.wellFormed`), and both sides of every equation (`GTerm.wellFormed`). -/
def TraceFormula.wellFormed {Sig : GProtocolSignature} : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.wellFormed
  | .mEq a b => a.wellFormed && b.wellFormed
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.wellFormed
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.wellFormed && ψ.wellFormed

/-- Valuation of timepoint variables to trace positions. -/
abbrev TimeValuation := TimeMetaId → Nat

/-- Update a term valuation at one meta variable. -/
def TermValuation.set {Sig : GProtocolSignature} (tv : TermValuation Sig.toGTermSignature)
    (x : TermMetaId) (t : GTerm Sig.toGTermSignature) : TermValuation Sig.toGTermSignature :=
  fun y => if y = x then t else tv y

/-- Update a time valuation at one timepoint variable. -/
def TimeValuation.set (iv : TimeValuation) (i : TimeMetaId) (k : Nat) : TimeValuation :=
  fun j => if j = i then k else iv j

end Tamalean.Spec
