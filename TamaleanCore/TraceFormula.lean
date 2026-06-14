import TamaleanCore.Semantics

/-!
# Trace formulas (deep embedding)

Tamarin's property logic: a two-sorted first-order logic over traces.  This is
the *deep* embedding — formulas as data — that the soundness/completeness
meta-theory quantifies over (`∀ φ, …`, which a shallow `Prop` cannot express).

In *practice* properties are written as ordinary Lean propositions (genuinely
shallow); the `tamarin` tactic reflects such a goal into a `TraceFormula` φ,
works on the deep side, and discharges the shallow goal via the bridge
`⟦φ⟧ = <the shallow Prop>` (definitional up to `simp`).  So `TraceFormula`
stays internal — users never see it.

The interpreter `eval` is deliberately written to mirror Lean's own
connectives (`∧`, `∨`, `→`, `∀`, `∃`, `=`, `<`), so `⟦φ⟧` reduces to exactly
the proposition a human would write.

Message variables are `TermMetaId`s (as in `GTermPattern`); timepoint variables
are `TimeMetaId`s interpreted as trace positions (`Nat`); quantifiers update the
respective valuation, sort-restricted for message variables.
-/

namespace TamaleanCore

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

/-- Trace formulas, at least as expressive as Tamarin's core property logic.

`mEq` is term equality (syntactic for now; `=E` once the term theory is
non-free).  Subterm, naturals, and user predicates are deferred extensions. -/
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

-- ============================================================================
-- Valuations and the interpreter
-- ============================================================================

/-- Valuation of timepoint variables to trace positions. -/
abbrev TimeValuation := TimeMetaId → Nat

/-- Update a term valuation at one meta variable. -/
def TermValuation.set (tv : TermValuation Sig.toGTermSignature) (x : TermMetaId)
    (t : GTerm Sig.toGTermSignature) : TermValuation Sig.toGTermSignature :=
  fun y => if y = x then t else tv y

/-- Update a time valuation at one timepoint variable. -/
def TimeValuation.set (iv : TimeValuation) (i : TimeMetaId) (k : Nat) : TimeValuation :=
  fun j => if j = i then k else iv j

/-- Interpret a formula on a detailed trace under message/time valuations.

Each constructor maps to the corresponding Lean connective, so `⟦φ⟧` is exactly
the proposition a human would write — this is what makes the shallow bridge
hold. -/
def TraceFormula.eval (dt : GDetailedTrace Sig) :
    TraceFormula Sig → TermValuation Sig.toGTermSignature → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .action F i, tv, iv => dt.actionAtIdx (F.eval tv) (iv i)
  | .tLt i j, _, iv => iv i < iv j
  | .tEq i j, _, iv => iv i = iv j
  | .mEq a b, tv, _ => a.eval tv = b.eval tv
  | .neg ψ, tv, iv => ¬ ψ.eval dt tv iv
  | .and a b, tv, iv => a.eval dt tv iv ∧ b.eval dt tv iv
  | .or a b, tv, iv => a.eval dt tv iv ∨ b.eval dt tv iv
  | .imp a b, tv, iv => a.eval dt tv iv → b.eval dt tv iv
  | .allM s x ψ, tv, iv => ∀ t, s.ok t → ψ.eval dt (tv.set x t) iv
  | .exM s x ψ, tv, iv => ∃ t, s.ok t ∧ ψ.eval dt (tv.set x t) iv
  | .allT i ψ, tv, iv => ∀ k, ψ.eval dt tv (iv.set i k)
  | .exT i ψ, tv, iv => ∃ k, ψ.eval dt tv (iv.set i k)

-- ============================================================================
-- The two lemma modes (closed formulas)
-- ============================================================================

/-- Dummy valuations for interpreting a *closed* formula (its value does not
depend on them). -/
def TraceFormula.dummyTV (Sig : GProtocolSignature) : TermValuation Sig.toGTermSignature :=
  fun _ => .const ""
def TraceFormula.dummyIV : TimeValuation := fun _ => 0

/-- `all-traces φ`: the property holds on every valid trace. -/
def TraceFormula.Holds (registry : GRuleRegistry Sig) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
    φ.eval dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace φ`: some valid trace satisfies the property (the attack /
falsification mode — `Refutes registry φ` below witnesses `¬ Holds registry φ`
when applied to `φ.neg`). -/
def TraceFormula.Sat (registry : GRuleRegistry Sig) (φ : TraceFormula Sig) : Prop :=
  ∃ dt, registry.DetailedTraces dt ∧ dt.FreshUnique ∧
    φ.eval dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- A satisfiable negation refutes an all-traces claim: a concrete valid trace
violating `φ` is exactly an attack on `Holds registry φ`. -/
theorem TraceFormula.not_Holds_of_Sat_neg {registry : GRuleRegistry Sig}
    {φ : TraceFormula Sig} (h : (φ.neg).Sat registry) : ¬ φ.Holds registry := by
  obtain ⟨dt, htr, hvalid, hne⟩ := h
  intro hall
  exact hne (hall dt htr hvalid)

end TamaleanCore
