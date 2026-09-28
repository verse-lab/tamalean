import TamaleanCore.Semantics

/-!
# Trace formulas (deep embedding)

Tamarin's property logic: a two-sorted first-order logic over traces.  This is
the *deep* embedding — formulas as data — that the soundness/completeness
meta-theory quantifies over (`∀ φ, …`, which a shallow `Prop` cannot express).

In *practice* properties are written with the `tamarinProperty` notation, which states
that a `TraceFormula` φ holds on every trace of the registry (`ModuloTheory.Holds`); the
refutation tactics work on φ.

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

/-- Interpret a formula modulo `T` by normalizing every message-valued
observation and both sides of message equality.  The trace itself already
contains normal forms; this function normalizes the query side before ordinary
syntactic comparison. -/
def TraceFormula.evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    TraceFormula Sig → TermValuation Sig.toGTermSignature → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .action F i, tv, iv => dt.actionAtIdx (F.evalT T tv) (iv i)
  | .tLt i j, _, iv => iv i < iv j
  | .tEq i j, _, iv => iv i = iv j
  | .mEq a b, tv, _ => T.TermEq (a.eval tv) (b.eval tv)
  | .neg ψ, tv, iv => ¬ ψ.evalT T dt tv iv
  | .and a b, tv, iv => a.evalT T dt tv iv ∧ b.evalT T dt tv iv
  | .or a b, tv, iv => a.evalT T dt tv iv ∨ b.evalT T dt tv iv
  | .imp a b, tv, iv => a.evalT T dt tv iv → b.evalT T dt tv iv
  | .allM s x ψ, tv, iv => ∀ t, s.ok (T.normTerm t) →
      ψ.evalT T dt (tv.set x (T.normTerm t)) iv
  | .exM s x ψ, tv, iv => ∃ t, s.ok (T.normTerm t) ∧
      ψ.evalT T dt (tv.set x (T.normTerm t)) iv
  | .allT i ψ, tv, iv => ∀ k, ψ.evalT T dt tv (iv.set i k)
  | .exT i ψ, tv, iv => ∃ k, ψ.evalT T dt tv (iv.set i k)

@[simp] theorem TraceFormula.evalT_free (phi : TraceFormula Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation) :
    phi.evalT (GTheory.free Sig) dt tv iv ↔ phi.eval dt tv iv := by
  induction phi generalizing tv iv with
  | tt | ff | action _ _ | tLt _ _ | tEq _ _ | mEq _ _ =>
      simp [TraceFormula.evalT, TraceFormula.eval, GTheory.TermEq]
  | neg phi ih => simp [TraceFormula.evalT, TraceFormula.eval, ih]
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      simp [TraceFormula.evalT, TraceFormula.eval, iha, ihb]
  | allM sort x body ih | exM sort x body ih =>
      simp [TraceFormula.evalT, TraceFormula.eval, ih]
  | allT i body ih | exT i body ih =>
      simp [TraceFormula.evalT, TraceFormula.eval, ih]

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

/-- Formula evaluation depends on the term valuation only at `termMetas`. -/
theorem TraceFormula.eval_congr_tv (dt : GDetailedTrace Sig) (iv : TimeValuation)
    {tv₁ tv₂ : Sig.TermValuation} (phi : TraceFormula Sig)
    (h : ∀ id ∈ phi.termMetas, tv₁ id = tv₂ id) :
    phi.eval dt tv₁ iv ↔ phi.eval dt tv₂ iv := by
  induction phi generalizing tv₁ tv₂ iv with
  | tt | ff | tLt _ _ | tEq _ _ => simp [TraceFormula.eval]
  | action A i =>
      simp only [TraceFormula.eval]
      rw [GActionPattern.eval_congr A (fun id hid => h id (by simpa [termMetas] using hid))]
  | mEq a b =>
      simp only [TraceFormula.eval]
      rw [GTermPattern.eval_congr a (fun id hid => h id (by simp [termMetas, hid])),
        GTermPattern.eval_congr b (fun id hid => h id (by simp [termMetas, hid]))]
  | neg phi ih => simpa [TraceFormula.eval] using not_congr (ih (iv := iv) h)
  | and a b iha ihb =>
      exact and_congr (iha (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
        (ihb (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
  | or a b iha ihb =>
      exact or_congr (iha (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
        (ihb (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
  | imp a b iha ihb =>
      exact imp_congr (iha (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
        (ihb (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
  | allM sort x body ih =>
      constructor
      · intro hall t ht
        apply (ih (iv := iv) (tv₁ := tv₁.set x t) (tv₂ := tv₂.set x t) (fun id hid => ?_)).mp
        · exact hall t ht
        · simp only [TermValuation.set]
          split
          · rfl
          · exact h id (by simpa [termMetas] using hid)
      · intro hall t ht
        apply (ih (iv := iv) (tv₁ := tv₁.set x t) (tv₂ := tv₂.set x t) (fun id hid => ?_)).mpr
        · exact hall t ht
        · simp only [TermValuation.set]
          split
          · rfl
          · exact h id (by simpa [termMetas] using hid)
  | exM sort x body ih =>
      constructor
      · rintro ⟨t, ht, hb⟩
        refine ⟨t, ht, (ih (iv := iv) (tv₁ := tv₁.set x t) (tv₂ := tv₂.set x t) ?_).mp hb⟩
        intro id hid
        simp only [TermValuation.set]
        split
        · rfl
        · exact h id (by simpa [termMetas] using hid)
      · rintro ⟨t, ht, hb⟩
        refine ⟨t, ht, (ih (iv := iv) (tv₁ := tv₁.set x t) (tv₂ := tv₂.set x t) ?_).mpr hb⟩
        intro id hid
        simp only [TermValuation.set]
        split
        · rfl
        · exact h id (by simpa [termMetas] using hid)
  | allT i body ih =>
      simp only [TraceFormula.eval]
      apply forall_congr'
      intro k
      exact ih (iv := iv.set i k) h
  | exT i body ih =>
      simp only [TraceFormula.eval]
      apply exists_congr
      intro k
      exact ih (iv := iv.set i k) h

/-- Formula evaluation depends on the time valuation only at `timeMetas`. -/
theorem TraceFormula.eval_congr_iv (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    {iv₁ iv₂ : TimeValuation} (phi : TraceFormula Sig)
    (h : ∀ id ∈ phi.timeMetas, iv₁ id = iv₂ id) :
    phi.eval dt tv iv₁ ↔ phi.eval dt tv iv₂ := by
  induction phi generalizing iv₁ iv₂ tv with
  | tt | ff | mEq _ _ => simp [TraceFormula.eval]
  | action A i => simp [TraceFormula.eval, h i (by simp [timeMetas])]
  | tLt i j | tEq i j => simp [TraceFormula.eval, h i (by simp [timeMetas]),
      h j (by simp [timeMetas])]
  | neg phi ih => simpa [TraceFormula.eval] using not_congr (ih (tv := tv) h)
  | and a b iha ihb =>
      exact and_congr (iha (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
        (ihb (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
  | or a b iha ihb =>
      exact or_congr (iha (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
        (ihb (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
  | imp a b iha ihb =>
      exact imp_congr (iha (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
        (ihb (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
  | allM sort x body ih =>
      constructor <;> intro hall t ht
      · exact (ih (tv := tv.set x t) h).mp (hall t ht)
      · exact (ih (tv := tv.set x t) h).mpr (hall t ht)
  | exM sort x body ih =>
      constructor
      · rintro ⟨t, ht, hb⟩; exact ⟨t, ht, (ih (tv := tv.set x t) h).mp hb⟩
      · rintro ⟨t, ht, hb⟩; exact ⟨t, ht, (ih (tv := tv.set x t) h).mpr hb⟩
  | allT i body ih =>
      simp only [TraceFormula.eval]
      apply forall_congr'
      intro k
      exact ih (tv := tv) fun id hid => by
        simp only [TimeValuation.set]
        split <;> rename_i heq
        · rfl
        · exact h id (by simpa [timeMetas] using hid)
  | exT i body ih =>
      simp only [TraceFormula.eval]
      apply exists_congr
      intro k
      exact ih (tv := tv) fun id hid => by
        simp only [TimeValuation.set]
        split
        · rfl
        · exact h id (by simpa [timeMetas] using hid)

/-- Theory-aware evaluation has the same finite valuation support. -/
theorem TraceFormula.evalT_congr_tv (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation} (phi : TraceFormula Sig)
    (h : ∀ id ∈ phi.termMetas, tv₁ id = tv₂ id) :
    phi.evalT T dt tv₁ iv ↔ phi.evalT T dt tv₂ iv := by
  induction phi generalizing tv₁ tv₂ iv with
  | tt | ff | tLt _ _ | tEq _ _ => simp [TraceFormula.evalT]
  | action A i =>
      simp only [TraceFormula.evalT, GActionPattern.evalT]
      rw [GActionPattern.eval_congr A
        (fun id hid => h id (by simpa [termMetas] using hid))]
  | mEq a b =>
      simp only [TraceFormula.evalT]
      rw [GTermPattern.eval_congr a (fun id hid => h id (by simp [termMetas, hid])),
        GTermPattern.eval_congr b (fun id hid => h id (by simp [termMetas, hid]))]
  | neg phi ih => simpa [TraceFormula.evalT] using not_congr (ih (iv := iv) h)
  | and a b iha ihb =>
      exact and_congr (iha (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
        (ihb (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
  | or a b iha ihb =>
      exact or_congr (iha (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
        (ihb (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
  | imp a b iha ihb =>
      exact imp_congr (iha (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
        (ihb (iv := iv) fun id hid => h id (by simp [termMetas, hid]))
  | allM sort x body ih =>
      constructor <;> intro hall t ht
      · apply (ih (iv := iv) (tv₁ := tv₁.set x (T.normTerm t))
          (tv₂ := tv₂.set x (T.normTerm t))
          (fun id hid => ?_)).mp (hall t ht)
        simp only [TermValuation.set]
        split
        · rfl
        · exact h id (by simpa [termMetas] using hid)
      · apply (ih (iv := iv) (tv₁ := tv₁.set x (T.normTerm t))
          (tv₂ := tv₂.set x (T.normTerm t))
          (fun id hid => ?_)).mpr (hall t ht)
        simp only [TermValuation.set]
        split
        · rfl
        · exact h id (by simpa [termMetas] using hid)
  | exM sort x body ih =>
      constructor
      · rintro ⟨t, ht, hb⟩
        refine ⟨t, ht, (ih (iv := iv) (tv₁ := tv₁.set x (T.normTerm t))
          (tv₂ := tv₂.set x (T.normTerm t)) ?_).mp hb⟩
        intro id hid
        simp only [TermValuation.set]
        split
        · rfl
        · exact h id (by simpa [termMetas] using hid)
      · rintro ⟨t, ht, hb⟩
        refine ⟨t, ht, (ih (iv := iv) (tv₁ := tv₁.set x (T.normTerm t))
          (tv₂ := tv₂.set x (T.normTerm t)) ?_).mpr hb⟩
        intro id hid
        simp only [TermValuation.set]
        split
        · rfl
        · exact h id (by simpa [termMetas] using hid)
  | allT i body ih =>
      simp only [TraceFormula.evalT]
      apply forall_congr'
      intro k
      exact ih (iv := iv.set i k) h
  | exT i body ih =>
      simp only [TraceFormula.evalT]
      apply exists_congr
      intro k
      exact ih (iv := iv.set i k) h

theorem TraceFormula.evalT_congr_iv (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation} (phi : TraceFormula Sig)
    (h : ∀ id ∈ phi.timeMetas, iv₁ id = iv₂ id) :
    phi.evalT T dt tv iv₁ ↔ phi.evalT T dt tv iv₂ := by
  induction phi generalizing iv₁ iv₂ tv with
  | tt | ff | mEq _ _ => simp [TraceFormula.evalT]
  | action A i => simp [TraceFormula.evalT, h i (by simp [timeMetas])]
  | tLt i j | tEq i j => simp [TraceFormula.evalT, h i (by simp [timeMetas]),
      h j (by simp [timeMetas])]
  | neg phi ih => simpa [TraceFormula.evalT] using not_congr (ih (tv := tv) h)
  | and a b iha ihb =>
      exact and_congr (iha (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
        (ihb (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
  | or a b iha ihb =>
      exact or_congr (iha (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
        (ihb (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
  | imp a b iha ihb =>
      exact imp_congr (iha (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
        (ihb (tv := tv) fun id hid => h id (by simp [timeMetas, hid]))
  | allM sort x body ih =>
      constructor <;> intro hall t ht
      · exact (ih (tv := tv.set x (T.normTerm t)) h).mp (hall t ht)
      · exact (ih (tv := tv.set x (T.normTerm t)) h).mpr (hall t ht)
  | exM sort x body ih =>
      constructor
      · rintro ⟨t, ht, hb⟩
        exact ⟨t, ht, (ih (tv := tv.set x (T.normTerm t)) h).mp hb⟩
      · rintro ⟨t, ht, hb⟩
        exact ⟨t, ht, (ih (tv := tv.set x (T.normTerm t)) h).mpr hb⟩
  | allT i body ih =>
      simp only [TraceFormula.evalT]
      apply forall_congr'
      intro k
      exact ih (tv := tv) fun id hid => by
        simp only [TimeValuation.set]
        split
        · rfl
        · exact h id (by simpa [timeMetas] using hid)
  | exT i body ih =>
      simp only [TraceFormula.evalT]
      apply exists_congr
      intro k
      exact ih (tv := tv) fun id hid => by
        simp only [TimeValuation.set]
        split
        · rfl
        · exact h id (by simpa [timeMetas] using hid)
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

def FormulaAtom.eval (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) : FormulaAtom Sig → Prop
  | .action A i => dt.actionAtIdx (A.eval tv) (iv i)
  | .tLt i j => iv i < iv j
  | .tEq i j => iv i = iv j
  | .mEq a b => a.eval tv = b.eval tv

def FormulaAtom.evalT (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) : FormulaAtom Sig → Prop
  | .action A i => dt.actionAtIdx (A.evalT T tv) (iv i)
  | .tLt i j => iv i < iv j
  | .tEq i j => iv i = iv j
  | .mEq a b => T.TermEq (a.eval tv) (b.eval tv)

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

def NNFFormula.eval (dt : GDetailedTrace Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .atom true a, tv, iv => a.eval dt tv iv
  | .atom false a, tv, iv => ¬ a.eval dt tv iv
  | .and a b, tv, iv => a.eval dt tv iv ∧ b.eval dt tv iv
  | .or a b, tv, iv => a.eval dt tv iv ∨ b.eval dt tv iv
  | .allM s x body, tv, iv => ∀ t, s.ok t → body.eval dt (tv.set x t) iv
  | .exM s x body, tv, iv => ∃ t, s.ok t ∧ body.eval dt (tv.set x t) iv
  | .allT i body, tv, iv => ∀ k, body.eval dt tv (iv.set i k)
  | .exT i body, tv, iv => ∃ k, body.eval dt tv (iv.set i k)

def NNFFormula.evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .atom true a, tv, iv => a.evalT T dt tv iv
  | .atom false a, tv, iv => ¬ a.evalT T dt tv iv
  | .and a b, tv, iv => a.evalT T dt tv iv ∧ b.evalT T dt tv iv
  | .or a b, tv, iv => a.evalT T dt tv iv ∨ b.evalT T dt tv iv
  | .allM s x body, tv, iv => ∀ t, s.ok (T.normTerm t) →
      body.evalT T dt (tv.set x (T.normTerm t)) iv
  | .exM s x body, tv, iv => ∃ t, s.ok (T.normTerm t) ∧
      body.evalT T dt (tv.set x (T.normTerm t)) iv
  | .allT i body, tv, iv => ∀ k, body.evalT T dt tv (iv.set i k)
  | .exT i body, tv, iv => ∃ k, body.evalT T dt tv (iv.set i k)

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

/-- Evaluating a renamed atom under `iv'` agrees with the original under `ivb`
when `iv'` reads `dst` as `ivb src` and agrees with `ivb` on the atom's other
slots. -/
theorem FormulaAtom.renameSlot_eval {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv' ivb : TimeValuation} {src dst : TimeMetaId}
    (a : FormulaAtom Sig)
    (hdst : iv' dst = ivb src)
    (h : ∀ s ∈ a.toTrace.timeMetas, s ≠ src → iv' s = ivb s) :
    (a.renameSlot src dst).eval dt tv iv' = a.eval dt tv ivb := by
  cases a with
  | action A s =>
      by_cases hs : s = src
      · subst hs
        simp [renameSlot, eval, hdst]
      · simp [renameSlot, eval, hs,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs]
  | tLt s t =>
      by_cases hs : s = src <;> by_cases ht : t = src
      · subst hs; subst ht; simp [renameSlot, eval, hdst]
      · subst hs
        simp [renameSlot, eval, ht, hdst,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
      · subst ht
        simp [renameSlot, eval, hs, hdst,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs]
      · simp [renameSlot, eval, hs, ht,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
  | tEq s t =>
      by_cases hs : s = src <;> by_cases ht : t = src
      · subst hs; subst ht; simp [renameSlot, eval, hdst]
      · subst hs
        simp [renameSlot, eval, ht, hdst,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
      · subst ht
        simp [renameSlot, eval, hs, hdst,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs]
      · simp [renameSlot, eval, hs, ht,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
  | mEq a b => simp [renameSlot, eval]

/-- Theory-aware counterpart of `renameSlot_eval`.  Renaming a time variable
does not interact with term normalization. -/
theorem FormulaAtom.renameSlot_evalT (T : GTheory Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv' ivb : TimeValuation} {src dst : TimeMetaId}
    (a : FormulaAtom Sig)
    (hdst : iv' dst = ivb src)
    (h : ∀ s ∈ a.toTrace.timeMetas, s ≠ src → iv' s = ivb s) :
    (a.renameSlot src dst).evalT T dt tv iv' = a.evalT T dt tv ivb := by
  cases a with
  | action A s =>
      by_cases hs : s = src
      · subst hs
        simp [renameSlot, evalT, hdst]
      · simp [renameSlot, evalT, hs,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs]
  | tLt s t =>
      by_cases hs : s = src <;> by_cases ht : t = src
      · subst hs; subst ht; simp [renameSlot, evalT, hdst]
      · subst hs
        simp [renameSlot, evalT, ht, hdst,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
      · subst ht
        simp [renameSlot, evalT, hs, hdst,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs]
      · simp [renameSlot, evalT, hs, ht,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
  | tEq s t =>
      by_cases hs : s = src <;> by_cases ht : t = src
      · subst hs; subst ht; simp [renameSlot, evalT, hdst]
      · subst hs
        simp [renameSlot, evalT, ht, hdst,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
      · subst ht
        simp [renameSlot, evalT, hs, hdst,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs]
      · simp [renameSlot, evalT, hs, ht,
          h s (by simp [toTrace, TraceFormula.timeMetas]) hs,
          h t (by simp [toTrace, TraceFormula.timeMetas]) ht]
  | mEq a b => simp [renameSlot, evalT]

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

theorem NNFFormula.eval_toTrace (phi : NNFFormula Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    phi.eval dt tv iv ↔ phi.toTrace.eval dt tv iv := by
  induction phi generalizing tv iv with
  | tt | ff => simp [NNFFormula.eval, NNFFormula.toTrace, TraceFormula.eval]
  | atom polarity atom =>
      cases polarity <;> cases atom <;>
        simp [NNFFormula.eval, NNFFormula.toTrace, FormulaAtom.eval,
          FormulaAtom.toTrace, TraceFormula.eval]
  | and a b iha ihb | or a b iha ihb =>
      simp [NNFFormula.eval, NNFFormula.toTrace, TraceFormula.eval, iha, ihb]
  | allM s x body ih | exM s x body ih =>
      simp [NNFFormula.eval, NNFFormula.toTrace, TraceFormula.eval, ih]
  | allT i body ih | exT i body ih =>
      simp [NNFFormula.eval, NNFFormula.toTrace, TraceFormula.eval, ih]

theorem NNFFormula.evalT_toTrace (T : GTheory Sig) (phi : NNFFormula Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation) :
    phi.evalT T dt tv iv ↔ phi.toTrace.evalT T dt tv iv := by
  induction phi generalizing tv iv with
  | tt | ff => simp [NNFFormula.evalT, NNFFormula.toTrace, TraceFormula.evalT]
  | atom polarity atom =>
      cases polarity <;> cases atom <;>
        simp [NNFFormula.evalT, NNFFormula.toTrace, FormulaAtom.evalT,
          FormulaAtom.toTrace, TraceFormula.evalT]
  | and a b iha ihb | or a b iha ihb =>
      simp [NNFFormula.evalT, NNFFormula.toTrace, TraceFormula.evalT, iha, ihb]
  | allM s x body ih | exM s x body ih =>
      simp [NNFFormula.evalT, NNFFormula.toTrace, TraceFormula.evalT, ih]
  | allT i body ih | exT i body ih =>
      simp [NNFFormula.evalT, NNFFormula.toTrace, TraceFormula.evalT, ih]

theorem NNFFormula.eval_congr_tv (phi : NNFFormula Sig) (dt : GDetailedTrace Sig)
    (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ id ∈ phi.termMetas, tv₁ id = tv₂ id) :
    phi.eval dt tv₁ iv ↔ phi.eval dt tv₂ iv := by
  rw [phi.eval_toTrace, phi.eval_toTrace]
  exact phi.toTrace.eval_congr_tv dt iv h

theorem NNFFormula.eval_congr_iv (phi : NNFFormula Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation}
    (h : ∀ id ∈ phi.timeMetas, iv₁ id = iv₂ id) :
    phi.eval dt tv iv₁ ↔ phi.eval dt tv iv₂ := by
  rw [phi.eval_toTrace, phi.eval_toTrace]
  exact phi.toTrace.eval_congr_iv dt tv h

theorem NNFFormula.evalT_congr_tv (T : GTheory Sig) (phi : NNFFormula Sig)
    (dt : GDetailedTrace Sig) (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation}
    (h : ∀ id ∈ phi.termMetas, tv₁ id = tv₂ id) :
    phi.evalT T dt tv₁ iv ↔ phi.evalT T dt tv₂ iv := by
  rw [phi.evalT_toTrace, phi.evalT_toTrace]
  exact phi.toTrace.evalT_congr_tv T dt iv h

theorem NNFFormula.evalT_congr_iv (T : GTheory Sig) (phi : NNFFormula Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation}
    (h : ∀ id ∈ phi.timeMetas, iv₁ id = iv₂ id) :
    phi.evalT T dt tv iv₁ ↔ phi.evalT T dt tv iv₂ := by
  rw [phi.evalT_toTrace, phi.evalT_toTrace]
  exact phi.toTrace.evalT_congr_iv T dt tv h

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

/-- Normalization preserves the requested polarity. -/
theorem TraceFormula.toNNF_eval (phi : TraceFormula Sig) (positive : Bool)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation) :
    (phi.toNNF positive).eval dt tv iv ↔
      if positive then phi.eval dt tv iv else ¬ phi.eval dt tv iv := by
  classical
  induction phi generalizing positive tv iv <;> cases positive <;>
    simp_all [toNNF, NNFFormula.eval, FormulaAtom.eval, TraceFormula.eval,
      Classical.not_forall]
  all_goals simp [Decidable.imp_iff_not_or]

theorem TraceFormula.toNNF_evalT (T : GTheory Sig) (phi : TraceFormula Sig)
    (positive : Bool) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) :
    (phi.toNNF positive).evalT T dt tv iv ↔
      if positive then phi.evalT T dt tv iv else ¬ phi.evalT T dt tv iv := by
  classical
  induction phi generalizing positive tv iv <;> cases positive <;>
    simp_all [toNNF, NNFFormula.evalT, FormulaAtom.evalT, TraceFormula.evalT,
      Classical.not_forall]
  all_goals simp [Decidable.imp_iff_not_or]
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
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace φ`: some valid trace satisfies the property (the attack /
falsification mode — `Refutes registry φ` below witnesses `¬ Holds registry φ`
when applied to `φ.neg`). -/
def TraceFormula.Sat (registry : GRuleRegistry Sig) (φ : TraceFormula Sig) : Prop :=
  ∃ dt, registry.DetailedTraces dt ∧ dt.FreshUnique ∧
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- A satisfiable negation refutes an all-traces claim: a concrete valid trace
violating `φ` is exactly an attack on `Holds registry φ`. -/
theorem TraceFormula.not_Holds_of_Sat_neg {registry : GRuleRegistry Sig}
    {φ : TraceFormula Sig} (h : (φ.neg).Sat registry) : ¬ φ.Holds registry := by
  obtain ⟨dt, htr, hvalid, hne⟩ := h
  intro hall
  exact hne (hall dt htr hvalid)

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

end TamaleanCore
