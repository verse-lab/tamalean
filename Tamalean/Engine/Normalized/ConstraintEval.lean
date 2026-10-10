import Tamalean.Engine.Normalized.ConstraintLanguage
import Tamalean.Engine.Normalized.Witness
import Tamalean.Engine.Syntax.Deconstruction

/-!
# Evaluating a constraint on a witness

A trace realizes a context of the refutation checker when one valuation of the context's
metavariables and one of its slots, with a provider assignment of the trace, satisfy every
constraint of it (`CtxRealized`, `Constraint.holds`).  `Constraint.holdsB registry w tv iv π c`
decides a constraint on a *witness* (`Witness.StepD`, the steps the witness check replays) under
given valuations and a given provider assignment, and `realizesB registry w tv iv π ctx` every
constraint of a context.  The kernel runs them, so they are trusted only through their soundness
theorems, `Constraint.holds_of_holdsB` and `ctxRealized_of_realizesB` in
`ConstraintEvalSound.lean`: a context the witness realizes under `tv`, `iv` and `π`, as
`realizesB` finds, is realized by the witness's trace, when `π` is a provider assignment of it
(`providersB`).

Each constraint is decided as `Constraint.holds` states it:

* **a formula**, by the witness evaluator on the labels (`TraceEval.evalG`), where that decides
  it.  One more shape is decided: the statement that no step lies between two slots,
  `∀ #k. ¬(#a < #k) ∨ ¬(#k < #b)` (`Constraint.adjacent`).  No action bounds its quantifier, so
  `evalG` leaves it undecided; it says that `#b` is at most one after `#a`, and is decided so;
* **a sort condition**, on the normal form it reads (`Witness.condB`);
* **a fact in the state at a slot**, on the state of the replay before the step at the slot's
  time point (`stateAtD`); beyond the witness that is the state after its last step, as
  `Constraint.holds` has it;
* **a rule, a premise or a conclusion at a slot**, on the step at the slot's time point;
* **a node**, on the step at the slot's time point: its rule, and the normal form of its value at
  each parameter of the rule against the node's pattern there;
* **an edge**, on the steps at its two time points: the first is before the second, its conclusion
  at the edge's index is the second's premise there, and the provider assignment says so;
* **a chain by positions**, by a walk back from its end along the provider assignment
  (`pathB`): the end's provider is the chain's start, or the conclusion of a step of a
  deconstruction rule whose `KD` premise the chain reaches in turn;
* **a chain of deconstruction steps**, by one pass over the steps strictly between its two time
  points (`chainReach`): the pass keeps the terms whose `KD` ends a chain from the start, and a
  step of a deconstruction rule that reads the `KD` of one of them adds the term whose `KD` it
  concludes.  The chain holds when the step at its first time point concludes the `KD` it starts
  with, that time point is before the second, and its goal is among the terms reached.

It is sound and not complete: a formula with a quantifier that `evalG` does not decide, other
than the one above, is not found to hold.  Every other constraint is decided as it is stated; for
a chain that is by construction (every step of a chain lies in the window the pass reads, and
the pass follows every deconstruction step that continues one), and not proved.

The valuations a construction returns are data (`Realization`): the values of the context's
metavariables, the time points of its slots and the provider of each premise of the trace, as
lists, which a kernel evaluation reads as a literal term.
-/

namespace Tamalean.Core.Witness

open Tamalean.Core TraceEval Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The states and the steps of a witness -/

/-- The states of the replay of a witness from `s`, as far as its steps fire: the state before
each step, and the state after the last. -/
def statesFromD (registry : GRuleRegistry Sig) : StateD Sig → List (StepD Sig) → List (StateD Sig)
  | s, [] => [s]
  | s, st :: sts =>
      s :: match registry.rules[st.rule]? with
        | some r =>
            match fireD registry.theory s r st.valuation with
            | some s' => statesFromD registry s' sts
            | none => []
        | none => []

/-- **The state at the time point `k`** of a witness: the state after its first `k` steps, if
they fire; after all of them, for a `k` beyond the witness. -/
def stateAtD (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat) :
    Option (StateD Sig) :=
  (statesFromD registry ⟨[], []⟩ w)[min k w.length]?

/-- A test of the step at the time point `k` of a witness's trace, on its rule and its
valuation; false beyond the trace. -/
def stepB (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat)
    (test : GLawfulProtocolRule Sig → Sig.TermValuation → Bool) : Bool :=
  match (instances registry w)[k]? with
  | some p => test p.1 p.2
  | none => false

/-! ## Formulas -/

/-- The slots `#a` and `#b` of a statement that no step lies between them,
`∀ #k. ¬(#a < #k) ∨ ¬(#k < #b)` with `#k` neither of the two (`Constraint.adjacent`). -/
def adjacentSlots? : NNFFormula Sig → Option (TimeMetaId × TimeMetaId)
  | .allT k (.or (.atom false (.tLt a k')) (.atom false (.tLt k'' b))) =>
      if k' = k ∧ k'' = k ∧ a ≠ k ∧ b ≠ k then some (a, b) else none
  | _ => none

/-- **A formula, decided on the labels of a witness**: a statement that no step lies between two
slots holds when the second is at most one after the first; any other formula, when the witness
evaluator finds it true. -/
def formulaB (T : GTheory Sig) (L : Labels Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (φ : NNFFormula Sig) : Bool :=
  match adjacentSlots? φ with
  | some (a, b) => decide (iv b ≤ iv a + 1)
  | none =>
      match evalG T L φ tv iv with
      | some true => true
      | _ => false

/-! ## Chains -/

/-- **The terms a chain reaches** over the rule instances `steps`, in order: `reach` holds the
terms whose `KD` ends a chain of deconstruction steps from the chain's start, and an instance
of a deconstruction rule that reads the `KD` of one of them adds the term whose `KD` it
concludes. -/
def chainReach (T : GTheory Sig) :
    List (GLawfulProtocolRule Sig × Sig.TermValuation) → List Sig.GTerm → List Sig.GTerm
  | [], reach => reach
  | p :: steps, reach =>
      chainReach T steps
        (match DeconstructionFirst.destruction? p.1.rule with
          | some (c, _, ρ) =>
              if reach.contains (T.normTerm (c.eval p.2)) then T.normTerm (ρ.eval p.2) :: reach
              else reach
          | none => reach)

/-- **A chain, decided on a witness**: the step at the time point `i` concludes `KD start`, `i`
is before `j`, and `goal` is among the terms the chain reaches over the steps strictly between
the two (`chainReach`). -/
def chainB (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (start : Sig.GTerm) (i : Nat)
    (goal : Sig.GTerm) (j : Nat) : Bool :=
  stepB registry w i (fun r ρ => (conclusionsOf registry.theory r ρ).contains (.KD start)) &&
    decide (i < j) &&
    (chainReach registry.theory (((instances registry w).take j).drop (i + 1)) [start]).contains
      goal

/-- **An edge, decided on a witness** under the provider assignment `π`: the time point `i` is
before `j`, `π` names conclusion `k` of the step at `i` as the provider of premise `l` of the step
at `j`, and the two facts are one. -/
def edgeB (registry : GRuleRegistry Sig) (w : List (StepD Sig))
    (π : Nat → Nat → Option (Nat × Nat)) (i k j l : Nat) : Bool :=
  decide (i < j) && decide (π j l = some (i, k)) &&
    stepB registry w i fun r ρ => stepB registry w j fun r' ρ' =>
      match (conclusionsOf registry.theory r ρ)[k]?, (premisesOf registry.theory r' ρ')[l]? with
      | some f, some g => decide (f = g)
      | _, _ => false

/-- The position of the `KD` premise of the step at `d` of a witness, when that step is one of a
deconstruction rule. -/
def deconKdAt? (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (d : Nat) : Option Nat :=
  ((instances registry w)[d]?).bind fun p =>
    if p.1.rule.isDeconstruction then
      p.1.rule.premises.findIdx? fun P => (DeconstructionFirst.kdArg? P).isSome
    else none

/-- **A chain by positions, decided on a witness** under the provider assignment `π`, walking
back from its end along `π`, for at most `n` links: conclusion `k` of the step at `i` supplies
premise `l` of the step at `j` (`edgeB`); or the provider of that premise is the conclusion of a
step `d` of a deconstruction rule, and the chain reaches that step's `KD` premise.  Each link
goes to an earlier step, so `j + 1` links are enough. -/
def pathB (registry : GRuleRegistry Sig) (w : List (StepD Sig))
    (π : Nat → Nat → Option (Nat × Nat)) (i k : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, j, l =>
      edgeB registry w π i k j l ||
        match π j l with
        | some (d, 0) =>
            edgeB registry w π d 0 j l &&
              match deconKdAt? registry w d with
              | some kd => pathB registry w π i k n d kd
              | none => false
        | _ => false

end Tamalean.Core.Witness

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-- **A constraint, decided on a witness** under the valuations `tv` and `iv` and the provider
assignment `π`, as `Constraint.holds` reads it on the witness's trace. -/
def Constraint.holdsB (registry : GRuleRegistry Sig) (w : List (StepD Sig))
    (tv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    Constraint Sig → Bool
  | .formula φ => formulaB registry.theory (labelsD registry w) tv iv φ
  | .frPremise n s => stepB registry w (iv s) fun r ρ =>
      (premisesOf registry.theory r ρ).contains ((GFactPattern.Fr n).evalT registry.theory tv)
  | .factInState F s =>
      match stateAtD registry w (iv s) with
      | some st =>
          st.linear.contains (F.evalT registry.theory tv) ||
            st.persistent.contains (F.evalT registry.theory tv)
      | none => false
  | .premiseAt F s => stepB registry w (iv s) fun r ρ =>
      (premisesOf registry.theory r ρ).contains (F.evalT registry.theory tv)
  | .termCondition c => condB registry.theory tv c
  | .ruleAt rule s => stepB registry w (iv s) fun r _ => decide (r = rule)
  | .conclusionAt F s => stepB registry w (iv s) fun r ρ =>
      (conclusionsOf registry.theory r ρ).contains (F.evalT registry.theory tv)
  | .kdChain t c u s =>
      chainB registry w (t.evalT registry.theory tv) (iv c) (u.evalT registry.theory tv) (iv s)
  | .node s n => stepB registry w (iv s) fun r ρ =>
      decide (r = n.rule) && n.rule.rule.params.all fun x =>
        decide (registry.theory.normTerm (ρ x) = registry.theory.normTerm ((n.σ x).eval tv))
  | .edge s k t l => edgeB registry w π (iv s) k (iv t) l
  | .chain s k t l => pathB registry w π (iv s) k (iv t + 1) (iv t) l
  | .irreducible p =>
      decide (registry.theory.normTerm (p.eval fun x => registry.theory.normTerm (tv x)) =
        p.eval fun x => registry.theory.normTerm (tv x))

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Witness

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts -/

/-- **The witness realizes the context** under the valuations `tv` and `iv` and the provider
assignment `π`: every constraint of the context holds on it (`Constraint.holdsB`). -/
def realizesB (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (tv : Sig.TermValuation)
    (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) (ctx : Ctx Sig) : Bool :=
  ctx.all (Constraint.holdsB registry w tv iv π)

/-- **How a witness realizes a context**, as data: the values of the context's metavariables,
the time points of its slots (the position of a slot's step in the witness, or the cut at which
the state holds the slot's facts), and the provider of each premise of the witness, as
`((j, l), (i, k))`: conclusion `k` of step `i` supplies premise `l` of step `j`. -/
structure Realization (Sig : GProtocolSignature) where
  terms : List (TermMetaId × Sig.GTerm) := []
  times : List (TimeMetaId × Nat) := []
  providers : List ((Nat × Nat) × (Nat × Nat)) := []

/-- The term valuation of a realization: a metavariable it lists no value for is the public
name `""`. -/
def Realization.tv (r : Realization Sig) : Sig.TermValuation :=
  fun m => match r.terms.find? (·.1 == m) with
    | some p => p.2
    | none => .const ""

/-- The time valuation of a realization: a slot it lists no time point for is at `0`. -/
def Realization.iv (r : Realization Sig) : TimeValuation :=
  fun s => match r.times.find? (·.1 == s) with
    | some p => p.2
    | none => 0

/-- The provider assignment of a realization: a premise it lists no provider for has none. -/
def Realization.π (r : Realization Sig) : Nat → Nat → Option (Nat × Nat) :=
  fun j l => (r.providers.find? (·.1 == (j, l))).map (·.2)

end Tamalean.Core.Witness
