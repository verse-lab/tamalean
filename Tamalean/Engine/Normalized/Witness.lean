module

public import Tamalean.Engine.Normalized.TraceEval
public import Tamalean.Engine.Normalized.Carrier

/-!
# Witness traces, checked by evaluation

An exists-trace lemma (`Sat`) is proved by a trace that satisfies its formula, and a lemma over
every trace (`Holds`) is refuted by a trace that violates it.  A *witness* is such a trace written
as a list of steps (`StepD`): the index of a rule in the registry and the values of its
parameters.  `check registry φ w` decides, by evaluation alone, that the witness is a valid trace
satisfying `φ`:

* **it replays** (`replayD`): every step fires in turn from the initial state, its rule
  registered, its side conditions true, its persistent premises in the state and its linear
  premises a sub-multiset of the state's linear facts, as `GTransition` asks;
* **its fresh names are unique** (`freshUniqueB`): no built-in `Fresh t` is logged twice;
* **it satisfies `φ`**: the evaluator `evalG` (`TraceEval.lean`) decides `φ` on its labels, and
  finds it true.

The tactic `witness w` proves a goal by checking `check registry φ w = true` in the kernel alone
(`Eq.refl true`).  The soundness theorems, `sat_of_check` and its corollaries, are in
`WitnessSound.lean`.

States are lists here, which the kernel evaluates directly: the linear facts as a list read as a
multiset, the persistent facts as a list read as a set.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Witness

open Tamalean.Engine Tamalean.Engine.TraceEval

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Witnesses -/

/-- **One step of a witness**: the index of a rule in the registry's rule list, and the values of
its parameters `⟨0⟩, ⟨1⟩, …`, in order. -/
structure StepD (Sig : GProtocolSignature) where
  rule : Nat
  vals : List Sig.GTerm

/-- The valuation of a step: parameter `⟨k⟩` has the `k`-th value. -/
def StepD.valuation (s : StepD Sig) : Sig.TermValuation :=
  fun id => s.vals.getD id.val (.const "")

/-- A step by the name of its rule: the first rule of the registry with that name. -/
def StepD.named (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (name : String) (vals : List Sig.GTerm) :
    StepD Sig :=
  ⟨registry.rules.findIdx (·.name == name), vals⟩

/-- A witness by the names of its rules (`StepD.named`). -/
def ofNamed (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (steps : List (String × List Sig.GTerm)) :
    List (StepD Sig) :=
  steps.map fun (name, vals) => StepD.named registry name vals

/-- The rule instances of a witness: each step whose rule index is in range, with its rule. -/
def instances (registry : GRuleRegistry Sig) [RegistryCarrier registry] (w : List (StepD Sig)) :
    List (GLawfulProtocolRule Sig × Sig.TermValuation) :=
  w.filterMap fun st => registry.rules[st.rule]?.map (·, st.valuation)

/-- The labels of a witness: each step's actions, normalized. -/
def labelsD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (w : List (StepD Sig)) : Labels Sig :=
  (instances registry w).map fun p => p.1.rule.actions.map (·.evalT registry.theory p.2)

/-! ## Replay over list states -/

/-- A state: the linear facts, read as a multiset, and the persistent facts, read as a set. -/
structure StateD (Sig : GProtocolSignature) where
  linear : List (GFact Sig)
  persistent : List (GFact Sig)

/-- A side condition, decided on the normal form it reads (`GTermCondition.evalT`). -/
def condB (T : GTheory Sig) (ρ : Sig.TermValuation) :
    GTermCondition Sig.toGTermSignature → Bool
  | .isFresh t => match T.normTerm (t.eval ρ) with
    | .fresh _ => true
    | _ => false
  | .isConst t => match T.normTerm (t.eval ρ) with
    | .const _ => true
    | _ => false

/-- `l` is a sub-multiset of `m`. -/
def subMultisetB {α : Type} [DecidableEq α] (l m : List α) : Bool :=
  l.all fun a => l.count a ≤ m.count a

/-- `m` without one occurrence of each element of `l`: multiset difference. -/
def eraseAll {α : Type} [DecidableEq α] (m : List α) : List α → List α
  | [] => m
  | a :: l => eraseAll (m.erase a) l

/-- The premises of rule `r` under `ρ`, normalized. -/
def premisesOf (T : GTheory Sig) (r : GLawfulProtocolRule Sig) (ρ : Sig.TermValuation) :
    List (GFact Sig) :=
  r.rule.premises.map (·.evalT T ρ)

/-- The conclusions of rule `r` under `ρ`, normalized. -/
def conclusionsOf (T : GTheory Sig) (r : GLawfulProtocolRule Sig) (ρ : Sig.TermValuation) :
    List (GFact Sig) :=
  r.rule.conclusions.map (·.evalT T ρ)

/-- The facts of `l` that are linear. -/
def linearOf (l : List (GFact Sig)) : List (GFact Sig) := l.filter (!·.isPersistent)

/-- The facts of `l` that are persistent. -/
def persistentOf (l : List (GFact Sig)) : List (GFact Sig) := l.filter (·.isPersistent)

/-- Rule `r` can fire under `ρ` in `s`: its side conditions hold, its persistent premises are in
the state, and its linear premises are a sub-multiset of the state's linear facts. -/
def firesB (T : GTheory Sig) (s : StateD Sig) (r : GLawfulProtocolRule Sig)
    (ρ : Sig.TermValuation) : Bool :=
  r.rule.sideConditions.all (condB T ρ) &&
    (persistentOf (premisesOf T r ρ)).all (s.persistent.contains ·) &&
    subMultisetB (linearOf (premisesOf T r ρ)) s.linear

/-- Fire rule `r` under `ρ` in `s`: the state after it, if it can fire. -/
def fireD (T : GTheory Sig) (s : StateD Sig) (r : GLawfulProtocolRule Sig)
    (ρ : Sig.TermValuation) : Option (StateD Sig) :=
  if firesB T s r ρ then
    some ⟨eraseAll s.linear (linearOf (premisesOf T r ρ)) ++ linearOf (conclusionsOf T r ρ),
      s.persistent ++ persistentOf (conclusionsOf T r ρ)⟩
  else none

/-- Fire the steps of a witness in order from `s`. -/
def replayFromD (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : StateD Sig → List (StepD Sig) → Option (StateD Sig)
  | s, [] => some s
  | s, st :: sts =>
      match registry.rules[st.rule]? with
      | none => none
      | some r =>
          match fireD registry.theory s r st.valuation with
          | some s' => replayFromD registry s' sts
          | none => none

/-- Replay a witness from the initial state. -/
def replayD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (w : List (StepD Sig)) : Option (StateD Sig) :=
  replayFromD registry ⟨[], []⟩ w

/-! ## Fresh names -/

/-- The built-in `Fresh` actions of the labels, with their positions. -/
def freshOccs (L : Labels Sig) : List (Sig.GTerm × Nat) :=
  L.zipIdx.flatMap fun p => p.1.filterMap fun
    | .Fresh t => some (t, p.2)
    | _ => none

/-- No two entries with the same name have different positions. -/
def pairwiseB : List (Sig.GTerm × Nat) → Bool
  | [] => true
  | a :: as => as.all (fun b => !decide (a.1 = b.1) || decide (a.2 = b.2)) && pairwiseB as

/-- No fresh name is generated at two positions of the trace. -/
def freshUniqueB (L : Labels Sig) : Bool := pairwiseB (freshOccs L)

/-! ## The check -/

/-- The evaluator finds `φ` true on the labels. -/
def satisfiesB (T : GTheory Sig) (L : Labels Sig) (φ : TraceFormula Sig) : Bool :=
  match evalG T L (φ.toNNF true) (TraceFormula.dummyTV Sig) TraceFormula.dummyIV with
  | some true => true
  | _ => false

/-- **The witness check**: `w` replays, its fresh names are unique, and its labels satisfy `φ`. -/
def check (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (φ : TraceFormula Sig) (w : List (StepD Sig)) : Bool :=
  (replayD registry w).isSome && freshUniqueB (labelsD registry w) &&
    satisfiesB registry.theory (labelsD registry w) φ

end Tamalean.Engine.Witness
