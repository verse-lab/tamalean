module

public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Test.Redundancy.Pairing
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory.Theories.Xor
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Normal construction end to end

Under Diffie-Hellman or xor the attacker can construct a pair without knowing its components:
`(<'1', ~n>^~k)^(~k⁻¹)` and `(<'1', ~n> ⊕ ~k) ⊕ ~k` normalize to `<'1', ~n>`.  Tamarin's
normal dependency graphs have no such construction (their rule instances are ↓-normal, CSF'12,
N1), and the normal-construction criterion (`NormalConstruction`) is that condition for the
construction steps at a symbol of the theory: their conclusion stays on the theory's layer.  It
comes first among the built-in criteria of a model over Diffie-Hellman or xor, before pairing,
and with it such a model splits a logged `KU(<a, b>)` eagerly, as every other model does.

Two models, one per theory, each leak a pair under a key, and the key:

    rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n>^~k), Out(~k)]      (DH)
    rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n> ⊕ ~k), Out(~k)]   (xor)

What is checked here, for both:

* the models' criteria: normal construction, pairing and the merges, with the requirements the
  frontend has the kernel decide (`registryNormalConstruction`, with the theory's layer-atom
  law), with deconstruction at the first argument of a commutative symbol on top, and the
  checker's evidence the model registers for them: eager splitting of `pair`.  The
  Diffie-Hellman model, whose rule does not multiply, also has normal deduction, right after
  normal construction (`Tamalean/Test/Redundancy/NormalDeduction.lean`);
* the elimination on a concrete trace, by `decide`: the attacker receives and coerces the
  ciphertext and the key, and cancels the key by a construction (`ku_exp` of `inv(~k)`,
  `ku_xor` of `~k`), concluding `KU(<'1', ~n>)`.  Normal construction replaces that
  construction by the theory's deconstruction rule at the coerced ciphertext (`d_exp_0`,
  `d_xor_0`) and a `coerce` of the pair; normal deduction's elimination, which comes next among
  both models' criteria, leaves out the `coerce`s of terms nothing reads as `KU`, that of the
  pair among them, so pairing finds nothing to take apart; the
  result replays, has the same labels once `KU` actions and silent steps are dropped, and has
  no construction at a theory symbol that concludes a layer atom;
* a construction whose cancelled atom the attacker built himself is dropped: its conclusion is
  known already;
* `KU(<'1', x>) @ #i ⇒ ∃ #j. KU(x) @ #j`, which Tamarin 1.10.0 verifies on both models
  (`simplify`, then "by contradiction /* from formulas */"), proved by `certify` as an explicit
  statement over non-redundant traces, in one split; over every trace it is false, with the
  concrete trace as the counterexample;
* a goal over the Diffie-Hellman model's non-redundant traces that a trace would prove, which
  `certify` refuses: the proof that the criteria keep a witness's trace does not cover normal
  construction;
* the forbidden pattern `kuOffLayer`: it closes a context in which `ku_exp`, or `ku_xor`,
  concludes a fresh name, a public name, a constant or a pair, as the context says by a sort,
  by an equation or by the `KU` it logs at the step, and nothing else closes it; it does not
  close a construction whose conclusion is an application of a symbol of the theory to open
  terms, which may normalize to anything; of the sources of a fresh name by the rules, it
  closes the constructions at the symbols of the theory;
* the secrecy of a name that no rule sends, on a model of each theory, which `certify` proves
  with those cases closed by the pattern;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NormalConstruction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive

/-! ## The models -/

tamarin_theory DhPairLeak
builtins: diffie-hellman
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n>^~k), Out(~k)]
end

tamarin_theory XorPairLeak
builtins: xor
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n> ⊕ ~k), Out(~k)]
end

tamarin_theory DhSecret
builtins: diffie-hellman
rule Gen: [Fr(~n)] --[Secret(~n)]-> []
end

tamarin_theory XorSecret
builtins: xor
rule Gen: [Fr(~n)] --[Secret(~n)]-> []
end

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Construction steps at a symbol of the theory whose conclusion is a layer atom: what the
criterion rules out, counted. -/
private def collapsing {S : GProtocolSignature} [Destructors S.toGTermSignature] (registry : GRuleRegistry S)
    [RegistryCarrier registry]
    (inT : S.FunSym → Bool) (dt : GDetailedTrace S) : Nat :=
  (dt.filter fun st => match theoryConstruction? inT st with
    | some g => !onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))
    | none => false).length

/-- The rules of the steps a context records as nodes. -/
private def stepRules {S : GProtocolSignature} [Destructors S.toGTermSignature] (ctx : Ctx S) : List String :=
  ctx.filterMap fun c => match c with
    | .node _ n => some n.rule.rule.name
    | _ => none

/-! ## Diffie-Hellman -/

namespace DhCase

open DhPairLeak

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev inT : protocolSig.FunSym → Bool := registryNormalConstruction.inT

/-- The model passes the requirements, so its criteria start with normal construction, for the
symbols of the DH theory: `exp`, `mult`, `inv`, `one` and `DH_neutral`. -/
example : [Fun.exp, .mult, .inv, .one, .DH_neutral, .pair].map inT =
    [true, true, true, true, true, false] := by decide

/-- The traces they keep: no construction at a theory symbol concludes a layer atom, normal
deduction (the model's rules do not multiply: `Tamalean/Test/Redundancy/NormalDeduction.lean`),
no pair is coerced, the merges, no step of the deconstruction rule at the second argument of
`mult` (`Tamalean/Test/Redundancy/CommutativeDeconstruction.lean`), and deconstruction before
construction with fresh names (`Tamalean/Test/Redundancy/DeductionOrder.lean`,
`Tamalean/Test/Redundancy/DeductionFresh.lean`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion inT dt ∧ normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion (Tamalean.Metatheory.Theories.DHGroup.splitGroups registry theorySymbols) dt ∧
        ForbiddenDeconstruction.criterion
          (Tamalean.Metatheory.Theories.DHGroup.forbiddenExp theorySymbols registryNormalDeduction.tests.inT)
          dt :=
  Builtin.nonRedundant_iff

/-- The patterns are normal construction's, normal deduction's four, pairing's, the second
argument's and fresh names'. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain",
      "forbiddenExp"] :=
  rfl

/-- **The checker's evidence the model registers splits `pair` eagerly**, as for a model without
an equational builtin; the merges too. -/
example : ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] := by decide
example : ReductionEvidence.kuUnique (R := criteria) = true := by decide

def n : Term := .fresh 0
def k : Term := .fresh 1
def pr : Term := .func Fun.pair [.const "1", n]
def c : Term := .func Fun.exp [pr, k]
def ik : Term := .func Fun.inv [k]

/-- The attacker receives `<'1', ~n>^~k` and `~k`, coerces both, builds `inv(~k)`, and cancels:
`ku_exp(<'1', ~n>^~k, inv(~k))` concludes `KU(<'1', ~n>)`. -/
def cancel : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [k]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [c, ik])]

def dt : GDetailedTrace S := registry.traceOf cancel

/-- The run is a run of the model… -/
example : (registry.replay cancel).isSome = true := by decide +kernel

/-- …whose last step concludes the pair… -/
example : (dt.getLast?.map fun st => decide (GFact.KU pr ∈ st.conclusion)) = some true := by
  decide +kernel

/-- …by a construction the criterion rules out. -/
example : collapsing registry inT dt = 1 := by decide +kernel

/-- **Normal construction replaces the cancelling construction** by `d_exp_0` at the coerced
`<'1', ~n>^~k` with the construction's own valuation (exponent `inv(~k)`), and a `coerce` of the
pair… -/
example : (normalEliminate registry inT dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "ku_inv", "d_exp_0", "coerce"] := by
  decide +kernel

/-- …and normal deduction, which comes next, leaves out the `coerce`s of `<'1', ~n>^~k` and of the
pair, terms the attacker has as `KD` and nothing reads as `KU`: its elimination answers a step
that only makes a known term known again by nothing.  So pairing has no coerced pair to take
apart. -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "ku_inv", "d_exp_0"] := by
  decide +kernel

/-- The result replays… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by
  decide +kernel

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

/-- …and no construction the criterion rules out, nor a coerced pair. -/
example : collapsing registry inT (criteria.eliminate dt) = 0 := by decide +kernel

example : ((criteria.eliminate dt).filter
    (transparentCoerce registry [registryPairingHead])).length = 0 := by
  decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-- A cancellation of an atom the attacker built himself: `ku_exp(<'1', 'a'>^~k, inv(~k))` after
building `<'1', 'a'>^~k` from `<'1', 'a'>`.  The pair is known by construction, so the
elimination drops the cancelling step. -/
private def rebuilt : List (GLawfulProtocolRule S × S.TermValuation) :=
  let pa : Term := .func Fun.pair [.const "1", .const "a"]
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.pub S, vals [.const "1"]),
   (AttackerRules.pub S, vals [.const "a"]),
   (AttackerRules.kuApply S Fun.pair (by decide), vals [.const "1", .const "a"]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [pa, k]),
   (AttackerRules.kuApply S Fun.inv (by decide), vals [k]),
   (AttackerRules.kuApply S Fun.exp (by decide), vals [.func Fun.exp [pa, k], ik])]

example : (registry.replay rebuilt).isSome = true := by decide +kernel

example : (normalEliminate registry inT (registry.traceOf rebuilt)).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "pub", "pub", "ku_pair", "ku_exp", "ku_inv"] := by
  decide +kernel

/-! ### A lemma on `KU`, in Tamarin's reading -/

abbrev kuPair : TraceFormula S :=
  tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j

/-- **`KU(<'1', x>) ⇒ KU(x)` over the non-redundant traces of a DH model**: no construction
cancels to the pair, so the logged pair splits into its components' `KU`, and the component's
contradicts the negated consequent: a plan of one step, as for MinimalPSK (`Pairing`). -/
theorem ku_pair_component : ModuloTheory.HoldsNonRedundant registry kuPair := by
  certify

/--
trace: [tamalean.step] refute_enter: split KU(pair($1, ?0)) at #0 into its components' KU, earlier — closes this case
-/
#guard_msgs in
set_option trace.tamalean.step true in
example : ModuloTheory.HoldsNonRedundant registry kuPair := by
  refute_enter

/-- **Over every trace the lemma is false**: on the concrete trace the attacker logs
`KU(<'1', ~n>)` at `#8`, and `KU(~n)` nowhere. -/
theorem ku_pair_component_fails : ¬ ModuloTheory.Holds registry kuPair := by
  rw [ModuloTheory.holds_iff registry kuPair]
  intro h
  have hφ := h dt dt_valid.1 dt_valid.2
  have hku : ∀ j (hj : j < dt.length), GAction.KU n ∉ dt[j].label := by decide +kernel
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  obtain ⟨j, hj, hjl⟩ := hφ n trivial 8 ⟨by decide +kernel, by decide +kernel⟩
  have hn : registry.theory.normTerm
      (((TraceFormula.dummyTV S).set ⟨0⟩ (registry.theory.normTerm n)) ⟨0⟩) = n := by
    decide +kernel
  exact hku j hj (by simpa [hn] using hjl)

/-!
A goal over this model's non-redundant traces that a trace would prove, with a formula that
mentions `KU`, is refused by `certify`: the proof that the criteria keep a witness's trace covers
the built-in criteria on a model without theory symbols, and this model's theory has some; and
the bridge, which needs no such proof, does not take a formula that mentions `KU`.
-/

/--
error: certify: a trace proves a statement over non-redundant traces only with a proof that the
criteria keep it, and `certify` has one for the built-in criteria on a model without theory symbols
alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include normal
construction and normal deduction at the symbols of a theory (a model over Diffie-Hellman or xor),
which that check does not decide.  Nor does the bridge to the traces any criteria keep apply, which
needs no such proof: its formula mentions `KU`.
Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, `¬ ModuloTheory.Holds registry
φ`); or prove in Lean that the criteria keep the trace (`Witness.satNonRedundant_of_check`,
`Witness.not_holdsNonRedundant_of_check`).
-/
#guard_msgs in
example : ¬ ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

/-! ### The forbidden pattern `kuOffLayer` -/

abbrev D : CriteriaData S := criteria.checkerData
def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
def expP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.exp [a, b]

/-- A step of `ku_exp` on `a` and `b` at `#s`, `[KU(a), KU(b)] --[KU(a^b)]-> [KU(a^b)]`, as a
reduction that adds it records it: its node, and the `KU` it logs. -/
def expAt (a b : S.GTermPattern) (s : TimeMetaId) : Ctx S :=
  [.node s ⟨AttackerRules.kuApply S Fun.exp (by decide), [a, b]⟩,
    Constraint.observed (.KU (expP a b)) s]

/-- **`ku_exp` concluding a fresh name**: the step `ku_exp(?1, ?2)` at `#1`, with `?1^?2 = ?0`
for a fresh name `?0`. -/
def freshByExp : Ctx S :=
  Constraint.eqTerm (expP (mv 1) (mv 2)) (mv 0) :: .termCondition (.isFresh (mv 0)) ::
    expAt (mv 1) (mv 2) ⟨1⟩

/-- The pattern closes it, the first of the model's ten, and normal deduction's `kuCancels`,
the fifth, which asks more of a construction; no closer does: over every trace
`(~x^~k)^inv(~k)` is such a construction. -/
example : D.patterns.map (· (.of freshByExp) freshByExp) =
    [true, false, false, false, true, false, false, false, false, false] := by
  decide +kernel
example :
    checkCloserR registry
      { D with patterns := [] }
      freshByExp = false := by
  decide +kernel

/-- So does the plan checker, at a leaf hinted to the pattern. -/
example : checkLeafPlan registry D freshByExp (.leaf (.closer (.pattern 0) [0, 1, 2, 3])) =
    some [] := by
  decide +kernel

/-- No valid non-redundant trace realizes it (`NamedCloser.check_sound` on the pattern). -/
theorem freshByExp_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt freshByExp := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 0) (by decide +kernel) h

/-- **The other conclusions it closes**: the fresh name once its definition is substituted
(`isFresh(?1^?2)`), a public name, a constant, and a pair, an application of a constructor
outside the theory, each equated with `?1^?2`; and a fresh name whose `KU` the context logs at
the step itself, with no equation. -/
example : ∀ ctx ∈ [
    .termCondition (.isFresh (expP (mv 1) (mv 2))) :: expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (expP (mv 1) (mv 2)) (mv 0) :: .termCondition (.isConst (mv 0)) ::
      expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (expP (mv 1) (mv 2)) (.const "c") :: expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (.func Fun.pair [mv 3, mv 4]) (expP (mv 1) (mv 2)) ::
      expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.observed (.KU (mv 0)) ⟨1⟩ :: .termCondition (.isFresh (mv 0)) ::
      expAt (mv 1) (mv 2) ⟨1⟩],
    D.patterns.map (· (.of ctx) ctx) = [true, false, false, false, true, false, false, false, false, false] := by
  decide +kernel

/-- **A construction whose conclusion is an application of a symbol of the theory to open terms
is not closed**: it may normalize to anything.  So `ku_exp(?1, ?2)` by itself; with a fresh name
`?0` the context relates to nothing; with `?1^?2 = ?0` for a `?0` without a sort; with
`?1^?2 = ?3 * ?4`, a product; and with `?1^?2 = fst(?3)`, an application of a destructor, which
may normalize to anything too. -/
example : ∀ ctx ∈ [
    expAt (mv 1) (mv 2) ⟨1⟩,
    .termCondition (.isFresh (mv 0)) :: expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (expP (mv 1) (mv 2)) (mv 0) :: expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (expP (mv 1) (mv 2)) (.func Fun.mult [mv 3, mv 4]) ::
      expAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (expP (mv 1) (mv 2)) (.func Fun.fst [mv 3]) :: expAt (mv 1) (mv 2) ⟨1⟩],
    checkCloserR registry D ctx = false := by decide +kernel

/-- A fresh name `?0` that the attacker's knowledge logs at `#0`. -/
private def knowsFresh : Ctx S :=
  [.observed (.KU (mv 0)) ⟨0⟩, .termCondition (.isFresh (mv 0))]

/-- **The sources of a fresh name by the rules**, the origin of its logging (`solveAction`): one
case per rule that logs `KU`, each with the search's leaf test without the patterns and with them:
the pattern closes the constructions `ku_mult` and `ku_inv`, which nothing else closes; the
construction `ku_exp` comes with its normal-form condition, as the origin inserts it
(`withConstructionNormal`), so the clash of a fresh name with an irreducible exponentiation closes
it without the pattern too (`irreducibleHead`); a clash of sorts closes the constructions of the
constants `one` and `DH_neutral` and of a pair. -/
example : ((checkReductionR registry D knowsFresh (.solveAction ⟨0⟩ (.KU (mv 0)))).getD []).map
    (fun c => (stepRules c,
          checkCloserR registry
            { D with patterns := [] } c,
      checkCloserR registry D c)) =
    [(["coerce"], false, false), (["pub"], false, false), (["gen_fresh", "fr"], false, false),
      (["ku_pair"], true, true), (["ku_exp"], true, true), (["ku_mult"], false, true),
      (["ku_inv"], false, true), (["ku_one"], true, true), (["ku_DH_neutral"], true, true)] := by
  decide +kernel

end DhCase

/-! ## xor -/

namespace XorCase

open XorPairLeak

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev inT : protocolSig.FunSym → Bool := registryNormalConstruction.inT

/-- The symbols of the xor theory: `⊕` and `zero`. -/
example : [Fun.xor, .zero, .pair].map inT = [true, true, false] := by decide

example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion inT dt ∧ normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion [] dt ∧ ForbiddenDeconstruction.criterion (fun _ => false) dt :=
  Builtin.nonRedundant_iff

example : ReductionEvidence.transparent (R := criteria) = [(Fun.pair, 2)] := by decide

def n : Term := .fresh 0
def k : Term := .fresh 1
def pr : Term := .func Fun.pair [.const "1", n]
def c : Term := registry.theory.normTerm (.func Fun.xor [pr, k])

/-- The attacker receives `<'1', ~n> ⊕ ~k` and `~k`, coerces both, and cancels:
`ku_xor(<'1', ~n> ⊕ ~k, ~k)` concludes `KU(<'1', ~n>)`. -/
def cancel : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S Fun.xor (by decide), vals [c, k])]

def dt : GDetailedTrace S := registry.traceOf cancel

example : (registry.replay cancel).isSome = true := by decide +kernel

example : (dt.getLast?.map fun st => decide (GFact.KU pr ∈ st.conclusion)) = some true := by
  decide +kernel

example : collapsing registry inT dt = 1 := by decide +kernel

/-- **Normal construction replaces the cancelling sum** by `d_xor_0` at the coerced
`<'1', ~n> ⊕ ~k` and a `coerce` of the pair. -/
example : (normalEliminate registry inT dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "d_xor_0", "coerce"] := by
  decide +kernel

/-- Among the model's criteria normal deduction comes next, whose elimination keeps what is known
as `KU` or as `KD`: the two `coerce` steps of what the attacker has as `KD` go, and nothing is
left for pairing (`Tamalean/Test/Redundancy/NormalDeductionXor.lean`). -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "d_xor_0"] := by
  decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by
  decide +kernel

example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

example : collapsing registry inT (criteria.eliminate dt) = 0 := by decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

abbrev kuPair : TraceFormula S :=
  tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j

/-- **`KU(<'1', x>) ⇒ KU(x)` over the non-redundant traces of an xor model**, in one split. -/
theorem ku_pair_component : ModuloTheory.HoldsNonRedundant registry kuPair := by
  certify

/--
trace: [tamalean.step] refute_enter: split KU(pair($1, ?0)) at #0 into its components' KU, earlier — closes this case
-/
#guard_msgs in
set_option trace.tamalean.step true in
example : ModuloTheory.HoldsNonRedundant registry kuPair := by
  refute_enter

/-- **Over every trace the lemma is false**: the attacker logs `KU(<'1', ~n>)` at `#7`, and
`KU(~n)` nowhere. -/
theorem ku_pair_component_fails : ¬ ModuloTheory.Holds registry kuPair := by
  rw [ModuloTheory.holds_iff registry kuPair]
  intro h
  have hφ := h dt dt_valid.1 dt_valid.2
  have hku : ∀ j (hj : j < dt.length), GAction.KU n ∉ dt[j].label := by decide +kernel
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  obtain ⟨j, hj, hjl⟩ := hφ n trivial 7 ⟨by decide +kernel, by decide +kernel⟩
  have hn : registry.theory.normTerm
      (((TraceFormula.dummyTV S).set ⟨0⟩ (registry.theory.normTerm n)) ⟨0⟩) = n := by
    decide +kernel
  exact hku j hj (by simpa [hn] using hjl)

/-! ### The forbidden pattern `kuOffLayer` -/

abbrev D : CriteriaData S := criteria.checkerData
def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
def xorP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.xor [a, b]

/-- A step of `ku_xor` on `a` and `b` at `#s`, with the `KU` it logs. -/
def xorAt (a b : S.GTermPattern) (s : TimeMetaId) : Ctx S :=
  [.node s ⟨AttackerRules.kuApply S Fun.xor (by decide), [a, b]⟩,
    Constraint.observed (.KU (xorP a b)) s]

/-- **`ku_xor` concluding a fresh name**: the step `ku_xor(?1, ?2)` at `#1`, with `?1 ⊕ ?2 = ?0`
for a fresh name `?0`. -/
def freshByXor : Ctx S :=
  Constraint.eqTerm (xorP (mv 1) (mv 2)) (mv 0) :: .termCondition (.isFresh (mv 0)) ::
    xorAt (mv 1) (mv 2) ⟨1⟩

/-- The pattern closes it, and so does normal deduction's `kuCancels` (a normal sum is no name),
and no other closer does: over every trace `(~x ⊕ ~k) ⊕ ~k` is such a construction. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "kdUnadmittedKey", "illegalCoerce", "kdSecondArgument", "kdFresh"] :=
  rfl
example : D.patterns.map (· (.of freshByXor) freshByXor) =
    [true, false, false, false, true, false, false, false, false] := by
  decide +kernel
example :
    checkCloserR registry
      { D with patterns := [] }
      freshByXor = false := by
  decide +kernel

theorem freshByXor_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt freshByXor := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 0) (by decide +kernel) h

/-- A sum of open terms may normalize to anything: `ku_xor(?1, ?2)` by itself, and with
`?1 ⊕ ?2 = ?0` for a `?0` without a sort, are not closed. -/
example : ∀ ctx ∈ [
    xorAt (mv 1) (mv 2) ⟨1⟩,
    Constraint.eqTerm (xorP (mv 1) (mv 2)) (mv 0) :: xorAt (mv 1) (mv 2) ⟨1⟩],
    checkCloserR registry D ctx = false := by decide +kernel

/-- **The sources of a fresh name by the rules**: the pattern closes the construction `ku_xor`,
which nothing else closes. -/
example : ((checkReductionR registry D
      [.observed (.KU (mv 0)) ⟨0⟩, .termCondition (.isFresh (mv 0))]
      (.solveAction ⟨0⟩ (.KU (mv 0)))).getD []).map
    (fun c => (stepRules c,
          checkCloserR registry
            { D with patterns := [] } c,
      checkCloserR registry D c)) =
    [(["coerce"], false, false), (["pub"], false, false), (["gen_fresh", "fr"], false, false),
      (["ku_pair"], true, true), (["ku_xor"], false, true), (["ku_zero"], true, true)] := by
  decide +kernel

end XorCase

/-! ## The pattern in a search

A name that no rule sends is secret.  The search asks where the attacker's `KU(~n)` comes from:
a `coerce` of a received message, of which there is none; `pub` and `gen_fresh`, which do not
make a name a rule generated; and a construction at a symbol of the theory that cancels to `~n`,
whose arguments' `KU` are goals of the same kind without end.  The criteria keep no trace with
such a construction, and the pattern closes those cases: two under Diffie-Hellman (`ku_mult`,
`ku_inv`), where the node of `ku_exp` comes with its normal-form condition, which closes its case
(`irreducibleHead`), and one under xor (`ku_xor`).  This is the search with the rules alone: the
model's source table, which the frontend registers and the tactics read, has the entry of a fresh
name, computed with the same criteria, whose patterns close these cases inside it; with it, the
plan reads the entry and has five nodes. -/

section RulesOnly

local instance (priority := high) : DefaultGraphSourcesUnderCriteria DhSecret.registry := ⟨[]⟩
local instance (priority := high) : DefaultGraphSourcesUnderCriteria XorSecret.registry := ⟨[]⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 14 nodes, 8 leaves, all by a reflected closer: sortConflict ×1, freshTwiceClash ×1, sortedClash ×3, irreducibleHead ×1, forbidden pattern 0 ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, solvePremise 2, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem dh_secret : ModuloTheory.Holds DhSecret.registry
    (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 11 nodes, 5 leaves, all by a reflected closer: sortConflict ×1, freshTwiceClash ×1, sortedClash ×2, forbidden pattern 0 ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, solvePremise 2, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem xor_secret : ModuloTheory.Holds XorSecret.registry
    (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify

end RulesOnly

/-! ## Which models get the criterion -/

/-- A model with a ground equation over Diffie-Hellman, `verify(sign(m, k), pk(k)) = true`, has the
criterion too: its ground head `verify` normalizes to itself or to `true`, both off the theory's
layer (`RTheory.withDestructors_offLayerRoots`), and the layer normalizes the theory's symbols
as the theory does (`RTheory.withDestructors_layerAtomsLaw`). -/
example : (Tamalean.Test.Frontend.GroundEquations.GrDH.registryNormalConstruction.inT Tamalean.Test.Frontend.GroundEquations.GrDH.Fun.exp,
    Tamalean.Test.Frontend.GroundEquations.GrDH.registryNormalConstruction.inT Tamalean.Test.Frontend.GroundEquations.GrDH.Fun.verify) =
      (true, false) := by
  decide

example : ReductionEvidence.transparent (R := HasRedundancyCriteria.criteria
    (registry := Tamalean.Test.Frontend.GroundEquations.GrDH.registry)) =
      [(Tamalean.Test.Frontend.GroundEquations.GrDH.Fun.pair, 2)] := by decide

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``DhCase.ku_pair_component, ``DhCase.ku_pair_component_fails, ``DhCase.eliminate_dt,
      ``XorCase.ku_pair_component, ``XorCase.ku_pair_component_fails, ``XorCase.eliminate_dt,
      ``Tamalean.Metatheory.normalEliminate_valid, ``Tamalean.Metatheory.normalEliminate_criterion,
      ``Tamalean.Metatheory.kuFreeLabels_normalEliminate, ``Tamalean.Metatheory.kdRoute_runs,
      ``Tamalean.Metatheory.kdRoute_none, ``Tamalean.Metatheory.normalBlock_spec,
      ``Tamalean.Engine.RTheory.withDestructors_layerAtomsLaw,
      ``Tamalean.Engine.RTheory.withDestructors_offLayerRoots,
      ``Tamalean.Engine.GTheory.offLayerRoots_of_argwise,
      ``Tamalean.Metatheory.normalConstructionCriterion_pairingEliminate,
      ``Tamalean.Metatheory.transparentSplit_normal, ``Tamalean.Metatheory.transparentSplit_of,
      ``Tamalean.Metatheory.Builtin.evidence_sound, ``Tamalean.Metatheory.kuOffLayer,
      ``Tamalean.Metatheory.offLayerPattern_sound, ``Tamalean.Metatheory.ForbiddenPattern.ofLoggedResolved,
      ``DhCase.freshByExp_unrealized, ``XorCase.freshByXor_unrealized, ``dh_secret,
      ``xor_secret] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms DhCase.ku_pair_component
#print axioms XorCase.ku_pair_component
#print axioms Tamalean.Metatheory.normalEliminate_valid
#print axioms Tamalean.Metatheory.transparentSplit_normal
#print axioms Tamalean.Metatheory.kuOffLayer

end Tamalean.Test.Redundancy.NormalConstruction
