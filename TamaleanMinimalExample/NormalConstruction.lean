import TamaleanCore
import Theories.DHGroup
import Theories.Xor

/-!
# Normal construction end to end

Under Diffie-Hellman or xor the attacker can construct a pair without knowing its components:
`(<'1', ~n>^~k)^(~k⁻¹)` and `(<'1', ~n> ⊕ ~k) ⊕ ~k` normalize to `<'1', ~n>`.  Tamarin's
normal dependency graphs have no such construction (their rule instances are ↓-normal, CSF'12,
N1), and the normal-construction criterion (`NormalConstruction`) is that condition for the
construction steps at a symbol of the theory: their conclusion stays on the theory's layer.

Two models, one per theory, each leak a pair under a key and the key:

    rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n>^~k), Out(~k)]      (DH)
    rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n> ⊕ ~k), Out(~k)]   (xor)

What is checked here, for both:

* the models pass the criterion's requirements, decided by the kernel, with the theory's
  layer-atom law (`Theories.DHGroup.rtheory_layerAtomsClosed`,
  `Theories.Xor.xorTheory_layerAtomsClosed`);
* the elimination on a concrete trace, by `decide`: the attacker receives and coerces the
  ciphertext and the key, and cancels the key by a construction (`ku_exp` of `inv(~k)`,
  `ku_xor` of `~k`), concluding `KU(<'1', ~n>)`.  The elimination replaces that construction by
  the theory's deconstruction rule at the coerced ciphertext (`d_exp_0`, `d_xor_0`) and a
  `coerce` of the pair; the result replays, has the same labels once `KU` actions and silent
  steps are dropped, and has no construction at a theory symbol that concludes a layer atom;
* a construction whose cancelled atom the attacker built himself is dropped: its conclusion is
  known already.
-/

namespace TamaleanMinimalExample.NormalConstruction

open TamaleanCore

/-! ## The models -/

tamarin_theory DhPairLeak
builtins: diffie-hellman
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n>^~k), Out(~k)]
end

tamarin_theory XorPairLeak
builtins: xor
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(<'1', ~n> ⊕ ~k), Out(~k)]
end

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals {S : GProtocolSignature} (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Construction steps at a symbol of the theory whose conclusion is a layer atom: what the
criterion rules out, counted. -/
private def collapsing {S : GProtocolSignature} (registry : GRuleRegistry S)
    (inT : S.FunSym → Bool) (dt : GDetailedTrace S) : Nat :=
  (dt.filter fun st => match theoryConstruction? inT st with
    | some g => !onLayer inT (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))
    | none => false).length

/-! ## Diffie-Hellman -/

namespace DhCase

open DhPairLeak

private abbrev S := protocolSig
private abbrev Term := S.GTerm

/-- The symbols of the DH theory: those its gate does not admit as argument-wise. -/
private abbrev inT : Fun → Bool := fun f => !(Theories.DHGroup.rtheory theorySymbols).isOpaque f

/-- **The model passes the requirements**: the decidable part by the kernel, the layer-atom law
from the theory's, lifted through the model's destructors. -/
def requirements : TamaleanCore.NormalConstruction.Requirements registry :=
  ⟨inT, ⟨axioms, [Leak], builtinSymbols, ⟨rfl, by decide +kernel⟩⟩, by decide +kernel,
    RTheory.withDestructors_layerAtomsLaw _ destructors _ _
      (Theories.DHGroup.rtheory_layerAtomsClosed theorySymbols)⟩

/-- The theory symbols are `exp`, `mult`, `inv`, `one` and `DH_neutral`. -/
example : [Fun.exp, .mult, .inv, .one, .DH_neutral, .pair].map inT =
    [true, true, true, true, true, false] := by decide

private def n : Term := .fresh 0
private def k : Term := .fresh 1
private def pr : Term := .func .pair [.const "1", n]
private def c : Term := .func .exp [pr, k]
private def ik : Term := .func .inv [k]

/-- The attacker receives `<'1', ~n>^~k` and `~k`, coerces both, builds `inv(~k)`, and cancels:
`ku_exp(<'1', ~n>^~k, inv(~k))` concludes `KU(<'1', ~n>)`. -/
private def cancel : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S .inv (by decide), vals [k]),
   (AttackerRules.kuApply S .exp (by decide), vals [c, ik])]

private def dt : GDetailedTrace S := registry.traceOf cancel

/-- The run is a run of the model… -/
example : (registry.replay cancel).isSome = true := by decide +kernel

/-- …whose last step concludes the pair. -/
example : (dt.getLast?.map fun st => decide (GFact.KU pr ∈ st.conclusion)) = some true := by
  decide +kernel

/-- It has one construction the criterion rules out. -/
example : collapsing registry inT dt = 1 := by decide +kernel

/-- **The elimination replaces the cancelling construction** by `d_exp_0` at the coerced
`<'1', ~n>^~k` with the construction's own valuation (exponent `inv(~k)`), and a `coerce` of the
pair; pairing's elimination, which comes next among the built-in criteria, then takes the pair
apart and rebuilds it. -/
example : (normalEliminate registry inT dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "ku_inv", "d_exp_0", "coerce"] := by
  decide +kernel

/-- The result replays… -/
example : (registry.replayFrom initialState (normalEliminate registry inT dt)).isSome = true := by
  decide +kernel

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (normalEliminate registry inT dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

/-- …and no construction the criterion rules out. -/
example : collapsing registry inT (normalEliminate registry inT dt) = 0 := by decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification. -/
theorem eliminate_dt : registry.ValidTrace (normalEliminate registry inT dt) ∧
    normalConstructionCriterion inT (normalEliminate registry inT dt) :=
  ⟨normalEliminate_valid requirements dt_valid, normalEliminate_criterion requirements dt_valid.1⟩

/-- A cancellation of an atom the attacker built himself: `ku_exp(<'1', 'a'>^~k, inv(~k))` after
building `<'1', 'a'>^~k` from `<'1', 'a'>`.  The pair is known by construction, so the
elimination drops the cancelling step. -/
private def rebuilt : List (GLawfulProtocolRule S × S.TermValuation) :=
  let pa : Term := .func .pair [.const "1", .const "a"]
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.pub S, vals [.const "1"]),
   (AttackerRules.pub S, vals [.const "a"]),
   (AttackerRules.kuApply S .pair (by decide), vals [.const "1", .const "a"]),
   (AttackerRules.kuApply S .exp (by decide), vals [pa, k]),
   (AttackerRules.kuApply S .inv (by decide), vals [k]),
   (AttackerRules.kuApply S .exp (by decide), vals [.func .exp [pa, k], ik])]

example : (registry.replay rebuilt).isSome = true := by decide +kernel

example : (normalEliminate registry inT (registry.traceOf rebuilt)).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "pub", "pub", "ku_pair", "ku_exp", "ku_inv"] := by
  decide +kernel

end DhCase

/-! ## xor -/

namespace XorCase

open XorPairLeak

private abbrev S := protocolSig
private abbrev Term := S.GTerm

/-- The symbols of the xor theory: `⊕` and `zero`. -/
private abbrev inT : Fun → Bool := fun f =>
  !(Theories.Xor.xorTheory (TSig := protocolSig.toGTermSignature) .xor .zero).isOpaque f

def requirements : TamaleanCore.NormalConstruction.Requirements registry :=
  ⟨inT, ⟨axioms, [Leak], builtinSymbols, ⟨rfl, by decide +kernel⟩⟩, by decide +kernel,
    RTheory.withDestructors_layerAtomsLaw _ destructors _ _
      (Theories.Xor.xorTheory_layerAtomsClosed (Sig := protocolSig) Fun.xor Fun.zero)⟩

example : [Fun.xor, .zero, .pair].map inT = [true, true, false] := by decide

private def n : Term := .fresh 0
private def k : Term := .fresh 1
private def pr : Term := .func .pair [.const "1", n]
private def c : Term := registry.theory.normTerm (.func .xor [pr, k])

/-- The attacker receives `<'1', ~n> ⊕ ~k` and `~k`, coerces both, and cancels:
`ku_xor(<'1', ~n> ⊕ ~k, ~k)` concludes `KU(<'1', ~n>)`. -/
private def cancel : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.kuApply S .xor (by decide), vals [c, k])]

private def dt : GDetailedTrace S := registry.traceOf cancel

example : (registry.replay cancel).isSome = true := by decide +kernel

example : (dt.getLast?.map fun st => decide (GFact.KU pr ∈ st.conclusion)) = some true := by
  decide +kernel

example : collapsing registry inT dt = 1 := by decide +kernel

/-- **The elimination replaces the cancelling sum** by `d_xor_0` at the coerced
`<'1', ~n> ⊕ ~k` and a `coerce` of the pair. -/
example : (normalEliminate registry inT dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "coerce", "d_xor_0", "coerce"] := by
  decide +kernel

example : (registry.replayFrom initialState (normalEliminate registry inT dt)).isSome = true := by
  decide +kernel

example : (normalEliminate registry inT dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

example : collapsing registry inT (normalEliminate registry inT dt) = 0 := by decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

theorem eliminate_dt : registry.ValidTrace (normalEliminate registry inT dt) ∧
    normalConstructionCriterion inT (normalEliminate registry inT dt) :=
  ⟨normalEliminate_valid requirements dt_valid, normalEliminate_criterion requirements dt_valid.1⟩

end XorCase

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``DhCase.eliminate_dt, ``XorCase.eliminate_dt,
      ``TamaleanCore.normalEliminate_valid, ``TamaleanCore.normalEliminate_criterion,
      ``TamaleanCore.kuFreeLabels_normalEliminate, ``TamaleanCore.kdRoute_runs,
      ``TamaleanCore.kdRoute_none, ``TamaleanCore.normalBlock_spec,
      ``TamaleanCore.RTheory.withDestructors_layerAtomsLaw] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms TamaleanCore.normalEliminate_valid
#print axioms TamaleanCore.normalEliminate_criterion
#print axioms TamaleanCore.kdRoute_none

end TamaleanMinimalExample.NormalConstruction
