module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Lemmas seeded into the search for a trace, over a model with ground equations

`certify` proves an exists-trace goal by a trace that its search finds and the kernel checks.
Over a model whose ground equations sit over a theory with equations of its own (here
`verify(sign(m, k), pk(k)) = true` over Diffie–Hellman, as in `dh.spthy`), the search runs over
the model without its ground equations (`GroundBase`), and the kernel checks the trace over the
model itself.  The lemmas of `with` and `with_nonredundant` are seeded into that search, so they
are stated over the model without its ground equations: a lemma over the model is not known to
hold there.

* A lemma over the model is refused, in either clause, with both registries named and what to do.
  The refusal used to be lost: the search runs in a state that `certify` restores afterwards, which
  erased the error logged for the clause, and the goal was left to the `sorry` put in the clause's
  place, with no message but "declaration uses `sorry`".
* The same lemma, stated and proved over the model without its ground equations, is seeded in
  both clauses at once, and `certify` proves the goal.
* Any other error in a clause's term reaches the user too: a `using` clause given a lemma.
-/

@[expose] public section

namespace Tamalean.Test.Reuse.LemmasGround

open Tamalean.Core.Frontend

tamarin_theory GroundLemmas
builtins: diffie-hellman
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true
rule Gen: [ Fr(~k) ] --[ Gen(~k) ]-> [ Out(pk(~k)) ]
end

namespace GroundLemmas

open Tamalean.Core

/-- `Ex k #i. Gen(k) @ #i`, with the constructors: `tamarinFormula` states all-traces lemmas. -/
abbrev someKeyFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Gen [.metaVar ⟨0⟩]) ⟨0⟩))

/-- A key is generated once. -/
abbrev keyOnceFormula : TraceFormula protocolSig :=
  tamarinFormula All k #i #j. Gen(k) @ #i & Gen(k) @ #j ==> #i = #j

theorem keyOnce : ModuloTheory.Holds registry keyOnceFormula := by
  certify

theorem keyOnce_nonRedundant : ModuloTheory.HoldsNonRedundant registry keyOnceFormula := by
  certify

theorem keyOnce_base : ModuloTheory.Holds baseRegistry keyOnceFormula := by
  certify

theorem keyOnce_base_nonRedundant :
    ModuloTheory.HoldsNonRedundant baseRegistry keyOnceFormula := by
  certify

/-! ## Lemmas over the model: refused -/

/--
error: reuse: the lemmas of `with_nonredundant` are stated over
  registry
and are seeded into a refutation over
  baseRegistry
the model without its ground equations (`GroundBase`), over which `certify` searches for the trace of an exists-trace goal.  A lemma proved over the model is not known to hold there: state and prove the lemmas over `baseRegistry`, and seed those.
-/
#guard_msgs in
example : ModuloTheory.Sat registry someKeyFormula := by
  certify with_nonredundant [ReusableLemma.ofHoldsNonRedundant keyOnce_nonRedundant]

/--
error: reuse: the lemmas of `with` are stated over
  registry
and are seeded into a refutation over
  baseRegistry
the model without its ground equations (`GroundBase`), over which `certify` searches for the trace of an exists-trace goal.  A lemma proved over the model is not known to hold there: state and prove the lemmas over `baseRegistry`, and seed those.
-/
#guard_msgs in
example : ModuloTheory.Sat registry someKeyFormula := by
  certify with [ReusableLemma.ofModuloHolds keyOnce]

/-! ## Lemmas over the model without its ground equations: seeded -/

/-- Both clauses at once, each with the lemma over `baseRegistry`. -/
theorem someKey : ModuloTheory.Sat registry someKeyFormula := by
  certify with [ReusableLemma.ofModuloHolds keyOnce_base]
    with_nonredundant [ReusableLemma.ofHoldsNonRedundant keyOnce_base_nonRedundant]

/-! ## Another error in a clause -/

/--
error: Application type mismatch: The argument
  keyOnce_base
has type
  ModuloTheory.Holds baseRegistry keyOnceFormula
of sort `Prop` but is expected to have type
  Refutation.Checker.GraphSource protocolSig
of sort `Type` in the application
  List.cons keyOnce_base
-/
#guard_msgs in
example : ModuloTheory.Sat registry someKeyFormula := by
  certify using [keyOnce_base]

end GroundLemmas

end Tamalean.Test.Reuse.LemmasGround
