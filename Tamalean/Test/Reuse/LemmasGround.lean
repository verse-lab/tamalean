module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Lemmas seeded into the search for a trace, over a model with ground equations

`certify` proves an exists-trace goal by a trace that its search finds and the kernel checks.
Over a model whose ground equations sit over a theory with equations of its own (here
`verify(sign(m, k), pk(k)) = true` over Diffie–Hellman, as in `dh.spthy`), the search runs over
the model itself, as over any other model, so the lemmas of `with` and `with_nonredundant`, which
are seeded into that search, are lemmas over the model.

* Lemmas over the model, in both clauses at once, are seeded, and `certify` proves the goal.
* A lemma over another registry of the same signature (the textbook attacker's) is refused, with
  both registries named and what to do.  The refusal used to be lost: the search runs in a state
  that `certify` restores afterwards, which erased the error logged for the clause, and the goal was
  left to the `sorry` put in the clause's place, with no message but "declaration uses `sorry`".
* Any other error in a clause's term reaches the user too: a `using` clause given a lemma.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Reuse.LemmasGround

open Tamalean.Engine.Frontend

tamarin_theory GroundLemmas
builtins: diffie-hellman
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true
rule Gen: [ Fr(~k) ] --[ Gen(~k) ]-> [ Out(pk(~k)) ]
end

namespace GroundLemmas

open Tamalean.Metatheory Tamalean.Engine

/-- `Ex k #i. Gen(k) @ #i`, with the constructors: `tamarinFormula` states all-traces lemmas. -/
abbrev someKeyFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Gen [.metaVar ⟨0⟩]) ⟨0⟩))

/-- A key is generated once. -/
abbrev keyOnceFormula : TraceFormula protocolSig :=
  tamarinFormula All k #i #j. Gen(k) @ #i & Gen(k) @ #j ==> #i = #j

theorem keyOnce : TraceFormula.Holds registry keyOnceFormula := by
  certify

theorem keyOnce_nonRedundant : ModuloTheory.HoldsNonRedundant registry keyOnceFormula := by
  certify

/-- The same lemma over the textbook registry's normalized traces, a registry of its own, by the
bridge from the textbook attacker. -/
theorem keyOnce_textbook : TraceFormula.Holds registry.textbook keyOnceFormula :=
  (TextbookAttacker.holdsNormalized_iff (by decide)).mpr keyOnce

/-! ## Lemmas over the model: seeded -/

/-- Both clauses at once, each with the lemma over `registry`. -/
theorem someKey : TraceFormula.Sat registry someKeyFormula := by
  certify with [ReusableLemma.ofHolds keyOnce]
    with_nonredundant [ReusableLemma.ofHoldsNonRedundant keyOnce_nonRedundant]

/-! ## A lemma over another registry: refused -/

/--
error: reuse: the lemmas of `with` are stated over
  registry.textbook
and are seeded into a refutation over
  registry
A lemma is seeded only into a refutation over the registry it is stated over: state and prove the lemmas over `registry`.
-/
#guard_msgs in
example : TraceFormula.Sat registry someKeyFormula := by
  certify with [ReusableLemma.ofHolds keyOnce_textbook]

/-! ## Another error in a clause -/

/--
error: Application type mismatch: The argument
  keyOnce
has type
  TraceFormula.Holds registry keyOnceFormula
of sort `Prop` but is expected to have type
  Refutation.Checker.GraphSource protocolSig
of sort `Type` in the application
  List.cons keyOnce
-/
#guard_msgs in
example : TraceFormula.Sat registry someKeyFormula := by
  certify using [keyOnce]

end GroundLemmas

end Tamalean.Test.Reuse.LemmasGround
