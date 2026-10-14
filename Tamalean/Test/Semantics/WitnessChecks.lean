import Tamalean.Examples.Minimal.ExampleTraces

/-!
# Witness traces: the evaluator and the tactic, on the happy path

Unit tests of the formula evaluator (`TraceEval.evalG`) and of the witness check, on the labels
of MinimalPSK's 17-step happy path (`ExampleTraces.HappyPath.happyRun`), each by `decide +kernel`:
quantifiers decided through action guards and equality guards, a formula the trace does not
satisfy (`some false`), formulas outside the decided fragment (`none`), and witnesses that fail
the check.  Then `witness` on the happy path, and its messages on witnesses that fail.
`certify` on the goals a witness proves is tested in
`Tamalean/Test/Search/AttackExtraction.lean`.  The Diffie–Hellman
tests, on normalized labels, are in `Tamalean/Examples/DH/Modulo.lean`.
-/

namespace Tamalean.Test.Semantics.WitnessChecks

open Tamalean.Core Tamalean.Core.TraceEval Tamalean.Core.Witness Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.ExampleTraces.HappyPath

/-- The labels of the happy path. -/
private abbrev L : Labels protocolSig := labelsD registry happyRun

/-- The evaluator on a closed formula. -/
private abbrev ev (φ : TraceFormula protocolSig) : Option Bool :=
  evalG registry.theory L (φ.toNNF true) (TraceFormula.dummyTV protocolSig) TraceFormula.dummyIV

private abbrev x : TermMetaId := ⟨0⟩
private abbrev i : TimeMetaId := ⟨0⟩
private abbrev j : TimeMetaId := ⟨1⟩
private abbrev cA : protocolSig.GTermPattern := .concrete (.const "A")
private abbrev cB : protocolSig.GTermPattern := .concrete (.const "B")

example : L.length = 17 := by decide +kernel

/-! ## Decided, true -/

/-- An action guard: some name is logged as the protocol's `Fresh` (by `i1Send`). -/
example : ev (.exM .msg x (.exT i (.action (.ProtoAction .Fresh [.metaVar x]) i))) =
    some true := by decide +kernel

/-- An equality guard, whose variable occurs in no action: `∃ x. x = 'B' ∧ ∃ #i. Honest(x) @ i`. -/
example : ev (.exM .msg x (.and (.mEq (.metaVar x) cB)
    (.exT i (.action (.ProtoAction .Honest [.metaVar x]) i)))) = some true := by decide +kernel

/-- An equality guard through a pair: `∃ x. <x, 'B'> = <'A', 'B'>`. -/
example : ev (.exM .msg x (.mEq (.func .pair [.metaVar x, cB]) (.func .pair [cA, cB]))) =
    some true := by decide +kernel

/-- A guarded universal: every honest agent is `'A'` or `'B'`. -/
example : ev (.allM .msg x (.allT i (.imp (.action (.ProtoAction .Honest [.metaVar x]) i)
    (.or (.mEq (.metaVar x) cA) (.mEq (.metaVar x) cB))))) = some true := by decide +kernel

/-- Time: the responder commits before the initiator finishes. -/
example : ev (.exT i (.exT j (.and (.action (.ProtoAction .Commit
    [.concrete (.const "R"), .concrete (.const "I"),
      .func .pair [.func .pair [cA, cB], .concrete (.fresh 3)]]) i)
    (.and (.action (.ProtoAction .Finish []) j) (.tLt i j))))) = some true := by decide +kernel

/-- A time point guarded by an equality with one bound further out: `∃ #i. Finish() @ i ∧
∃ #j. #j = #i ∧ Finish() @ #j`, with no action at `#j` before the equality. -/
example : ev (.exT i (.and (.action (.ProtoAction .Finish []) i)
    (.exT j (.and (.tEq j i) (.action (.ProtoAction .Finish []) j))))) = some true := by
  decide +kernel

/-- The same with the time points in the other order: `#j`, bound first, is guarded through
`#i`, bound after it, whose action guards it. -/
example : ev (.exT j (.exT i (.and (.and (.action (.ProtoAction .Finish []) i) (.tEq j i))
    (.action (.ProtoAction .Finish []) j)))) = some true := by decide +kernel

/-- A chain of equalities, bound in reverse: `∃ #k #j #i. Finish() @ #i ∧ #j = #i ∧ #k = #j`. -/
example : ev (.exT ⟨2⟩ (.exT j (.exT i (.and (.and (.action (.ProtoAction .Finish []) i)
    (.tEq j i)) (.tEq ⟨2⟩ j))))) = some true := by decide +kernel

/-- A universal guarded by an equality: `∀ #i #j. Finish() @ #i ∧ #j = #i ⇒ Finish() @ #j`. -/
example : ev (.allT i (.allT j (.imp (.and (.action (.ProtoAction .Finish []) i) (.tEq j i))
    (.action (.ProtoAction .Finish []) j)))) = some true := by decide +kernel

/-! ## Decided, false: the formula fails on this trace -/

/-- Nobody is revealed. -/
example : ev (.exM .msg x (.exT i (.action (.ProtoAction .Reveal [.metaVar x]) i))) =
    some false := by decide +kernel

/-- The equality guard admits `'B'` only, and `'B'` is no `'A'`. -/
example : ev (.exM .msg x (.and (.mEq (.metaVar x) cB) (.mEq (.metaVar x) cA))) =
    some false := by decide +kernel

/-- Not every honest agent is `'A'`. -/
example : ev (.allM .msg x (.allT i (.imp (.action (.ProtoAction .Honest [.metaVar x]) i)
    (.mEq (.metaVar x) cA)))) = some false := by decide +kernel

/-- A time point equal to the finishing step's finishes there too: `∃ #i #j. Finish() @ #i ∧
#j = #i ∧ ¬ Finish() @ #j` is false. -/
example : ev (.exT i (.exT j (.and (.and (.action (.ProtoAction .Finish []) i) (.tEq j i))
    (.neg (.action (.ProtoAction .Finish []) j))))) = some false := by decide +kernel

/-! ## Not decided: outside the fragment -/

/-- An unguarded message quantifier. -/
example : ev (.exM .msg x .tt) = none := by decide +kernel

/-- A time quantifier that its body does not bound to the trace. -/
example : ev (.allT i (.action (.ProtoAction .Finish []) i)) = none := by decide +kernel

/-- An equality of two time points neither of which is guarded guards neither:
`∃ #i #j. #i = #j`. -/
example : ev (.exT i (.exT j (.tEq i j))) = none := by decide +kernel

/-- An ordering is no guard: `∃ #i. Finish() @ #i ∧ ∃ #j. #j < #i`. -/
example : ev (.exT i (.and (.action (.ProtoAction .Finish []) i) (.exT j (.tLt j i)))) = none := by
  decide +kernel

/-- An equality whose other side is not fixed: it mentions a variable bound after `x`. -/
example : ev (.exM .msg x (.exM .msg ⟨1⟩ (.mEq (.metaVar x) (.metaVar ⟨1⟩)))) = none := by
  decide +kernel

/-! ## The witness check -/

private abbrev finish : TraceFormula protocolSig := .exT i (.action (.ProtoAction .Finish []) i)

example : check registry finish happyRun = true := by decide +kernel

/-- Without the attacker's `isend` of the first message, `r1Receive` cannot fire. -/
example : check registry finish (happyRun.eraseIdx 10) = false := by decide +kernel

/-- A second `fr ~0` repeats a fresh name. -/
example : check registry finish (StepD.named registry "fr" [.fresh 0] :: happyRun) = false := by
  decide +kernel

/-- A rule the registry does not have. -/
example : check registry finish (StepD.named registry "Finish" [] :: happyRun) = false := by
  decide +kernel

/-! ## The tactic

`minimal.spthy`'s `executable`, by the happy path written out: `witness` has the kernel run the
check on it.  (The model's own proof of the lemma is `certify`'s, which builds the trace:
`Tamalean/Examples/Minimal/CertifiedProofs.lean`.) -/

example : ModuloTheory.Sat registry finish := by
  witness happyRun

/-! ## The messages -/

/--
error: witness: the trace is no witness: step 10 (r1Receive) cannot fire: its premise In(senc(pair($1, ~3), ~0)) is not in the state
-/
#guard_msgs in
example : TraceFormula.Sat registry finish := by
  witness happyRun.eraseIdx 10

/--
error: witness: the trace is no witness: the fresh name ~0 is generated twice, at steps 0 and 1
-/
#guard_msgs in
example : TraceFormula.Sat registry finish := by
  witness StepD.named registry "fr" [.fresh 0] :: happyRun

/--
error: witness: the trace is no witness: the trace does not satisfy the formula: no step satisfies (∃#0. Reveal($A) @ #0)
-/
#guard_msgs in
example : TraceFormula.Sat registry (.exT i (.action (.ProtoAction .Reveal [cA]) i)) := by
  witness happyRun

/--
error: witness: the trace is no witness: the formula is outside the fragment the evaluator decides: the quantifier ∀#0 of (∀#0. Finish() @ #0) is not decided: #0 has no guard, an action of its premise at #0, or an equality of #0 with a time point bound further out or guarded in turn
-/
#guard_msgs in
example : TraceFormula.Sat registry (.allT i (.action (.ProtoAction .Finish []) i)) := by
  witness happyRun

/--
error: witness: the trace is no attack: the trace does not satisfy the formula: at #0 = 16: Finish() occurs at step 16 (#0)
-/
#guard_msgs in
example : ¬ TraceFormula.Holds registry finish := by
  witness happyRun

/-- The attack form: the happy path refutes "no run finishes". -/
example : ¬ TraceFormula.Holds registry (.neg finish) := by
  witness happyRun

end Tamalean.Test.Semantics.WitnessChecks
