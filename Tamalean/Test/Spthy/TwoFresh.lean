module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A fresh name taken twice

`spthy/two_fresh.spthy` has one rule, `R: [ Fr(~a), Fr(~b) ] --[ Secret(~a) ]-> [ Out(~b) ]`,
and the lemma that the attacker never knows the secret.  Tamarin 1.10.0 verifies it in 2 steps,
with no wellformedness warning.

The search's one branch: the attacker knows the secret by the output of a step of `R`, which
identifies that step with the one that logs the secret (`freshUnique`, then the two instances
parameter by parameter), and so the two names: one step of `R` that takes one fresh name at both
of its premises.  No trace has one (`fresh_consumed_once`).  The search used to be stuck at that
leaf, with no move for it; the checker's closer for it (`freshTwiceClash`) closes it, and
`certify` proves the lemma.  The plan's other leaf, where the attacker generates the secret's name
itself (`gen_fresh`), is two steps of different rules that take one fresh name, which the same
closer closes at once.

The closer reads the nodes of the context, which say what a step consumes at each premise of its
rule, and compares their `Fr` premises after the context's definitions; it needs the registry's
evidence that only `fr` concludes `Fr`.  On contexts written by hand below: two premises with one
name, two with two names, and two names that the context's equation identifies.  The kernel
evaluates it, and its soundness theorem refutes the first context on every valid trace.

The same closer closes a branch with two steps of different rules that take one fresh name, at
once, on the model `TwoRules` below and on contexts written by hand.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/two_fresh.spthy"

namespace TwoFresh

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- **The attacker never knows the secret.** -/
theorem secret : Lemmas.secret := by
  certify

/--
info: 'Tamalean.Test.Spthy.TwoFresh.secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret

-- the plan's two leaves: the step of `R` that takes one fresh name twice, and that step with a
-- step of `gen_fresh` that takes the secret's name
set_option tamalean.certifyStats true in
/--
info: certify: plan of 9 nodes, 2 leaves, all by a reflected closer: freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, freshUnique 1, nodeEq 1, openExistsAction 1, substitute 1; 1 substitute steps right after a source case or table entry; 5 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.secret := by
  certify

/-! ## The closer on contexts written by hand -/

private def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- A step of `R` (parameters `a`, `b`) that takes `?1` at both premises. -/
private def same : Ctx protocolSig := [.node ⟨0⟩ ⟨R, [mv 1, mv 1]⟩]

/-- A step of `R` that takes `?1` and `?2`. -/
private def apart : Ctx protocolSig := [.node ⟨0⟩ ⟨R, [mv 1, mv 2]⟩]

example : freshTwiceClash registry same = true := by decide +kernel
example : freshTwiceClash registry apart = false := by decide +kernel
-- the two names are one after the context's definition `?2 = ?1`
example :
    freshTwiceClash registry (.formula (.atom true (.mEq (mv 2) (mv 1))) :: apart) = true := by
  decide +kernel

/-- No valid trace realizes `same` (`freshTwiceClash_sound`). -/
example {dt : GDetailedTrace protocolSig} (hv : registry.ValidTrace dt)
    (h : CtxRealized registry dt same) : False := by
  obtain ⟨_, _, _, _, henv⟩ := h
  exact freshTwiceClash_sound registry hv.1 hv.2 (by decide +kernel) henv

end TwoFresh

/-! ## Two steps of different rules that take one fresh name

`Gen` takes a fresh name and logs it as a secret; `Leak` takes one and sends it.  The source case
of the attacker's knowledge of the secret by `Leak`'s output brings in a second step that takes
the secret's name: no trace has two steps of different rules that take one fresh name, and the
closer closes the case at once, where the search would substitute, identify the two steps
(`freshUnique`) and find their rules differ. -/

tamarin_theory TwoRules
rule Gen: [ Fr(~k) ] --[ Secret(~k) ]-> [ ]
rule Leak: [ Fr(~s) ] --> [ Out(~s) ]
end

namespace TwoRules

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

set_option tamalean.certifyStats true in
/--
info: certify: plan of 6 nodes, 2 leaves, all by a reflected closer: freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, openExistsAction 1; 0 substitute steps right after a source case or table entry; 2 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.Holds registry
    (tamarinFormula All k #i. Secret(k) @ #i ==> not (Ex #j. K(k) @ #j)) := by
  certify

private def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- A step of `Gen` and one of `Leak` that take `?1`. -/
private def twoRules : Ctx protocolSig := [.node ⟨0⟩ ⟨Gen, [mv 1]⟩, .node ⟨1⟩ ⟨Leak, [mv 1]⟩]

/-- Two steps of `Gen` that take `?1`: `freshUnique` identifies them. -/
private def oneRule : Ctx protocolSig := [.node ⟨0⟩ ⟨Gen, [mv 1]⟩, .node ⟨1⟩ ⟨Gen, [mv 1]⟩]

example : freshTwiceClash registry twoRules = true := by decide +kernel
example : freshTwiceClash registry oneRule = false := by decide +kernel
-- the two names are one after the context's definition `?2 = ?1`
example :
    freshTwiceClash registry (.formula (.atom true (.mEq (mv 2) (mv 1))) ::
      [.node ⟨0⟩ ⟨Gen, [mv 1]⟩, .node ⟨1⟩ ⟨Leak, [mv 2]⟩]) = true := by
  decide +kernel

/-- No valid trace realizes `twoRules` (`freshTwiceClash_sound`). -/
example {dt : GDetailedTrace protocolSig} (hv : registry.ValidTrace dt)
    (h : CtxRealized registry dt twoRules) : False := by
  obtain ⟨_, _, _, _, henv⟩ := h
  exact freshTwiceClash_sound registry hv.1 hv.2 (by decide +kernel) henv

end TwoRules

end Tamalean.Test.Spthy
