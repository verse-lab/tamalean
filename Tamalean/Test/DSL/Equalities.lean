import Tamalean.Test.Reuse.Lemmas

/-!
# Equality in properties

Tamarin's formulas compare messages with `=`, meaning equality modulo the equational theory, and
timepoints with `#i = #j`, in a lemma's antecedent and in its consequent, and under `not`.  The
property DSL states them as Tamarin does: `s = t` between messages is `GTheory.TermEq` modulo the
registry's theory, the formula atom `mEq`.

* **The DSL**: what message equality, its negation, and timepoint equality and ordering in an
  antecedent elaborate to, in both readings, and that `=` is equality modulo MinimalPSK's
  equations.
* **Consequents**: two registrations of one key are of the same pair of agents.
* **Antecedents**.  The refutation solves the goal's equalities first, as Tamarin solves the
  equations of a constraint system before any goal: a timepoint equality by substitution when
  the goal is entered, a message equality by rewriting the observations along it before the
  first step (`equationMoves`).
* **Reuse.**  An equality among the conjuncts of a lemma's antecedent is a guard, as in
  Tamarin's `formulaToGuarded`: one side of which the actions fix binds the variables of its
  other side by matching; one both sides of which are fixed is a filter the branch must prove.
  `secrecy_KU_eq`, `secrecy_KU` stated with such a filter, proves a corollary with no sources at
  all, where the search alone stops at the first attacker fact; `running_implies_fresh_eq`,
  whose equality binds the parts of a `Running` claim, is instantiated at once (the plans are
  checked to instantiate the lemmas).  An antecedent must guard its variables, as in Tamarin.
-/

namespace Tamalean.Test.DSL.Equalities

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-! ## The DSL -/

/-- An antecedent equality fixes `y` by `x`; the consequent is a negated equality. -/
example : (tamarinFormula All x y #i. Reveal(x) @ #i & y = h(x) ==> not (x = y) :
      TraceFormula S) =
    .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩) (.mEq (mv 1) (.func .h [mv 0])))
      (.neg (.mEq (mv 0) (mv 1)))))) := rfl

/-- Timepoint equality and ordering, and negation, in an antecedent. -/
example : (tamarinFormula All x #i #j.
        Reveal(x) @ #i & Honest(x) @ #j & not (#i = #j) & #j < #i ==> not (x = h(x)) :
      TraceFormula S) =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
      (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩)
        (.and (.action (.ProtoAction .Honest [mv 0]) ⟨1⟩)
          (.and (.neg (.tEq ⟨0⟩ ⟨1⟩)) (.tLt ⟨1⟩ ⟨0⟩))))
      (.neg (.mEq (mv 0) (.func .h [mv 0])))))) := rfl

/-- The checker's reading states message equality as `TermEq` modulo the registry's theory. -/
example : (tamarinCheckerProperty All x y #i. Reveal(x) @ #i & y = h(x) ==> not (x = y)) ↔
    ∀ (x y : S.GTerm) (i : Nat), registry.forallTraces fun dt =>
      registry.actionAtIdx dt (.ProtoAction .Reveal [x]) i ∧
          registry.theory.TermEq y (.func .h [x]) →
        ¬ registry.theory.TermEq x y := Iff.rfl

/-- The formula atom means equality modulo the theory … -/
example (dt : GDetailedTrace S) (tv : S.TermValuation) (iv : TimeValuation)
    (a b : S.GTermPattern) :
    (TraceFormula.mEq a b).evalT registry.theory dt tv iv ↔
      registry.theory.TermEq (a.eval tv) (b.eval tv) := Iff.rfl

/-- … under MinimalPSK's equations: `fst(<a, b>) = a`, and `h(a) = a` does not hold. -/
example :
    registry.theory.TermEq (.func .fst [.func .pair [.const "a", .const "b"]]) (.const "a") := by
  decide
example : ¬ registry.theory.TermEq (.func .h [.const "a"]) (.const "a") := by decide

-- An antecedent must guard every variable and timepoint of the prefix, as in Tamarin: here `y`
-- occurs in no action, and the equality that mentions it has no guarded side.
/--
error: unguarded variable(s) y in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula
  All x y z #i. Reveal(x) @ #i & y = h(z) & z = h(x) ==> Ex #j. Reveal(y) @ #j

-- A timepoint only an ordering mentions is unguarded too.
/--
error: unguarded variable(s) #j in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula All x #i #j. Reveal(x) @ #i & #j < #i ==> Honest(x) @ #j

-- The checker's reading states the prefix's messages bare, where a refutation binds their normal
-- forms, and names no formula: the tactics take a lemma by its formula, and say so.
/--
error: certify: this goal is the checker's shallow reading of a lemma (`tamarinCheckerProperty`),
which names no formula, and the bridge to non-redundant traces takes one.
`certify` works over non-redundant traces only.  State the lemma by its formula: over every trace,
as `tamarinProperty …` (`ModuloTheory.Holds registry φ`), which the bridge takes there when it
applies, or over non-redundant traces, as `ModuloTheory.HoldsNonRedundant registry φ`.
-/
#guard_msgs (whitespace := lax) in
set_option maxRecDepth 8000 in
example : tamarinCheckerProperty All a b c d k l #i #j.
    Register(a, b, k) @ #i & Register(c, d, l) @ #j & k = l ==> #i = #j := by
  certify

/-! ## A message equality in the consequent -/

set_option maxRecDepth 8000 in
/-- Two registrations of one key are of the same pair of agents. -/
theorem register_same_agents :
    tamarinProperty
      All a b c d k #i #j. Register(a, b, k) @ #i & Register(c, d, k) @ #j ==> a = c & b = d := by
  certify

set_option maxRecDepth 8000 in
/-- Registrations of different agents never share a key: negated equalities on both sides. -/
theorem register_distinct_keys :
    tamarinProperty
      All a b c d k l #i #j.
        Register(a, b, k) @ #i & Register(c, d, l) @ #j & not (a = c) ==> not (k = l) := by
  certify

/-! ## Equalities in the antecedent -/

set_option maxRecDepth 8000 in
/-- A filter: the two keys are equal, so the registrations are one step. -/
theorem register_unique_eq :
    tamarinProperty
      All a b c d k l #i #j.
        Register(a, b, k) @ #i & Register(c, d, l) @ #j & k = l ==> #i = #j := by
  certify

set_option maxRecDepth 8000 in
/-- An equality of structured terms, decomposed into its parts. -/
theorem running_unique_eq :
    tamarinProperty
      All I R n J S m #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨J, S⟩, m⟩) @ #j
          & ⟨⟨I, R⟩, n⟩ = ⟨⟨J, S⟩, m⟩ ==> #i = #j := by
  certify

set_option maxRecDepth 8000 in
/-- Destructuring: the equality names the parts of the claim's data, which occur in no
action. -/
theorem running_implies_fresh_eq :
    tamarinProperty
      All t I R n #i. Running("R", "I", t) @ #i & t = ⟨⟨I, R⟩, n⟩ ==> Ex #j. Fresh(n) @ #j := by
  certify

set_option maxRecDepth 8000 in
/-- A timepoint equality, solved by substitution: the step of a secret claims both agents
honest.  No action guards `#j`, which the equality alone fixes: the property DSL accepts that, as
Tamarin does, but the bridge to non-redundant traces asks for an action at every time point
(`TraceFormula.bridgeableB`), so `certify` refuses the lemma, and it is proved over every trace
as it stands. -/
theorem secret_step_honest :
    tamarinProperty All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j := by
  fail_if_success certify
  certify_all_traces

set_option maxRecDepth 8000 in
/-- Two `Running` claims of one step are one claim. -/
theorem running_same_step :
    tamarinProperty
      All I R n m #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨I, R⟩, m⟩) @ #j & #i = #j
          ==> n = m := by
  certify

/-! ## Reuse -/

set_option maxRecDepth 8000 in
/-- `secrecy_KU` with its secret and the attacker's knowledge joined by an equality: a filter
guard, both sides fixed by the actions.  It mentions `KU`, and is reused: it is proved over every
trace. -/
theorem secrecy_KU_eq :
    tamarinProperty
      All A B s t #i #j. Secret(A, B, s) @ #i & KU(t) @ #j & s = t
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i := by
  certify_all_traces

/-- `secrecy_KU_eq`, ready to be seeded. -/
def secrecyKUEq : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds (show ModuloTheory.Holds registry _ from secrecy_KU_eq)

set_option maxRecDepth 8000 in
/-- With no sources at all the search stops at the first attacker fact; seeded, the lemma's
guard matches once the branch's `K(s)` is logged as `KU(s)`, and its filter holds. -/
theorem leak_needs_reveal_eq :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  fail_if_success certify using []
  certify using [] with [secrecyKUEq]

set_option maxRecDepth 8000 in
/-- Nonce secrecy from the same lemma. -/
theorem nonce_secrecy_by_eq_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with [secrecyKUEq]

set_option maxRecDepth 8000 in
/-- `running_implies_fresh` from `running_implies_fresh_eq`: the guard's equality binds `I`,
`R`, `n` by matching `⟨⟨I, R⟩, n⟩` against the claim's data. -/
theorem running_implies_fresh_by_eq_reuse :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify using [] with [ReusableLemma.ofModuloHolds
    (show ModuloTheory.Holds registry _ from running_implies_fresh_eq)]

-- The last three plans use their lemma: each instantiates it (`Reduction.instantiate` occurs in
-- the plan the kernel checks), where the first also fails without it.
open Lean in
run_meta do
  for n in [``leak_needs_reveal_eq, ``nonce_secrecy_by_eq_reuse,
      ``running_implies_fresh_by_eq_reuse] do
    let some v := (← getConstInfo n).value? (allowOpaque := true)
      | throwError "{n} has no proof term"
    unless v.getUsedConstants.contains ``Refutation.Reduction.instantiate do
      throwError "the plan of {n} instantiates no lemma"

#print axioms register_same_agents
#print axioms register_distinct_keys
#print axioms register_unique_eq
#print axioms running_unique_eq
#print axioms running_implies_fresh_eq
#print axioms secret_step_honest
#print axioms running_same_step
#print axioms secrecy_KU_eq
#print axioms leak_needs_reveal_eq
#print axioms nonce_secrecy_by_eq_reuse
#print axioms running_implies_fresh_by_eq_reuse

end Tamalean.Test.DSL.Equalities
