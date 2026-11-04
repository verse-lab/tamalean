module

import Tamalean.Core
import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The search at the heads of ground equations

A model with `builtins: signing` normalizes with the ground equation
`verify(sign(m, k), m, pk(k)) = true` over its destructor equations (`RTheory.withGround`).
`verify` is a constructor of the attacker, which the carrier does not normalize argument-wise,
and `true` is the equation's right-hand side.  A proof searches the model with the equation, whose
carrier records a table of two variants for `verify` (`GroundRules.ruleVariants`): the
application reduces to `true`, or it is irreducible.  The search splits equations on it, and
nothing else (`SymbolVariants.equationsOnly`).  The model has its source table: the ground
equation brings no deconstruction rule, so `source_table` makes one over the model with it, as
over the model without it.  What is checked here:

* **an accepted message whose check is `true`**: `Accepted(m, true())` unifies with the action
  `Accepted(m, verify(s, m, pk(k)))` of `Accept`, and leaves the equation
  `verify(?4, ?0, pk(~?2)) = true()`, where the search used to be stuck.  Its split gives the
  signature `sign(?0, ~?2)`, and the irreducible case, whose normal form keeps the head `verify`,
  clashes with the constant `true()` (`irreducibleHead`).  The key's and the message's origins
  are the table's.  Proved; a key that is a `verify` application sorted fresh, which the search
  meets without the table, is refuted by `variantSortClash` (both variants have a head), checked
  by hand;
* **a `KU` of a signature**: the case of `KU(sign('m', 'k'))` where `ku_verify` concludes it leaves
  `verify(?1, ?2, ?3) = sign($m, $k)`, where the search used to be stuck.  Both variants clash
  with `sign`.  Proved, as Tamarin proves it;
* **a message accepted as its own check**: `Accepted(z, z)` leaves `z = verify(s, z, pk(k))`;
  its irreducible case is closed by the occurs check, which looks inside the application the
  case says is irreducible.  Proved;
* **an attack with a junk signature**, which the search for an attack finds over the model with
  its ground equation, with its source table, and the kernel checks there;
* **an attack the route through the model without the equation lost**: there the first trace
  the search found checked an honest signature, which the model with the equation accepts as
  `true`.  Over the model with the equation, the search finds the attack in which the attacker
  injects a fresh name as the signature.  `certify` searches the model without the equation
  (`GroundBase`) only where that model's theory has equations of its own (`dh.spthy`), whose
  model with them has no source table.
-/

open Tamalean.Core Tamalean.Core.Refutation

namespace Tamalean.Test.Search.GroundTables

/-! ## An accepted message whose check is `true` -/

tamarin_theory SigAccept
builtins: signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m) ] --[ Signed(~m, k) ]-> [ Out(<~m, sign(~m, k)>) ]
rule Accept: [ !Ltk(k), In(<m, s>) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

/--
info: certify: plan of 17 nodes, 5 leaves, all by a reflected closer: syntactic ×2, clashEquation ×1, irreducibleHead ×2, 1 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, freshUnique 2, substitute 2, variants 2, instantiate 1, kuImplicit 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 4 nodes below a fresh name's source, 4 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open SigAccept in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Accepted(m, true()) @ #i ==> Ex k #j. Signed(m, k) @ #j) := by
  certify

/-! ### The table and the closer, by hand -/

section ByHand

open SigAccept Checker

/-- The carrier records one table, of `verify`'s two variants, for equations only. -/
example : registry.theory.variants.map (fun V => (V.sym, V.cases.length, V.equationsOnly)) =
    [(Fun.verify, 2, true)] := by decide

/-- `verify(?0, ?1, pk(?2))`. -/
def verifyP : protocolSig.GTermPattern :=
  .func .verify [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .func .pk [.metaVar ⟨2⟩]]

/-- A `verify` application sorted fresh: no variant gives a name. -/
def sortedVerify : Ctx protocolSig := [.termCondition (.isFresh verifyP)]

example : variantSortClash registry sortedVerify = true := by decide

/-- The kernel checks the leaf hinted to the closer, which no valid trace realizes. -/
example : checkLeafPlan registry {} sortedVerify (.leaf (.closer .variantSort [0])) = some [] := by
  decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt sortedVerify → False :=
  variantSortClash_sound registry sortedVerify (by decide)

/-- An irreducible `verify` application equated with `true()`: the head of the constant's normal
form is another (`irreducibleHead`). -/
example : irreducibleHead registry
    [.irreducible verifyP, Constraint.eqTerm verifyP (.func .«true» [])] = true := by decide

end ByHand

/-! ### What the progress cases read of the carrier

The model's carrier is a ground layer over its destructor layer over free constructors, and has
what the progress cases at `verify` and `true` read (`GroundHeads.of_withGround`): its base is
argument-wise at every symbol but the destructors and has no table, and `verify`'s rule is at
`verify`'s arity, returns the nullary `true`, and names `k` only inside its argument patterns. -/

open SigAccept Search in
example : GroundHeads registry.theory groundRules :=
  GroundHeads.of_withGround _ _ _ _ (fun f => by cases f <;> decide) rfl
    (by decide)
    (by
      intro r hr
      simp only [groundRules, List.mem_singleton] at hr
      subst hr
      exact ⟨_, rfl, rfl⟩)
    (by
      intro r hr
      simp only [groundRules, List.mem_singleton] at hr
      subst hr
      exact ⟨⟨1⟩, _, List.mem_cons_self .., by decide, by decide⟩)

/-! ## A `KU` of a signature -/

tamarin_theory SendSig
builtins: signing
rule Publish: [ ] --> [ Out(verify(sign('m', 'k'), 'm', pk('k'))), Out(sign('m', 'k')) ]
end

/--
info: certify: plan of 6 nodes, 3 leaves, all by a reflected closer: timeGuardClash ×1, clashEquation ×1, irreducibleHead ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 1, substitute 1, variants 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open SendSig in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i & x = sign("m", "k") ==> Ex #j. KU("m") @ #j & #j < #i) := by
  certify

/-! ## A message accepted as its own check

`All z #i. Accepted(z, z) @ #i ==> z = true()`: `Accepted(z, z)` unifies with `Accept`'s action
where `z` is `verify(s, z, pk(k))`.  The split on `verify`'s variants gives `z = true()`, which the
lemma allows, and the irreducible case `irreducible verify(?3, ?0, pk(~?1));
verify(?3, ?0, pk(~?1)) = ?0; ?0 ≠ true()`, where the search used to be stuck: `verify` is no
symbol at which the carrier normalizes argument-wise, so the occurs check did not look inside.
It now looks inside an application the leaf says is irreducible, whose normal form is its head
over its arguments' normal forms (`occursClash`). -/

/--
info: certify: plan of 4 nodes, 2 leaves, all by a reflected closer: openContra ×1, occursClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 1, variants 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
open SigAccept in
example : ModuloTheory.Holds registry
    (tamarinFormula All z #i. Accepted(z, z) @ #i ==> z = true()) := by
  certify

/-! ## An attack with a junk signature -/

open SigAccept in
example : ¬ ModuloTheory.Holds registry
    (tamarinFormula All m x #i. Accepted(m, x) @ #i ==> x = true()) := by
  certify

/-! ## An attack the route through the model without the equation lost -/

tamarin_theory SigInject
builtins: signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m) ] --[ Signed(~m, k) ]-> [ !Sig(~m, sign(~m, k), k) ]
rule Inject: [ !Ltk(k), In(<m, s>) ] --> [ !Sig(m, s, k) ]
rule Accept: [ !Sig(m, s, k) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

-- The lemma is false: the attacker injects a fresh name as the signature.
/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (10 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
  2. gen_fresh: [Fr(~0)] --[KU(~0)]-> [KU(~0)]
  3. gen_fresh: [Fr(~3)] --[KU(~3)]-> [KU(~3)]
  4. ku_pair: [KU(~0), KU(~3)] --[KU(pair(~0, ~3))]-> [KU(pair(~0, ~3))]
  5. isend: [KU(pair(~0, ~3))] --[K(pair(~0, ~3))]-> [In(pair(~0, ~3))]
  6. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  7. Key: [Fr(~4)] --[Key(~4)]-> [Ltk(~4), Out(pk(~4))]
  8. Inject: [Ltk(~4), In(pair(~0, ~3))] --[]-> [Sig(~0, ~3, ~4)]
  9. Accept: [Sig(~0, ~3, ~4)] --[Accepted(~0, verify(~3, ~0, pk(~4)))]-> []
-/
#guard_msgs in
open SigInject in
example : ModuloTheory.Holds registry
    (tamarinFormula All m x #i. Accepted(m, x) @ #i ==> x = true()) := by
  certify

-- Its negation, by the trace that `certify` builds over the model with the equation.
open SigInject in
example : ¬ ModuloTheory.Holds registry
    (tamarinFormula All m x #i. Accepted(m, x) @ #i ==> x = true()) := by
  certify

end Tamalean.Test.Search.GroundTables
