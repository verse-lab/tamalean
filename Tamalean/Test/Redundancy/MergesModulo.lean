module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The criteria compare two facts modulo the theory

The merges of the criteria (two loggings of one `KU`, two conclusions of one `KD`) and their
ordering of a deconstruction before a construction compare the terms of the two facts after the
context's definitions modulo the theory (`sameModulo`), as Tamarin compares normal forms modulo
AC.  The search proposes them so (`Search.keyed`, `Search.keyAt`), and the solved check reads a
leaf so.  Over Diffie–Hellman, `KU(?0·?1)` and `KU(?1·?0)` at two slots are one message:

1. the checker merges the two slots, and rejects the merge of two products that differ;
2. the search proposes the merge, and the solved check reads the leaf as pending it, where both
   used to read the two products as two messages: a leaf with no move;
3. with the two slots apart, the merge closes the leaf, in Lean's context;
4. a `KD` of one product that a step concludes is ordered before the `KU` of the other, also
   where the checker would read the recorded facts as a `KD` in a state: the move is then under
   the pattern of the concluded `KD`, which the checker reads against the `KU` modulo the theory;
5. the same merge over xor, of `KU(?0 ⊕ ?1)` and `KU(?1 ⊕ ?0)`.
-/

@[expose] public section

namespace Tamalean.Test.Redundancy.MergesModulo

open Tamalean.Core.Frontend

tamarin_theory Prods

builtins: diffie-hellman, hashing

rule Use:
  [ In(x) ] --[ Got(x) ]-> [ ]

end

tamarin_theory Sums

builtins: xor

rule Use:
  [ In(x) ] --[ Got(x) ]-> [ ]

end

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-! ## Diffie–Hellman -/

section DH

open Prods

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData

def mv (k : Nat) : S.GTermPattern := .metaVar ⟨k⟩
def multP (a b : S.GTermPattern) : S.GTermPattern := .func .mult [a, b]

/-- The model's criteria merge logged `KU` and order deconstruction before construction. -/
example : D.kuUnique = true ∧ D.kdUnique = true ∧ D.kdBeforeKu = true := by decide

/-- `KU(?0·?1)` logged at `#0`, and `KU(?1·?0)` at `#1`. -/
def prodCtx : Ctx S :=
  [Constraint.observed (.KU (multP (mv 0) (mv 1))) ⟨0⟩,
    Constraint.observed (.KU (multP (mv 1) (mv 0))) ⟨1⟩]

/-- **1. The checker merges the two slots**: the products are equal modulo the theory. -/
example : checkReductionR registry D prodCtx (.kuUnique (multP (mv 0) (mv 1)) ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: prodCtx] := by decide +kernel

/-- Two products that differ are not merged. -/
example : checkReductionR registry D
    [Constraint.observed (.KU (multP (mv 0) (mv 1))) ⟨0⟩,
      Constraint.observed (.KU (multP (mv 0) (mv 2))) ⟨1⟩]
    (.kuUnique (multP (mv 0) (mv 1)) ⟨0⟩ ⟨1⟩) = none := by decide +kernel

-- **2. The search proposes the merge** as its first eager move, under the pattern of the older
-- slot…
#guard match Search.eagerMoves registry D prodCtx with
  | .kuUnique t ⟨0⟩ ⟨1⟩ :: _ => decide (t = multP (mv 0) (mv 1))
  | _ => false

-- …and the solved check reads the leaf as pending it…
#guard (SolvedForm.openGoals registry D [] prodCtx {}).any
  (· matches .unmerged (.kuUnique _ ⟨0⟩ ⟨1⟩))

-- …and nothing once the two slots are one.
#guard (Search.mergeMoves registry D (Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: prodCtx)).isEmpty

/-- **3. With the two slots apart, the merge closes the leaf**: on the traces the criteria keep,
the attacker derives the product once. -/
def prodApart : Ctx S := Constraint.neIdx ⟨0⟩ ⟨1⟩ :: prodCtx

theorem prodApart_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt prodApart := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  rstep (.kuUnique (multP (mv 0) (mv 1)) ⟨0⟩ ⟨1⟩)

/--
info: 'Tamalean.Test.Redundancy.MergesModulo.prodApart_not_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prodApart_not_realized

/-- The step at `#0` that receives `?0·?1`, a node of `irecv`, which concludes `KD(?0·?1)`. -/
def ordCtx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.irecv S) fun _ => multP (mv 0) (mv 1)),
    Constraint.observed (.KU (multP (mv 1) (mv 0))) ⟨1⟩]

-- **4. The ordering**: the search orders the `KD` of `?0·?1` before the `KU` of `?1·?0`, under
-- the pattern of the `KU`…
#guard match Search.kdBeforeKuMoves registry D ordCtx with
  | [.kdBeforeKu t ⟨0⟩ ⟨1⟩] => decide (t = multP (mv 1) (mv 0))
  | _ => false

/-- …and the checker adds the order. -/
example : checkReductionR registry D ordCtx (.kdBeforeKu (multP (mv 1) (mv 0)) ⟨0⟩ ⟨1⟩) =
    some [Constraint.ltIdx ⟨0⟩ ⟨1⟩ :: ordCtx] := by decide +kernel

def hP (a : S.GTermPattern) : S.GTermPattern := .func .h [a]

/-- A `coerce` of `t` at `#s`: its premise is `KD(t)`, its action `KU(t)`. -/
def coerceAt (t : S.GTermPattern) (s : TimeMetaId) : Constraint S :=
  .node s (Node.ofSubst (AttackerRules.coerce S) fun _ => t)

/-- At `#0` a `coerce` of `h(?0·?1)` and a step that receives `h(?1·?0)`; at `#1` a `coerce` of
`h(?0·?1)`, which logs its `KU`.  Read as recorded, under the pattern of the `KU`, the checker
finds the `KD` in the state at `#0` and adds the `coerce` alone, which `#1` has. -/
def cornerCtx : Ctx S :=
  [coerceAt (hP (multP (mv 0) (mv 1))) ⟨0⟩,
    .node ⟨0⟩ (Node.ofSubst (AttackerRules.irecv S) fun _ => hP (multP (mv 1) (mv 0))),
    coerceAt (hP (multP (mv 0) (mv 1))) ⟨1⟩,
    Constraint.observed (.KU (hP (multP (mv 0) (mv 1)))) ⟨1⟩]

-- **The ordering there**: the search orders the `KD` concluded at `#0` before the `KU` at `#1`
-- under the pattern of the `KD`, which is the `KU`'s only modulo the theory…
#guard match Search.kdBeforeKuMoves registry D cornerCtx with
  | [.kdBeforeKu t ⟨0⟩ ⟨1⟩] => decide (t = hP (multP (mv 1) (mv 0)))
  | _ => false

#guard (Search.eagerMoves registry D cornerCtx).any (· matches .kdBeforeKu _ ⟨0⟩ ⟨1⟩)

/-- …and the checker adds the order, with the `coerce` of that pattern at `#1`. -/
example : checkReductionR registry D cornerCtx (.kdBeforeKu (hP (multP (mv 1) (mv 0))) ⟨0⟩ ⟨1⟩) =
    some [Constraint.ltIdx ⟨0⟩ ⟨1⟩ :: coerceAt (hP (multP (mv 1) (mv 0))) ⟨1⟩ :: cornerCtx] := by
  decide +kernel

end DH

/-! ## xor -/

section Xor

open Sums

abbrev SX := protocolSig
abbrev criteriaX : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev DX : CriteriaData SX := criteriaX.checkerData

def mx (k : Nat) : SX.GTermPattern := .metaVar ⟨k⟩
def xorP (a b : SX.GTermPattern) : SX.GTermPattern := .func .xor [a, b]

/-- `KU(?0 ⊕ ?1)` logged at `#0`, and `KU(?1 ⊕ ?0)` at `#1`. -/
def sumCtx : Ctx SX :=
  [Constraint.observed (.KU (xorP (mx 0) (mx 1))) ⟨0⟩,
    Constraint.observed (.KU (xorP (mx 1) (mx 0))) ⟨1⟩]

/-- **5. The checker merges the two slots**, and the search proposes the merge. -/
example : checkReductionR registry DX sumCtx (.kuUnique (xorP (mx 0) (mx 1)) ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: sumCtx] := by decide +kernel

#guard match Search.mergeMoves registry DX sumCtx with
  | [.kuUnique t ⟨0⟩ ⟨1⟩] => decide (t = xorP (mx 0) (mx 1))
  | _ => false

end Xor

end Tamalean.Test.Redundancy.MergesModulo
