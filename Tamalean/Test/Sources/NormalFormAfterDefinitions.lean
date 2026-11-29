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
# The table's `exp` entry at a named product

The entry of a source table for `KU(exp(?0, ?1))` asks the using context for the condition that
the application is irreducible, `irreducible exp(?0, ?1)` (`Search.tableGoals`), Tamarin's goal
in normal form.  Before the search chases such a `KU`, it splits the term on the variants of
`exp` (`Search.kuSplit?`), and the case that keeps the application writes the condition.  For
`KU('g'^(~a*~b))` it writes `irreducible exp('g', ?x)` with the definition `~a*~b = ?x`: the
product is no normal form under every value of its factors (only one order of two names is), so
the split names it by a metavariable (`variantSubst`), and the substitution of the definition
leaves the condition as it is (`Constraint.substitute`).

The graph source finds that condition after the context's definitions
(`Constraint.foundAfterDefs`, `GraphSource.goalAt`): the context's `irreducible exp('g', ?x)` is
an instance of the goal's pattern at `?0 ↦ 'g'`, `?1 ↦ ?x`, and `?x` has the value of the use's
`~a*~b`.  So the entry applies at the named product, as Tamarin's source of `KU(x^y)` applies to
`KU('g'^(~a*~b))`, and its cases replace the rules' chase.  Here, on a model with one registered
key and one shared key, by the kernel:

* the entry applies to `KU('g'^(?0*?1))` where the context names the product, also where the
  definition writes the factors the other way round (one value modulo the theory), where the
  context has the condition as written, and where it has none but the two factors are fresh
  names, which makes the term a normal form by their sorts (`normalBySorts`);
* it does not apply where the definition is of another product, nor where the context has no
  condition and a factor may be anything;
* nor where the context has the condition on a metavariable defined as the whole term: that
  condition says nothing (the instance of a metavariable under normal-form values is a normal form
  whatever the value), and the context holds where the goal's condition does not, for a product
  that cancels.  The test compares the patterns at each metavariable of the goal's condition, not
  the two conditions after the definitions, so it does not find the condition there.
* `solveAction` there takes the entry's cases, where the rules give more;
* the axioms of the soundness theorems.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

namespace Tamalean.Test.Sources.NormalFormAfterDefinitions

tamarin_theory NamedProduct
builtins: diffie-hellman
rule Gen: [Fr(~x)] --[Reg(~x)]-> [!Pk('g'^~x), Out('g'^~x)]
rule Share: [!Pk(X), Fr(~y)] --[Shared(X^~y)]-> [Out('g'^~y)]
end

namespace NamedProduct

/-- A term pattern of the model. -/
abbrev Pat := protocolSig.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def g : Pat := .const "g"
def expP (b e : Pat) : Pat := .func .exp [b, e]
def multP (a b : Pat) : Pat := .func .mult [a, b]
def invP (a : Pat) : Pat := .func .inv [a]

/-- `?k` is a fresh name. -/
def isFresh (k : Nat) : Constraint protocolSig := .termCondition (.isFresh (mv k))

/-- The goal at the use: the attacker's knowledge of `'g'^(?0*?1)`. -/
def ku : Pat := expP g (multP (mv 0) (mv 1))

/-- The model's table, as the graph sources the frontend registers. -/
def sources : List (GraphSource protocolSig) := SourceEntry.graphSources registry_sourceTable

/-- The table: the entry of `KU(exp(?0, ?1))`, with five cases, and that of a fresh name. -/
example : registry_sourceTable.map (·.cases.length) = [5, 1] := by decide +kernel

/-- The cases of the table at `KU('g'^(?0*?1)) @ #0` in the context `ctx`. -/
def casesIn (ctx : Ctx protocolSig) : Option (List (Supply × Ctx protocolSig)) :=
  graphActionCases? registry sources (Supply.ofCtx ctx) ctx ⟨0⟩ (.KU ku)

/-! ## Where the entry applies -/

/-- **The product named**, as the split on the variants of `exp` and the substitution of the
definition leave it: `irreducible exp('g', ?2)` with `?0*?1 = ?2`. -/
def named : Ctx protocolSig :=
  [.observed (.KU ku) ⟨0⟩, .irreducible (expP g (mv 2)),
    Constraint.eqTerm (multP (mv 0) (mv 1)) (mv 2), isFresh 0, isFresh 1]

/-- The definition with the factors the other way round: one value modulo the theory. -/
def swapped : Ctx protocolSig :=
  [.observed (.KU ku) ⟨0⟩, .irreducible (expP g (mv 2)),
    Constraint.eqTerm (multP (mv 1) (mv 0)) (mv 2), isFresh 0, isFresh 1]

/-- The condition as written, where the entry applied before. -/
def asWritten : Ctx protocolSig :=
  [.observed (.KU ku) ⟨0⟩, .irreducible ku, isFresh 0, isFresh 1]

/-- **No condition, but two fresh factors**: `'g'` is no exponentiation and not `DH-neutral`, and
the product of two fresh names is never `one`, so `'g'^(?0*?1)` is a normal form by the sorts of
its factors (`normalBySorts`), as Tamarin's term is, and needs no split on its variants. -/
def bare : Ctx protocolSig := [.observed (.KU ku) ⟨0⟩, isFresh 0, isFresh 1]

/-- **The entry applies** in the four, with its five cases. -/
example : ((casesIn named).map (·.length), (casesIn swapped).map (·.length),
    (casesIn asWritten).map (·.length), (casesIn bare).map (·.length)) =
    (some 5, some 5, some 5, some 5) := by decide +kernel

/-- The condition is found after the definitions in the first two, as written in the third. -/
example : ((Constraint.irreducible (expP (mv 0) (mv 1))).foundAfterDefs registry.theory named
      fun m => [g, multP (mv 0) (mv 1)].getD m.val (.metaVar m),
    (Constraint.irreducible (expP (mv 0) (mv 1))).foundAfterDefs registry.theory swapped
      fun m => [g, multP (mv 0) (mv 1)].getD m.val (.metaVar m)) = (true, true) := by
  decide +kernel

/-! ## Where it does not -/

/-- The definition is of another product, `?0*?3`, and `?1` may be anything. -/
def otherProduct : Ctx protocolSig :=
  [.observed (.KU ku) ⟨0⟩, .irreducible (expP g (mv 2)),
    Constraint.eqTerm (multP (mv 0) (mv 3)) (mv 2), isFresh 0, isFresh 3]

/-- No condition, and a factor that may be anything, `?1 = ?0⁻¹` among the rest: the search
splits the term on its variants first. -/
def unsorted : Ctx protocolSig := [.observed (.KU ku) ⟨0⟩, isFresh 0]

/-- **The condition on a metavariable defined as the whole term**: `irreducible ?2` with
`?2 = 'g'^(?0*?1)`.  After the definitions the two conditions are one pattern, but the context's
says nothing. -/
def onMetavariable : Ctx protocolSig :=
  [.observed (.KU ku) ⟨0⟩, .irreducible (mv 2), Constraint.eqTerm (mv 2) ku]

/-- **The entry declines** in the three; the rules solve the goal there. -/
example :
    (casesIn otherProduct, casesIn unsorted, casesIn onMetavariable) = (none, none, none) := by
  decide +kernel

/-- `?0 ↦ ~0`, `?1 ↦ ~0⁻¹`, `?2 ↦ 'g'`: a product that cancels. -/
def cancelling : protocolSig.TermValuation := fun m =>
  match m.val with
  | 0 => .fresh 0
  | 1 => .func .inv [.fresh 0]
  | _ => .const "g"

/-- **Why it must decline there**: under `cancelling` the context's condition and definition hold,
`'g'^(~0*~0⁻¹)` being `'g'`, but the goal's condition at the use does not: `'g'^one` is no normal
form, and no case of the entry, an application of `exp`, has that value.  (The action holds on a
trace where the attacker knows `'g'`.) -/
example :
    ((Constraint.irreducible (mv 2)).holdsB registry [] cancelling (fun _ => 0) fun _ _ => none,
     (Constraint.eqTerm (mv 2) ku).holdsB registry [] cancelling (fun _ => 0) fun _ _ => none,
     (Constraint.irreducible ku).holdsB registry [] cancelling (fun _ => 0) fun _ _ => none) =
      (true, true, false) := by
  decide +kernel

/-! ## The search's step there -/

/-- The criteria's data with the table. -/
def D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources sources

/-- **`solveAction` at the named product takes the entry's five cases**; without the table the
rules give six: the `coerce` of a `KD`, whose chain the search would then follow back to a sending
step, the public and the fresh name, and the constructions at `exp`, `mult` and `inv`. -/
example : ((checkReductionFromG registry D (Supply.ofCtx named) named
      (.solveAction ⟨0⟩ (.KU ku))).map (·.length),
    (checkReductionFromG registry
      ((HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources [])
      (Supply.ofCtx named) named (.solveAction ⟨0⟩ (.KU ku))).map (·.length)) =
    (some 5, some 6) := by
  decide +kernel

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.Constraint.foundAfterDefs_holds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Constraint.foundAfterDefs_holds

/--
info: 'Tamalean.Core.Refutation.Checker.SourceEntry.graphExtendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SourceEntry.graphExtendsOn

end NamedProduct

end Tamalean.Test.Sources.NormalFormAfterDefinitions
