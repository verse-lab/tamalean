import Tamalean.Core
import Tamalean.Examples.Xor.ExposureLaw
import Tamalean.Examples.DH.PossibilityLaw

/-!
# The sources an invariant proves, as graph sources

* **The exposure analysis** on LAK06 (`Examples/Xor`): at the reader's challenge `~r0`, logged as
  `KU` at a slot without a node in a context with the step of `initiatereader` that drew it, the
  graph source gives the extraction from that step's own output in front (a `coerce`, a step of
  `initiatereader` that takes the name, the `fr` that generated it, and the receipt of the
  output), and then its own two cases: the step at the `KU`'s slot a `coerce` or a construction
  of `⊕` (whose application can be `~r0`), each with the witness, a step of `initiatereader`
  before it with the name at the site the rule pins fresh.  A term the context pins as no honest
  name, and a slot with a node, get none.
* **The keyed origin** on `dh.spthy`'s base model (`Examples/DH`): `KU(sign(?0, ?1))` has the
  construction of `sign` at the goal, and for each other step that can log it (a `coerce`, a
  construction of `exp`, `mult` or `inv`) a receipt of an honest output and a construction before
  it.
* The certificates' axioms.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

namespace Tamalean.Test.Sources.InvariantGraphSources

/-! ## The exposure analysis on LAK06 -/

section Xor

open Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- A step of `initiatereader` at `#0`, which draws `~r0` (`?1`), and `KU(?1)` logged at `#1`,
before it. -/
private def ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst initiatereader fun x => .metaVar x),
   Constraint.observed (.KU (mv 1)) ⟨1⟩]

/-- The cases the model's graph sources give at `KU(?1)` logged at `#1`. -/
private def cases? : Option (List (Supply × Ctx S)) :=
  graphActionCases? registry ExposureLaw.graphSources (Supply.ofCtx ctx) ctx ⟨1⟩ (.KU (mv 1))

/-- The rules of the nodes of a case, in order. -/
private def nodeRules (c : Ctx S) : List String :=
  c.filterMap fun d => match d with
    | .node _ n => some n.rule.rule.name
    | _ => none

-- Three cases: the extraction from the name's own output; a `coerce` at the `KU`'s slot, or a
-- construction of `⊕`, each with the witness, the step of `initiatereader` that output the name,
-- and the `fr` its `Fr` premise is exploited to.
#guard (cases?.map fun cs => cs.map fun c => nodeRules (c.2.take (c.2.length - ctx.length))) ==
  some [["coerce", "initiatereader", "fr", "irecv"], ["coerce", "initiatereader", "fr"],
    ["ku_xor", "initiatereader", "fr"]]

-- The step at the `KU`'s slot is at `#1`, the other steps at new slots above the context's.
#guard (cases?.map fun cs => cs.map fun c =>
    (c.2.take (c.2.length - ctx.length)).filterMap fun d => match d with
      | .node s _ => some s.val
      | _ => none) ==
  some [[1, 2, 6, 3], [1, 2, 5], [1, 2, 5]]

-- The `coerce`'s instance is the name.
#guard (cases?.bind fun cs => cs.head?.map fun c => (c.2.filterMap fun d => match d with
    | .node _ n => if n.rule.rule.name == "coerce" then some n.inst else none
    | _ => none)) == some [[mv 1]]

-- A term the context does not pin as an honest name gets no case: the source declines.
#guard (graphActionCases? registry ExposureLaw.graphSources (Supply.ofCtx ctx) ctx ⟨1⟩
  (.KU (mv 0))).isNone

-- At a slot with a node the graph sources read nothing.
#guard (graphActionCases? registry ExposureLaw.graphSources (Supply.ofCtx ctx) ctx ⟨0⟩
  (.KU (mv 1))).isNone

/-- The model registers the analysis as its graph source, with its certificate. -/
example : DefaultGraphSources.sources (registry := registry) = ExposureLaw.graphSources := rfl

example : CertifiedGraphSources registry ExposureLaw.graphSources := inferInstance

end Xor

/-! ## The keyed origin on `dh.spthy`'s base model -/

section DH

open Tamalean.Examples.DH Tamalean.Examples.DH.DH

/-- The rules of the nodes of each case of the signature source, in order. -/
private def keyedRules : List (List String) :=
  (KeyedOrigin.keyedGraphCases baseRegistry SignatureCheck.view true).map fun c =>
    c.filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- For each step that can log `KU(sign(m, k))` at the goal, the receipt of an honest output and the
-- construction of the signature before it; and the construction at the goal.
#guard keyedRules ==
  [["coerce", "irecv"], ["coerce", "ku_sign"],
   ["ku_exp", "irecv"], ["ku_exp", "ku_sign"],
   ["ku_mult", "irecv"], ["ku_mult", "ku_sign"],
   ["ku_inv", "irecv"], ["ku_inv", "ku_sign"],
   ["ku_sign"]]

/-- The model registers its three sources as graph sources, with their certificate. -/
example : DefaultGraphSources.sources (registry := baseRegistry) = PossibilityLaw.graphSources :=
  rfl

example : CertifiedGraphSources baseRegistry PossibilityLaw.graphSources := inferInstance

end DH

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.GraphSource.extendsOn_of_goalCoversOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GraphSource.extendsOn_of_goalCoversOn

/--
info: 'Tamalean.Core.Exposure.graphSource_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Exposure.graphSource_extendsOn

/--
info: 'Tamalean.Core.KeyedOrigin.graphSource_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KeyedOrigin.graphSource_extendsOn

/--
info: 'Tamalean.Theories.DHGroup.PossCover.keyGraphSource_extendsOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.PossCover.keyGraphSource_extendsOn

end Tamalean.Test.Sources.InvariantGraphSources
