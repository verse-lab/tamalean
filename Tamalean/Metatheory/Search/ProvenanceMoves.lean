module

import Tamalean.Metatheory.Search.OrderMoves
public import Tamalean.Metatheory.Search.FormulaMoves
import Tamalean.Metatheory.Search.AttackerMoves
public import Tamalean.Metatheory.Search.ReachedSound

/-!
# The moves that record where a message variable comes from

At a leaf with a `KD` of a message variable that nothing constrains (the solved check's failure
`kdOfVariable`), the search's last tier proposes the moves of `provenanceMoves`: the solution of a
premise of a step that carries the variable, where no edge and no chain ends at the premise.  This
file shows that the search accepts each of them, with progress (`accept_of_provenanceMoves`): a
premise's solution (`solvePremise`) adds, in each case, a new step at the supply's next slot, with
the edge from it to the premise (`accept_solvePremise`), at a leaf the leaf test leaves open, where
every premise position of a node is one of the first node at its slot
(`headPosition_of_leafCloses`).  A received message needs no move: the checker adds its sending
step with the step that receives it (`withExploit`).

Where the leaf has a `KD` of a message variable that nothing constrains and the moves are done, it
records where the variable comes from as far as the edges and the chains go, and it has a cycle of
orderings, which the leaf test closes: the walk back from a step that carries the variable to its
`KU` (`VariableWalk.cyclicOrder_of_kdOfVariable`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every move that records where a message variable comes from is accepted, with progress**, at
a leaf the leaf test leaves open, from a supply that bounds it: the solution of a premise position
of a node (`accept_solvePremise`, at the first node of its slot, `headPosition_of_leafCloses`). -/
theorem accept_of_provenanceMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Reduction Sig} (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh)
    (hb : next.Bounds ctx)
    (hcl : leafCloses registry ctx = false) (h : r ∈ provenanceMoves registry D ctx) :
    ∃ m, searchAccept registry D next ctx r = some m := by
  obtain ⟨s, l, P, hp, rfl⟩ := mem_provenanceMoves h
  exact accept_solvePremise hD hb (headPosition_of_leafCloses hcl hp)

/-- **Where the search proposes a move that records where a message variable comes from, it has a
move**: it accepts the move (`accept_of_provenanceMoves`), which its last tier proposes after
every other move (`acceptedMoves_ne_nil_of_provenanceMoves`). -/
theorem acceptedMoves_ne_nil_of_provenanceMoves_ne_nil {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hD : ∀ g ∈ D.graphSources, g.PremiseCasesFresh)
    (hb : next.Bounds ctx)
    (hcl : leafCloses registry ctx = false) (h : provenanceMoves registry D ctx ≠ []) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil h
  have hr : r ∈ provenanceMoves registry D ctx := hrs ▸ List.mem_cons_self
  obtain ⟨m, hm⟩ := accept_of_provenanceMoves hD hb hcl hr
  exact acceptedMoves_ne_nil_of_provenanceMoves hr hm

end Tamalean.Metatheory.Refutation.Search
