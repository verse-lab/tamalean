import Tamalean.Core.Search.OrderMoves

/-!
# The moves that record where a message variable comes from

At a leaf with a `KD` of a message variable that nothing constrains (the solved check's failure
`kdOfVariable`), the search's last tier proposes the moves of `provenanceMoves`: the solution of a
premise of a step that carries the variable, where no edge and no chain ends at the premise, and
the sending of a received message that carries the variable, where the leaf has no sending of it
with its `KU` before the step that receives it.  This file shows that the search accepts each of
them, with progress (`accept_of_provenanceMoves`):

* **a premise's solution** (`solvePremise`) adds, in each case, a new step at the supply's next
  slot, with the edge from it to the premise (`accept_solvePremise`), at a leaf the leaf test leaves
  open, where every premise position of a node is one of the first node at its slot
  (`headPosition_of_leafCloses`);
* **a sending** (`inLog`) adds the observation `K t`, the `KU t` in the state and the order
  before the step, all at the supply's next slot, which the leaf does not have
  (`accept_inLog_of_bounds`), where every rule that concludes `In` is `isend`.

Where the leaf has a `KD` of a message variable that nothing constrains and the moves are done, it
records where the variable comes from as far as the edges, the chains and the sendings go.  That
such a leaf orders a `KU` of the variable before a step that concludes its `KD`, which closes it
(`leafCloses_of_kuBeforeKD`), is the field `NormalFormMoves.kdOfVariable` of
`Completeness.lean`.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open AttackerMoves FormulaMoves

variable {Sig : GProtocolSignature}

/-- **The sending of a received message is accepted, with progress**, where every rule that
concludes `In` is `isend`: the checker adds the sending at the supply's next slot, with the `KU`
of the message in its state, and the context has no constraint at that slot. -/
theorem accept_inLog_of_bounds {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {s : TimeMetaId} (hb : next.Bounds ctx)
    (hin : registry.inOnlyFromSendB = true)
    (hF : Constraint.factInState (.In t) s ∈ readCtx ctx) :
    ∃ m', searchAccept registry refs D next ctx (.inLog t s) = some m' := by
  have hc : checkReductionFromR registry refs D next ctx (.inLog t s) =
      some [next.case [Constraint.observed (.K t) ⟨next.slot⟩,
        Constraint.factInState (.KU t) ⟨next.slot⟩, Constraint.ltIdx ⟨next.slot⟩ s] ctx] := by
    simp only [checkReductionFromR, checkReductionFrom, checkInLogReduction]
    have : ((RegistryEvidence.ofChecks registry).inOnlyFromSend &&
        ctx.expand.contains (.factInState (.In t) s)) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨hin, by simpa [readCtx] using hF⟩
    rw [this]
    rfl
  exact accept_of_progress hc (List.forall_mem_singleton.mpr
    (progresses_of_fresh hb (k := Constraint.factInState (.KU t) ⟨next.slot⟩) (by simp)
      (d := ⟨next.slot⟩) (by simp [Constraint.timeMetas]) (Nat.le_refl _)))

/-- **Every move that records where a message variable comes from is accepted, with progress**, at
a leaf the leaf test leaves open, from a supply that bounds it, where every rule that concludes
`In` is `isend`: the solution of a premise position of a node (`accept_solvePremise`, at the first
node of its slot, `headPosition_of_leafCloses`), and the sending of a message the leaf receives
(`accept_inLog_of_bounds`). -/
theorem accept_of_provenanceMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Reduction Sig} (hb : next.Bounds ctx)
    (hcl : leafCloses registry ctx = false) (hin : registry.inOnlyFromSendB = true)
    (h : r ∈ provenanceMoves registry D ctx) :
    ∃ m, searchAccept registry refs D next ctx r = some m := by
  rcases mem_provenanceMoves h with ⟨s, l, P, hp, rfl⟩ | ⟨t, s, hF, rfl⟩
  · exact accept_solvePremise hb (headPosition_of_leafCloses hcl hp)
  · exact accept_inLog_of_bounds hb hin hF

/-- **Where the search proposes a move that records where a message variable comes from, it has a
move**: it accepts the move (`accept_of_provenanceMoves`), which its last tier proposes after
every other move (`acceptedMoves_ne_nil_of_provenanceMoves`). -/
theorem acceptedMoves_ne_nil_of_provenanceMoves_ne_nil {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hb : next.Bounds ctx)
    (hcl : leafCloses registry ctx = false) (hin : registry.inOnlyFromSendB = true)
    (h : provenanceMoves registry D ctx ≠ []) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil h
  have hr : r ∈ provenanceMoves registry D ctx := hrs ▸ List.mem_cons_self
  obtain ⟨m, hm⟩ := accept_of_provenanceMoves (refs := refs) hb hcl hin hr
  exact acceptedMoves_ne_nil_of_provenanceMoves hr hm

end Tamalean.Core.Refutation.Search
