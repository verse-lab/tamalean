module

import Tamalean.Core.Search.Invariant.Decompositions
public import Tamalean.Core.Search.Invariant.Replacements
public import Tamalean.Core.Proof.Checker.SubstituteSound
public import Tamalean.Core.Proof.Checker.NormalizeSound
public import Tamalean.Core.Search.Invariant.Pieces
public import Tamalean.Core.Proof.Constraints.IrreducibleSound
public import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# A realization of a context the checker reaches realizes the seed

Every case of a reduction in the scope puts pieces in front of the context, or, for the
substitution of a definition and for a rewriting, says what the context says, under the same
valuations and the same provider assignment (`ReductionCase.realizes`): the defining equation is
in the case (`Constraint.substitute_holds`), and a rewriting's two terms have one value
(`Constraint.replaceP_holds`); a replacement keeps the rest of the context and implies what it
drops (`ReplaceFits.realizes`).  So the valuations and the provider assignment under which a trace
realizes a context the checker reaches from a seed realize the seed (`Reached.holds_seed`): a leaf
of the search forgets nothing of the lemma's negation.

This is a relation between a context and its cases, not a property of a context, so it is no
invariant of the framework (`LocalInv`): every piece keeps it for free, since a case built of
pieces contains its context, and only the two rewrites and the replacements have an obligation,
their soundness and what a replacement implies.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A realization of a case of a reduction in the scope realizes its context**, under the same
valuations and provider assignment: pieces in front of the context keep it; the substitution of a
definition keeps the defining equation, or puts it in front, and under a valuation of it every
constraint means what its substitute means; and a rewriting's two terms have one value under every
valuation (`openEq_sound`); a replacement keeps every constraint of the context it does not
drop, and implies those it drops (`ReplaceFits.realizes`). -/
theorem ReductionCase.realizes {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : ReductionCase registry sources next ctx c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.holds registry dt tv iv π) : ∀ d ∈ ctx, d.holds registry dt tv iv π := by
  rcases h with ⟨ps, rfl, -⟩ | h | ⟨X, keep, hC, hf⟩
  · exact fun d hd => hall d (List.mem_append_right _ hd)
  · obtain ⟨n, C⟩ := c
    cases h with
    | @substitute x t X hf =>
        have hself := Constraint.substitute_definition registry.theory x t
        have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
          rcases hf.2 with ⟨hm | hm, rfl⟩ | ⟨-, rfl⟩
          · have := hall _ (List.mem_append_right _ (List.mem_map_of_mem hm))
            rw [hself.1] at this
            exact ((eqTerm_holds_iff registry dt tv iv _ _).mp this).symm
          · have := hall _ (List.mem_append_right _ (List.mem_map_of_mem hm))
            rw [hself.2] at this
            exact (eqTerm_holds_iff registry dt tv iv _ _).mp this
          · exact ((eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ List.mem_cons_self)).symm
        exact fun d hd => (Constraint.substitute_holds registry dt hdef iv d).mp
          (hall _ (List.mem_append_right _ (List.mem_map_of_mem hd)))
    | @normalize p q hf =>
        exact fun d hd => (Constraint.replaceP_holds registry dt
          (fun tv => openEq_sound registry.theory hf.2.1 tv) tv iv d).mp
          (hall _ (List.mem_map_of_mem hd))
  · rw [hC] at hall
    intro d hd
    cases hk : keep d
    · exact hf.realizes hall d hd hk
    · exact hall d (List.mem_append_right _ (List.mem_filter.mpr ⟨hd, hk⟩))

/-- **A realization of a context the checker reaches realizes the seed**, under the same
valuations and provider assignment: every case of a reduction realizes its context
(`ReductionCase.realizes`), where the reductions of an equational theory that put constraints in
front have no case (`NoTheoryCases`), the tables of variants have their laws (`TableLaws`), and
the data's graph sources are action sources. -/
theorem Reached.holds_seed {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hn : NoTheoryCases registry) (ht : TableLaws registry)
    (hD : ∀ g ∈ D.graphSources, g.premise = none) (h : Reached registry D ctx₀ ctx)
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ c ∈ ctx₀, c.holds registry dt tv iv π := by
  revert hall
  induction h with
  | seed => exact id
  | step _ hd hb _ hcs hc ih =>
      exact fun hall => ih
        ((checkReductionFromG_decomposition registry hn ht hD hd hb hcs _ hc).realizes hall)

end Tamalean.Core.Refutation.Search
