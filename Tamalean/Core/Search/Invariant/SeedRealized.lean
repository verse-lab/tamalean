module

import Tamalean.Core.Search.Invariant.Decompositions
import Tamalean.Core.Normalized.ConstraintNormalSound
public import Tamalean.Core.Search.Invariant.Replacements
public import Tamalean.Core.Proof.Checker.SubstituteSound
public import Tamalean.Core.Search.Invariant.Pieces
public import Tamalean.Core.Proof.Constraints.IrreducibleSound
public import Tamalean.Core.Proof.Constraints.OpenEqualitySound

/-!
# A realization of a context the checker reaches realizes the seed

Every case of a reduction in the scope puts pieces in front of the context, or, for the
substitution of a definition, says what the context says, under the same valuations and the same
provider assignment, once the dropped definition's metavariable is given its value
(`ReductionCase.realizes`): the defining equation is in the case
(`Constraint.substituteNormal_holds`), or nothing else reads `?x` and `?x` gets the value of `t`
(`dropDefinition_realizes`); a replacement keeps the rest of the context and implies what
it drops (`ReplaceFits.realizes`).  The checker writes what it adds in normal form, which holds
where the constraint as given does (`Constraint.holds_toNormal`), over every carrier.  So the time valuation and the provider assignment under which a trace
realizes a context the checker reaches from a seed realize the seed, with a term valuation that
differs only at the dropped definitions (`Reached.holds_seed`): a leaf of the search forgets nothing
of the lemma's negation but the substituted definitions, which a solution of the leaf meets once
their metavariables have their values.

All of this holds with the last positions (`Constraint.last`) aside on both sides
(`Reached.holds_seed_withoutLast`), and no reduction reads one to say what it drops.  A realization
of a case realizes its context's last positions (`ReductionCase.last_holds`): a case keeps each of
them, or, for the renaming of a slot, renames it next to the equation it keeps, as Tamarin renames
its last node with the rest of the system (`substLastAtom`).  The trace read off a solved leaf
realizes the leaf with the last positions aside: only the step case of an induction has one, and
that trace need not end there.

This is a relation between a context and its cases, not a property of a context, so it is no
invariant of the framework (`LocalInv`): every piece keeps it for free, since a case built of
pieces contains its context, and only the substitution and the replacements have an obligation,
their soundness and what a replacement implies.
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- Substituting a definition makes no constraint a last position, and keeps one. -/
@[simp] theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.isLast_substitute
    (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isLast = c.isLast := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- **A realization of a case of a reduction in the scope realizes its context**, under the same
time valuation and provider assignment, last positions aside on both sides: pieces in front of the
context keep it; the substitution of a definition keeps the defining equation, or puts it in
front, and under a valuation of it every constraint means what its substitute means; where the
case dropped the equation, `?x` is given the value of `t` (`dropDefinition_realizes`), the one
change of the term valuation; a replacement keeps every constraint of the context it does not drop,
and implies those it drops, which are equations and sort conditions (`ReplaceFits.realizes`). -/
theorem ReductionCase.realizes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : ReductionCase registry sources next ctx c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.isLast = false → d.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ d ∈ ctx, d.isLast = false → d.holds registry dt tv' iv π := by
  rcases h with ⟨ps, rfl, -⟩ | h | ⟨X, keep, hC, hf, -⟩
  · exact ⟨tv, fun d hd => hall d (List.mem_append_right _ hd)⟩
  · obtain ⟨n, C⟩ := c
    cases h with
    | @substitute x t X hf =>
        obtain ⟨tv', hall⟩ := dropDefinition_realizes (Q := fun d => d.isLast = false)
          registry dt hf.1 hall
        have hself := Constraint.substituteNormal_definition registry.theory x t
        have hlast : ∀ d : Constraint Sig,
            (d.substituteNormal registry.theory x t).isLast = d.isLast := fun d => by
          rcases Constraint.substituteNormal_respells registry.theory x t d with he | he
          · rw [he]; exact Constraint.isLast_substitute _ _ _ d
          · rw [he, Constraint.isLast_toNormal]; exact Constraint.isLast_substitute _ _ _ d
        have hdef : registry.theory.normTerm (t.eval tv') = registry.theory.normTerm (tv' x) := by
          rcases hf.2 with ⟨hm | hm, rfl⟩ | ⟨-, rfl⟩
          · have := hall _ (List.mem_append_right _ (List.mem_map_of_mem hm))
              (by rw [hlast]; rfl)
            rw [hself.1] at this
            exact ((eqTerm_holds_iff registry dt tv' iv _ _).mp this).symm
          · have := hall _ (List.mem_append_right _ (List.mem_map_of_mem hm))
              (by rw [hlast]; rfl)
            rw [hself.2] at this
            exact (eqTerm_holds_iff registry dt tv' iv _ _).mp this
          · have := hall _ List.mem_cons_self (by rw [Constraint.isLast_toNormal]; rfl)
            rw [Constraint.holds_toNormal] at this
            exact ((eqTerm_holds_iff registry dt tv' iv _ _).mp this).symm
        exact ⟨tv', fun d hd hl => (Constraint.substituteNormal_holds registry dt hdef iv d).mp
          (hall _ (List.mem_append_right _ (List.mem_map_of_mem hd)) ((hlast d).trans hl))⟩
    | @renameSlot s t he =>
        -- the case keeps the equation of `s` and `t`, so they are one time point
        obtain ⟨e, he', hee⟩ := List.any_eq_true.mp he
        have hel : e.isLast = false := by
          simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl <;> rfl
        have hiv : iv s = iv t :=
          iv_eq_of_isSlotEquation registry dt hee (hall e (eq_mem_substituteSlotCtx he' hee) hel)
        exact ⟨tv, fun d hd hl => (holds_renameSlotTagged registry dt hiv d).mp
          (hall _ (mem_substituteSlotCtx.mpr ⟨d, hd, rfl⟩) ((isLast_slotMap s t d).trans hl))⟩
  · rw [hC] at hall
    refine ⟨tv, fun d hd hl => ?_⟩
    cases hk : keep d
    · exact hf.realizes hall d hd hk
    · exact hall d (List.mem_append_right _ (List.mem_filter.mpr ⟨hd, hk⟩)) hl

/-- **A realization of a case of a reduction in the scope realizes its context's last
positions**, under the same valuations and provider assignment: pieces go in front of the context,
the substitution leaves a last position as it is, the renaming of a slot renames it next to the
equation of the two slots, which the case keeps, and a replacement drops only equations and sort
conditions (`ReplaceFits.dropped`). -/
theorem ReductionCase.last_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : ReductionCase registry sources next ctx c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.holds registry dt tv iv π) {u : TimeMetaId}
    (hs : Constraint.last u ∈ ctx) : (Constraint.last u).holds registry dt tv iv π := by
  rcases h with ⟨ps, rfl, -⟩ | h | ⟨X, keep, hC, hf, -⟩
  · exact hall _ (List.mem_append_right _ hs)
  · obtain ⟨n, C⟩ := c
    cases h with
    | @substitute x t X _ =>
        exact hall _ (mem_dropDefinition (List.mem_append_right _ (List.mem_map_of_mem (f :=
          Constraint.substituteNormal registry.theory x t) hs)) (by
            simp [isSubstEquation, Constraint.eqTerm]))
    | @renameSlot s t he =>
        obtain ⟨e, he', hee⟩ := List.any_eq_true.mp he
        have hiv : iv s = iv t :=
          iv_eq_of_isSlotEquation registry dt hee (hall e (eq_mem_substituteSlotCtx he' hee))
        exact (holds_renameSlotTagged registry dt hiv _).mp
          (hall _ (mem_substituteSlotCtx.mpr ⟨_, hs, rfl⟩))
  · rw [hC] at hall
    cases hk : keep (Constraint.last u)
    · rcases hf.dropped _ hs hk with h | h <;> cases h
    · exact hall _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hs, hk⟩))

/-- **A case of a premise source contains its context**: it is the source's case put in front of
it (`GraphSource.caseAt`). -/
theorem PremiseImported.mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c) {d : Constraint Sig} (hd : d ∈ ctx) :
    d ∈ c.2 := by
  obtain ⟨g, -, n, t, l, u, cs, leaf, -, -, -, -, -, rfl⟩ := h
  exact List.mem_append_right _ hd

/-- **A realization of a case of a reduction realizes its context**, its last positions aside: a
case of the framework (`ReductionCase.realizes`), or a marking, which puts its condition in front
of the context. -/
theorem CaseOf.realizes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : CaseOf registry sources next ctx r c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.isLast = false → d.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ d ∈ ctx, d.isLast = false → d.holds registry dt tv' iv π := by
  rcases h with (h | ⟨c₀, h₀, _, _, _, _, -, -, rfl⟩) | ⟨-, _, _, _, _, -, -, rfl⟩
  · exact h.realizes hall
  · exact h₀.realizes fun d hd => hall d (List.mem_append_right _ hd)
  · exact ⟨tv, fun d hd => hall d (List.mem_append_right _ hd)⟩

/-- **A realization of a case of a reduction realizes its context**, under the same time valuation
and provider assignment, the term valuation changed where a substitution dropped a definition: a
case of the framework, its last positions aside (`ReductionCase.realizes`) and they
(`ReductionCase.last_holds`), which read no term, or a marking, which puts its condition in
front. -/
theorem CaseOf.realizes_all {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : CaseOf registry sources next ctx r c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ d ∈ ctx, d.holds registry dt tv' iv π := by
  have hrc : ∀ {c : Supply × Ctx Sig}, ReductionCase registry sources next ctx c →
      (∀ d ∈ c.2, d.holds registry dt tv iv π) →
      ∃ tv' : Sig.TermValuation, ∀ d ∈ ctx, d.holds registry dt tv' iv π := by
    intro c h hall
    obtain ⟨tv', h'⟩ := h.realizes (fun d hd _ => hall d hd)
    refine ⟨tv', fun d hd => ?_⟩
    cases hl : d.isLast
    · exact h' d hd hl
    · cases d with
      | last u => exact h.last_holds hall hd
      | _ => cases hl
  rcases h with (h | ⟨c₀, h₀, _, _, _, _, -, -, rfl⟩) | ⟨-, _, _, _, _, -, -, rfl⟩
  · exact hrc h hall
  · exact hrc h₀ fun d hd => hall d (List.mem_append_right _ hd)
  · exact ⟨tv, fun d hd => hall d (List.mem_append_right _ hd)⟩

/-- **A realization of a context the checker reaches, its last positions aside, realizes the
seed but its last positions**, under the same time valuation and provider assignment, with the
term valuation changed where a substitution dropped a definition: every case of
a reduction realizes its context so (`ReductionCase.realizes`), and a case of a premise source
contains its context (`PremiseImported.mem`), where the tables of variants have their laws
(`TableLaws`), over every carrier: a constraint in normal form holds where the constraint does
(`Constraint.holds_toNormal`).  The trace read off a solved leaf realizes the leaf so: it need not
end at the leaf's last position, which only the step case of an induction has. -/
theorem Reached.holds_seed_withoutLast {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (h : Reached registry D ctx₀ ctx)
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ c ∈ ctx, c.isLast = false → c.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ c ∈ ctx₀, c.isLast = false → c.holds registry dt tv' iv π := by
  induction h generalizing tv with
  | seed => exact ⟨tv, hall⟩
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · obtain ⟨tv', h'⟩ := h.realizes hall
        exact ih h'
      · exact ih fun d hd => hall d (h.mem hd)

/-- **A realization of a context the checker reaches realizes the seed**, under the same time
valuation and provider assignment, the term valuation changed where a substitution dropped a
definition: every case of a reduction realizes its context so (`CaseOf.realizes_all`), and a case
of a premise source contains its context (`PremiseImported.mem`). -/
theorem Reached.holds_seed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (h : Reached registry D ctx₀ ctx)
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ c ∈ ctx₀, c.holds registry dt tv' iv π := by
  induction h generalizing tv with
  | seed => exact ⟨tv, hall⟩
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · obtain ⟨tv', h'⟩ := h.realizes_all hall
        exact ih h'
      · exact ih fun d hd => hall d (h.mem hd)

end Tamalean.Core.Refutation.Search
