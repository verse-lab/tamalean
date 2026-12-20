module

import Tamalean.Metatheory.Search.Invariant.Decompositions
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
public import Tamalean.Metatheory.Search.Invariant.Replacements
public import Tamalean.Metatheory.Proof.Checker.SubstituteSound
public import Tamalean.Metatheory.Search.Invariant.Pieces
public import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
public import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound

/-!
# A realization of a context the checker reaches realizes the seed

Every case of a reduction in the scope puts pieces in front of the context, or, for the
substitution of a definition, says what the context says, under the same valuations and the same
provider assignment, once the dropped definition's metavariable is given its value
(`ReductionCase.realizes`): the defining equation is in the case
(`Constraint.substituteNormal_holds`), or nothing else reads `?x` and `?x` gets the value of `t`
(`dropDefinition_realizes`).  The renaming of a slot `t` to `s` says what the context says once
`t` is given the time point of `s` (`substituteSlot_realizes`): the equation of the two is in the
case, and then that is no change, or nothing else names `t`.  A replacement keeps the rest of the
context and implies what it drops (`ReplaceFits.realizes`).  The checker writes what it adds in
normal form, which holds where the constraint as given does (`Constraint.holds_toNormal`), over
every carrier.  So the provider assignment under which a trace realizes a context the checker
reaches from a seed realizes the seed, with a term valuation that differs only at the dropped
definitions and a time valuation that differs only at the renamed slots whose equations were
dropped (`Reached.holds_seed`): a leaf of the search forgets nothing of the lemma's negation but
the substituted definitions and the renamed slots, which a solution of the leaf meets once their
metavariables have their values.

All of this holds with the last positions (`Constraint.last`) aside on both sides
(`Reached.holds_seed_withoutLast`), and no reduction reads one to say what it drops.  A realization
of a case that realizes its last positions too realizes its context's, under the same valuations
as the rest (`ReductionCase.realizes`): a case keeps each of them, or, for the renaming of a slot,
renames it, as Tamarin renames its last node with the rest of the system (`substLastAtom`).  The
trace read off a solved leaf realizes the leaf with the last positions aside: only the step case
of an induction has one, and that trace need not end there.

This is a relation between a context and its cases, not a property of a context, so it is no
invariant of the framework (`LocalInv`): every piece keeps it for free, since a case built of
pieces contains its context, and only the substitution and the replacements have an obligation,
their soundness and what a replacement implies.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Substituting a definition makes no constraint a last position, and keeps one. -/
@[simp] theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.isLast_substitute
    (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isLast = c.isLast := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- **A realization of a case of a reduction in the scope realizes its context**, under the same
provider assignment, last positions aside on both sides, and, where the case realizes its own
last positions too, those of the context under the same valuations: pieces in front of the context
keep it; the substitution of a definition keeps the defining equation, or puts it in front, and
under a valuation of it every constraint means what its substitute means; where the case dropped
the equation, `?x` is given the value of `t` (`dropDefinition_realizes`), the one change of the
term valuation, and the last positions, which read no term and which the substitution leaves as
they are, stay; the renaming of a slot `t` to `s` gives `t` the time point of `s`
(`substituteSlot_realizes`), the one change of the time valuation, which is no change where the
case keeps the equation of the two; a replacement keeps every constraint of the context it does
not drop, and implies those it drops, which are equations and sort conditions
(`ReplaceFits.realizes`, `ReplaceFits.dropped`). -/
theorem ReductionCase.realizes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : ReductionCase registry sources next ctx c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.isLast = false → d.holds registry dt tv iv π) :
    ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
      (∀ d ∈ ctx, d.isLast = false → d.holds registry dt tv' iv' π) ∧
      ((∀ d ∈ c.2, d.isLast = true → d.holds registry dt tv iv π) →
        ∀ d ∈ ctx, d.isLast = true → d.holds registry dt tv' iv' π) := by
  rcases h with ⟨ps, hps, -⟩ | h | ⟨X, keep, hC, hf, -⟩
  · rw [hps] at hall ⊢
    exact ⟨tv, iv, fun d hd => hall d (List.mem_append_right _ hd),
      fun hl d hd => hl d (List.mem_append_right _ hd)⟩
  · obtain ⟨n, C⟩ := c
    cases h with
    | @substitute x t X hf =>
        obtain ⟨tv', hall'⟩ := dropDefinition_realizes (Q := fun d => d.isLast = false)
          registry dt hf.1 hall
        have hself := Constraint.substituteNormal_definition registry.theory x t
        have hlast : ∀ d : Constraint Sig,
            (d.substituteNormal registry.theory x t).isLast = d.isLast := fun d => by
          rcases Constraint.substituteNormal_respells registry.theory x t d with he | he
          · rw [he]; exact Constraint.isLast_substitute _ _ _ d
          · rw [he, Constraint.isLast_toNormal]; exact Constraint.isLast_substitute _ _ _ d
        have hdef : registry.theory.normTerm (t.eval tv') = registry.theory.normTerm (tv' x) := by
          rcases hf.2 with ⟨hm | hm, rfl⟩ | ⟨-, rfl⟩
          · have := hall' _ (List.mem_append_right _ (List.mem_map_of_mem hm))
              (by rw [hlast]; rfl)
            rw [hself.1] at this
            exact ((eqTerm_holds_iff registry dt tv' iv _ _).mp this).symm
          · have := hall' _ (List.mem_append_right _ (List.mem_map_of_mem hm))
              (by rw [hlast]; rfl)
            rw [hself.2] at this
            exact (eqTerm_holds_iff registry dt tv' iv _ _).mp this
          · have := hall' _ List.mem_cons_self (by rw [Constraint.isLast_toNormal]; rfl)
            rw [Constraint.holds_toNormal] at this
            exact ((eqTerm_holds_iff registry dt tv' iv _ _).mp this).symm
        refine ⟨tv', iv, fun d hd hl => (Constraint.substituteNormal_holds registry dt hdef iv d).mp
          (hall' _ (List.mem_append_right _ (List.mem_map_of_mem hd)) ((hlast d).trans hl)),
          fun hl d hd hdl => ?_⟩
        -- a last position reads no term, and the substitution leaves it as it is
        cases d with
        | last u =>
            exact hl _ (mem_dropDefinition (List.mem_append_right _ (List.mem_map_of_mem (f :=
              Constraint.substituteNormal registry.theory x t) hd)) (by
                simp [isSubstEquation, Constraint.eqTerm, Constraint.substituteNormal,
                  Constraint.mentions])) rfl
        | _ => cases hdl
    | @renameSlot s t he =>
        -- `t` gets the time point of `s`, which the case's equation, where it stays, says already
        have hQ : ∀ (b : Bool) (d : Constraint Sig),
            (slotMap s t d).isLast = b ↔ d.isLast = b := fun b d => by
          rw [isLast_slotMap]
        have hQe : ∀ (b : Bool), b = false → ∀ e : Constraint Sig,
            isSlotEquation s t e = true → e.isLast = b := by
          rintro b rfl e hee
          simp only [isSlotEquation, Bool.or_eq_true, decide_eq_true_eq] at hee
          rcases hee with rfl | rfl <;> rfl
        refine ⟨tv, fun u => iv (slotTo s t u),
          substituteSlot_realizes registry dt he (hQ false) (hQe false rfl) hall,
          fun hl d hd hdl => ?_⟩
        exact substituteSlot_realizes (Q := fun _ => True) registry dt he (fun _ => Iff.rfl)
          (fun _ _ => trivial) (fun d hd _ => by
            cases hdl' : d.isLast
            · exact hall d hd hdl'
            · exact hl d hd hdl') d hd trivial
  · rw [hC] at hall
    refine ⟨tv, iv, fun d hd hl => ?_, fun hl d hd hdl => ?_⟩
    · cases hk : keep d
      · exact hf.realizes hall d hd hk
      · exact hall d (List.mem_append_right _ (List.mem_filter.mpr ⟨hd, hk⟩)) hl
    · rw [hC] at hl
      cases hk : keep d
      · cases d with
        | last u => rcases hf.dropped _ hd hk with h | h <;> cases h
        | _ => cases hdl
      · exact hl d (List.mem_append_right _ (List.mem_filter.mpr ⟨hd, hk⟩)) hdl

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
    ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
      ∀ d ∈ ctx, d.isLast = false → d.holds registry dt tv' iv' π := by
  rcases h with (h | ⟨c₀, h₀, _, _, _, _, -, -, rfl⟩) | ⟨-, _, _, _, _, -, -, rfl⟩
  · obtain ⟨tv', iv', h', -⟩ := h.realizes hall
    exact ⟨tv', iv', h'⟩
  · obtain ⟨tv', iv', h', -⟩ := h₀.realizes fun d hd => hall d (List.mem_append_right _ hd)
    exact ⟨tv', iv', h'⟩
  · exact ⟨tv, iv, fun d hd => hall d (List.mem_append_right _ hd)⟩

/-- **A realization of a case of a reduction realizes its context**, under the same provider
assignment, the term valuation changed where a substitution dropped a definition, and the time
valuation where the renaming of a slot dropped the equation of the two: a case of the framework,
its last positions with the rest (`ReductionCase.realizes`), or a marking, which puts its condition
in front. -/
theorem CaseOf.realizes_all {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : CaseOf registry sources next ctx r c) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ d ∈ c.2, d.holds registry dt tv iv π) :
    ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
      ∀ d ∈ ctx, d.holds registry dt tv' iv' π := by
  have hrc : ∀ {c : Supply × Ctx Sig}, ReductionCase registry sources next ctx c →
      (∀ d ∈ c.2, d.holds registry dt tv iv π) →
      ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
        ∀ d ∈ ctx, d.holds registry dt tv' iv' π := by
    intro c h hall
    obtain ⟨tv', iv', h₁, h₂⟩ := h.realizes (fun d hd _ => hall d hd)
    refine ⟨tv', iv', fun d hd => ?_⟩
    cases hl : d.isLast
    · exact h₁ d hd hl
    · exact h₂ (fun d hd _ => hall d hd) d hd hl
  rcases h with (h | ⟨c₀, h₀, _, _, _, _, -, -, rfl⟩) | ⟨-, _, _, _, _, -, -, rfl⟩
  · exact hrc h hall
  · exact hrc h₀ fun d hd => hall d (List.mem_append_right _ hd)
  · exact ⟨tv, iv, fun d hd => hall d (List.mem_append_right _ hd)⟩

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A realization of a context the checker reaches, its last positions aside, realizes the
seed but its last positions**, under the same provider assignment, with the term valuation
changed where a substitution dropped a definition and the time valuation where a renaming of a
slot dropped the equation of the two: every case of a reduction realizes its context so
(`ReductionCase.realizes`), and a case of a premise source contains its context
(`PremiseImported.mem`), where the tables of variants have their laws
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
    ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
      ∀ c ∈ ctx₀, c.isLast = false → c.holds registry dt tv' iv' π := by
  induction h generalizing tv iv with
  | seed => exact ⟨tv, iv, hall⟩
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · obtain ⟨tv', iv', h'⟩ := h.realizes hall
        exact ih h'
      · exact ih fun d hd => hall d (h.mem hd)

/-- **A realization of a context the checker reaches realizes the seed**, under the same provider
assignment, the term valuation changed where a substitution dropped a definition, and the time
valuation where a renaming of a slot dropped the equation of the two: every case of a reduction
realizes its context so (`CaseOf.realizes_all`), and a case of a premise source contains its
context (`PremiseImported.mem`). -/
theorem Reached.holds_seed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (h : Reached registry D ctx₀ ctx)
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (hall : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
      ∀ c ∈ ctx₀, c.holds registry dt tv' iv' π := by
  induction h generalizing tv iv with
  | seed => exact ⟨tv, iv, hall⟩
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · obtain ⟨tv', iv', h'⟩ := h.realizes_all hall
        exact ih h'
      · exact ih fun d hd => hall d (h.mem hd)

end Tamalean.Engine.Refutation.Search
