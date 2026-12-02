module

public import Tamalean.Core.Search.Invariant.Replacements
public import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Normalized.SubstituteShortcutSound
import Tamalean.Core.Proof.Checker.SubstituteSound

/-!
# Every context the checker reaches is in normal form

The checker writes every constraint in normal form: what a case adds (`Supply.case`), what a
substitution changes (`Constraint.substituteNormal`), and the goal's context the search starts
from.  A normal form is its own normal form (`Constraint.toNormal_idem`), so every context the
checker reaches from one in normal form (`Ctx.Normal`: each constraint is its own normal form) is
in normal form (`Reached.normal`).

The proof runs on the invariant framework's account of a case (`Invariant/Pieces.lean`): every
case of a reduction in the scope is pieces in front of its context, a rewrite of the whole
context, or a replacement of some of its constraints, each as the checker writes it
(`ReductionCase`), or a case of a premise source, which puts the source's case in front of the
context (`PremiseImported`, `checkReductionFromG_decompositionP`), and each keeps a context in
normal form (`ReductionCase.normal`, `PremiseImported.normal`), as each keeps the seed's
realization and last positions (`ReductionCase.realizes`, `ReductionCase.last_mem`,
`PremiseImported.mem`).  That a context is in normal form is no
field of the invariant (`Invariant`): a field's obligations are stated on the case as its pieces
and the substitution give it, before the checker writes it in normal form, and that case is not
in normal form.  Over Diffie–Hellman, substituting `exp('g', ~a)` for `?x` in `exp(?x, ~b)` gives
`exp(exp('g', ~a), ~b)`, whose normal form is `exp('g', ~a * ~b)`; and the obligation for the
respelling (`LocalInv.Respells`) cannot bring normal form back, as a respelled constraint may be
the constraint as it is.  So the fact reads the case as the checker writes it.

What the normal form leaves as written is so by definition, and so part of the statement:
* a normal-form condition (`irreducible`, `irreducibleAC`): it says that the term as written is a
  normal form, which a later substitution must be able to falsify;
* the terms of an atom of a formula that mention a variable the formula binds: normalizing them
  could drop the variable from a guard; their largest subterms that mention none are in normal
  form (`GTermPattern.normFree`), and the atom's instances are written in normal form when they
  are added;
* an edge and a chain, which name no term;
* the head of a term whose normal form applies a destructor, puts a symbol at another arity or
  names a metavariable or a name the term does not (`normNodeTerm`), whose arguments are read in
  normal form in turn;
* a constraint whose terms apply symbols at which the carrier normalizes argument-wise only
  (`Constraint.argwiseOnly`), which is written as it is.

Over a carrier whose constructors have no equations (`GTheory.constructorStructural`), the normal
form of a constraint is the constraint, and every context is in normal form
(`Ctx.normal_of_structural`): the statement says nothing there.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- A case that puts constraints in front of a context in normal form is in normal form. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Ctx.Normal.case {T : GTheory Sig}
    {ctx : Ctx Sig} (h : Ctx.Normal T ctx) (next : Supply) (X : Ctx Sig) :
    Ctx.Normal T (next.case T X ctx).2 :=
  (Ctx.normal_map_toNormal T X).append h

/-- **A constraint in normal form with `?x` replaced, as the checker writes it, is in normal
form**: left as it is, written as the substitution gives it over a carrier whose constructors have
no equations or where it keeps its normal form (`Constraint.toNormal_substitute_of_keepsNormal`),
or written in normal form. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.substituteNormal_normal
    {T : GTheory Sig} {c : Constraint Sig}
    (hc : c.toNormal T = c) (x : TermMetaId) (t : Sig.GTermPattern) :
    (c.substituteNormal T x t).toNormal T = c.substituteNormal T x t := by
  unfold Constraint.substituteNormal
  split
  · exact hc
  split
  · exact hc
  · rename_i c' hc'
    split
    · exact Constraint.toNormal_of_structural ‹_› _
    split
    · rename_i hk
      simp only [Constraint.staysNormal, Bool.and_eq_true] at hk
      have ht : Search.normPat T t = t := by
        have h := hk.2
        simp only [openNormal, decide_eq_true_eq] at h
        rw [Search.normPat, h, GTermPattern.decode_encode]
      rw [← Constraint.substitute_of_substitute?_some hc']
      exact Constraint.toNormal_substitute_of_keepsNormal (T.namesKept_sound hk.1.1) ht hc hk.1.2
    · exact Constraint.toNormal_idem T _

/-- **Every case of a reduction in the scope, of a context in normal form, is in normal form**, as
the checker writes it: pieces in front of the context, written in normal form (`Supply.case`); a
substitution, with the definition in front in normal form and each constraint it changes written
in normal form (`Constraint.substituteNormal`); a replacement, which adds what it adds in normal
form and keeps some constraints of the context. -/
theorem ReductionCase.normal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : ReductionCase registry sources next ctx c) (hctx : Ctx.Normal registry.theory ctx) :
    Ctx.Normal registry.theory c.2 := by
  rcases h with ⟨ps, rfl, -⟩ | h | ⟨X, keep, hC, -, hX⟩
  · exact hctx.case next _
  · obtain ⟨n, C⟩ := c
    cases h with
    | substitute _ =>
        refine (Ctx.normal_map_toNormal _ _).append fun d hd => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        exact Constraint.substituteNormal_normal (hctx e he) _ _
  · rw [hC]
    exact Ctx.Normal.append hX (hctx.filter keep)

/-- **Every case of a reduction in the scope, of a context in normal form, is in normal form**: a
case of the framework (`ReductionCase.normal`), or a marking, which writes its condition in normal
form in front of the context. -/
theorem CaseOf.normal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : CaseOf registry sources next ctx r c)
    (hctx : Ctx.Normal registry.theory ctx) : Ctx.Normal registry.theory c.2 := by
  rcases h with h | ⟨-, _, _, _, _, -, -, rfl⟩
  · exact h.normal hctx
  · exact hctx.case next _

/-- **A case of a premise source of a context in normal form is in normal form**: it puts the
source's case in front of the context, written in normal form (`GraphSource.caseAt`). -/
theorem PremiseImported.normal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c) (hctx : Ctx.Normal registry.theory ctx) :
    Ctx.Normal registry.theory c.2 := by
  obtain ⟨g, -, n, t, l, u, cs, leaf, -, -, -, -, -, rfl⟩ := h
  exact hctx.case next _

/-- **Every context the checker reaches from a context in normal form is in normal form**: the
contexts of a plan and of the search (`Reached`), where the tables of variants have their laws
(`TableLaws`), over every carrier: every case of a reduction in the scope is one of the
framework's or a case of a premise source (`checkReductionFromG_decompositionP`), each of which
keeps normal form (`ReductionCase.normal`, `PremiseImported.normal`). -/
theorem Reached.normal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (h₀ : Ctx.Normal registry.theory ctx₀)
    (h : Reached registry D ctx₀ ctx) : Ctx.Normal registry.theory ctx := by
  induction h with
  | seed => exact h₀
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · exact h.normal ih
      · exact h.normal ih

end Tamalean.Core.Refutation.Search
