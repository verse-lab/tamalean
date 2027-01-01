module

public import Tamalean.Metatheory.Search.Invariant.Replacements
public import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound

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
realization, last positions included (`ReductionCase.realizes`, `PremiseImported.mem`).  That a context is in normal form is no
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

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A case that puts constraints in front of a context in normal form is in normal form. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Ctx.Normal.case {T : GTheory Sig}
    {ctx : Ctx Sig} (h : Ctx.Normal T ctx) (next : Supply) (X : Ctx Sig) :
    Ctx.Normal T (next.case T X ctx).2 :=
  (Ctx.normal_map_toNormal T X).append h

/-- **A constraint in normal form with `?x` replaced, as the checker writes it, is in normal
form**: left as it is, written as the substitution gives it over a carrier whose constructors have
no equations, or written in normal form. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.substituteNormal_normal
    {T : GTheory Sig} {c : Constraint Sig}
    (hc : c.toNormal T = c) (x : TermMetaId) (t : Sig.GTermPattern) :
    (c.substituteNormal T x t).toNormal T = c.substituteNormal T x t := by
  unfold Constraint.substituteNormal
  split
  · exact hc
  split
  · exact hc
  · split
    · exact Constraint.toNormal_of_structural ‹_› _
    · exact Constraint.toNormal_idem T _

/-! ### A slot renamed

The renaming of a slot changes slots only: a formula's terms are as they were
(`GTermPattern.subst_metaVar_self`), and so is a node's instance.  So it keeps a constraint in normal
form (`Constraint.toNormal_slotMap`). -/

theorem shadowT_metaVar (x : TermMetaId) :
    shadowT (fun y => (.metaVar y : Sig.GTermPattern)) x = fun y => .metaVar y := by
  funext y
  unfold shadowT
  split <;> simp_all

theorem _root_.Tamalean.Engine.FormulaAtom.toNormal_subst_metaVar (T : GTheory Sig)
    (bs : List TermMetaId) (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig) :
    (a.subst (fun y => .metaVar y) ρ).toNormal T bs =
      (a.toNormal T bs).subst (fun y => .metaVar y) ρ := by
  cases a <;> simp [FormulaAtom.subst, FormulaAtom.toNormal, GActionPattern.subst_metaVar_id,
    GTermPattern.subst_metaVar_self]

/-- **The normal form of a formula with its slots renamed is the normal form renamed.** -/
theorem _root_.Tamalean.Engine.NNFFormula.toNormal_subst_metaVar (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bs : List TermMetaId) (ρ : TimeMetaId → TimeMetaId),
      (φ.subst (fun y => .metaVar y) ρ).toNormal T bs =
        (φ.toNormal T bs).subst (fun y => .metaVar y) ρ
  | .tt, _, _ | .ff, _, _ => rfl
  | .atom b a, bs, ρ => by
      simp only [NNFFormula.subst, NNFFormula.toNormal, FormulaAtom.toNormal_subst_metaVar]
  | .and l r, bs, ρ | .or l r, bs, ρ => by
      simp only [NNFFormula.subst, NNFFormula.toNormal, Engine.NNFFormula.toNormal_subst_metaVar T l,
        Engine.NNFFormula.toNormal_subst_metaVar T r]
  | .allM k x f, bs, ρ | .exM k x f, bs, ρ => by
      simp only [NNFFormula.subst, NNFFormula.toNormal, shadowT_metaVar,
        Engine.NNFFormula.toNormal_subst_metaVar T f]
  | .allT i f, bs, ρ | .exT i f, bs, ρ => by
      simp only [NNFFormula.subst, NNFFormula.toNormal, Engine.NNFFormula.toNormal_subst_metaVar T f]

/-- **A formula with its slots renamed applies the symbols it applied.** -/
theorem _root_.Tamalean.Engine.NNFFormula.argwiseOnly_subst_metaVar (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (ρ : TimeMetaId → TimeMetaId),
      (φ.subst (fun y => .metaVar y) ρ).argwiseOnly T = φ.argwiseOnly T
  | .tt, _ | .ff, _ => rfl
  | .atom b a, ρ => by
      cases a <;> simp [NNFFormula.subst, FormulaAtom.subst, NNFFormula.argwiseOnly,
        GActionPattern.subst_metaVar_id, GTermPattern.subst_metaVar_self]
  | .and l r, ρ | .or l r, ρ => by
      simp only [NNFFormula.subst, NNFFormula.argwiseOnly,
        Engine.NNFFormula.argwiseOnly_subst_metaVar T l, Engine.NNFFormula.argwiseOnly_subst_metaVar T r]
  | .allM k x f, ρ | .exM k x f, ρ => by
      simp only [NNFFormula.subst, NNFFormula.argwiseOnly, shadowT_metaVar,
        Engine.NNFFormula.argwiseOnly_subst_metaVar T f]
  | .allT i f, ρ | .exT i f, ρ => by
      simp only [NNFFormula.subst, NNFFormula.argwiseOnly, Engine.NNFFormula.argwiseOnly_subst_metaVar T f]

/-- **The renaming of a slot keeps a constraint in normal form**: it changes no term. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.toNormal_slotMap {T : GTheory Sig}
    {s t : TimeMetaId} {d : Constraint Sig} (h : d.toNormal T = d) :
    (slotMap s t d).toNormal T = slotMap s t d := by
  cases d with
  | formula φ =>
      rcases slotMap_formula_cases s t φ with h' | ⟨-, h'⟩ <;> rw [h']
      · exact h
      · have key : ∀ ψ : NNFFormula Sig, (Constraint.formula ψ).toNormal T =
            if T.constructorStructural || ψ.argwiseOnly T then .formula ψ
            else .formula (ψ.toNormal T []) := fun _ => rfl
        rw [key] at h ⊢
        rw [NNFFormula.argwiseOnly_subst_metaVar]
        cases hc : (T.constructorStructural || φ.argwiseOnly T)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Constraint.formula.injEq] at h ⊢
          rw [NNFFormula.toNormal_subst_metaVar, h]
        · rfl
  | node u n =>
      rw [slotMap_node]
      have key : ∀ v, (Constraint.node v n).toNormal T =
          if T.constructorStructural || evalNormalList T n.inst then .node v n
          else .node v (n.toNormal T) := fun _ => rfl
      rw [key] at h ⊢
      cases hc : (T.constructorStructural || evalNormalList T n.inst)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Constraint.node.injEq, true_and] at h ⊢
        exact h
      · rfl
  | termCondition c => rw [slotMap_termCondition]; exact h
  | irreducible p => rw [slotMap_irreducible]; exact h
  | irreducibleAC p => rw [slotMap_irreducibleAC]; exact h
  | last u => rw [slotMap_last]; unfold Constraint.toNormal; split <;> rfl
  | solved φ =>
      rw [slotMap_solved]
      unfold renameSlotFormula
      split
      · have key : ∀ ψ : NNFFormula Sig, (Constraint.solved ψ).toNormal T =
            if T.constructorStructural || ψ.argwiseOnly T then .solved ψ
            else .solved (ψ.toNormal T []) := fun _ => rfl
        rw [key] at h ⊢
        rw [NNFFormula.argwiseOnly_subst_metaVar]
        cases hc : (T.constructorStructural || φ.argwiseOnly T)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Constraint.solved.injEq] at h ⊢
          rw [NNFFormula.toNormal_subst_metaVar, h]
        · rfl
      · exact h
  | edge u k v l => rw [slotMap_edge]; unfold Constraint.toNormal; split <;> rfl
  | chain u k v l => rw [slotMap_chain]; unfold Constraint.toNormal; split <;> rfl

/-- **What a dropped definition leaves of a context in normal form is in normal form.** -/
theorem Ctx.Normal.drop {T : GTheory Sig} {C : Ctx Sig} (h : Ctx.Normal T C) (x : TermMetaId)
    (t : Sig.GTermPattern) : Ctx.Normal T (dropDefinition x t C) :=
  fun c hc => h c (mem_of_mem_dropDefinition hc)

/-- **Every case of a reduction in the scope, of a context in normal form, is in normal form**, as
the checker writes it: pieces in front of the context, written in normal form (`Supply.case`); a
substitution, with the definition in front in normal form and each constraint it changes written
in normal form (`Constraint.substituteNormal`), less the definition where it goes; a replacement, which adds what it adds in normal
form and keeps some constraints of the context. -/
theorem ReductionCase.normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : ReductionCase registry sources next ctx c) (hctx : Ctx.Normal registry.theory ctx) :
    Ctx.Normal registry.theory c.2 := by
  rcases h with ⟨ps, hps, -⟩ | h | ⟨X, keep, hC, -, hX⟩
  · rw [hps]
    exact hctx.case next _
  · obtain ⟨n, C⟩ := c
    cases h with
    | substitute _ =>
        refine Ctx.Normal.drop ((Ctx.normal_map_toNormal _ _).append fun d hd => ?_) _ _
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        exact Constraint.substituteNormal_normal (hctx e he) _ _
    | renameSlot _ =>
        intro d hd
        obtain ⟨e, he, rfl⟩ :=
          List.mem_map.mp (mem_substituteSlotCtx_iff.mp (mem_of_mem_dropSlotEquation hd))
        exact Constraint.toNormal_slotMap (hctx e he)
  · rw [hC]
    exact Ctx.Normal.append hX (hctx.filter keep)

/-- **Every case of a reduction in the scope, of a context in normal form, is in normal form**: a
case of the framework (`ReductionCase.normal`), or a marking, which writes its condition in normal
form in front of the context. -/
theorem CaseOf.normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : CaseOf registry sources next ctx r c)
    (hctx : Ctx.Normal registry.theory ctx) : Ctx.Normal registry.theory c.2 := by
  rcases h with (h | ⟨c₀, h₀, _, _, _, _, -, -, rfl⟩) | ⟨-, _, _, _, _, -, -, rfl⟩
  · exact h.normal hctx
  · exact (h₀.normal hctx).case c₀.1 _
  · exact hctx.case next _

/-- **A case of a premise source of a context in normal form is in normal form**: it puts the
source's case in front of the context, written in normal form (`GraphSource.caseAt`). -/
theorem PremiseImported.normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c) (hctx : Ctx.Normal registry.theory ctx) :
    Ctx.Normal registry.theory c.2 := by
  obtain ⟨g, -, n, t, l, u, cs, leaf, -, -, -, -, -, rfl⟩ := h
  exact hctx.case next _

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every context the checker reaches from a context in normal form is in normal form**: the
contexts of a plan and of the search (`Reached`), where the tables of variants have their laws
(`TableLaws`), over every carrier: every case of a reduction in the scope is one of the
framework's or a case of a premise source (`checkReductionFromG_decompositionP`), each of which
keeps normal form (`ReductionCase.normal`, `PremiseImported.normal`). -/
theorem Reached.normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (h₀ : Ctx.Normal registry.theory ctx₀)
    (h : Reached registry D ctx₀ ctx) : Ctx.Normal registry.theory ctx := by
  induction h with
  | seed => exact h₀
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · exact h.normal ih
      · exact h.normal ih

end Tamalean.Engine.Refutation.Search
