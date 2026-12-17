module

public import Tamalean.Metatheory.Search.Invariant.Pieces
import Tamalean.Metatheory.Normalized.FormulaInstSound
import Tamalean.Metatheory.Normalized.TraceFormula
import Tamalean.Metatheory.Proof.Checker.SubstituteSound

/-!
# An opened existential

An existential holds where an instance of its body does (`evalT_exT_of_instance`,
`evalT_exM_of_instance`): the solved leaf's formulas read so (`FormulasHold.lean`), and so does
the record an opening puts next to the instance it adds (`Constraint.solved`), which says the
existential under every valuation that realizes what the opening added (`SolvedBy`):
`solvedBy_openMsg`, `solvedBy_openSlot` and `solvedBy_openAtoms`, one for each way the checker
opens an existential.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

section Existentials

variable {T : GTheory Sig} {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation}

/-- **A conjunction of signed atoms holds where each of its atoms does.** -/
theorem evalT_of_conjSignedAtoms :
    ∀ (body : NNFFormula Sig) (atoms : List (Bool × FormulaAtom Sig)),
      conjSignedAtoms body = some atoms →
      (∀ sa ∈ atoms, (NNFFormula.atom sa.1 sa.2).evalT T dt tv iv) → body.evalT T dt tv iv
  | .atom b a, atoms, h, hall => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      exact hall _ List.mem_cons_self
  | .and l r, atoms, h, hall => by
      simp only [conjSignedAtoms] at h
      cases hl : conjSignedAtoms l with
      | none => simp [hl] at h
      | some ls =>
          cases hr : conjSignedAtoms r with
          | none => simp [hl, hr] at h
          | some rs =>
              simp only [hl, hr, Option.some.injEq] at h
              subst h
              exact ⟨evalT_of_conjSignedAtoms l ls hl fun sa hsa =>
                  hall sa (List.mem_append_left _ hsa),
                evalT_of_conjSignedAtoms r rs hr fun sa hsa =>
                  hall sa (List.mem_append_right _ hsa)⟩
  | .tt, _, h, _ | .ff, _, h, _ | .or _ _, _, h, _ | .allM _ _ _, _, h, _
  | .exM _ _ _, _, h, _ | .allT _ _, _, h, _ | .exT _ _, _, h, _ => by
      simp [conjSignedAtoms] at h

/-- **An atom with its bound slot renamed to `#p`** says the atom with the bound slot at `#p`'s
time point. -/
theorem evalT_atom_of_renameSlot {b : Bool} {a : FormulaAtom Sig} {bound p : TimeMetaId}
    (h : (NNFFormula.atom b (a.renameSlot bound p)).evalT T dt tv iv) :
    (NNFFormula.atom b a).evalT T dt tv (iv.set bound (iv p)) := by
  have e := FormulaAtom.renameSlot_evalT T (dt := dt) (tv := tv) (iv' := iv)
    (ivb := iv.set bound (iv p)) (src := bound) (dst := p) a (by simp [TimeValuation.set])
    (fun s _ hs => by simp [TimeValuation.set, hs])
  cases b <;> simp only [NNFFormula.evalT] at h ⊢ <;> rw [← e] <;> exact h

/-- **An existential of a time point holds where an instance of its body at a slot does**, at a
capture-free renaming: the body at the slot's time point. -/
theorem evalT_exT_of_instance {bound p : TimeMetaId} {body : NNFFormula Sig}
    (hcf : body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j) = true)
    (h : (body.subst (fun y => .metaVar y) (fun j => if j = bound then p else j)).evalT T dt tv
      iv) :
    (NNFFormula.exT bound body).evalT T dt tv iv := by
  rw [NNFFormula.evalT_subst T dt body _ _ tv iv hcf] at h
  refine ⟨iv p, ?_⟩
  have hiv : (fun j => iv (if j = bound then p else j)) = iv.set bound (iv p) := by
    funext j
    by_cases hj : j = bound <;> simp [TimeValuation.set, hj]
  rw [hiv] at h
  simp only [GTermPattern.eval_metaVar] at h
  exact (NNFFormula.evalT_normalizeTv T dt body tv _).mpr h

/-- **An existential of a message holds where an instance of its body at a metavariable does**,
at a capture-free substitution, where the metavariable's value has the existential's sort: the
body at that value. -/
theorem evalT_exM_of_instance {so : VarSort} {x k : TermMetaId} {body : NNFFormula Sig}
    (hcf : body.captureFree (openMsgSubst x k) id = true)
    (hsort : so.ok (T.normTerm (tv k)))
    (h : (body.subst (openMsgSubst x k) id).evalT T dt tv iv) :
    (NNFFormula.exM so x body).evalT T dt tv iv := by
  rw [NNFFormula.evalT_subst T dt body _ _ tv iv hcf] at h
  refine ⟨tv k, hsort, ?_⟩
  refine (NNFFormula.evalT_normalizeTv T dt body _ iv).mpr ?_
  have hfun : (fun y => T.normTerm (TermValuation.set tv x (T.normTerm (tv k)) y)) =
      fun y => T.normTerm ((openMsgSubst x k y).eval tv) := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp [TermValuation.set, openMsgSubst, T.normTerm_idempotent]
    · simp [TermValuation.set, openMsgSubst, hy]
  rw [hfun]
  exact h

/-- **An existential of a message holds where an instance of its body at a term does**, at a
capture-free substitution: the body at the term's value, which a message has, whatever it is. -/
theorem evalT_exM_of_term_instance {x : TermMetaId} {t : Sig.GTermPattern}
    {body : NNFFormula Sig} (hcf : body.captureFree (substAt x t) id = true)
    (h : (body.subst (substAt x t) id).evalT T dt tv iv) :
    (NNFFormula.exM .msg x body).evalT T dt tv iv := by
  rw [NNFFormula.evalT_subst T dt body _ _ tv iv hcf] at h
  refine ⟨t.eval tv, trivial, ?_⟩
  refine (NNFFormula.evalT_normalizeTv T dt body _ iv).mpr ?_
  have hfun : (fun y => T.normTerm (TermValuation.set tv x (T.normTerm (t.eval tv)) y)) =
      fun y => T.normTerm ((substAt x t y).eval tv) := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp [TermValuation.set, substAt, T.normTerm_idempotent]
    · simp [TermValuation.set, substAt, hy]
  rw [hfun]
  exact h

end Existentials

end Tamalean.Metatheory.Refutation.SolvedForm

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Refutation.SolvedForm
  Tamalean.Engine.Refutation.SolvedForm

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The value of an opened metavariable has its sort** where the sort conditions the opening
adds (`sortConditions`) hold. -/
theorem VarSort.ok_of_sortConditions {T : GTheory Sig} {tv : Sig.TermValuation} {s : VarSort}
    {k : TermMetaId}
    (h : ∀ d, Constraint.termCondition d ∈ sortConditions s k → d.evalT T tv) :
    s.ok (T.normTerm (tv k)) := by
  cases s with
  | msg => trivial
  | fresh =>
      have := h (.isFresh (.metaVar k)) (by simp [sortConditions])
      simpa [GTermCondition.evalT, VarSort.ok] using this
  | pub =>
      have := h (.isConst (.metaVar k)) (by simp [sortConditions])
      simpa [GTermCondition.evalT, VarSort.ok] using this

/-- **The opening of an existential of a message says it**: its instance at the new `?k`, with
`?k`'s sort conditions, in `C`. -/
theorem solvedBy_openMsg {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C : Ctx Sig} {s : VarSort}
    {x k : TermMetaId} {body : NNFFormula Sig}
    (hcf : body.captureFree (openMsgSubst x k) id = true)
    (hi : Constraint.formula (body.subst (openMsgSubst x k) id) ∈ C)
    (hs : ∀ d ∈ sortConditions s k, d ∈ C) : SolvedBy registry C (.exM s x body) :=
  fun _ _ _ hf hsort => evalT_exM_of_instance hcf
    (VarSort.ok_of_sortConditions fun d hd => hsort d (hs _ hd))
    (hf _ hi (by rw [NNFFormula.nesting_subst]; simp [NNFFormula.nesting]))

/-- **The opening of an existential of a time point whole says it**: its body with the bound slot
renamed to the new one, in `C`. -/
theorem solvedBy_openSlot {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C : Ctx Sig} {bound p : TimeMetaId}
    {body : NNFFormula Sig}
    (hcf : body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j) = true)
    (hi : Constraint.formula (body.subst (fun y => .metaVar y)
      (fun j => if j = bound then p else j)) ∈ C) :
    SolvedBy registry C (.exT bound body) :=
  fun _ _ _ hf _ => evalT_exT_of_instance hcf
    (hf _ hi (by rw [NNFFormula.nesting_subst]; simp [NNFFormula.nesting]))

/-- **The opening of an existential of a time point over a conjunction of atoms says it**: each
atom with the bound slot renamed to the new one, in `C`. -/
theorem solvedBy_openAtoms {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C : Ctx Sig} {bound p : TimeMetaId}
    {body : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)}
    (hatoms : conjSignedAtoms body = some atoms)
    (hi : ∀ sa ∈ atoms, Constraint.formula (.atom sa.1 (sa.2.renameSlot bound p)) ∈ C) :
    SolvedBy registry C (.exT bound body) :=
  fun _ _ iv hf _ => ⟨iv p, evalT_of_conjSignedAtoms body atoms hatoms fun sa hsa =>
    evalT_atom_of_renameSlot (hf _ (hi sa hsa) (by simp [NNFFormula.nesting]))⟩

end Tamalean.Metatheory.Refutation.Search
