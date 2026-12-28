module

public import Tamalean.Engine.Proof.Checker.Substitute
public import Tamalean.Engine.Proof.Checker.KernelTwins

/-!
# `Constraint.mentions`, decided for the kernel

`Constraint.mentions x c` builds the list of the metavariables of `c` and looks `x` up in it.  The
twin `cmentionsK` walks the constraint by the recursors and compares numbers, with no list built;
it is `Constraint.mentions` (`cmentionsK_eq`, and `cmentionsK_eqc` as an equation of the two
constants for `kernel_form … using`).  A substitution asks it of every constraint of a context.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Engine.Refutation.Checker.KernelEq

open Tamalean.Spec.GTermPattern (mentionsK mentionsK_eq)

theorem rec_or (a b : Bool) : Bool.rec (motive := fun _ => Bool) b true a = (a || b) := by
  cases a <;> rfl

section
variable {TSig : GTermSignature}

/-- Some pattern of the list mentions `x`. -/
noncomputable def anyMentionsK (x : TermMetaId) (ps : List (GTermPattern TSig)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => Bool.rec (motive := fun _ => Bool) ih true (mentionsK x p)) ps

theorem anyMentionsK_flatMap (x : TermMetaId) (ps : List (GTermPattern TSig)) :
    anyMentionsK x ps = (ps.flatMap GTerm.metas).contains x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      show Bool.rec (motive := fun _ => Bool) (anyMentionsK x ps) true (mentionsK x p) = _
      rw [rec_or, ih, mentionsK_eq]; simp

theorem anyMentionsK_any (x : TermMetaId) (ps : List (GTermPattern TSig)) :
    anyMentionsK x ps = ps.any (fun p => (GTerm.metas p).contains x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      show Bool.rec (motive := fun _ => Bool) (anyMentionsK x ps) true (mentionsK x p) = _
      rw [rec_or, ih, mentionsK_eq]; simp

noncomputable def condMentionsK (x : TermMetaId) (c : GTermCondition TSig) : Bool :=
  GTermCondition.rec (motive := fun _ => Bool) (fun t => mentionsK x t) (fun t => mentionsK x t) c

theorem condMentionsK_eq (x : TermMetaId) (c : GTermCondition TSig) :
    condMentionsK x c = c.metas.contains x := by
  cases c <;> exact mentionsK_eq x _
end

section
variable {ASig : GProtocolSignature}

noncomputable def amentionsK (x : TermMetaId) (A : GActionPattern ASig) : Bool :=
  GAction.rec (motive := fun _ => Bool) (fun t => mentionsK x t) (fun t => mentionsK x t)
    (fun t => mentionsK x t) (fun _ args => anyMentionsK x args) A

theorem amentionsK_eq (x : TermMetaId) (A : GActionPattern ASig) :
    amentionsK x A = (GAction.metas A).contains x := by
  cases A with
  | ProtoAction a args => exact anyMentionsK_flatMap x args
  | _ => exact mentionsK_eq x _
end

section
variable {Sig : GProtocolSignature}

noncomputable def atomMentionsK (x : TermMetaId) (a : FormulaAtom Sig) : Bool :=
  FormulaAtom.rec (motive := fun _ => Bool) (fun A _ => amentionsK x A) (fun _ _ => false)
    (fun _ _ => false)
    (fun l r => Bool.rec (motive := fun _ => Bool) (mentionsK x r) true (mentionsK x l)) a

theorem atomMentionsK_eq (x : TermMetaId) (a : FormulaAtom Sig) :
    atomMentionsK x a = a.toTrace.termMetas.contains x := by
  cases a with
  | action A i => exact amentionsK_eq x A
  | tLt i j => rfl
  | tEq i j => rfl
  | mEq l r =>
      show Bool.rec (motive := fun _ => Bool) (mentionsK x r) true (mentionsK x l)
        = (GTerm.metas l ++ GTerm.metas r).contains x
      rw [rec_or, mentionsK_eq, mentionsK_eq]; simp

noncomputable def nmentionsK (x : TermMetaId) (φ : NNFFormula Sig) : Bool :=
  NNFFormula.rec (motive := fun _ => Bool) false false (fun _ a => atomMentionsK x a)
    (fun _ _ ihl ihr => Bool.rec (motive := fun _ => Bool) ihr true ihl)
    (fun _ _ ihl ihr => Bool.rec (motive := fun _ => Bool) ihr true ihl)
    (fun _ _ _ ih => ih) (fun _ _ _ ih => ih) (fun _ _ ih => ih) (fun _ _ ih => ih) φ

theorem nmentionsK_eq (x : TermMetaId) (φ : NNFFormula Sig) :
    nmentionsK x φ = φ.termMetas.contains x := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | atom b a => cases b <;> exact atomMentionsK_eq x a
  | and l r ihl ihr =>
      show Bool.rec (motive := fun _ => Bool) (nmentionsK x r) true (nmentionsK x l)
        = (l.toTrace.termMetas ++ r.toTrace.termMetas).contains x
      rw [rec_or, ihl, ihr]; simp [NNFFormula.termMetas]
  | or l r ihl ihr =>
      show Bool.rec (motive := fun _ => Bool) (nmentionsK x r) true (nmentionsK x l)
        = (l.toTrace.termMetas ++ r.toTrace.termMetas).contains x
      rw [rec_or, ihl, ihr]; simp [NNFFormula.termMetas]
  | allM s y b ih => exact ih
  | exM s y b ih => exact ih
  | allT i b ih => exact ih
  | exT i b ih => exact ih

/-- `Constraint.mentions`, by the recursors, with no list of metavariables built. -/
noncomputable def cmentionsK (x : TermMetaId) (c : Constraint Sig) : Bool :=
  Constraint.rec (motive := fun _ => Bool) (fun φ => nmentionsK x φ) (fun c => condMentionsK x c)
    (fun _ n => anyMentionsK x n.inst) (fun _ _ _ _ => false) (fun _ _ _ _ => false)
    (fun p => mentionsK x p) (fun p => mentionsK x p) (fun _ => false) (fun φ => nmentionsK x φ) c

theorem cmentionsK_eq (x : TermMetaId) (c : Constraint Sig) : cmentionsK x c = c.mentions x := by
  cases c with
  | formula φ => exact nmentionsK_eq x φ
  | solved φ => exact nmentionsK_eq x φ
  | termCondition c => exact condMentionsK_eq x c
  | node s n => exact anyMentionsK_any x n.inst
  | edge s k t l => rfl
  | chain s k t l => rfl
  | last s => rfl
  | irreducible p => exact mentionsK_eq x p
  | irreducibleAC p => exact mentionsK_eq x p

/-- `cmentionsK` is `Constraint.mentions`, as an equation of the two constants. -/
theorem cmentionsK_eqc : @cmentionsK = @Constraint.mentions := by
  funext Sig x c
  exact cmentionsK_eq x c
end

end Tamalean.Engine.Refutation.Checker.KernelEq
