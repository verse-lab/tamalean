import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold

inductive Term
  | Const : Term
  | Var : String → Term
  -- | Tuple : Term → Term → Term
  -- | Enc : Term → Term → Term
  | Hash : Term → Term
  deriving DecidableEq

inductive IsGroundTerm : Term → Prop where
  | const : IsGroundTerm Term.Const
  -- | tuple {t1 t2} (h1 : IsGroundTerm t1) (h2 : IsGroundTerm t2) :
  --     IsGroundTerm (Term.Tuple t1 t2)
  -- | enc {t1 t2} (h1 : IsGroundTerm t1) (h2 : IsGroundTerm t2) :
  --     IsGroundTerm (Term.Enc t1 t2)
  | hash (t : Term) (h : IsGroundTerm t) : IsGroundTerm (Term.Hash t)

lemma var_is_not_ground (x : String) : ¬ IsGroundTerm (Term.Var x) :=
  by
    intro h
    cases h

abbrev InstFn := String → {t // IsGroundTerm t}

def instantiateTerm (t : Term) (σ : InstFn) : Term :=
  match t with
  | Term.Const => Term.Const
  | Term.Var x => σ x
  -- | Term.Tuple t1 t2 => Term.Tuple (instantiateTerm t1 σ) (instantiateTerm t2 σ)
  -- | Term.Enc t1 t2 => Term.Enc (instantiateTerm t1 σ) (instantiateTerm t2 σ)
  | Term.Hash t1 => Term.Hash (instantiateTerm t1 σ)

@[simp] lemma instantiateTerm_ground (t : Term) (σ : InstFn) : IsGroundTerm (instantiateTerm t σ) :=
  by
    induction t with
    | Const => exact IsGroundTerm.const
    | Var x => exact (σ x).2
    | Hash t1 ih => exact IsGroundTerm.hash _ (ih)
