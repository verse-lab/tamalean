import Mathlib.Tactic.Lemma

inductive Term
  | Fresh : Nat → Term
  | Const : String → Term
  | Hash : Term → Term
  deriving DecidableEq, Repr, Ord, Hashable

def IsFresh : Term → Prop
  | Term.Fresh _ => True
  | _ => False

def IsConst : Term → Prop
  | Term.Const _ => True
  | _ => False

lemma fresh_const_distinct : IsFresh t1 → IsConst t2 → t1 ≠ t2 :=
  by
    unfold IsFresh IsConst
    grind
