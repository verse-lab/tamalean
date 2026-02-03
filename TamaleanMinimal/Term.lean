import Mathlib.Tactic.Lemma

inductive Term
  | Fresh : Nat → Term
  | Const : String → Term
  | Hash : Term → Term
  | SEnc : Term → Term → Term    -- senc(message, key)
  | Pair : Term → Term → Term    -- <x, y>
  deriving DecidableEq

def IsFresh : Term → Prop
  | Term.Fresh _ => True
  | _ => False

def IsConst : Term → Prop
  | Term.Const _ => True
  | _ => False

-- Decidable instances for IsFresh and IsConst
instance : Decidable (IsFresh t) :=
  match t with
  | Term.Fresh _ => isTrue trivial
  | Term.Const _ => isFalse (fun h => h)
  | Term.Hash _ => isFalse (fun h => h)
  | Term.SEnc _ _ => isFalse (fun h => h)
  | Term.Pair _ _ => isFalse (fun h => h)

instance : Decidable (IsConst t) :=
  match t with
  | Term.Const _ => isTrue trivial
  | Term.Fresh _ => isFalse (fun h => h)
  | Term.Hash _ => isFalse (fun h => h)
  | Term.SEnc _ _ => isFalse (fun h => h)
  | Term.Pair _ _ => isFalse (fun h => h)

lemma fresh_const_distinct : IsFresh t1 → IsConst t2 → t1 ≠ t2 :=
  by
    unfold IsFresh IsConst
    grind

-- Fresh terms cannot be compound terms (Pair, SEnc, Hash)
lemma fresh_not_pair : IsFresh t → t ≠ Term.Pair x y :=
  by
    unfold IsFresh
    intro hf heq
    cases t <;> simp_all

lemma fresh_not_senc : IsFresh t → t ≠ Term.SEnc m k :=
  by
    unfold IsFresh
    intro hf heq
    cases t <;> simp_all

lemma fresh_not_hash : IsFresh t → t ≠ Term.Hash x :=
  by
    unfold IsFresh
    intro hf heq
    cases t <;> simp_all
