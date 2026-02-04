import Mathlib.Tactic.Lemma

inductive Term
  | Fresh : Nat → Term
  | Const : String → Term
  | Hash : Term → Term
  | SEnc : Term → Term → Term    -- senc(message, key)
  | Pair : Term → Term → Term    -- <x, y>
  deriving DecidableEq, Repr, Ord, Hashable

def IsFresh : Term → Prop
  | Term.Fresh _ => True
  | _ => False

def IsConst : Term → Prop
  | Term.Const _ => True
  | _ => False

instance : DecidablePred IsFresh := fun t =>
  match t with
  | Term.Fresh _ => isTrue trivial
  | Term.Const _ => isFalse id
  | Term.Hash _ => isFalse id
  | Term.SEnc _ _ => isFalse id
  | Term.Pair _ _ => isFalse id

instance : DecidablePred IsConst := fun t =>
  match t with
  | Term.Const _ => isTrue trivial
  | Term.Fresh _ => isFalse id
  | Term.Hash _ => isFalse id
  | Term.SEnc _ _ => isFalse id
  | Term.Pair _ _ => isFalse id

def Term.toString : Term → String
  | Term.Fresh n => s!"~{n}"
  | Term.Const s => s!"${s}"
  | Term.Hash t => s!"h({t.toString})"
  | Term.SEnc m k => s!"senc({m.toString}, {k.toString})"
  | Term.Pair x y => s!"<{x.toString}, {y.toString}>"

instance : ToString Term := ⟨Term.toString⟩

lemma fresh_const_distinct : IsFresh t1 → IsConst t2 → t1 ≠ t2 :=
  by
    unfold IsFresh IsConst
    grind
