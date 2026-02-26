import Mathlib.Tactic.Lemma

  theorem modSubLemma {a b : Int} :
      a % b = (a - b) % b := by
    simp

  theorem prodParityLemma {a b : Int} :
      (a * b) % 2 = (a % 2) * (b % 2) := by
    rw [Int.mul_emod]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    grind


/-!
# Term

Concrete terms for the Tamarin-style protocol model. Includes `Term` (Fresh, Const, Hash, SEnc, Pair),
predicates `IsFresh` / `IsConst`, a `ToString` instance, and freshness lemmas (`fresh_not_compound`,
`fresh_not_const`).
-/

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

/-- A fresh term is not a pair, senc, or hash -/
lemma fresh_not_compound (hfr : IsFresh t) :
    (∀ x y, t ≠ Term.Pair x y) ∧ (∀ m k, t ≠ Term.SEnc m k) ∧ (∀ x, t ≠ Term.Hash x) := by
  unfold IsFresh at hfr
  cases t <;> simp_all

/-- A fresh term is not a constant -/
lemma fresh_not_const (hfr : IsFresh t) : ¬IsConst t := by
  unfold IsFresh IsConst at *
  cases t <;> simp_all
