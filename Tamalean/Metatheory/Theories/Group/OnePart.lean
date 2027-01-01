module

public import Tamalean.Metatheory.Theories.Group.Merged
public import Tamalean.Engine.Proof.Checker.OnePart

/-!
# A group deconstructs no single atom

The tests of a plain group (`Group.admits`) and of a group whose atoms merge (`admitsM`) admit a
deconstruction at the product only where its key cancels part of the received term and keeps a
part of it with its sign, and one at the inverse only of a term that is no atom.  An atom of the
group has one part, with coefficient `1`: a key that cancels it leaves it no coefficient of its
sign.  So neither test admits a deconstruction of a single atom (`NormalDeduction.OnePartAt`),
which the criteria's pattern `kdOnePart` reads.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Group
open Tamalean.Engine Tamalean.Engine.Theories.Group Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory.Theories.DHGroup

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- An atom of the group is a group atom of its symbols, and is not merged. -/
theorem isGAtom_of_groupAtomT {G : SymbolGroup Sig.toGTermSignature} {op i u : Sig.FunSym}
    (hop : G.op = op) (hi : G.inv = some i) (hu : G.unit = u) :
    ∀ {t : Sig.GTerm}, NormalDeduction.GroupAtomT G t → IsGAtom op i u t ∧ G.keyedAt t = false
  | .fresh n, _ => ⟨isGAtom_fresh n, rfl⟩
  | .const c, _ => ⟨isGAtom_const c, rfl⟩
  | .func f args, ⟨h₁, h₂, h₃, h₄⟩ => by
      refine ⟨isGAtom_func (fun h => h₁ (hop ▸ h.1)) (fun h => h₂ (by rw [hi, h.1]))
        (fun h => h₃ (hu ▸ h.1)), by simpa using h₄⟩

/-- A group atom is an atom of the tests (`isAtom`). -/
theorem isAtom_of_isGAtom {op i u : Sig.FunSym} :
    ∀ {t : Sig.GTerm}, IsGAtom op i u t → isAtom op i u t = true
  | .func f [a, b], h => by
      have : f ≠ op := fun hf => h.1 ⟨a, b, by rw [hf]⟩
      simp [isAtom, this]
  | .func f [a], h => by
      have : f ≠ i := fun hf => h.2.1 a (by rw [hf])
      simp [isAtom, this]
  | .func f [], h => by
      have : f ≠ u := fun hf => h.2.2 (by rw [hf])
      simp [isAtom, this]
  | .func _ (_ :: _ :: _ :: _), _ | .fresh _, _ | .const _, _ => rfl

/-- The count of a group atom in itself. -/
theorem gcoefT_self {op i u : Sig.FunSym} {t : Sig.GTerm} (h : IsGAtom op i u t) :
    gcoefT op i u t t = 1 := by
  simp [gcoefT, gflat_atom h]

/-- **A plain group deconstructs no single atom**: at the product, a key that cancels the atom's
one part leaves it no coefficient of its sign (`admitsKey`); at the inverse, an atom is not
admitted. -/
theorem plainOnePart {T : GTheory Sig} {op i u : Sig.FunSym}
    {G : SymbolGroup Sig.toGTermSignature} (hop : G.op = op) (hi : G.inv = some i)
    (hu : G.unit = u) (hio : i ≠ op) : NormalDeduction.OnePartAt T (deduction op i u) G where
  never g hg t keys _ hat := by
    obtain ⟨hga, -⟩ := isGAtom_of_groupAtomT hop hi hu hat
    rcases hg with rfl | hg
    · rw [hop]
      match keys with
      | [k] =>
          simp only [deduction, admits, ↓reduceIte, beq_self_eq_true, Bool.true_and, admitsKey,
            gatoms, gflat_atom hga, List.append_nil, List.any_cons, List.any_nil, Bool.or_false,
            gcoefT_self hga, Int.one_mul, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          omega
      | [] | _ :: _ :: _ => simp [deduction, admits]
    · rw [hi] at hg
      cases hg
      simp [deduction, admits, hio, isAtom_of_isGAtom hga]

/-- **A merged group deconstructs no single atom**: at the product, the atom's one index is its
own, where a key that cancels it leaves it no coefficient of its sign (`keepsM`); at the inverse,
an atom is not admitted. -/
theorem mergedOnePart {T : GTheory Sig} {op i u C : Sig.FunSym} {n j : Nat}
    {h hi e : Sig.FunSym} (hio : i ≠ op) {G : SymbolGroup Sig.toGTermSignature} (hop : G.op = op)
    (hinv : G.inv = some i) (hu : G.unit = u) (hkeyed : G.keyed = [C]) :
    NormalDeduction.OnePartAt T (deductionM op i u C n j h hi e) G where
  never g hg t keys _ hat := by
    obtain ⟨hga, hkt⟩ := isGAtom_of_groupAtomT hop hinv hu hat
    have hkey : keyOf C n j t = none := by
      cases t with
      | func f args =>
          have hfC : f ≠ C := fun hf => by simp [hf, hkeyed] at hkt
          simp [keyOf, gSplit, hfC]
      | _ => rfl
    have hself : coefM op i u C n j h hi e (.inl t) t = 1 := by
      simp only [coefM, hkey, Option.isNone_none, ↓reduceIte, gcoefT_self hga]
    rcases hg with rfl | hg
    · rw [hop]
      match keys with
      | [k] =>
          simp only [deductionM, admitsM, ↓reduceIte, beq_self_eq_true, Bool.true_and, keepsM,
            noCancelM, suppM, gatoms, gflat_atom hga, List.append_nil, hkey, Option.isNone_none,
            List.filter_cons_of_pos, List.filter_nil, List.map_cons, List.map_nil,
            List.filterMap_cons, Option.map_none, List.filterMap_nil, List.flatMap_nil,
            List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.or_false,
            Bool.and_true, hself, Int.one_mul, Bool.and_eq_false_iff, Bool.not_eq_false',
            decide_eq_true_eq, decide_eq_false_iff_not]
          omega
      | [] | _ :: _ :: _ => simp [deductionM, admitsM]
    · rw [hinv] at hg
      cases hg
      simp [deductionM, admitsM, hio, isAtom_of_isGAtom hga]

end Tamalean.Metatheory.Theories.Group
