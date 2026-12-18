module

public import Tamalean

/-!
# Cancellation at an associative and commutative symbol

A lemma for a leaf the engine has no move for: it splits an equation `comb(x, y) = comb(a, b)`
only when `x` and `y` are fresh names too.  Where `a` and `b` are fresh names, the elements of the
two sides say that `a` is `x` or `y` (`eq_or_eq_of_fresh`).  It holds over every carrier with a
union (`Theories.Multiset.MsetCarrier`), as the carrier of `comb` is.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.UserTheory.Cancellation

open Tamalean.Engine Tamalean.Metatheory

variable {Sig : GProtocolSignature}

/-- A term with one element at `u` is that element. -/
theorem eq_of_bag_eq_singleton {u : Sig.FunSym} {t e : Sig.GTerm} (h : AC.bag u t = [e]) :
    t = e := by
  by_cases hp : Spine.IsApp u t
  · obtain ⟨b, c, rfl⟩ := hp
    simp [AC.bag, Spine.spineOf_exp] at h
  · rw [AC.bag_of_not_app u hp] at h
    simpa using h

theorem bag_fresh (u : Sig.FunSym) {a : Sig.GTerm} (ha : a.IsFresh) : AC.bag u a = [a] := by
  rcases a with e | k | _ | _
  · exact e.elim
  · rfl
  · exact ha.elim
  · exact ha.elim

/-- **Cancellation against two fresh names**: where `u(x, y)` and `u(a, b)` are equal, for normal
forms `x` and `y` and fresh names `a` and `b`, `a` is `x` or `y`. -/
theorem eq_or_eq_of_fresh [Destructors Sig.toGTermSignature] {T : GTheory Sig} {u : Sig.FunSym}
    (h : Theories.Multiset.MsetCarrier T u) {x y a b : Sig.GTerm}
    (hx : T.normTerm x = x) (hy : T.normTerm y = y) (ha : a.IsFresh) (hb : b.IsFresh)
    (heq : T.normTerm (.func u [x, y]) = T.normTerm (.func u [a, b])) : x = a ∨ y = a := by
  have hna : T.normTerm a = a := by
    rcases a with e | k | _ | _
    · exact e.elim
    · exact h.fresh k
    · exact ha.elim
    · exact ha.elim
  have hnb : T.normTerm b = b := by
    rcases b with e | k | _ | _
    · exact e.elim
    · exact h.fresh k
    · exact hb.elim
    · exact hb.elim
  have hp := (heq ▸ h.bag x y).symm.trans (h.bag a b)
  rw [hx, hy, hna, hnb, bag_fresh u ha, bag_fresh u hb] at hp
  obtain ⟨c, cs, hc⟩ : ∃ c cs, AC.bag u x = c :: cs := ⟨_, _, rfl⟩
  obtain ⟨d, ds, hd⟩ : ∃ d ds, AC.bag u y = d :: ds := ⟨_, _, rfl⟩
  rw [hc, hd] at hp
  have hl := hp.length_eq
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at hl
  obtain rfl : cs = [] := List.length_eq_zero_iff.mp (by omega)
  obtain rfl : ds = [] := List.length_eq_zero_iff.mp (by omega)
  rw [eq_of_bag_eq_singleton hc, eq_of_bag_eq_singleton hd]
  have : a ∈ [c, d] := hp.symm.mem_iff.mp (by simp)
  simpa [eq_comm] using this

end Tamalean.Examples.UserTheory.Cancellation
