import Tamalean.Core.Proof.Leaves.Attr
import Tamalean.Core.Proof.Leaves.Realize
import Tamalean.Core.Theory.ACNormalizeSpec
import Tamalean.Core.ModuloE.EquationsSound

/-!
# An associative-commutative symbol for `grind`'s AC module (experiment)

`grind` reasons modulo associativity and commutativity about any operation `op : α → α → α`
with instances `Std.Associative op` and `Std.Commutative op` (its AC module).  On terms, an AC
symbol `f` of the theory is no such operation (`GTerm.func f [a, b]` is syntax), but its normal
form is: `opN T f a b := T.normTerm (.func f [a, b])` is associative and commutative on **every**
term as soon as the carrier is sound for AC at `f` (`ACAt T f`), by congruence and the AC
equations.  (A unit law holds only on normal forms, so there is no `Std.LawfulIdentity`.)

The prelude states `ACAt T f` and the two instances when a model's `Leaf.LeafTheory` gives them;
the lemma `opN_eq` (attribute `tamalean_ac`) shows `grind` each realized application at `f` as an
application of `opN T f`, which the AC module then normalizes.
-/

namespace Tamalean.Core.Refutation.Leaf

open Tamalean.Core Tamalean.Core.Normalization

variable {Sig : GProtocolSignature}

/-- `f`'s normal form, as a binary operation on terms. -/
def opN (T : GTheory Sig) (f : Sig.FunSym) (a b : Sig.GTerm) : Sig.GTerm :=
  T.normTerm (.func f [a, b])

/-- The carrier is sound for associativity and commutativity at `f`. -/
def ACAt (T : GTheory Sig) (f : Sig.FunSym) : Prop :=
  ∀ s t : Sig.GTerm, EquationalEq (AC.acSpec₁ f).equations s t → T.normTerm s = T.normTerm t

/-- A carrier sound for equations that contain AC at `f` is sound for AC at `f`. -/
theorem ACAt.of_sound {T : GTheory Sig} {f : Sig.FunSym} {E : Equations Sig.toGTermSignature}
    (hE : (AC.acSpec₁ f).equations ⊆ E)
    (h : ∀ s t : Sig.GTerm, EquationalEq E s t → T.normTerm s = T.normTerm t) : ACAt T f :=
  fun s t hst => h s t (EquationalEq.mono hE hst)

private theorem decl_mem (f : Sig.FunSym) :
    (⟨f⟩ : AC.SpineDecl Sig.toGTermSignature) ∈ (AC.acSpec₁ f).decls := by
  simp [AC.acSpec₁]

theorem opN_comm {T : GTheory Sig} {f : Sig.FunSym} (h : ACAt T f) : Std.Commutative (opN T f) :=
  ⟨fun a b => h _ _ (AC.eq_comm _ (decl_mem f) a b)⟩

theorem opN_assoc {T : GTheory Sig} {f : Sig.FunSym} (h : ACAt T f) :
    Std.Associative (opN T f) := by
  refine ⟨fun a b c => ?_⟩
  have h1 : T.normTerm (.func f [T.normTerm (.func f [a, b]), c]) =
      T.normTerm (.func f [.func f [a, b], c]) :=
    T.normFunc_congr f _ _ (by simp [T.normTerm_idempotent])
  have h2 : T.normTerm (.func f [a, T.normTerm (.func f [b, c])]) =
      T.normTerm (.func f [a, .func f [b, c]]) :=
    T.normFunc_congr f _ _ (by simp [T.normTerm_idempotent])
  show T.normTerm (.func f [T.normTerm (.func f [a, b]), c]) =
    T.normTerm (.func f [a, T.normTerm (.func f [b, c])])
  rw [h1, h2]
  exact h _ _ (AC.eq_assoc _ (decl_mem f) a b c).symm

/-- A realized application at an AC symbol is an application of `opN`. -/
theorem opN_eq {T : GTheory Sig} {f : Sig.FunSym} (_h : ACAt T f) (a b : Sig.GTerm) :
    T.normTerm (.func f [a, b]) = opN T f a b := rfl

grind_pattern [tamalean_ac] opN_eq => ACAt T f, T.normTerm (GTerm.func f [a, b])

end Tamalean.Core.Refutation.Leaf
