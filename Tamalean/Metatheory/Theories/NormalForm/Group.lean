module

public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.DHGroup.Signed

/-!
# An abelian group in a carrier

The three symbols of an abelian group (`GroupSyms`: the sum `add`, the inverse `neg` and the unit
`zero`), and a carrier that computes the group's normal form at them (`GroupNormal`: `gmul`,
`ginv`), where a normal form is the normal form of its own signed bag (`gNF_gflat`).  The closures
at the group's symbols read only these (`GroupSum.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Engine.Theories.DHGroup (gflat gNF gmul ginv)

/-- **The three symbols of an abelian group**: the sum, its inverse and its unit. -/
structure GroupSyms (TSig : GTermSignature) where
  add : TSig.FunSym
  neg : TSig.FunSym
  zero : TSig.FunSym
  arities : [add, neg, zero].map TSig.funArity = [2, 1, 0]
  distinct : [add, neg, zero].Nodup

/-- **A symbol of the group.** -/
def GroupSym {TSig : GTermSignature} (S : GroupSyms TSig) (f : TSig.FunSym) : Prop :=
  f = S.add ∨ f = S.neg ∨ f = S.zero

namespace GroupSyms

variable {TSig : GTermSignature} (S : GroupSyms TSig)

/-- The arities of `add`, `neg` and `zero`. -/
theorem arity : TSig.funArity S.add = 2 ∧ TSig.funArity S.neg = 1 ∧ TSig.funArity S.zero = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The three symbols are distinct. -/
theorem symbols_ne : S.add ≠ S.neg ∧ S.add ≠ S.zero ∧ S.neg ≠ S.zero := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> (have h := S.distinct; rw [e] at h; simp at h)

end GroupSyms

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the group's normal forms** at its symbols. -/
structure GroupNormal (T : GTheory Sig) (S : GroupSyms Sig.toGTermSignature) : Prop where
  normTerm_add : ∀ a b,
    T.normTerm (.func S.add [a, b]) = gmul S.add S.neg S.zero (T.normTerm a) (T.normTerm b)
  normTerm_neg : ∀ a, T.normTerm (.func S.neg [a]) = ginv S.add S.neg S.zero (T.normTerm a)
  normTerm_zero : T.normTerm (.func S.zero []) = .func S.zero []
  /-- `neg` is no symbol the canonical arrangement reorders. -/
  acCanon_neg : ∀ a, T.normTerm a = a → T.acCanon (.func S.neg [a]) = .func S.neg [a]

namespace GroupNormal

variable {T : GTheory Sig} {S : GroupSyms Sig.toGTermSignature} (h : GroupNormal T S)
include h

/-- **A normal form is the normal form of its signed bag** at `(add, neg, zero)`. -/
theorem gNF_gflat {t : Sig.GTerm} (ht : T.normTerm t = t) :
    gNF S.add S.neg S.zero (gflat S.add S.neg S.zero t) = t := by
  have hsub : ∀ u : Sig.GTerm, u.IsSubterm t → T.normTerm u = u :=
    fun _ hu => T.subtermNormal _ _ ht hu
  match t, ht, hsub with
  | .func f args, ht, hsub =>
    by_cases h₁ : f = S.add ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h₁
      match args, hl with
      | [a, b], _ =>
          have ha := hsub a (.func (by simp) (.refl a))
          have hb := hsub b (.func (by simp) (.refl b))
          rw [DHGroup.gflat_mult]
          conv => rhs; rw [← ht, h.normTerm_add, ha, hb]
          rfl
    by_cases h₂ : f = S.neg ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₂
      match args, hl with
      | [a], _ =>
          have ha := hsub a (.func (by simp) (.refl a))
          rw [DHGroup.gflat_inv]
          conv => rhs; rw [← ht, h.normTerm_neg, ha]
          rfl
    by_cases h₃ : f = S.zero ∧ args = []
    · obtain ⟨rfl, rfl⟩ := h₃
      rw [DHGroup.gflat_one]
      rfl
    rw [DHGroup.gflat_atom (DHGroup.isGAtom_func h₁ h₂ h₃)]
    rfl
  | .fresh n, _, _ => rfl
  | .const c, _, _ => rfl
  | .metaVar e, _, _ => exact e.elim

end GroupNormal

end Tamalean.Metatheory.Theories.NormalForm
