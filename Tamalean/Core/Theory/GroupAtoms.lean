module

public import Tamalean.Engine.Theory.Groups
public import Tamalean.Core.Theory.GroupsSound

/-!
# The atoms of a term in a group, and how a product's atoms come from its factors

Tamarin splits the attacker's knowledge of a product or an inverse into the knowledge of its
factors (`insertAction`, `Theory/Constraint/Solver/Reduction.hs`): the factors of a known
product are known before it.  This file has what that condition reads of a ground term in a
group at symbols (`SymbolGroup`):

* **its atoms** (`SymbolGroup.atomsT`): its leaves below the group's operation, inverse and unit,
  as the degree counts them (`SymbolGroup.degree`), the ground counterpart of
  `SymbolGroup.atomsP`;
* **whether it is headed by the group** (`SymbolGroup.headedT`): an application of the operation
  to two arguments, or of the inverse to one;
* **the atoms a split reads** (`SymbolGroup.splitAtoms`): of a term headed by the group, its atoms
  whose coefficient in it is not `0`; of any other term, none.  On a normal form of
  Diffie–Hellman's exponents these are all its atoms, those of a product's numerator and
  denominator; the coefficient makes the definition independent of the normal form.

An atom whose coefficient in a term is not `0` is an atom of it (`mem_atomsT_of_coeff`), and a
term not headed by the group has a non-zero coefficient only at itself
(`coeff_ne_zero_cases`).  Under the coefficient law (`SymbolGroup.CoeffLaw`) of a group with an
inverse, whose modulus is `0`, the coefficient of a product's normal form is the sum of its
factors' (`coeff_mul`), and that of an inverse the negation (`coeff_inv`): so an atom the split
reads off a product of normal forms is one it reads off a factor, or a factor itself
(`splitAtoms_mul`, `splitAtoms_inv`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {TSig : GTermSignature}

namespace SymbolGroup

/-- **The atoms of a term in the group**: its leaves below the group's operation, its inverse and
its unit, as the degree counts them (`degree`). -/
def atomsT (G : SymbolGroup TSig) : GTerm TSig → List (GTerm TSig)
  | .func f [a, b] => if f = G.op then G.atomsT a ++ G.atomsT b else [.func f [a, b]]
  | .func f [a] => if G.inv = some f then G.atomsT a else [.func f [a]]
  | .func f [] => if f = G.unit then [] else [.func f []]
  | t => [t]

/-- **The term is headed by the group**: an application of its operation to two arguments, or of
its inverse to one. -/
def headedT (G : SymbolGroup TSig) : GTerm TSig → Bool
  | .func f [_, _] => decide (f = G.op)
  | .func f [_] => decide (G.inv = some f)
  | _ => false

/-- **The atoms a split of the term reads**: for a term headed by the group, its atoms whose
coefficient in it is not `0`; none for any other term. -/
def splitAtoms (G : SymbolGroup TSig) (t : GTerm TSig) : List (GTerm TSig) :=
  if G.headedT t then (G.atomsT t).filter fun u => G.coeff u t != 0 else []

variable {G : SymbolGroup TSig}

/-- **An atom with a non-zero coefficient is an atom of the term.** -/
theorem mem_atomsT_of_coeff {u : GTerm TSig} :
    ∀ x : GTerm TSig, G.coeff u x ≠ 0 → u ∈ G.atomsT x := by
  intro x
  induction x using GTerm.inductionOn with
  | fresh n =>
      intro h
      simp only [coeff, degree] at h
      by_cases hu : GTerm.fresh n = u
      · simp [atomsT, hu]
      · simp [hu] at h
  | const c =>
      intro h
      simp only [coeff, degree] at h
      by_cases hu : GTerm.const c = u
      · simp [atomsT, hu]
      · simp [hu] at h
  | func f args ih =>
      intro h
      match args, ih with
      | [a, b], ih =>
          by_cases hf : f = G.op
          · subst hf
            simp only [coeff, degree, ↓reduceIte] at h
            simp only [atomsT, ↓reduceIte, List.mem_append]
            by_cases ha : G.degree (fun s => decide (s = u)) a = 0
            · exact .inr (ih b (by simp) (by simp only [coeff]; omega))
            · exact .inl (ih a (by simp) ha)
          · simp only [coeff, degree, hf, ↓reduceIte] at h
            by_cases hu : GTerm.func f [a, b] = u
            · simp [atomsT, hf, hu]
            · simp [hu] at h
      | [a], ih =>
          by_cases hi : G.inv = some f
          · simp only [coeff, degree, hi, ↓reduceIte] at h
            simp only [atomsT, hi, ↓reduceIte]
            exact ih a (by simp) (by simp only [coeff]; omega)
          · simp only [coeff, degree, hi, ↓reduceIte] at h
            by_cases hu : GTerm.func f [a] = u
            · simp [atomsT, hi, hu]
            · simp [hu] at h
      | [], _ =>
          by_cases hu' : f = G.unit
          · simp [coeff, degree, hu'] at h
          · simp only [coeff, degree, hu', ↓reduceIte] at h
            by_cases hu : GTerm.func f [] = u
            · simp [atomsT, hu', hu]
            · simp [hu] at h
      | a :: b :: c :: rest, _ =>
          simp only [coeff, degree] at h
          by_cases hu : GTerm.func f (a :: b :: c :: rest) = u
          · simp [atomsT, hu]
          · simp [hu] at h

/-- **A term not headed by the group has a non-zero coefficient only at itself.** -/
theorem coeff_ne_zero_cases {u x : GTerm TSig} (h : G.coeff u x ≠ 0) :
    G.headedT x = true ∨ x = u := by
  match x with
  | .fresh n =>
      simp only [coeff, degree] at h
      by_cases hu : GTerm.fresh n = u
      · exact .inr hu
      · simp [hu] at h
  | .const c =>
      simp only [coeff, degree] at h
      by_cases hu : GTerm.const c = u
      · exact .inr hu
      · simp [hu] at h
  | .func f [a, b] =>
      by_cases hf : f = G.op
      · exact .inl (by simp [headedT, hf])
      · simp only [coeff, degree, hf, ↓reduceIte] at h
        by_cases hu : GTerm.func f [a, b] = u
        · exact .inr hu
        · simp [hu] at h
  | .func f [a] =>
      by_cases hi : G.inv = some f
      · exact .inl (by simp [headedT, hi])
      · simp only [coeff, degree, hi, ↓reduceIte] at h
        by_cases hu : GTerm.func f [a] = u
        · exact .inr hu
        · simp [hu] at h
  | .func f [] =>
      by_cases hu' : f = G.unit
      · simp [coeff, degree, hu'] at h
      · simp only [coeff, degree, hu', ↓reduceIte] at h
        by_cases hu : GTerm.func f [] = u
        · exact .inr hu
        · simp [hu] at h
  | .func f (a :: b :: c :: rest) =>
      simp only [coeff, degree] at h
      by_cases hu : GTerm.func f (a :: b :: c :: rest) = u
      · exact .inr hu
      · simp [hu] at h

/-- What the split reads off a term: its atoms with a non-zero coefficient, where it is headed by
the group. -/
theorem mem_splitAtoms {u t : GTerm TSig} :
    u ∈ G.splitAtoms t ↔ G.headedT t = true ∧ G.coeff u t ≠ 0 := by
  unfold splitAtoms
  by_cases ht : G.headedT t = true
  · simp only [ht, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq, true_and]
    exact ⟨fun h => h.2, fun h => ⟨mem_atomsT_of_coeff t h, h⟩⟩
  · simp [ht]

/-- **A non-zero coefficient is at an atom the split reads, or at the term itself.** -/
theorem coeff_ne_zero_split {u x : GTerm TSig} (h : G.coeff u x ≠ 0) :
    u ∈ G.splitAtoms x ∨ x = u :=
  (coeff_ne_zero_cases h).imp (fun hx => mem_splitAtoms.mpr ⟨hx, h⟩) id

/-- A term not headed by the group gives a split nothing to read. -/
theorem splitAtoms_of_not_headed {t : GTerm TSig} (h : G.headedT t = false) :
    G.splitAtoms t = [] := by
  simp [splitAtoms, h]

/-- The modulus of a group with an inverse is `0`. -/
theorem modulus_of_inv {i : TSig.FunSym} (h : G.inv = some i) : G.modulus = 0 := by
  simp [modulus, h]

variable {nrm : GTerm TSig → GTerm TSig}

/-- **The coefficient of a product's normal form**, in a group with an inverse: the sum of the
factors'. -/
theorem coeff_mul (hlaw : G.CoeffLaw nrm) {i : TSig.FunSym} (hi : G.inv = some i)
    (u a b : GTerm TSig) :
    G.coeff u (nrm (.func G.op [a, b])) = G.coeff u (nrm a) + G.coeff u (nrm b) := by
  have := hlaw.mul u a b
  rw [modulus_of_inv hi, Int.emod_zero, Int.emod_zero] at this
  exact this

/-- **The coefficient of an inverse's normal form**, in a group with an inverse: the negation of
the argument's. -/
theorem coeff_inv (hlaw : G.CoeffLaw nrm) {i : TSig.FunSym} (hi : G.inv = some i)
    (u a : GTerm TSig) : G.coeff u (nrm (.func i [a])) = - G.coeff u (nrm a) := by
  have := hlaw.inv u a
  rw [modulus_of_inv hi, Int.emod_zero, Int.emod_zero] at this
  simpa [invT, hi] using this

/-- **An atom the split reads off a product's normal form** is one it reads off the normal form of
a factor, or the normal form of a factor itself. -/
theorem splitAtoms_mul (hlaw : G.CoeffLaw nrm) {i : TSig.FunSym} (hi : G.inv = some i)
    {u a b : GTerm TSig} (h : u ∈ G.splitAtoms (nrm (.func G.op [a, b]))) :
    (u ∈ G.splitAtoms (nrm a) ∨ nrm a = u) ∨ (u ∈ G.splitAtoms (nrm b) ∨ nrm b = u) := by
  have hc := (mem_splitAtoms.mp h).2
  rw [coeff_mul hlaw hi] at hc
  by_cases ha : G.coeff u (nrm a) = 0
  · exact .inr (coeff_ne_zero_split (by omega))
  · exact .inl (coeff_ne_zero_split ha)

/-- **An atom the split reads off an inverse's normal form** is one it reads off the normal form
of the argument, or that normal form itself. -/
theorem splitAtoms_inv (hlaw : G.CoeffLaw nrm) {i : TSig.FunSym} (hi : G.inv = some i)
    {u a : GTerm TSig} (h : u ∈ G.splitAtoms (nrm (.func i [a]))) :
    u ∈ G.splitAtoms (nrm a) ∨ nrm a = u := by
  have hc := (mem_splitAtoms.mp h).2
  rw [coeff_inv hlaw hi] at hc
  exact coeff_ne_zero_split (by omega)

end SymbolGroup

end Tamalean.Core
