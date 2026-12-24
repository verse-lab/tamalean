module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
public import Tamalean.Metatheory.Theories.Group.Slice

/-!
# A table's group entry: the group's laws at its three symbols

An entry `op ↦ .group i u none`, with `i ↦ .inverse op u` and `u ↦ .kept`, normalizes as the
abelian group at `op`, `i` and `u`, whatever else the table holds: its steps are the group's product
and inverse on the normalized arguments, and read no other entry.  So the carrier of a model over
the table, with any layer of the model's equations on it, has what the group's closures read
(`groupCarrier_withDestructors`): its normal forms are the Lankford normal forms of reduced signed
bags of atoms (`SymbolNormalizer.Group`'s canonical forms).  The kernel decides the three entries
(`groupAtB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup

section Check

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {op i u : TSig.FunSym}

/-- **A group without a merge at `op`, with inverse `i` and unit `u` kept.** -/
def groupAtB (P : SymbolNormalizer TSig) (op i u : TSig.FunSym) : Bool :=
  (match P.lookup op with
    | some (.group i' u' none) => decide (i' = i) && decide (u' = u)
    | _ => false) &&
  (match P.lookup i with
    | some (.inverse m u') => decide (m = op) && decide (u' = u)
    | _ => false) &&
  (match P.lookup u with
    | some .kept => true
    | _ => false)

theorem groupAt_of_check (h : groupAtB P op i u = true) :
    P.lookup op = some (.group i u none) ∧ P.lookup i = some (.inverse op u) ∧
      P.lookup u = some .kept := by
  unfold groupAtB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · split at h1
    · next i' u' hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        rw [hl, h1.1, h1.2]
    · cases h1
  · split at h2
    · next m u' hl =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [hl, h2.1, h2.2]
    · cases h2
  · split at h3
    · assumption
    · cases h3

end Check

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : SymbolNormalizer Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (h : LawfulSymbolNormalizer P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules h).Composable) (hd : D.DisjointFrom (rtheory P E rules h))
  {op i u : Sig.FunSym} (hop : P.lookup op = some (.group i u none))
  (hi : P.lookup i = some (.inverse op u)) (hu : P.lookup u = some .kept)
include hd hop hi hu

/-- **The carrier of a model over a table with a group entry is a carrier with the group** at its
three symbols, with any layer of the model's equations on it. -/
theorem groupCarrier_withDestructors :
    Group.GroupCarrier
      (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules h) D hc hd)) op i u where
  mul a b := by
    change norm (destrTop (rtheory P E rules h) D) (.func op [a, b]) = _
    rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_lookup hop))]
    exact top_group hop _ _
  inv a := by
    change norm (destrTop (rtheory P E rules h) D) (.func i [a]) = _
    rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_lookup hi))]
    exact top_inverse hi hop _
  one := by
    change norm (destrTop (rtheory P E rules h) D) (.func u []) = _
    rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_lookup hu))]
    exact top_kept hu []
  canon t := by
    have hcanon : Canon P.top (norm (destrTop (rtheory P E rules h) D) t) :=
      canon_c_to_r (rtheory P E rules h) D hd (canon_norm (destrTop_topCanon _ D hc hd) t)
    have H := canon_gflat (nm := P.top) (fun a b => top_group hop a b)
      (fun a => top_inverse hi hop a) _ hcanon
    exact ⟨H.2.1, H.2.2⟩

end Model

end Tamalean.Metatheory.Theories.SymbolNormalizer
