module

public import Tamalean.Metatheory.Theories.Xor.Composable
import Tamalean.Metatheory.Theory.FreshSubtermSound
public import Tamalean.Metatheory.Theories.Xor.Theory
public import Tamalean.Engine.Theory.FreshSubterm

/-!
# The subterm freshness law for xor

`~n ⊕ 0 = ~n` and `(~n ⊕ k) ⊕ k = ~n` break the strong freshness law, so the one-disjunct
honest-fresh `KU` source cannot exist over xor.  What holds instead, and what fresh origin
(`FreshOrigin.lean`) needs, is `NormFreshSubterm`: a fresh atom occurring in the normal form of
an xor application occurred in a normalized argument.

As for the DH group, there is no new per-theory argument: the parity list is a sublist of the
arguments' flattened atoms — the alien-subterm law of xor's table (`SymbolNormalizer.alien_subterm`)
— and the generic `RTheory.Composable.normFreshSubterm` reads the law off it.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig] (xr zr : TSig.FunSym)

/-- **`xorTop` never invents a fresh atom as a subterm.** -/
theorem xorTop_normFreshSubterm : NormFreshSubterm (norm (xorTop xr zr)) := by
  rw [← rtheory_top]; exact (rtheory_composable xr zr).normFreshSubterm

theorem xorNorm_normFreshSubterm : NormFreshSubterm (xorNorm (TSig := TSig) xr zr) :=
  xorTop_normFreshSubterm xr zr

theorem rtheory_normFreshSubterm : NormFreshSubterm (rtheory xr zr).rNorm :=
  (rtheory_composable xr zr).normFreshSubterm

/-- A fresh atom in an xor normal form was in the term: the closed form. -/
theorem fresh_subterm_of_xorNorm {n : Nat} (t : GTerm TSig)
    (h : (GTerm.fresh n).IsSubterm (xorNorm xr zr t)) : (GTerm.fresh n).IsSubterm t :=
  (xorTop_normFreshSubterm xr zr).subterm_of_norm_nm t h

/-- xor plus the model's own destructor equations. -/
theorem withDestructors_normFreshSubterm (D : DestructorRules TSig)
    (hd : D.DisjointFrom (rtheory xr zr)) :
    NormFreshSubterm
      (RTheory.withDestructors (rtheory xr zr) D (rtheory_composable xr zr) hd).rNorm :=
  Tamalean.Metatheory.withDestructors_normFreshSubterm _ _ _ _

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem theory_normFreshSubterm (xr zr : Sig.FunSym) :
    NormFreshSubterm (theory Sig xr zr).normTerm :=
  rtheory_normFreshSubterm xr zr

end Tamalean.Metatheory.Theories.Xor
