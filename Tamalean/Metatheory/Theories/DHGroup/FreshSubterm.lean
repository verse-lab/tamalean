module

public import Tamalean.Metatheory.Theories.DHGroup.Composable
import Tamalean.Metatheory.Theory.FreshSubtermSound
public import Tamalean.Metatheory.Theories.DHGroup.Theory
public import Tamalean.Engine.Theory.FreshSubterm

/-!
# The subterm freshness law for Tamarin's full DH theory

`exp(~n, one) = ~n` breaks the strong freshness law (`theory_not_freshSafe`), so the
one-disjunct honest-fresh `KU` source cannot exist over this theory.  What holds instead, and
what fresh origin (`FreshOrigin.lean`) needs, is `NormFreshSubterm`: a fresh atom occurring in
the normal form of a DH application occurred in a normalized argument.

There is no new per-theory argument.  The Lankford normal form is a comb over the arguments'
atoms — that is `rtheory_alien_subterm` in `Composable.lean`, proved once for every atom or
foreign-headed subterm — and the generic `RTheory.Composable.normFreshSubterm` reads the law
off it.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig)

/-- **`top` never invents a fresh atom as a subterm.** -/
theorem top_normFreshSubterm : NormFreshSubterm (norm (top S)) :=
  (rtheory_composable S).normFreshSubterm

theorem dhgNorm_normFreshSubterm : NormFreshSubterm (dhgNorm S) :=
  top_normFreshSubterm S

theorem rtheory_normFreshSubterm : NormFreshSubterm (rtheory S).rNorm :=
  top_normFreshSubterm S

/-- A fresh atom in a DH normal form was in the term: the closed form. -/
theorem fresh_subterm_of_dhgNorm {n : Nat} (t : GTerm TSig)
    (h : (GTerm.fresh n).IsSubterm (dhgNorm S t)) : (GTerm.fresh n).IsSubterm t :=
  (top_normFreshSubterm S).subterm_of_norm_nm t h

/-- Tamarin's full DH theory plus the model's own destructor equations. -/
theorem withDestructors_normFreshSubterm (D : DestructorRules TSig)
    (hd : D.DisjointFrom (rtheory S)) :
    NormFreshSubterm (RTheory.withDestructors (rtheory S) D (rtheory_composable S) hd).rNorm :=
  Tamalean.Metatheory.withDestructors_normFreshSubterm _ _ _ _

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem theory_normFreshSubterm (syms : Symbols Sig.toGTermSignature) :
    NormFreshSubterm (theory Sig syms).normTerm :=
  top_normFreshSubterm syms

end Tamalean.Metatheory.Theories.DHGroup
