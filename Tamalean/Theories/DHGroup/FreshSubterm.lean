import Tamalean.Theories.DHGroup.Composable
import Tamalean.Core.Theory.FreshSubtermSound

/-!
# The subterm freshness law for Tamarin's full DH theory

`exp(~n, one) = ~n` breaks the strong freshness law (`theory_not_freshSafe`), so the
one-disjunct honest-fresh `KU` source cannot exist over this theory.  What the two-disjunct
source needs in order to be *iterated* is `NormFreshSubterm`: a fresh atom occurring in the
normal form of a DH application occurred in a normalized argument.

There is no new per-theory argument.  The Lankford normal form is a comb over the arguments'
atoms — that is `rtheory_alien_subterm` in `Composable.lean`, proved once for every atom or
foreign-headed subterm — and the generic `RTheory.Composable.normFreshSubterm` reads the law
off it.
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization

variable {TSig : GTermSignature} (S : Symbols TSig)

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
  Tamalean.Core.withDestructors_normFreshSubterm _ _ _ _

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature}

theorem theory_normFreshSubterm (syms : Symbols Sig.toGTermSignature) :
    NormFreshSubterm (theory Sig syms).normTerm :=
  top_normFreshSubterm syms

/-- The witness against the strong law is consistent with the subterm law: `~n` came out of
`exp(~n, one)` because it was its base. -/
example (syms : Symbols Sig.toGTermSignature) (n : Nat) :
    ∃ a ∈ [GTerm.fresh n, GTerm.func syms.one []],
      (GTerm.fresh n).IsSubterm ((theory Sig syms).normTerm a) :=
  theory_normFreshSubterm syms syms.exp _ n (by rw [normTerm_exp_one]; exact .refl _)

end Tamalean.Theories.DHGroup
