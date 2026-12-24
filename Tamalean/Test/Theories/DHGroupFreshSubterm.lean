module

public import Tamalean.Metatheory.Theories.DHGroup.FreshSubterm
import Tamalean.Metatheory.ModuloE.QuotientSemantics
import Tamalean.Metatheory.Normalized.Semantics
import Tamalean.Metatheory.Theory.DestructorMatchSound
import Tamalean.Engine.Syntax.Formula
import Tamalean.Metatheory
import Tamalean.Metatheory.Theories

/-!
# DH: the witness against the strong freshness law

The witness of `Tamalean/Metatheory/Theories/DHGroup/FreshSubterm.lean` against the strong law is consistent
with the subterm law.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHGroupFreshSubterm

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Theories.DHGroup
  Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine.Theories.DHGroup
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The witness against the strong law is consistent with the subterm law: `~n` came out of
`exp(~n, one)` because it was its base. -/
example (syms : Symbols Sig.toGTermSignature) (n : Nat) :
    ∃ a ∈ [GTerm.fresh n, GTerm.func syms.one []],
      (GTerm.fresh n).IsSubterm ((theory Sig syms).normTerm a) :=
  theory_normFreshSubterm syms syms.exp _ n (by rw [normTerm_exp_one]; exact .refl _)

end Tamalean.Test.Theories.DHGroupFreshSubterm
