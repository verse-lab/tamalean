module

public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The engine's normalizer of the module, against the specification

`modNorm S` normalizes as the table does (`norm_eq`), so it decides equality modulo the module's
equations by the table's certificate (`modNorm_isNormalizingFor`).  The unit laws break the strong
freshness law for the carrier of the table's rewrite theory (`not_freshSafe`, `exp(~n, one)` at
`~n`): only the weak law holds.
-/

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- **Equality of normal forms is equality modulo the theory.** -/
theorem modNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (modNorm S) := by
  rw [show modNorm S = norm (perSymbol S).top from funext (norm_eq S)]
  exact isNormalizingFor (SymbolNormalizer.cert (laws S))

section Fresh

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature)

/-- The witness against the strong freshness law: `exp(~n, one)` normalizes to `~n`. -/
theorem normTerm_exp_one (n : Nat) :
    (GTheory.ofRTheory (SymbolNormalizer.rtheory (perSymbol S) _ _ (laws S))).normTerm
      (.func S.exp [.fresh n, .func S.one []]) = .fresh n := by
  show norm (perSymbol S).top _ = _
  rw [← norm_eq, norm_func]
  simp only [List.map_cons, List.map_nil, norm_fresh, norm_func, top_nil, top_exp]
  have h1 : (.func S.one [] : GTerm Sig.toGTermSignature) ≠ .func S.zero [] :=
    fun h => S.zero_ne_one (GTerm.func.inj h).1.symm
  rw [expTop_atom (ACU.isAtom_fresh n) h1, DHRing.expTop_of_ne S.toDHRing h1,
    DHMonoid.expTop_one]

/-- **The module's carrier is not `FreshSafe`**: only the weak freshness law holds. -/
theorem not_freshSafe :
    ¬ (GTheory.ofRTheory (SymbolNormalizer.rtheory (perSymbol S) _ _ (laws S))).FreshSafe := by
  intro h
  exact h S.exp [.fresh 0, .func S.one []] (by rw [normTerm_exp_one]; trivial)

end Fresh

end Tamalean.Metatheory.Theories.DHModule
