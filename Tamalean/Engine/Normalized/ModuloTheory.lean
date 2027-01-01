module

public import Tamalean.Engine.Syntax.Rule
import Tamalean.Engine.Syntax.Formula
public import Tamalean.Engine.ModuloE.Equations
public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Theory.ACNormalize

/-!
# The equations a registry's statements are about

The class `ModuloTheory registry`: the equations a registry's statements are about, and the
theories' attacker rules.  It names no normalizer.  The proof that the prover's
normalizer decides exactly these equations is a separate class (`LawfulCarrier`,
`LawfulCarrier.lean`).  The statements over these definitions are in `ModuloTheorySound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The equational theory a registry's statements are about. -/
class ModuloTheory (registry : GRuleRegistry Sig) where
  /-- The equations — for a frontend model, the builtin's together with the model's own. -/
  equations : Equations Sig.toGTermSignature
  /-- **The theories' attacker rules** (`Theory.attackerRules`): the textbook attacker's rules
  besides its own; none by default. -/
  attackerRules : List (GLawfulProtocolRule Sig) := []

end Tamalean.Engine
