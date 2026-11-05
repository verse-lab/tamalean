module

public import Tamalean.Engine.Syntax.Rule
import Tamalean.Engine.Syntax.Formula
public import Tamalean.Engine.ModuloE.Equations
public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Theory.NormalizationSpec

/-!
# The equations a registry's statements are about

The class `ModuloTheory registry`: the equations a registry's statements are about, with the
certificate that the registry's normalizer decides exactly them, and `ModuloTheory.ofCarrier`, which
transports a carrier's certificate along `registry.theory = T`.  The proofs about these definitions
are in `ModuloTheorySound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-- The equational theory a registry's statements are about, with the proof that the
registry's normalizer decides exactly it. -/
class ModuloTheory (registry : GRuleRegistry Sig) where
  /-- The equations — for a frontend model, the builtin's together with the model's own. -/
  equations : Equations Sig.toGTermSignature
  /-- The registry's normalizer decides exactly those equations. -/
  faithful : IsNormalizingFor equations registry.theory.normTerm
  /-- Normalization fixes fresh names… -/
  fresh_fixed : ∀ n, registry.theory.normTerm (.fresh n) = .fresh n := by intro _; rfl
  /-- …and public constants.  (Both hold by `rfl` for every `norm`-based carrier.) -/
  const_fixed : ∀ c, registry.theory.normTerm (.const c) = .const c := by intro _; rfl

/-- Transport a carrier's faithfulness along `registry.theory = T`: how a theory library
turns its own `IsNormalizingFor` into the instance a generated model registers. -/
@[instance_reducible] def ModuloTheory.ofCarrier (registry : GRuleRegistry Sig)
    (E : Equations Sig.toGTermSignature) (T : GTheory Sig) (hth : registry.theory = T)
    (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) : ModuloTheory registry where
  equations := E
  faithful := by rw [hth]; exact hT
  fresh_fixed := by rw [hth]; exact hfresh
  const_fixed := by rw [hth]; exact hconst

/-- **The model without its ground equations**: `base` has the rules of `registry`, over the
theory without the ground equations.  `tamarin_theory` declares it for every model with ground
equations (`baseRegistry` for `registry`).  `source_table` reads it: over a registry whose theory
is no destructor layer, it makes a table where `base`'s theory is one, since the ground equations
bring no deconstruction rule and the chains are `base`'s.  `certify` reads it to choose where its
search for a trace runs, for an exists-trace goal over `registry` or the negation of a lemma:
over `registry`, with its table, where `base`'s theory is a destructor layer; over `base`, where
it has equations of its own (`dh.spthy`: signing over Diffie–Hellman), and the kernel checks the
trace it finds over `registry` itself.  Such a `registry` has no source table: that is the
remaining limitation of the route, until composed theories get their sources generically, from
generated tables.  No proof depends on the class. -/
class GroundBase (registry : GRuleRegistry Sig) (base : outParam (GRuleRegistry Sig)) : Prop where
  /-- The two registries have the same rules. -/
  rules_eq : base.rules = registry.rules

end Tamalean.Core
