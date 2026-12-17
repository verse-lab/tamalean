module

import Tamalean.Engine.Normalized.StandardRegistry
import Tamalean.Engine.Proof.Matching.CertCheck
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Matching.MatchSound
import Tamalean.Engine.Proof.Sources.ConsumeBridge
import Tamalean.Engine.Normalized.Freshness
public import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Engine.Normalized.Carrier

/-!
# Strong induction over attacker knowledge: the registry's shape

`ProtocolSplit`: the registry is the default attacker followed by protocol-role rules, the shape the
induction over attacker knowledge is stated for.  The proofs about these definitions are in
`KnowledgeInvariantSound.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.KnowledgeInvariant

open Tamalean.Engine Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The registry split -/

/-- The registry is the default attacker for `axioms`, the theory symbols `thys` and the union
symbols `unions` followed by `ps`, and every rule of `ps` is a protocol-role rule (so it passed
the protocol discipline: it concludes only `Out` and protocol facts and emits only protocol
actions), and constructor-only (`GProtocolRule.constructorOnly`), which rule validity does not
say: the engine checks it against the destructors it infers.  `thys` is the symbols of an
equational builtin with cancellation, Diffie-Hellman's or xor's (the frontend's `builtinSymbols`),
and `[]` — the default — otherwise; `unions` is `[]` — the default — unless the builtin is
multiset union (the frontend's `unionSymbols`).  Decidable for a concrete registry:
`⟨rfl, by decide⟩`. -/
structure ProtocolSplit (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (thys : List Sig.FunSym := [])
    (unions : List Sig.FunSym := []) : Prop where
  rules_eq : registry.rules = defaultAttackerRules Sig axioms thys unions ++ ps
  protocol_role : ∀ R ∈ ps, R.role = .protocol ∧ R.rule.constructorOnly = true

end Tamalean.Engine.KnowledgeInvariant
