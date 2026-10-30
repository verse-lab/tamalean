module

public import Tamalean.Engine.Normalized.StandardRegistry
public import Tamalean.Engine.Proof.Matching.CertCheck
public import Tamalean.Engine.Proof.Constraints.Constraint
public import Tamalean.Engine.Proof.Matching.MatchSound
public import Tamalean.Engine.Proof.Sources.ConsumeBridge
public import Tamalean.Engine.Normalized.Freshness
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# Strong induction over attacker knowledge: the registry's shape

`ProtocolSplit`: the registry is the default attacker followed by protocol-role rules, the shape the
induction over attacker knowledge is stated for.  The proofs about these definitions are in
`KnowledgeInvariantSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.KnowledgeInvariant

open Tamalean.Core Tamalean.Core.StandardRegistry

variable {Sig : GProtocolSignature}

/-! ## The registry split -/

/-- The registry is the default attacker for `axioms`, the theory symbols `thys` and the union
symbols `unions` followed by `ps`, and every rule of `ps` is a protocol-role rule (so it passed
the protocol discipline: it concludes only `Out` and protocol facts and emits only protocol
actions).  `thys` is the symbols of an equational builtin with cancellation, Diffie-Hellman's or
xor's (the frontend's `builtinSymbols`), and `[]` — the default — otherwise; `unions` is `[]` —
the default — unless the builtin is multiset union (the frontend's `unionSymbols`).  Decidable
for a concrete registry: `⟨rfl, by decide⟩`. -/
structure ProtocolSplit (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (thys : List Sig.FunSym := [])
    (unions : List Sig.FunSym := []) : Prop where
  rules_eq : registry.rules = defaultAttackerRules Sig axioms thys unions ++ ps
  protocol_role : ∀ R ∈ ps, R.role = .protocol

end Tamalean.Core.KnowledgeInvariant
