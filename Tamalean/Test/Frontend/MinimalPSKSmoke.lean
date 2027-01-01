module

public import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Examples.Minimal.MinimalPSK

/-!
# MinimalPSK: the generated signature, pinned down

Smoke tests of the model `Tamalean/Examples/Minimal/MinimalPSK.lean` generates: term
well-formedness, fact persistence and arities, rule validity, and the rejections of ill-formed
rules, symbol by symbol.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.MinimalPSKSmoke

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Examples.Minimal
open Tamalean.Examples.Minimal.MinimalPSK

-- ============================================================================
-- Smoke tests: the generated signature
-- ============================================================================

private def A : Term := .const "A"
private def B : Term := .const "B"
private def n : Term := .fresh 0
private def k : Term := .fresh 1

-- Terms: well-formedness respects the declared arities
example : (sencT (pairT A n) k).wellFormed = true := rfl
example : (GTerm.func (TSig := protocolSig.toGTermSignature) Fun.h [A, B]).wellFormed = false := rfl

-- Facts: `!Psk` was declared persistent by its `!`, the built-ins are fixed
example : (GFact.ProtoFact (Sig := protocolSig) .Psk [A, B, k]).isPersistent = true := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .St_I_1 [A, n, B, k, n]).isPersistent = false := rfl
example : (GFact.KD (Sig := protocolSig) k).isPersistent = true := rfl
example : (GFact.Fr (Sig := protocolSig) n).isPersistent = false := rfl

-- Facts: arities come from the rule occurrences
example : (GFact.ProtoFact (Sig := protocolSig) .Psk [A, B, k]).wellFormed = true := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .Psk [A, B]).wellFormed = false := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .Setup_I [A, n, B, k]).wellFormed = true := rfl

-- Actions, including the nullary one
example : (GAction.ProtoAction (Sig := protocolSig) .Running [B, A, pairT (pairT A B) n]).wellFormed
    = true := rfl
example : (GAction.ProtoAction .Finish [] : GAction protocolSig).wellFormed = true := rfl
example : (GAction.ProtoAction (Sig := protocolSig) .Finish [A]).wellFormed = false := rfl

-- Decidable equality
example : (GFact.ProtoFact (Sig := protocolSig) .Psk [A, B, k]) = (GFact.ProtoFact Fact.Psk [A, B, k]) := by
  decide
example : (GFact.ProtoFact (Sig := protocolSig) .Psk [A, B, k]) ≠ (GFact.ProtoFact Fact.Setup_I [A, B, k]) := by
  decide
example : (GFact.In (Sig := protocolSig) n) ≠ .Out n := by decide

-- Printing uses the names written in the theory block
example : (sencT (pairT A n) k).toString = "senc(pair($A, ~0), ~1)" := rfl
example : (GFact.ProtoFact (Sig := protocolSig) .Psk [A, B, k]).toString = "Psk($A, $B, ~1)" := rfl
example : (GAction.ProtoAction .Finish [] : GAction protocolSig).toString = "Finish()" := rfl

-- ============================================================================
-- Smoke tests: the generated rules and registry
-- ============================================================================

/-- The registry the block built: the framework's attacker (construction steps for the
declared constructors, destruction steps derived from the `equations:`) followed by the
protocol's own steps, in source order. -/
example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv",
     "ku_pair", "ku_h", "ku_senc", "kd_fst", "kd_snd", "kd_sdec",
     "registerPsk", "revealPsk", "initA", "initB", "i1Send", "r1Receive",
     "b2Send", "a2Receive"] := by decide +kernel

example : registry.rules = defaultAttackerRules protocolSig axioms ++ protocolRules := rfl

/-- **No theory, no theory deconstruction.**  The model has no equational builtin, so the
attacker gets no `AttackerRules.kdTheoryRules`: the rule list is *exactly* the Dolev-Yao core,
construction and axiom destruction followed by the protocol — the list as it was before theory
deconstruction existed, so every stored plan over this registry reads the same rules. -/
example : registry.rules =
    [TextbookAttacker.fr protocolSig, AttackerRules.coerce protocolSig,
     AttackerRules.pub protocolSig, AttackerRules.genFresh protocolSig,
     AttackerRules.isend protocolSig, AttackerRules.irecv protocolSig]
      ++ AttackerRules.kuApplyRules protocolSig
      ++ AttackerRules.kdApplyRules protocolSig axioms ++ protocolRules := rfl

example : i1SendRule.valid .protocol = true := rfl
example : i1SendRule.wellScoped = true := rfl
example : i1SendRule.premisesProtocolOnly = true := rfl

/-- `~n` in `i1Send` became the fresh-sort side condition; `r1Receive`'s bare `n` did
not (the responder cannot inspect what it decrypts). -/
example : i1SendRule.sideConditions = [.isFresh (.metaVar ⟨4⟩)] := rfl
example : r1ReceiveRule.sideConditions = [] := rfl

/-- `$A`/`$B` became public-sort side conditions. -/
example : registerPskRule.sideConditions =
    [.isFresh (.metaVar ⟨0⟩), .isConst (.metaVar ⟨1⟩), .isConst (.metaVar ⟨2⟩)] := rfl

/-- The `equations:` became subterm-convergent destructor axioms in source order. -/
example : axioms.length = 3 := rfl
example : fstAxiom.valid = true := rfl
example : sdecAxiom.valid = true := rfl

-- Negative: a meta not listed in params is caught
private def badScopeRule : GProtocolRule protocolSig :=
  { i1SendRule with params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] }
example : badScopeRule.wellScoped = false := rfl

-- Negative: a protocol rule may not consume KD facts (intruder-internal)
private def badKDPremiseRule : GProtocolRule protocolSig :=
  { i1SendRule with premises := [.KD (.metaVar ⟨4⟩)] }
example : badKDPremiseRule.premisesProtocolOnly = false := rfl

-- Negative: a protocol rule may not produce Fr facts
private def badFrRule : GProtocolRule protocolSig :=
  { i1SendRule with conclusions := [.Fr (.metaVar ⟨4⟩)] }
example : badFrRule.conclusionsProtocolOnly = false := rfl

-- Negative: a protocol rule may not emit the built-in Fresh action
private def badFreshRule : GProtocolRule protocolSig :=
  { i1SendRule with actions := [.Fresh (.metaVar ⟨4⟩)] }
example : badFreshRule.actionsProtocolOnly = false := rfl

/-- `Fresh(~n)` is the protocol's own action, declared by the block like `Running`. -/
example : i1SendRule.actions =
    [.ProtoAction .Running [.const "R", .const "I",
      .func Fun.pair [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨4⟩]],
     .ProtoAction .Fresh [.metaVar ⟨4⟩]] := rfl
example : i1SendRule.actionsProtocolOnly = true := rfl

-- Negative: a protocol rule's side conditions are sort conditions on variables, as Tamarin's
-- `~x` and `$x`; one on a term is caught, and asked of protocol rules only
private def badSideRule : GProtocolRule protocolSig :=
  { i1SendRule with sideConditions := [.isFresh (.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨4⟩])] }
example : i1SendRule.sidesOnVariables = true := rfl
example : badSideRule.sidesOnVariables = false := rfl
example : badSideRule.valid .protocol = false := rfl
example : badSideRule.valid .attacker = true := rfl

-- Negative: arity violations are caught
private def badArityRule : GProtocolRule protocolSig :=
  { i1SendRule with premises := [.ProtoFact .Setup_I [.metaVar ⟨0⟩, .metaVar ⟨1⟩]] }
example : badArityRule.wellFormed = false := rfl

-- Negative: the engine's protocol rules may not contain stuck terms (destructor symbols, the heads
-- of the model's destructor equations); rule validity admits them, as Tamarin does
private def badStuckRule : GProtocolRule protocolSig :=
  { i1SendRule with conclusions := [.Out (.func Fun.fst [.metaVar ⟨0⟩])] }
example : badStuckRule.constructorOnly = false := rfl
example : badStuckRule.valid .protocol = true := rfl

-- Negative: rewrite rules must be subterm convergent over a destructor head
example : (GRewriteRule.mk (TSig := protocolSig.toGTermSignature)
    Fun.fst [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]] (.metaVar ⟨2⟩)).valid = false := rfl
example : (GRewriteRule.mk (TSig := protocolSig.toGTermSignature)
    Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩] (.metaVar ⟨0⟩)).valid = false := rfl

-- Side conditions evaluate as expected
example : (GTermCondition.isFresh (TSig := protocolSig.toGTermSignature) (.metaVar ⟨4⟩)).eval
    (fun _ => .fresh 0) := by decide
example : ¬ (GTermCondition.isFresh (TSig := protocolSig.toGTermSignature) (.metaVar ⟨4⟩)).eval
    (fun _ => .const "A") := by decide

end Tamalean.Test.Frontend.MinimalPSKSmoke
