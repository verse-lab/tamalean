import Mathlib.Tactic.Lemma
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import TamaleanCore.Frontend.TamarinFrontend

/-!
# MinimalPSK, written in the Tamarin frontend

The running example, stated once — as a `tamarin_theory` block that reads like the
`.spthy` a Tamarin user would write.  The command *generates* everything the framework
needs: the `Fun`/`Fact`/`Action` symbol enums, the `GProtocolSignature`, the destructor
axioms, one `GProtocolRule`/`GLawfulProtocolRule` per rule, and the `GRuleRegistry`
(`defaultAttackerRules … ++ protocol rules`), and the registry's default sources, derived from
it (`TamaleanCore.RegistrySources`, pinned in `AnchoredIntegration.lean`).  Nothing here is
trusted: every generated rule's `valid` field is discharged by `rfl`, exactly as a hand-written
rule's was, the sources carry their soundness proofs, and the smoke tests at the end pin the
generated signature down symbol by symbol.

The block is native `.spthy` spelling: `$A` public variables, `'1'` public constants,
`-->` and `--[…]->` arrows — all exactly as Tamarin writes them.  It declares its symbols with
`functions:` rather than `builtins: symmetric-encryption, hashing`, and it declares Tamarin's
implicit pairing (`pair`, `fst`, `snd` and their equations) explicitly.  Both tools accept that
as a restatement; it fixes the symbol order, and so the registry the stored plans are about.

`Fresh(~n)` in `i1Send` is `minimal.spthy`'s own action on `I_1_send`, an ordinary protocol
action like `Running`, so `runningImpliesFreshLemma` and the other lemmas that mention `Fresh`
speak about this one.  The framework's freshness rule `fr` logs a built-in action of its own,
`GAction.Fresh` (unlike Tamarin's Fresh rule, which logs none): a different constructor, which
no lemma of `minimal.spthy` mentions.

The protocol: two agents share a pre-shared key; the initiator sends a fresh nonce
under it and the responder replies with the nonce's hash under the same key.

    registerPsk   Fr(~psk)                                   → !Psk(A, B, psk)
    revealPsk     !Psk(A, B, psk)                            → Out(psk)          (compromise)
    initA/initB   Fr(~sid), !Psk(I, R, psk)                  → Setup_I / Setup_R
    i1Send        Setup_I, Fr(~n)                            → St_I_1, Out(senc(<'1', n>, psk))
    r1Receive     Setup_R, In(senc(<'1', n>, psk))           → St_R_1
    b2Send        St_R_1                                     → St_R_2, Out(senc(<'2', h(n)>, psk))
    a2Receive     St_I_1, In(senc(<'2', h(n)>, psk))         → St_I_2

Every downstream file — patterns, sources, plans, properties, tactic demos — is written
against the names *this block* declares, which are also the names the tactics, the
`visualize` graph and the panel print (`chase St_R_1`, `origin Secret`).
-/

namespace TamaleanMinimalExample

open TamaleanCore.Frontend

tamarin_theory MinimalPSK

functions: h/1, senc/2, pair/2, fst/1, snd/1, sdec/2

equations:
  fst(<x, y>) = x,
  snd(<x, y>) = y,
  sdec(senc(m, k), k) = m

rule registerPsk:
  [ Fr(~psk) ]
  --[ Register($A, $B, ~psk) ]->
  [ !Psk($A, $B, ~psk) ]

rule revealPsk:
  [ !Psk(A, B, psk) ]
  --[ Reveal(A), Reveal(B) ]->
  [ Out(psk) ]

rule initA:
  [ Fr(~sid), !Psk($I, $R, psk) ]
  -->
  [ Setup_I($I, ~sid, $R, psk) ]

rule initB:
  [ Fr(~sid), !Psk($I, $R, psk) ]
  -->
  [ Setup_R($R, ~sid, $I, psk) ]

rule i1Send:
  [ Setup_I(I, sid, R, psk), Fr(~n) ]
  --[ Running('R', 'I', <<I, R>, ~n>), Fresh(~n) ]->
  [ St_I_1(I, sid, R, psk, ~n), Out(senc(<'1', ~n>, psk)) ]

rule r1Receive:
  [ Setup_R(R, sid, I, psk), In(senc(<'1', n>, psk)) ]
  -->
  [ St_R_1(R, sid, I, psk, n) ]

rule b2Send:
  [ St_R_1(R, sid, I, psk, n) ]
  --[ Secret(R, I, n), Running('I', 'R', <<I, R>, n>), Commit('R', 'I', <<I, R>, n>),
     Honest(R), Honest(I) ]->
  [ St_R_2(R, sid, I, psk, n), Out(senc(<'2', h(n)>, psk)) ]

rule a2Receive:
  [ St_I_1(I, sid, R, psk, ~n), In(senc(<'2', h(~n)>, psk)) ]
  --[ Finish(), Secret(I, R, ~n), Commit('I', 'R', <<I, R>, ~n>), Honest(I), Honest(R) ]->
  [ St_I_2(I, sid, R, psk, ~n) ]

end

namespace MinimalPSK

open TamaleanCore

/-- Protocol terms. -/
abbrev Term : Type := protocolSig.GTerm

-- Term-building helpers
def hashT (t : Term) : Term := .func .h [t]
def sencT (m k : Term) : Term := .func .senc [m, k]
def pairT (x y : Term) : Term := .func .pair [x, y]

/-- The protocol-specific steps, in registry order — the tail of `registry.rules`. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]

-- ============================================================================
-- Smoke tests: the generated signature
-- ============================================================================

private def A : Term := .const "A"
private def B : Term := .const "B"
private def n : Term := .fresh 0
private def k : Term := .fresh 1

-- Terms: well-formedness respects the declared arities
example : (sencT (pairT A n) k).wellFormed = true := rfl
example : (GTerm.func (TSig := protocolSig.toGTermSignature) .h [A, B]).wellFormed = false := rfl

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
example : (GAction.ProtoAction (Sig := protocolSig) .Finish []).wellFormed = true := rfl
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
example : (GAction.ProtoAction (Sig := protocolSig) .Finish []).toString = "Finish()" := rfl

-- ============================================================================
-- Smoke tests: the generated rules and registry
-- ============================================================================

/-- The registry the block built: the framework's attacker (construction steps for the
declared constructors, destruction steps derived from the `equations:`) followed by the
protocol's own steps, in source order. -/
example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "iequality",
     "ku_h", "ku_senc", "ku_pair", "kd_fst", "kd_snd", "kd_sdec",
     "registerPsk", "revealPsk", "initA", "initB", "i1Send", "r1Receive",
     "b2Send", "a2Receive"] := rfl

example : registry.rules = defaultAttackerRules protocolSig axioms ++ protocolRules := rfl

/-- **No theory, no theory deconstruction.**  The model has no equational builtin, so the
attacker gets no `AttackerRules.kdTheoryRules`: the rule list is *exactly* the Dolev-Yao core,
construction and axiom destruction followed by the protocol — the list as it was before theory
deconstruction existed, so every stored plan over this registry reads the same rules. -/
example : registry.rules =
    [AttackerRules.fr protocolSig, AttackerRules.coerce protocolSig,
     AttackerRules.pub protocolSig, AttackerRules.genFresh protocolSig,
     AttackerRules.isend protocolSig, AttackerRules.irecv protocolSig,
     AttackerRules.iequality protocolSig]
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
example : fstAxiom.rule.valid = true := rfl
example : sdecAxiom.rule.valid = true := rfl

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
    [.ProtoAction .Running [.concrete (.const "R"), .concrete (.const "I"),
      .func .pair [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨4⟩]],
     .ProtoAction .Fresh [.metaVar ⟨4⟩]] := rfl
example : i1SendRule.actionsProtocolOnly = true := rfl

-- Negative: arity violations are caught
private def badArityRule : GProtocolRule protocolSig :=
  { i1SendRule with premises := [.ProtoFact .Setup_I [.metaVar ⟨0⟩, .metaVar ⟨1⟩]] }
example : badArityRule.wellFormed = false := rfl

-- Negative: protocol rules may not contain stuck terms (destructor symbols)
private def badStuckRule : GProtocolRule protocolSig :=
  { i1SendRule with conclusions := [.Out (.func .fst [.metaVar ⟨0⟩])] }
example : badStuckRule.constructorOnly = false := rfl

-- Negative: rewrite rules must be subterm convergent over a destructor head
example : (GRewriteRule.mk (TSig := protocolSig.toGTermSignature)
    .fst [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]] (.metaVar ⟨2⟩)).valid = false := rfl
example : (GRewriteRule.mk (TSig := protocolSig.toGTermSignature)
    .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩] (.metaVar ⟨0⟩)).valid = false := rfl

-- Side conditions evaluate as expected
example : (GTermCondition.isFresh (TSig := protocolSig.toGTermSignature) (.metaVar ⟨4⟩)).eval
    (fun _ => .fresh 0) := by decide
example : ¬ (GTermCondition.isFresh (TSig := protocolSig.toGTermSignature) (.metaVar ⟨4⟩)).eval
    (fun _ => .const "A") := by decide

end MinimalPSK

end TamaleanMinimalExample
