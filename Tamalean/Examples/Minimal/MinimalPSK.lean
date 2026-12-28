module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# MinimalPSK, written in the Tamarin frontend

The running example, stated once — as a `tamarin_theory` block that reads like the
`.spthy` a Tamarin user would write.  The command *generates* everything the framework
needs: the `Fun`/`Fact`/`Action` symbol enums, the `GProtocolSignature`, the destructor
axioms, one `GProtocolRule`/`GLawfulProtocolRule` per rule, and the `GRuleRegistry`
(`defaultAttackerRules … ++ protocol rules`), and the registry's source tables, computed from
it.  Nothing here is trusted but the translation itself: every generated rule's `valid` field is discharged by `rfl`,
exactly as a hand-written rule's was, the tables carry their certificates, and the smoke tests of
`Tamalean/Test/Frontend/MinimalPSKSmoke.lean` pin the generated signature down symbol by symbol.

The block is native `.spthy` spelling: `$A` public variables, `'1'` public constants,
`-->` and `--[…]->` arrows — all exactly as Tamarin writes them.  It declares its symbols with
`functions:` rather than `builtins: symmetric-encryption, hashing`, and it declares Tamarin's
implicit pairing (`pair`, `fst`, `snd` and their equations) explicitly.  Both tools accept that
as a restatement; it fixes the symbol order, and so the registry the stored plans are about.

`Fresh(~n)` in `i1Send` is `minimal.spthy`'s own action on `I_1_send`, an ordinary protocol
action like `Running`, so `runningImpliesFreshLemma` and the other lemmas that mention `Fresh`
speak about this one.  The framework's freshness rule `fr` logs a built-in action of its own,
`GAction.Fresh`, where Tamarin's Fresh rule logs none: a different constructor, which no lemma
of `minimal.spthy` mentions.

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

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Minimal

open Tamalean.Engine.Frontend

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

open Tamalean.Metatheory Tamalean.Engine

/-- Protocol terms. -/
abbrev Term : Type := protocolSig.GTerm

-- Term-building helpers
def hashT (t : Term) : Term := .func Fun.h [t]
def sencT (m k : Term) : Term := .func Fun.senc [m, k]
def pairT (x y : Term) : Term := .func Fun.pair [x, y]

/-- The protocol-specific steps, in registry order — the tail of `registry.rules`. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]

end MinimalPSK

end Tamalean.Examples.Minimal
