import TamaleanCore.TamarinFile
import TamaleanCore.DSL

/-!
# `minimal.spthy`, read as written

`tamarin_theory_file "../minimal.spthy"` reads the repository's Tamarin model of the running
example, unchanged: `builtins: symmetric-encryption, hashing`, implicit pairing, the rules
with their `let … in` blocks, and the lemmas.  The command generates the model (namespace
`MinimalExample`, after the file's `theory MinimalExample`) and one statement per lemma
(`MinimalExample.Lemmas`).  This file checks, by `rfl`, that the registry has the file's
rules, facts and actions and that the statements are the expected formulas.  The last section
says why `certify` proves none of the lemmas on this model yet.
-/

namespace TamaleanMinimalExample

tamarin_theory_file "../minimal.spthy"

namespace MinimalExample

open TamaleanCore

/-! ## The model -/

/-- The signature: the builtins' symbols, then implicit pairing's. -/
example : protocolSig.funSymbols.map protocolSig.funName =
    ["senc", "sdec", "h", "pair", "fst", "snd"] := rfl

/-- The registry: the attacker (construction for `senc`, `h`, `pair`; deconstruction for
`sdec`, `fst`, `snd`), then the file's eight rules in file order. -/
example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "iequality",
     "ku_senc", "ku_h", "ku_pair", "kd_sdec", "kd_fst", "kd_snd",
     "Register_psk", "Reveal_psk", "Init_A", "Init_B", "I_1_send", "R_1_receive", "B_2_send",
     "A_2_receive"] := rfl

/-- The facts, with their arities and persistence. -/
example : [Fact.Psk, .Setup_I, .Setup_R, .St_I_1, .St_R_1, .St_R_2, .St_I_2].map
    (fun f => (protocolSig.factName f, protocolSig.factArity f, protocolSig.persistent f)) =
    [("Psk", 3, true), ("Setup_I", 4, false), ("Setup_R", 4, false), ("St_I_1", 5, false),
     ("St_R_1", 5, false), ("St_R_2", 5, false), ("St_I_2", 5, false)] := rfl

/-- The actions, with their arities: `Fresh` is the model's own protocol action. -/
example : [Action.Reveal, .Running, .Fresh, .Secret, .Commit, .Honest, .Finish].map
    (fun a => (protocolSig.actionName a, protocolSig.actionArity a)) =
    [("Reveal", 1), ("Running", 3), ("Fresh", 1), ("Secret", 3), ("Commit", 3),
     ("Honest", 1), ("Finish", 0)] := rfl

/-- `Register_psk`: `[ Fr(~psk) ] --> [ !Psk($A, $B, ~psk) ]`. -/
example : Register_pskRule =
    { name := "Register_psk", params := [⟨0⟩, ⟨1⟩, ⟨2⟩]
      premises := [.Fr (.metaVar ⟨0⟩)]
      actions := []
      conclusions := [.ProtoFact .Psk [.metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨0⟩]]
      sideConditions := [.isFresh (.metaVar ⟨0⟩), .isConst (.metaVar ⟨1⟩),
        .isConst (.metaVar ⟨2⟩)] } := rfl

/-- `I_1_send`, with its `let mI1 = senc(<'1', ~n>, psk)` inlined; `<I, R, ~n>` is
`<I, <R, ~n>>`. -/
example : I_1_sendRule =
    { name := "I_1_send", params := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
      premises := [.ProtoFact .Setup_I [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩],
        .Fr (.metaVar ⟨4⟩)]
      actions := [.ProtoAction .Running [.concrete (.const "R"), .concrete (.const "I"),
          .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨2⟩, .metaVar ⟨4⟩]]],
        .ProtoAction .Fresh [.metaVar ⟨4⟩]]
      conclusions := [.ProtoFact .St_I_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
          .metaVar ⟨3⟩, .metaVar ⟨4⟩],
        .Out (.func .senc [.func .pair [.concrete (.const "1"), .metaVar ⟨4⟩], .metaVar ⟨3⟩])]
      sideConditions := [.isFresh (.metaVar ⟨1⟩), .isFresh (.metaVar ⟨4⟩)] } := rfl

/-- `R_1_receive`: the responder learns `n` by decrypting; `n` has no sort condition. -/
example : R_1_receiveRule.premises =
    [.ProtoFact .Setup_R [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩],
     .In (.func .senc [.func .pair [.concrete (.const "1"), .metaVar ⟨4⟩], .metaVar ⟨3⟩])] :=
  rfl
example : R_1_receiveRule.sideConditions = [.isFresh (.metaVar ⟨1⟩)] := rfl

/-- `A_2_receive`'s actions. -/
example : A_2_receiveRule.actions =
    [.ProtoAction .Finish [],
     .ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨2⟩, .metaVar ⟨4⟩],
     .ProtoAction .Commit [.concrete (.const "I"), .concrete (.const "R"),
       .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨2⟩, .metaVar ⟨4⟩]]],
     .ProtoAction .Honest [.metaVar ⟨0⟩], .ProtoAction .Honest [.metaVar ⟨2⟩]] := rfl

/-! ## The lemma statements

Every lemma the `tamarinProperty` grammar can state is the same term as its
`tamarinProperty` form (with Tamarin's `<I, R, n>` written `⟨I, ⟨R, n⟩⟩`). -/

example : Lemmas.nonce_secrecy =
    tamarinProperty
      All A B s #i. Secret(A, B, s) @ #i
        ==> not (Ex #j. K(s) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := rfl

example : Lemmas.noninjective_agreement_A =
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := rfl

example : Lemmas.noninjective_agreement_B =
    tamarinProperty
      All A B t #i. Commit("R", "I", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨A, ⟨B, t⟩⟩) @ #j)
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := rfl

example : Lemmas.injective_agreement_A =
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #ii ==> #i = #ii))
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := rfl

/-- `runningImpliesFreshLemma` mentions `Fresh`, which in `minimal.spthy` is a protocol
action (`I_1_send` logs `Fresh(~n)`); `tamarinProperty` would read `Fresh` as the built-in
attacker action, so the statement is spelled out. -/
example : Lemmas.runningImpliesFreshLemma =
    ModuloTheory.Holds registry
      (.allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩ (.allM .msg ⟨3⟩ (.allM .msg ⟨4⟩
        (.allT ⟨0⟩ (.imp
          (.action (.ProtoAction .Running [.metaVar ⟨0⟩, .metaVar ⟨1⟩,
            .func .pair [.metaVar ⟨2⟩, .func .pair [.metaVar ⟨3⟩, .metaVar ⟨4⟩]]]) ⟨0⟩)
          (.or (.exT ⟨1⟩ (.action (.ProtoAction .Fresh [.metaVar ⟨4⟩]) ⟨1⟩))
            (.exM .msg ⟨5⟩ (.exT ⟨1⟩ (.and (.action (.ProtoAction .Reveal [.metaVar ⟨5⟩]) ⟨1⟩)
              (.action (.ProtoAction .Honest [.metaVar ⟨5⟩]) ⟨0⟩)))))))))))) := rfl

/-- `executable` is an exists-trace lemma: `ModuloTheory.Sat`. -/
example : Lemmas.executable =
    ModuloTheory.Sat registry (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := rfl

end MinimalExample

/-! ## What `certify` proves on this model

Nothing yet, and that is expected: `certify` without model-specific sources stops at the
attacker's knowledge of a protocol ciphertext, which only a source refinement for this
registry can explain.  With no `DefaultSources` instance for `MinimalExample.registry`, every
all-traces lemma of the file stops there:

* `runningImpliesFreshLemma`, `noninjective_agreement_B`, `nonce_secrecy` at
  `KU(senc(<'1', n>, psk))`, the responder's first message;
* `noninjective_agreement_A`, `injective_agreement_A` at `KU(senc(<'2', h(n)>, psk))`, the
  initiator's second message.

`TamaleanMinimalExample.MinimalPSK` proves the same lemmas with the sources of
`AnchoredIntegration.lean` (`minimalPSKSourcesFlat`), which are stated for that registry; they
have to be re-established for this one.  `executable` is an exists-trace lemma, which
`certify` does not address; `ExampleTraces.lean` proves MinimalPSK's by a witness trace.  The
statement names are what `certify` takes: `SpthyReader.lean` proves a lemma read from a file
with `theorem … : SpthyFormulas.Lemmas.precedence := by certify`.
-/

end TamaleanMinimalExample
