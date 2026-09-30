import Mathlib.Tactic.Lemma
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import TamaleanCore.Frontend.TamarinFile
import TamaleanCore.Frontend.DSL
import TamaleanCore.Tactics.RefutationInteractive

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

namespace TamaleanSpthy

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

/-- `runningImpliesFreshLemma`: `Fresh` is an ordinary protocol action, which `I_1_send` logs,
in the file and in `tamarinProperty` alike (Tamarin's Fresh rule logs none; the built-in
`GAction.Fresh` that the attacker's `fr` logs has no spelling in either). -/
example : Lemmas.runningImpliesFreshLemma =
    tamarinProperty
      All S1 S2 I R n #i. Running(S1, S2, ⟨I, ⟨R, n⟩⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := rfl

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

The failure says so: it names the attacker fact, resolved through the leaf's definitions (the
payload is the lemma's `n`, `?4`, the key a fresh value), the step that consumes it (the
attacker's `isend`, which feeds `R_1_receive`), why no source covers it, and the path of moves
that led there.
-/

/--
error: certify: no source for the attacker fact KU(senc(pair($1, ?4), ~?9)) at #5
  consumed by isend at #5, which feeds R_1_receive at #2
  no source refinement matches it, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
path from the goal (8 steps):
  1. decompose ((∀#1. ¬Fresh(?4) @ #1) ∧ (∀?5. (∀#1. (¬Reveal(?5) @ #1 ∨ ¬Honest(?5) @ #0))))
  2. `origin Running` — the step that emitted Running($I, $R, pair($?2, pair($?3, ?4))) → case 2 of 2: B_2_send at #0
  3. `chase St_R_1` — case-split the sources of St_R_1($?3, ~?7, $?2, ~?9, ?4) → R_1_receive at #2
  4. `chase Setup_R` — case-split the sources of Setup_R($?3, ~?7, $?2, ~?9) → Init_B at #3
  5. `chase Psk` — case-split the sources of Psk($?2, $?3, ~?9) → Register_psk at #4
  6. `chase In` — case-split the sources of In(senc(pair($1, ?4), ~?9)) → isend at #5
  7. `chase Fr 1` — case-split the sources of Fr(~?9) → fr at #6
  8. `chase Fr 2` — case-split the sources of Fr(~?7) → fr at #7
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #5  isend
    consumes: KU(senc(pair($1, ?4), ~?9))
    actions:  K(senc(pair($1, ?4), ~?9))
    ⤷ before #2  [In(senc(pair($1, ?4), ~?9))]
■ #6  fr
    actions:  FreshBuiltin(~?9)
    ⤷ before #4  [Fr(~?9)]
■ #7  fr
    actions:  FreshBuiltin(~?7)
    ⤷ before #3  [Fr(~?7)]
■ #4  Register_psk
    consumes: Fr(~?9)
    ⤷ before #3  [Psk($?2, $?3, ~?9)]
■ #3  Init_B
    consumes: Fr(~?7), Psk($?2, $?3, ~?9)
    ⤷ before #2  [Setup_R($?3, ~?7, $?2, ~?9)]
■ #2  R_1_receive
    consumes: Setup_R($?3, ~?7, $?2, ~?9), In(senc(pair($1, ?4), ~?9))
    ⤷ before #0  [St_R_1($?3, ~?7, $?2, ~?9, ?4)]
■ #0  B_2_send
    consumes: St_R_1($?3, ~?7, $?2, ~?9, ?4)
    actions:  Secret($?3, $?2, ?4), Running($I, $R, pair($?2, pair($?3, ?4))), Commit($R, $I, pair($?2, pair($?3, ?4))), Honest($?3), Honest($?2)
constraints: (∀#1. ¬Fresh(?4) @ #1); (∀?5. (∀#1. (¬Reveal(?5) @ #1 ∨ ¬Honest(?5) @ #0)))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : MinimalExample.Lemmas.runningImpliesFreshLemma := by
  certify

end TamaleanSpthy
