import Tamalean.Core
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `minimal.spthy`, read as written

`tamarin_theory_file "../../../minimal.spthy"` reads the repository's Tamarin model of the running
example, unchanged: `builtins: symmetric-encryption, hashing`, implicit pairing, the rules
with their `let … in` blocks, and the lemmas.  The command generates the model (namespace
`MinimalExample`, after the file's `theory MinimalExample`) and one statement per lemma
(`MinimalExample.Lemmas`), and it registers the sources it derives from the registry as the
model's `DefaultSources` (`Tamalean.Core.RegistrySources`).  This file checks, by `rfl`, that the
registry has the file's rules, facts and actions and that the statements are the expected
formulas, proves every all-traces lemma of the file by bare `certify`, and the exists-trace
lemma `executable` by a witness trace (`witness`).
-/

namespace Tamalean.Test.Spthy

tamarin_theory_file "../../../minimal.spthy"

namespace MinimalExample

open Tamalean.Core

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

/-! ## The lemmas, by `certify`

The frontend derived the model's sources from the registry: the ciphertexts the rules output
are anchored (the attacker knows `senc(<'1', n>, psk)` because an output carried it, or because
he built it), and the key slot of `!Psk` always holds a fresh name, since only `Register_psk`
concludes it, from `Fr(~psk)`.  With them, bare `certify` proves every all-traces lemma of
`minimal.spthy`.  `executable` is an exists-trace lemma.  `certify` proves such a lemma by a
trace it builds from a leaf of its search, but not this one yet: every leaf has two steps that
take the key, which the search does not identify (`Tamalean/Test/Search/AttackExtraction.lean`).
`witness` proves it by the happy path, a trace the kernel replays and evaluates the lemma on. -/

namespace MinimalExample

open Tamalean.Core

/-- The sources are the derived ones, with the anchored head `senc`. -/
example : (DefaultSources.sources : List (SourceRefinement registry)) =
    RegistrySources.derivedDefaultSourcesStructural registry axioms
      [Register_psk, Reveal_psk, Init_A, Init_B, I_1_send, R_1_receive, B_2_send, A_2_receive]
      [Fun.senc] rfl (by decide +kernel) := rfl

set_option maxRecDepth 8000 in
theorem runningImpliesFreshLemma : Lemmas.runningImpliesFreshLemma := by
  certify

set_option maxRecDepth 8000 in
theorem nonce_secrecy : Lemmas.nonce_secrecy := by
  certify

set_option maxRecDepth 8000 in
theorem noninjective_agreement_A : Lemmas.noninjective_agreement_A := by
  certify

set_option maxRecDepth 8000 in
theorem noninjective_agreement_B : Lemmas.noninjective_agreement_B := by
  certify

set_option maxRecDepth 8000 in
theorem injective_agreement_A : Lemmas.injective_agreement_A := by
  certify

private abbrev Term := protocolSig.GTerm
private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sidA : Term := .fresh 1
private def sidB : Term := .fresh 2
private def n : Term := .fresh 3
private def m1 : Term := .func .senc [.func .pair [.const "1", n], psk]
private def m2 : Term := .func .senc [.func .pair [.const "2", .func .h [n]], psk]

/-- **The happy path**: key registration, both session setups, the two messages, each relayed
by the attacker, and the initiator's `Finish`. -/
def happyRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [psk]), ("Register_psk", [psk, A, B]),
   ("fr", [sidA]), ("Init_A", [sidA, A, B, psk]),
   ("fr", [sidB]), ("Init_B", [sidB, A, B, psk]),
   ("fr", [n]), ("I_1_send", [A, sidA, B, psk, n]),
   ("irecv", [m1]), ("coerce", [m1]), ("isend", [m1]),
   ("R_1_receive", [B, sidB, A, psk, n]), ("B_2_send", [B, sidB, A, psk, n]),
   ("irecv", [m2]), ("coerce", [m2]), ("isend", [m2]),
   ("A_2_receive", [A, sidA, B, psk, n])]

theorem executable : Lemmas.executable := by
  witness happyRun

#print axioms executable
#print axioms runningImpliesFreshLemma
#print axioms nonce_secrecy
#print axioms noninjective_agreement_A
#print axioms noninjective_agreement_B
#print axioms injective_agreement_A

end MinimalExample

/-! ## Without the derived sources

On the same registry with the raw sources alone — the derived instance overridden by a local
one — `certify` stops at the attacker's knowledge of a protocol ciphertext, which only a source
refinement can explain.  The failure says so: it names the attacker fact, resolved through the
leaf's definitions (the payload is the lemma's `n`, `?4`, the key a fresh value), the step that
consumes it (the attacker's `isend`, which feeds `R_1_receive`), why no source covers it, and
the path of moves that led there. -/

section RawSources

local instance (priority := high) : Tamalean.Core.DefaultSources MinimalExample.registry := ⟨[]⟩

/--
error: certify: no source for the attacker fact KU(senc(pair($1, ?4), ~?9)) at #5
  consumed by isend at #5, which feeds R_1_receive at #2
  no source refinement matches it, and raw sources are refused for attacker facts (KD regresses without chain goals)
  add a `SourceRefinement` for it and pass it via `using` (or extend the context so a refinement's guard fires)
attack extraction: no trace could be built from this leaf: the step at #5 (isend): KU(~9) is not explained: no source case of the leaf derives it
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

end RawSources

end Tamalean.Test.Spthy
