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
formulas, and proves every lemma of the file by bare `certify`: the all-traces lemmas by a plan,
and the exists-trace lemma `executable` by a trace `certify` builds.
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

/-- `executable` is an exists-trace lemma: `ModuloTheory.Sat`, against the full attacker as the
all-traces lemmas are. -/
example : Lemmas.executable =
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := rfl

end MinimalExample

/-! ## The lemmas, by `certify`

The frontend derived the model's sources from the registry: the ciphertexts the rules output
are anchored (the attacker knows `senc(<'1', n>, psk)` because an output carried it, or because
he built it), and the key slot of `!Psk` always holds a fresh name, since only `Register_psk`
concludes it, from `Fr(~psk)`.  With them, bare `certify` proves every all-traces lemma of
`minimal.spthy`.  `executable` is an exists-trace lemma, which `certify` proves by a trace it
builds from a leaf of its search for the opposite lemma: the happy path, which the kernel
replays and evaluates the lemma on.  (Every leaf of that search has two steps that take the key,
the initiator's registration and the responder's, which the search identifies.) -/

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

theorem executable : Lemmas.executable := by
  certify

#print axioms executable
#print axioms runningImpliesFreshLemma
#print axioms nonce_secrecy
#print axioms noninjective_agreement_A
#print axioms noninjective_agreement_B
#print axioms injective_agreement_A

end MinimalExample

/-! ## Without the derived sources

On the same registry with the raw sources alone — the derived instance overridden by a local
one — `certify` proves the lemma too: the attacker's knowledge of a protocol ciphertext, which no
source abstracts, is solved by the rules, the `KD` of its `coerce` by a chain from a received
output, as Tamarin solves it.  The plan is larger than over the derived sources (22 nodes
there). -/

section RawSources

local instance (priority := high) : Tamalean.Core.DefaultSources MinimalExample.registry := ⟨[]⟩

set_option maxRecDepth 8000 in
set_option tamalean.certifyStats true in
/--
info: certify: plan of 72 nodes, 36 leaves (32 closed in Lean's context, 4 by a reflected closer: forbidden pattern 1 ×4), 1 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
example : MinimalExample.Lemmas.runningImpliesFreshLemma := by
  certify

end RawSources

end Tamalean.Test.Spthy
