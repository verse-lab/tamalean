module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `minimal.spthy`, read as written

`tamarin_theory_file "../../../minimal.spthy"` reads the repository's Tamarin model of the running
example, unchanged: `builtins: symmetric-encryption, hashing`, implicit pairing, the rules
with their `let … in` blocks, and the lemmas.  The command generates the model (namespace
`MinimalExample`, after the file's `theory MinimalExample`) and one statement per lemma
(`MinimalExample.Lemmas`), and it registers the model's source tables as its graph sources
(`source_table`, `source_table_all_traces`).  This file checks, by `rfl`, that the
registry has the file's rules, facts and actions and that the statements are the expected
formulas, and proves every lemma of the file by bare `certify`: the all-traces lemmas by a plan,
and the exists-trace lemma `executable` by a trace `certify` builds.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "../../../minimal.spthy"

namespace MinimalExample

open Tamalean.Metatheory Tamalean.Engine

/-! ## The model -/

/-- The signature: implicit pairing's symbols, then the builtins'. -/
example : protocolSig.funSymbols.map protocolSig.funName =
    ["pair", "fst", "snd", "senc", "sdec", "h"] := by decide +kernel

/-- The registry: the attacker (construction for `pair`, `senc`, `h`; deconstruction for
`fst`, `snd`, `sdec`), then the file's eight rules in file order. -/
example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv",
     "ku_pair", "ku_senc", "ku_h", "kd_fst", "kd_snd", "kd_sdec",
     "Register_psk", "Reveal_psk", "Init_A", "Init_B", "I_1_send", "R_1_receive", "B_2_send",
     "A_2_receive"] := by decide +kernel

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
      actions := [.ProtoAction .Running [.const "R", .const "I",
          .func Fun.pair [.metaVar ⟨0⟩, .func Fun.pair [.metaVar ⟨2⟩, .metaVar ⟨4⟩]]],
        .ProtoAction .Fresh [.metaVar ⟨4⟩]]
      conclusions := [.ProtoFact .St_I_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
          .metaVar ⟨3⟩, .metaVar ⟨4⟩],
        .Out (.func Fun.senc [.func Fun.pair [.const "1", .metaVar ⟨4⟩], .metaVar ⟨3⟩])]
      sideConditions := [.isFresh (.metaVar ⟨1⟩), .isFresh (.metaVar ⟨4⟩)] } := rfl

/-- `R_1_receive`: the responder learns `n` by decrypting; `n` has no sort condition. -/
example : R_1_receiveRule.premises =
    [.ProtoFact .Setup_R [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩],
     .In (.func Fun.senc [.func Fun.pair [.const "1", .metaVar ⟨4⟩], .metaVar ⟨3⟩])] :=
  rfl
example : R_1_receiveRule.sideConditions = [.isFresh (.metaVar ⟨1⟩)] := rfl

/-- `A_2_receive`'s actions. -/
example : A_2_receiveRule.actions =
    [.ProtoAction .Finish [],
     .ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨2⟩, .metaVar ⟨4⟩],
     .ProtoAction .Commit [.const "I", .const "R",
       .func Fun.pair [.metaVar ⟨0⟩, .func Fun.pair [.metaVar ⟨2⟩, .metaVar ⟨4⟩]]],
     .ProtoAction .Honest [.metaVar ⟨0⟩], .ProtoAction .Honest [.metaVar ⟨2⟩]] := rfl

/-! ## The lemma statements

Each lemma of `minimal.spthy` is the same term as its `tamarinFormula` form (with Tamarin's
`<I, R, n>` written `⟨I, ⟨R, n⟩⟩`).  That holds here because no `&` or `|` has more than two
operands and each block binds its message variables before its timepoints: the reader nests `&`
and `|` to the left and keeps a block's binder order, `tamarinFormula` nests them to the right
and binds its prefix's message variables first. -/

example : Lemmas.nonce_secrecy =
    model.Holds (tamarinFormula
      All A B s #i. Secret(A, B, s) @ #i
        ==> not (Ex #j. K(s) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)) := rfl

example : Lemmas.noninjective_agreement_A =
    model.Holds (tamarinFormula
      All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := rfl

example : Lemmas.noninjective_agreement_B =
    model.Holds (tamarinFormula
      All A B t #i. Commit("R", "I", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨A, ⟨B, t⟩⟩) @ #j)
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := rfl

example : Lemmas.injective_agreement_A =
    model.Holds (tamarinFormula
      All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #ii ==> #i = #ii))
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := rfl

/-- `runningImpliesFreshLemma`: `Fresh` is an ordinary protocol action, which `I_1_send` logs,
in the file and in `tamarinFormula` alike (Tamarin's Fresh rule logs none; the built-in
`GAction.Fresh` that the attacker's `fr` logs has no spelling in either). -/
example : Lemmas.runningImpliesFreshLemma =
    model.Holds (tamarinFormula
      All S1 S2 I R n #i. Running(S1, S2, ⟨I, ⟨R, n⟩⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)) := rfl

/-- `executable` is an exists-trace lemma: `model.Sat`, the model's statement as the all-traces
lemmas are. -/
example : Lemmas.executable =
    model.Sat
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := rfl

end MinimalExample

/-! ## The lemmas, by `certify`

The frontend computed the model's source tables: an entry for the attacker's knowledge of each
ciphertext the rules output (the attacker knows `senc(<'1', n>, psk)` because an output carried
it, or because he built it), and one for a fresh name; and the tables of its premise goals, an
entry for each premise of a rule that is a protocol fact (Tamarin's sources of protocol facts).  With them, bare `certify` proves every
all-traces lemma of `minimal.spthy`.  `executable` is an exists-trace lemma, which `certify` proves by a trace it
builds from a leaf of its search for the opposite lemma: the happy path, which the kernel
replays and evaluates the lemma on.  (Every leaf of that search has two steps that take the key,
the initiator's registration and the responder's, which the search identifies.) -/

namespace MinimalExample

open Tamalean.Metatheory Tamalean.Engine

/-- The graph sources are the source tables, each followed by the table of premise goals, with
the criteria and over every trace. -/
example : (Refutation.Checker.DefaultGraphSourcesUnderCriteria.sources (registry := registry)) =
    Refutation.Checker.SourceEntry.graphSources registry_sourceTable ++
      Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTable := by
  rw [← Refutation.Checker.SourceEntry.graphSourcesD_map_eq registry_sourceTable_data_eq,
    ← Refutation.Checker.SourceEntry.graphSourcesD_true_eq registry_premiseTable_data_eq]
  rfl

/-- Over every trace the two tables are followed by the exposure analysis, the source of a fresh
name that a protocol rule drew, and the sources of the protocol symbols at which the carrier is
argument-wise, which the frontend registers for every model over a theory with a layer-atom law,
the empty one among them. -/
example : (Refutation.Checker.DefaultGraphSources.sources (registry := registry)) =
    (Refutation.Checker.SourceEntry.graphSources registry_sourceTableAll ++
      Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTableAll) ++
      (registry_exposureGraphSource :: registry_headSources) := by
  rw [← Refutation.Checker.SourceEntry.graphSourcesD_map_eq registry_sourceTableAll_data_eq,
    ← Refutation.Checker.SourceEntry.graphSourcesD_true_eq registry_premiseTableAll_data_eq]
  rfl

theorem runningImpliesFreshLemma : Lemmas.runningImpliesFreshLemma := by
  certify

theorem nonce_secrecy : Lemmas.nonce_secrecy := by
  certify

theorem noninjective_agreement_A : Lemmas.noninjective_agreement_A := by
  certify

theorem noninjective_agreement_B : Lemmas.noninjective_agreement_B := by
  certify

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

/-! ## The plan of `runningImpliesFresh`

The plan `certify` finds with the model's source tables, and the reductions it takes. -/

section Plan

-- the premise entry of `St_R_1` at `B_2_send` brings `R_1_receive` with its `Setup_R` premise
-- solved, and `Init_B`'s `!Psk`: one `solvePremise` where the rules took three
set_option tamalean.certifyStats true in
/--
info: certify: plan of 15 nodes, 6 leaves, all by a reflected closer: syntactic ×2, openContra ×1, clashEquation ×1, freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 4, solveAction 3, decomposeFormula 1, freshUnique 1, kuImplicit 1, nodeEq 1, solvePremise 1; 1 substitute steps right after a source case or table entry; 7 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : MinimalExample.Lemmas.runningImpliesFreshLemma := by
  certify

end Plan

end Tamalean.Test.Spthy
