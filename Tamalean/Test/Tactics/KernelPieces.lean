module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Test.Spthy.XorPad
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.DH.Types
public import Tamalean.Examples.DH.Modulo
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Test.Spthy.XorPad
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Examples.DH.Modulo

/-!
# `tamalean.kernelPieceNodes` — the kernel checks a large plan in pieces

The kernel keeps what it evaluates until the end of the declaration it checks, so its memory
grows with the plan it checks in one declaration.  A plan of more nodes than
`tamalean.kernelPieceNodes` (default 200) is checked in pieces: whole cases of its reductions are
cut out, each checked in an auxiliary theorem `…_kernel_piece_<k>` from the supply and the
context the checker reaches it with, and closed in the plan above it by that theorem
(`checkLeafPlanPiece_sound_relaxed` and its forms, without the rule that a marking closes its
branch, so a case below a marking may be cut out).  The MinimalPSK plans over non-redundant
traces below have some 20 to 60 nodes, so a bound of 8 cuts each into several pieces, nested ones
among them; the one over every trace has 8, and a bound of 3 cuts it.  All three are read with
the model's graph sources: over non-redundant traces (`certify`) and over every trace
(`certify_all_traces`).
The one-time pad of `Test/Spthy/XorPad.lean`, a model over xor, has its source table under its
criteria, which the frontend registers, and no graph source over every trace.  Read with its table
and, by a local instance with no source, with the rules alone, its plans exercise the form with
graph sources over non-redundant traces and the two forms without them, over non-redundant traces
and over every trace, in pieces of at most 3 nodes.  The plan of `dh.spthy`'s `forward_secrecy`
marks construction nodes of `exp` irreducible with steps below the marks, and in pieces of at most
3 nodes some are cut out below a marking, which leaves a leaf in Lean's context there.  Each proof
mentions the theorem of its form that closes a piece's leaf and at least one piece, and depends on
Lean's axioms alone.
-/

public section

namespace Tamalean.Test.Tactics.KernelPieces

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

set_option tamalean.kernelPieceNodes 8

/-- Nonce secrecy, over non-redundant traces, in pieces of at most 8 nodes. -/
theorem nonce_secrecy : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-- Injective agreement, whose plan splits on two sessions, in pieces of at most 8 nodes. -/
theorem injective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify

set_option tamalean.kernelPieceNodes 3 in
/-- A first-message payload, over every trace, in pieces of at most 3 nodes. -/
theorem first_message_payload :
    ModuloTheory.Holds registry (tamarinFormula
      All x k #i. KU(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. KU(x) @ #j)) := by
  certify_all_traces

set_option tamalean.kernelPieceNodes 3 in
/-- A message is decrypted for one agent only, with the model's table, over non-redundant traces,
in pieces of at most 3 nodes. -/
theorem one_recipient : Tamalean.Test.Spthy.XorPad.Lemmas.one_recipient := by
  certify

section RulesOnly

/-- The model's table, which the frontend registers for its criteria, left out: an empty list is
no graph source. -/
local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria Tamalean.Test.Spthy.XorPad.registry := ⟨[]⟩

set_option tamalean.kernelPieceNodes 3 in
/-- The same lemma with no graph source, over non-redundant traces, in pieces of at most 3
nodes. -/
theorem one_recipient_rules : Tamalean.Test.Spthy.XorPad.Lemmas.one_recipient := by
  certify

end RulesOnly

set_option tamalean.kernelPieceNodes 3 in
/-- The same lemma over every trace, in pieces of at most 3 nodes. -/
theorem one_recipient_every_trace : Tamalean.Test.Spthy.XorPad.Lemmas.one_recipient := by
  certify_all_traces

set_option tamalean.kernelPieceNodes 3 in
/-- `dh.spthy`'s forward secrecy, whose plan has steps below its marks of construction nodes, in
pieces of at most 3 nodes, some cut out below a mark. -/
theorem dh_forward_secrecy : Tamalean.Examples.DH.Dh.Lemmas.forward_secrecy := by
  certify

/-- The constants the proof of `thm` mentions, through the auxiliary theorems it made. -/
private meta partial def proofConstants (thm : Lean.Name) : Lean.MetaM Lean.NameSet := do
  let rec go (n : Lean.Name) (acc : Lean.NameSet) : Lean.MetaM Lean.NameSet := do
    let some info := (← Lean.getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

-- Each proof has its pieces, closed by the theorems for a piece, all four forms: with graph
-- sources over non-redundant traces and over every trace, and without graph sources over
-- non-redundant traces and over every trace.
run_meta do
  for (thm, closer) in
      [(``nonce_secrecy, ``Refutation.Checker.checkLeafPlanPiece_sound_graph_relaxed),
      (``injective_agreement_A, ``Refutation.Checker.checkLeafPlanPiece_sound_graph_relaxed),
      (``first_message_payload, ``Refutation.Checker.checkLeafPlanPiece_sound_all_graph_relaxed),
      (``one_recipient, ``Refutation.Checker.checkLeafPlanPiece_sound_graph_relaxed),
      (``one_recipient_rules, ``Refutation.Checker.checkLeafPlanPiece_sound_relaxed),
      (``one_recipient_every_trace, ``Refutation.Checker.checkLeafPlanPiece_sound_all_relaxed),
      (``dh_forward_secrecy, ``Refutation.Checker.checkLeafPlanPiece_sound_graph_relaxed)] do
    let consts ← proofConstants thm
    unless consts.contains closer do
      throwError "the proof of {thm} does not mention {closer}"
    unless consts.toList.any fun c => (c.toString.splitOn "_kernel_piece").length > 1 do
      throwError "the proof of {thm} has no piece"
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

-- `forward_secrecy` has a piece cut out below a marking: in its proof, a reduction that marks a
-- construction node has a leaf in Lean's context below it, which only a cut leaves.
run_meta do
  let thm := ``dh_forward_secrecy
  let env ← Lean.getEnv
  let decls := (← proofConstants thm).toList.filter (thm.isPrefixOf ·)
  let cutBelowMark := (thm :: decls).any fun n =>
    match (env.find? n).bind (·.value? (allowOpaque := true)) with
    | none => false
    | some v => (v.find? fun e =>
        e.isAppOfArity ``Refutation.LeafPlan.reduce 3 &&
          (e.getArg! 1).isAppOf ``Refutation.Reduction.constructionNormal &&
          ((e.getArg! 2).find? (·.isConstOf ``Refutation.LeafHint.lean)).isSome).isSome
  unless cutBelowMark do
    throwError "the proof of {thm} has no piece cut out below a marking"

end Tamalean.Test.Tactics.KernelPieces
