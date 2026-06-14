import TamaleanCore.DSL
import TamaleanCore.Origination
import TamaleanCore.Tactic
import TamaleanMinimalExample.Registry

/-!
# MinimalPSK: security properties

`running_implies_fresh`, stated Tamarin-style and proved by a manual backward
search over the registry:

1. invert the observed `Running($R, $I, ⟨⟨I,R⟩,n⟩)` action — scanning the
   registry, only `i1Send` can emit it (`running_only_i1Send`), and matching
   fixes the rule's parameters;
2. `i1Send`'s `Fr(n)` premise was therefore available beforehand; trace it to
   its origin — scanning the registry, only the attacker's `fr` rule concludes
   freshness facts (`fr_only_concludes_Fr`);
3. `fr` emits `Fresh(n)` at that earlier index.
-/

namespace TamaleanMinimalExample.Properties

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

/-- The registry, as an explicit list of its 21 rules (the generated
construction/destruction rules unfolded). -/
lemma registry_rules :
    registry.rules =
      [AttackerRules.fr protocolSig, AttackerRules.coerce protocolSig,
       AttackerRules.pub protocolSig, AttackerRules.genFresh protocolSig,
       AttackerRules.isend protocolSig, AttackerRules.irecv protocolSig,
       AttackerRules.iequality protocolSig,
       ⟨AttackerRules.kuApplyRule protocolSig .hash, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .hash rfl⟩,
       ⟨AttackerRules.kuApplyRule protocolSig .senc, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .senc rfl⟩,
       ⟨AttackerRules.kuApplyRule protocolSig .pair, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .pair rfl⟩,
       AttackerRules.kdApply protocolSig fstAxiom,
       AttackerRules.kdApply protocolSig sndAxiom,
       AttackerRules.kdApply protocolSig sdecAxiom,
       registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send,
       a2Receive] := rfl

/-- Registry scan with this protocol's rule definitions in the simp set. -/
macro "psk_sources " hmem:ident hpat:ident : tactic =>
  `(tactic| tamarin_sources registry_rules $hmem $hpat
      [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
       AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
       AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
       AttackerRules.kdApplyRule, AttackerRules.x, fstAxiom, sndAxiom, sdecAxiom,
       registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
       initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
       b2Send, b2SendRule, a2Receive, a2ReceiveRule,
       GActionPattern.eval, GFactPattern.eval, mv, pairP, sencP, hashP, constP])

/-- Fully automatic backward search + replay with this protocol's rule
definitions in the simp set: `psk_tamarin prem act` does the registry scans
itself (no source lemmas), taking only the chase premise and closing action. -/
macro "psk_tamarin " prem:term:max act:term:max : tactic =>
  `(tactic| tamarin registry_rules $prem $act
      [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
       AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
       AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
       AttackerRules.kdApplyRule, AttackerRules.x, AttackerRules.x_id,
       fstAxiom, sndAxiom, sdecAxiom,
       registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
       initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
       b2Send, b2SendRule, a2Receive, a2ReceiveRule, mv, pairP, sencP, hashP, constP])

/-- **Running implies fresh**, proved fully automatically: the `tamarin` tactic
performs the registry scans, needing only the chase premise `Fr(n)` and closing
action `Fresh(n)` — exactly the certificate the Phase-A search computes. -/
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  psk_tamarin (GFactPattern.Fr (mv 4)) (GActionPattern.Fresh AttackerRules.x)

/-- Backward source analysis for `Running($R, $I, ⟨⟨I,R⟩,n⟩)`: scanning the
registry, only `i1Send` emits a matching action (in particular `b2Send`'s
`Running` has the role constants swapped), and matching determines the rule's
parameters `I`, `R`, `n`.  Used by the `_via_sources` proof below. -/
lemma running_only_i1Send {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {I R n : Term}
    (hL : GAction.ProtoAction Action.running
        [.const "R", .const "I",
         GTerm.func Fun.pair [GTerm.func Fun.pair [I, R], n]] ∈ step.label) :
    step.lawfulRule = i1Send ∧
      step.valuation ⟨0⟩ = I ∧ step.valuation ⟨2⟩ = R ∧ step.valuation ⟨4⟩ = n := by
  rw [GStep.mem_label] at hL
  obtain ⟨ap, hap, heval⟩ := hL
  rw [registry_rules] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at hap <;>
    simp_all [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
      AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
      AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
      AttackerRules.kdApplyRule, fstAxiom, sndAxiom, sdecAxiom,
      registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
      initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
      b2Send, b2SendRule, a2Receive, a2ReceiveRule,
      GActionPattern.eval, mv, pairP, sencP, hashP, constP]
  all_goals
    first
    | (rcases hap with rfl|rfl|rfl|rfl|rfl <;> simp_all)

/-- Backward source analysis for `Fr(t)`: scanning the registry, only the
attacker's `fr` rule concludes freshness facts, and matching determines its
parameter. -/
lemma fr_only_concludes_Fr {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Term}
    (hC : GFact.Fr t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.fr protocolSig ∧ step.valuation ⟨0⟩ = t := by
  rw [GStep.mem_conclusion] at hC
  obtain ⟨fp, hfp, heval⟩ := hC
  rw [registry_rules] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at hfp <;>
    simp_all [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
      AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
      AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
      AttackerRules.kdApplyRule, fstAxiom, sndAxiom, sdecAxiom,
      registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
      initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
      b2Send, b2SendRule, a2Receive, a2ReceiveRule,
      GFactPattern.eval, AttackerRules.x, mv, pairP, sencP, hashP, constP]
  all_goals
    first
    | (rcases hfp with rfl|rfl|rfl|rfl|rfl <;> simp_all)

/-- The same property via the explicit source lemmas and `tamarin_backward`
(scans factored out into `running_only_i1Send`/`fr_only_concludes_Fr`).  Kept to
exercise that layer; the headline `running_implies_fresh` needs none of it. -/
theorem running_implies_fresh_via_sources :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  tamarin_backward running_only_i1Send (GFactPattern.Fr (mv 4))
    fr_only_concludes_Fr (GActionPattern.Fresh AttackerRules.x)
    [i1Send, i1SendRule, AttackerRules.fr, AttackerRules.x, AttackerRules.x_id, mv]

/-- The same property, proved by spelled-out manual backward search — kept as
documentation of the proof shape the tactic automates. -/
theorem running_implies_fresh_manual :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  intro I R n i dt htr _hvalid hrun
  -- Invert the observed action: only `i1Send` emits this `Running`,
  -- and matching fixes its parameters.
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hrun
  obtain ⟨heq, -, -, hn⟩ := running_only_i1Send hrule hL
  -- `i1Send`'s freshness premise `Fr(n)` was available before step `i`.
  have hFr : GFact.Fr n ∈ s₁ := by
    apply hprem
    rw [GStep.mem_premise]
    refine ⟨.Fr (mv 4), ?_, ?_⟩
    · rw [heq]; simp [i1Send, i1SendRule]
    · simp [GFactPattern.eval, mv, hn]
  -- Trace it to its origin: only the attacker's `fr` rule concludes `Fr`.
  obtain ⟨j, hj, _hji, hCj, hrulej, -⟩ := fact_origin hpre hFr
  obtain ⟨heqj, ht⟩ := fr_only_concludes_Fr hrulej hCj
  -- `fr` emits `Fresh(n)` at that index.
  refine ⟨j, GDetailedTrace.actionAtIdx_intro hj ?_⟩
  rw [GStep.mem_label]
  refine ⟨.Fresh AttackerRules.x, ?_, ?_⟩
  · rw [heqj]; simp [AttackerRules.fr]
  · simp [GActionPattern.eval, AttackerRules.x, ht]

end TamaleanMinimalExample.Properties
