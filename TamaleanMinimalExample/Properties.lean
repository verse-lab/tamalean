import TamaleanCore.DSL
import TamaleanCore.Origination
import TamaleanCore.Tactic
import TamaleanMinimalExample.Pattern

/-!
# MinimalPSK: the backward-search proof layer

**Which statement these are about.**  These three theorems say
`tamarinCheckerProperty` — the checker's own reading, over normalized traces —
because what they demonstrate *is* that layer: the legacy `psk_tamarin` /
`tamarin_backward` tactics and the hand-written backward search they automate.
The protocol's security lemma, stated modulo MinimalPSK's equations, is
`CertifiedProofs.running_implies_fresh`.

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

open TamaleanCore TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern


/-- The registry, as an explicit list of its 21 rules (the generated
construction/destruction rules unfolded). -/
lemma registry_rules :
    registry.rules =
      [AttackerRules.fr protocolSig, AttackerRules.coerce protocolSig,
       AttackerRules.pub protocolSig, AttackerRules.genFresh protocolSig,
       AttackerRules.isend protocolSig, AttackerRules.irecv protocolSig,
       AttackerRules.iequality protocolSig,
       ⟨AttackerRules.kuApplyRule protocolSig .h, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .h rfl⟩,
       ⟨AttackerRules.kuApplyRule protocolSig .senc, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .senc rfl⟩,
       ⟨AttackerRules.kuApplyRule protocolSig .pair, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .pair rfl⟩,
       AttackerRules.kdApply protocolSig fstAxiom,
       AttackerRules.kdApply protocolSig sndAxiom,
       AttackerRules.kdApply protocolSig sdecAxiom,
       registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send,
       a2Receive] := rfl

/-! ## The registry's equational carrier

MinimalPSK's `equations:` are no longer only attacker rewrite rules: they are folded into
the registry's equational theory (`RTheory.withDestructors` over the empty base), so the
carrier is `GTheory.ofRTheoryCS rtheory _`, not `GTheory.free`.  Two consequences run
through everything below:

* `syntacticMatching` is now `false` — `sdec(senc(m, k), k)` really does normalize to `m`,
  so normalization is *not* the identity;
* but the carrier is `constructorStructural`: it fixes both kinds of atom and descends
  argument-wise through every constructor, hence *is* the identity on destructor-free
  terms — and every term a trace ever exhibits is destructor-free.

The `@[simp]` block below is that structural law, spelled out at MinimalPSK's own symbols.
Each equation holds by `rfl` (the normalizer computes past a constructor head), which is
what lets the registry scans below run exactly as they did under the free theory, with
`normTerm` pushed down to the valuation's leaves instead of vanishing. -/

lemma theory_opaque :
    ∀ f : protocolSig.FunSym, protocolSig.isDestructor f = false → rtheory.isOpaque f = true := by
  intro f hf
  cases f <;> first | rfl | exact absurd hf (by decide)

@[simp] lemma registry_theory :
    registry.theory = GTheory.ofRTheoryCS rtheory theory_opaque := rfl

/-- The carrier's normalizer is structural: `GTheory.ConstructorStructural`, hence the
identity on every destructor-free term. -/
lemma theory_constructorStructural : registry.theory.ConstructorStructural :=
  GTheory.ofRTheoryCS_structural rtheory theory_opaque

theorem normTerm_destructorFree {t : Term} (ht : t.constructorOnly = true) :
    registry.theory.normTerm t = t :=
  GTheory.ConstructorStructural.normTerm_id _ theory_constructorStructural t ht

section Normalizer

/-- After `registry_theory` and the core's `GTheory.ofRTheoryCS_normTerm`, the normalizer
`simp` is left with.  Written out rather than abbreviated so the equations below are
literally in `simp`-normal form. -/
local macro "NT" : term => `(GTheory.ofRTheory rtheory)

-- The atoms are fixed …
@[simp] lemma normTerm_const (c : String) :
    (NT).normTerm (.const c) = .const c := rfl
@[simp] lemma normTerm_fresh (k : Nat) :
    (NT).normTerm (.fresh k) = .fresh k := rfl

-- … and the normalizer descends argument-wise through each of the three constructors.
@[simp] lemma normTerm_pair (a b : Term) :
    (NT).normTerm (.func .pair [a, b]) = .func .pair [(NT).normTerm a, (NT).normTerm b] := rfl
@[simp] lemma normTerm_senc (m k : Term) :
    (NT).normTerm (.func .senc [m, k]) = .func .senc [(NT).normTerm m, (NT).normTerm k] := rfl
@[simp] lemma normTerm_h (a : Term) :
    (NT).normTerm (.func .h [a]) = .func .h [(NT).normTerm a] := rfl

-- Facts and actions normalize term-wise.
@[simp] lemma normFact_In (t : Term) : (NT).normFact (.In t) = .In ((NT).normTerm t) := rfl
@[simp] lemma normFact_Out (t : Term) : (NT).normFact (.Out t) = .Out ((NT).normTerm t) := rfl
@[simp] lemma normFact_Fr (t : Term) : (NT).normFact (.Fr t) = .Fr ((NT).normTerm t) := rfl
@[simp] lemma normFact_KD (t : Term) : (NT).normFact (.KD t) = .KD ((NT).normTerm t) := rfl
@[simp] lemma normFact_KU (t : Term) : (NT).normFact (.KU t) = .KU ((NT).normTerm t) := rfl
@[simp] lemma normFact_ProtoFact (s : Fact) (args : List Term) :
    (NT).normFact (.ProtoFact s args) = .ProtoFact s (args.map (NT).normTerm) := rfl

@[simp] lemma normAction_Fresh (t : Term) :
    (NT).normAction (.Fresh t) = .Fresh ((NT).normTerm t) := rfl
@[simp] lemma normAction_K (t : Term) : (NT).normAction (.K t) = .K ((NT).normTerm t) := rfl
@[simp] lemma normAction_KU (t : Term) : (NT).normAction (.KU t) = .KU ((NT).normTerm t) := rfl
@[simp] lemma normAction_ProtoAction (a : Action) (args : List Term) :
    (NT).normAction (.ProtoAction a args) = .ProtoAction a (args.map (NT).normTerm) := rfl

/-! The same normalizer has three spellings — the carrier's field, the rewrite theory's
`rNorm`, and the raw `Normalization.norm` that unification produces when it reduces a
normalized action to whnf.  These pull the other two back to the carrier's. -/

lemma rNorm_eq (t : Term) : rtheory.rNorm t = (NT).normTerm t := rfl

lemma normTop_eq (t : Term) : Normalization.norm rtheory.top t = (NT).normTerm t := rfl

end Normalizer

/-- Registry scan with this protocol's rule definitions in the simp set. -/
macro "psk_sources " hmem:ident htheory:ident hpat:ident : tactic =>
  `(tactic| tamarin_sources registry_rules $hmem $htheory $hpat
      [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
       AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
       AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
       AttackerRules.kdApplyRule, AttackerRules.x, fstAxiom, sndAxiom, sdecAxiom,
       registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
       initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
       b2Send, b2SendRule, a2Receive, a2ReceiveRule,
       registry_theory, GActionPattern.eval, GFactPattern.eval, mv, pairP, sencP,
       hashP, constP])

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
       b2Send, b2SendRule, a2Receive, a2ReceiveRule, registry_theory, mv, pairP,
       sencP, hashP, constP])

/-- **Running implies fresh**, proved fully automatically: the `tamarin` tactic
performs the registry scans, needing only the chase premise `Fr(n)` and closing
action `Fresh(n)` — exactly the certificate the Phase-A search computes. -/
theorem running_implies_fresh :
    tamarinCheckerProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  psk_tamarin (GFactPattern.Fr (mv 4)) (GActionPattern.Fresh AttackerRules.x)

/-- Backward source analysis for `Running($R, $I, ⟨⟨I,R⟩,n⟩)`: scanning the
registry, only `i1Send` emits a matching action (in particular `b2Send`'s
`Running` has the role constants swapped), and matching determines the rule's
parameters `I`, `R`, `n`.  Used by the `_via_sources` proof below.

Matching is *modulo the theory*, so what it determines are the parameters'
**normal forms**: the label carries `pat.evalT`, i.e. the normalized instance, and a
collapsing normalizer keeps only that much information about the raw valuation.  (The
raw equations `step.valuation ⟨0⟩ = I` are recoverable wherever the valuation is known
destructor-free — `normTerm_destructorFree` — which by `DestructorFree.lean` is
everywhere along a trace; the two call sites below do not need it.) -/
lemma running_only_i1Send {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules)
    (htheory : step.theory = registry.theory) {I R n : Term}
    (hL : GAction.ProtoAction Action.Running
        [.const "R", .const "I",
         GTerm.func Fun.pair [GTerm.func Fun.pair [I, R], n]] ∈ step.label) :
    step.lawfulRule = i1Send ∧
      registry.theory.normTerm (step.valuation ⟨0⟩) = I ∧
      registry.theory.normTerm (step.valuation ⟨2⟩) = R ∧
      registry.theory.normTerm (step.valuation ⟨4⟩) = n := by
  psk_sources hmem htheory hL

/-- Backward source analysis for `Fr(t)`: scanning the registry, only the
attacker's `fr` rule concludes freshness facts, and matching determines its
parameter's normal form (as in `running_only_i1Send`, matching is modulo the
theory). -/
lemma fr_only_concludes_Fr {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules)
    (htheory : step.theory = registry.theory) {t : Term}
    (hC : GFact.Fr t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.fr protocolSig ∧
      registry.theory.normTerm (step.valuation ⟨0⟩) = t := by
  psk_sources hmem htheory hC

/-- The same property via the explicit source lemmas and `tamarin_backward`
(scans factored out into `running_only_i1Send`/`fr_only_concludes_Fr`).  Kept to
exercise that layer; the headline `running_implies_fresh` needs none of it. -/
theorem running_implies_fresh_via_sources :
    tamarinCheckerProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  tamarin_backward running_only_i1Send (GFactPattern.Fr (mv 4))
    fr_only_concludes_Fr (GActionPattern.Fresh AttackerRules.x)
    [registry_theory, i1Send, i1SendRule, AttackerRules.fr, AttackerRules.x,
      AttackerRules.x_id, mv, rNorm_eq, normTop_eq]

/-- The same property, proved by spelled-out manual backward search — kept as
documentation of the proof shape the tactic automates. -/
theorem running_implies_fresh_manual :
    tamarinCheckerProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  intro I R n i dt htr _hvalid hrun
  -- Invert the observed action: only `i1Send` emits this `Running`,
  -- and matching fixes its parameters.
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hrun
  have htheory := registry.step_theory htr hi
  -- The observed action is the *normalized* one, so spell the normalization out before
  -- inverting: what the scan pins down are the normal forms of `I`, `R` and `n`.
  rw [show registry.theory.normAction
        (GAction.ProtoAction Action.Running
          [.const "R", .const "I",
           GTerm.func Fun.pair [GTerm.func Fun.pair [I, R], n]])
      = GAction.ProtoAction Action.Running
          [.const "R", .const "I",
           GTerm.func Fun.pair
             [GTerm.func Fun.pair
                [registry.theory.normTerm I, registry.theory.normTerm R],
              registry.theory.normTerm n]] from rfl] at hL
  obtain ⟨heq, -, -, hn⟩ := running_only_i1Send hrule htheory hL
  -- `i1Send`'s freshness premise `Fr(n)` was available before step `i` — as the fact the
  -- checker actually stores, namely `Fr(n↓)`.
  have hFr : GFact.Fr (registry.theory.normTerm n) ∈ s₁ := by
    apply hprem
    rw [GStep.mem_premise]
    refine ⟨.Fr (mv 4), ?_, ?_⟩
    · rw [heq]; simp [i1Send, i1SendRule, mv]
    · rw [htheory]; exact congrArg GFact.Fr hn
  -- Trace it to its origin: only the attacker's `fr` rule concludes `Fr`.
  obtain ⟨j, hj, _hji, hCj, hrulej, -⟩ := fact_origin hpre hFr
  have htheoryj := registry.step_theory htr hj
  obtain ⟨heqj, ht⟩ := fr_only_concludes_Fr hrulej htheoryj hCj
  -- `fr` emits `Fresh(n)` at that index.
  refine ⟨j, GDetailedTrace.actionAtIdx_intro hj ?_⟩
  rw [GStep.mem_label]
  refine ⟨.Fresh AttackerRules.x, ?_, ?_⟩
  · rw [heqj]; simp [AttackerRules.fr]
  · rw [htheoryj]; exact congrArg GAction.Fresh ht

end TamaleanMinimalExample.Properties
