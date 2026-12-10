module

public import Tamalean.Test.Sources.FreshNamesAllTraces
public import Tamalean.Core.Proof.Invariants.HeadExposureGraphSound
meta import Tamalean.Test.Sources.FreshNamesAllTraces
meta import Tamalean.Core.Proof.Invariants.HeadExposureGraphSound

/-!
# Where a signature comes from, over every trace, from a source proved once

The analysis of where a term headed by a protocol symbol can reach the attacker
(`HeadExposure.headGraphSource`) is a graph source of `KU(f(?0, …, ?k-1))`, for a symbol `f` at
which the carrier is argument-wise.  Its cases: the attacker's construction of `f` at the goal;
that construction before the goal, which concludes the goal's `KU` itself; and otherwise the step
at the goal (a `coerce`, or a construction of a symbol at which the carrier is not argument-wise)
with, before it, an output from which the term can be extracted, with the equation that the term
is the output's application.  Its certificate over every trace
(`HeadExposure.headGraphSource_extendsOn_theoryOpen`) rests on the theory's layer-atom law alone,
the law the source of a fresh name takes; the analysis's entry for the symbol is checked by the
kernel.

This file registers it by hand for `sign` in the Diffie–Hellman example (`Examples/DH`, the file
`dh.spthy` read as written), next to the source of a fresh name
(`Test/Sources/FreshNamesAllTraces.lean`), and checks:

* the entry's sites: the construction `ku_sign`, Alice's signed output and Bob's; the key of a
  signature is at a closed position, and `pk` hides its argument, so no other output is a site;
* the source's cases at a signature on a message of Bob's format;
* `ni_agreement_init`, `i_agreement_init`, `ni_agreement_resp` and `i_agreement_resp`, as the
  reader states them, proved by `certify_all_traces` with the two sources and no redundancy
  criteria, over every trace.  The signature source proved by hand for one model and one message
  format in `FreshNamesAllTraces.lean` is not used.

What the two sources do not give, over every trace:

* `forward_secrecy`: past the signatures, the search must show that the attacker never learns the
  agreed key `'g'^(~x*~y)`, and chases its `KD` back through a received `pk(~k)` and the
  deconstructions of `exp` until the fuel runs out; that needs an argument about Diffie–Hellman
  terms that no source states;
* `types`: the reader states it against the full attacker over `KU`, which `certify_all_traces`
  does not take; stated against the registry's attacker, its search did not end within twenty
  minutes.

Tamarin's counterpart is its precomputed sources for `KU(f(…))` and `KD(f(…))`
(`precomputeSources`, `saturateSources`, `lib/theory/src/Theory/Constraint/Solver/Sources.hs`):
the construction, or the protocol outputs a term of that shape can be extracted from.
-/

@[expose] public section

namespace Tamalean.Test.Sources.ProtocolTermsAllTraces

open Tamalean.Core Tamalean.Core.HeadExposure Tamalean.Core.Exposure
open Tamalean.Core.Refutation.Checker
open Tamalean.Examples.DH.Dh
open Tamalean.Test.Sources.FreshNamesAllTraces (dhR dhR_composable eq_disjoint freshSource
  freshSource_extendsOn)

/-! ## The source of a signature -/

/-- The open table of the theory and the model's equations. -/
abbrev opn : OpenTable protocolSig := theoryOpen dhR equationRules

/-- **The analysis's entry for `sign`**: the protocol positions it follows and its sites. -/
def signEntry : HeadEntry protocolSig :=
  headEntry registry.theory.argwise opn registry.rules Fun.sign 2

/-- The entry is the analysis's: the kernel checks it. -/
theorem signEntry_valid :
    headEntryValid registry.theory.argwise opn registry.rules signEntry = true := by
  decide +kernel

/-- **The source**: at `KU(sign(?0, ?1))`, the construction at the goal or before it, or an output
that carries a signature before the step at the goal. -/
def signSource : GraphSource protocolSig := headGraphSource registry signEntry

/-- **Its certificate over every trace**, from the layer-atom law of the Diffie–Hellman theory. -/
theorem signSource_extendsOn : signSource.ExtendsOn registry fun _ => True := by
  intro _ hv hn
  exact headGraphSource_extendsOn_theoryOpen registry dhR equationRules dhR_composable eq_disjoint
    rfl (Tamalean.Theories.DHGroup.rtheory_layerAtomsClosed _) (by decide) signEntry_valid
    (fun _ => True) hv hn

instance : CertifiedGraphSources registry [freshSource, signSource] :=
  ⟨by
    intro g hg _ hv hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact freshSource_extendsOn hv hn
    · exact signSource_extendsOn hv hn⟩

/-! ### Its sites and cases -/

-- The sites: the construction, Alice's signed output, Bob's signed output.
#guard signEntry.sites.map (fun s => (s.1.rule.name, s.2.isKU)) ==
  [("ku_sign", true), ("Alice_recvAndSend", false), ("Bob_recvAndSend", false)]

private def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- `KU(sign(format('0', ?0, ?1, ?2, ?3), ?4))` logged at `#0`, with no node. -/
private def ctxBob : Ctx protocolSig :=
  [Constraint.observed (.KU (.func .sign [.func .format [.const "0", mv 0, mv 1, mv 2, mv 3],
    mv 4])) ⟨0⟩]

/-- The rules of the nodes of each case, in order. -/
private def caseRules : Option (List (List String)) :=
  (graphActionCases? registry [signSource] (Supply.ofCtx ctxBob) ctxBob ⟨0⟩
    (.KU (.func .sign [.func .format [.const "0", mv 0, mv 1, mv 2, mv 3], mv 4]))).map
    fun cs => cs.map fun c => c.2.filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- Each step that can log the goal (a `coerce`, a construction of a symbol of the theory or of
-- `verify`, which the carrier is not argument-wise at) with each of the two outputs before it;
-- the construction at the goal; and the construction before the goal, last.  A symbol of no
-- argument (`one`, `true`) is no such step.
#guard caseRules == some
  [["coerce", "Alice_recvAndSend", "isend"], ["coerce", "Bob_recvAndSend", "fr", "isend"],
   ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_exp", "Bob_recvAndSend", "fr", "isend"],
   ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_mult", "Bob_recvAndSend", "fr", "isend"],
   ["ku_inv", "Alice_recvAndSend", "isend"], ["ku_inv", "Bob_recvAndSend", "fr", "isend"],
   ["ku_sign"],
   ["ku_verify", "Alice_recvAndSend", "isend"], ["ku_verify", "Bob_recvAndSend", "fr", "isend"],
   ["ku_sign"]]

/-! ## Agreement, over every trace

The four agreement lemmas as the reader states them (`Dh.Lemmas`): against the full attacker,
modulo every equation of the file, over every trace, by `certify_all_traces` with the two sources
and no redundancy criteria.  The search follows a commit back to the signature received; the
source of a signature gives its construction (whose key the source of a fresh name traces to
`Corrupt_Ltk`, with its `Corrupt` before) or the partner's signed output, whose `Running` the
lemma's conclusion has.  Bob's format `'0'` and Alice's `'1'` are two instances of one source. -/

section Agreement

/-- **`lemma ni_agreement_init`, over every trace.** -/
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify_all_traces using [freshSource, signSource]

/-- **`lemma i_agreement_init`, over every trace.** -/
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify_all_traces using [freshSource, signSource]

/-- **`lemma ni_agreement_resp`, over every trace.** -/
theorem ni_agreement_resp : Lemmas.ni_agreement_resp := by
  certify_all_traces using [freshSource, signSource]

/-- **`lemma i_agreement_resp`, over every trace.** -/
theorem i_agreement_resp : Lemmas.i_agreement_resp := by
  certify_all_traces using [freshSource, signSource]

end Agreement

/-! ## Axioms -/

/--
info: 'Tamalean.Core.HeadExposure.headGraphSource_extendsOn_theoryOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.HeadExposure.headGraphSource_extendsOn_theoryOpen

/--
info: 'Tamalean.Test.Sources.ProtocolTermsAllTraces.i_agreement_resp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms i_agreement_resp

end Tamalean.Test.Sources.ProtocolTermsAllTraces
