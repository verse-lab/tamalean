module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model

/-!
# Where a fresh name and a signature come from, over every trace, on a carrier that collapses names

The exposure analysis (`Exposure.analysis`) says, for a target, through which outputs a value of
it can reach the attacker: for a fresh name a protocol rule drew, the outputs that may expose it;
for a protocol symbol at which the carrier is argument-wise, the outputs that may expose an
application of it, and the attacker's construction of it.  As a graph source of `KU(?0)`, or of
`KU(f(?0, …, ?k-1))`, its cases are a step that can log the goal (a `coerce`, the construction of
the symbol, or a construction of a symbol whose application can normalize to the goal) with an
output of the analysis before it.  Its certificate over every trace takes a collapse law for the
symbols whose constructions it leaves out (`Exposure.CollapseAt`).  Diffie–Hellman's
`inv(inv(~n)) = ~n` and `exp(~n, one) = ~n` collapse constructions to names, so the law
`GTheory.FreshSafeOnConstructors`, which leaves out every constructor, fails; but a symbol at which
the carrier is argument-wise never collapses to a name or to an application of another symbol
(`Exposure.collapseLaw_argwise`), and neither does the head of a ground equation whose positions
the table closes (`Exposure.collapseLaw_groundArgwise`).  So over a certified theory with a model's
equations the sources rest on the theory's layer-atom law alone
(`Exposure.graphSource_extendsOn_theoryNorm`, `Exposure.headGraphSources_extendsOn_theoryNorm`),
which Diffie–Hellman and xor have, and the frontend registers them over every trace for every model
over such a theory (`Frontend.emitTheoryExposureSource`).

This file checks the sources the frontend registers for the Diffie–Hellman example (`Examples/DH`,
the file `dh.spthy` read as written):

* the table of fresh names, and the source's cases: at `Register_key`'s key, a `coerce` or a
  construction of `exp`, `*` or `inv`, each with `Corrupt_Ltk`'s output before it; at Alice's
  exponent, her two outputs (the table opens the exponent of `exp`); at a session identifier,
  none; at a term the context does not pin as a drawn name, the source declines;
* the table of protocol symbols, `sign`, `pk` and `format`, and the cases of `sign`: its
  construction by the attacker, or Alice's or Bob's signed output before a step that logs it;
* the four agreement lemmas, as the reader states them, proved by `certify_all_traces` from these
  sources alone, with no redundancy criteria; with the source of fresh names alone the search
  follows a received signature through the deconstructions until the fuel runs out.

Tamarin's counterpart is the precomputed source of `KU(~t)` with `~t` of sort fresh and of
`KU(f(t1, …, tk))` for every protocol symbol `f` of arity `k > 0` but the implicit `pair`
(`absMsgFacts` in `precomputeSources`, `lib/theory/src/Theory/Constraint/Solver/Sources.hs`,
Tamarin `develop` 4c658fcf lines 437–449), applied where a goal `KU(t)` matches it
(`matchToGoal`, lines 279–296), and saturated under Tamarin's normal-form conditions; a
construction whose conclusion is not in normal form, such as `inv(inv(~n))`, is excluded there by
the condition that every term is normal (`hasNonNormalTerms`, `Contradictions.hs` lines 99–100).
Over every trace there is no such condition, so the sources keep the collapsing constructions as
cases, each with the same output before it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Sources.FreshNamesAllTraces

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH.Dh

/-- Tamarin's Diffie–Hellman theory, before the model's equations are layered on. -/
abbrev dhR : RTheory protocolSig.toGTermSignature := Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols

/-! ## The source of a fresh name

The frontend registers the exposure analysis of the model's fresh names as a graph source over
every trace (`registry_exposureGraphSource`, `Frontend.emitTheoryExposureSource`), with the open
table of the theory and the model's equations.  The table is the analysis's result, written out
as data and checked by the kernel against the analysis (`registry_exposureTable_valid`); its
certificate is `graphSource_extendsOn_theoryNorm`, from the theory's layer-atom law alone
(`registry_exposureGraphSource_extendsOn`). -/

section FreshSource

open Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

/-- **The analysis's result**, for each rule that draws a fresh name: the outputs through which the
name can reach the attacker.  `Register_key`'s key only through `Corrupt_Ltk`'s output (`pk(~k)`
hides it); Alice's and Bob's session identifiers through none; Alice's and Bob's exponents through
their own outputs, since the table opens the exponent of `exp`. -/
def table : List (ExposureEntry protocolSig) :=
  [⟨.name Register_key, [(Corrupt_Ltk, .mvar ⟨1⟩)]⟩,
   ⟨.name Alice_init, []⟩,
   ⟨.name Alice_send, [(Alice_send, .mvar ⟨5⟩), (Alice_recvAndSend, .mvar ⟨5⟩)]⟩,
   ⟨.name Bob_init, []⟩,
   ⟨.name Bob_recvAndSend, [(Bob_recvAndSend, .mvar ⟨5⟩)]⟩]

/-- The frontend's table is this one. -/
example : registry_exposureTable = table := rfl

/-- The frontend emits with it the protocol fact positions each entry's analysis followed, the
clean positions of its rule, at which the kernel checked the table when the model was read
(`registry_exposureTable_valid`, by `tableValidAt`), without computing them again. -/
example : registry_exposureFollowed = table.map fun e =>
    cleanPositions registry_exposureArgwise registry_exposureOpen [] e.target registry.rules := by
  decide +kernel

/-- The check needs the positions closed: following the key's position of `!Sk` too, which
`Register_key` fills with the key it draws, fails it. -/
example : tableValidAt registry_exposureArgwise registry_exposureOpen [] registry.rules
    registry_exposureTable (registry_exposureFollowed.map ((.«Sk», 1) :: ·)) = false := by
  decide +kernel

/-- **The source**: at `KU(?0)` where the context pins `?0` as a name a protocol rule drew, a step
that can log the name (a `coerce`, or a construction of a symbol at which a normal form can be a
name) with a terminal site of the rule's entry before it. -/
abbrev freshSource : GraphSource protocolSig := registry_exposureGraphSource

/-- It is the source of the open table of the theory and the model's equations, with the data of
its cases written out (`registry_exposureTable_data`). -/
example : freshSource = theoryGraphSourceD registry dhR equationRules registry_exposureTable
    registry_exposureTable_data registry_exposureTable_data_eq := rfl


/-! ### Its cases -/

private def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- A step of `rule`, whose parameters are `?0`, `?1`, …, at `#0`, and `KU(?k)` at `#1`. -/
private def ctxAt (rule : GLawfulProtocolRule protocolSig) (k : Nat) : Ctx protocolSig :=
  [.node ⟨0⟩ (Node.ofSubst rule fun x => .metaVar x), Constraint.observed (.KU (mv k)) ⟨1⟩]

/-- The cases at `KU(?k)` logged at `#1`. -/
private def casesAt (rule : GLawfulProtocolRule protocolSig) (k : Nat) :
    Option (List (Supply × Ctx protocolSig)) :=
  graphActionCases? registry [freshSource] (Supply.ofCtx (ctxAt rule k)) (ctxAt rule k) ⟨1⟩
    (.KU (mv k))

/-- The rules of the nodes a case adds, in order. -/
private def caseRules (rule : GLawfulProtocolRule protocolSig) (k : Nat) :
    Option (List (List String)) :=
  (casesAt rule k).map fun cs => cs.map fun c =>
    (c.2.take (c.2.length - (ctxAt rule k).length)).filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- At `Register_key`'s key: a `coerce` or a construction of `exp`, `*` or `inv` logs it, and
-- `Corrupt_Ltk` output it before.  `verify`'s construction is no case: its normal form is never a
-- name.
#guard caseRules Register_key 0 == some [["coerce", "Corrupt_Ltk"], ["ku_exp", "Corrupt_Ltk"],
  ["ku_mult", "Corrupt_Ltk"], ["ku_inv", "Corrupt_Ltk"]]

-- At Alice's exponent: her own two outputs, `'g'^~x` and her signed message, which carries it.
#guard caseRules Alice_send 5 == some [["coerce", "Alice_send", "fr"],
  ["coerce", "Alice_recvAndSend", "isend"], ["ku_exp", "Alice_send", "fr"],
  ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_mult", "Alice_send", "fr"],
  ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_inv", "Alice_send", "fr"],
  ["ku_inv", "Alice_recvAndSend", "isend"]]

-- At Alice's session identifier: no output, so no case, and the goal is closed.
#guard caseRules Alice_init 0 == some []

-- At a term the context does not pin as a name a rule drew (`Register_key`'s public name), the
-- source declines, and the rules solve the goal.
#guard caseRules Register_key 1 == none

end FreshSource

/-! ## The sources of the protocol symbols

The same analysis, with a protocol symbol as its target, says through which outputs an application
of the symbol can reach the attacker.  The frontend runs it for every protocol symbol at which the
carrier is argument-wise, of at least one argument, but `pair`, and registers one graph source per
symbol next to the source of fresh names (`registry_headSources`); the kernel checks the table at
the positions the analysis followed (`registry_headTable_valid`), and the certificate is
`headGraphSources_extendsOn_theoryNorm` (`registry_headSources_extendsOn`). -/

section HeadSources

open Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

/-- **The analysis's result**, per symbol: the attacker's construction of it, and the outputs
through which an application of it can reach the attacker.  A signature is the one Alice or Bob
sends; `pk(~k)` the one `Register_key` publishes; a message of the signed format is inside Alice's
or Bob's signature, whose message the table opens (`verify` and the projections give it back).
The frontend leaves out the Diffie–Hellman symbols, at which the carrier is not argument-wise,
`verify`, the head of an equation, `true`, of no argument, and `pair`. -/
example : registry_headTable.map (fun e => (e.target.head?, e.sites.map (·.1.rule.name))) =
    [(some Fun.sign, ["ku_sign", "Alice_recvAndSend", "Bob_recvAndSend"]),
     (some Fun.pk, ["ku_pk", "Register_key"]),
     (some Fun.format, ["ku_format", "Alice_recvAndSend", "Bob_recvAndSend"])] := by
  decide

/-- The sources are the analysis's, one per entry, with the heads of ground equations as the
symbols that do not collapse. -/
example : registry_headSources = theoryHeadSourcesD registry dhR equationRules registry_headTable
    registry_headTable_data registry_headTable_data_eq :=
  rfl

/-- They are the model's graph sources over every trace, after the source of fresh names, which
`certify_all_traces` reads. -/
example : DefaultGraphSources.sources (registry := registry) =
    registry_exposureGraphSource :: registry_headSources := rfl

/-- The cases at `KU(t)`, logged at `#0`, of the sources of the protocol symbols. -/
private def headCaseRules (t : protocolSig.GTermPattern) : Option (List (List String)) :=
  let ctx : Ctx protocolSig := [Constraint.observed (.KU t) ⟨0⟩]
  (graphActionCases? registry registry_headSources (Supply.ofCtx ctx) ctx ⟨0⟩ (.KU t)).map
    fun cs => cs.map fun c => (c.2.take (c.2.length - 1)).filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- At a signature Bob would accept: a step that logs it (a `coerce`, or a construction of `exp`,
-- `*` or `inv`, whose normal form can be a signature) with Alice's or Bob's signed output before
-- it; or the attacker's construction of it, at the goal or before it.
#guard headCaseRules (.func Fun.sign [.func Fun.format [.const "1", mv 1, mv 2, mv 3, mv 4], mv 0]) ==
  some [["coerce", "Alice_recvAndSend", "isend"], ["coerce", "Bob_recvAndSend", "fr", "isend"],
    ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_exp", "Bob_recvAndSend", "fr", "isend"],
    ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_mult", "Bob_recvAndSend", "fr", "isend"],
    ["ku_inv", "Alice_recvAndSend", "isend"], ["ku_inv", "Bob_recvAndSend", "fr", "isend"],
    ["ku_sign"], ["ku_sign"]]

-- At a public key: `Register_key`'s output, or the attacker's construction.
#guard headCaseRules (.func Fun.pk [mv 0]) == some [["coerce", "Register_key", "fr"],
  ["ku_exp", "Register_key", "fr"], ["ku_mult", "Register_key", "fr"],
  ["ku_inv", "Register_key", "fr"], ["ku_pk"], ["ku_pk"]]

-- At a term headed by no symbol of the table, the sources decline.
#guard headCaseRules (mv 0) == none

end HeadSources

/-! ## Agreement, over every trace

The four agreement lemmas as the reader states them (`Dh.Lemmas`): against the textbook attacker,
modulo every equation of the file, over every trace.  `Examples/DH/Lemmas.lean` proves them by
`certify` over the traces the built-in criteria keep; here `certify_all_traces` proves them with no
criteria, from the frontend's sources alone: the search follows a party's commit back to the
signature it received; the source of `sign` splits it into the other party's output and the
attacker's construction, which needs the signing key; and the source of a fresh name gives that
key's one way out, `Corrupt_Ltk`'s output, before the attacker knew it, whose `Corrupt` event the
lemma's conclusion has. -/

section Agreement

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- **`lemma ni_agreement_init`, over every trace**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> (Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify_all_traces

/-- **`lemma i_agreement_init`, over every trace**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> ((Ex #j. Running('I', 'R', <A, B, x>)@j)
            & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify_all_traces

/-- **`lemma ni_agreement_resp`, over every trace**:

    All A B x #i. Commit('R', 'I', <A, B, x>)@i
      ==> (Ex #j. Running('R', 'I', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_resp : Lemmas.ni_agreement_resp := by
  certify_all_traces

/-- **`lemma i_agreement_resp`, over every trace**:

    All A B x #i. Commit('R', 'I', <A, B, x>)@i
      ==> ((Ex #j. Running('R', 'I', <A, B, x>)@j)
            & (All #ii. Commit('R', 'I', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_resp : Lemmas.i_agreement_resp := by
  certify_all_traces

section FreshNamesOnly

/-- A file may register other graph sources over every trace in place of the frontend's: here the
source of fresh names alone, with its certificate. -/
local instance (priority := high) : DefaultGraphSources registry :=
  ⟨[registry_exposureGraphSource]⟩

local instance : CertifiedGraphSources registry [registry_exposureGraphSource] :=
  ⟨List.forall_mem_singleton.mpr registry_exposureGraphSource_extendsOn⟩

/-- Without the source of `sign` the search follows the received signature through the
Diffie–Hellman deconstructions of what the attacker knew, with no end, until the fuel runs out. -/
example : Lemmas.ni_agreement_init := by
  fail_if_success certify_all_traces
  exact ni_agreement_init

end FreshNamesOnly

end Agreement

/-! ## Axioms -/

/-- info: 'Tamalean.Metatheory.Exposure.graphSource_extendsOn_theoryOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Tamalean.Metatheory.Exposure.graphSource_extendsOn_theoryOpen

/--
info: 'Tamalean.Metatheory.Exposure.headGraphSources_extendsOn_theoryNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Exposure.headGraphSources_extendsOn_theoryNorm

/-- info: 'Tamalean.Test.Sources.FreshNamesAllTraces.ni_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ni_agreement_init

/-- info: 'Tamalean.Test.Sources.FreshNamesAllTraces.i_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i_agreement_init

/-- info: 'Tamalean.Test.Sources.FreshNamesAllTraces.ni_agreement_resp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ni_agreement_resp

/-- info: 'Tamalean.Test.Sources.FreshNamesAllTraces.i_agreement_resp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i_agreement_resp

end Tamalean.Test.Sources.FreshNamesAllTraces
