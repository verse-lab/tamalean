module

public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model

/-!
# The sources over every trace: fresh names and protocol symbols

The model's graph sources over every trace of its registry, with no redundancy criteria, for
`certify_all_traces` and the step tactics: the exposure analysis (`Exposure.analysis`) with a
fresh name as its target, and with a protocol symbol as its target, as the frontend registers
them for a model it reads (`Frontend.emitTheoryExposureSource`).  The registry here is written by
hand, so this file states the tables and their checks itself, as
`Tamalean/Test/Sources/FreshNamesAllTraces.lean` checks the frontend's for the standard
Diffie–Hellman model.

* **The source of a fresh name** (`freshSource`): through which outputs a name a protocol rule
  drew can reach the attacker: `Register_key`'s key only through `Corrupt_Ltk`'s output (`pk(~k)`
  hides it), a session identifier through none, an exponent through the outputs that carry it.
* **The sources of the protocol symbols** (`headSources`), `sign`, `pk` and `format`: through which
  outputs an application of the symbol can reach the attacker, and the attacker's construction of
  it.  A signature is the one Alice or Bob sends, or the attacker's.

Their certificates over every trace rest on the module's layer-atom law
(`DHModule.rtheory_layerAtomsClosed`) alone (`Exposure.graphSource_extendsOn_theoryOpen`,
`Exposure.headGraphSources_extendsOn_theoryNorm`): no law of the model's carrier of its own,
although the carrier collapses `exp(~n, one)`, `neg(neg(~n))`, `add(~n, zero)`, `mult(~n, one)`
and `gmult(~n, DH_neutral)` to `~n`.  The heads of the theory, at which the carrier is not
argument-wise, have no source of their own; a construction of one of them stays a case of every
source, as a step that can log the goal.

Tamarin's counterpart is the precomputed source of `KU(~t)` with `~t` of sort fresh and of
`KU(f(t1, …, tk))` for every protocol symbol `f` of arity `k > 0` but the implicit `pair`
(`absMsgFacts` in `precomputeSources`, `lib/theory/src/Theory/Constraint/Solver/Sources.hs`,
Tamarin `develop` 4c658fcf lines 437–449), saturated under Tamarin's normal-form conditions; over
every trace there is no such condition, so a construction whose normal form is the goal
(`exp(~n, one)`) stays a case, with the same output before it.
-/

@[expose] public section

namespace Tamalean.Examples.DHModule.Sources

open Tamalean.Core

/-! ## The carrier -/

/-- The module, before the model's equations are layered on. -/
abbrev dhR : RTheory protocolSig.toGTermSignature := Tamalean.Theories.DHModule.rtheory theorySymbols

/-- The module composes with the model's equations. -/
theorem dhR_composable : dhR.Composable := Tamalean.Theories.DHModule.rtheory_composable _

/-- The model's equations are over symbols outside the theory. -/
theorem eq_disjoint : equationRules.DisjointFrom dhR := ⟨by decide, by decide, by decide⟩

/-! ## The source of a fresh name

The exposure analysis of the model, with the open table of the theory and the model's equations,
as a graph source over every trace.  The table is the analysis's result, written out as data and
checked by the kernel against the analysis; its certificate is `graphSource_extendsOn_theoryOpen`,
from the theory's layer-atom law alone. -/

section FreshSource

open Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker

/-- The open table: every argument of a symbol of the theory, and every position on the way of
one of the model's equations to its result. -/
abbrev opn : OpenTable protocolSig := theoryOpen dhR equationRules

/-- The heads the analysis reads as argument-wise: the carrier's, and `verify`, whose positions the
table closes. -/
abbrev argw : protocolSig.FunSym → Bool := groundArgwise dhR equationRules registry.theory.argwise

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

/-- The table is the analysis's: the kernel checks every entry at its target's clean positions. -/
theorem table_valid : table.all (entryValid argw opn [] registry.rules) = true := by
  decide +kernel

/-- **The source**: at `KU(?0)` where the context pins `?0` as a name a protocol rule drew, a step
that can log the name (a `coerce`, or a construction of a symbol at which a normal form can be a
name) with a terminal site of the rule's entry before it. -/
def freshSource : GraphSource protocolSig :=
  theoryGraphSource registry dhR equationRules table

/-- **Its certificate over every trace**, from the module's layer-atom law: no law of the model's
carrier of its own, although the carrier collapses `exp(~n, one)`, `neg(neg(~n))`,
`add(~n, zero)`, `mult(~n, one)` and `gmult(~n, DH_neutral)` to `~n`. -/
theorem freshSource_extendsOn : freshSource.ExtendsOn registry fun _ => True := by
  intro _ hv hn
  exact graphSource_extendsOn_theoryOpen registry dhR equationRules dhR_composable eq_disjoint rfl
    (Tamalean.Theories.DHModule.rtheory_layerAtomsClosed _) (by decide)
    (GRuleRegistry.frFromFresh_of_B (by decide)) (TableValid.of_entryValid table_valid)
    (fun _ => True) hv hn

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

-- At `Register_key`'s key: a `coerce` or a construction of a symbol whose normal form can be a
-- name (`add`, `neg`, `mult`, `exp`, `gmult`), and `Corrupt_Ltk` output it before.  `verify`'s
-- construction is no case: its normal form is never a name.
#guard caseRules Register_key 0 == some [["coerce", "Corrupt_Ltk"], ["ku_add", "Corrupt_Ltk"],
  ["ku_neg", "Corrupt_Ltk"], ["ku_mult", "Corrupt_Ltk"], ["ku_exp", "Corrupt_Ltk"],
  ["ku_gmult", "Corrupt_Ltk"]]

-- At Alice's exponent: her own two outputs, `'g'^~x` and her signed message, which carries it.
#guard caseRules Alice_send 5 == some [["coerce", "Alice_send", "fr"],
  ["coerce", "Alice_recvAndSend", "isend"], ["ku_add", "Alice_send", "fr"],
  ["ku_add", "Alice_recvAndSend", "isend"], ["ku_neg", "Alice_send", "fr"],
  ["ku_neg", "Alice_recvAndSend", "isend"], ["ku_mult", "Alice_send", "fr"],
  ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_exp", "Alice_send", "fr"],
  ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_gmult", "Alice_send", "fr"],
  ["ku_gmult", "Alice_recvAndSend", "isend"]]

-- At Alice's session identifier: no output, so no case, and the goal is closed.
#guard caseRules Alice_init 0 == some []

-- At a term the context does not pin as a name a rule drew (`Register_key`'s public name), the
-- source declines, and the rules solve the goal.
#guard caseRules Register_key 1 == none

end FreshSource

/-! ## The sources of the protocol symbols

The same analysis, with a protocol symbol as its target: for every symbol of at least one argument
at which the carrier is argument-wise, but `pair`, the outputs through which an application of it
can reach the attacker, and the attacker's construction of it.  The table is the analysis's
result, written out as data and checked by the kernel against the analysis; its certificate is
`headGraphSources_extendsOn_theoryNorm`, from the theory's layer-atom law alone. -/

section HeadSources

open Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker

/-- The symbols the analysis takes as targets, as the frontend chooses them: those at which the
carrier is argument-wise, of at least one argument, but `pair`.  The module's symbols, `verify`,
the head of an equation, and the constants are left out. -/
abbrev headKeep : protocolSig.FunSym → Bool := fun f =>
  destrOpaque dhR equationRules f && protocolSig.funArity f != 0 &&
    protocolSig.funName f != "pair"

/-- **The analysis's result**, per symbol: the attacker's construction of it, and the outputs
through which an application of it can reach the attacker.  A signature is the one Alice or Bob
sends; `pk(~k)` the one `Register_key` publishes; a message of the signed format is inside Alice's
or Bob's signature, whose message the table opens (`verify` and the projections give it back). -/
def headTable : List (ExposureEntry protocolSig) :=
  [⟨.head .sign, [(AttackerRules.kuApplyLawful protocolSig .sign,
      .ku (.func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩])),
    (Alice_recvAndSend, .out (.func .sign [.func .format [.const "1", .metaVar ⟨1⟩, .metaVar ⟨2⟩,
      .metaVar ⟨6⟩, .func .exp [.const "g", .metaVar ⟨5⟩]], .metaVar ⟨3⟩])),
    (Bob_recvAndSend, .out (.func .sign [.func .format [.const "0", .metaVar ⟨1⟩, .metaVar ⟨2⟩,
      .metaVar ⟨6⟩, .func .exp [.const "g", .metaVar ⟨5⟩]], .metaVar ⟨3⟩]))]⟩,
   ⟨.head .pk, [(AttackerRules.kuApplyLawful protocolSig .pk, .ku (.func .pk [.metaVar ⟨0⟩])),
    (Register_key, .out (.func .pk [.metaVar ⟨0⟩]))]⟩,
   ⟨.head .format, [(AttackerRules.kuApplyLawful protocolSig .format,
      .ku (.func .format [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩])),
    (Alice_recvAndSend, .out (.func .format [.const "1", .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨6⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩]])),
    (Bob_recvAndSend, .out (.func .format [.const "0", .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨6⟩,
      .func .exp [.const "g", .metaVar ⟨5⟩]]))]⟩]

/-- Its targets are the symbols `headKeep` keeps. -/
example : headTable.map (·.target.head?) = (protocolSig.funSymbols.filter headKeep).map some := by
  decide

/-- The table is the analysis's: the kernel checks every entry at its target's clean positions. -/
theorem headTable_valid : headTable.all (entryValid argw opn [] registry.rules) = true := by
  decide +kernel

/-- Every target is a symbol at which the carrier is argument-wise. -/
theorem headTable_argwise : headsArgwiseB (destrOpaque dhR equationRules) headTable = true := by
  decide

/-- **The sources**: at `KU(f(?0, …, ?k-1))`, a step that can log the goal (a `coerce`, or a
construction of a symbol at which a normal form can be an application of `f`) with an output of
the symbol's entry before it, or the attacker's construction of it. -/
def headSources : List (GraphSource protocolSig) :=
  theoryHeadSources registry dhR equationRules headTable

/-- **Their certificate over every trace**, from the module's layer-atom law. -/
theorem headSources_extendsOn : ∀ g ∈ headSources, g.ExtendsOn registry fun _ => True :=
  headGraphSources_extendsOn_theoryNorm registry dhR equationRules dhR_composable eq_disjoint rfl
    rfl (Tamalean.Theories.DHModule.rtheory_layerAtomsClosed _) (by decide) headTable_argwise
    (TableValid.of_entryValid headTable_valid) _

/-! ### Their cases -/

/-- The cases at `KU(t)`, logged at `#0`, of the sources of the protocol symbols. -/
private def headCaseRules (t : protocolSig.GTermPattern) : Option (List (List String)) :=
  let ctx : Ctx protocolSig := [Constraint.observed (.KU t) ⟨0⟩]
  (graphActionCases? registry headSources (Supply.ofCtx ctx) ctx ⟨0⟩ (.KU t)).map
    fun cs => cs.map fun c => (c.2.take (c.2.length - 1)).filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- At a signature Alice would accept: a step that logs it (a `coerce`, or a construction of a
-- symbol of the module, whose normal form can be a signature) with Alice's or Bob's signed output
-- before it; or the attacker's construction of it, at the goal or before it.
#guard headCaseRules (.func .sign [.func .format [.const "0", mv 1, mv 2, mv 3, mv 4], mv 0]) ==
  some [["coerce", "Alice_recvAndSend", "isend"], ["coerce", "Bob_recvAndSend", "fr", "isend"],
    ["ku_add", "Alice_recvAndSend", "isend"], ["ku_add", "Bob_recvAndSend", "fr", "isend"],
    ["ku_neg", "Alice_recvAndSend", "isend"], ["ku_neg", "Bob_recvAndSend", "fr", "isend"],
    ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_mult", "Bob_recvAndSend", "fr", "isend"],
    ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_exp", "Bob_recvAndSend", "fr", "isend"],
    ["ku_gmult", "Alice_recvAndSend", "isend"], ["ku_gmult", "Bob_recvAndSend", "fr", "isend"],
    ["ku_sign"], ["ku_sign"]]

-- At a public key: `Register_key`'s output, or the attacker's construction.
#guard headCaseRules (.func .pk [mv 0]) == some [["coerce", "Register_key", "fr"],
  ["ku_add", "Register_key", "fr"], ["ku_neg", "Register_key", "fr"],
  ["ku_mult", "Register_key", "fr"], ["ku_exp", "Register_key", "fr"],
  ["ku_gmult", "Register_key", "fr"], ["ku_pk"], ["ku_pk"]]

-- At a term headed by no symbol of the table, the sources decline.
#guard headCaseRules (mv 0) == none

end HeadSources

/-! ## The model's graph sources over every trace -/

open Tamalean.Core.Refutation.Checker in
/-- The sources `certify_all_traces` reads: the source of fresh names, then those of the protocol
symbols. -/
instance : DefaultGraphSources registry := ⟨freshSource :: headSources⟩

open Tamalean.Core.Refutation.Checker in
instance : CertifiedGraphSources registry (freshSource :: headSources) :=
  ⟨fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · intro _ hv hn; exact freshSource_extendsOn hv hn
    · exact headSources_extendsOn g hg⟩

end Tamalean.Examples.DHModule.Sources
