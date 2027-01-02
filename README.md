# Tamalean

[![CI Status](https://github.com/verse-lab/tamalean/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/verse-lab/tamalean/actions/workflows/lean_action_ci.yml?query=branch%3Amain)
[![Nightly Status](https://github.com/verse-lab/tamalean/actions/workflows/nightly.yml/badge.svg?branch=main)](https://github.com/verse-lab/tamalean/actions/workflows/nightly.yml?query=branch%3Amain)

Tamalean is a Lean 4 library that verifies security protocols modelled in
[Tamarin](https://tamarin-prover.com) with foundational proofs. It reads a Tamarin model, either
from its `.spthy` file or written inside Lean, and states each lemma as a Lean proposition over all
traces of the protocol. The tactic `certify` then proves the lemma: an untrusted search finds a
proof plan, and a plan checker whose soundness is proved in Lean checks the plan in the kernel.
When the search finds an attack instead, the kernel checks the attack trace, and `certify` prints
it.

## How to cite

If you use Tamalean, please cite it as follows.

```bibtex
@misc{tamalean,
  author = {Linard Arquint and Yueyang Feng and Vasilii Nesterov and Ilya Sergey},
  title  = {Tamalean: Foundational Automation for Security Proofs},
  year   = {2026},
  url    = {https://www.linardarquint.com/assets/publications/tamalean26.pdf}
}
```

## Installation

Tamalean builds with the Lean toolchain that `lean-toolchain` names,
`leanprover/lean4:v4.38.0-rc2`. Install [elan](https://github.com/leanprover/elan), and it picks
that toolchain up. The only direct dependency is Mathlib at the tag `v4.38.0-rc2` (see
`lakefile.toml`), which brings Batteries, Aesop, Qq, ProofWidgets and its other dependencies.
The engine library, `Tamalean.Engine`, uses only Lean and ProofWidgets; the proof library
`Tamalean.Metatheory` and the other libraries but `Tamalean.Spec.Model` use Mathlib.

```bash
lake exe cache get   # download Mathlib's build instead of building it
lake build           # the libraries and the examples, except WireGuard
lake test            # the tests
```

`lake test` builds the test library `Tamalean.Test`; a test passes when its module compiles,
its `#guard_msgs` checks included. The WireGuard example takes about eight minutes, so
`lake build` leaves it out; build it with `lake build Tamalean.Examples.Native.WireGuard`. CI
builds it once a night.

The engine is compiled to native code, so `certify` runs its search natively wherever the library
is loaded: in `lake build`, `lake lean` and the editor. Plain `lake env lean` does not load it and
interprets the search.

### Depending on Tamalean

Add Tamalean to the `lakefile.toml` of your project, and use the same `lean-toolchain`:

```toml
[[require]]
name = "tamalean"
git = "https://github.com/verse-lab/tamalean"
rev = "main"
```

Then `import Tamalean`, which brings the front ends, the tactics and the equational builtins
(`diffie-hellman`, `xor`, `multiset`, `diffie-hellman-additive` and
`additive-homomorphic-encryption`). In a file of Lean's module
system (one that starts with `module`), also `meta import` it, as the files under
`Tamalean/Examples` do: the front ends and `certify` run the model's definitions while Lean
elaborates the file.

Two settings of Tamalean's own `lakefile.toml` help a project with models too:

- Lake does not see a file that `tamarin_theory_file` reads. Declare the file as an
  `[[input_file]]` and list it in the library's `needs`, as Tamalean does for `dh.spthy`, so
  that a change to the file rebuilds the library.
- With `leanOptions = { weak.tamalean.searchCompiled = true }`, the tactics fail before they
  search when the search would run interpreted code, as they do in Tamalean's example
  libraries but `Tamalean.Examples.HEncMonoid`.

## Importing a Tamarin model

**From a `.spthy` file.** The command `tamarin_theory_file` reads a Tamarin file, with a path
relative to the Lean file (`Tamalean/Examples/DH/Model.lean`):

```lean
tamarin_theory_file "dh.spthy" restating_non_redundant [types]
```

It defines the model in a namespace named after the theory (`Dh` for `theory Dh`): the signature,
the rules, the registry `registry`, which holds the attacker's rules and the protocol's, the model's
equations (`ModuloTheory registry`), the normalizer the prover computes with
(`RegistryCarrier registry`, which no statement over `model` reads), the model's redundancy criteria
and source tables, and one proposition per lemma, `Dh.Lemmas.<name>`. An all-traces lemma that no
clause of the command names (below) becomes the
specification's statement `model.Holds φ` (`Tamalean/Spec/Statements.lean`): the formula holds on
every trace of the model, against the textbook attacker, modulo the model's equations. Such an
exists-trace lemma becomes `model.Sat ψ`. In a theory with restrictions, the model's traces are
those the restrictions admit, and each restriction is `Dh.Restrictions.<name>`. The tactics take a
lemma of the model through its bridge (`Dh.model_holds_iff`, `Dh.model_sat_iff`) to the statement
over the normalized traces of `registry` they prove, `TraceFormula.Holds registry φ`
(`TraceFormula.Holds registry (φ.restricted restrictions)` under restrictions).

**Inside Lean.** The command `tamarin_theory … end` takes Tamarin's syntax for builtins,
functions, equations and rules, and defines the same things. Lemmas are then stated as
`model.Holds (tamarinFormula …)`, in Tamarin's formula syntax
(`Tamalean/Test/Search/ProvenanceMoves.lean`):

```lean
tamarin_theory PairEcho
functions: h/1
rule Gen: [ Fr(~n) ] --[ Secret(~n) ]-> [ Out(h(~n)) ]
rule Echo: [ In(<y, z>) ] --> [ Out(y) ]
end
```

```lean
namespace P
open PairEcho
theorem secrecy :
    model.Holds (tamarinFormula All n #i. Secret(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify
end P
```

`Tamalean/Examples/Minimal/MinimalPSK.lean` writes a whole protocol this way.

**Addition in the exponent.** Besides Tamarin's builtins, both front ends know
`builtins: diffie-hellman-additive`. It is Diffie–Hellman with addition in the exponent (no Tamarin
builtin) and a product of group elements: the module of group elements over the ring of exponents,
without inverses of exponents, so that `'g'^add(x, y) = 'g'^x · 'g'^y`. Exponents are written with
`add(…)`, `-` (or `neg(…)`), `DH_zero`, `*` and `one`, and the product of group elements with `·` (or
`gmult(…)`; the `.spthy` reader has no `-` and no `·`); `+` stays multiset union.
Tamarin has no such builtin, so a `.spthy` file with it does
not load in Tamarin. A model over it gets the built-in criteria through its table's parts, as every
theory described by a table does, or those up to the commutative criterion where only fresh names'
check fails, which the frontend says in an info. Its lemmas are
stated against the textbook attacker, as every model's are, and `certify` searches the traces the
criteria keep
([LIMITATIONS.md, §7.3](LIMITATIONS.md#73-the-module-as-a-builtin)).

**Additively homomorphic encryption.** Both front ends also know
`builtins: additive-homomorphic-encryption` (no Tamarin builtin): public-key encryption
`henc(m, hpk(k))` with decryption `hdec`, whose ciphertexts (`hadd`, `hneg`, `hzero`) and plaintexts
(`padd`, `pneg`, `pzero`) form abelian groups, with `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`.
Its symbols are written as applications. A model over it gets what one over
`diffie-hellman-additive` gets, but for the ring's cancellation and the tables of variants: its
table's slices, through its group whose atoms merge, give it the built-in criteria (the exempt slice
where their declaration fails)
([LIMITATIONS.md, §7.5](LIMITATIONS.md#75-additively-homomorphic-encryption-as-a-builtin)).

**What the front ends reject.** Both front ends report an error at the place it occurs, and never
skip a part of a model silently. They reject a lemma or restriction that is not guarded as Tamarin
requires, an action or function applied to the wrong number of arguments, a sort marker on a
variable of an equation, a builtin's function name or operator in an equation, and an equation
that is neither a destructor equation nor a ground equation. They warn of a rule variable that no
premise binds, and of an `Fr` premise whose term is no variable, as Tamarin's wellformedness check
does. Both read special fact names in any capitalization, a rule's `let` block and quoted names
as Tamarin does. The `.spthy` reader also rejects what it cannot represent: diff mode and
equivalence lemmas, `last`, predicates, macros, processes, the nat sort, a lemma that quantifies
over fresh or public names or applies a destructor, a lemma that mentions `KU` or `KD` and that no
clause of the command names (below), `rule (modulo AC)`, a builtin Tamalean lacks, and
`#include`. It skips proof scripts. The guidance a model gives Tamarin's proof search
(`heuristic:`, `tactic:`, `heuristic=…`, the marks `[+]` and `[-]`) is skipped: the search does
not follow it. `certify_theory` follows the attributes `sources` and `use_induction`
(below); by hand, prove a sources lemma with `certify by_induction` and refine the source table
with it (below). It reads `x.1` as a variable other than `x`, as Tamarin does; inside Lean, `x.1`
is an error. The full list is in
[LIMITATIONS.md, §5](LIMITATIONS.md#5-the-front-ends-and-the-property-dsl), and the supported
equational theories are in [§7](LIMITATIONS.md#7-term-theory-and-rewrite-semantics).

## Proving lemmas automatically

`certify` proves a lemma with no further input. It reads the model's source tables, which the
front end computes and certifies, so a proof needs no hand-written sources
(`Tamalean/Examples/DH/Lemmas.lean`):

```lean
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify
```

The search runs over the traces that the model's redundancy criteria keep, against the split
attacker that Tamarin's implementation uses (`KU` and `KD`), and proved bridges carry the result
to every trace and to the textbook attacker. The full syntax is
`certify [by_induction] [fuel] [using S] [with L] [with_nonredundant L] [ranked_by h]`.

**Fuel.** The fuel bounds the number of proof steps along each path of the search (26 by
default). When it runs out, `certify` reports the path and the next step it would take; raise it
as in `Tamalean/Examples/DH/Lemmas.lean`:

```lean
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify 60
```

**Reusing lemmas.** `with [L₁, …]` seeds proved lemmas into the search, which instantiates them
where an action matches their guard, as Tamarin reuses `[reuse]` lemmas
(`Tamalean/Test/Reuse/Lemmas.lean`):

```lean
/-- Nonce secrecy, ready to be seeded. -/
def secrecy : ReusableLemma registry :=
  ReusableLemma.ofHolds
    ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp
      CertifiedProofs.nonce_secrecy)

/-- A leaked secret implies a reveal, from nonce secrecy alone. -/
theorem leak_needs_reveal :
    model.Holds (tamarinFormula
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r) := by
  certify with [secrecy]
```

`with_nonredundant [L]` seeds lemmas that hold only on the traces the criteria keep, such as a
lemma about `KU`. A proof reuses exactly the lemmas of its `with` clause. For a `.spthy` lemma `l`,
`certify with NAME.Lemmas.l.reused` is Tamarin's choice: the reader lists there the all-traces
`[reuse]` lemmas before `l` (minus those `l` hides; a restated lemma, below, is in no such list and
has none), and the clause takes each with the theorem
that proves it.

**Ranking.** The search takes its moves in the order of a heuristic. The default is Tamarin's
smart ranking; a model can declare its own (a `DefaultHeuristic` instance; WireGuard ports its
Tamarin oracle in `Tamalean/Examples/Native/WireGuard/Oracle.lean`), and `ranked_by` overrides it for
one call (`Tamalean/Test/Search/Heuristics.lean`):

```lean
open Wrap in
example : TraceFormula.Holds registry
    (tamarinFormula All m #i. Secret(m) @ #i ==> not (Ex #j. K(m) @ #j)) := by
  certify ranked_by .fewestCases
```

The order changes which plan the search finds and how much fuel it needs, not what is proved.

**Attacks and exists-trace lemmas.** When the search fails on a false lemma, `certify` builds a
trace from the leaf it stopped at, has the kernel check that the trace is valid and violates the
lemma, and prints it (`Tamalean/Test/Search/AttackExtraction.lean`):

```lean
example : model.Holds (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
    ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify
```

```text
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
```

The same mechanism proves an exists-trace lemma, or the negation of a false lemma, by a trace
the kernel checks: for such a goal, `certify` is all you write. A trace written by hand is
checked with `witness w`. When the search fails on other grounds, `certify` reports the most
telling dead end: the path to it, the leaf drawn as a graph, and why the search stopped there.

**Lemmas outside the completeness statements.** For a model and a lemma inside their scope, the
completeness statements prove, modulo gaps, that `certify` ends in a proof, an attack or out of fuel
([LIMITATIONS.md, §6.1](LIMITATIONS.md#61-the-completeness-statements-and-their-gaps)). Before it
searches, `certify` checks the lemma against that scope and warns where it lies outside
(`Tamalean/Test/Reuse/LemmasXor.lean`):

```text
warning: certify: the lemma `create_unique_xor` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?1` in `∃ ?1 #0 #1. Create(?0) @ #0 ∧ Create(xor(?0, xor(?1, ?1))) @ #1 ∧ #0 ≠ #1`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
```

**Induction.** `certify by_induction` proves a lemma by Tamarin's trace induction: it refutes the
step case, in which the lemma holds before the last position of a shortest violating trace. A
conjunction at the top is proved by mutual induction. `Tamalean/Examples/DH/Types.lean` proves
the sources lemma of `dh.spthy` so, then refines the model's source table with it, as Tamarin
refines its sources. The lemma mentions `KU`, so the command that reads the file names its layer,
the non-redundant traces (below):

```lean
tamarin_theory_file "dh.spthy" restating_non_redundant [types]

theorem types : Lemmas.types := by
  certify by_induction
```

```lean
source_table with [types]
```

**Lemmas about `KU`.** A lemma that mentions `KU`, the attacker's knowledge, is read differently
over all traces and over the non-redundant traces where Tamarin reads it. `certify` refuses such
an all-traces lemma over all traces. State it over the non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`, as `types` above), or prove it
over all traces with `certify_all_traces`, which runs the same search without the redundancy
criteria and builds no attack, or by hand from `refute_enter`
([LIMITATIONS.md, §8](LIMITATIONS.md#8-lemmas-that-mention-ku-and-redundancy-criteria)).
The `.spthy` reader states no lemma that mentions `KU` or `KD` against the textbook attacker. The
command that reads the file names the layer of each such lemma: `restating_non_redundant [l]`
states `l` over the model's non-redundant traces, Tamarin's reading, and `restating [l]` over every
trace of the registry's attacker. A lemma on `KU` or `KD` that no clause names is an error, which
offers both clauses as one-click rewrites of the command:

```lean
tamarin_theory_file "dh.spthy" restating_non_redundant [types]
tamarin_theory_file "chain_origin.spthy" restating [got_origin]
```

`KD` is the attacker's knowledge as a deconstruction concludes it, which no rule logs as an action,
as in Tamarin, so the reader reads `KD(t) @ #i` as false.

**A whole file.** `certify_theory NAME` proves the lemmas of a file as `tamarin-prover --prove`
does: the `[sources]` lemmas by induction, the source table they refine, then the other lemmas in
the order of the file, by induction where they have `[use_induction]`, each with the lemmas Tamarin
reuses (a restated lemma with none).
It offers the commands it runs as "Try this", and runs exactly those, so every reused
lemma is in a written `with` list. A lemma it does not prove is a failed theorem, as one written
by hand: `certify`'s error says why, and a later lemma that reuses it is still proved, with it, as
Tamarin reuses a `[reuse]` lemma whatever the outcome of its proof. A number gives every
`certify` that fuel (`Tamalean/Test/Spthy/CertifyTheory.lean`):

```lean
tamarin_theory_file "spthy/theory_commands_restricted.spthy"
certify_theory TheoryCommandsRestricted
-- Try this:
namespace TheoryCommandsRestricted.Proofs
theorem loop_started : Lemmas.loop_started := by
  certify by_induction
source_table with [loop_started]
theorem stop_started : Lemmas.stop_started := by
  certify with [Lemmas.loop_started]
end TheoryCommandsRestricted.Proofs
```

## Proving lemmas interactively

The step tactics build a proof one step at a time. Each is one step of the search: its move, then
the search's simplification of every case, so that what is left is a choice. Each reduction is one
of the verified checker, so a step tactic adds nothing to what the proof trusts.

| Tactic | What it does |
|---|---|
| `refute_enter` | turns the goal into its refutation: the lemma's negation as constraints, simplified (`by_induction`: its step cases) |
| `step_case k of L`, `step_cases [h₁, …]` | states step case `k` of the lemma `L`, the type of a theorem of its own that `refute_enter` enters; proves `L` from one such theorem per step case |
| `chase` | takes the search's next step; `chase F [#t [l]]` solves the premise named `F` (of the step at `#t`, its `l`-th) |
| `origin A [#t]` | finds the step that logged the action named `A` (at `#t`) |
| `collide n` | identifies the steps that consume `Fr(?n)`, and the steps of `fr` that generate `?n` |
| `saturate`, `close_suffix` | closes the leaf if the search's saturation steps reach a contradiction |
| `rstep r`, `rstep_raw r`, `rclose` | applies the reduction `r`, then the simplification (`rstep_raw`: `r` alone); closes the leaf by a closer |
| `refute [fuel]` | runs the search from this leaf and leaves the leaves it cannot close |
| `certify_leaf` | finishes the leaf as `certify` finishes a lemma |
| `visualize`, `steps?` | show the leaf's constraint graph, and every applicable step as a clickable suggestion |
| `check plan`, `check_open_partial plan` | check a plan written by hand; the second tries `omega` and `grind` on the leaves no closer closes, and hands back the rest |
| `witness w` | proves an exists-trace lemma, or an attack, by a trace written by hand |

The command `tamarin_panel` shows the graph and the applicable steps for every goal of a file in
the infoview, and what each step simplified (`trace.tamalean.step`). A short session on MinimalPSK's nonce secrecy
(`Tamalean/Examples/Minimal/TacticShowcase.lean`):

```lean
theorem nonce_secrecy_guided : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter -- splits `K(s) ∧ no-escape` and opens the knowledge witness `∃j. K(s)@j`
  origin K     -- the `K` observation was sent: `isend` took `KU(s)`
  origin Secret -- who emitted `Secret`?  b2Send | a2Receive
  · -- responder (`b2Send`)
    chase St_R_1  -- its state came from `r1Receive`, whose setup came from `initB`, whose key
                  -- came from `registerPsk`: one case of the table of premise goals
    origin KU #8  -- the step closes the case of a responder's output
    · certify_leaf -- an initiator's output
    · certify_leaf -- the attacker built it, and the step split the pair: it knows the key
  · -- initiator (`a2Receive`)
    certify_leaf
```

Where a name is ambiguous, the tactic fails and lists the candidates, each named by its time point
(`origin KU #8` above).

**By hand over every trace.** A lemma the bridge to the non-redundant traces does not take (it
mentions `KU`, or the model has no redundancy criteria) is entered by `refute_enter` over every
trace, which it says in an info line; `refute_enter all_traces` does so for any lemma over every
trace. The steps then work without criteria, read only the sources certified over every trace, and
seed only lemmas that hold on every trace. A leaf the search's closers do not decide is closed by
the simplification of the step that follows (`Tamalean/Test/Tactics/AllTracesByHand.lean`, on
`dh.spthy`):

```lean
theorem half_key_once : TraceFormula.Holds Dh.registry halfKeyOnce := by
  refute_enter all_traces
  origin OUT_BOB #0
  origin OUT_BOB #1 -- `'g'^~y₁ = 'g'^~y₂`: one nonce, so one step
```

## Configuring plan checking

The option `tamalean.check` says who checks the plan or the trace that the search returns:

| Value | What happens | What the proof trusts |
|---|---|---|
| `"kernel"` (default) | the search drops the steps of the plan that the rest of it does not need, and the kernel checks the plan, in pieces where it is large, and the trace | the Lean kernel and its axioms |
| `"native"` | compiled code checks the plan and the trace, as `native_decide` does: under `tamalean.settle "slice"` the settled plan in pieces with their frames, under `"off"` the plan as the search found it | also the Lean compiler, through the axiom `native_decide` adds for each use, which `#print axioms` lists |
| `"none"` | nothing checks them: the goal is closed with `sorry`, and Lean warns that the declaration uses `sorry` | nothing: it proves nothing |

The option applies wherever a goal is closed by what the search found: `certify`,
`certify_all_traces`, `certify_leaf`, and the steps that close a leaf by a search. It also applies
to each step of the step tactics (`rstep`, `rstep_raw`, `chase`, `origin`, `collide`, `refute`, and
the simplification `refute_enter` takes after its entry) and to each entry's plan in the tables
`source_table` emits. A plan written by hand (`check`, `check_open_partial`), `refute_enter`'s
entry and `witness` are checked by the kernel in every mode. The modes let one
measure each part of the work: with `set_option tamalean.timePhases true`, `certify` logs the
milliseconds of the search, of preparing the plan (dropping steps, encoding, rebuilding it as
terms) and of the check. The theorems that use `"native"` are in `Tamalean/Examples/Native/`, and
only their declarations may depend on the axioms it adds: the option's examples on MinimalPSK, and
the WireGuard example, every proof of which compiled code checks, since the kernel's check of
`forward_secrecy`'s plan alone takes about 2 minutes instead of about 30 s; `"none"` is used only
in the option's own test (`Tamalean/Test/Tactics/CheckModes.lean`). CI rejects both elsewhere. From
`Tamalean/Examples/Native/Minimal.lean`:

```lean
set_option tamalean.check "native" in
/-- Full nonce secrecy, the plan `certify` finds checked by compiled code. -/
theorem nonceSecrecy : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify
```

In the default mode, the kernel checks a plan of more than `tamalean.kernelPieceNodes` nodes
(200 by default) in pieces, each an auxiliary theorem, to bound its memory.

How the kernel's proof is built is `tamalean.settle`'s. With `"slice"`, the default, compiled code
drops the steps nothing below reads and names, for each reduction, the constraints it reads (its
frame), and the kernel runs each reduction on those alone (`checkTreeFrom`). The frames are not
trusted: a wrong one only makes the check fail, and a guard falls back to the standard check
before that can happen. With `"trial"` the search settles the plan itself and the kernel runs each
reduction on the whole context (`checkLeafPlan`). Both give a proof the kernel checks, with the
same axioms.

**Timing.** With `set_option tamalean.timing "text"`, `tamarin_theory_file`, `certify`,
`certify_all_traces` and `source_table` each log one line when they are done: the outcome (for
`certify`: `proved`, `attack found`, `no trace` or `no verdict`) and the milliseconds, the kernel's
check included. With `"json"` the line is a JSON object, for a script. `tamalean.timingFile`
appends each line to a file at once, with a line when a command starts, so that a script can follow
a long run (`Tamalean/Engine/Tactics/Timing.lean`):

```
certify: `TheoryCommands.Proofs.stop_started`: proved in 196 ms
{"command":"certify","lemma":"stop_started","ms":196,"name":"TheoryCommands.Proofs.stop_started","outcome":"proved"}
```

## What a proved theorem means

A theorem about an all-traces lemma read from a `.spthy` file and not restated (above),
or stated as `model.Holds (tamarinFormula …)`,
says that the formula holds on every trace of the protocol, against the full Dolev–Yao attacker,
which applies every function symbol, destructors included, as Tamarin's attacker does, with terms
taken modulo the model's equational theory. The trace semantics is Tamarin's, with these
differences:

- The attacker's rule `fr` logs a built-in `Fresh` action, and the uniqueness of fresh names is
  stated on that action rather than on rule instances. On every model the front ends build, the
  two readings of freshness coincide
  (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`), so a lemma that does not mention the
  built-in action means what it means in Tamarin
  ([LIMITATIONS.md, §3.1](LIMITATIONS.md#31-deliberate-differences-from-tamarin-fr-logs-an-action-freshness-is-stated-on-it)).
- Time points range over the natural numbers, not over the positions of the trace. The two
  readings agree for guarded formulas, which both front ends require.

A theorem rests on the Lean kernel and its three axioms (`propext`, `Classical.choice`,
`Quot.sound`); CI checks with `scripts/guards/AxiomGate.lean` that no declaration of the
libraries, the examples and the tests uses another, except those under
`Tamalean/Examples/Native/`, which may also use the axioms of `"native"` (above) and so rest on
the Lean compiler too, and that no check reaches an `implemented_by` of ours. The WireGuard
example, which is there, is checked when CI builds it, once a
night. It also rests on the definitions it is stated with: the trace semantics,
the attacker's rules and each builtin's equations, which no theorem relates to Tamarin's own code.
For a model read by a front end, the translation of the model into Lean is trusted too: the kernel
checks that each generated rule is well formed, not that it is the file's rule. The search is not
trusted.
[LIMITATIONS.md](LIMITATIONS.md) describes the scope: what is supported, what is rejected and why,
and which completeness gaps remain.

## Examples

| Model | Where | What is proved |
|---|---|---|
| MinimalPSK, a two-message protocol with a pre-shared key (`minimal.spthy`) | `Tamalean/Examples/Minimal` | every lemma of `minimal.spthy` that holds, by `certify` (secrecy, agreement, injective agreement, and the exists-trace lemma by a 17-step trace); three lemmas about `KU` by `certify_all_traces`; two lemmas also step by step (`TacticShowcase.lean`) |
| NSLPK3, the Needham–Schroeder–Lowe public-key protocol, from Tamarin's manual (`nslpk3.spthy`) | `Tamalean/Test/Tactics/TraceInduction.lean`, `Tamalean/Test/Sources/RefinedEntryNonRedundant.lean` | the sources lemma `types` by `certify by_induction`, and `nonce_secrecy` by `certify` over the source table refined by `types` |
| Signed Diffie–Hellman (`dh.spthy`), from the artifact of Arquint et al., *Sound Verification of Security Protocols: From Design to Interoperable Implementations* (IEEE S&P 2023) | `Tamalean/Examples/DH` | all seven lemmas of the file, modulo Tamarin's full Diffie–Hellman theory: the sources lemma by induction, then agreement and forward secrecy by `certify`, and the exists-trace lemma by a trace `certify` builds |
| Signed Diffie–Hellman with addition in the exponent: `dh.spthy`'s protocol over the module of group elements over the ring of exponents (`builtins: diffie-hellman-additive`), written with `tamarin_theory` | `Tamalean/Examples/DHModule` | over every trace, against the textbook attacker: the exists-trace lemma by the honest run checked by `witness`, and the four agreement lemmas by `certify_all_traces` from the sources the frontend registers, the exposure analysis's of fresh names and of protocol symbols; `forward_secrecy` by `certify_all_traces` with a helper lemma, proved against the registry's attacker and closed by the module's forward invariant; and `types`, which mentions `KU`, against the registry's attacker, by `refute_enter` and the step tactics |
| LAK06, an RFID protocol over xor, from Tamarin's examples (`examples/csf18-xor/LAK06.spthy`) | `Tamalean/Examples/Xor` | its four lemmas, settled as Tamarin settles them: `helpingSecrecy` by `certify`; `executable` by a trace and `noninjectiveagreementREADER` false by an attack, both traces written by hand and checked by `witness`; `noninjectiveagreementTAG` by a proof by hand |
| A key built by an associative and commutative `comb`, a theory the example supplies: `comb_key.spthy` declares `comb` as a free function, and `with_theories` adds the theory to the model the reader reads | `Tamalean/Examples/UserTheory` | the exists-trace lemma by a trace `certify` builds; the secrecy of each party's key over every trace by `certify_all_traces` |
| A homomorphic tally over additively homomorphic encryption, a theory the example supplies with its normalizer, described per symbol, and a few facts per symbol from which the engine derives that it decides exactly its equations: `henc_tally.spthy` declares the theory's symbols as free functions, and `with_theories` adds the theory to the model the reader reads | `Tamalean/Examples/HEncMonoid` | the exists-trace lemma and tally integrity (two ballots cast under the tallier's key decrypt, summed, to the sum of their votes) by `certify`, under the built-in criteria; that no ballot cancels a vote (a cast ballot tallied with any other never decrypts to `pzero`) by `certify` too |
| The same tally over the builtin `additive-homomorphic-encryption`, whose plaintexts and ciphertexts form abelian groups (`henc_group_tally.spthy`) | `Tamalean/Examples/HEncGroup` | the exists-trace lemma by `certify`, and the attack in which the attacker cancels a cast vote (it posts the ballot and its inverse, and the tally decrypts `pzero`) by a trace written by hand and checked by `witness`; tally integrity over every trace by `certify_all_traces` |
| WireGuard's handshake and transport phase (`wireguard.spthy`), the Tamarin model from the same artifact as `dh.spthy` | `Tamalean/Examples/Native/WireGuard` (built separately) | the sources lemma and the two loop lemmas by `certify by_induction`, `first_message_exec`, the authentication lemmas `auth_resp` and `auth_init`, and `forward_secrecy`, ranked by the model's ported oracle; compiled code checks every proof (`tamalean.check "native"`), since the kernel's check of `forward_secrecy` alone takes about 2 minutes instead of about 30 s |

The tests under `Tamalean/Test` hold many more small models, many of them `.spthy` files in
`Tamalean/Test/Spthy/spthy`.

## Layout

| Folder | Contents |
|---|---|
| `Tamalean/Spec/` | the trusted specification: the definitions a user checks by hand to trust a theorem (what a protocol, the textbook attacker, a trace modulo the equations and a lemma's statement are) |
| `Tamalean/Engine/` | everything the search, the checker and the tactics run, compiled to native code: the syntax, the normalizers, the plan checker, the search, the tactics and the front ends |
| `Tamalean/Metatheory/` | why the engine is right: the bridges between the textbook attacker, every trace and the non-redundant traces, the soundness of the checker and of the sources, and the completeness statements |
| `Tamalean/Metatheory/Theories/` | the certified equational theories: those of the builtins, Diffie–Hellman (`DHGroup`, on top of `DHMonoid`'s exponent layer), xor (`Xor`) and multiset union (`Multiset`), the commutative ring of exponents (`ExpRing`: `+`, `neg`, `zero`, `*`, `one`), exponentiation over that ring (`DHRing`, its normal forms only: `exp` and `DH_neutral` with the ring's exponents), and the module over it (`DHModule`: a product of group elements `gmult`, with `g^(x+y) = g^x · g^y`), additively homomorphic encryption (`AdditiveHomomorphicEncryption`), with the ring's reading in every commutative ring (sound, and against `ZMod q` faithful for all primes, or for one prime under a coefficient and degree bound) and the module's in every module over one (sound, and against the cyclic group `ZMod q` faithful in the same two forms); the module is the builtin `diffie-hellman-additive`, and no builtin uses the ring or exponentiation over it alone |
| `Tamalean/Examples/` | the examples above; `Native/` holds every proof whose plan or trace compiled code checks (`tamalean.check "native"`): five on MinimalPSK, and the WireGuard example |
| `Tamalean/Test/` | the tests, one folder per area (`Frontend`, `Spthy`, `Checker`, `Search`, `Tactics`, …) |
| `scripts/` | the checks CI runs besides the build: every Lean file is built, the axiom check, that the trusted specification imports only Lean, Mathlib and itself, what it reaches (`SpecClosure.lean`) |

`Tamalean/Engine/` and `Tamalean/Metatheory/` use the same folders; `Syntax/`, `Tactics/` and
`Frontend/` are in the engine only, `SymbolRenaming/` and `Theories/` in the metatheory only. A
module whose code the search or the checker runs is in the
engine, and its other theorems are in a module of the same folder of the metatheory,
`<Module>Sound.lean` (`Engine/Proof/Checker/RefutationChecker.lean` and
`Metatheory/Proof/Checker/RefutationCheckerSound.lean`). The folders, from the bottom up:

| Folder | Contents |
|---|---|
| `Syntax/` | terms, signatures, patterns, rules, the attacker's rules and trace formulas |
| `ModuloE/` | theorems on the semantics a lemma is stated in (`Tamalean/Spec/`): traces whose terms are classes modulo the equations |
| `SymbolRenaming/` | theorems that renaming a signature's symbols keeps a model's lemmas; the engine runs on the model with its symbols numbered |
| `Theory/` | normalizers and their certificates, tables of variants, and groups |
| `Normalized/` | traces over normal forms, registries, the constraint language, and witness traces |
| `NonRedundant/` | redundancy criteria, the non-redundant traces, restrictions, and the bridge to them |
| `Textbook/` | the textbook attacker, the message deduction rules of Tamarin's publications (one knowledge fact, `K`, a rule that applies any function symbol, and one that takes unions apart), which Tamarin's implementation does not use (it splits knowledge into `KU` and `KD`), and its bridge to the split attacker's traces; in `Textbook/DestructorConstructions/` (metatheory only), the bridge's internal step: the split attacker with a construction rule for every destructor, and the way back from it |
| `Proof/` | plans, the plan checker and its reductions, closers and sources |
| `Search/` | the untrusted search, the solved check, attack extraction, and the completeness statements |
| `SplitAttacker/` | a model's split attacker, computed from its theories, and the bridge from the model's lemmas to their statements over normalized traces, which the tactics prove |
| `Tactics/` | `certify`, the step tactics, the plan-taking tactics and the source-table command |
| `Frontend/` | `tamarin_theory`, `tamarin_theory_file` and the property DSL |

## License

Tamalean is released under the Apache License 2.0 ([LICENSE](LICENSE)).

### Third-party files

The files below come from other projects or are derived from them; each keeps its own licence,
which a notice at its top states with its origin, and the rest of the repository is under the
Apache License 2.0. The texts of the MPL-2.0, of the GPL-3.0 and of the Apache-2.0 with LLVM
exceptions are in [LICENSES/](LICENSES/).

| File | Origin | Licence |
|---|---|---|
| `Tamalean/Examples/DH/dh.spthy` | `dh/model/dh.spthy` of [protocol-verification-refinement](https://github.com/viperproject/protocol-verification-refinement), the artifact of Arquint et al., IEEE S&P 2023 | MPL-2.0 |
| `Tamalean/Examples/Native/WireGuard/wireguard.spthy` | `wireguard/model/wireguard.spthy` of the same artifact | MPL-2.0 |
| `Tamalean/Examples/Native/WireGuard/Oracle.lean` | ports `wireguard/model/wireguard.oracle` of the same artifact | MPL-2.0 |
| `Tamalean/Examples/Native/WireGuardAdditive/wireguard_additive.spthy` | `wireguard/model/wireguard.spthy` of the same artifact, with its `builtins:` line changed | MPL-2.0 |
| `Tamalean/Examples/Native/WireGuardAdditive/Oracle.lean` | ports `wireguard/model/wireguard.oracle` of the same artifact | MPL-2.0 |
| `scripts/tamarin-ranking/proofs/dh_*.txt` | Tamarin's proofs of lemmas of `dh.spthy` | MPL-2.0 |
| `Tamalean/Examples/Xor/Model.lean`, `Tamalean/Examples/Xor/Properties.lean` | restate the rules and the lemmas of `examples/csf18-xor/LAK06.spthy` of the [Tamarin prover](https://github.com/tamarin-prover/tamarin-prover) | GPL-3.0, the whole files, Tamalean's own definitions and theorems in them included |
| `scripts/tamarin-ranking/proofs/LAK06_helpingSecrecy.txt` | Tamarin's proof of a lemma of `LAK06.spthy` | GPL-3.0 |
| `Tamalean/Test/Spthy/spthy/nslpk3.spthy` | `manual/code/NSLPK3.spthy` of the Tamarin prover, with its sources lemma part of the model | GPL-3.0 |
| `Tamalean/Test/Spthy/spthy/induction_example.spthy` | `manual/code/InductionExample.spthy` of the Tamarin prover, with one rule renamed | GPL-3.0 |
| `Tamalean/Test/Spthy/spthy/minimal_hashchain.spthy` | `examples/loops/Minimal_HashChain.spthy` of the Tamarin prover | GPL-3.0 |
| `Tamalean/Test/Spthy/spthy/arpki_reg_ver_a2.spthy` | the rule `Reg_Ver_A2` of `examples/ccs14/arpki-NoThreeUntrusted.spthy` of the Tamarin prover | GPL-3.0 |
| `Tamalean/Test/Spthy/spthy/commitment_protocol.spthy` | `examples/csf17/commitment-protocol.spthy` of the Tamarin prover | GPL-3.0 |
| `Tamalean/Test/Spthy/spthy/nslpk3_restricted.spthy` | `manual/code/NSLPK3.spthy` of the Tamarin prover, with its sources lemma part of the model, one rule and one restriction added | GPL-3.0 |
| `scripts/guards/check-orphan-modules` | `Tools/check-orphan-modules` of [VeIR](https://github.com/opencompl/veir), extended | Apache-2.0 WITH LLVM-exception |
