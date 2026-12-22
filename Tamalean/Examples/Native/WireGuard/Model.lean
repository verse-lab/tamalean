module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.SourceTables
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Metatheory.Theories

/-!
# WireGuard's handshake and transport phase, read from its `.spthy` file

The model is the file `wireguard.spthy` next to this one, read as written by
`tamarin_theory_file`: the Tamarin model of WireGuard from the Tamigloo case study,
[`wireguard/model/wireguard.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/99938516dfd3612fbb6ec25d43ea88d06822453e/wireguard/model/wireguard.spthy)
in `viperproject/protocol-verification-refinement` (main at commit
`99938516dfd3612fbb6ec25d43ea88d06822453e`; the artifact of Arquint et al., *Sound Verification
of Security Protocols: From Design to Interoperable Implementations*, IEEE S&P 2023).  The file is
copied unchanged but for a licence notice at its top (the upstream file's SHA-256 is
`2198e84ac13d32d8b3bcdd695a4c3cd068ccaca164fc0d57b144548d3268de36`);
it keeps the licence of its source, the Mozilla Public License 2.0.  The model's oracle,
`wireguard.oracle` in the same directory upstream (a Python script, SHA-256
`098bf1ff09f9ca399f3ff512d11ef8f038fc6598cfcf32933efec64ddf023540`), is not copied: `Oracle.lean`
ports it.

The command emits the model in the namespace `WireGuard`, after the file's `theory WireGuard`: the
signature (`builtins: diffie-hellman`, the hashes and key derivations, the AEAD with its three
equations, the three message formats with their projections, implicit pairing), the rules in file
order, and one statement per lemma (`WireGuard.Lemmas`), modulo every equation of the file, the
ground one `verify(k, n, a, aead(k, n, p, a)) = true` included.  Each is against the textbook
attacker but the sources lemma `sources`: it mentions `KU`, so the command names the layer it is
stated on, the model's non-redundant traces, Tamarin's reading of `KU` (`restating_non_redundant
[sources]`).  It registers the model's source table (the `KU` goals of its constructors) and the
table of its premise goals (the state and set-up facts of every protocol rule) as the graph sources
the tactics read.  Nothing is registered by hand.

`Sources.lean` proves the file's sources lemma as the command states it, and refines the model's
table by it, as Tamarin refines its precomputed sources;
`Lemmas.lean` proves the other lemmas of the file over the refined table.  Compiled code checks
the proofs of both files (`set_option tamalean.check "native"`), since the kernel's check of
`forward_secrecy` takes longer than compiled code's, so the example is under
`Tamalean/Examples/Native/`, the folder of every proof that rests on Lean's compiler; what this
file emits the kernel checks.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native

tamarin_theory_file "wireguard.spthy" restating_non_redundant [sources]

/-! The laws of the model's carrier, Diffie–Hellman with the model's destructor equations and its
ground equation in one layer, that the completeness proofs read and that hold over it: the laws of
its tables of variants, exponentiation's and `verify`'s (`TableLaws`), the shape law
(`SearchFacts`) and genericity.  The frontend emits them (`emitCarrierLaws`). -/

example : Metatheory.Refutation.Search.TableLaws WireGuard.registry := WireGuard.registry_tableLaws
example : Metatheory.Refutation.Search.SearchFacts WireGuard.registry := WireGuard.registry_searchFacts
example : Metatheory.Normalization.Generic WireGuard.registry.theory.normTerm :=
  WireGuard.registry_generic

/-! **The table of the model's premise goals is one of the completeness statements' scope**
(`PremiseTableScope`): the kernel decides that each of its 27 entries passes the test of a premise
entry (`SourceEntry.premiseScopeB`).  Each entry's goal is the node of a protocol rule, each case
has a step at a slot of its own, and the plan checker returns the entry's leaves with the goal's
side conditions and actions behind them from the goal with them behind it, so each case keeps the
invariant in front of a context that uses it, where every context the checker reaches keeps the
invariant, as the carrier's certificate states (`InvariantOnReached`,
`PremiseTableScope.premiseKeepsInvariant`, `GraphScope.ofTables`).  So the table enters the
completeness statements with the model, modulo the gaps of the certificate of its carrier,
Diffie–Hellman with the model's destructor equations and its ground equation (`CarrierGaps`,
`Examples/Native/WireGuard/Completeness.lean`). -/

theorem WireGuard.registry_premiseTableScope :
    Metatheory.Refutation.Search.PremiseTableScope WireGuard.registry
      (Metatheory.HasRedundancyCriteria.criteria (registry := WireGuard.registry)).checkerData
      WireGuard.registry_premiseTable :=
  ⟨WireGuard.registry_facts.kuLogged, rfl, by decide +kernel⟩

end Tamalean.Examples.Native
