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
# Signed Diffie–Hellman, read from its `.spthy` file

The model is the file `dh.spthy` next to this one, read as written by `tamarin_theory_file`:
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/99938516dfd3612fbb6ec25d43ea88d06822453e/dh/model/dh.spthy)
in `viperproject/protocol-verification-refinement` (main at commit
`99938516dfd3612fbb6ec25d43ea88d06822453e`, the file last changed in `dd4e5461`; the artifact of
Arquint et al., *Sound Verification of Security Protocols: From Design to Interoperable
Implementations*, IEEE S&P 2023).  The file is copied unchanged but for a licence notice at its
top (the upstream file's SHA-256 is
`ffd5bdb629daaed8b1ceaf5ea75d93cdb5fd3ce1dcf5d1338527011aac1ed0c1`); it keeps the licence of
its source, the Mozilla Public License 2.0.

The command emits the model in the namespace `Dh`, after the file's `theory Dh`: the signature,
the rules in file order, and one statement per lemma (`Dh.Lemmas`), modulo every equation of the
file.  Each is against the textbook attacker, which applies every function symbol, destructors
included, but the sources lemma `types`: it mentions `KU`, so the
command names the layer it is stated on, the model's non-redundant traces, Tamarin's reading of
`KU` (`restating_non_redundant [types]`).  The equations are:

* Tamarin's own Diffie–Hellman theory (`builtins: diffie-hellman`: AC multiplication of exponents
  with `inv`, `one` and `DH_neutral`, certified against Lankford's thirteen rules,
  `Tamalean.Metatheory.Theories.DHGroup`);
* the six destructor equations `extract(sign(m, k)) = m` and `exᵢ(format(x1, …, x5)) = xᵢ`, and
  implicit pairing's two;
* the ground equation `verify(sign(m, k), pk(k)) = true`, which the frontend handles as Tamarin
  does: `verify` and `true` stay attacker constructors (`c_verify`, `c_true`), and a ground
  right-hand side gives no deconstruction rule.

All of the model's equations are one layer over the group (`RTheory.withDestructors`), and the
model's carrier is faithful to them (`Modulo.registry_faithful`).  Under this theory the two honest
spellings of the shared key, `('g'^x)^y` and `('g'^y)^x`, both normalize to `'g'^(x*y)`.

The command also registers the model's source table (the `KU` goals of its constructors) and the
table of its premise goals as the graph sources the tactics read.  Nothing is registered by hand.
`Types.lean` proves the file's sources lemma `types` as the command states it, over the model's
non-redundant traces, and refines the model's table by it, as Tamarin refines its precomputed
sources; `Lemmas.lean` proves the other six lemmas over the refined table, each by `certify`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DH

tamarin_theory_file "dh.spthy" restating_non_redundant [types]

end Tamalean.Examples.DH
