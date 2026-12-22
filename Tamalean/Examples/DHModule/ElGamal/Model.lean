module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# ElGamal over the module, read from its `.spthy` file

`elgamal.spthy` ports the ElGamal case study of Giampietro, Sasse and Basin, "Beyond the Finite
Variant Property: Extending Symbolic Diffie-Hellman Group Models" (CSF 2026), from their
artifact to the builtin `diffie-hellman-additive`; its notice lists the changes.  Bob encrypts a
fresh group element `'g'^~m` for Alice as `<'g'^~y, 'g'^~m * pkA^~y>`, and Alice decrypts what she
receives as `c2 * c1^-ska`.

The lemmas are the file's, against the textbook attacker, over every trace, modulo the module.
`Lemmas.lean` proves `executable` by the honest run and refutes `secrecyA` by an attack;
`Secrecy.lean` proves `secrecyB` by a forward invariant.  The search alone does not prove
`secrecyB`: it runs out of fuel on chains of `add` deconstructions over sums of group elements.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.ElGamalCase

tamarin_theory_file "elgamal.spthy"

end Tamalean.Examples.DHModule.ElGamalCase
