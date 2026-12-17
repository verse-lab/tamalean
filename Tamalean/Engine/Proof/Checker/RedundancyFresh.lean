module

import Tamalean.Engine.Proof.Checker.RedundancyPairing
public import Tamalean.Engine.Proof.Checker.RedundancyPatterns

/-!
# Fresh names: the redundancy criterion of deconstructed messages without fresh names

Tamarin's constraint solver rejects every node that concludes `KD(t)` for a message `t` that
contains no fresh name and no private function symbol (`hasForbiddenKD` in
`Theory/Constraint/Solver/Contradictions.hs`, commented "New normal form condition"; the test
is `neverContainsFreshPriv` in `Term/LTerm.hs`).  The attacker can build such a message from
public names, so a derivation that deconstructs it is redundant.  It is one of Tamarin's
normal-form conditions, though not one of the paper's N1–N7, and it changes what a lemma on
`KU` means: `KU(h('c')) @ i` then implies an earlier `KU('c')`.  Tamalean has no private
function symbols (the frontend rejects the attribute), so the condition reads: no step
concludes `KD t` for a term `t` without a fresh name.

* **The criterion** (`freshNamesCriterion`, step-local and reading only conclusions): every
  `KD t` a step concludes has a fresh name in `t`.
* **The redundancy elimination** (`freshEliminate`, a local rewriting and a removal):
  - a `coerce` of a `KD t` without fresh names becomes the construction of `KU t` from public
    names (`constructKU`: `pub` for the constants, `ku_f` for the applications, the
    transparent constructors' among them), whose last step logs the replaced `KU t`;
  - every other step that reads or concludes `KD` of a term without fresh names is removed:
    `irecv` of such a message, and every destruction step with such a
    `KD` premise, whose conclusion, a subterm of it, has no fresh name either (the
    closure).
  The steps removed conclude only deconstruction knowledge without fresh names, which no
  remaining step reads, and log nothing; the construction needs nothing and logs only `KU`
  actions.  So the trace stays valid with the same `kuFreeLabels` (`freshEliminate_valid`,
  `kuFreeLabels_freshEliminate`), and it meets the criterion (`freshEliminate_criterion`).
* **What it needs of the registry** (`FreshNames.Requirements`): the construction laws of its
  carrier (`GTheory.ConstructionLaws`: normalizing a destructor-free, well-formed term gives one,
  without a fresh name when it has none), which a structural normalizer has, and so have a ground
  layer over one and a carrier over multiset union; and a check of its rules, decided once per
  model by the kernel (`FreshNames.okB`):
  - variable origination (`Grounded`), with every metavariable of a conclusion in a subterm
    of the conclusion that a premise has below symbols at which the carrier is argument-wise
    (`GTheory.argwiseAt`) or below the carrier's union (`GTheory.keptAt`), or from a side
    condition (`GProtocolRule.argwiseGrounded`).  Below a union the check reads the elements
    of a part's normal form, which are elements of the union's (`GTheory.UnionGate`).  So every
    reachable term is destructor-free and well-formed (`reachable_constructible`), and hence
    buildable.  This is Tamarin's well-formedness condition on reducible function symbols in
    premises: it accepts `[!Pk(A, 'g'^e)] --> [Out('g'^e)]` and `[In(x ++ y)] --> [Out(x)]`
    (multiset union is irreducible for Tamarin), and the rule
    `[In(verify(s, m, p))] --> [Out(m)]` takes `m` to be any stuck destructor application;
  - `pub`, and the construction rule `ku_f` of every constructor;
  - every rule that reads or concludes `KD`, other than `coerce`, logs nothing, concludes at most
    one fact, and concludes `KD c` for a `c` without fresh names each of whose metavariables
    each of its `KD` premises keeps below argument-wise symbols and the union
    (`FreshNames.ruleOkB`).  This is the closure: the union deconstruction `d_union` passes it,
    and it rules out the theory-deconstruction rules of an equational builtin
    (`d_exp`, `d_xor`), whose conclusion is no subterm of their `KD` premise: with `d_xor` a `KD`
    without fresh names can feed one with them.
  A model without an equational builtin or over multiset union passes, with or without ground
  equations, unless a rule takes a variable from below a ground equation's head alone.  The frontend decides it for every
  model, and declares the package exactly for those that pass.
* **The checker hook**: the forbidden pattern `kdFresh` (`ForbiddenPattern.ofFactResolved`): a
  context that places `KD t` in a state, or records it as the conclusion of a step, for a `t` no
  instance of which has a fresh name, is realized by no trace the criterion keeps.  The pattern
  reads `t` after the context's definitions as the checker does, in open normal form but for
  the exceptions `kdFreshShape` names, and asks for no fresh name and public-sorted variables
  only (`KD(h($A))`; `KD(?x)` with `?x = h('c')` among the equations; under Diffie–Hellman
  `KD(h(('g'^~x)^inv(~x)))`, whose normal form is `h('g')`; under signing
  `KD(verify(sign(~m, ~k), ~m, pk(~k)))`, whose normal form is `true`).  Tamarin's test reads
  terms its constraint systems keep in normal form.  Such a fact in a state is the premise of a `coerce` that logged `KU t`: a
  refutation that asks where a logged `KU t` came from has that branch closed by the checker
  over non-redundant traces.  As a node's conclusion it is what the criterion states: the step
  that concludes it, of a chain of deconstruction steps (`KdChains.lean`) or any other, is one
  the criterion keeps no trace with, as Tamarin's test reads the conclusions of its nodes.

The built-in criteria take the criterion together with deconstruction before construction, as
their last step (`DeductionOrder.freshStep`, `Builtin.criteria`).  Over
multiset union it comes on top of union elements, followed by the merges again
(`unionFreshStep`, `Builtin.unionCriteria`): its elimination inserts only `pub` and `ku_f` steps,
so it keeps pairing's criterion (no `coerce` is inserted).

The proofs about these definitions are in `RedundancyFreshSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The forbidden pattern `kdFresh` -/

/-- The fact shape the criterion rules out, in a state and as a conclusion of a step: `KD t` for a
`t` no instance of which has a fresh name.  That is a `t` that after the context's definitions,
as the checker reads it (`res`, the checker's `resolveNorm`), applies no destructor and has no
fresh name and no variable but public-sorted ones (`isPub`), which stand for public constants.  A
fresh-sorted variable stands for a fresh name, and an unsorted one may stand for a term with one,
so `KD` of a term whose normal form has either is not ruled out; one that normalization cancels
does not count (`('g'^~x)^inv(~x)` is `'g'`).  This is Tamarin's test (`neverContainsFreshPriv`:
no variable of sort message or fresh), which it applies after its substitution, to terms it keeps
in normal form.

The checker's reading is the term's open normal form, except in two cases, where it is the term
as written (`normNodeTerm`) and the shape tests that term, which stays sound:
* over a carrier structural at constructors, a term that applies a destructor:
  `KD(sdec(senc('c', ~k), ~k))`, whose normal form is `'c'`, is not ruled out
  (`Test/Redundancy/FreshNamesNormalForm.lean`);
* over another carrier, a term whose normal form `normNodeTerm` declines.

Neither case arises in a search inside the completeness statements' scope: there the carrier is
structural, and neither a rule nor the lemma applies a destructor (`ModelScope.rules`,
`SeedScope.noDestructor`; the frontend rejects a rule that applies one), so no term of the
search's contexts does, and on such terms the carrier's normalization is the identity. -/
@[noinline] def kdFreshShape : ForbiddenPattern.ResolvedFactShape Sig :=
  fun res isPub F => match F with
    | .KD p =>
        let q := res p
        q.freshFree && q.constructorOnly && q.metas.all isPub
    | _ => false

end Tamalean.Engine
