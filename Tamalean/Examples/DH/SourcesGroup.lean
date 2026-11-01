module

public import Tamalean.Examples.DH.Modulo
public import Tamalean.Core.Normalized.StandardRegistrySound
public import Tamalean.Core.Proof.Sources.TraceFacts
public import Tamalean.Core.Proof.Sources.Deduction
public import Tamalean.Core.Theory.DestructorAlienHead
public import Tamalean.Core.Proof.Sources.TheorySources
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Core.Normalized.StandardRegistrySound
meta import Tamalean.Core.Proof.Sources.TraceFacts
meta import Tamalean.Core.Proof.Sources.Deduction
meta import Tamalean.Core.Theory.DestructorAlienHead
meta import Tamalean.Core.Proof.Sources.TheorySources
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Where a signed-DH term comes from, over Tamarin's full DH theory

For `Model.lean`.  Over the full theory the one-step analysis "learned via `KD`, or built
from the arguments" (which holds when exponents only commute) is false, because `exp(x, one) = x` and `(t^x)^inv(x) = t` let a
construction step *collapse* to an earlier-known term.  The source lemma adds a third case
(`ku_opaque_sources_weak`).

**What the carrier is now.**  A model's `equations:` block is no longer only a set of
attacker rewrite rules: it is also folded into the registry's equational carrier, so

    registry.theory = GTheory.ofRTheory rtheory
    rtheory         = RTheory.withDestructors (DHGroup.rtheory theorySymbols) destructors …

i.e. `E` is Tamarin's own `diffie-hellman` theory *together with* this model's six
destructor equations (`extract`, `ex1`–`ex5`).  So a source lemma that asks for
`registry.theory = DHGroup.theory …` does not apply; the generic one for combined carriers is
`Tamalean.Core.ku_opaque_sources_withDestructors`, packaged as `ku_opaque_sources_weak`
below.  Its conclusion is the same three-way one, and its side condition is the *combined*
gate `rtheory.isOpaque f = true` — normalization is argument-wise at `f` — which holds away
from the five DH symbols **and** the six destructor heads.  The old gate
`DHGroup.opaqueGate dhSyms f = true` is no longer sufficient: it admits `f = .extract`,
where `norm (extract (sign m k)) = m` refutes the argument-wise reading.

The collapse case is *not* eliminated here: were exponents only to commute it could be (no `kuApply` at a
destructor, and every non-destructor head is shape-safe), but that argument fails over the
full theory, where `kuApply[exp]` is a genuine collapse step.

**What the third case says.**  Its witness is some earlier-known `u` having the queried term as a
subterm.  A precise DH cover would list the shapes `u` can take — `t^e'` together with a
cancelling `inv`, `inv(t)`, or a `mult`-product with `t` among its factors — which is where
Tamarin's per-builtin DH deduction rules and normal-form conditions do their work.
-/

public section

namespace Tamalean.Examples.DH.SourcesGroup

open Tamalean.Core Tamalean.Core.StandardRegistry Tamalean.Examples.DH.Modulo
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open Tamalean.Examples.DH.DH hiding registry rtheory
open Tamalean.Examples.DH.DH renaming baseRegistry → registry, baseRtheory → rtheory

abbrev Term := protocolSig.GTerm

/-- The generated registry has the standard attacker-prefix shape required by
the generic producer classifiers — over the builtin's symbols, whose theory-deconstruction
rules (`d_exp`) the attacker also has. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-- Normalization is argument-wise at a combined-opaque head — the carrier's own gate. -/
theorem norm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm) :=
  rtheory.gated.argwise f hf args

/-- **`KU` sources at a combined-opaque constructor, over `diffie-hellman ⊎ destructors`.**
Straight from the core lemma for such carriers: a reachable `KU(norm (f args))` was coerced
from a reachable `KD(f args)`, or built from a reachable `KU a` for every argument `a`, or
*collapsed out of* an earlier-known term `u` that contains it — e.g. `u = (f args)^x`
together with `inv(x)`. -/
theorem ku_opaque_sources_weak (f : Fun) (hf : rtheory.isOpaque f = true) (args : List Term)
    {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Term, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u :=
  Tamalean.Core.ku_opaque_sources_withDestructors registry_standard _ destructors _ _ rfl
    f hf args htr hpre hKU

end Tamalean.Examples.DH.SourcesGroup
