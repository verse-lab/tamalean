import Mathlib.Tactic.Lemma
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import TamaleanCore.Syntax.Term
import TamaleanCore.Theory.ACNormalize

open TamaleanCore

/-!
# Targeted Diffie–Hellman normalization: canonical exponent towers

The DH key agreement needs `(g^x)^y = (g^y)^x` to be recognized.  With `^` a free
binary function symbol (`exp`), those are distinct `GTerm`s, so agreement is
*unprovable* (not unsound — the free algebra is a faithful under-approximation).

This module provides the decision procedure for the narrow theory the model needs.
Because the translated model never introduces the exponent product `*`, the only DH
identity in play is **exponent commutativity**

    exp(exp(b, a), c) = exp(exp(b, c), a)

so a term's canonical form is `base ^ [exponents sorted]`: flatten the `exp`-spine,
recursively normalize the base and each exponent, and keep the exponents in a fixed
order.  `dhNorm` computes it; `(g^x)^y` and `(g^y)^x` share a normal form.

This is the reusable core.  Wiring it into the checker's matcher/closers (so the
refutation engine reasons modulo this theory) — and the accompanying semantics
obligation — is the separate integration step.

Parameterized by the designated exponentiation symbol `exp : TSig.FunSym`.
-/

namespace TamaleanTheories.DH

open TamaleanCore

variable {TSig : GTermSignature}

/-! ## The generic spine library, re-exported

The term order (`cmp`/`le`), sorted insertion and the spine algebra
(`spineOf`/`rebuild`/`canonTop`) were born here and are now the generic modules
`TamaleanCore/Theory/TermOrder.lean`, `SortedInsert.lean`, `Spine.lean`, so an AC engine can
share them without importing DH.  The names below are aliases of those constants:
`DH.cmp`, `DH.le`, `DH.sortedInsert`, `DH.spineOf`, `DH.rebuild`, `DH.canonTop` are
unchanged for every client. -/

export TamaleanCore.TermOrder (funIdx cmp cmpList le)
export TamaleanCore.Sorted (sortedInsert)
export TamaleanCore.Spine (spineOf rebuild canonTop)

/-! ## The normalizer, as an instance of the spine engine

`TamaleanCore/Theory/ACNormalize.lean` builds one normalizer out of a list of spine
declarations.  The DH fragment is the one-declaration, base-not-in-the-bag case, so
`dhNorm` is *defined* as that instance rather than recursing again: `AC.acSpec`'s
`baseInBag := false` branch literally calls `Spine.canonTop`, which is what the old
definition did at every node.

Consequently `DH.dhNorm exp t = AC.acNorm (AC.towerSpec₁ exp) t` holds by `rfl`, and every
DH law below is the corresponding generic law instantiated at `AC.towerSpec₁ exp`. -/

/-- **The DH fragment as a spine specification**: one symbol, base not in the bag. -/
abbrev spec (exp : TSig.FunSym) : AC.ACSpec TSig := AC.towerSpec₁ exp

/-- **Canonicalize** a term for exponent commutativity: recursively normalize every
subterm, then sort the top `exp`-spine.  `(g^x)^y` and `(g^y)^x` share a normal form.

This is `AC.acNorm` at `AC.towerSpec₁ exp`, by definition. -/
def dhNorm (exp : TSig.FunSym) : GTerm TSig → GTerm TSig := AC.acNorm (AC.towerSpec₁ exp)

@[simp] theorem dhNorm_fresh (exp : TSig.FunSym) (n : Nat) :
    dhNorm exp (.fresh n) = (.fresh n : GTerm TSig) := rfl

@[simp] theorem dhNorm_const (exp : TSig.FunSym) (s : String) :
    dhNorm exp (.const s) = (.const s : GTerm TSig) := rfl

end TamaleanTheories.DH
