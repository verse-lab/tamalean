import TamaleanTheories.DH.DeterminateMatch
import TamaleanCore.Theory.Clash
import TamaleanCore.Theory.ClashGated

open TamaleanCore

/-!
# `clash`, modulo the DH theory

`clash` is the checker's "these two patterns cannot denote the same term" test, and
`rawSources.complete` is proved *from* `clash_sound`.  So when the semantics move to
normalized terms, `clash` going wrong costs **soundness** — a missed producer makes a
refutation conclude `False` from an incomplete case split — not merely completeness.
That makes this the lemma to have before any of the wiring, and it is what this file is.

Of `clash`'s four disjuncts, two survive normalization untouched and two do not:

* **head differs**, **arity differs** — survive, because normalization cannot change
  either (`topShape_dhNorm`).  No gate needed.
* **`concrete` vs `concrete`** — does *not* survive: two syntactically distinct terms can
  be `E`-equal.  Repaired by comparing normal forms, which is decidable.
* **argument-wise** — does *not* survive at `exp`: equal towers need not have equal parts
  (`Obstacles.decompose_unsound`).  Gated on `f ≠ exp`.

`clashDH_sound` is the result, in the same two-valuation form as `clash_sound` (in a
refutation the rule's action and the query are evaluated under different valuations, and
every surviving disjunct is valuation-independent).

The gate is conservative in the safe direction: `clashDH` returns `true` strictly less
often than `clash`, so it can only cause a plan to be rejected, never accepted.
-/

namespace TamaleanTheories.DH

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! The top constructor and its arity — all that `clash`'s head and arity disjuncts
look at: `Spine.topShape`, re-exported. -/
export TamaleanCore.Spine (topShape)

/-- **Normalization preserves the top shape.**  This is what keeps `clash`'s head and
arity disjuncts sound modulo the theory — and it is the reason the `f ≠ g` case needs no
gate, unlike the argument-wise case.

The spine engine's `AC.topShape_acNorm`, at `AC.towerSpec₁ exp`: it holds in every branch
of `acTop`, the genuine AC one included, because a canonical spine is always a binary
application of its own head. -/
theorem topShape_dhNorm (exp : TSig.FunSym) (t : GTerm TSig) :
    topShape (dhNorm exp t) = topShape t :=
  AC.topShape_acNorm (AC.towerSpec₁ exp) t

/-- **`clash`, gated for the DH theory** — the generic `AC.acClash` at `AC.towerSpec₁ exp`:
`concrete`/`concrete` compares normal forms, the argument-wise disjunct is dropped at
`exp` (equal towers need not have equal parts, `Obstacles.decompose_unsound`),
and the head and arity disjuncts need no gate (`topShape_dhNorm`). -/
def clashDH (exp : TSig.FunSym) : GTermPattern TSig → GTermPattern TSig → Bool :=
  AC.acClash (AC.towerSpec₁ exp)

/-- **Soundness of the gated clash**, modulo the DH theory: as with `clash_sound`, the
two valuations may differ, because every surviving disjunct is valuation-independent. -/
theorem clashDH_sound (exp : TSig.FunSym) : ∀ {p q : GTermPattern TSig},
    clashDH exp p q = true →
    ∀ tv tv', dhNorm exp (p.eval tv) ≠ dhNorm exp (q.eval tv') :=
  AC.acClash_sound _

end TamaleanTheories.DH
