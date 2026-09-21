import TamaleanCore.Deduction
import TamaleanCore.TraceFormula

/-!
# Refutation plans: a generic constraint-refutation framework

Tamarin proves a ∀-trace property `φ` by **refuting `¬φ`**: it negates the
property, seeds a *constraint system* with the resulting hypotheses, applies sound
**reduction rules** that refine/case-split the system, and **closes every branch
by contradiction**.  This module is the verified-checker side of that, generic
over the property — not specialised to secrecy.

## Constraints = reified hypotheses

The structural checker uses one `Constraint` datatype. Arbitrary trace logic is
stored solely as an `NNFFormula`; `observed`, `noAction`, `eqIdx`, and `neIdx` are
abbreviations for that constructor. Additional constructors expose semantic
facts needed by proof search: reachable facts, fresh premises, rule identity,
and side conditions. `Constraint.holds` gives every token its Lean proposition,
and a single term/time valuation realises an entire branch context.

## Reductions (verified) — "hypotheses ⟹ finite case-split"

Each reduction is one of the **already-verified primitives**, read as: given some
hypotheses, produce a finite disjunction of refined hypothesis-sets.
* `producer F`     — `Sources.producer`: a reachable `F` was concluded by an
  earlier step firing one of `(resolveSources … F).rules`; case-split over them,
  surfacing rule identity, substituted side conditions, actions, and prior-state
  premises. `Fr` premises additionally receive their linear `frPremise` view.
  A selected `Sources` value may instead provide checked AND-OR source cases.
  Non-projectable conclusions retain conditional argument equations; producer
  ordering remains an extension.
* `consumes A L`   — `actionConsumes_state` (`ConsumeBridge`): `A@i` puts `L` in the
  prior state. The structural checker records ordinary facts there as
  `factInState` (e.g. `K(s) ⇒ KU(s)`), while `Fr` retains its specialised
  linear `frPremise` representation for freshness uniqueness.
* `actionOrigin A` — `actionAtIdx_origin`: `A@i` was emitted by step `i`.
* `freshUnique n`   — `fresh_consumed_unique`: the two steps that consume `Fr n`
  coincide, *adding* `#i = #j` (`contra`/`omega` then refutes it against `#i ≠ #j`).
* *(extensible: add a constructor + its replay-dispatch, no framework change.)*

The generic message-deduction rule-out lemmas already exist. Producer evidence
supports ordinary backward recursion; the remaining local gap is ordering.
Arbitrary KD destructor wrapping uses the
well-founded kernel in `CyclicCover`; a protocol may package a proved transitive
analysis as a `Sources.refined` AND-OR case split instead of emitting an
unbounded plan tree.

## Closer (verified) — "the accumulated hypotheses are inconsistent ⟹ `False`"

There is exactly **one** closer: `contra`. The verified Boolean checker recognizes
complementary signed NNF atoms, an observed action against a universal negative
action, incompatible rule identities at equal slots, and a fresh term equated
with a function application. The interactive replay tactic additionally tries
`omega`/`simp_all`, but that does not enlarge `checkPlan` acceptance.

Message-deduction rule-outs are exposed by fact-surfacing reductions that add
side conditions, equations, or fresh-premise facts; `contra` only recognizes
the resulting inconsistency.

The rule: a verified lemma concluding `False` directly is the only thing that
would be a closer — and in practice every such lemma decomposes into a
fact-surfacing reduction plus `contra`.  So **a new impossibility is always a new
reduction, never a new closer.**  `contra` does not pin the exact contradiction
proof in the plan, but it is kernel-checked regardless, and the solver only emits
it where it has already found the inconsistency.

## Plan = a tree; replay = the checker

A `Plan` is a tree: internal nodes apply a `Reduction` (with one sub-plan per
case), leaves apply a `Closer`.  The **replay** tactic
interprets a plan against the `False` goal: at each node it applies the reduction
lemma and case-splits, recursing on the sub-plans; at each leaf it discharges with
the closer.  Replaying a plan yields a **kernel-checked** proof — the plan itself
is untrusted.

Termination is immediate: the replay recurses **structurally on the finite `Plan`
tree** — each reduction expands a node into its (structurally smaller) sub-plans.
A reduction need not change the step index; it just applies an unconditionally-sound
lemma and recurses. A finite tree of sound steps yields a finite, sound
`False`-derivation, so no step-index well-foundedness is needed (that was
`Covered_sound`'s concern as a fuel-recursive *predicate*, not the replay's).

## Phase A = the solver (untrusted, compiled)

The constraint solver explores the reduction tree — backward reasoning, source /
case-distinction resolution, message-deduction normal forms, freshness/typing —
and emits a `Plan`.  Being untrusted, it may use any heuristics; soundness is
entirely Phase B's.

## How the supported properties map

* **Reachability** `A@i ⟹ Ex #j. C@j`: negate to `A@i ∧ ∀j ¬C@j`; reduce `A`
  backward (origination/`producer`/`consumes`) until a step emits `C`, then a leaf
  contradicts `∀j ¬C@j`.
* **Collision** `A@i & B@j ⟹ #i = #j`: negate to `… ∧ #i ≠ #j`; `consumes` on `A`
  and `B` (shared `Fr n`), `freshUnique n` adds `#i = #j`, then `contra` closes it
  against `#i ≠ #j`.  The depth-`k` lineage is iterated `producer` reductions
  before the `freshUnique`.
* **Secrecy** `Secret(s)@i ⟹ ¬K(s) | Reveal`: negate, open the positive
  knowledge witness, and use `consumes` to obtain reachable `KU(s)`. A checked
  refined source can collapse the transitive KU/KD chase into finite fact cases;
  the remaining ordinary plan reductions then establish and contradict the
  negated escape.

The framework is unchanged across these; only the plans (and the solver's search)
differ.  This file fixes the **datatypes** (the Phase-A→B contract); the replay
checker and the solver build against them.
-/

namespace TamaleanCore.Refutation

variable {Sig : GProtocolSignature}

/-- The sole leaf closer. The verified Boolean checker recognizes a deliberately
small collection of generic contradictory constraint shapes; new semantic
information is surfaced by reductions rather than encoded as bespoke closers. -/
inductive Closer where
  | contra

/-- A reduction: refines the hypotheses by a verified primitive, yielding a finite
list of cases (each a refined hypothesis-set).  Extensible. -/
inductive Reduction (Sig : GProtocolSignature) where
  /-- `Sources.producer` on a reachable fact `F`: case-split over its source rules. -/
  | producer (F : GFactPattern Sig)
  /-- `actionConsumes_state` (`ConsumeBridge`): `A` consumes `L`, placed in the prior
  state; `off` is the fresh-renaming offset. -/
  | consumes (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat)
  /-- `actionAtIdx_origin`: the action `A` was emitted by its step. -/
  | actionOrigin (A : GActionPattern Sig)
  /-- `fresh_consumed_unique` on `Fr nPat`: the two steps consuming `Fr nPat`
  coincide — *adds* the index equality `#i = #j` to the context.  The `contra`
  closer then refutes it against `#i ≠ #j`. -/
  | freshUnique (nPat : Sig.GTermPattern)
  /-- Open a positive existential action formula
  `∃ #i. A @ #i`.  The checker verifies this exact shape and introduces the
  witnessed observation at a fresh time slot. -/
  | openExistsAction (formula : NNFFormula Sig)
  /-- Decompose one NNF conjunction/disjunction.  The checker determines from
  the formula shape whether this yields one conjunctive case or two branches. -/
  | decomposeFormula (formula : NNFFormula Sig)
  /-- Two observed actions at the same (or provably equal) slot whose common rule
  has exactly one non-clashing action pattern for both: their evaluations
  coincide, *adding* per-argument `eqTerm` equations to the context. -/
  | stepActionEq (A₁ A₂ : GActionPattern Sig)
  /-- Rewrite an observed action along a context equation `eqTerm src dst`
  (either orientation): adds the observation with `src` replaced by `dst`. -/
  | rewriteObserved (A : GActionPattern Sig) (src dst : Sig.GTermPattern)
  /-- Rewrite a reachable fact along a context equation `eqTerm src dst`
  (either orientation): adds the equivalent normalized fact query with `src`
  replaced by `dst`, at the same state slot. -/
  | rewriteFact (F : GFactPattern Sig) (src dst : Sig.GTermPattern)
  /-- Decompose one context equation between two same-headed function
  applications into their per-argument equations. -/
  | decomposeTermEq (lhs rhs : Sig.GTermPattern)
  /-- Open a positive time existential whose body is a conjunction of signed
  atoms, introducing every atom at a fresh witness slot. -/
  | openExistsFormula (formula : NNFFormula Sig)
  /-- Two observations of `A` collide through a certified linear lineage
  bottoming at `Fr nPat` (`chainCollision_sound`) — *adds* their `eqIdx`. -/
  | chainUnique (A : GActionPattern Sig) (nPat : Sig.GTermPattern)
      (chain : List (GFactPattern Sig)) (off : Nat)

/-- A **refutation plan**: a tree whose internal nodes apply a `Reduction` (one
sub-plan per case) and whose leaves apply a `Closer`.  Emitted (untrusted) by the
solver, replayed (verified) into a `False`-derivation. -/
inductive Plan (Sig : GProtocolSignature) : Type where
  | close (c : Closer)
  | reduce (r : Reduction Sig) (cases : List (Plan Sig))

end TamaleanCore.Refutation
