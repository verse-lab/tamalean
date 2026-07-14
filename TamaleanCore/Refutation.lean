import TamaleanCore.Deduction
import TamaleanCore.TraceFormula

/-!
# Refutation plans: a generic constraint-refutation framework

Tamarin proves a ∀-trace property `φ` by **refuting `¬φ`**: it negates the
property, seeds a *constraint system* with the resulting hypotheses, applies sound
**reduction rules** that refine/case-split the system, and **closes every branch
by contradiction**.  This module is the verified-checker side of that, generic
over the property — not specialised to secrecy.

## Constraints = hypotheses

We do **not** deeply embed a constraint algebra.  A "constraint" is just a Lean
`Prop` about the trace, living as a hypothesis in the proof context:
`dt.actionAtIdx A i`, `f ∈ s` (a fact in a reachable state), `dt[p].lawfulRule = R`,
`i < j`, `IsFresh t`, `Fr t ∈ filterLinear dt[p].premise`, …  The goal, after the
negated property is introduced, is `False`; a refutation derives it.

## Reductions (verified) — "hypotheses ⟹ finite case-split"

Each reduction is one of the **already-verified primitives**, read as: given some
hypotheses, produce a finite disjunction of refined hypothesis-sets.
* `producer F`     — `Sources.producer`: a reachable `F` was concluded by an
  earlier step firing one of `(resolveSources … F).rules`; case-split over them,
  each case adding the rule, its conclusion, side-conditions, and premises.
* `consumes A L`   — `actionConsumes_state` (`ConsumeBridge`): `A@i` puts `L` in the
  prior state (e.g. `K(s) ⇒ KU(s)`).
* `actionOrigin A` — `actionAtIdx_origin`: `A@i` was emitted by step `i`.
* `freshUnique n`   — `fresh_consumed_unique`: the two steps that consume `Fr n`
  coincide, *adding* `#i = #j` (`contra`/`omega` then refutes it against `#i ≠ #j`).
* *(extensible: add a constructor + its replay-dispatch, no framework change.)*

The message-deduction *rule-outs* need **no new reduction**: `producer` already
surfaces the producer rule's conclusion and `sideConditionsHold`, so `contra` —
with `pub_concludes_const`, a `kuApply_concludes_func`, and
`IsFresh.not_const`/`not_func` tagged — closes the `pub`/`kuApply` cases directly;
`gen_fresh` additionally uses `freshUnique` (its `Fr s` premise vs the antecedent's
`Fr s` consumer).

## Closer (verified) — "the accumulated hypotheses are inconsistent ⟹ `False`"

There is exactly **one** closer: `contra`.  It is a single generic contradiction
tactic run over the proof context — `simp_all` with the framework's structural
lemmas tagged (`IsFresh.not_const`, `IsFresh.not_func`, `clash_sound`, …), `omega`
for ℕ ordering, `grind` as a fallback.  Those are *facets of the one tactic*, not
separate closers: an ordering clash (`#i = #j` vs `#i ≠ #j`), a `clash`-derived
`≠` against an `=`, and the freshness contradictions all fall to the same call.

The message-deduction *rule-outs* (`pub`/`gen_fresh`/`kuApply` cannot produce a
fresh `KU(s)`) are not closers either — they are fact-surfacing *reductions* (see
above) that add `IsConst s` / `s = func …` / `Fr s ∈ premise@p`, after which
`contra` finds the inconsistency against `IsFresh s`.

The rule: a verified lemma concluding `False` directly is the only thing that
would be a closer — and in practice every such lemma decomposes into a
fact-surfacing reduction plus `contra`.  So **a new impossibility is always a new
reduction, never a new closer.**  `contra` does not pin the exact contradiction
proof in the plan, but it is kernel-checked regardless, and the solver only emits
it where it has already found the inconsistency.

## Plan = a tree; replay = the checker

A `Plan` is a tree: internal nodes apply a `Reduction` (with one sub-plan per
case), leaves apply a `Closer`.  The **replay** tactic (Phase B, to come)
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
* **Secrecy** (later) `Secret(s)@i ⟹ ¬K(s) | Reveal`: negate; `consumes` `K(s)`
  into `KU(s)`; iterate `producer` on `KU`/`KD`; the `pub`/`gen_fresh`/`kuApply`
  branches surface `IsConst s` / `Fr s ∈ premise` / `s = func …` (reductions) and
  `contra` closes them against `IsFresh s`; `coerce`/`sdec`/`fst`/`snd` recurse;
  the branch bottoms at the `revealPsk` terminal, where `contra` refutes `¬Reveal`.

The framework is unchanged across these; only the plans (and the solver's search)
differ.  This file fixes the **datatypes** (the Phase-A→B contract); the replay
checker and the solver build against them.
-/

namespace TamaleanCore.Refutation

variable {Sig : GProtocolSignature}

/-- The sole leaf closer: the accumulated hypotheses are inconsistent, discharged
by a generic contradiction tactic (`simp_all` with the framework's structural
lemmas tagged, `omega` for ℕ ordering, `grind` fallback).  Every former bespoke
closer — ordering, `clash`, the rule-outs — is subsumed; a new impossibility is
always a new *reduction* that surfaces facts, never a new closer. -/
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
  /-- Decompose one NNF conjunction/disjunction.  The checker determines from
  the formula shape whether this yields one conjunctive case or two branches. -/
  | decomposeFormula (formula : NNFFormula Sig)

/-- A **refutation plan**: a tree whose internal nodes apply a `Reduction` (one
sub-plan per case) and whose leaves apply a `Closer`.  Emitted (untrusted) by the
solver, replayed (verified) into a `False`-derivation. -/
inductive Plan (Sig : GProtocolSignature) : Type where
  | close (c : Closer)
  | reduce (r : Reduction Sig) (cases : List (Plan Sig))

end TamaleanCore.Refutation
