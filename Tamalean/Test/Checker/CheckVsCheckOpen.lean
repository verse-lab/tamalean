module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `check` vs `check_open_partial`: plans as proof data, on small plans

The plan-taking tactics on MinimalPSK, each on a plan of a few nodes.  The sources are the
model's default ones, which the frontend derives from the registry; no plan below reaches an
attacker fact, so none depends on them.

* **A plan and what it stands for** (§0): `registerPlan`, replayed by hand through the verified
  lemmas of its reductions, and then accepted by `check`.
* **`check` and `check_open_partial` on one plan** (§1–§3).  Each has the kernel check the plan
  with an explicit leaf for every case, and the reflected closers close the leaves they judge
  closed; `check` takes only a plan whose every leaf the search's closers judge closed, and
  `check_open_partial` closes the other leaves with `omega` and `grind` where they do and hands
  back the rest.  The difference is visible **interactively in the info view**.  Put your
  cursor on the indicated lines and watch the goal state.
* **The step tactics** (§3–§4), which read a plan as a script, `rclose`, which closes the leaf by
  a closer, and `realize`, which states the leaf's constraints as hypotheses for a proof by hand.

Every proof is kernel-checked and depends only on `propext`, `Classical.choice`, `Quot.sound`
(see the `#print axioms` at the end) — the difference is *where the leaf reasoning happens*,
not the trust.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.CheckVsCheckOpen

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern
open Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Interactive

/-!
## 0. A plan, by hand and by `check`

`Register(a,b,n)@i & Register(c,d,n)@j ⟹ #i = #j`.  Negated: adds `#i ≠ #j` as a
hypothesis.
Plan: `solveAction` on each `Register` (its only emitter, `registerPsk`, consumes
`Fr n`), `freshUnique n` (both consume the same `Fr n`, so the steps coincide),
then `contra` (`#i = #j` vs `#i ≠ #j`), which the search judges closed.
-/

/-- `Register(a,b,n)` as a pattern, `a=?0, b=?1, n=?2`. -/
def regQ_ab : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 2]

/-- `Register(c,d,n)` as a pattern, sharing `n=?2`, with `c=?3, d=?4`. -/
def regQ_cd : GActionPattern protocolSig := .ProtoAction .Register [mv 3, mv 4, mv 2]

/-- The refutation **plan** for the register collision.  Linear: two `solveAction` reductions
adding the `registerPsk` steps at `i` and `j`, whose premise is `Fr n`, then `freshUnique`
adding `#i = #j`, whose only branch the search's syntactic closer judges closed. -/
def registerPlan : Refutation.Plan protocolSig :=
  .reduce (.solveAction ⟨0⟩ regQ_ab)
    [.reduce (.solveAction ⟨1⟩ regQ_cd)
      [.reduce (.freshUnique (mv 2)) []]]

/-- **Replaying `registerPlan` by hand** through the framework's verified
reduction/closer lemmas — `actionConsumesFactCS_sound` (the bridge `chainUnique` builds on),
`fresh_consumed_unique` (the `freshUnique` reduction), `omega`-via-`exact` (the
`contra` closer). No new infrastructure: the refutation vocabulary alone proves it.

MinimalPSK's carrier folds the model's `equations:` in, so normalization is not the
identity and the *legacy* identity-gated bridge no longer applies; the theory-aware
`actionConsumesFactCS_sound` does (same scan, the conditional law in place of the flag).
The consumed fact it surfaces is the normalized one, `Fr(normTerm n)` — all a collapsing
carrier pins — which is exactly what `fresh_consumed_unique` needs, at that term. -/
theorem register_fresh_unique_refute :
    ∀ (a b c d n : Term) (i j : Nat), registry.forallTraces fun dt =>
      registry.actionAtIdx dt (.ProtoAction .Register [a, b, n]) i ∧
          registry.actionAtIdx dt (.ProtoAction .Register [c, d, n]) j →
        i = j := by
  intro a b c d n i j dt htr hfu hAnd
  obtain ⟨hi, hj⟩ := hAnd
  set qv : protocolSig.TermValuation := fun id => [a, b, n, c, d].getD id.val (.const "")
    with hqv
  -- view the two observations as `regQ_*.eval qv`
  have hAi : regQ_ab.eval qv = GAction.ProtoAction Action.Register [a, b, n] := by
    simp [regQ_ab, GAction.eval, GTerm.eval, mv, qv]
  have hAj : regQ_cd.eval qv = GAction.ProtoAction Action.Register [c, d, n] := by
    simp [regQ_cd, GAction.eval, GTerm.eval, mv, qv]
  rw [← hAi] at hi
  rw [← hAj] at hj
  -- the checker's own reading of an observation *is* `evalT` of the query pattern
  have hi' : dt.actionAtIdx (regQ_ab.evalT registry.theory qv) i := hi
  have hj' : dt.actionAtIdx (regQ_cd.evalT registry.theory qv) j := hj
  -- each `Register` emitter consumes `Fr n` (linear)
  have hci := actionConsumesFactCS_sound registry (A := regQ_ab) (L := .Fr (mv 2)) (off := 3)
    (by decide) (by decide) (by decide) htr qv hi'
  have hcj := actionConsumesFactCS_sound registry (A := regQ_cd) (L := .Fr (mv 2)) (off := 5)
    (by decide) (by decide) (by decide) htr qv hj'
  rw [GFactPattern.evalT_freshVal registry.theory (by decide)] at hci
  rw [GFactPattern.evalT_freshVal registry.theory (by decide)] at hcj
  have hFr : (GFactPattern.Fr (mv 2)).evalT registry.theory
      (fun m => registry.theory.normTerm (qv m))
      = GFact.Fr (registry.theory.normTerm n) := by
    simp only [GFactPattern.evalT, GFact.eval, GTerm.eval, mv, qv,
      List.getD_cons_succ, List.getD_cons_zero]
    rw [registry.theory.normFact_eq]
    exact congrArg GFact.Fr (registry.theory.normTerm_idempotent n)
  rw [hFr] at hci hcj
  -- `freshUnique` : both consume the same `Fr n`, so the steps coincide → `#i = #j`
  -- (`contra` would refute `#i ≠ #j`; here the goal is the equality directly)
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)
  exact fresh_consumed_unique hwf htr hfu hi'.1 hj'.1 hci hcj

/-- The **same** collision lemma, by `check` on `registerPlan`: it takes the lemma to the
model's non-redundant traces through the bridge, negates the goal, seeds the constraint context
with the two observations and the index disequality, has the kernel check the plan with an
explicit leaf for every case (`checkLeafPlan_sound`), and closes the one leaf in Lean's
context. -/
theorem register_fresh_unique_check :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  check registerPlan

/-! ### The statements `check` takes

`check` works over non-redundant traces: it takes a lemma over every trace (`model.Holds φ`)
there through the bridge, and a statement over non-redundant traces as it is. -/

/-- The `Running("R","I",⟨⟨I,R⟩,n⟩)` antecedent as a pattern, `I=?0, R=?1, n=?2`. -/
def runningQ : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- The existential consequent's plan: the only emitter of the `Running` antecedent,
`i1Send`, logs the `Fresh(n)` witness in the same step, so one `solveAction` refutes the
negation. -/
def runningOriginPlan : Refutation.Plan protocolSig :=
  .reduce (.solveAction ⟨0⟩ runningQ) []

example :
    model.Holds (tamarinFormula
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  check runningOriginPlan

/-- A statement over non-redundant traces, entered as it is. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  check registerPlan

/-!
## The plan of §1–§3

A `Running` the commit agrees with and the commit itself consume the same fresh nonce — the
`Running` step directly, the commit through its `i1Send` producer — so `freshUnique` collides
the producer with the `Running` step, and the producer edge orders it below the commit.  The
plan stops there, at one leaf.
-/

/-- `Commit("I","R",⟨⟨A,B⟩,t⟩)` with `A=?0, B=?1, t=?2`. -/
def commitQA : GActionPattern protocolSig :=
  .ProtoAction .Commit [constP "I", constP "R", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- The chase: both observations to their emitters, the commit step's state fact, its premise 0,
to its producer `i1Send` (`solvePremise`, with the edge between the two), and the collision of
the two consumers of `Fr t`. -/
def runningBeforeCommitPlan : Refutation.Plan protocolSig :=
  .reduce (.solveAction ⟨0⟩ runningQ)
    [.reduce (.solveAction ⟨1⟩ commitQA)
      [.reduce (.solvePremise ⟨1⟩ 0)
        [.reduce (.freshUnique (mv 2))
          [.close .contra]]]]

/-!
## 1. `check` — a plan the search's closers judge closed

`check` reflects the negated property into a constraint context, has the kernel check the plan's
reductions (`checkLeafPlan … = some leaves`, lifted to the goal by `checkLeafPlan_sound`), and
closes each leaf by the reflected closer of the test that judges it closed, which the kernel
evaluates.  The plan must be *fully closed*: the search's closers must judge every leaf closed.
Here the leaf holds the negated consequent `¬(#j < #i)` next to the slot equation `#j = #p` of the
collision and the producer edge `#p < #i`, which the search's ordering refutes.

**Info view:** place the cursor at the start of `check …` to see the single goal; place it
just after — the goal is gone in one step, with no intermediate goals.
-/
theorem running_before_commit :
    model.Holds (tamarinFormula
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> #j < #i) := by
  check runningBeforeCommitPlan

/-- The weaker statement that the commit is not before the `Running`, on the same plan.  Its
leaf holds `#i < #j`, `#j = #p` and `#p < #i`: a cycle of orderings through the slot equation,
which the search's closer finds. -/
theorem commit_not_before_running :
    model.Holds (tamarinFormula
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> not (#i < #j)) := by
  check runningBeforeCommitPlan

/-!
## 2. A leaf with a disjunction: the plan splits it

The statement that the commit is neither before the `Running` nor at it.  Negated, its consequent
is the disjunction `#i < #j ∨ #i = #j`, which `runningBeforeCommitPlan` does not split.  Its leaf
holds that disjunction next to `#j = #p` and `#p < #i`.  Each disjunct closes a cycle with them,
but the search's closers read atoms, not the cases of a disjunction, so `check` rejects that plan
(the `example` below).  The plan that splits the disjunction (`Reduction.decomposeFormula`) has a
case for each disjunct, and the closers close both: one at once, which the plan leaves out, and
the other at its leaf.
-/

/-- The negated consequent `#i < #j ∨ #i = #j`, with `#j` at `#0` and `#i` at `#1`. -/
def beforeOrAt : NNFFormula protocolSig :=
  .or (.atom true (.tLt ⟨1⟩ ⟨0⟩)) (.atom true (.tEq ⟨1⟩ ⟨0⟩))

/-- `runningBeforeCommitPlan`, then the reduction that splits the disjunction. -/
def afterCommitPlan : Refutation.Plan protocolSig :=
  .reduce (.solveAction ⟨0⟩ runningQ)
    [.reduce (.solveAction ⟨1⟩ commitQA)
      [.reduce (.solvePremise ⟨1⟩ 0)
        [.reduce (.freshUnique (mv 2))
          [.reduce (.decomposeFormula beforeOrAt) [.close .contra]]]]]

theorem commit_after_running_hatch :
    model.Holds (tamarinFormula
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> not (#i < #j) & not (#i = #j)) := by
  check afterCommitPlan

/-- The search's closers do not judge the leaf of `runningBeforeCommitPlan` closed, so `check`
rejects that plan. -/
example : True := by
  fail_if_success
    have : model.Holds (tamarinFormula
        All A B t #i #j.
          Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
            ==> not (#i < #j) & not (#i = #j)) := by
      check runningBeforeCommitPlan
  trivial

/-!
## `check_open_partial` — a leaf no closer closes, handed back

A leaf no closer closes is closed in Lean's context by `check_open_partial` where `omega` and
`grind` close it, and handed back, as an ordinary goal, where they do not.  The register
collision of §0 with the trivial plan, which stops at the seed: the leaf holds the two `Register`
observations and `¬(#i = #j)`, and the contradiction needs what the plan's reductions would have
added (the only rule that logs `Register` consumes `Fr n`), which no hypothesis says.
`check_open_partial` hands the leaf back realized: the goal `False`, with the trace (`dt`, `htr`,
`hfu`, `hnonredundant`), a valuation `nv` of normal forms (`hnv`) and one of time points `iv`,
and the leaf's constraints as hypotheses `h0`, `h1` (the two observations) and `h2`
(`¬ iv 0 = iv 1`).

**Info view (the interactive showpiece):** put your cursor on the line immediately **after**
`check_open_partial`.  This is the constraint store made visible: what a human, or a proved
lemma about the trace, then has to discharge.  Here the lemma of §0 does.
-/
/-- The plan that stops at the seed. -/
def seedPlan : Refutation.Plan protocolSig := .close .contra

theorem register_fresh_unique_hatch :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  check_open_partial seedPlan
  -- ┌─ CURSOR HERE: the info view shows the open leaf, its constraints as hypotheses.
  -- └─ An observation over normal forms is the registry's reading of the same action.
  have hn (x y z : TermMetaId) (k : Nat) :
      registry.actionAtIdx dt (.ProtoAction .Register [nv x, nv y, nv z]) k ↔
        dt.actionAtIdx (.ProtoAction .Register [nv x, nv y, nv z]) k := by
    simp [GRuleRegistry.actionAtIdx, GTheory.normAction_eq, GAction.mapTerms, hnv]
  exact h2 (register_fresh_unique_refute (nv ⟨0⟩) (nv ⟨1⟩) (nv ⟨2⟩) (nv ⟨3⟩) (nv ⟨4⟩)
    (iv ⟨0⟩) (iv ⟨1⟩) dt htr hfu ⟨(hn ..).mpr h0, (hn ..).mpr h1⟩)

/-!
## 3. The same refutation by steps

The refutation of §2 by the step tactics: the plan's reductions one by one, each alone
(`rstep_raw`), then the step that splits the disjunction, whose one open case `rclose` closes by a
closer.

**Info view:** identical to `check` from the outside — the goal closes with no residual goals.
-/
theorem commit_after_running :
    model.Holds (tamarinFormula
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> not (#i < #j) & not (#i = #j)) := by
  refute_enter
  rstep_raw (.solveAction ⟨0⟩ runningQ)
  rstep_raw (.solveAction ⟨1⟩ commitQA)
  rstep_raw (.solvePremise ⟨1⟩ 0)
  rstep_raw (.freshUnique (mv 2))
  rstep_raw (.decomposeFormula beforeOrAt)
  rclose

/-!
## 4. Interactive mode — step through the reductions, watch the constraint store

`check` runs the *whole* plan in one step (no intermediate goals).
The **interactive** tactics from `RefutationInteractive` expose the interpreter's
per-step transition, so you apply one reduction at a time and see the reflected
constraint store (`⊢ CtxRealized registry dt ctx → False`) evolve in the info view —
the plan literal read as a tactic script.

We demo it on the simplest refutation, the register-collision `#i = #j`, so every
step is legible.
`refute_enter` numbers the universal term variables in binder order, so for
`All a b c d n …` the observation patterns are `a=0, b=1, c=2, d=3, n=4`: -/

/-- `Register(a,b,n)` in `refute_enter`'s binder-order numbering. -/
private def iobsAB : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 4]
/-- `Register(c,d,n)` in `refute_enter`'s binder-order numbering. -/
private def iobsCD : GActionPattern protocolSig := .ProtoAction .Register [mv 2, mv 3, mv 4]

/-- **The showpiece.**  Put your cursor at the start of each line and watch the
goal in the info view:

* after `refute_enter` — `⊢ CtxRealized … [Register…@0, Register…@1, ¬(#0 = #1)] → False`
  (the two antecedent observations and the negated consequent, reflected as a `Ctx`);
* after the first `rstep_raw (.solveAction …)` — the step of the first `Register`'s emitter
  (`registerPsk`), whose premise is `Fr n`, is prepended to the context;
* after the second — the same for the other `Register`;
* after `rstep_raw (.freshUnique …)` — the two fresh premises coincide, adding `#0 = #1` against
  `¬(#0 = #1)`: the search judges the one case closed, and the step closes it by the syntactic
  closer at once; goal solved.

The whole script is exactly `registerPlan` (above) read top-to-bottom. -/
theorem register_collision_interactive :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  rstep_raw (.solveAction ⟨0⟩ iobsAB)
  rstep_raw (.solveAction ⟨1⟩ iobsCD)
  rstep_raw (.freshUnique (mv 4))
  -- the step closes the proof: its only case is closed in Lean's context at once

/-- **The step by its name.**  After the two `solveAction` steps the leaf holds both
consumptions of `Fr n` and `¬(#i = #j)`.  `collide 4` identifies the steps that consume `Fr(?4)`,
the `freshUnique` step above, and the closers close its case. -/
theorem register_collision_collide :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  rstep_raw (.solveAction ⟨0⟩ iobsAB)
  rstep_raw (.solveAction ⟨1⟩ iobsCD)
  collide 4

/-- **The same leaf by hand.**  `realize` states its constraints as hypotheses (put the cursor
after it to read them): the two consumptions of `Fr n` are `h2` and `h16`, and `¬(#i = #j)` is
`h30`.  Two steps that consume one fresh name are one step (`Leaf.linPrem_fr_unique`), with the
fact `hff` that `realize` states from the registry's evidence. -/
theorem register_collision_realize :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  rstep_raw (.solveAction ⟨0⟩ iobsAB)
  rstep_raw (.solveAction ⟨1⟩ iobsCD)
  realize
  exact h30 (Leaf.linPrem_fr_unique hff htr hfu h16 h2)

/-- At the seed the closers have nothing to work with: where the two `Register` actions come
from is a source lookup, a step.  `rclose` fails. -/
example : True := by
  fail_if_success
    have : model.Holds (tamarinFormula
        All a b c d n #i #j.
          Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
      refute_enter
      rclose
  trivial

/-- **The greedy combinator.**  `refute` picks the reductions itself (the
interactive analogue of the plan synthesizer): place the cursor after
`refute_enter` to see the seed, then after `refute` to see it closed — with no
reduction named by hand. -/
theorem register_collision_auto :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  refute

/-!
## Same trust, three routes

All three are kernel-checked and axiom-clean.  `check` takes only a plan the search's closers
judge closed; the step tactics build the plan one step at a time, `rclose` closing a leaf by a
closer; `check_open_partial` lets you finish the leaves no closer closes interactively — the
leaves are the *only* difference, and it is visible above in the info view.
-/
#print axioms register_fresh_unique_refute
#print axioms register_fresh_unique_check
#print axioms running_before_commit
#print axioms commit_not_before_running
#print axioms commit_after_running
#print axioms commit_after_running_hatch
#print axioms register_fresh_unique_hatch
#print axioms register_collision_collide
#print axioms register_collision_realize

end Tamalean.Test.Checker.CheckVsCheckOpen
