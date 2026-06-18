import TamaleanCore.Refutation

/-!
# Refutation search (Phase A) — reserved namespace

This is the designated home of the **untrusted solver** that *constructs* a
`Refutation.Plan` — the backward, constraint-pushing search (Tamarin-style: push
hypotheses into context, let automation close branches, record the firing
reductions/closers as a `Plan`).  Being untrusted, it carries **no** soundness
obligation; the verified `Refutation.Checker.checkPlan` re-checks whatever it emits.

The three layers of the framework:
* `TamaleanCore.Refutation`          — the **plan** datatypes (`Plan`/`Reduction`/`Closer`);
* `TamaleanCore.Refutation.Search`   — this layer: **constructs** a plan (Phase A, untrusted);
* `TamaleanCore.Refutation.Checker`  — **checks** a plan + soundness (`checkPlan`/`checkPlan_sound`).

No solver is implemented yet; this file fixes the namespace so the search code has a
home that mirrors the plan/checker split.
-/

namespace TamaleanCore.Refutation.Search

end TamaleanCore.Refutation.Search
