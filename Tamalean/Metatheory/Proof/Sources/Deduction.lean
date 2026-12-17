module

import Tamalean.Metatheory.Proof.Sources.TraceFacts
import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Metatheory.Proof.Sources.ConsumeBridgeSound
import Tamalean.Metatheory.Normalized.FreshnessSound
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Metatheory.Normalized.Semantics
public import Tamalean.Engine.Normalized.Freshness
public import Mathlib.Data.List.GetD

/-!
# Message-deduction rule-outs (no sources lemmas)

Covering `KU(s)` for a *fresh* secret `s` faces the generic attacker rules `pub`
and `gen_fresh` as sources.  Tamarin rules them out via sorts + freshness, with no
sources lemma; we do the same, generically:

* **`pub`** carries the side condition `isConst x`, so a `pub` step concluding
  `KU(s)` forces `IsConst s` — impossible for a fresh `s` (`pub_concludes_const`).
* **`gen_fresh`** consumes `Fr s`, which is linear and consumed once — so it cannot
  also be consumed by the protocol step that produced `s` (handled via
  `fresh_consumed_unique`, in the assembly).

Neither needs a source of the model; both are protocol-independent facts about
the fixed attacker rules.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A `pub` step that concludes `KU s` forces `s` to be a **constant** — its side
condition is `isConst x` and its sole conclusion is `KU x`.  Hence `pub` can never
produce `KU(s)` for a fresh `s` (combine with `IsFresh.not_const`). -/
theorem AttackerRules.pub_concludes_const {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) (hpub : (dt[p]'hp).lawfulRule = AttackerRules.pub Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hside : (dt[p]'hp).sideConditionsHold) :
    s.IsConst := by
  have hs : s = (dt[p]'hp).theory.normTerm
      (GTermPattern.x.eval (dt[p]'hp).valuation) := by
    rw [GStep.conclusion, hpub] at hconcl
    simp only [AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
      GFact.mapTerms, GFact.eval] at hconcl
    exact (GFact.KU.injEq .. ▸ hconcl)
  have := hside
  rw [GStep.sideConditionsHold, hpub] at this
  have hsc := this (.isConst GTermPattern.x) (by simp [AttackerRules.pub])
  rw [hs]
  simpa [GTermCondition.evalT] using hsc

/-- A `gen_fresh` step that concludes `KU s` **consumes** `Fr s` (its premise is
`Fr x`, its conclusion `KU x`).  Since `Fr s` is linear and consumed once, it
cannot also be the `Fr s` the protocol consumed to make `s` — the contradiction
that rules `gen_fresh` out, drawn (in the assembly) via `fresh_consumed_unique`. -/
theorem AttackerRules.genFresh_consumes_fresh {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) (hgf : (dt[p]'hp).lawfulRule = AttackerRules.genFresh Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) :
    GFact.Fr s ∈ filterLinear (dt[p]'hp).premise := by
  have hs : s = (dt[p]'hp).theory.normTerm
      (GTermPattern.x.eval (dt[p]'hp).valuation) := by
    rw [GStep.conclusion, hgf] at hconcl
    simp only [AttackerRules.genFresh, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
      GFact.mapTerms, GFact.eval] at hconcl
    exact (GFact.KU.injEq .. ▸ hconcl)
  rw [hs]
  refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
  rw [GStep.premise, hgf]
  simp only [AttackerRules.genFresh, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFact.eval]

end Tamalean.Metatheory
