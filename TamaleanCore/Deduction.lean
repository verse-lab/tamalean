import TamaleanCore.Sources
import TamaleanCore.ConsumeBridge
import TamaleanCore.Attacker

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

Neither needs a `TermSourceRefinement`; both are protocol-independent facts about
the fixed attacker rules.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A `pub` step that concludes `KU s` forces `s` to be a **constant** — its side
condition is `isConst x` and its sole conclusion is `KU x`.  Hence `pub` can never
produce `KU(s)` for a fresh `s` (combine with `IsFresh.not_const`). -/
theorem AttackerRules.pub_concludes_const {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) (hpub : (dt[p]'hp).lawfulRule = AttackerRules.pub Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hside : (dt[p]'hp).sideConditionsHold) :
    s.IsConst := by
  have hs : s = AttackerRules.x.eval (dt[p]'hp).valuation := by
    rw [GStep.conclusion, hpub] at hconcl
    simp only [AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, GFactPattern.eval] at hconcl
    exact (GFact.KU.injEq .. ▸ hconcl)
  have := hside
  rw [GStep.sideConditionsHold, hpub] at this
  have hsc := this (.isConst AttackerRules.x) (by simp [AttackerRules.pub])
  rw [hs]; simpa [GTermCondition.eval] using hsc

end TamaleanCore
