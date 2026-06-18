import TamaleanCore.Refutation
import TamaleanCore.ConsumeBridge
import TamaleanCore.Freshness
import TamaleanCore.DSL
import TamaleanMinimalExample.Registry
import TamaleanMinimalExample.Properties

/-!
# Hand-written refutation plans, replayed against the existing Tamarin lemmas

This validates the refutation framework (`TamaleanCore.Refutation`) end-to-end on a
property `tamarin_check` already proves: `register_fresh_unique`, the depth-0
collision.  We (a) write the `Plan` value the solver would emit, and (b) *replay*
it by hand — applying each reduction's verified lemma and closing with `contra` —
showing the reduction/closer vocabulary composes into a real proof.  The interpreter
tactic will later mechanise exactly this replay.

`Register(a,b,n)@i & Register(c,d,n)@j ⟹ #i = #j`.  Negated: adds `#i ≠ #j` as a
hypothesis.
Plan: `consumes` on each `Register` (each emitter — only `registerPsk` — consumes
`Fr n`), `freshUnique n` (both consume the same `Fr n`, so the steps coincide),
then `contra` (`#i = #j` vs `#i ≠ #j`).
-/

namespace TamaleanMinimalExample.RefutationPlans

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry

/-- `Register(a,b,n)` as a pattern, `a=?0, b=?1, n=?2`. -/
def regQ_ab : GActionPattern protocolSig := .ProtoAction .register [mv 0, mv 1, mv 2]

/-- `Register(c,d,n)` as a pattern, sharing `n=?2`, with `c=?3, d=?4`. -/
def regQ_cd : GActionPattern protocolSig := .ProtoAction .register [mv 3, mv 4, mv 2]

/-- The refutation **plan** for `register_fresh_unique` (the solver's target output).
Linear: two `consumes` reductions surfacing `Fr n ∈ premise` at `i` and `j`, then
`freshUnique` adding `#i = #j`, then `contra`. -/
def registerPlan : Refutation.Plan protocolSig :=
  .reduce (.consumes regQ_ab (.Fr (mv 2)) 3)
    [.reduce (.consumes regQ_cd (.Fr (mv 2)) 5)
      [.reduce (.freshUnique (mv 2))
        [.close .contra]]]

/-- **Replaying `registerPlan` by hand** through the framework's verified
reduction/closer lemmas — `actionConsumesFactU_sound` (the `consumes` reduction),
`fresh_consumed_unique` (the `freshUnique` reduction), `omega`-via-`exact` (the
`contra` closer). No new infrastructure: the refutation vocabulary alone proves it. -/
theorem register_fresh_unique_refute :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  intro a b c d n i j dt htr hfu hAnd
  obtain ⟨hi, hj⟩ := hAnd
  set qv : protocolSig.TermValuation := fun id => [a, b, n, c, d].getD id.val (.const "")
    with hqv
  -- view the two observations as `regQ_*.eval qv`
  have hAi : regQ_ab.eval qv = GAction.ProtoAction Action.register [a, b, n] := by
    simp [regQ_ab, GActionPattern.eval, GTermPattern.eval, mv, qv]
  have hAj : regQ_cd.eval qv = GAction.ProtoAction Action.register [c, d, n] := by
    simp [regQ_cd, GActionPattern.eval, GTermPattern.eval, mv, qv]
  rw [← hAi] at hi
  rw [← hAj] at hj
  -- `consumes` ×2 : each `Register` emitter consumes `Fr n` (linear)
  have hci := actionConsumesFactU_sound registry (A := regQ_ab) (L := .Fr (mv 2)) (off := 3)
    (by decide) (by decide) (by decide) htr qv hi
  have hcj := actionConsumesFactU_sound registry (A := regQ_cd) (L := .Fr (mv 2)) (off := 5)
    (by decide) (by decide) (by decide) htr qv hj
  rw [GFactPattern.eval_freshVal (by decide)] at hci
  rw [GFactPattern.eval_freshVal (by decide)] at hcj
  have hFr : (GFactPattern.Fr (mv 2)).eval qv = GFact.Fr n := by
    simp [GFactPattern.eval, mv, qv]
  rw [hFr] at hci hcj
  -- `freshUnique` : both consume the same `Fr n`, so the steps coincide → `#i = #j`
  -- (`contra` would refute `#i ≠ #j`; here the goal is the equality directly)
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)
  exact fresh_consumed_unique hwf htr hfu hi.1 hj.1 hci hcj

end TamaleanMinimalExample.RefutationPlans
