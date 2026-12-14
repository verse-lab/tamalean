module

public import Tamalean.Engine.Proof.Sources.ConsumeBridge
public import Tamalean.Engine.Proof.Uniqueness.LineageCheck
public import Tamalean.Engine.Normalized.Linearity

/-!
# Linear-fact collision: injective uniqueness for any lineage depth

The unified `#i = #j` argument from two observations, for a lineage chain of **any
depth `k`** — direct (`k = 0`, the action consumes `Fr n`) and indirect (`k ≥ 1`,
the action consumes a state fact whose lineage bottoms at `Fr n`) are two points
on one induction.  Two actions consuming the top of a well-formed chain coincide
(`chainCollisionCS_sound`, `RefutationChecker`): by induction on the chain, the base
(`Fr n`) is
`fresh_consumed_unique`; the step routes each consumed instance to its producer
(`fact_origin`), uses the lineage cover to show those producers consume the next
fact down, applies the **IH to the producers** to collapse them to one step, whose
single non-`clash`ing conclusion forces the two instances equal, then
`linearCollision`.

The action→premise bridge it builds on (`actionConsumesFactCheckCS` /
`actionConsumesFactCS_sound`) lives in `ConsumeBridge`.  Even with hidden parameters
at every level, the per-observation consumed facts (`Cⁱ`, `Cʲ`, distinct ground
terms) are reconciled through the *producer*, not the consumer.

The proofs about these definitions are in `LinearCollisionSound.lean`; that the search's fast
forms (`factChainToFrFast`, `findChainCollisionFast`) return the plain searches' chains is in
`LineageTargetsSound.lean`.
-/

public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A lineage **chain** `[L_k, L_{k-1}, …, L_1]` (top first), bottoming at
`Fr nPat`.  `chainTop` is the consumed top fact (`Fr nPat` for the empty chain —
the *direct* case `k = 0`). -/
@[expose] def chainTop (nPat : Sig.GTermPattern) : List (GFactPattern Sig) → GFactPattern Sig
  | [] => .Fr nPat
  | L :: _ => L

/-- The chain is well-formed: each `L_m` is linear and links to the next fact
down (`L_{m-1}`, or `Fr nPat` at the bottom) by `lineageCoverCheck`.  Decidable;
`chainLinks _ _ [] = true` is the direct case. -/
@[expose] def chainLinks (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (nPat : Sig.GTermPattern) :
    List (GFactPattern Sig) → Bool
  | [] => true
  | L :: rest =>
    lineageCoverCheck registry L (chainTop nPat rest) && L.isLinear
      && chainLinks registry nPat rest

-- ============================================================================
-- Untrusted depth-`k` chain search + reconstruction (plan synthesis)
-- ============================================================================

/-- One chase step from an **action** `A`: rule `ri`'s premise `pi`, with `A`'s
match substituted and undetermined params renamed fresh at `off`.  The action is
auto-matched (first action of the rule matching `A`). -/
@[expose] def chaseLevelA (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A : GActionPattern Sig)
    (ri pi off : Nat) : GFactPattern Sig :=
  match registry.rules[ri]? with
  | none => .Fr (.metaVar ⟨0⟩)
  | some lr =>
    match (lr.rule.actions.findSome? fun a => matchActionPat a A []), lr.rule.premises[pi]? with
    | some σ, some fp => fp.subst (σ.toSubstOffset off)
    | _, _ => .Fr (.metaVar ⟨0⟩)

/-- One chase step from a **fact** `L`: rule `ri`'s premise `pi`, matching `L`
against the rule's (first matching) conclusion. -/
def chaseLevelF (registry : GRuleRegistry Sig) [RegistryCarrier registry] (L : GFactPattern Sig)
    (ri pi off : Nat) : GFactPattern Sig :=
  match registry.rules[ri]? with
  | none => .Fr (.metaVar ⟨0⟩)
  | some lr =>
    match (lr.rule.conclusions.findSome? fun c => matchFactPat c L []), lr.rule.premises[pi]? with
    | some σ, some fp => fp.subst (σ.toSubstOffset off)
    | _, _ => .Fr (.metaVar ⟨0⟩)

/-- Reconstruct the lineage chain `[L_k, …, L_1]` from the per-level chase indices
(top first), starting from action `A`.  Identical to what the search uses, so the
`chain` fed to `chainCollisionCS_sound` is well-defined; `decide` re-checks it. -/
@[expose] def buildChainF (registry : GRuleRegistry Sig) [RegistryCarrier registry] (off : Nat) :
    GFactPattern Sig → List (Nat × Nat) → List (GFactPattern Sig)
  | _, [] => []
  | L, (ri, pi) :: rest =>
    let L' := chaseLevelF registry L ri pi off
    L' :: buildChainF registry off L' rest

@[expose] def buildChain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A : GActionPattern Sig) (off : Nat) :
    List (Nat × Nat) → List (GFactPattern Sig)
  | [] => []
  | (ri, pi) :: rest =>
    let Lk := chaseLevelA registry A ri pi off
    Lk :: buildChainF registry off Lk rest

/-- **The facts a link from `Lm` may go down to**, read off the rules once for `Lm`: `none` where
no link from `Lm` passes (its carrier gate fails, a rule has two conclusions that can produce
`Lm`, or one that can but does not match it); otherwise, for each conclusion that can produce
`Lm` (one that does not `clash` with it), the premises of its rule that the match determines,
instantiated.  A link from `Lm` down to `Lprev` passes exactly where `Lprev` is among the facts of
every such conclusion (`targetsAdmit`; `lineageCoverCheck_eq_targets`), so a search that tests
many links from one fact scans the rules once for it, not once for each link. -/
@[expose] def coverTargets (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Lm : GFactPattern Sig) :
    Option (List (List (GFactPattern Sig))) :=
  if certFactGate registry Lm &&
      registry.rules.all (fun lr =>
        decide ((lr.rule.conclusions.filter fun fp => !fp.clash Lm).length ≤ 1) &&
        lr.rule.conclusions.all fun fp => fp.clash Lm || (matchFactPat fp Lm []).isSome) then
    some (registry.rules.flatMap fun lr => lr.rule.conclusions.filterMap fun fp =>
      if fp.clash Lm then none
      else (matchFactPat fp Lm []).map fun σ => lr.rule.premises.filterMap fun gp =>
        if gp.metas.all (· ∈ fp.metas) then some (gp.subst σ.toSubst) else none)
  else none

/-- **The facts an action consumes**, read off the rules once for `A`: `none` where a rule action
that can emit `A` does not match it (no fact passes `actionConsumesScan`); otherwise, for each
rule action that can emit `A`, its rule's premises instantiated by the match (undetermined
parameters at `off` and above).  `L` passes the scan exactly where it is among the premises of
every such action (`actionConsumesScan_eq_targets`). -/
@[expose] def consumeTargets (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A : GActionPattern Sig) (off : Nat) :
    Option (List (List (GFactPattern Sig))) :=
  if registry.rules.all (fun lr =>
      lr.rule.actions.all fun ap => ap.clash A || (matchActionPat ap A []).isSome) then
    some (registry.rules.flatMap fun lr => lr.rule.actions.filterMap fun ap =>
      if ap.clash A then none
      else (matchActionPat ap A []).map fun σ =>
        lr.rule.premises.map fun fp => fp.subst (σ.toSubstOffset off))
  else none

/-- `X` is among the facts of every list of `ts` (`coverTargets`, `consumeTargets`); nothing is
where `ts` is `none`. -/
@[expose] def targetsAdmit : Option (List (List (GFactPattern Sig))) → GFactPattern Sig → Bool
  | none, _ => false
  | some ts, X => ts.all fun t => t.any fun Y => decide (Y = X)

/-- DFS from a fact `L` down to a `Fr`: either `L` links to `Fr (metaVar m)` for
some determined meta `m` (base), or chase `L` one level and recurse.  Returns the
nonce meta value and the lower-level chase indices. -/
@[expose] def factChainToFr (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (L : GFactPattern Sig)
    (off fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  match L.metas.findSome? fun m =>
      if lineageCoverCheck registry L (.Fr (.metaVar m)) && decide (m.val < off) then
        some m.val else none with
  | some mval => some (mval, [])
  | none =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      (List.range registry.rules.length).findSome? fun ri =>
        match registry.rules[ri]? with
        | none => none
        | some lr =>
          (List.range lr.rule.premises.length).findSome? fun pi =>
            let L' := chaseLevelF registry L ri pi off
            if lineageCoverCheck registry L L' && L'.isLinear then
              (factChainToFr registry L' off fuel).map fun (mval, tail) => (mval, (ri, pi) :: tail)
            else none

/-- **`factChainToFr`, the rules read once per fact** (`coverTargets`): the same depth-first
search, where each link from `L` is a test of the next fact against the facts the rules allow below
`L`, and a fact no link leaves (`coverTargets` is `none`) ends the search at once.  The same answer
(`factChainToFrFast_eq`). -/
@[expose] def factChainToFrFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (L : GFactPattern Sig)
    (off fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  let ts := coverTargets registry L
  if ts.isNone then none else
  match L.metas.findSome? fun m =>
      if targetsAdmit ts (.Fr (.metaVar m)) && decide (m.val < off) then
        some m.val else none with
  | some mval => some (mval, [])
  | none =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      (List.range registry.rules.length).findSome? fun ri =>
        match registry.rules[ri]? with
        | none => none
        | some lr =>
          (List.range lr.rule.premises.length).findSome? fun pi =>
            let L' := chaseLevelF registry L ri pi off
            if targetsAdmit ts L' && L'.isLinear then
              (factChainToFrFast registry L' off fuel).map fun (mval, tail) =>
                (mval, (ri, pi) :: tail)
            else none

/-- Untrusted depth-`k` search: find a fresh meta `nPat` and chase indices such
that the reconstructed chain bottoms at `Fr nPat` and both `A`, `B` consume its
top.  Depth 0 (`A`, `B` consume `Fr nPat` directly) is the `[]` chain; deeper
chains recurse via `factChainToFr`.  Everything is re-checked by `decide`.

The consumption gate is the **theory-aware** `actionConsumesFactCheckCS`, matching
what the trusted `chainUnique` arm re-checks (`checkChainUniqueReduction`, whose
soundness is `chainCollisionCS_sound`) — and matching `factChainToFr`'s links, whose
`lineageCoverCheck` is already `certFactGate`-gated.  A free carrier passes
`certActionGate` outright, so such a model's search result is
what it always was; a carrier that folds a model's `equations:` in gets candidates where
an identity-normalizing check would have returned none at all.  The search itself
carries no soundness obligation — every proposal is re-checked by `decide` downstream.

`actionConsumesFactCheckCS` is the carrier gate of the action and a scan of the rules
(`actionConsumesScan`); the gate reads the action alone, so the search tests it once for each of
the two actions, and scans for each candidate fact: the same answer, without the gate's walk over
the registry's rules at every candidate. -/
@[expose] def findChainCollision (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A B : GActionPattern Sig)
    (off fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  -- `actionConsumesFactCheckCS registry A L off`, for both actions, the gates tested once
  if !(certActionGate registry A && certActionGate registry B) then none else
  let consumedByBoth := fun (L : GFactPattern Sig) =>
    actionConsumesScan registry A L off && actionConsumesScan registry B L off
  -- depth 0: direct consumption of `Fr nPat`
  match A.metas.findSome? fun m =>
      if consumedByBoth (.Fr (.metaVar m)) && decide (m.val < off) then some m.val
      else none with
  | some mval => some (mval, [])
  | none =>
    -- depth ≥ 1: a top fact `L_k` consumed by both, then chase to `Fr`
    (List.range registry.rules.length).findSome? fun ri =>
      match registry.rules[ri]? with
      | none => none
      | some lr =>
        (List.range lr.rule.premises.length).findSome? fun pi =>
          let Lk := chaseLevelA registry A ri pi off
          if consumedByBoth Lk && Lk.isLinear then
            (factChainToFr registry Lk off fuel).map fun (mval, tail) => (mval, (ri, pi) :: tail)
          else none


/-- **`findChainCollision`, the rules read once per action** (`consumeTargets`): each candidate
fact is tested against the facts the rules consume where they emit `A` and `B`, and the chain
below it is `factChainToFrFast`'s.  The same answer (`findChainCollisionFast_eq`). -/
@[expose] def findChainCollisionFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A B : GActionPattern Sig)
    (off fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  if !(certActionGate registry A && certActionGate registry B) then none else
  let ta := consumeTargets registry A off
  let tb := consumeTargets registry B off
  if ta.isNone || tb.isNone then none else
  match A.metas.findSome? fun m =>
      if (targetsAdmit ta (.Fr (.metaVar m)) && targetsAdmit tb (.Fr (.metaVar m)))
          && decide (m.val < off) then some m.val
      else none with
  | some mval => some (mval, [])
  | none =>
    (List.range registry.rules.length).findSome? fun ri =>
      match registry.rules[ri]? with
      | none => none
      | some lr =>
        (List.range lr.rule.premises.length).findSome? fun pi =>
          let Lk := chaseLevelA registry A ri pi off
          if (targetsAdmit ta Lk && targetsAdmit tb Lk) && Lk.isLinear then
            (factChainToFrFast registry Lk off fuel).map fun (mval, tail) => (mval, (ri, pi) :: tail)
          else none

end Tamalean.Core
