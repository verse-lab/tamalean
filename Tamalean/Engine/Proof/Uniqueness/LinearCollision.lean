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
forms (`lineageChainsFrom`, `findChainCollisionFast`) return the plain searches' chains is in
`LineageTargetsSound.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine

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

/-- **The number of premises of the model's rules.**  A lineage chain takes each rule premise at
most once (`lineageChainsWith`), so it has at most this many links. -/
@[expose] def premiseSlots (registry : GRuleRegistry Sig) : Nat :=
  registry.rules.foldl (fun k lr => k + lr.rule.premises.length) 0

/-- A lineage chain as the search reads it: the metavariable of the fresh name at the bottom, and
the rule and premise of each link, top first. -/
abbrev LineageChain := Nat × List (Nat × Nat)

/-- The chains of length zero from `L`: each metavariable `m` of `L`, in the order of first
occurrence, whose `Fr(m)` a link from `L` may go down to (`admits`). -/
@[expose] def lineageBase (admits : GFactPattern Sig → Bool) (L : GFactPattern Sig) :
    List LineageChain :=
  L.metas.eraseDups.filterMap fun m =>
    if admits (.Fr (.metaVar m)) then some (m.val, []) else none

/-- **The lineage chains from `L` down to a fresh name**, depth first, in the order the rules and
their premises are listed: the chains of length zero (`lineageBase`) first, then for each rule
premise a link may go down to, the chains from the premise, the link in front.  `cover L` is the
test of a link from `L` (`none` where no link leaves `L`).  A chain takes each rule premise at
most once (`visited`), so it has at most `premiseSlots` links, and that fuel never stops it.  A
chain that took a premise twice would go around a loop of the rules; where the loop gives the
fact back as it was, the chain without the loop is among those found. -/
@[expose] def lineageChainsWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (cover : GFactPattern Sig → Option (GFactPattern Sig → Bool)) (off : Nat) :
    Nat → List (Nat × Nat) → GFactPattern Sig → List LineageChain
  | 0, _, L =>
    match cover L with
    | none => []
    | some admits => lineageBase admits L
  | fuel + 1, visited, L =>
    match cover L with
    | none => []
    | some admits =>
      lineageBase admits L ++
        (List.range registry.rules.length).flatMap fun ri =>
          match registry.rules[ri]? with
          | none => []
          | some lr =>
            (List.range lr.rule.premises.length).flatMap fun pi =>
              if visited.contains (ri, pi) then [] else
              let L' := chaseLevelF registry L ri pi off
              if admits L' && L'.isLinear then
                (lineageChainsWith registry cover off fuel ((ri, pi) :: visited) L').map
                  fun (m, tail) => (m, (ri, pi) :: tail)
              else []

/-- The test of a link from `L` as the search reads it: the facts the rules allow below `L`, read
once for `L` (`coverTargets`); none where no link from `L` passes. -/
@[expose] def lineageCover (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (L : GFactPattern Sig) : Option (GFactPattern Sig → Bool) :=
  let ts := coverTargets registry L
  if ts.isNone then none else some (targetsAdmit ts)

/-- The test of a link from `L` as the checker reads it (`lineageCoverCheck`). -/
@[expose] def lineageCoverPlain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (L : GFactPattern Sig) : Option (GFactPattern Sig → Bool) :=
  some (lineageCoverCheck registry L)

/-- **The lineage chains from `L`, the rules read once per fact** (`lineageCover`). -/
@[expose] def lineageChainsFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (off : Nat) (L : GFactPattern Sig) : List LineageChain :=
  lineageChainsWith registry (lineageCover registry) off (premiseSlots registry) [] L

/-- **The lineage chains from `L`, each link tested as the checker tests it**
(`lineageCoverCheck`).  The same chains (`lineageChainsFrom_eq_plain`). -/
@[expose] def lineageChainsFromPlain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (off : Nat) (L : GFactPattern Sig) : List LineageChain :=
  lineageChainsWith registry (lineageCoverPlain registry) off (premiseSlots registry) [] L

/-- Untrusted depth-`k` search: find a fresh meta `nPat` and chase indices such
that the reconstructed chain bottoms at `Fr nPat` and both `A`, `B` consume its
top.  Depth 0 (`A`, `B` consume `Fr nPat` directly) is the `[]` chain; deeper
chains take the chain below the top fact from `below` (the search's lineage table).  Everything
is re-checked by `decide`.

The consumption gate is the **theory-aware** `actionConsumesFactCheckCS`, matching
what the trusted `chainUnique` arm re-checks (`checkChainUniqueReduction`, whose
soundness is `chainCollisionCS_sound`) — and matching the lineage chains' links, whose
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
    (A B : GActionPattern Sig) (off : Nat)
    (below : GFactPattern Sig → Option (Nat × List (Nat × Nat))) :
    Option (Nat × List (Nat × Nat)) :=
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
    -- depth ≥ 1: a top fact `L_k` consumed by both, then its chain to `Fr`
    (List.range registry.rules.length).findSome? fun ri =>
      match registry.rules[ri]? with
      | none => none
      | some lr =>
        (List.range lr.rule.premises.length).findSome? fun pi =>
          let Lk := chaseLevelA registry A ri pi off
          if consumedByBoth Lk && Lk.isLinear then
            (below Lk).map fun (mval, tail) => (mval, (ri, pi) :: tail)
          else none


/-- **`findChainCollision`, the rules read once per action** (`consumeTargets`): each candidate
fact is tested against the facts the rules consume where they emit `A` and `B`, and the chain
below it is `below`'s.  The same answer (`findChainCollisionFast_eq`). -/
@[expose] def findChainCollisionFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (A B : GActionPattern Sig) (off : Nat)
    (below : GFactPattern Sig → Option (Nat × List (Nat × Nat))) :
    Option (Nat × List (Nat × Nat)) :=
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
            (below Lk).map fun (mval, tail) => (mval, (ri, pi) :: tail)
          else none

end Tamalean.Engine
