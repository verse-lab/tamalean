import TamaleanCore.ConsumeBridge
import TamaleanCore.LineageCheck

/-!
# Linear-fact collision: injective uniqueness for any lineage depth

The unified `#i = #j` argument from two observations, for a lineage chain of **any
depth `k`** — direct (`k = 0`, the action consumes `Fr n`) and indirect (`k ≥ 1`,
the action consumes a state fact whose lineage bottoms at `Fr n`) are two points
on one induction.  Two actions consuming the top of a well-formed chain coincide
(`chainCollision_sound`): by induction on the chain, the base (`Fr n`) is
`fresh_consumed_unique`; the step routes each consumed instance to its producer
(`fact_origin`), uses the lineage cover to show those producers consume the next
fact down, applies the **IH to the producers** to collapse them to one step, whose
single non-`clash`ing conclusion forces the two instances equal, then
`linearCollision`.

The action→premise bridge it builds on (`actionConsumesFactCheckU` /
`actionConsumesFactU_sound`, and its theory-aware twin `actionConsumesFactCheckCS` /
`actionConsumesFactCS_sound`) lives in `ConsumeBridge`.  Even with hidden parameters
at every level, the per-observation consumed facts (`Cⁱ`, `Cʲ`, distinct ground
terms) are reconciled through the *producer*, not the consumer.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- Two elements of a list of length `≤ 1` are equal. -/
private theorem eq_of_mem_length_le_one {α : Type*} {l : List α} (h : l.length ≤ 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at ha
  · rw [List.mem_singleton] at ha hb; rw [ha, hb]
  · simp only [List.length_cons] at h; omega

/-- The `prod≤1` half of `lineageCoverCheck`, as a standalone fact: each rule has
at most one conclusion that does not `clash` with `Lm`. -/
theorem lineageCover_prod_le_one (registry : GRuleRegistry Sig) {Lm Lprev : GFactPattern Sig}
    (hchk : lineageCoverCheck registry Lm Lprev = true) {lr : GLawfulProtocolRule Sig}
    (hmem : lr ∈ registry.rules) :
    (lr.rule.conclusions.filter fun fp => !fp.clash Lm).length ≤ 1 := by
  have hchk' := Bool.and_eq_true_iff.mp (by
    simpa only [lineageCoverCheck] using hchk)
  obtain ⟨_, hchk⟩ := hchk'
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hmem
  have hcj := (List.all_eq_true.mp hchk) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  rw [Bool.and_eq_true] at hcj
  exact of_decide_eq_true hcj.1

/-- A lineage **chain** `[L_k, L_{k-1}, …, L_1]` (top first), bottoming at
`Fr nPat`.  `chainTop` is the consumed top fact (`Fr nPat` for the empty chain —
the *direct* case `k = 0`). -/
def chainTop (nPat : Sig.GTermPattern) : List (GFactPattern Sig) → GFactPattern Sig
  | [] => .Fr nPat
  | L :: _ => L

/-- The chain is well-formed: each `L_m` is linear and links to the next fact
down (`L_{m-1}`, or `Fr nPat` at the bottom) by `lineageCoverCheck`.  Decidable;
`chainLinks _ _ [] = true` is the direct case. -/
def chainLinks (registry : GRuleRegistry Sig) (nPat : Sig.GTermPattern) :
    List (GFactPattern Sig) → Bool
  | [] => true
  | L :: rest =>
    lineageCoverCheck registry L (chainTop nPat rest) && L.isLinear
      && chainLinks registry nPat rest

/-- The top fact of a well-formed chain is linear (`Fr nPat` for the empty
chain). -/
theorem chainTop_isLinear (registry : GRuleRegistry Sig) {nPat : Sig.GTermPattern} :
    ∀ {chain : List (GFactPattern Sig)}, chainLinks registry nPat chain = true →
      (chainTop nPat chain).isLinear = true
  | [], _ => rfl
  | _ :: _, h => by simp only [chainLinks, Bool.and_eq_true] at h; exact h.1.2

/-- The normalized instance of a `Fr` pattern, unfolded once. -/
private theorem evalT_Fr (T : GTheory Sig) (nPat : Sig.GTermPattern)
    (ρ : Sig.TermValuation) :
    (GFactPattern.Fr nPat).evalT T ρ = GFact.Fr (T.normTerm (nPat.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]

/-- **Chain uniqueness.**  The top of a well-formed chain is uniquely produced:
fold `uniquelyProduced_link_check` along the chain down to `produced_Fr_le_one`.
Holds for any valuation `V` agreeing with `qv` below `off` (so `Fr nPat`'s nonce
is `nPat.eval qv`).  Read modulo the theory, as `lineageCoverCheck`'s soundness is. -/
theorem chainUniquelyProduced (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {nPat : Sig.GTermPattern} {off : Nat} (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) :
    ∀ (chain : List (GFactPattern Sig)), chainLinks registry nPat chain = true →
    ∀ (V : Sig.TermValuation), (∀ id : TermMetaId, id.val < off → V id = qv id) →
      dt.produced ((chainTop nPat chain).evalT registry.theory V) ≤ 1
  | [], _, V, hV => by
    simp only [chainTop]
    rw [GFactPattern.evalT_congr registry.theory (GFactPattern.Fr nPat)
      (fun id hid => hV id (Nat.lt_of_lt_of_le (metaCeil_gt hid) hnoff)),
      evalT_Fr]
    exact produced_Fr_le_one hwf htr hfu (registry.theory.normTerm (nPat.eval qv))
  | L :: rest, hlinks, V, hV => by
    simp only [chainLinks, Bool.and_eq_true] at hlinks
    obtain ⟨⟨hcov, _⟩, hrest⟩ := hlinks
    simp only [chainTop]
    exact uniquelyProduced_link_check registry htr (Lm := L) (Lprev := chainTop nPat rest) V
      (chainTop_isLinear registry hrest) hcov
      (chainUniquelyProduced registry hwf hnoff htr hfu qv rest hrest V hV)

/-- **Depth-`k` collision (the unifying lemma).**  Two steps `x`, `y` that each
consume the top fact of a well-formed chain — under valuations `vx`, `vy` agreeing
with `qv` below `off` — are the same step.  By induction on the chain:

* **base** (`k = 0`, top `= Fr nPat`): both consume `Fr n`, so `x = y` by
  `fresh_consumed_unique`;
* **step** (`L :: rest`): each consumed `L`-instance was produced by a step
  (`fact_origin`) that — by the lineage cover — consumes the next fact down; the
  **IH on those producers** collapses them to one step `p`; `p`'s single
  non-`clash`ing `L`-conclusion forces the two `L`-instances equal; `linearCollision`
  (with `chainUniquelyProduced`) then gives `x = y`.

`fresh_consumed_unique` is the `k = 0` case; the old direct/indirect split is now
two points on one induction.  Everything is read **modulo the theory**: a carrier that
folds a model's `equations:` into itself pins only the normalized instances, and those
are exactly what a step's premise and conclusion multisets hold. -/
theorem chainConsumersCollide (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {nPat : Sig.GTermPattern} {off : Nat} (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) :
    ∀ (chain : List (GFactPattern Sig)), chainLinks registry nPat chain = true →
    ∀ (vx vy : Sig.TermValuation),
      (∀ id : TermMetaId, id.val < off → vx id = qv id) →
      (∀ id : TermMetaId, id.val < off → vy id = qv id) →
    ∀ {x y : Nat} (hx : x < dt.length) (hy : y < dt.length),
      (chainTop nPat chain).evalT registry.theory vx ∈ filterLinear (dt[x]'hx).premise →
      (chainTop nPat chain).evalT registry.theory vy ∈ filterLinear (dt[y]'hy).premise →
      x = y := by
  obtain ⟨sf, hsteps⟩ := htr
  intro chain
  induction chain with
  | nil =>
    intro _ vx vy hvx hvy x y hx hy hgx hgy
    simp only [chainTop] at hgx hgy
    rw [GFactPattern.evalT_congr registry.theory (GFactPattern.Fr nPat)
      (fun id hid => hvx id (Nat.lt_of_lt_of_le (metaCeil_gt hid) hnoff)), evalT_Fr] at hgx
    rw [GFactPattern.evalT_congr registry.theory (GFactPattern.Fr nPat)
      (fun id hid => hvy id (Nat.lt_of_lt_of_le (metaCeil_gt hid) hnoff)), evalT_Fr] at hgy
    exact fresh_consumed_unique hwf ⟨sf, hsteps⟩ hfu hx hy hgx hgy
  | cons L rest ih =>
    intro hlinks vx vy hvx hvy x y hx hy hgx hgy
    have hlinksFull := hlinks
    simp only [chainLinks, Bool.and_eq_true] at hlinks
    obtain ⟨⟨hcov, hLlin⟩, hrest⟩ := hlinks
    simp only [chainTop] at hgx hgy
    -- producers of the two consumed `L`-instances
    obtain ⟨_, _, hprex, htransx⟩ := hsteps.decompose hx
    obtain ⟨px, hpxlen, _, hCxconcl, hpxreg, _⟩ :=
      fact_origin hprex (htransx.premise_avail _ (Multiset.mem_of_mem_filter hgx))
    obtain ⟨_, _, hprey, htransy⟩ := hsteps.decompose hy
    obtain ⟨py, hpylen, _, hCyconcl, hpyreg, _⟩ :=
      fact_origin hprey (htransy.premise_avail _ (Multiset.mem_of_mem_filter hgy))
    have hCxfl : L.evalT registry.theory vx ∈ filterLinear (dt[px]'hpxlen).conclusion :=
      Multiset.mem_filter.mpr ⟨hCxconcl,
        GFactPattern.isPersistent_evalT_eq_false registry.theory hLlin _⟩
    have hCyfl : L.evalT registry.theory vy ∈ filterLinear (dt[py]'hpylen).conclusion :=
      Multiset.mem_filter.mpr ⟨hCyconcl,
        GFactPattern.isPersistent_evalT_eq_false registry.theory hLlin _⟩
    -- the producing steps, with their own prefixes (what the carrier gate needs)
    obtain ⟨_, _, hprepx, htranspx⟩ := hsteps.decompose hpxlen
    obtain ⟨_, _, hprepy, htranspy⟩ := hsteps.decompose hpylen
    -- the producers consume the next fact down (lineage cover: produces ⇒ consumes)
    have hconsx : (chainTop nPat rest).evalT registry.theory vx
        ∈ filterLinear (dt[px]'hpxlen).premise := by
      have h1 : 1 ≤ (dt[px]'hpxlen).linConsumes
          ((chainTop nPat rest).evalT registry.theory vx) :=
        le_trans (by rw [GStep.linProduces]; exact Multiset.count_pos.mpr hCxfl)
          (linProduces_le_linConsumes_of_lineageCover registry
            (chainTop_isLinear registry hrest) hcov vx hprepx htranspx)
      rw [GStep.linConsumes] at h1; exact Multiset.count_pos.mp h1
    have hconsy : (chainTop nPat rest).evalT registry.theory vy
        ∈ filterLinear (dt[py]'hpylen).premise := by
      have h1 : 1 ≤ (dt[py]'hpylen).linConsumes
          ((chainTop nPat rest).evalT registry.theory vy) :=
        le_trans (by rw [GStep.linProduces]; exact Multiset.count_pos.mpr hCyfl)
          (linProduces_le_linConsumes_of_lineageCover registry
            (chainTop_isLinear registry hrest) hcov vy hprepy htranspy)
      rw [GStep.linConsumes] at h1; exact Multiset.count_pos.mp h1
    -- IH on the producers: they coincide
    have hpxy : px = py := ih hrest vx vy hvx hvy hpxlen hpylen hconsx hconsy
    subst hpxy
    -- `px` produces both `L`-instances; its single non-clashing `L`-conclusion → equal
    have hCxy : L.evalT registry.theory vx = L.evalT registry.theory vy := by
      obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_conclusion.mp (Multiset.mem_of_mem_filter hCxfl)
      obtain ⟨gp, hgpmem, hgpev⟩ := GStep.mem_conclusion.mp (Multiset.mem_of_mem_filter hCyfl)
      have hgate : certFactGate registry L = true :=
        (Bool.and_eq_true_iff.mp (by simpa only [lineageCoverCheck] using hcov)).1
      -- the gate reads both coincidences plainly, at the normalized valuations
      have hfpplain := factGate_conclusion_eval hgate hprepx htranspx hfpmem vx hfpev
      have hgpplain := factGate_conclusion_eval hgate hprepx htranspx hgpmem vy hgpev
      have hncfp : (!fp.clash L) = true := by
        cases hcl : fp.clash L with
        | false => rfl
        | true => exact absurd hfpplain (GFactPattern.clash_sound hcl _ _)
      have hncgp : (!gp.clash L) = true := by
        cases hcl : gp.clash L with
        | false => rfl
        | true => exact absurd hgpplain (GFactPattern.clash_sound hcl _ _)
      have : fp = gp :=
        eq_of_mem_length_le_one
          (lineageCover_prod_le_one registry hcov
            (registry.rule_mem_of_traces ⟨sf, hsteps⟩ hpxlen))
          (List.mem_filter.mpr ⟨hfpmem, hncfp⟩) (List.mem_filter.mpr ⟨hgpmem, hncgp⟩)
      rw [← hfpev, ← hgpev, this]
    -- both `x`, `y` consume the same uniquely-produced `L`-instance
    have hprod := chainUniquelyProduced registry hwf hnoff ⟨sf, hsteps⟩ hfu qv (L :: rest)
      hlinksFull vx hvx
    simp only [chainTop] at hprod
    rw [hCxy] at hgx
    exact registry.linearCollision ⟨sf, hsteps⟩ (hCxy ▸ hprod) hx hy hgx hgy

/-- **Depth-`k` collision, top level.**  Two actions `A`, `B` each consuming the
top of a well-formed chain (via `actionConsumesFactCheckU`) coincide.  Subsumes
both the direct case (empty chain, `k = 0`: the action consumes `Fr n`) and any
indirect depth (`k ≥ 1`);
the consumed fact may carry hidden parameters at every level.

This is the **legacy** (syntactic-carrier) entry point: `actionConsumesFactCheckU`
pins `syntacticMatching`, under which normalized evaluation *is* evaluation, so the
`eval`-shaped observations feed the `evalT`-shaped core unchanged.  A carrier that
folds a model's `equations:` into itself uses `chainCollisionCS_sound`
(`RefutationChecker`), which runs the same core on the normalized valuations. -/
theorem chainCollision_sound (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {A B : GActionPattern Sig} {nPat : Sig.GTermPattern} {off : Nat}
    {chain : List (GFactPattern Sig)}
    (hoffA : metaCeil A.metas ≤ off) (hoffB : metaCeil B.metas ≤ off)
    (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    (hlinks : chainLinks registry nPat chain = true)
    (hca : actionConsumesFactCheckU registry A (chainTop nPat chain) off = true)
    (hcb : actionConsumesFactCheckU registry B (chainTop nPat chain) off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) {i j : Nat}
    (hoa : dt.actionAtIdx (A.eval qv) i) (hob : dt.actionAtIdx (B.eval qv) j) :
    i = j := by
  have hsyn : registry.theory.syntacticMatching = true :=
    (Bool.and_eq_true_iff.mp (by simpa only [actionConsumesFactCheckU] using hca)).1
  refine chainConsumersCollide registry hwf hnoff htr hfu qv chain hlinks
    (freshVal off qv (dt[i]'hoa.1).valuation) (freshVal off qv (dt[j]'hob.1).valuation)
    (fun _ h => freshVal_lt h) (fun _ h => freshVal_lt h) hoa.1 hob.1 ?_ ?_
  · rw [GFactPattern.evalT_eq_eval_of_syntacticMatching registry.theory hsyn]
    exact actionConsumesFactU_sound registry hoffA (chainTop_isLinear registry hlinks)
      hca htr qv hoa
  · rw [GFactPattern.evalT_eq_eval_of_syntacticMatching registry.theory hsyn]
    exact actionConsumesFactU_sound registry hoffB (chainTop_isLinear registry hlinks)
      hcb htr qv hob

-- ============================================================================
-- Untrusted depth-`k` chain search + reconstruction (plan synthesis / `tamarin_check`)
-- ============================================================================

/-- One chase step from an **action** `A`: rule `ri`'s premise `pi`, with `A`'s
match substituted and undetermined params renamed fresh at `off`.  The action is
auto-matched (first action of the rule matching `A`). -/
def chaseLevelA (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (ri pi off : Nat) : GFactPattern Sig :=
  match registry.rules[ri]? with
  | none => .Fr (.metaVar ⟨0⟩)
  | some lr =>
    match (lr.rule.actions.findSome? fun a => matchActionPat a A []), lr.rule.premises[pi]? with
    | some σ, some fp => fp.subst (σ.toSubstOffset off)
    | _, _ => .Fr (.metaVar ⟨0⟩)

/-- One chase step from a **fact** `L`: rule `ri`'s premise `pi`, matching `L`
against the rule's (first matching) conclusion. -/
def chaseLevelF (registry : GRuleRegistry Sig) (L : GFactPattern Sig)
    (ri pi off : Nat) : GFactPattern Sig :=
  match registry.rules[ri]? with
  | none => .Fr (.metaVar ⟨0⟩)
  | some lr =>
    match (lr.rule.conclusions.findSome? fun c => matchFactPat c L []), lr.rule.premises[pi]? with
    | some σ, some fp => fp.subst (σ.toSubstOffset off)
    | _, _ => .Fr (.metaVar ⟨0⟩)

/-- Reconstruct the lineage chain `[L_k, …, L_1]` from the per-level chase indices
(top first), starting from action `A`.  Identical to what the search uses, so the
`chain` fed to `chainCollision_sound` is well-defined; `decide` re-checks it. -/
def buildChainF (registry : GRuleRegistry Sig) (off : Nat) :
    GFactPattern Sig → List (Nat × Nat) → List (GFactPattern Sig)
  | _, [] => []
  | L, (ri, pi) :: rest =>
    let L' := chaseLevelF registry L ri pi off
    L' :: buildChainF registry off L' rest

def buildChain (registry : GRuleRegistry Sig) (A : GActionPattern Sig) (off : Nat) :
    List (Nat × Nat) → List (GFactPattern Sig)
  | [] => []
  | (ri, pi) :: rest =>
    let Lk := chaseLevelA registry A ri pi off
    Lk :: buildChainF registry off Lk rest

/-- DFS from a fact `L` down to a `Fr`: either `L` links to `Fr (metaVar m)` for
some determined meta `m` (base), or chase `L` one level and recurse.  Returns the
nonce meta value and the lower-level chase indices. -/
def factChainToFr (registry : GRuleRegistry Sig) (L : GFactPattern Sig)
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

/-- Untrusted depth-`k` search: find a fresh meta `nPat` and chase indices such
that the reconstructed chain bottoms at `Fr nPat` and both `A`, `B` consume its
top.  Depth 0 (`A`, `B` consume `Fr nPat` directly) is the `[]` chain; deeper
chains recurse via `factChainToFr`.  Everything is re-checked by `decide`.

The consumption gate is the **theory-aware** `actionConsumesFactCheckCS`, matching
what the trusted `chainUnique` arm re-checks (`checkChainUniqueReduction`, whose
soundness is `chainCollisionCS_sound`) — and matching `factChainToFr`'s links, whose
`lineageCoverCheck` is already `certFactGate`-gated.  `actionConsumesFactCheckCS_of_U`
says this only ever *widens*: on a `syntacticMatching` carrier `certActionGate` reduces
by `true || _` and the two checks are the same scan, so such a model's search result is
unchanged; a carrier that folds a model's `equations:` in (`syntacticMatching = false`)
now gets candidates where the flag-pinned check returned none at all.  The search itself
carries no soundness obligation — every proposal is re-checked by `decide` downstream. -/
def findChainCollision (registry : GRuleRegistry Sig) (A B : GActionPattern Sig)
    (off fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  -- depth 0: direct consumption of `Fr nPat`
  match A.metas.findSome? fun m =>
      if actionConsumesFactCheckCS registry A (.Fr (.metaVar m)) off
          && actionConsumesFactCheckCS registry B (.Fr (.metaVar m)) off
          && decide (m.val < off) then some m.val else none with
  | some mval => some (mval, [])
  | none =>
    -- depth ≥ 1: a top fact `L_k` consumed by both, then chase to `Fr`
    (List.range registry.rules.length).findSome? fun ri =>
      match registry.rules[ri]? with
      | none => none
      | some lr =>
        (List.range lr.rule.premises.length).findSome? fun pi =>
          let Lk := chaseLevelA registry A ri pi off
          if actionConsumesFactCheckCS registry A Lk off
              && actionConsumesFactCheckCS registry B Lk off && Lk.isLinear then
            (factChainToFr registry Lk off fuel).map fun (mval, tail) => (mval, (ri, pi) :: tail)
          else none

end TamaleanCore
