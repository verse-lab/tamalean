import TamaleanCore.CertCheck
import TamaleanCore.LineageCheck

/-!
# Linear-fact collision: injective uniqueness for any lineage depth

The unified `#i = #j` argument from two observations, for a lineage chain of **any
depth `k`** — direct (`k = 0`, the action consumes `Fr n`) and indirect (`k ≥ 1`,
the action consumes a state fact whose lineage bottoms at `Fr n`) are two points
on one induction.

* **Action→premise bridge** (`actionConsumesFactCheckU` / `…U_sound`): observing
  `A @ i` forces step `i` to consume a linear fact `L`.  `L` need not be fully
  determined by `A` — a premise's hidden parameters (session keys/ids) are renamed
  to fresh metas at offset `off` and threaded by `freshVal`.
* **Chain collision** (`chainCollision_sound`): two actions consuming the top of a
  well-formed chain coincide.  By induction on the chain: the base (`Fr n`) is
  `fresh_consumed_unique`; the step routes each consumed instance to its producer
  (`fact_origin`), uses the lineage cover to show those producers consume the next
  fact down, applies the **IH to the producers** to collapse them to one step,
  whose single non-`clash`ing conclusion forces the two instances equal, then
  `linearCollision`.

Even with hidden parameters at every level, the per-observation consumed facts
(`Cⁱ`, `Cʲ`, distinct ground terms) are reconciled through the *producer*, not the
consumer.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **Action→premise bridge** (unification check).  Every rule action that can
emit `A` (does not `clash`) must match `A` and the rule must have `L` as a
premise.  `L` need *not* be fully determined by `A`: a premise's undetermined
parameters are renamed to fresh metas at offset `off` (above `A`'s metas — see
`hoff`), so `L = fp.subst (σ.toSubstOffset off)` may carry fresh metas `≥ off`,
threaded by `freshVal` in the soundness statement. -/
def actionConsumesFactCheckU (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) (off : Nat) : Bool :=
  (List.range registry.rules.length).all fun k =>
    match registry.rules[k]? with
    | none => true
    | some lr => lr.rule.actions.all fun ap =>
        ap.clash A ||
        (match matchActionPat ap A [] with
         | none => false
         | some σ =>
           lr.rule.premises.any fun fp => decide (fp.subst (σ.toSubstOffset off) = L))

/-- Soundness of the bridge: observing `A @ i` means step `i` consumes `L`
evaluated under the **extended** valuation `freshVal off qv val_i`, which fills
the renamed fresh metas with step `i`'s own values (the hidden parameters).  The
proof mirrors the reachability chase (`checkFactCert_sound`): bake `freshVal` into
the match-eval equation via `eval_freshVal`, so `val_agree` yields the agreement
directly in `freshVal` terms for `toSubstOffset_eval`. -/
theorem actionConsumesFactU_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat} (hoff : metaCeil A.metas ≤ off) (hlin : L.isLinear = true)
    (hchk : actionConsumesFactCheckU registry A L off = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    L.eval (freshVal off qv (dt[i]'hobs.1).valuation)
      ∈ filterLinear (dt[i]'hobs.1).premise := by
  obtain ⟨hi, hL, hrule, _, _, _, _⟩ := actionAtIdx_origin htr hobs
  rw [GStep.mem_label] at hL
  obtain ⟨ap', hap', haev⟩ := hL
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hcj := (List.all_eq_true.mp hchk) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcap := (List.all_eq_true.mp hcj) ap' hap'
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hclash | hmatch
  · exact absurd haev (GActionPattern.clash_sound hclash dt[i].valuation qv)
  · cases hm : matchActionPat ap' A [] with
    | none => rw [hm] at hmatch; simp at hmatch
    | some σ =>
      rw [hm, List.any_eq_true] at hmatch
      obtain ⟨fp, hfpmem, hfpcond⟩ := hmatch
      have hfpsubst : fp.subst (σ.toSubstOffset off) = L := of_decide_eq_true hfpcond
      have hAqv : ap'.eval dt[i].valuation = A.eval (freshVal off qv dt[i].valuation) := by
        rw [haev]; exact (GActionPattern.eval_freshVal (off := off) hoff).symm
      have hagree := val_agree_of_matchAction hm hAqv
      have hbridge : (fp.subst (σ.toSubstOffset off)).eval (freshVal off qv dt[i].valuation)
          = fp.eval dt[i].valuation :=
        toSubstOffset_eval σ off qv dt[i].valuation fp
          (fun id _ hsome => hagree id (matchActionPat_dom hm id hsome))
      refine Multiset.mem_filter.mpr ⟨?_, GFactPattern.isPersistent_eval_eq_false hlin _⟩
      rw [GStep.mem_premise]
      exact ⟨fp, hfpmem, by rw [← hbridge, hfpsubst]⟩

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

/-- **Chain uniqueness.**  The top of a well-formed chain is uniquely produced:
fold `uniquelyProduced_link_check` along the chain down to `produced_Fr_le_one`.
Holds for any valuation `V` agreeing with `qv` below `off` (so `Fr nPat`'s nonce
is `nPat.eval qv`). -/
theorem chainUniquelyProduced (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {nPat : Sig.GTermPattern} {off : Nat} (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) :
    ∀ (chain : List (GFactPattern Sig)), chainLinks registry nPat chain = true →
    ∀ (V : Sig.TermValuation), (∀ id : TermMetaId, id.val < off → V id = qv id) →
      dt.produced ((chainTop nPat chain).eval V) ≤ 1
  | [], _, V, hV => by
    simp only [chainTop]
    rw [GFactPattern.eval_congr (GFactPattern.Fr nPat)
      (fun id hid => hV id (Nat.lt_of_lt_of_le (metaCeil_gt hid) hnoff))]
    exact produced_Fr_le_one hwf htr hfu (nPat.eval qv)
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
two points on one induction. -/
theorem chainConsumersCollide (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {nPat : Sig.GTermPattern} {off : Nat} (hnoff : metaCeil (GFactPattern.Fr nPat).metas ≤ off)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) :
    ∀ (chain : List (GFactPattern Sig)), chainLinks registry nPat chain = true →
    ∀ (vx vy : Sig.TermValuation),
      (∀ id : TermMetaId, id.val < off → vx id = qv id) →
      (∀ id : TermMetaId, id.val < off → vy id = qv id) →
    ∀ {x y : Nat} (hx : x < dt.length) (hy : y < dt.length),
      (chainTop nPat chain).eval vx ∈ filterLinear (dt[x]'hx).premise →
      (chainTop nPat chain).eval vy ∈ filterLinear (dt[y]'hy).premise →
      x = y := by
  obtain ⟨sf, hsteps⟩ := htr
  intro chain
  induction chain with
  | nil =>
    intro _ vx vy hvx hvy x y hx hy hgx hgy
    simp only [chainTop] at hgx hgy
    rw [GFactPattern.eval_congr (GFactPattern.Fr nPat)
      (fun id hid => hvx id (Nat.lt_of_lt_of_le (metaCeil_gt hid) hnoff))] at hgx
    rw [GFactPattern.eval_congr (GFactPattern.Fr nPat)
      (fun id hid => hvy id (Nat.lt_of_lt_of_le (metaCeil_gt hid) hnoff))] at hgy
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
    have hCxfl : L.eval vx ∈ filterLinear (dt[px]'hpxlen).conclusion :=
      Multiset.mem_filter.mpr ⟨hCxconcl, GFactPattern.isPersistent_eval_eq_false hLlin _⟩
    have hCyfl : L.eval vy ∈ filterLinear (dt[py]'hpylen).conclusion :=
      Multiset.mem_filter.mpr ⟨hCyconcl, GFactPattern.isPersistent_eval_eq_false hLlin _⟩
    -- the producers consume the next fact down (lineage cover: produces ⇒ consumes)
    have hconsx : (chainTop nPat rest).eval vx ∈ filterLinear (dt[px]'hpxlen).premise := by
      have h1 : 1 ≤ (dt[px]'hpxlen).linConsumes ((chainTop nPat rest).eval vx) :=
        le_trans (by rw [GStep.linProduces]; exact Multiset.count_pos.mpr hCxfl)
          (linProduces_le_linConsumes_of_lineageCover registry
            (chainTop_isLinear registry hrest) hcov vx hpxreg)
      rw [GStep.linConsumes] at h1; exact Multiset.count_pos.mp h1
    have hconsy : (chainTop nPat rest).eval vy ∈ filterLinear (dt[py]'hpylen).premise := by
      have h1 : 1 ≤ (dt[py]'hpylen).linConsumes ((chainTop nPat rest).eval vy) :=
        le_trans (by rw [GStep.linProduces]; exact Multiset.count_pos.mpr hCyfl)
          (linProduces_le_linConsumes_of_lineageCover registry
            (chainTop_isLinear registry hrest) hcov vy hpyreg)
      rw [GStep.linConsumes] at h1; exact Multiset.count_pos.mp h1
    -- IH on the producers: they coincide
    have hpxy : px = py := ih hrest vx vy hvx hvy hpxlen hpylen hconsx hconsy
    subst hpxy
    -- `px` produces both `L`-instances; its single non-clashing `L`-conclusion → equal
    have hCxy : L.eval vx = L.eval vy := by
      obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_conclusion.mp (Multiset.mem_of_mem_filter hCxfl)
      obtain ⟨gp, hgpmem, hgpev⟩ := GStep.mem_conclusion.mp (Multiset.mem_of_mem_filter hCyfl)
      have hncfp : (!fp.clash L) = true := by
        cases hcl : fp.clash L with
        | false => rfl
        | true => exact absurd hfpev (GFactPattern.clash_sound hcl _ _)
      have hncgp : (!gp.clash L) = true := by
        cases hcl : gp.clash L with
        | false => rfl
        | true => exact absurd hgpev (GFactPattern.clash_sound hcl _ _)
      have : fp = gp :=
        eq_of_mem_length_le_one
          (lineageCover_prod_le_one registry hcov (registry.rule_mem_of_traces ⟨sf, hsteps⟩ hpxlen))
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
the consumed fact may carry hidden parameters at every level. -/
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
    i = j :=
  chainConsumersCollide registry hwf hnoff htr hfu qv chain hlinks
    (freshVal off qv (dt[i]'hoa.1).valuation) (freshVal off qv (dt[j]'hob.1).valuation)
    (fun _ hid => freshVal_lt hid) (fun _ hid => freshVal_lt hid) hoa.1 hob.1
    (actionConsumesFactU_sound registry hoffA (chainTop_isLinear registry hlinks) hca htr qv hoa)
    (actionConsumesFactU_sound registry hoffB (chainTop_isLinear registry hlinks) hcb htr qv hob)

-- ============================================================================
-- Untrusted depth-`k` chain search + reconstruction (for `tamarin_check`)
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
partial def factChainToFr (registry : GRuleRegistry Sig) (L : GFactPattern Sig)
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
chains recurse via `factChainToFr`.  Everything is re-checked by `decide`. -/
partial def findChainCollision (registry : GRuleRegistry Sig) (A B : GActionPattern Sig)
    (off fuel : Nat) : Option (Nat × List (Nat × Nat)) :=
  -- depth 0: direct consumption of `Fr nPat`
  match A.metas.findSome? fun m =>
      if actionConsumesFactCheckU registry A (.Fr (.metaVar m)) off
          && actionConsumesFactCheckU registry B (.Fr (.metaVar m)) off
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
          if actionConsumesFactCheckU registry A Lk off
              && actionConsumesFactCheckU registry B Lk off && Lk.isLinear then
            (factChainToFr registry Lk off fuel).map fun (mval, tail) => (mval, (ri, pi) :: tail)
          else none

end TamaleanCore
