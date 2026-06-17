import TamaleanCore.Freshness
import TamaleanCore.CertCheck

/-!
# Freshness-collision checking (wiring `fresh_consumed_unique` for the tactic)

To let the tactic discharge `A(n) @ i  &  B(n) @ j  ⟹  #i = #j`, we need the
**action→premise bridge**: observing `A(n) @ i` forces step `i` to consume
`Fr n`.  This is the freshness analogue of `actionCoverage`: every rule action
that could emit `A` (does not `clash`) must *match* `A` and the rule must consume
`Fr n` (with the fresh term determined by the action).  `freshConsume_sound`
turns the decidable check into the premise membership, and `freshCollision_sound`
combines two of them through `fresh_consumed_unique` to conclude `i = j`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A fact pattern whose head is a linear fact (`In`/`Out`/`Fr`, or a
non-persistent `ProtoFact`).  Decided structurally; persistence is head-only. -/
def GFactPattern.isLinear : GFactPattern Sig → Bool
  | .In _ | .Out _ | .Fr _ => true
  | .KD _ | .KU _ => false
  | .ProtoFact s _ => ! Sig.persistent s

theorem GFactPattern.isPersistent_eval_eq_false {L : GFactPattern Sig}
    (h : L.isLinear = true) (qv : Sig.TermValuation) : (L.eval qv).isPersistent = false := by
  cases L with
  | In t => rfl
  | Out t => rfl
  | Fr t => rfl
  | KD t => simp [GFactPattern.isLinear] at h
  | KU t => simp [GFactPattern.isLinear] at h
  | ProtoFact s args =>
    have hs : Sig.persistent s = false := by simpa [GFactPattern.isLinear] using h
    simpa [GFactPattern.eval] using hs

/-- Structural check: every rule action that can emit `A` (does not `clash`)
matches `A` and the rule has `L` as a premise, with `L` determined by the action
(`metas ⊆ ap.metas`).  This is purely about rule shape — it does **not** check
that `L` is linear; that is a separate hypothesis (`isLinear`) of
`actionConsumes_sound`, needed only to land the consumption in the *linear* part
of the premise.  Generalises `freshConsumeCheck` from `Fr nPat` to any `L` — the
**top bridge** of a lineage chase (`L = L_k`). -/
def actionConsumesFactCheck (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) : Bool :=
  (List.range registry.rules.length).all fun k =>
    match registry.rules[k]? with
    | none => true
    | some lr => lr.rule.actions.all fun ap =>
        ap.clash A ||
        (match matchActionPat ap A [] with
         | none => false
         | some σ =>
           lr.rule.premises.any fun fp =>
             fp.metas.all (· ∈ ap.metas) && decide (fp.subst σ.toSubst = L))

/-- The generalised bridge: if every emitter of `A` consumes the linear fact `L`,
observing `A @ i` means step `i` consumes `L`. -/
theorem actionConsumesFact_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} (hlin : L.isLinear = true)
    (hchk : actionConsumesFactCheck registry A L = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    L.eval qv ∈ filterLinear (dt[i]'hobs.1).premise := by
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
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
      rw [Bool.and_eq_true, decide_eq_true_eq] at hfpcond
      obtain ⟨hfpmetas, hfpsubst⟩ := hfpcond
      have hagree := val_agree_of_matchAction hm haev
      have hcovm : ∀ id ∈ fp.metas, dt[i].valuation id = (σ.toSubst id).eval qv := by
        intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp hfpmetas id hid))
      have heval : fp.eval dt[i].valuation = L.eval qv := by
        rw [factTarget_eval hcovm, hfpsubst]
      refine Multiset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [GStep.mem_premise]; exact ⟨fp, hfpmem, heval⟩
      · exact GFactPattern.isPersistent_eval_eq_false hlin qv

/-- Every rule action that can emit `A` matches it and the rule consumes
`Fr nPat`, the fresh term being determined by the action (`metas ⊆ ap.metas`). -/
def actionConsumesFreshCheck (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (nPat : Sig.GTermPattern) : Bool :=
  actionConsumesFactCheck registry A (.Fr nPat)

/-- **The bridge.**  If every emitter of `A` is checked to consume `Fr nPat`,
then observing `A(n) @ i` means step `i` consumes `Fr n`. -/
theorem freshConsume_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {nPat : Sig.GTermPattern} (hchk : actionConsumesFreshCheck registry A nPat = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    GFact.Fr (nPat.eval qv) ∈ filterLinear (dt[i]'hobs.1).premise := by
  have hlin : GFactPattern.isLinear (.Fr nPat) = true := rfl
  apply actionConsumesFact_sound registry hlin hchk htr qv hobs

/-- **Collision via a shared uniquely-produced linear fact** (the two-chain
generalisation).  If two observed actions `A`, `B` each force their step to
consume the *same* linear fact `L` (the top of a lineage), and `L` is uniquely
produced (`huniq`, established by walking the lineage chain down to a fresh fact
with `uniquelyProduced_link`/`produced_Fr_le_one`), then the two steps coincide.

Both chains feed in via `huniq`: `A`'s chain and `B`'s chain meet at `L`, whose
unique production is the lineage result. -/
theorem actionsCollision_sound (registry : GRuleRegistry Sig) {A B : GActionPattern Sig}
    {L : GFactPattern Sig} (hlin : L.isLinear = true)
    (hca : actionConsumesFactCheck registry A L = true)
    (hcb : actionConsumesFactCheck registry B L = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    (huniq : dt.produced (L.eval qv) ≤ 1) {i j : Nat}
    (hoa : dt.actionAtIdx (A.eval qv) i) (hob : dt.actionAtIdx (B.eval qv) j) :
    i = j :=
  registry.linearCollision htr huniq hoa.1 hob.1
    (actionConsumesFact_sound registry hlin hca htr qv hoa)
    (actionConsumesFact_sound registry hlin hcb htr qv hob)

/-- **Freshness collision** (depth-0 case).  Both actions consume `Fr n`
directly, whose unique production is `produced_Fr_le_one`. -/
theorem freshCollision_sound (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {A B : GActionPattern Sig} {nPat : Sig.GTermPattern}
    (hca : actionConsumesFreshCheck registry A nPat = true)
    (hcb : actionConsumesFreshCheck registry B nPat = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) {i j : Nat}
    (hoa : dt.actionAtIdx (A.eval qv) i) (hob : dt.actionAtIdx (B.eval qv) j) :
    i = j :=
  actionsCollision_sound registry (L := .Fr nPat) rfl hca hcb htr qv
    (produced_Fr_le_one hwf htr hfu (nPat.eval qv)) hoa hob

end TamaleanCore
