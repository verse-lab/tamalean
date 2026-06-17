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

/-- **Action→premise bridge** (unification form, the primitive).  Every rule
action that can emit `A` (does not `clash`) must match `A` and the rule must have
`L` as a premise.  The consumed fact `L` need *not* be fully determined by `A`: a
rule premise's undetermined parameters (hidden session keys/ids) are renamed to
fresh metas at offset `off` (above `A`'s metas — see `hoff` in the soundness), so
`L = fp.subst (σ.toSubstOffset off)` may legitimately carry fresh metas `≥ off`.
The renamed metas are threaded by `freshVal` in the soundness statement.

The projection form `actionConsumesFactCheck` is the special case where `off` is
pushed above `L`'s metas, so any unbound premise meta renames *outside* `L` and
the match is forced to determine every parameter. -/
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

/-- Soundness of the unification bridge: observing `A @ i` means step `i`
consumes `L` evaluated under the **extended** valuation `freshVal off qv val_i`,
which fills the renamed fresh metas with step `i`'s own values (the hidden
parameters).  The proof mirrors the reachability chase (`checkFactCert_sound`):
bake `freshVal` into the match-eval equation via `eval_freshVal`, so `val_agree`
yields the agreement directly in `freshVal` terms for `toSubstOffset_eval`.

This is strictly more general than `actionConsumesFact_sound`: when `L` has no
fresh metas (`metas < off`), `freshVal off qv val_i` agrees with `qv` on it. -/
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

/-- **Action→premise bridge** (projection form).  The unification check with the
offset pushed above both `A`'s and `L`'s metas: an unbound premise meta would
rename to a value `≥ metaCeil L.metas`, outside `L`, so the match is forced to
determine every premise parameter — recovering the original `metas ⊆ ap.metas`
projection.  The **top bridge** of a lineage chase when `L = L_k` has no hidden
parameters; otherwise use `actionConsumesFactCheckU` directly. -/
def actionConsumesFactCheck (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (L : GFactPattern Sig) : Bool :=
  actionConsumesFactCheckU registry A L (max (metaCeil A.metas) (metaCeil L.metas))

/-- The projection bridge as a corollary of `actionConsumesFactU_sound`: with the
offset above `L`'s metas, `freshVal` agrees with `qv` on `L` (`eval_freshVal`), so
the consumption lands at `L.eval qv`. -/
theorem actionConsumesFact_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {L : GFactPattern Sig} (hlin : L.isLinear = true)
    (hchk : actionConsumesFactCheck registry A L = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    L.eval qv ∈ filterLinear (dt[i]'hobs.1).premise := by
  have h := actionConsumesFactU_sound registry (Nat.le_max_left _ _) hlin hchk htr qv hobs
  rwa [GFactPattern.eval_freshVal (Nat.le_max_right _ _)] at h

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
