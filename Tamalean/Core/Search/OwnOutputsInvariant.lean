module

public import Tamalean.Core.Search.CaseParts
public import Tamalean.Engine.Proof.Sources.TheoryExtraction

/-!
# The own outputs of a name keep the invariant of the completeness statements

The extraction of a name from the outputs of the step that took it
(`TheoryExtraction.ownOutputGraphCases`) puts cases in front of a graph source of `KU(?0)`
(`GraphSource.withCases`), as LAK06 does in front of its exposure analysis.  For an output
`Out p` of the rule `R` that took the name, the case is:

* a `coerce` at `#0`, which logs the goal's `KU(?0)`;
* `R`'s node at `#1`, with the name at its `Fr` parameter and new metavariables for the rest, its
  premises exploited from `#3`;
* the receipt of the output, a node of `irecv` at `#2` with instance `p·σ`;
* the edge from `R`'s conclusion `Out(p·σ)` to `irecv`'s premise `Out(p·σ)`, and the chain from
  `irecv`'s `KD` to the `coerce`'s `KD` premise, which the search unfolds along the
  deconstruction rules.

Each case, with the goal `KU(?0)` logged at `#0` behind it, is built of parts that fit
(`CasePart`), its edge and its chain among them (`ownOutputGraphCases_parts`): the edge joins two
identical facts; the chain starts at `irecv`, which concludes a `KD`, and ends at the `coerce`'s
`KD` premise; the step of `R`, which may log nothing, has the edge after it, and `irecv`, which
logs nothing and concludes a `KD`, the chain.  `R` is a rule of the registry, since the source
looks the step's rule up among the registry's.  So a graph source of `KU(?0)` that keeps the
invariant keeps it with these cases in front (`withOwnOutputs_keepsInvariant`, by
`GraphSource.KeepsInvariant.withCases`), as LAK06's exposure analysis does
(`Test/Sources/InvariantGraphSources.lean`).

On LAK06, at `KU(~r0)` where `initiatereader` took `~r0` and outputs it: a `coerce` at `#0`;
`initiatereader` at `#1`, its `Fr` premise exploited by an `fr` step; `irecv` of the output at
`#2`; the edge `#1 → #2`; and the chain `#2 → #0`.
-/

public section

namespace Tamalean.Core.TheoryExtraction

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-- **A `coerce` exploits no premise**: its premise is a `KD`. -/
theorem withExploit_coerce (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (θ : TermMetaId → Sig.GTermPattern) (s : TimeMetaId) (base : Nat) :
    withExploit registry (nodeBody (Node.ofSubst (AttackerRules.coerce Sig) θ) s) base =
      nodeBody (Node.ofSubst (AttackerRules.coerce Sig) θ) s := by
  simp [withExploit, nodeBody, exploitPremises, exploitAt, Node.premises, AttackerRules.coerce,
    Node.ofSubst, GFactPattern.subst]

/-- **A receipt exploits no premise**: its premise is an `Out`. -/
theorem withExploit_irecv (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (θ : TermMetaId → Sig.GTermPattern) (s : TimeMetaId) (base : Nat) :
    withExploit registry (nodeBody (Node.ofSubst (AttackerRules.irecv Sig) θ) s) base =
      nodeBody (Node.ofSubst (AttackerRules.irecv Sig) θ) s := by
  simp [withExploit, nodeBody, exploitPremises, exploitAt, Node.premises, AttackerRules.irecv,
    Node.ofSubst, GFactPattern.subst]

/-- **Every case of the extraction from a name's own outputs, with the goal `KU(?0)` logged at
`#0` behind it, is built of parts that fit**, and has the `coerce` at `#0`, on a registry whose
rules pass the shape tests and which has the attacker's rules: the `coerce`, the step of the
name's rule, followed by the edge, the receipt, followed by the chain, the edge between identical
facts, the chain from the receipt's `KD` to the `coerce`'s `KD` premise, and the goal's action. -/
theorem ownOutputGraphCases_parts (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {moves : List (TheoryMove Sig)}
    {t : Sig.GTermPattern} {ctx : Ctx Sig} {leaf : Ctx Sig}
    (hl : leaf ∈ ownOutputGraphCases registry axioms moves t ctx) :
    (∃ ps : List (CasePart Sig), leaf ++ kuGoal (.metaVar ⟨0⟩) = CasePart.ctx registry ps ∧
      ∀ p ∈ ps, p.Fits registry (CasePart.ctx registry ps)) ∧
    ∃ n, Constraint.node ⟨0⟩ n ∈ leaf := by
  have ha := AttackerRulesIn.of_attackerRulesB ha
  simp only [ownOutputGraphCases] at hl
  split at hl
  · nomatch hl
  split at hl
  · nomatch hl
  rename_i R hR
  have hR : R ∈ registry.rules := List.mem_of_find?_eq_some hR
  split at hl
  · nomatch hl
  split at hl
  · nomatch hl
  rename_i x _
  obtain ⟨⟨F, k⟩, hFk, hF⟩ := List.mem_filterMap.mp hl
  cases F with
  | Out p =>
      simp only at hF
      split at hF
      · cases hF
      cases hF
      -- the instance of the name's rule, and the receipt's
      let σ : TermMetaId → Sig.GTermPattern :=
        fun y => if y = x then .metaVar ⟨0⟩ else .metaVar ⟨1 + y.val⟩
      have hσ : SubstPasses ShapeTest.scope σ := fun y => by
        simp only [σ]
        split <;> rfl
      have hk : R.rule.conclusions[k]? = some (.Out p) := List.mk_mem_zipIdx_iff_getElem?.mp hFk
      have hp : p.passes ShapeTest.scope = true := by
        have := (GProtocolRule.passes_iff.mp (hrules R hR)).2.2.1 _ (List.mem_of_getElem? hk)
        simpa using this
      let θ : TermMetaId → Sig.GTermPattern := fun _ => p.subst σ
      let ps : List (CasePart Sig) :=
        [.step (AttackerRules.coerce Sig) (fun _ => .metaVar ⟨0⟩) ⟨0⟩ 0, .step R σ ⟨1⟩ 3,
          .step (AttackerRules.irecv Sig) θ ⟨2⟩ 0, .edge ⟨1⟩ k ⟨2⟩ 0, .chain ⟨2⟩ 0 ⟨0⟩ 0,
          .observed (.KU (.metaVar ⟨0⟩)) ⟨0⟩]
      have hmem : ∀ {q : CasePart Sig}, q ∈ ps → ∀ {c : Constraint Sig},
          c ∈ q.denote registry → c ∈ CasePart.ctx registry ps :=
        fun hq _ hc => CasePart.mem_ctx hq hc
      have hcoerce : Constraint.node ⟨0⟩
          (Node.ofSubst (AttackerRules.coerce Sig) fun _ => .metaVar ⟨0⟩) ∈
          CasePart.ctx registry ps := hmem (by simp [ps]) (CasePart.node_mem_step _ _ _ 0)
      have hstep : Constraint.node ⟨1⟩ (Node.ofSubst R σ) ∈ CasePart.ctx registry ps :=
        hmem (by simp [ps]) (CasePart.node_mem_step _ _ _ 3)
      have hirecv : Constraint.node ⟨2⟩ (Node.ofSubst (AttackerRules.irecv Sig) θ) ∈
          CasePart.ctx registry ps := hmem (by simp [ps]) (CasePart.node_mem_step _ _ _ 0)
      have hedge : Constraint.edge ⟨1⟩ k ⟨2⟩ 0 ∈ CasePart.ctx registry ps :=
        hmem (q := .edge ⟨1⟩ k ⟨2⟩ 0) (by simp [ps]) (by simp [CasePart.denote])
      have hchain : Constraint.chain ⟨2⟩ 0 ⟨0⟩ 0 ∈ CasePart.ctx registry ps :=
        hmem (q := .chain ⟨2⟩ 0 ⟨0⟩ 0) (by simp [ps]) (by simp [CasePart.denote])
      refine ⟨⟨ps, ?_, fun q hq => ?_⟩, _, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ List.mem_cons_self))⟩
      · simp [ps, CasePart.ctx, CasePart.denote, withExploit_coerce, withExploit_irecv, kuGoal, σ,
          θ]
      · simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨ha.coerce, fun _ => rfl, fun hnil => absurd hnil ?_⟩
          simp [Node.ofSubst, AttackerRules.coerce]
        · exact ⟨hR, hσ, fun _ _ => ⟨k, ⟨2⟩, 0, .inl hedge⟩⟩
        · exact ⟨ha.irecv, fun _ => GTermPattern.passes_subst hσ p hp,
            fun _ _ => ⟨0, ⟨0⟩, 0, .inr hchain⟩⟩
        · refine ⟨_, _, .Out (p.subst σ), hstep, hirecv, ?_, ?_⟩
          · rw [Node.conclusion?_ofSubst, hk]
            rfl
          · rw [Node.premise?_ofSubst]
            rfl
        · exact ⟨⟨_, hirecv, .inl rfl, AttackerRules.x, rfl⟩, _, hcoerce, AttackerRules.x, rfl⟩
        · rfl
  | _ => simp at hF

/-- **A graph source of `KU(?0)` that keeps the invariant keeps it with the extraction from a
name's own outputs in front** (`GraphSource.withCases`), on a registry with the hypotheses of
`Reached.invariantOn`: each case in front, with the goal behind it, is built of parts that fit
(`ownOutputGraphCases_parts`), and has the `coerce` at the goal's slot. -/
theorem withOwnOutputs_keepsInvariant (registry : GRuleRegistry Sig)
    [E : RegistryEvidence registry] (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true) (hsv : registry.sidesOnVariablesB = true)
    (hku : E.kuLogged = true) (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (moves : List (TheoryMove Sig)) {g : GraphSource Sig} (hg : g.KeepsInvariant registry)
    (hgoal : g.goal = kuGoal (.metaVar ⟨0⟩)) :
    (g.withCases (ownOutputGraphCasesKU registry axioms moves)).KeepsInvariant registry :=
  hg.withCases fun u ctx _ _ leaf hl => by
    obtain ⟨⟨ps, hps, hfit⟩, n, hn⟩ := ownOutputGraphCases_parts registry hrules ha hl
    refine ⟨?_, fun A s hA => ?_⟩
    · rw [hgoal, hps]
      exact Invariant.ofParts registry hrules ha hsv hku hfit
    · have hact := hg.action
      simp only [GraphSource.goalAction?, hact, hgoal, kuGoal, Constraint.observed,
        Option.some.injEq, Prod.mk.injEq] at hA
      obtain ⟨-, rfl⟩ := hA
      exact ⟨n, hn⟩

end Tamalean.Core.TheoryExtraction
