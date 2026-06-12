import TamaleanCore.Origination
import TamaleanCore.DSL

/-!
# Backward-search tactics

Two tactics automating the mechanical parts of manual backward-search proofs:

* `tamarin_sources rulesEq hmem hpat [simp args]` proves a *source-analysis
  lemma*: given `hmem : step.lawfulRule ∈ registry.rules` and a pattern
  membership `hpat` (`… ∈ step.label` / `step.conclusion`), it rewrites the
  registry into its explicit rule list (`rulesEq`), case-splits over every
  registered rule, refutes the non-matching ones by evaluating their concrete
  patterns, and extracts the parameter equations of the surviving ones.

* `tamarin_backward src₁ prem src₂ act [simp args]` proves a two-step
  `tamarinProperty`: trace the observed action to its emitting rule (`src₁`),
  collect that rule's premise `prem`, trace it to its producing rule (`src₂`),
  and exhibit the producer's action `act` as the conclusion witness.

The simp-argument list supplies the protocol's rule definitions (and helpers),
since unfolding them is what refutes mismatching rules and extracts parameter
equations.
-/

namespace TamaleanCore

/-- Prove a source-analysis lemma by scanning the registry.

`rulesEq` names the protocol's explicit-rule-list lemma
(`registry.rules = [...]`), `hmem` the registry-membership hypothesis, and
`hpat` the pattern-membership hypothesis (label, conclusion, or premise). -/
syntax (name := tamarinSources)
  "tamarin_sources " ident ident ident " [" term,* "]" : tactic

macro_rules
  | `(tactic| tamarin_sources $rulesEq $hmem $hpat [$args,*]) => do
    let simpArgs ← args.getElems.mapM fun t =>
      `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| (
      first
        | rw [GStep.mem_label] at $hpat:ident
        | rw [GStep.mem_conclusion] at $hpat:ident
        | rw [GStep.mem_premise] at $hpat:ident
      obtain ⟨pat, hpm, hev⟩ := $hpat
      rw [$rulesEq:ident] at $hmem:ident
      simp only [List.mem_cons, List.not_mem_nil, or_false] at $hmem:ident
      repeat' rcases $hmem:ident with $hmem:ident | $hmem:ident
      all_goals rw [$hmem:ident] at hpm
      all_goals simp only [$[$simpArgs],*, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hpm
      all_goals try (repeat' rcases hpm with hpm | hpm)
      all_goals try subst hpm
      all_goals simp_all [$[$simpArgs],*]))

/-- Prove a two-step `tamarinProperty` by backward search:

* `src₁` — source analysis of the observed action (conclusion convention:
  `step.lawfulRule = RULE ∧ <parameter equations>`);
* `prem` — the premise pattern of `RULE` to trace backwards;
* `src₂` — source analysis of that fact (same conclusion convention);
* `act` — the producer's action pattern witnessing the property's conclusion.
-/
syntax (name := tamarinBackward)
  "tamarin_backward " term:max term:max term:max term:max " [" term,* "]" : tactic

macro_rules
  | `(tactic| tamarin_backward $src₁ $prem $src₂ $act [$args,*]) => do
    let simpArgs ← args.getElems.mapM fun t =>
      `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| (
      intros
      -- enter the trace quantifier (`forallTraces` is a definition,
      -- so `intros` alone stops in front of it)
      intro dt htr hvalid hobs
      -- trace the observed action to its emitting step
      obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ :=
        actionAtIdx_origin (by assumption) (by assumption)
      -- source analysis: which rule emitted it, with which parameters
      obtain ⟨heq, heqs⟩ := $src₁ hrule hL
      -- the rule's premise instance was available beforehand
      have hav := hprem _ (GStep.mem_premise.mpr
        ⟨$prem, by rw [heq]; simp [GFactPattern.eval, GActionPattern.eval,
          $[$simpArgs],*], rfl⟩)
      -- trace the premise to its producing step
      obtain ⟨j, hj, _hji, hCj, hrulej, -⟩ := fact_origin hpre hav
      -- source analysis: which rule produced it, with which parameters
      obtain ⟨heqj, heqsj⟩ := $src₂ hrulej hCj
      -- that producer's action witnesses the conclusion
      exact ⟨j, GDetailedTrace.actionAtIdx_intro hj (GStep.mem_label.mpr
        ⟨$act, by rw [heqj]; simp [GFactPattern.eval, GActionPattern.eval,
          $[$simpArgs],*],
         by simp_all [GFactPattern.eval, GActionPattern.eval, $[$simpArgs],*]⟩)⟩))

end TamaleanCore
