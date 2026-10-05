import Tamalean.Engine.Normalized.Registry

/-!
# A registry-scan tactic for source lemmas

`tamarin_sources rulesEq hmem htheory hpat [simp args]` proves a *source-analysis
lemma*: given `hmem : step.lawfulRule ∈ registry.rules` and a pattern membership `hpat`
(`… ∈ step.label` / `step.conclusion`), it rewrites the registry into its explicit rule list
(`rulesEq`), case-splits over every registered rule, refutes the non-matching ones by
evaluating their concrete patterns, and extracts the parameter equations of the surviving
ones.  When those equations are syntactic (rather than modulo a theory), the lemma also
carries the valid-trace equality `step.theory = registry.theory` and supplies the concrete
registry theory in its simp arguments.

The simp-argument list supplies the protocol's rule definitions (and helpers),
since unfolding them is what refutes mismatching rules and extracts parameter
equations.
-/

namespace Tamalean.Core

/-- Prove a source-analysis lemma by scanning the registry.

`rulesEq` names the protocol's explicit-rule-list lemma
(`registry.rules = [...]`), `hmem` the registry-membership hypothesis,
`htheory` the equality between the step and registry theories supplied by a
valid trace, and `hpat` the pattern-membership hypothesis (label, conclusion,
or premise). -/
syntax (name := tamarinSources)
  "tamarin_sources " ident ident ident ident " [" term,* "]" : tactic

macro_rules
  | `(tactic| tamarin_sources $rulesEq $hmem $htheory $hpat [$args,*]) => do
    let simpArgs ← args.getElems.mapM fun t =>
      `(Lean.Parser.Tactic.simpLemma| $t:term)
    `(tactic| (
      first
        | rw [$(Lean.mkCIdent `Tamalean.Core.GStep.mem_label):term] at $hpat:ident
        | rw [$(Lean.mkCIdent `Tamalean.Core.GStep.mem_conclusion):term] at $hpat:ident
        | rw [$(Lean.mkCIdent `Tamalean.Core.GStep.mem_premise):term] at $hpat:ident
      obtain ⟨pat, hpm, hev⟩ := $hpat
      rw [$htheory:ident] at hev
      rw [$rulesEq:ident] at $hmem:ident
      simp only [List.mem_cons, List.not_mem_nil, or_false] at $hmem:ident
      repeat' rcases $hmem:ident with $hmem:ident | $hmem:ident
      all_goals rw [$hmem:ident] at hpm
      all_goals simp only [$[$simpArgs],*, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hpm
      all_goals try (repeat' rcases hpm with hpm | hpm)
      all_goals try subst hpm
      all_goals simp_all [$[$simpArgs],*, GActionPattern.evalT,
        GFactPattern.evalT]))

end Tamalean.Core
