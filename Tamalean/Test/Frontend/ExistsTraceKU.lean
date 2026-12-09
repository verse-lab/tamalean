module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Exists-trace lemmas on `KU` are refused

Tamarin evaluates `KU(t) @ i` over its normal dependency graphs only, whose conditions restrict
the attacker's deductions: for example, each `KU` fact is deduced once (N5↑,
`lib/theory/src/Theory/Constraint/Solver/Simplify.hs:92–143`).  The `.spthy` reader states a lemma
over every trace of the full attacker.  For an all-traces lemma that is more than Tamarin's lemma
says, since every trace includes the normal ones.  For an exists-trace lemma it is less: a trace
that is not normal could witness it.  So the reader refuses an exists-trace lemma that mentions
`KU`, and one read under a restriction that mentions `KU`, which filters the traces in the same
way.

Through `tamarin-prover` 1.12.0, all wellformedness checks succeed on the three files below:
- `err_exists_ku.spthy`: `twice` is falsified (no trace found), and over every trace two `pub`
  steps for one constant witness it;
- `err_exists_ku_restriction.spthy`: `sent` is verified;
- `ku_all_traces.spthy`: `once` is verified.
-/

@[expose] public section

namespace Tamalean.Test.Frontend.ExistsTraceKU

open Tamalean.Core

/--
error: ../Spthy/spthy/err_exists_ku.spthy:7:7: tamarin_theory_file: the exists-trace lemma `twice` mentions `KU`: Tamarin evaluates `KU` over its normal dependency graphs only, and the statement here is over every trace, so a trace that is not normal could witness it.  State it for all traces, or without `KU`
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_exists_ku.spthy"

/--
error: ../Spthy/spthy/err_exists_ku_restriction.spthy:6:7: tamarin_theory_file: the exists-trace lemma `sent` is read under the restriction `once`, which mentions `KU`: Tamarin evaluates `KU` over its normal dependency graphs only, and the statement here is over every trace, so a trace that is not normal could witness it.  State the restriction without `KU`, or the lemma for all traces
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_exists_ku_restriction.spthy"

/-! ## An all-traces lemma on `KU` is kept, stated over every trace -/

tamarin_theory_file "../Spthy/spthy/ku_all_traces.spthy"

example : KUAllTraces.Lemmas.once ↔
    ModuloTheory.Holds KUAllTraces.registry.withDestructorConstructions
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩
        (.imp (.and (.action (.KU (.metaVar ⟨0⟩)) ⟨0⟩) (.action (.KU (.metaVar ⟨0⟩)) ⟨1⟩))
          (.tEq ⟨0⟩ ⟨1⟩))))) := Iff.rfl

end Tamalean.Test.Frontend.ExistsTraceKU
