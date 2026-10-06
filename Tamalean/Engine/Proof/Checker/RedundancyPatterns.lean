import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Engine.Normalized.ConstraintLanguage
import Tamalean.Engine.Proof.Constraints.OpenEquality

/-!
# Forbidden patterns: the step shapes

What a forbidden pattern of a criterion on steps reads off a context: the premise and conclusion
patterns it records at a slot (`premisesAt`, `conclusionsAt`), and the step shapes the patterns are
given by (`StepShape`).

A context keeps its equations and does not substitute them, so a pattern it records can stand for
more than it shows: `KD(?x)` with `?x = <a, b>` among the equations is `KD` of a pair.  A shape
that depends on what a term is reads it after the context's definitions (`ResolvedStepShape`,
checked by `resolvedStepCheck`): it is given their substitution (`ctxDefs`, `resolveN`), and
applies it where its test needs it.

The proofs about these definitions are in `RedundancyPatternsSound.lean`.
-/

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig}

namespace ForbiddenPattern

/-- The premise patterns a context records at slot `j` (`premiseAt P j`). -/
def premisesAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .premiseAt P j' => if j' = j then some P else none
    | _ => none

/-- The conclusion patterns a context records at slot `j` (`conclusionAt C j`). -/
def conclusionsAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .conclusionAt C j' => if j' = j then some C else none
    | _ => none

/-- A shape of steps: a rule, with premise and conclusion patterns. -/
abbrev StepShape (Sig : GProtocolSignature) :=
  GLawfulProtocolRule Sig → List (GFactPattern Sig) → List (GFactPattern Sig) → Bool

/-- A shape of steps read after a context's definitions: it is given their substitution, to apply
to the terms its test depends on. -/
abbrev ResolvedStepShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Sig.GTermPattern) → StepShape Sig

/-- **The check of a forbidden step read after the context's definitions**: the context names a
step (`ruleAt r j`) whose rule, with the premises and conclusions it records at the slot, has a
shape `bad` accepts under the substitution of the context's definitions.  The definitions are
computed when `bad` first applies the substitution, and once. -/
def resolvedStepCheck (T : GTheory Sig) (bad : ResolvedStepShape Sig) (ctx : Ctx Sig) : Bool :=
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ctx
  ctx.any fun c => match c with
    | .ruleAt r j =>
        bad (fun p => resolveN defs.get (defs.get.length + 1) p) r (premisesAt ctx j)
          (conclusionsAt ctx j)
    | _ => false

end ForbiddenPattern

end Tamalean.Core
