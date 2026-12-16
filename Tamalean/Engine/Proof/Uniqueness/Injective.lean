module

public import Tamalean.Engine.Normalized.Carrier

/-!
# Facts with injective instances

Tamarin computes, once per theory, the linear facts of which no state holds two instances with
one first argument (`simpleInjectiveFactInstances`,
`lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:81-192`): a linear fact `f` such that, in
every rule, each conclusion `f(u, …)` has no other conclusion of `f` with the first term `u`, and
has `Fr(u)` among its premises or a premise `f(u, …)`.  It uses them in a contradiction
(`nonInjectiveFactInstances`, `Contradictions.hs:185-210`) and in the orderings its simplifier
adds (`Simplify.hs:643-692`): an edge that carries `f(t, …)` from a step `#i` to a step `#k` leaves
no other step with an `f(t, …)` between them.

`injectiveFactB` is that check, as the checker reads it, the most liberal its proof supports
(`InjectiveSound.lean`): no rule needs to copy `f`, and a premise `f(u, …)` may come with others
of the same first term (such a rule never fires).  The search asks Tamarin's set
(`injectiveFactSyms`), which also asks for a rule that consumes and concludes `f` (`:94-104`).
First terms are compared as patterns, as Tamarin compares them.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Core
variable {Sig : GProtocolSignature}

/-- The first argument of a pattern of the protocol fact `f`. -/
def GFactPattern.firstArgOf (f : Sig.FactSym) : GFactPattern Sig → Option Sig.GTermPattern
  | .ProtoFact g (u :: _) => if g = f then some u else none
  | _ => none

/-- The pattern is one of the protocol fact `f`. -/
def GFactPattern.isFactOf (f : Sig.FactSym) : GFactPattern Sig → Bool
  | .ProtoFact g _ => decide (g = f)
  | _ => false

/-- The first argument of an instance of the protocol fact `f`. -/
def GFact.firstArgOf (f : Sig.FactSym) : GFact Sig → Option Sig.GTerm
  | .ProtoFact g (t :: _) => if g = f then some t else none
  | _ => none

end Tamalean.Spec

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **Tamarin's condition on the conclusions of one rule** for the fact `f`: each conclusion of
`f` has a first argument `u`, no other conclusion of `f` has the first argument `u`, and `Fr(u)`
is a premise or some premise of `f` has the first argument `u`. -/
def injectiveConclusionsB (f : Sig.FactSym) (prems concs : List (GFactPattern Sig)) : Bool :=
  (List.range concs.length).all fun a =>
    match concs[a]? with
    | some C =>
        if C.isFactOf f then
          match C.firstArgOf f with
          | some u =>
              (List.range concs.length).all
                (fun b => b == a || (concs[b]?).bind (·.firstArgOf f) != some u) &&
              (prems.contains (.Fr u) || prems.any (·.firstArgOf f == some u))
          | none => false
        else true
    | none => true

/-- **The fact `f` has injective instances** on the registry's traces, by Tamarin's check: it is
linear, and every rule passes `injectiveConclusionsB`. -/
def injectiveFactB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (f : Sig.FactSym) : Bool :=
  !Sig.persistent f &&
    registry.rules.all fun lr => injectiveConclusionsB f lr.rule.premises lr.rule.conclusions

/-- **Tamarin's injective facts** (`simpleInjectiveFactInstances`): the protocol facts some rule
consumes and concludes (Tamarin's candidates, `InjectiveFactInstances.hs:94-104`) that pass
`injectiveFactB`.  What the search asks; the checker asks `injectiveFactB` alone. -/
def injectiveFactSyms (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List Sig.FactSym :=
  let syms := (registry.rules.flatMap fun lr =>
    lr.rule.conclusions.filterMap fun C => match C with
      | .ProtoFact g _ =>
          if lr.rule.premises.any (·.isFactOf g) then some g else none
      | _ => none).eraseDups
  syms.filter (injectiveFactB registry)

end Tamalean.Core

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GFact
export Tamalean.Spec.GFactPattern (isFactOf)
end Tamalean.Spec.GFact
