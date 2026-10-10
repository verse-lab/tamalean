import Tamalean.Engine.Proof.Sources.DerivedSources
import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Engine.Proof.Sources.ConsumeBridge
import Tamalean.Engine.Syntax.Attacker

/-!
# Derived sources for **atomic** attacker facts

`DerivedSources` handles compound attacker facts; `Anchoring` handles the `KD` side of
self-anchored ones.  Both stop at an atomic term, because for a bare nonce the producers `pub`
and `gen_fresh` are genuine and cannot be excluded structurally.  This file closes the `KU`
half of that gap **generically**, so a protocol no longer writes its own honest-freshness
refinement.

## What replaces the missing sort

Tamarin states this source over a *fresh-sorted* query, `!KU(~t)`, and lists three cases —
`Coerce`, the protocol rule that emitted the nonce, and its own `fresh` rule.  We have no sorts,
so the fresh-sortedness has to come from the constraint context: `honestFreshSlot?` looks for a
slot that consumes `Fr t` under a rule the context records as *not* `gen_fresh`.

That guard buys more than sortedness — it also discharges Tamarin's third case up front. A
freshness resource is consumed once (`fresh_consumed_unique`), so if the context pins its
consumption to an honest rule, `gen_fresh` cannot have consumed it too, and the attacker cannot
have generated `t` himself.  `pub` goes by freshness, `kuApply` because a fresh atom is not a
function application.  One case survives: the coercion from `KD`.

Nothing here mentions a protocol.  The rule the context pins may be *any* registry rule other
than the attacker's generator.

The proofs about these definitions are in `AtomicSourcesSound.lean`.
-/

namespace Tamalean.Core.AtomicSources

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## The context guard -/

/-- Is this the attacker's own freshness generator?  Compared by rule **name**, which is sound
in the direction used below: different names imply different rules. -/
def isGenFreshRule (R : GLawfulProtocolRule Sig) : Bool :=
  decide (R.rule.name = (AttackerRules.genFresh Sig).rule.name)

/-- A context slot that consumes `Fr t` under a rule the context records, and that rule is not
`gen_fresh`.  This is the framework's stand-in for Tamarin's `~`-sorted query variable. -/
def honestFreshSlot? (t : Sig.GTermPattern) (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t && ctx.any (fun c' => match c' with
            | .ruleAt R slot' => decide (slot' = slot) && !isGenFreshRule R
            | _ => false) then
          some slot
        else none
    | _ => none).head?

/-! ## The generic source -/

/-- The single surviving case, guarded by the context. -/
def honestFreshKUAlternatives (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t],
              derivation := some .lift }]

/-- The derived refinement for an atomic `KU` query. -/
def honestFreshKURefined (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hfs : registry.theory.FreshSafe) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := fun _ => honestFreshKUAlternatives t

/-- **The plug-in refinement.**  Matches any `KU` query; declines (falls back to raw sources)
unless the context pins the term to an honest freshness consumption. -/
def honestFreshKUSources (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined registry hstd hwf hfs t) }

end Tamalean.Core.AtomicSources
