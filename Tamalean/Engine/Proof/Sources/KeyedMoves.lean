import Tamalean.Engine.Proof.Sources.AtomicSources
import Tamalean.Engine.Syntax.Attacker

/-!
# Keyed moves: where a destructor extracts, and which keys it needs

A destructor axiom whose carrier is one application `g(c₁,…,cₙ)` and whose rhs is one of the
`cᵢ` gives a **flat keyed move** (`KeyedMove`): from a `g`-term, the attacker extracts the
argument at `index` given `KU` of the arguments at `keyIdxs`.  The registry's rule for each move
is `moveRules`.  The walks over an output's pattern that collect what the moves reach read them
(`TheoryExtraction`), and so does the context guard of a fresh name that returns the consumer
rule a context records (`honestFreshSlotRule?`).
-/

namespace Tamalean.Core.DerivedSources.Keyed

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Flat keyed moves

The syntactic counterpart of `ExtractStepKeys`, extending `Anchoring`'s flat moves with the
**key positions**: which arguments of the carrier the destruction rule demands as `KU`.  For
`sdec(senc(m,k),k) → m` the carrier is `senc(m,k)`, the rhs sits at index 0, and the key `k`
is carrier argument 1 — so crossing an `senc` node exposes argument 0 and obliges `KU` of
argument 1, read straight off the parent term. -/

/-- Position of the first carrier argument equal to `q`. -/
def patIdx (q : Sig.GTermPattern) : List Sig.GTermPattern → Option Nat
  | [] => none
  | a :: as => if a = q then some 0 else (patIdx q as).map (· + 1)

/-- A **flat keyed move**: from a `head`-applied term of `arity` arguments, extract argument
`index`, obliging `KU` of the arguments at `keyIdxs`. -/
structure KeyedMove (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  index : Nat
  keyIdxs : List Nat

/-- The flat keyed move of one rewrite axiom, when it has one: a single carrier `g(c₁,…,cₙ)`,
a metavariable rhs among the `cᵢ`, and **every key argument occurring verbatim as a carrier
argument** (so the ground keys are read off the parent term).  `none` otherwise — the standard
casualty is asymmetric decryption `adec(aenc(m, pk(sk)), sk) → m`, whose key `sk` appears in
the carrier only *inside* `pk(·)`.

Note the granularity of a decline: the soundness pipeline (`extractStepKeys_move`,
`chain_collect`, `derivedFreshKD`) hypothesizes `keyedMoveOf.isSome` for **all** declared
axioms — a ground chain's steps are statically unknown, so the walk must account for every
axiom's move or for none.  One non-flat-keyed axiom therefore makes `derivedFreshKD`
uninstantiable for the whole registry (never unsound — the protocol falls back to a manual
refinement), not merely for queries that touch that destructor. -/
def keyedMoveOf (ax : GLawfulRewriteRule Sig.toGTermSignature) : Option (KeyedMove Sig) :=
  match ax.rule.args.filter (ax.rule.rhs.occursIn ·), ax.rule.rhs with
  | [.func g cargs], .metaVar y =>
      match patIdx (Sig := Sig) (.metaVar y) cargs,
            (ax.rule.args.filter (fun a => !ax.rule.rhs.occursIn a)).mapM
              (patIdx (Sig := Sig) · cargs) with
      | some i, some js => some { head := g, arity := cargs.length, index := i, keyIdxs := js }
      | _, _ => none
  | _, _ => none

/-- Every keyed move the declared axioms provide. -/
def keyedMovesOf (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (KeyedMove Sig) :=
  axioms.filterMap keyedMoveOf

/-- **The registry's rule for each keyed move**, in the order of `keyedMovesOf`: the index of the
first rule that concludes what the equation's `kd` rule concludes, from premises among its own.
That is the `kd` rule itself, or the rule that made it redundant
(`AttackerRules.minimizeDestructionRules`). -/
def moveRules (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : List Nat :=
  axioms.filterMap fun ax => (keyedMoveOf ax).map fun _ =>
    registry.rules.findIdx fun r =>
      AttackerRules.subsumes Sig r.rule (AttackerRules.kdApplyRule Sig ax.rule)

/-- The context guard, returning the recorded consumer rule as well: a slot consuming `Fr t`
under a recorded non-`gen_fresh` rule. -/
def honestFreshSlotRule? (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (TimeMetaId × GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t then
          (ctx.filterMap fun c' => match c' with
            | .ruleAt R slot' =>
                if decide (slot' = slot) && !AtomicSources.isGenFreshRule R then
                  some (slot, R)
                else none
            | _ => none).head?
        else none
    | _ => none).head?

end Tamalean.Core.DerivedSources.Keyed
