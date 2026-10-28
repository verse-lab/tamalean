import Tamalean.Engine.Normalized.Witness
import Tamalean.Engine.Proof.Checker.RedundancyPairing
import Tamalean.Engine.Theory.FreshSubst

/-!
# What the attacker knows, and the lift from `KD` to `KU`

The construction of a trace (`SolvedForm.lean`) keeps what the attacker knows at each point
(`Knowledge`): the terms whose `KU`, and those whose `KD`, the steps so far concluded.  A `KU` or
a `KD` already known is not concluded again, since two steps concluding one attacker fact are
redundant (the merges, `CriteriaData.kuUnique` and `kdUnique`).

The steps are computed from the instance, because which of them is redundant depends on it.
This shows in **the lift** from `KD t` to `KU t` (`liftKU`):

* a term without a fresh name is built from public names, with `pub` and the construction
  rules (`publicKU`), and its `KD` is not used: Tamarin rejects a `KD` of such a term
  (`RedundancyFresh.lean`);
* an application of a transparent head (a pair) is taken apart and rebuilt, each component
  projected and lifted in turn, or built from public names if it has no fresh name: Tamarin's
  normal form has no `coerce` of a pair (`RedundancyPairing.lean`);
* anything else, a ciphertext or a fresh name, is coerced.

A registry without the rule a step needs (`coerce`, `pub`, a construction or a projection rule)
gives `none`.
-/

namespace Tamalean.Core

open Tamalean.Core.Witness Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **What the attacker knows** at a point of a trace under construction: the terms whose `KU`,
and those whose `KD`, the steps so far concluded. -/
structure Knowledge (Sig : GProtocolSignature) where
  ku : List Sig.GTerm := []
  kd : List Sig.GTerm := []

namespace Knowledge

/-- The knowledge after a step concluding `KU t`. -/
def addKU (K : Knowledge Sig) (t : Sig.GTerm) : Knowledge Sig := { K with ku := t :: K.ku }

/-- The knowledge after a step concluding `KD t`. -/
def addKD (K : Knowledge Sig) (t : Sig.GTerm) : Knowledge Sig := { K with kd := t :: K.kd }

end Knowledge

namespace Derivation

/-- A piece of a derivation: its steps, and what the attacker knows after them. -/
abbrev Piece (Sig : GProtocolSignature) := List (StepD Sig) × Knowledge Sig

/-! ## The steps, one rule each

Each is the witness step of one attacker rule, found in the registry: the engine's copy of a
step the redundancy eliminations build (`coerceStep`, `projStep`, `constructStep`, `pubStep`,
`kuStep`). -/

section Steps

variable (registry : GRuleRegistry Sig)

/-- `coerce t`: from `KD t` to `KU t`. -/
def coerceD? (t : Sig.GTerm) : Option (StepD Sig) :=
  (registry.rules.findIdx? fun r => decide (r = AttackerRules.coerce Sig)).map (⟨·, [t]⟩)

/-- `pub c`: `KU` of the public name `c`. -/
def pubD? (c : String) : Option (StepD Sig) :=
  (registry.rules.findIdx? fun r => decide (r = AttackerRules.pub Sig)).map (⟨·, [.const c]⟩)

/-- `ku_f(args)`: from `KU` of each argument to `KU f(args)`. -/
def kuD? (f : Sig.FunSym) (args : List Sig.GTerm) : Option (StepD Sig) :=
  (registry.rules.findIdx? fun r => decide (r.rule = AttackerRules.kuApplyRule Sig f)).map
    (⟨·, args⟩)

/-- The `i`-th projection of `f(args)`: from `KD f(args)` to `KD` of argument `i`, by the rule
`[KD f(?0, …, ?(n-1))] --> [KD ?i]` a transparent head has (`TransparentHead.okB`). -/
def projD? (f : Sig.FunSym) (i : Nat) (args : List Sig.GTerm) : Option (StepD Sig) :=
  (registry.rules.findIdx? fun r =>
    decide (r.rule.premises = [.KD (.func f (argPats Sig args.length))]) &&
      decide (r.rule.conclusions = [.KD (.metaVar ⟨i⟩)]) &&
      r.rule.actions.isEmpty && r.rule.sideConditions.isEmpty).map (⟨·, args⟩)

end Steps

/-! ## `KU` from public names -/

section Public

variable (registry : GRuleRegistry Sig)

mutual

/-- **`KU t` from public names**: `pub` for a constant, and for an application the construction
of its arguments, then `ku_f`; nothing for a term whose `KU` is known.  The engine's copy of
`constructKU`, the construction the fresh-names elimination puts in the place of a `coerce`.
`none` for a term with a fresh name. -/
def publicKU : Sig.GTerm → Knowledge Sig → Option (Piece Sig)
  | .const c, K =>
      if K.ku.contains (.const c) then some ([], K)
      else (pubD? registry c).map fun st => ([st], K.addKU (.const c))
  | .fresh n, K => if K.ku.contains (.fresh n) then some ([], K) else none
  | .func f args, K =>
      if K.ku.contains (.func f args) then some ([], K)
      else
        match publicKUArgs args K with
        | some (steps, K') =>
            (kuD? registry f args).map fun st => (steps ++ [st], K'.addKU (.func f args))
        | none => none

/-- `publicKU` of the terms, one after the other. -/
def publicKUArgs : List Sig.GTerm → Knowledge Sig → Option (Piece Sig)
  | [], K => some ([], K)
  | a :: as, K =>
      match publicKU a K with
      | some (s₁, K₁) =>
          match publicKUArgs as K₁ with
          | some (s₂, K₂) => some (s₁ ++ s₂, K₂)
          | none => none
      | none => none

end

end Public

/-! ## The lift -/

section Lift

variable (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))

mutual

/-- **The lift**: `KU t` from `KD t`, which the state holds.  Nothing if `KU t` is known; from
public names if `t` has no fresh name; for an application of a transparent head (`heads`, with
its arity), the components' `KU` (`liftArgs`) and then `ku_f`; a `coerce` otherwise.  The
engine's copy of `deriveKU`, the derivation the pairing elimination puts in the place of a
`coerce` of a pair, with the fresh-names elimination's construction for the parts without a
fresh name. -/
def liftKU : Sig.GTerm → Knowledge Sig → Option (Piece Sig)
  | .func f args, K =>
      if K.ku.contains (.func f args) then some ([], K)
      else if (GTerm.func f args : Sig.GTerm).freshFree then publicKU registry (.func f args) K
      else if heads.contains (f, args.length) then
        match liftArgs f args 0 args K with
        | some (steps, K') =>
            (kuD? registry f args).map fun st => (steps ++ [st], K'.addKU (.func f args))
        | none => none
      else (coerceD? registry (.func f args)).map fun st => ([st], K.addKU (.func f args))
  | t, K =>
      if K.ku.contains t then some ([], K)
      else if t.freshFree then publicKU registry t K
      else (coerceD? registry t).map fun st => ([st], K.addKU t)

/-- The `KU` of the components `as` of `f(whole)`, the first of them the `i`-th: a component is
projected, unless its `KU` or its `KD` is known or it has no fresh name, and then lifted. -/
def liftArgs (f : Sig.FunSym) (whole : List Sig.GTerm) :
    Nat → List Sig.GTerm → Knowledge Sig → Option (Piece Sig)
  | _, [], K => some ([], K)
  | i, a :: as, K =>
      let proj : Option (Piece Sig) :=
        if K.ku.contains a || a.freshFree || K.kd.contains a then some ([], K)
        else (projD? registry f i whole).map fun st => ([st], K.addKD a)
      match proj with
      | some (s₁, K₁) =>
          match liftKU a K₁ with
          | some (s₂, K₂) =>
              match liftArgs f whole (i + 1) as K₂ with
              | some (s₃, K₃) => some (s₁ ++ s₂ ++ s₃, K₃)
              | none => none
          | none => none
      | none => none

end

end Lift

end Derivation

end Tamalean.Core
