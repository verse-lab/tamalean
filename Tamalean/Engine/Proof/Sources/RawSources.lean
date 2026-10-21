import Tamalean.Engine.Proof.Matching.Match
import Tamalean.Engine.Theory.Clash

/-!
# Automatic raw sources — Step 1: prove out grounding (untrusted)

Compute, from a `GRuleRegistry` alone, whether the attacker's message-deduction
sources **ground** (terminate) or leave **open chains** (partial deconstructions),
Tamarin-faithfully — so a well-typed protocol like MinimalPSK grounds to zero open
chains and only genuinely under-determined facts are flagged for the user.

This is the untrusted, term-level, **normal-form-aware** computation.  The key idea
(vs. a coarse fact-class loop analysis, which would flag every `KU`/`KD`): the
attacker only deconstructs messages it actually *receives from the protocol*
(N-rules — no construct-then-deconstruct), so `KD` knowledge is the **forward
closure of the protocol's `Out` conclusions under the deconstruction rules** (each
step shrinks the term → bounded).  `KU(t)` then grounds by construction from
grounded parts, by `coerce` from that `KD` closure, or as a public constant.  An
open chain is an attacker-supplied (`In`) message whose `KU` fails to ground — e.g.
an opaque received variable, which a well-typed protocol never has.

Untrusted diagnostics only: nothing here is imported by the trusted checker.
Soundness + checker integration are a deferred Step 2.
-/

namespace Tamalean.Core.RawSources

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Open-chain diagnostics -/

inductive PartialReason where
  | openKnowledge  -- an attacker `KU` that never grounds (e.g. an opaque received var)
  | depthBound     -- the closure search ran out of fuel
  deriving DecidableEq

structure PartialLeaf (Sig : GProtocolSignature) where
  query : GFactPattern Sig
  reason : PartialReason
  deriving DecidableEq

/-- Alpha-insensitive term skeleton: collapse all metavariable identities so terms
from different rules (whose params are numbered independently) compare equal. -/
def canonTerm (t : Sig.GTermPattern) : Sig.GTermPattern :=
  t.subst (fun _ => .metaVar ⟨0⟩)

/-! ## Reading the registry -/

/-- The message arguments of every `Out` conclusion — what the attacker receives. -/
def protocolOutputs (registry : GRuleRegistry Sig) : List Sig.GTermPattern :=
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.filterMap fun
      | .Out t => some t
      | _ => none

/-- A deconstruction rule read off the registry: `[KD carrier, KU keys…] → KD rhs`. -/
structure DeconRule (Sig : GProtocolSignature) where
  carrier : Sig.GTermPattern
  keys : List Sig.GTermPattern
  rhs : Sig.GTermPattern

/-- The registry's deconstruction (`kd_*`) rules, in `carrier/keys/rhs` form. -/
def deconstructionRules (registry : GRuleRegistry Sig) : List (DeconRule Sig) :=
  registry.rules.filterMap fun lr =>
    match lr.rule.conclusions with
    | [.KD rhs] =>
        let kds := lr.rule.premises.filterMap fun | .KD c => some c | _ => none
        let kus := lr.rule.premises.filterMap fun | .KU k => some k | _ => none
        match kds with
        | [carrier] => some { carrier, keys := kus, rhs }
        | _ => none
    | _ => none

/-- The constructor function symbols (attacker can build these). -/
def constructorSyms : List Sig.FunSym :=
  Sig.toGTermSignature.funSymbols.filter fun f => !Sig.toGTermSignature.isDestructor f

/-- Decidable-equality list membership (avoids needing `BEq` on patterns). -/
def memT [DecidableEq α] (l : List α) (x : α) : Bool := l.any (fun y => decide (y = x))

/-- Decidable-equality dedup (avoids needing `BEq` on patterns). -/
def dedupT [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedupT xs; if memT r x then r else x :: r

def defaultFuel : Nat := 8

/-! ## KU grounding (defined before the KD closure, whose extractions key-check) -/

/-- Is `t` deconstructible — an instance of a **structured** element of the KD
knowledge, matched linearity-respectingly?  A *bare* closure variable is excluded (it
would match anything → unsound over-claim); `matchTermPat c t` succeeds iff `t` is an
instance of the structured pattern `c`. -/
def coerceable (kd : List Sig.GTermPattern) (t : Sig.GTermPattern) : Bool :=
  kd.any fun c =>
    (match c with | .metaVar _ => false | _ => true) && (matchTermPat c t []).isSome

/-- Does `KU(t)` ground?  **Conservative — over-approximates open chains.**
A public constant grounds; an unconstrained metavariable does **not** (open chain);
a function application grounds by `coerce` from the KD knowledge or by construction
from grounded arguments. -/
def kuGrounds (registry : GRuleRegistry Sig) (kd : List Sig.GTermPattern) :
    Nat → Sig.GTermPattern → Bool
  | 0, _ => false
  | fuel + 1, t =>
      match t with
      | .fresh _ | .const _ => true
      | .metaVar _ => false
      | .func f args =>
          coerceable kd t ||
            (memT constructorSyms f && args.all (kuGrounds registry kd fuel ·))

/-! ## KD closure — forward deconstruction from the outputs -/

/-- One forward step: everything one deconstruction rule can extract (`carrier`
matched against a known term, `rhs` instantiated).  An extraction is admitted **only
if its keys `KU`-ground** w.r.t. the current knowledge — so the closure
under-approximates KD knowledge (sound for grounding: it never claims the attacker can
extract with a key it cannot obtain). -/
def kdStep (registry : GRuleRegistry Sig) (known : List Sig.GTermPattern) :
    List Sig.GTermPattern :=
  (deconstructionRules registry).flatMap fun r =>
    known.filterMap fun t =>
      match matchTermPat r.carrier t [] with
      | some σ =>
          if (r.keys.map (·.subst σ.toSubst)).all (kuGrounds registry known defaultFuel) then
            some (r.rhs.subst σ.toSubst)
          else none
      | none => none

/-- Fuel-bounded forward closure of the protocol outputs under deconstruction.
Terminates because every admitted `rhs` is a strict subterm of its `carrier`. -/
def kdClosure (registry : GRuleRegistry Sig) : Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | 0, known => known
  | fuel + 1, known =>
      let next := dedupT (known ++ kdStep registry known)
      if next.length == known.length then known
      else kdClosure registry fuel next

/-- The attacker's deconstruction knowledge: the KD closure of the outputs, kept
**uncanonicalized** (distinct variables preserved so `matchTermPat` respects linearity). -/
def kdKnowledge (registry : GRuleRegistry Sig) : List Sig.GTermPattern :=
  kdClosure registry defaultFuel (protocolOutputs registry)

/-- The KD closure as alpha-insensitive skeletons — for display only. -/
def kdSkeletons (registry : GRuleRegistry Sig) : List Sig.GTermPattern :=
  dedupT ((kdKnowledge registry).map canonTerm)

/-! ## Open chains -/

/-- Every attacker-supplied message across the registry: the `In`-premise arguments
of the protocol rules (the attacker must `KU` these). -/
def inputObligations (registry : GRuleRegistry Sig) : List Sig.GTermPattern :=
  registry.rules.flatMap fun lr =>
    if lr.role = .attacker then [] else
    lr.rule.premises.filterMap fun
      | .In t => some t
      | _ => none

/-- The open chains: `In`-supplied messages whose `KU` does not ground.  Empty means
the protocol's raw sources fully ground (Tamarin-faithful, no partial deconstructions). -/
def openChains (registry : GRuleRegistry Sig) : List (PartialLeaf Sig) :=
  let kd := kdKnowledge registry
  (inputObligations registry).filterMap fun t =>
    if kuGrounds registry kd defaultFuel t then none
    else some { query := .KU t, reason := .openKnowledge }

end Tamalean.Core.RawSources
