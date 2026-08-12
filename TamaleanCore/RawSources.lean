import TamaleanCore.Match
import TamaleanCore.Clash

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

namespace TamaleanCore.RawSources

open TamaleanCore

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

/-! ## KD closure — forward deconstruction from the outputs -/

/-- One forward step: from the current KD-known terms, everything one
deconstruction rule can extract (`carrier` matched against a known term, `rhs`
instantiated).  Keys become `KU` obligations handled by `kuGrounds`, not gates on
the closure (the checker enforces reachability of keys). -/
def kdStep (registry : GRuleRegistry Sig) (known : List Sig.GTermPattern) :
    List Sig.GTermPattern :=
  (deconstructionRules registry).flatMap fun r =>
    known.filterMap fun t =>
      match matchTermPat r.carrier t [] with
      | some σ => some (r.rhs.subst σ.toSubst)
      | none => none

/-- Fuel-bounded forward closure of the protocol outputs under deconstruction.
Terminates because every `rhs` is a strict subterm of its `carrier`. -/
def kdClosure (registry : GRuleRegistry Sig) : Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | 0, known => known
  | fuel + 1, known =>
      let next := dedupT (known ++ kdStep registry known)
      if next.length == known.length then known
      else kdClosure registry fuel next

def defaultFuel : Nat := 8

/-- The attacker's deconstruction knowledge: the KD closure of the outputs, kept
**uncanonicalized** (distinct variables preserved so `matchTermPat` respects linearity). -/
def kdKnowledge (registry : GRuleRegistry Sig) : List Sig.GTermPattern :=
  kdClosure registry defaultFuel (protocolOutputs registry)

/-- The KD closure as alpha-insensitive skeletons — for display only. -/
def kdSkeletons (registry : GRuleRegistry Sig) : List Sig.GTermPattern :=
  dedupT ((kdKnowledge registry).map canonTerm)

/-! ## KU grounding -/

/-- Is `t` deconstructible — an instance of a **structured** element of the KD
knowledge, matched linearity-respectingly?  A *bare* closure variable is excluded (it
would match anything → unsound over-claim); `matchTermPat c t` succeeds iff `t` is an
instance of the structured pattern `c` (a structured pattern facing a bare query meta
fails, which is the correct conservative behavior). -/
def coerceable (kd : List Sig.GTermPattern) (t : Sig.GTermPattern) : Bool :=
  kd.any fun c =>
    (match c with | .metaVar _ => false | _ => true) && (matchTermPat c t []).isSome

/-- Does `KU(t)` ground?  **Conservative — must over-approximate open chains** (a
`true` here will later license the checker to omit a source refinement, so a false
`true` would be unsound; a spurious `false` merely over-flags, which is safe).

* a public constant grounds;
* an unconstrained metavariable does **not** ground — it is an open chain;
* a function application grounds by `coerce` (it is deconstructible from the outputs)
  or by construction from grounded arguments. -/
def kuGrounds (registry : GRuleRegistry Sig) (kd : List Sig.GTermPattern) :
    Nat → Sig.GTermPattern → Bool
  | 0, _ => false
  | fuel + 1, t =>
      match t with
      | .concrete _ => true                       -- public constant / fresh literal
      | .metaVar _ => false                        -- unconstrained → open chain (flag it)
      | .func f args =>
          coerceable kd t ||                       -- coerce: deconstructible from the outputs
            (memT constructorSyms f &&
              args.all (kuGrounds registry kd fuel ·))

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

end TamaleanCore.RawSources
