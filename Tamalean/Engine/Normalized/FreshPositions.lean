import Tamalean.Engine.Normalized.Freshness

/-!
# Fact positions that always hold a fresh name

Tamarin knows from sorts that `~x` is a fresh name, and from the rules which state-fact
positions carry one: `!Psk($A, $B, ~psk)` is concluded only by a rule that took `~psk` from
`Fr(~psk)`, so every rule reading `!Psk(A, B, psk)` holds a fresh name in `psk`, sort or no
sort.  This file computes that information from a registry, and `FreshPositionsSound.lean`
proves it once.

A **position** `(F, i)` is argument `i` of the protocol fact `F`.  A set `S` of positions is
**closed** (`Closed`) when every rule, at every position of `S` of every protocol fact it
concludes, puts a variable it binds to a fresh name (`freshVar`):

* a variable the rule side-conditions `isFresh` (Tamarin's `~x`), or
* a variable it reads from a premise `Fr(x)`, or from a position of `S` of a protocol-fact
  premise.

`invariant` shows, by strong induction on the trace, that in every reachable state every
position of a closed set holds a fresh name, and `freshVar_sound` that a variable a rule binds
fresh evaluates, normalized, to a fresh name in every step of the rule.  Soundness asks nothing
of `S` but closedness, which is decidable; the rules are all the registry's, the attacker's
included (they conclude no protocol fact, so they never falsify it).

`freshPositions` computes the largest closed set, the greatest fixpoint of `prune` below every
position some rule concludes, and `closed_freshPositions` proves it closed for every rule list,
so a model needs no check of its own.

The proofs about these definitions are in `FreshPositionsSound.lean`.
-/

namespace Tamalean.Core.FreshPositions

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- A set of protocol-fact argument positions: `(F, i)` is argument `i` of the fact `F`. -/
abbrev PosSet (Sig : GProtocolSignature) := List (Sig.FactSym × Nat)

/-- Membership in a position set, as a `Bool`. -/
def PosSet.has (S : PosSet Sig) (s : Sig.FactSym) (j : Nat) : Bool :=
  S.any fun e => decide (e = (s, j))

/-! ## Closed position sets -/

/-- A premise binds `x` to a fresh name under `S`: it is `Fr(x)`, or a protocol fact with `x`
at one of its positions in `S`. -/
def premiseFresh (S : PosSet Sig) (x : TermMetaId) : GFactPattern Sig → Bool
  | .Fr (.metaVar y) => decide (y = x)
  | .ProtoFact s args => args.zipIdx.any fun e => decide (e.1 = .metaVar x) && S.has s e.2
  | _ => false

/-- The rule binds the metavariable `x` to a fresh name under `S`: an `isFresh` side
condition, or a premise (`premiseFresh`). -/
def freshVar (S : PosSet Sig) (R : GProtocolRule Sig) (x : TermMetaId) : Bool :=
  decide (GTermCondition.isFresh (.metaVar x) ∈ R.sideConditions)
    || R.premises.any (premiseFresh S x)

/-- A conclusion argument is fresh under `S`: a metavariable the rule binds fresh. -/
def freshArg (S : PosSet Sig) (R : GProtocolRule Sig) : Sig.GTermPattern → Bool
  | .metaVar x => freshVar S R x
  | _ => false

/-- **`S` is closed under the rules**: every rule puts, at every position of `S` of every
protocol fact it concludes, a variable it binds to a fresh name. -/
def Closed (rules : List (GLawfulProtocolRule Sig)) (S : PosSet Sig) : Bool :=
  rules.all fun lr => lr.rule.conclusions.all fun
    | .ProtoFact s args => args.zipIdx.all fun e => !S.has s e.2 || freshArg S lr.rule e.1
    | _ => true

/-! ## The largest closed set

Positions are pruned from the set of every position some rule concludes until none is left
to prune.  The result is closed for every rule list (`closed_freshPositions`). -/

/-- Add a position unless it is already there. -/
def PosSet.insert (S : PosSet Sig) (s : Sig.FactSym) (j : Nat) : PosSet Sig :=
  if S.has s j then S else S ++ [(s, j)]

/-- Every position of every protocol fact the rules conclude, in the order the rules first
conclude them. -/
def allPositions (rules : List (GLawfulProtocolRule Sig)) : PosSet Sig :=
  rules.foldl (init := []) fun acc lr => lr.rule.conclusions.foldl (init := acc) fun acc' F =>
    match F with
    | .ProtoFact s args => (List.range args.length).foldl (init := acc') fun a j => a.insert s j
    | _ => acc'

/-- A position survives a round when every rule concluding its fact puts there a variable it
binds fresh under `S` (a conclusion too short to have the position says nothing). -/
def keep (rules : List (GLawfulProtocolRule Sig)) (S : PosSet Sig)
    (e : Sig.FactSym × Nat) : Bool :=
  rules.all fun lr => lr.rule.conclusions.all fun
    | .ProtoFact s args =>
        !decide (s = e.1) || (match args[e.2]? with
          | some q => freshArg S lr.rule q
          | none => true)
    | _ => true

/-- One round of pruning. -/
def prune (rules : List (GLawfulProtocolRule Sig)) (S : PosSet Sig) : PosSet Sig :=
  S.filter (keep rules S)

/-- Prune until a round removes nothing, for at most `n` rounds. -/
def gfp (rules : List (GLawfulProtocolRule Sig)) : Nat → PosSet Sig → PosSet Sig
  | 0, S => S
  | n + 1, S =>
      if (prune rules S).length = S.length then S else gfp rules n (prune rules S)

/-- **The fresh positions of a rule list**: the largest closed set of concluded positions.
Every round but the last removes a position, so one round more than there are positions
suffices. -/
def freshPositions (rules : List (GLawfulProtocolRule Sig)) : PosSet Sig :=
  gfp rules ((allPositions rules).length + 1) (allPositions rules)

end Tamalean.Core.FreshPositions
