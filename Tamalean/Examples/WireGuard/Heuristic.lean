module

public import Tamalean.Examples.WireGuard.Model
meta import Tamalean.Examples.WireGuard.Model

/-!
# WireGuard's ranking

The model's authors run Tamarin with the model's own oracle (`wireguard.oracle`, with
`--heuristic=O`): Tamarin puts the goals the oracle ranks first, in its order, and the others in
the order of its smart ranking (`OracleSmartRanking`,
`Theory/Constraint/Solver/ProofMethod.hs:487` and `:623`).  The oracle ranks goals of `sources`
only, so the other lemmas are proved with the smart ranking.  This file gives the model its own
ranking in the same way: Tamarin's smart ranking (`Heuristic.tamarinSmart`), with one rule of the
model's own for its loop breakers (`afterOwnReceipts`).  `Sources.lean` proves `sources` with it
(`certify by_induction 36 ranked_by ranking`).

A ranking is guidance for the search only: it orders the moves the search takes at a leaf, and
cannot add or drop one.  Which plans the kernel accepts does not depend on it.
-/

@[expose] public section

namespace Tamalean.Examples.WireGuard

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.TamarinRanking

/-- **The messages the step of a premise receives**: where the move `g` solves a premise of the
step at a slot, the terms of the `In` and `KU` premises of that step, after the leaf's definitions
(`res`); none for another move. -/
def ownReceipts {Sig : GProtocolSignature} (info : LeafInfo Sig)
    (res : Sig.GTermPattern → Sig.GTermPattern) (g : SmartGoal Sig) : List Sig.GTermPattern :=
  match g.candidate.move with
  | .solvePremise t _ => (nodesAt info.ctx t).flatMap fun (n : Node Sig) =>
      n.premises.filterMap fun (F : GFactPattern Sig) => match F with
        | .In u | .KU u => some (res u)
        | _ => none
  | _ => []

/-- **A loop breaker waits only for the messages its own step receives.**  The loop breaker `g`
is ranked as an ordinary protocol premise as soon as no other open goal that is no loop breaker is
the `KU` of a message its own step receives (`ownReceipts`).

**Why.**  WireGuard's transport phase loops: `Send_Init_Loop` and `Receive_Init_Loop` consume the
initiator's state `St_Init_3` and produce it again, and `Send_Resp_Loop` and `Receive_Resp_Loop`
the responder's `St_Resp_3`, so those state premises are loop breakers.  Tamarin's default ranking
`s` delays a loop breaker behind every useful goal (`tagUsefulness LoopBreaker = 1`,
`Theory/Constraint/Solver/ProofMethod.hs:1073`), and in `sources`, a formula with a `KU` guard,
every `KU` goal is useful (`Theory/Constraint/Solver/Goals.hs:113-114`).  So the state of a loop
step waits behind every `KU` goal, those of other sessions' messages too, whose sources open more
of them.  On the step cases of `AlreadyKnownSIDR` and `AlreadyKnownSIDI` the cases left open are
closed by the state's sources, which bring an instance of the induction hypothesis about the
session; the search under `tamarinSmart` reaches them only behind every other `KU` goal and gives
no verdict within 15 minutes, and Tamarin with `s` gives none on the first of them either.

With the rule, at a `Receive_Init_Loop` step, which receives
`format4('4', x, nRI, aead(kRI, nRI, p, 'e'))`, the search first solves the `KU` of that message,
then the state `St_Init_3`; a `Send_Init_Loop` step receives nothing, so its state is ranked as an
ordinary premise at once.  This is the order of the model's oracle, which ranks `KU(format4(…))`
at 90 before the states (`Init_3`, `Resp_3`) at 80; here it follows from the rules, and names no
fact or symbol of the model.  Every other move is ranked as `tamarinSmart` ranks it. -/
def afterOwnReceipts {Sig : GProtocolSignature} : BreakerRelease Sig := fun info res goals g =>
  let own := ownReceipts info res g
  !goals.any fun g' => !g'.breaker && g'.isOpen && g'.candidate.order != g.candidate.order &&
    g'.ku.any (own.contains ·)

/-- **WireGuard's ranking**: Tamarin's smart ranking, where a loop breaker waits only for the
messages its own step receives (`afterOwnReceipts`). -/
def ranking : Heuristic protocolSig :=
  { Heuristic.tamarinSmart registry (release := afterOwnReceipts) with
    name := "WireGuard's ranking" }

end Tamalean.Examples.WireGuard
