import TamaleanDHExample.ModelComm
import TamaleanTheories.DH.DeterminateMatch

/-!
# Routing: which positions a search may invert at (fragment)

`TamaleanTheories.DH.Determinate` decides where matching still pins the valuation modulo
**exponent commutativity** — the theory of `ModelComm.lean`, which the source and
agreement development uses.  It is not a criterion for Tamarin's full DH theory (that one
also has products and inverses, so more positions are non-determinate); `Model.lean`,
which selects the full theory, therefore does not use this section.
-/

namespace TamaleanDHExample.RoutingComm

open TamaleanCore TamaleanDHExample.DHComm

private def dfltAct : GActionPattern protocolSig := .ProtoAction .Commit []

section Routing

open TamaleanTheories.DH

/-- The term Alice receives, projected out of the generated rule. -/
def aliceInTerm : protocolSig.GTermPattern :=
  match Alice_recvAndSendRule.premises.getD 1 (.In (.metaVar ⟨0⟩)) with
  | .In t => t
  | _ => .metaVar ⟨0⟩

/-- The argument of Alice's `Commit`, likewise. -/
def aliceCommitArg : protocolSig.GTermPattern :=
  match Alice_recvAndSendRule.actions.getD 3 dfltAct with
  | .ProtoAction _ [_, _, t] => t
  | _ => .metaVar ⟨0⟩

/-- Inverting through the **message** is safe: its exponent positions are `"g"^x`
and a bare variable, and neither can absorb an exponent. -/
example : Determinate Fun.exp aliceInTerm = true := by decide

/-- Inverting through the **key** is not: `Y^x` has a metavariable in base
position, so two different `(Y, x)` give one normal form. -/
example : Determinate Fun.exp aliceCommitArg = false := by decide

end Routing


end TamaleanDHExample.RoutingComm
