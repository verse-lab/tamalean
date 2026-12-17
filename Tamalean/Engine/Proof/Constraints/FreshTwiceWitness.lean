module

public import Tamalean.Engine.Proof.Constraints.FreshTwice

/-!
# A fresh name taken twice, checked from a witness

The closer for a fresh name taken by two steps of different rules (`freshTakenByTwoRules`)
searches the context: it collects the nodes with `Fr` premises, reads the context's definitions
(`ctxDefs`), resolves every fresh name of every such node (`resolveN`) and compares the nodes pair
by pair, each with itself too, and the rules of each pair.  On the two or three constraints a
leaf's hint names, the kernel spends most of that time comparing a rule with itself and building
the definitions of one equation.

The search knows what it found.  A **witness** (`FreshTwiceWitness`) names it: the positions of
the two nodes in the context, the position of an `Fr` premise in the rule of each, and, where the
two premises' terms are not one term, the position of the equation of the context that states
they are equal.  The checker (`freshTwiceW`) takes the two nodes and the equation apart and
compares what it finds: nothing is searched for, no definition is built, and no rule is compared
with itself.

`freshTwiceRead` is the same check with the comparisons of terms left to the kernel: it returns
the two fresh names and the two sides of each equation, and the certificate states what they are
(`freshTwiceRead_sound`), so the kernel compares the terms with literals, by `Eq.refl`.

The proofs about these definitions are in `FreshTwiceWitnessSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The fresh name a node takes at premise `l` of its rule**: the term of that premise under the
node's instance, where the premise is an `Fr`; `none` at any other premise, or past the last. -/
def Node.freshAt? (n : Node Sig) (l : Nat) : Option Sig.GTermPattern :=
  match n.rule.rule.premises[l]? with
  | some (.Fr t) => some (t.subst n.σ)
  | _ => none

/-- **A witness of a fresh name taken by two steps of different rules**: the positions of the two
nodes in the context, the position of the `Fr` premise in the rule of each, and the positions of
the equations of the context that lead from the first premise's term to the second's, each
continuing, in either orientation, from the term the one before it reached (none: the two terms
are one term). -/
structure FreshTwiceWitness where
  node₁ : Nat
  prem₁ : Nat
  node₂ : Nat
  prem₂ : Nat
  eqs : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- **The equations at the positions `es` lead from `a` to `b`**: each is an equation of the
context one side of which is the term reached so far, and the other side is the term reached
next; after the last, the term reached is `b`. -/
def linkedBy (ctx : Ctx Sig) (a b : Sig.GTermPattern) : List Nat → Bool
  | [] => decide (a = b)
  | e :: es =>
      match ctx[e]? with
      | some (.formula (.atom true (.mEq l r))) =>
          if l = a then linkedBy ctx r b es
          else if r = a then linkedBy ctx l b es
          else false
      | _ => false

/-- **Two steps of different rules take one fresh name, by the witness `w`**: the constraints of
the context at the two positions are nodes, of different rules, each with an `Fr` premise at the
position the witness names, and the equations the witness names lead from the first premise's
term to the second's (`linkedBy`); on a registry whose evidence records that only `fr` concludes
`Fr`. -/
def freshTwiceW (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] (ctx : Ctx Sig) (w : FreshTwiceWitness) : Bool :=
  E.frFromFresh &&
    match ctx[w.node₁]?, ctx[w.node₂]? with
    | some (.node _ n), some (.node _ m) =>
        match n.freshAt? w.prem₁, m.freshAt? w.prem₂ with
        | some a, some b => linkedBy ctx a b w.eqs && !decide (n.rule = m.rule)
        | _, _ => false
    | _, _ => false

/-- The two sides of the equations of the context at the positions `es`, in their order; `none`
where a position holds no equation. -/
def equationsAt (ctx : Ctx Sig) : List Nat → Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | [] => some []
  | e :: es =>
      match ctx[e]? with
      | some (.formula (.atom true (.mEq l r))) =>
          match equationsAt ctx es with
          | some ps => some ((l, r) :: ps)
          | none => none
      | _ => none

/-- **The equations `ps` lead from `a` to `b`**, each in either orientation, as a proposition: of
literal terms it is proved by `rfl`s, which the kernel checks by comparing the literals. -/
def Linked : Sig.GTermPattern → Sig.GTermPattern →
    List (Sig.GTermPattern × Sig.GTermPattern) → Prop
  | a, b, [] => a = b
  | a, b, p :: ps => (p.1 = a ∧ Linked p.2 b ps) ∨ (p.2 = a ∧ Linked p.1 b ps)

/-- **What the witness `w` names, read off the context**: the fresh names of the two nodes at the
premises it names, and the two sides of each equation it names (`equationsAt`); `none` where a
position does not hold what the witness says, or the two nodes have one rule.  The certificate
states the terms, so the kernel compares them with literals (`freshTwiceRead_sound`). -/
def freshTwiceRead (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] (ctx : Ctx Sig) (w : FreshTwiceWitness) :
    Option (Sig.GTermPattern × Sig.GTermPattern ×
      List (Sig.GTermPattern × Sig.GTermPattern)) :=
  if E.frFromFresh then
    match ctx[w.node₁]?, ctx[w.node₂]? with
    | some (.node _ n), some (.node _ m) =>
        if n.rule = m.rule then none
        else match n.freshAt? w.prem₁, m.freshAt? w.prem₂ with
          | some a, some b =>
              match equationsAt ctx w.eqs with
              | some ps => some (a, b, ps)
              | none => none
          | _, _ => none
    | _, _ => none
  else none

end Tamalean.Engine.Refutation.Checker
