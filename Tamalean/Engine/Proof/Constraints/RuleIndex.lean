module

public import Tamalean.Engine.Proof.Constraints.FreshTwiceWitness
public import Tamalean.Engine.Proof.Checker.NodeEq

/-!
# Rules compared as numbers, or by the kernel

The checker decides the equality of two rules (`decide (r₁ = r₂)`) by evaluation: the kernel
unfolds both rules and compares their names (string literals, byte by byte), parameters and
patterns.  Cold, a rule with itself costs 4–27 ms and two rules 1–3 ms; in a piece of 200 nodes
the kernel's cache makes all but the first comparisons nearly free.

Two remedies that leave the rule's type alone:

* **Unequal rules, by their indices in the registry.**  The rules of a node are the registry's
  (a node of a realized context fires a rule of the registry), and the registry has no rule twice
  (`registry.rules.Nodup`, proved once per model).  So two rules at two different indices of the
  registry are different.  `freshTwiceReadIdx` is `freshTwiceRead` without the comparison of the
  two nodes' rules: it returns them, and the certificate states at which index of the registry
  each is (`registry.rules[i]? = some r`), which the kernel checks by comparing the registry's
  entry with the literal, by `Eq.refl`, and compares the two indices as numbers
  (`freshTwiceReadIdx_sound`).
* **Equal rules, by the kernel.**  `nodeEq` asks that every pair of nodes it identifies have one
  rule.  `checkNodeEqReductionR` returns its cases as if they had, with the pairs of rules, and
  the certificate states that the two lists of rules are one list (`rfl`), which the kernel
  checks by comparing the terms (`checkNodeEqReductionR_eq`).

Proofs: `RuleIndexSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What the witness `w` names, with the two nodes' rules**: as `freshTwiceRead`, with the two
rules returned in place of being compared. -/
def freshTwiceReadIdx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] (ctx : Ctx Sig) (w : FreshTwiceWitness) :
    Option (GLawfulProtocolRule Sig × GLawfulProtocolRule Sig × Sig.GTermPattern ×
      Sig.GTermPattern × List (Sig.GTermPattern × Sig.GTermPattern)) :=
  if E.frFromFresh then
    match ctx[w.node₁]?, ctx[w.node₂]? with
    | some (.node _ n), some (.node _ m) =>
        match n.freshAt? w.prem₁, m.freshAt? w.prem₂ with
        | some a, some b =>
            match equationsAt ctx w.eqs with
            | some ps => some (n.rule, m.rule, a, b, ps)
            | none => none
        | _, _ => none
    | _, _ => none
  else none

/-- The cases of `nodeEq` for the pairs `ps`, as if every pair had one rule. -/
def nodeEqBranchesR (T : GTheory Sig) (ps : List (Node Sig × Node Sig)) (next : Supply)
    (ctx : Ctx Sig) : List (Supply × Ctx Sig) :=
  [next.case T ((ps.flatMap fun p => p.1.paramEquations p.2).eraseDups.map fun e =>
    Constraint.eqTerm e.1 e.2) ctx]

/-- **`nodeEq` without comparing rules**: its cases as if every pair of nodes had one rule, and
the pairs of rules, for the kernel to compare. -/
def checkNodeEqReductionR (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (s t : TimeMetaId) :
    Option (List (Supply × Ctx Sig) ×
      List (GLawfulProtocolRule Sig × GLawfulProtocolRule Sig)) :=
  if decide (s = t) ||
      (let cls := slotClasses ctx; classRep cls s.val == classRep cls t.val) then
    match nodePairs ctx s t with
    | [] => none
    | ps => some (nodeEqBranchesR T ps next ctx, ps.map fun p => (p.1.rule, p.2.rule))
  else none

end Tamalean.Engine.Refutation.Checker
