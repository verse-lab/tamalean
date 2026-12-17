module

public import Tamalean.Engine.Proof.Constraints.Constraint
public import Tamalean.Engine.Normalized.FormulaInst

/-!
# One node per step: substituting a slot

A merge identifies two steps: it adds the time equation `#s = #t` (`freshUnique`, `chainUnique`,
`consumerCollide`, `edgeUnique`, `kuUnique`, `kdUnique`), and `nodeEq` equates the two nodes'
parameters.  Until now the context kept both nodes, and with them two copies of each edge, each
observation and each sort condition of the step.  Tamarin keeps one: a node equation is an
equation of its equation store (`solveNodeIdEqs`, `lib/theory/src/Theory/Constraint/Solver/
Reduction.hs:763`), whose substitution it applies to the whole constraint system (`substSystem`,
`:569`): the node ids are renamed and two nodes at one id become one (`substNodeIds`, `setNodes`,
`:621-641`), and the other parts are sets (`System`, `Constraint/System.hs:391`), so two edges the
renaming makes equal are one.

`Reduction.substituteSlot s t` is that step for one time equation
(`checkSubstituteSlotReduction`): where the context has `#s = #t` or `#t = #s`, its one case is
the context with `t` renamed to `s` in every other constraint (`Constraint.renameSlot`), and every
constraint the renaming changed dropped where it is now a copy of one further back
(`dropFlaggedCopies`): two nodes of one instance at `s` become one, and so do their edges, their
observations and their sort conditions.  The oldest copy stays where it was, so the order of what
is left is the context's.

**The equation goes where no other constraint names `t`** (`dropSlotEquation`), as `substitute`
drops a definition nothing else reads (`dropDefinition`), and as Tamarin keeps no equation for a
node id it has substituted: its equation store holds the substitution apart, and each proof step
ends by dropping it (`cleanup`, `Solver/ProofMethod.hs:311`).  Under a valuation with
`iv s = iv t` a constraint and its renaming mean the same, so a solution of the case is one of the
context once `t` is given the time point of `s`, which no other constraint of the case reads.
Where something still names `t`, the equation stays, and the case says what the context says, of
the same valuations: a formula in which a binder would capture `s` is left as it is
(`NNFFormula.captureFree`), and still means what it did next to the equation.  Two nodes equal
only modulo the theory the search does not rename at all (`slotRenamable`), so they keep their two
slots and the equation.

A renaming changes slots only: no term, so no sort condition and no normal-form condition.  The
case takes no name, so its supply is the context's.  The proofs are in `SubstituteSlotSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature}

/-- **The renaming of the slot `t` to `s`**: every other slot stands for itself. -/
def slotTo (s t : TimeMetaId) : TimeMetaId → TimeMetaId :=
  fun u => if u = t then s else u

/-- **A formula with `t` renamed to `s`**, where it mentions `t` and no binder captures `s`
(`NNFFormula.captureFree`); otherwise as it is. -/
def renameSlotFormula (s t : TimeMetaId) (φ : NNFFormula Sig) : NNFFormula Sig :=
  if φ.timeMetas.contains t && φ.captureFree (fun m => .metaVar m) (slotTo s t) then
    φ.subst (fun m => .metaVar m) (slotTo s t)
  else φ

/-- **A constraint with the slot `t` renamed to `s`**: a node's slot (its instance as it is), the
two ends of an edge and of a chain, a last position, and the free slots of a formula and of the
record of an opened existential (`renameSlotFormula`), as Tamarin substitutes its whole system,
its last node and its solved formulas included (`substSystem`, `substLastAtom`,
`Theory/Constraint/Solver/Reduction.hs:569, :599`).  A sort condition and a normal-form condition
name no slot. -/
def Constraint.renameSlot (s t : TimeMetaId) : Constraint Sig → Constraint Sig
  | .formula φ => .formula (renameSlotFormula s t φ)
  | .solved φ => .solved (renameSlotFormula s t φ)
  | .termCondition c => .termCondition c
  | .node u n => .node (slotTo s t u) n
  | .edge u k v l => .edge (slotTo s t u) k (slotTo s t v) l
  | .chain u k v l => .chain (slotTo s t u) k (slotTo s t v) l
  | .irreducible p => .irreducible p
  | .irreducibleAC p => .irreducibleAC p
  | .last u => .last (slotTo s t u)

/-- **The constraint is the time equation of `s` and `t`**, in either order. -/
def isSlotEquation (s t : TimeMetaId) (c : Constraint Sig) : Bool :=
  decide (c = .formula (.atom true (.tEq s t))) || decide (c = .formula (.atom true (.tEq t s)))

/-- **The constraint names the slot `t`** (`Constraint.timeMetas`, a formula's bound slots
included). -/
def Constraint.mentionsSlot (t : TimeMetaId) (c : Constraint Sig) : Bool :=
  c.timeMetas.contains t

/-- **The constraint as the case writes it, flagged where it is renamed**: the equations of `s`
and `t`, and a constraint that does not name `t`, as they are; any other with `t` renamed to `s`
(`Constraint.renameSlot`). -/
def renameSlotTagged (s t : TimeMetaId) (c : Constraint Sig) : Constraint Sig × Bool :=
  if isSlotEquation s t c || !c.mentionsSlot t then (c, false) else (c.renameSlot s t, true)

/-- **The flagged constraints that occur again further back, dropped**: the oldest copy stays,
and so does the order of the rest.  Only a flagged constraint is compared, with the rest. -/
def dropFlaggedCopies : List (Constraint Sig × Bool) → Ctx Sig
  | [] => []
  | (c, b) :: rest =>
      if b && rest.any (·.1 == c) then dropFlaggedCopies rest else c :: dropFlaggedCopies rest

/-- **The context with the slot `t` renamed to `s`**, the equations of `s` and `t` as they are,
and the copies the renaming makes dropped. -/
def substituteSlotCtx (s t : TimeMetaId) (ctx : Ctx Sig) : Ctx Sig :=
  dropFlaggedCopies (ctx.map (renameSlotTagged s t))

/-- **The context without the equation of `s` and `t`, where no other constraint names `t`**:
every copy of the equation, in either order, is dropped when no other constraint mentions `t`
(`Constraint.mentionsSlot`); otherwise the context stays as it is.  A solution of what remains,
with `t` given the time point of `s`, is one of the context. -/
def dropSlotEquation (s t : TimeMetaId) (C : Ctx Sig) : Ctx Sig :=
  if C.any (fun c => !isSlotEquation s t c && c.mentionsSlot t) then C
  else C.filter fun c => !isSlotEquation s t c

/-- **The case of `substituteSlot s t`**: the context with `t` renamed to `s`, the copies the
renaming makes dropped, and the equation of `s` and `t` dropped where no other constraint names
`t`: `dropSlotEquation s t (substituteSlotCtx s t ctx)` (`substituteSlotCase_eq`).  A constraint
the renaming leaves as it is names no `t` or is the equation, so only the renamed ones are asked
whether they still name `t`.  This is what the checker evaluates for each `substituteSlot` of a
plan. -/
def substituteSlotCase (s t : TimeMetaId) (ctx : Ctx Sig) : Ctx Sig :=
  let L := ctx.map (renameSlotTagged s t)
  if L.any (fun p => p.2 && p.1.mentionsSlot t && !isSlotEquation s t p.1) then
    dropFlaggedCopies L
  else (dropFlaggedCopies L).filter fun c => !isSlotEquation s t c

/-- **The `substituteSlot s t` reduction**: the context has the time equation `#s = #t` or
`#t = #s`.  One case: the context with `t` renamed to `s` in every other constraint, the copies
the renaming makes dropped (`substituteSlotCtx`), and the equation dropped where no other
constraint names `t` (`dropSlotEquation`, computed as `substituteSlotCase`), with the context's
supply.  Sound on every trace (`checkSubstituteSlotReduction_sound`). -/
def checkSubstituteSlotReduction (next : Supply) (ctx : Ctx Sig) (s t : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.any (isSlotEquation s t) then some [(next, substituteSlotCase s t ctx)] else none

end Tamalean.Engine.Refutation.Checker
