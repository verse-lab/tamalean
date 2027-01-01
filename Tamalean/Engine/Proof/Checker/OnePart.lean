module

public import Tamalean.Engine.Proof.Checker.RedundancyShapes
public import Tamalean.Engine.Proof.Constraints.GroupSplit

/-!
# A deconstruction at a group that reads a single atom

At the operation of an abelian group, Tamarin's deconstruction rules read a sum and a key that
cancels part of it and keeps part of it: xor's `[KD(x ⊕ y), KU(y ⊕ z)] --> [KD(x ⊕ z)]`
(`lib/theory/src/Theory/Tools/IntruderRules.hs`).  A term with one part at the operation, an atom
of the group, has nothing to keep once part of it is cancelled, so it is never deconstructed there;
nor at the group's inverse, which is deconstructed only at an inverse.  Where a theory's criteria
say so of a group the carrier records (`OnePartAt`), a node of such a deconstruction whose received
term is an atom in every instance is no step of a trace they keep, whatever its key.  Here, in the
precompiled engine, so that the search runs it compiled.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **An application whose head the carrier keeps**, at its arity (`GTheory.keepsHead`), of a
symbol other than the group's three and not merged: an atom of the group in every instance, as
`hpk(~k)`. -/
def keptAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) :
    Sig.GTermPattern → Bool
  | .func f args => !(f == G.op || G.inv == some f || f == G.unit) && !G.keyed.contains f &&
      T.keepsHead f && args.length == Sig.funArity f
  | _ => false

/-- **The group is the one at these symbols**: its operation, inverse, unit and merged heads. -/
@[noinline] def groupIs (op : Sig.FunSym) (i : Option Sig.FunSym) (u : Sig.FunSym)
    (keyed : List Sig.FunSym) (G : SymbolGroup Sig.toGTermSignature) : Bool :=
  decide (G.op = op) && decide (G.inv = i) && decide (G.unit = u) && decide (G.keyed = keyed)

/-- **Dispatch on the owner of a group's operation and inverse**: the first where `in₁` has both,
the second where it has neither, and no group otherwise. -/
@[noinline] def dispatchGroup (in₁ : Sig.FunSym → Bool)
    (a b : SymbolGroup Sig.toGTermSignature → Bool) (G : SymbolGroup Sig.toGTermSignature) :
    Bool :=
  if in₁ G.op && G.inv.all in₁ then a G
  else if !in₁ G.op && G.inv.all (fun f => !in₁ f) then b G
  else false

/-- **A context with a deconstruction at a group that reads a single atom**: a node of the
deconstruction rule at the first argument of the operation or of the inverse of a group the
carrier records that `onePart` selects, whose received term, read after the context's definitions,
is an atom in every instance (`groupAtom`, with what the context says after its definitions, or
`keptAtom`). -/
@[noinline] def onePartCheck (T : GTheory Sig) (inT : Sig.FunSym → Bool)
    (onePart : SymbolGroup Sig.toGTermSignature → Bool) (_ : LeafView Sig) (ctx : Ctx Sig) :
    Bool :=
  let c := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T c
  let res := fun p => resolveN defs.get (defs.get.length + 1) p
  let sorted : Thunk (List TermMetaId) := Thunk.mk fun _ =>
    closeUnderDefs defs.get (defs.get.length + 1) (atomMetas c)
  let rirrs : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ => (irreducibleApps c).map res
  ctx.any fun x => match x with
    | .node _ n => match n.rule.rule.conclusions with
      | [.KD (.func g _)] =>
          inT g && T.groups.any fun G => (decide (G.op = g) || decide (G.inv = some g)) &&
            onePart G && theoryDeconstruction? inT n.rule.rule == some (g, 0) &&
            (groupAtom T G sorted.get rirrs.get (res (n.σ ⟨0⟩)) ||
              keptAtom T G (res (n.σ ⟨0⟩)))
      | _ => false
    | _ => false

end Tamalean.Engine.Refutation.Checker
