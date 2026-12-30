module

public import Tamalean.Engine.Proof.Constraints.Constraint

/-!
# The degree of a group term, and the atoms the counts read

A carrier that records a group (`GTheory.groups`) records that its normalizer brings a product, an
inverse or the unit to a term of the same degree (`SymbolGroup.DegreeLaw`).  The degree of a
pattern (`patDegree`) is the same in every instance where every leaf of it below the group's
symbols is an atom in every instance (`countAtom`).  The counting closers (`groupConflict`,
`atomConflict`) read it, and so does the irreducibility test, to rule out that a case of a table
applies (`degreePruned`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The degree of a pattern in the group `G`**, of the atoms with the head `k` (of all atoms:
`none`), the same in every instance: `atom p` says that every instance of `p`, a leaf of the
pattern below the group's symbols, is an atom, with the head of `p` if it is an application.
`none` where a leaf is not known to be one. -/
def patDegree (G : SymbolGroup Sig.toGTermSignature) (atom : Sig.GTermPattern → Bool)
    (k : Option Sig.FunSym) : Sig.GTermPattern → Option Int
  | .func f [a, b] =>
      if f = G.op then do return (← patDegree G atom k a) + (← patDegree G atom k b)
      else leaf (.func f [a, b])
  | .func f [a] => if G.inv = some f then (patDegree G atom k a).map (- ·) else leaf (.func f [a])
  | .func f [] => if f = G.unit then some 0 else leaf (.func f [])
  | p => leaf p
where
  leaf (p : Sig.GTermPattern) : Option Int :=
    if !atom p then none else
    match k, p with
    | none, _ => some 1
    | some g, .func f _ => some (if f = g then 1 else 0)
    | some _, _ => some 0

/-- **An application the test takes for an atom of `G`**: of a symbol outside the group and not
keyed (`SymbolGroup.keyed`, which no degree counts), at which the carrier normalizes argument-wise,
or that the context says is irreducible (one of `rirrs`, the irreducible applications after the
context's definitions). -/
@[nospecialize] def groupApp (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature)
    (rirrs : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .func f args =>
      !(f == G.op || G.inv == some f || f == G.unit) && !G.keyed.contains f &&
        (T.argwise f || rirrs.contains (.func f args))
  | _ => false

/-- **A pattern the test takes for an atom of `G`**: a metavariable among `sorted`, which the
context sorts as a name, a name, or an application `groupApp` takes for one. -/
def groupAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (sorted : List TermMetaId)
    (rirrs : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .metaVar m => sorted.contains m
  | .fresh _ | .const _ => true
  | p => groupApp T G rirrs p

/-- **A ground application in normal form, of a symbol outside `G` and not keyed**: a pattern
without metavariables, so with one value under every valuation, which the normalizer fixes (the
test evaluates it).  Its normal form is itself, an application of its symbol, so it is an atom of the
group in every instance: `DH_neutral` under Diffie–Hellman, and `'g'^~a`. -/
def groundAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (p : Sig.GTermPattern) :
    Bool :=
  match p with
  | .func f _ =>
      !(f == G.op || G.inv == some f || f == G.unit) && !G.keyed.contains f && p.metas.isEmpty &&
        decide (T.normTerm (p.eval fun _ => .const "") = p.eval fun _ => .const "")
  | _ => false

/-- **An application the counting closers take for an atom of `G`**: one `groupApp` takes for
one, or a ground application in normal form (`groundAtom`). -/
def countApp (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature)
    (rirrs : List Sig.GTermPattern) (p : Sig.GTermPattern) : Bool :=
  groupApp T G rirrs p || groundAtom T G p

/-- **A pattern the counting closers take for an atom of `G`** (`groupConflict`,
`atomConflict`): one `groupAtom` takes for one, or a ground application in normal form
(`groundAtom`).  The product split reads `groupAtom` alone. -/
@[nospecialize]
def countAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (sorted : List TermMetaId)
    (rirrs : List Sig.GTermPattern) (p : Sig.GTermPattern) : Bool :=
  groupAtom T G sorted rirrs p || groundAtom T G p

end Tamalean.Engine.Refutation.Checker
