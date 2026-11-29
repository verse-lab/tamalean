module

public import Tamalean.Engine.Proof.Constraints.SortedClash

/-!
# The degree of a group term, read off its pattern

A carrier that records a group (`GTheory.groups`) records that its normalizer brings a product, an
inverse or the unit to a term of the same degree (`SymbolGroup.DegreeLaw`): its atoms of a kind
counted with their signs, modulo `2` where every element is its own inverse.  Where every leaf of a
pattern below the group's symbols is known to be an atom in every instance, a name, a metavariable
the context sorts as one, or an application that keeps its symbol, the degree of the pattern's
normal forms is one number, read off the pattern (`patDegree`).

Two tests read it.  The closer on group terms (`groupConflict`, `GroupConflict.lean`) compares the
degrees of two sides of an equation.  The test that a group term is never the group's unit
(`unitApart`) compares a term's degree with the unit's, `0`: `~a·~b`, of degree `2`, is never
`one`, whatever the two names are, so the split on the variants of `'g'^(~a·~b)` has no case for
an exponent `one` (`variantPruned`).  The proofs are in `GroupDegreeSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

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

/-- **An application the test takes for an atom of `G`**: of a symbol outside the group, at which
the carrier normalizes argument-wise, or that the context says is irreducible (one of `rirrs`, the
irreducible applications after the context's definitions). -/
def groupApp (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature)
    (rirrs : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .func f args =>
      !(f == G.op || G.inv == some f || f == G.unit) &&
        (T.argwise f || rirrs.contains (.func f args))
  | _ => false

/-- **A pattern the test takes for an atom of `G`**: a metavariable among `sorted`, which the
context sorts as a name, a name, or an application `groupApp` takes for one. -/
def groupAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (sorted : List TermMetaId)
    (rirrs : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .metaVar m => sorted.contains m
  | .fresh _ | .const _ => true
  | p => groupApp T G rirrs p

/-- **The normal forms of `a` are never the unit `p` of a group, by its degree**: `p` is the unit
of a group the carrier records (`GTheory.groups`), and the degree of all atoms of `a`, read off
the pattern where its leaves below the group's symbols are names, metavariables among `atoms`,
which the context pins to names, or applications of a symbol outside the group at which the
carrier normalizes argument-wise (`patDegree`, `groupAtom`), is a number the group's modulus does
not divide.  The unit has degree `0`, and the carrier's degree law gives every normal form of `a`
the degree read off it.  `~a·~b`, of degree `2`, is never `one`; `~a·~b⁻¹`, of degree `0`, may
be, and so may `~a·?x` with `?x` a metavariable that may be anything. -/
def unitApart (T : GTheory Sig) (atoms : List TermMetaId) (a p : Sig.GTermPattern) : Bool :=
  T.groups.any fun G => decide (p = .func G.unit []) &&
    match patDegree G (groupAtom T G atoms []) none a with
    | some d => !decide (d % G.modulus = 0)
    | none => false

end Tamalean.Core.Refutation.Checker
