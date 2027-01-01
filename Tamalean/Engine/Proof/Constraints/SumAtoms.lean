module

public import Tamalean.Engine.Proof.Constraints.SortedClash

/-!
# A name a sum keeps

At a sum that never cancels (`GTheory.sums`, `SumLevel`), a name among a part's atoms stays among
the sum's, and inside an atom of the kept symbol its atoms merge into, a name among the value's
atoms stays too.  So an equation one side of which keeps a name is refuted where the other side's
normal form reads none.  In the monoid tally, `hadd(?c, henc(~v, pk(~s)))` keeps `~v` in a
plaintext, and `henc(pzero, pk(~s))` has no name there: `pzero` is the unit.

What one side keeps is read off its pattern (`keptNames`): names, metavariables sorted as names,
the parts of a sum, and the value inside an application of the kept symbol.  What the other side
reads is known where it is closed, or an application, kept at its arity, of another symbol
(`noNames`).  The search judges a leaf closed by the test, and the kernel evaluates it as the
reflected closer `NamedCloser.sumAtom`, sound by the carrier's law of its sums
(`sumAtomClash_sound`).

It reads what one side must keep, not what the other may: where the other side is a sum, or has
an unknown value where the chain reads, it says nothing, and the equation is left to the moves.  So
it settles an equation only while the rest of the sum is unknown, as where the search's bound on a
sum's splits stops (`Search.splitBounded`).  The completeness statements assume that no case of a
table keeps an application (`Variant.mayKeep`), so none reads the closer.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

mutual

/-- **The parts of `p` that are names the chain `c` reads in `p`'s normal form**: a name, a
metavariable among `atoms` (sorted as a name); in a sum at the first level, those of either part;
in an application of the level's kept symbol that the carrier keeps at its arity, those the rest
of the chain keeps in the value. -/
def keptNames (T : GTheory Sig) (atoms : List TermMetaId) :
    List (SumLevel Sig.toGTermSignature) → Sig.GTermPattern → List Sig.GTermPattern
  | [], _ => []
  | _ :: _, .fresh n => [.fresh n]
  | _ :: _, .const s => [.const s]
  | _ :: _, .metaVar m => if atoms.contains m then [.metaVar m] else []
  | L :: Ls, .func f args =>
      if decide (f = L.sum) && args.length == 2 then keptNamesAll T atoms (L :: Ls) args
      else match L.inner with
        | some (g, i) =>
            if decide (f = g) && !decide (f = L.unit) && T.splitsArgs f args.length then
              keptNamesAt T atoms Ls i args
            else []
        | none => []
  termination_by structural _ p => p

/-- `keptNames` of each pattern. -/
def keptNamesAll (T : GTheory Sig) (atoms : List TermMetaId)
    (c : List (SumLevel Sig.toGTermSignature)) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | a :: as => keptNames T atoms c a ++ keptNamesAll T atoms c as
  termination_by structural ps => ps

/-- `keptNames` of the `i`-th pattern. -/
def keptNamesAt (T : GTheory Sig) (atoms : List TermMetaId)
    (c : List (SumLevel Sig.toGTermSignature)) : Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | _, [] => []
  | 0, a :: _ => keptNames T atoms c a
  | i + 1, _ :: as => keptNamesAt T atoms c i as
  termination_by structural _ ps => ps

end

mutual

/-- **The chain `c` reads no name in the normal form of `q`**: `q` is closed and the chain reads
none in its normal form; or it is an application, kept at its arity, of a symbol other than the
first level's sum and unit, so one atom there, and at the level's kept symbol the rest of the
chain reads no name in the value. -/
def noNames (T : GTheory Sig) :
    List (SumLevel Sig.toGTermSignature) → Sig.GTermPattern → Bool
  | [], _ => true
  | L :: Ls, q =>
      if q.metas.isEmpty then
        (SumLevel.kept (L :: Ls) (T.normTerm (q.eval fun _ => .const ""))).all
          (!SumLevel.isName ·)
      else match q with
        | .func g args =>
            !decide (g = L.sum) && !decide (g = L.unit) && T.splitsArgs g args.length &&
              match L.inner with
              | some (g', i) => if decide (g = g') then noNamesAt T Ls i args else true
              | none => true
        | _ => false
  termination_by structural _ q => q

/-- `noNames` of the `i`-th pattern; `true` past the last. -/
def noNamesAt (T : GTheory Sig) (c : List (SumLevel Sig.toGTermSignature)) :
    Nat → List Sig.GTermPattern → Bool
  | _, [] => true
  | 0, a :: _ => noNames T c a
  | i + 1, _ :: as => noNamesAt T c i as
  termination_by structural _ ps => ps

end

/-- **An equation one side of which keeps a name the other does not read**, after the context's
definitions, at a sum the carrier records (`GTheory.sums`): for one of its chains, one side keeps
a name (`keptNames`), and the chain reads no name in the other side's normal form (`noNames`). -/
def sumAtomClash (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) :
    Bool :=
  let T := registry.theory
  if T.sums.isEmpty then false else
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let atoms := closeUnderDefs defs n (atomMetas ctx)
  (ctxEqPairs T ctx).any fun e =>
    let l := res e.1
    let r := res e.2
    T.sums.any fun c =>
      (!(keptNames T atoms c l).isEmpty && noNames T c r) ||
        (!(keptNames T atoms c r).isEmpty && noNames T c l)

end Tamalean.Engine.Refutation.Checker
