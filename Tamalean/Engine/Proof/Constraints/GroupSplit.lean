module

public import Tamalean.Engine.Proof.Constraints.GroupConflict

/-!
# The atoms the product split reads off a pattern

The product split (`GroupSplit.criterion`) asks that the `KU` of each atom of a product or an
inverse be logged before the product's.  Tamarin reads the factors off the term, which is in
normal form in every instance of its constraint system (N1).  Here a pattern stands for the
normal forms of its instances, so an atom written in it may cancel: `~a * ~b * inv(~c)` is `~b`
where `~c` is `~a`.  The checker reads off a pattern only the atoms that survive in every instance
that realizes the context (`splitPatternAtoms`), as the atom conflict reads coefficients
(`atomConflict`, `GroupConflict.lean`):

* every written atom is one the test takes for an atom (`groupAtom`: a sorted metavariable, a
  name, an application of a symbol outside the group the carrier normalizes argument-wise or that
  the context says irreducible), so an instance's coefficient of an atom's normal form is the sum
  of the counts of the written atoms that normalize to it;
* an atom survives where its count is not `0` and every written atom counted with the opposite
  sign is apart from it (`atomsApart`: a negated equation, a clash, different heads or sorts): the
  sum then has its sign and is not `0`;
* the survivors are read only where the instance is a product or an inverse in every instance:
  where they weigh two or more, or one of them is counted negatively; a single atom counted once
  may be all that is left, as `~b` above.

`~x * ~y` gives `~x` and `~y` (no atom is counted negatively), and so does `~x * ~y * inv(~z)`
where `~z` is apart from both, with `~z` too.  The soundness is `splitPatternAtoms_sound`
(`GroupSplitSound.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The pattern is headed by the group `G`**: an application of its operation to two arguments,
or of its inverse to one. -/
def groupHeadedP (G : SymbolGroup Sig.toGTermSignature) : Sig.GTermPattern → Bool
  | .func f [_, _] => decide (f = G.op)
  | .func f [_] => decide (G.inv = some f)
  | _ => false

/-- **The atoms of `t` that survive in every instance** that realizes `ctx`, in the group `G`,
read as `t` is written (the search hands it the term after the context's definitions), with what
the context says of them after its definitions: none unless every written atom is an atom
(`groupAtom`); an atom whose count is not `0` and from which every atom counted with the opposite
sign is apart (`atomsApart`); and those only where they weigh two or more, or one is counted
negatively, so that every instance is a product or an inverse. -/
def splitPatternAtoms (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (G : SymbolGroup Sig.toGTermSignature)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) : List Sig.GTermPattern :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let sorted := closeUnderDefs defs n (atomMetas ctx)
  let rirrs := (irreducibleApps ctx).map res
  let irrs := irreducibleHeads res ctx
  let sortedPats := (sortConds ctx).map fun c => res (condPattern c)
  let sorts := (sortConds ctx).map (resCond res)
  let neqs := (negEqs ctx).map fun (a, b) => (res a, res b)
  let rt := t
  let us := (G.atomsP rt).eraseDups
  if !us.all (groupAtom T G sorted rirrs) then [] else
  let c := fun v => patCoeff G v rt
  let surv := us.filter fun u => decide (c u ≠ 0) && us.all fun q =>
    decide (q = u) || decide (0 ≤ c q * c u) || atomsApart T neqs irrs sortedPats sorts q u
  if decide (2 ≤ (surv.map fun u => (c u).natAbs).sum) || surv.any (fun u => decide (c u < 0))
  then surv else []

/-- **Every atom written in `t` is an atom in every instance** that realizes `ctx`, in the group
`G` (`groupAtom`, with what the context says after its definitions): then every atom of an
instance's normal form is the normal form of a written atom (`patternAtoms_cover`). -/
def patternAtomsOk (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (G : SymbolGroup Sig.toGTermSignature)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) : Bool :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let sorted := closeUnderDefs defs n (atomMetas ctx)
  let rirrs := (irreducibleApps ctx).map res
  (G.atomsP t).eraseDups.all (groupAtom T G sorted rirrs)

end Tamalean.Engine.Refutation.Checker
