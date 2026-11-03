module

public import Tamalean.Engine.Proof.Constraints.Irreducible

/-!
# A group term against atoms, by degrees

A carrier that records a group (`GTheory.groups`) records that its normalizer brings a product, an
inverse or the unit to a term of the same degree (`SymbolGroup.DegreeLaw`): its atoms of a kind
counted with their signs, modulo `2` where every element is its own inverse.  Identifying atoms of
one kind changes no degree, so where every atom of a group term is known to be one of the kind or
one not of it in every instance, its degree is one number, which a term of another degree never
equals.  Of all atoms, `(~a·~b)·(~c·~d)⁻¹`, of degree `0`, is no fresh name, no hash and no
exponentiation, which are atoms, and `~x ⊕ h(m)` is no fresh name; of the hashes, `~a·~b·~c⁻¹`
has degree `0`, so it is no hash.  A group term with an atom that may be anything, an unsorted
metavariable say, is left to the moves: `?x·~a = h(m)` has a solution.

The search judges a leaf closed by the test (`groupConflict`), and the kernel evaluates it as the
reflected closer `NamedCloser.groupConflict`, sound by the carrier's degree law
(`groupConflict_sound`, `GroupConflictSound.lean`).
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

/-- **An equation or a sort condition no instance of a group term meets**, after the context's
definitions, in a group the carrier records: two sides of different degrees, or a term sorted as
a name whose degree is not a name's (`1` of all atoms, `0` at every head), of all atoms or of
those with the head of an atom of the two.  An atom here is a sorted metavariable, a name, an
application of a symbol the carrier normalizes argument-wise, or one the context says
irreducible, of a symbol outside the group (`groupAtom`). -/
def groupConflict (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let T := registry.theory
  if T.groups.isEmpty then false else
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let sorted := closeUnderDefs defs n (atomMetas ctx)
  let rirrs := (irreducibleApps ctx).map res
  let eqs := (ctxEqPairs T ctx).map fun (l, r) => (res l, res r)
  let conds := (sortConds ctx).map (res ∘ condPattern)
  T.groups.any fun G =>
    let atom := groupAtom T G sorted rirrs
    let differ := fun (a b : Int) => (a - b) % G.modulus != 0
    let kinds := fun (ps : List Sig.GTermPattern) => none :: (ps.flatMap G.atomsP).filterMap
      fun a => match a with
        | .func f _ => if groupApp T G rirrs a then some (some f) else none
        | _ => none
    (eqs.any fun (l, r) => (kinds [l, r]).eraseDups.any fun k =>
        match patDegree G atom k l, patDegree G atom k r with
        | some a, some b => differ a b
        | _, _ => false)
      || conds.any fun p => (kinds [p]).eraseDups.any fun k =>
        match patDegree G atom k p with
        | some a => differ a (if k.isNone then 1 else 0)
        | none => false

/-! ## Atoms that are pairwise apart -/

/-- **The coefficient of the atom `u` in a pattern in the group `G`**: the occurrences of `u` among
the pattern's atoms (`SymbolGroup.atomsP`), with their signs. -/
def patCoeff (G : SymbolGroup Sig.toGTermSignature) (u : Sig.GTermPattern) :
    Sig.GTermPattern → Int
  | .func f [a, b] => if f = G.op then patCoeff G u a + patCoeff G u b else leaf (.func f [a, b])
  | .func f [a] => if G.inv = some f then - patCoeff G u a else leaf (.func f [a])
  | .func f [] => if f = G.unit then 0 else leaf (.func f [])
  | p => leaf p
where
  leaf (p : Sig.GTermPattern) : Int := if p = u then 1 else 0

/-- A sort condition with its pattern read through `res` (the context's definitions). -/
def resCond (res : Sig.GTermPattern → Sig.GTermPattern) :
    GTermCondition Sig.toGTermSignature → GTermCondition Sig.toGTermSignature
  | .isFresh p => .isFresh (res p)
  | .isConst p => .isConst (res p)

/-- **The sort of a pattern's normal forms**, by the sort conditions `sorts` (the context's,
after its definitions): `some true` a fresh name, `some false` a public one; a name has its
own. -/
def knownSort (sorts : List (GTermCondition Sig.toGTermSignature)) :
    Sig.GTermPattern → Option Bool
  | .fresh _ => some true
  | .const _ => some false
  | p => if sorts.contains (.isFresh p) then some true
      else if sorts.contains (.isConst p) then some false else none

/-- **Two patterns whose instances the context tells apart**: a negated equation of the two
(`neqs`, the context's after its definitions), the theory's clash test, what is known of the
heads of their normal forms (`knownHead`: an application and a name, or applications of two
symbols), or their sorts (`knownSort`: a fresh name and a public one). -/
def atomsApart (T : GTheory Sig) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (irrs : List (Sig.FunSym × Sig.GTermPattern)) (sorted : List Sig.GTermPattern)
    (sorts : List (GTermCondition Sig.toGTermSignature)) (a b : Sig.GTermPattern) : Bool :=
  neqs.any (fun e =>
      (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a)))
    || T.clashTerm a b
    || (match knownHead T irrs sorted a, knownHead T irrs sorted b with
      | some ha, some hb => !decide (ha = hb)
      | _, _ => false)
    || match knownSort sorts a, knownSort sorts b with
      | some x, some y => x != y
      | _, _ => false

/-- **An equation whose sides count an atom differently**, after the context's definitions, in a
group the carrier records: every atom of the two sides is one `groupAtom` takes for one, every two
of them are apart (`atomsApart`), and one has different coefficients on the two sides (modulo the
group's modulus).  The coefficients of atoms that are pairwise apart are independent (the
coefficient law, which the degree law gives), so no instance meets the equation:
`h(?0) = h(?3)·~1·~2⁻¹` where `h(?0) ≠ h(?3)` and `~1 ≠ ~2` counts `h(?0)` once on the left and
not at all on the right, and so does `<a, b> ⊕ ~c = <x, y> ⊕ ~c` where `<a, b> ≠ <x, y>`.  The
degrees, which count atoms by head (`groupConflict`), do not separate them. -/
def atomConflict (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let T := registry.theory
  if T.groups.isEmpty then false else
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  let res := resolveN defs n
  let sorted := closeUnderDefs defs n (atomMetas ctx)
  let rirrs := (irreducibleApps ctx).map res
  let irrs := irreducibleHeads res ctx
  let sortedPats := (sortConds ctx).map fun c => res (condPattern c)
  let sorts := (sortConds ctx).map (resCond res)
  let neqs := (negEqs ctx).map fun (a, b) => (res a, res b)
  let eqs := (ctxEqPairs T ctx).map fun (l, r) => (res l, res r)
  T.groups.any fun G =>
    eqs.any fun (l, r) =>
      let us := (G.atomsP l ++ G.atomsP r).eraseDups
      us.all (groupAtom T G sorted rirrs)
        && us.all (fun a => us.all fun b =>
          decide (a = b) || atomsApart T neqs irrs sortedPats sorts a b)
        && us.any fun u => (patCoeff G u l - patCoeff G u r) % G.modulus != 0

end Tamalean.Core.Refutation.Checker
