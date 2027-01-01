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

An atom here is a sorted metavariable, a name, an application of a symbol outside the group at
which the carrier normalizes argument-wise or that the context says is irreducible, or a ground
application in normal form of a symbol outside the group (`groundAtom`): `DH_neutral`, whose
normal form is itself, is an atom of the exponents, so `?x·?x = DH_neutral` counts it once on the
right and `?x` twice on the left, and `~a·$b = DH_neutral` has atoms of different kinds.

The search judges a leaf closed by the test (`groupConflict`), and the kernel evaluates it as the
reflected closer `NamedCloser.groupConflict`, sound by the carrier's degree law
(`groupConflict_sound`, `GroupConflictSound.lean`).  The atom conflict (`atomConflict`) counts the
atoms one at a time, and reads an occurs check through the group: a metavariable strictly inside
an atom, below argument-wise heads, irreducible applications and the group's inverse, counts that
atom `0` times, so `?0·?1 = <?0, ?1>` and `inv(?0) = h(?0)` have no solution.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **An equation or a sort condition no instance of a group term meets**, after the context's
definitions, in a group the carrier records: two sides of different degrees, or a term sorted as
a name whose degree is not a name's (`1` of all atoms, `0` at every head), of all atoms or of
those with the head of an atom of the two.  An atom here is a sorted metavariable, a name, an
application of a symbol the carrier normalizes argument-wise, or one the context says
irreducible, of a symbol outside the group (`groupAtom`), or a ground application in normal form
of such a symbol (`groundAtom`; `countAtom`). -/
def groupConflict (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Bool :=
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
    let atom := countAtom T G sorted rirrs
    let differ := fun (a b : Int) => (a - b) % G.modulus != 0
    let kinds := fun (ps : List Sig.GTermPattern) => none :: (ps.flatMap G.atomsP).filterMap
      fun a => match a with
        | .func f _ => if countApp T G rirrs a then some (some f) else none
        | _ => none
    (eqs.any fun (l, r) => (kinds [l, r]).eraseDups.any fun k =>
        match patDegree G atom k l, patDegree G atom k r with
        | some a, some b => differ a b
        | _, _ => false)
      || conds.any fun p => (kinds [p]).eraseDups.any fun k =>
        match patDegree G atom k p with
        | some a => differ a (if k.isNone then 1 else 0)
        | none => false

/-! ## Atoms one by one -/

/-- **A sum over the atoms of a pattern in the group `G`** (`SymbolGroup.atomsP`): `w` at each,
with its sign. -/
def patSum (G : SymbolGroup Sig.toGTermSignature) (w : Sig.GTermPattern → Int) :
    Sig.GTermPattern → Int
  | .func f [a, b] => if f = G.op then patSum G w a + patSum G w b else w (.func f [a, b])
  | .func f [a] => if G.inv = some f then - patSum G w a else w (.func f [a])
  | .func f [] => if f = G.unit then 0 else w (.func f [])
  | p => w p

/-- **The coefficient of `u` in a pattern in the group `G`**: the occurrences of `u` among the
pattern's atoms, with their signs. -/
abbrev patCoeff (G : SymbolGroup Sig.toGTermSignature) (u p : Sig.GTermPattern) : Int :=
  patSum G (fun q => if q = u then 1 else 0) p

/-- The greatest common divisor of a list of integers (`0` for none). -/
def gcdList : List Int → Nat
  | [] => 0
  | a :: as => Int.gcd a (gcdList as)

/-- A sort condition with its pattern read through `res` (the context's definitions). -/
def resCond (res : Sig.GTermPattern → Sig.GTermPattern) :
    GTermCondition Sig.toGTermSignature → GTermCondition Sig.toGTermSignature
  | .isFresh p => .isFresh (res p)
  | .isConst p => .isConst (res p)

/-- **The sort of a pattern's normal forms**, by the sort conditions `sorts` (the context's,
after its definitions): `some true` a fresh name, `some false` a public one; a name has its
own. -/
@[nospecialize] def knownSort (sorts : List (GTermCondition Sig.toGTermSignature)) :
    Sig.GTermPattern → Option Bool
  | .fresh _ => some true
  | .const _ => some false
  | p => if sorts.contains (.isFresh p) then some true
      else if sorts.contains (.isConst p) then some false else none

/-- **Two patterns whose instances the context tells apart at their roots**: a negated equation
of the two (`neqs`, the context's after its definitions), the theory's clash test, what is known
of the heads of their normal forms (`knownHead`: an application and a name, or applications of two
symbols), or their sorts (`knownSort`: a fresh name and a public one). -/
@[nospecialize] def rootApart (T : GTheory Sig) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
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

mutual

/-- **Two patterns whose instances the context tells apart**: at their roots (`rootApart`), or
applications of one symbol at which the carrier normalizes argument-wise with two arguments at one
position apart: `h(<~a, ~b>)` and `h(<?x, ~b>)` where `?x ≠ ~a`. -/
def atomsApart (T : GTheory Sig) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (irrs : List (Sig.FunSym × Sig.GTermPattern)) (sorted : List Sig.GTermPattern)
    (sorts : List (GTermCondition Sig.toGTermSignature)) :
    Sig.GTermPattern → Sig.GTermPattern → Bool
  | .func f as, .func g bs => rootApart T neqs irrs sorted sorts (.func f as) (.func g bs) ||
      (decide (f = g) && T.argwise f && argsApart T neqs irrs sorted sorts as bs)
  | a, b => rootApart T neqs irrs sorted sorts a b

/-- Two lists of arguments with two at one position apart (`atomsApart`). -/
def argsApart (T : GTheory Sig) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (irrs : List (Sig.FunSym × Sig.GTermPattern)) (sorted : List Sig.GTermPattern)
    (sorts : List (GTermCondition Sig.toGTermSignature)) :
    List Sig.GTermPattern → List Sig.GTermPattern → Bool
  | a :: as, b :: bs => atomsApart T neqs irrs sorted sorts a b ||
      argsApart T neqs irrs sorted sorts as bs
  | _, _ => false

end

/-- Whether a sort condition says fresh (`true`) or public (`false`). -/
def condFresh : GTermCondition Sig.toGTermSignature → Bool
  | .isFresh _ => true
  | .isConst _ => false

/-- **A pattern whose normal forms are no name of the sort `fresh`** (fresh where `true`): by
their heads, applications (`knownHead`), or by their sort, the other one (`knownSort`). -/
def apartFromName (T : GTheory Sig) (irrs : List (Sig.FunSym × Sig.GTermPattern))
    (sorted : List Sig.GTermPattern) (sorts : List (GTermCondition Sig.toGTermSignature))
    (fresh : Bool) (u : Sig.GTermPattern) : Bool :=
  (match knownHead T irrs sorted u with
    | some (some _) => true
    | _ => false)
    || match knownSort sorts u with
      | some x => x != fresh
      | none => false

/-! ## A metavariable inside an atom -/

/-- **An atom whose normal forms are names**: a name, or a metavariable `countAtom` takes for an
atom (`named`). -/
def nameAtom (T : GTheory Sig) (G : SymbolGroup Sig.toGTermSignature) (sorted : List TermMetaId)
    (rirrs : List Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .func _ _ => false
  | p => countAtom T G sorted rirrs p

mutual

/-- **`?x` occurs in the pattern on a path the counts of `G` see through**: at its root, below
the inverse of `G`, below an application of a symbol outside `G` at which the carrier normalizes
argument-wise (`argwise`) or that the context says is irreducible (`irrs`, after its
definitions), or below the group's operation where every atom of the other operand is a name
(`named`, `nameAtom`), which counts no application.  Not below the operation otherwise: the
factors of a product may cancel. -/
def occursThrough (G : SymbolGroup Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (irrs : List Sig.GTermPattern) (named : Sig.GTermPattern → Bool) (x : TermMetaId) :
    Sig.GTermPattern → Bool
  | .metaVar y => y == x
  | .fresh _ | .const _ => false
  | .func f args =>
      (((G.inv == some f && args.length == 1)
        || (!(f == G.op || G.inv == some f || f == G.unit) && !G.keyed.contains f
          && (argwise f || irrs.contains (.func f args))))
      && occursThroughList G argwise irrs named x args)
      || (f == G.op && occursThroughOp G argwise irrs named x args)

/-- `occursThrough` in one of the patterns. -/
def occursThroughList (G : SymbolGroup Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (irrs : List Sig.GTermPattern) (named : Sig.GTermPattern → Bool) (x : TermMetaId) :
    List Sig.GTermPattern → Bool
  | [] => false
  | p :: ps => occursThrough G argwise irrs named x p || occursThroughList G argwise irrs named x ps

/-- `occursThrough` in one of two operands, every atom of the other a name (`named`). -/
def occursThroughOp (G : SymbolGroup Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (irrs : List Sig.GTermPattern) (named : Sig.GTermPattern → Bool) (x : TermMetaId) :
    List Sig.GTermPattern → Bool
  | [a, b] => (occursThrough G argwise irrs named x a && (G.atomsP b).all named)
      || (occursThrough G argwise irrs named x b && (G.atomsP a).all named)
  | _ => false

end

/-- **The metavariable `q` is strictly inside the atom `u`**, on a path the counts of `G` see
through: `u` is an application at which the carrier normalizes argument-wise or that the context
says is irreducible (`irrs`, after its definitions), and `q` occurs in one of its arguments
(`occursThrough`).  The normal form of `u`'s value is then larger than every atom that `q`'s
normal form counts, so `q` counts `u`'s normal form `0` times. -/
def insideAtom (G : SymbolGroup Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (irrs : List Sig.GTermPattern) (named : Sig.GTermPattern → Bool) (u q : Sig.GTermPattern) :
    Bool :=
  match u, q with
  | .func f args, .metaVar x =>
      (argwise f || irrs.contains (.func f args)) && occursThroughList G argwise irrs named x args
  | _, _ => false

/-- **An equation whose sides count an atom differently**, after the context's definitions, in a
group the carrier records.  The coefficient of an atom's normal form in a side's normal form is
the sum of its coefficients in the side's atoms (the coefficient law, which the degree law
gives).  For an atom `u` of the sides that `countAtom` takes for one, that coefficient is `1` in
`u`, `0` in an atom apart from `u` (`atomsApart`) that `countAtom` takes for one, `0` in a
metavariable strictly inside `u` on a path the counts see through (`insideAtom`: the occurs check
modulo the group), and unknown in any other, an unsorted metavariable say.  So the equation asks
that the difference `d u` of the counts of `u` on its two sides be a sum of the differences `d q`
of the others, each times an integer, modulo the group's modulus: where the greatest common
divisor of those and the modulus does not divide `d u`, no instance meets it.

`h(?0) = h(?3)·~1·~2⁻¹` where `h(?0) ≠ h(?3)` and `~1 ≠ ~2` counts `h(?0)` once on the left and
not at all on the right, and so does `<a, b> ⊕ ~c = <x, y> ⊕ ~c` where `<a, b> ≠ <x, y>`; the
degrees, which count atoms by head (`groupConflict`), do not separate them.  `?x·?x = ~a` counts
`~a` once on the right, and `?x` twice on the left: `2` does not divide `1`; so does
`?x·?x = DH_neutral`.  `?0·?1 = <?0, ?1>` counts the pair once on the right, and `?0` and `?1`,
which are inside it, count it `0` times: `0` does not divide `1`.  So do `inv(?0) = h(?0)`, and
`exp('g', ?0) = inv(?0)` where the exponentiation is irreducible.  A metavariable inside the atom
below a product is one where the other factors are names (`nameAtom`), which count no
application: `?0 ⊕ ~1 ⊕ h(~2 ⊕ ?0)` sorted fresh.  Where they may cancel, it is not:
`exp(b, x·y·y) = x·y`, with the exponentiation irreducible, is left.

So too a term a sort condition says is a name, after the definitions (where `~a := ?x·?x` is
one): the name's coefficient in itself is `1`, a sum of the counts of the term's atoms, each times
an integer, so their greatest common divisor and the modulus divide `1`.  And an atom `u` of
such a term that is no name of the condition's sort (`apartFromName`) has coefficient `0` in the
name, so the count of `u` is refuted as in an equation of the term with the name:
`~a ⊕ ~b ⊕ $c` sorted public where `~a ≠ ~b`, whose atom `~a` nothing else may count. -/
@[nospecialize]
def atomConflict (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : Bool :=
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
    (eqs.any fun (l, r) =>
      let us := (G.atomsP l ++ G.atomsP r).eraseDups
      let d := fun v => patCoeff G v l - patCoeff G v r
      us.any fun u => countAtom T G sorted rirrs u &&
        let free := us.filter fun q => !(decide (q = u) || (countAtom T G sorted rirrs q
          && atomsApart T neqs irrs sortedPats sorts q u) || insideAtom G T.argwise rirrs (nameAtom T G sorted rirrs) u q)
        d u % (Int.gcd G.modulus (gcdList (free.map d)) : Int) != 0)
    || (sortedPats.any (fun p =>
      (1 : Int) % (Int.gcd G.modulus
        (gcdList ((G.atomsP p).eraseDups.map fun v => patCoeff G v p)) : Int) != 0)
    || sorts.any fun c =>
      let p := condPattern c
      let us := (G.atomsP p).eraseDups
      us.any fun u => countAtom T G sorted rirrs u &&
        apartFromName T irrs sortedPats sorts (condFresh c) u &&
        let free := us.filter fun q => !(decide (q = u) || (countAtom T G sorted rirrs q
          && atomsApart T neqs irrs sortedPats sorts q u) || insideAtom G T.argwise rirrs (nameAtom T G sorted rirrs) u q)
        patCoeff G u p % (Int.gcd G.modulus (gcdList (free.map (patCoeff G · p))) : Int) != 0)

end Tamalean.Engine.Refutation.Checker
