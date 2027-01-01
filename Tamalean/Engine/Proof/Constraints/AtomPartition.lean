module

public import Tamalean.Engine.Proof.Constraints.AtomDistinct

/-!
# Splitting an equation over nonces on the ways to identify them

An equation between terms over fresh names, such as `(g^y₁)^x₁ = (g^y₂)^x₂`, holds exactly for
certain identifications of the names: here `x₁ = x₂ ∧ y₁ = y₂` or `x₁ = y₂ ∧ y₁ = x₂` (or all
four equal).  Tamarin finds them as the unifiers modulo the theory.  Tamalean enumerates the
identifications, keeps those under which the two sides are equal modulo the theory (`openEq`),
and branches on them (`Reduction.splitAtoms`).  An identification that is not kept cannot be
the one the valuation induces: with distinct names in distinct classes the open comparison is
exact (`openEq_of_freshInjective`).  If none is kept, the equation is contradictory and the
node closes.

The names an equation mentions are atoms too: a metavariable may denote one of them, and over
public names the comparison is exact where the carrier is generic (`GTheory.generic`, "Names as
atoms" below).

An identification is an **assignment**: each metavariable, in order, is mapped to itself (it
opens a class) or to an earlier representative.  The assignments are exactly the partitions,
each written once with its first element as representative.  The one combinatorial fact needed
is that the assignment a valuation induces — each metavariable to the first earlier one with
the same value — is among the enumerated ones (`assignments_complete`).

The proofs about these definitions are in `AtomPartitionSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Assignments -/

section Assignments

variable {α β : Type} [DecidableEq α]

/-- The representatives of an assignment: the elements assigned to themselves. -/
def repsOf (A : List (α × α)) : List α :=
  A.filterMap fun p => if p.1 = p.2 then some p.1 else none

/-- Extend `A` by every assignment of the remaining elements, each to itself or to a current
representative. -/
def assignAux : List (α × α) → List α → List (List (α × α))
  | A, [] => [A]
  | A, m :: rest => (m :: repsOf A).flatMap fun r => assignAux (A ++ [(m, r)]) rest

/-- All identifications of the elements of a list. -/
def assignments (ms : List α) : List (List (α × α)) := assignAux [] ms

end Assignments

/-! ## Representatives -/

/-- The representative an assignment gives a metavariable (itself when unassigned). -/
def repOf (A : List (TermMetaId × TermMetaId)) (m : TermMetaId) : TermMetaId :=
  match A.find? (fun p => decide (p.1 = m)) with
  | some p => p.2
  | none => m

/-- The substitution sending every metavariable to its representative. -/
def assignSubst (A : List (TermMetaId × TermMetaId)) : TermMetaId → Sig.GTermPattern :=
  fun m => .metaVar (repOf A m)

/-- Insert by index. -/
def insertByVal (m : TermMetaId) : List TermMetaId → List TermMetaId
  | [] => [m]
  | x :: xs => if m.val ≤ x.val then m :: x :: xs else x :: insertByVal m xs

/-- Sort by index (so that each class's representative is its oldest metavariable, the one
the context's definitions resolve the class to). -/
def sortByVal : List TermMetaId → List TermMetaId
  | [] => []
  | x :: xs => insertByVal x (sortByVal xs)

/-! ## The identifications an equation admits -/

/-- An assignment fits `l = r` if the two sides are equal under it (modulo the theory) and it
identifies no two metavariables the context knows to be distinct.  What the proofs read; the
checker tests the pairs the equation splits into (`assignmentFitsPairs`), which is the same test
(`assignmentFitsPairs_eq`). -/
def assignmentFits (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (ms : List TermMetaId)
    (l r : Sig.GTermPattern) (A : List (TermMetaId × TermMetaId)) : Bool :=
  (ms.all fun a => ms.all fun b =>
      !knownDistinct defs n neqs a b || decide (repOf A a ≠ repOf A b))
    && openEq T (l.subst (assignSubst A)) (r.subst (assignSubst A))

/-- The metavariables of an equation, oldest first. -/
def eqMetas (l r : Sig.GTermPattern) : List TermMetaId :=
  sortByVal (l.metas ++ r.metas).eraseDups

/-! ## The equation in parts

The two sides of an equation such as WireGuard's chain of keys, `kdf(kdf(…, g^(x·y)), …)`, are
applications of symbols at which the carrier normalizes argument-wise (`GTheory.argwise`) down to
a few terms of the theory.  Two such applications are one term modulo the theory exactly when their
heads are one symbol of one arity and their arguments are pairwise one term, under every
identification of the metavariables as well.  So the comparison of an identification's two sides is
the comparison of the pairs the equation splits into there (`argwisePairs`), the pairs that are one
pattern left out; and an identification whose first pair differs is rejected without the other
pairs being normalized.  A pair has few metavariables of its own, and whether it is one term
under an identification depends only on how that identification groups them: so each pair is
compared once for each grouping of its own metavariables (`pairFits`), and an identification of all
of them is looked up there.  It is the same test (`assignmentFitsPairs_eq`, `fittingAssignments_eq`):
the kernel normalized both whole sides for each of up to 203 identifications of six nonces. -/

mutual
/-- **The pairs `l = r` splits into at argument-wise heads**: where both sides are applications of
argument-wise symbols, the pairs of their arguments in turn when the symbols and arities are one,
and `none` (no identification makes them one term) when they differ; any other two sides as one
pair, but none where they are one pattern. -/
def argwisePairs (aw : Sig.FunSym → Bool) :
    Sig.GTermPattern → Sig.GTermPattern → Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .func f as, .func g bs =>
      if aw f && aw g then
        if f = g ∧ as.length = bs.length then argwisePairsList aw as bs else none
      else if (GTermPattern.func f as : Sig.GTermPattern) = .func g bs then some []
      else some [(.func f as, .func g bs)]
  | p, q => if p = q then some [] else some [(p, q)]

/-- `argwisePairs` of the arguments, position by position, the pairs in order. -/
def argwisePairsList (aw : Sig.FunSym → Bool) :
    List Sig.GTermPattern → List Sig.GTermPattern →
      Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | a :: as, b :: bs =>
      match argwisePairs aw a b, argwisePairsList aw as bs with
      | some x, some y => some (x ++ y)
      | _, _ => none
  | _, _ => some []
end

/-- **Two assignments identify the same metavariables of `ms`.** -/
def samePartition (A B : List (TermMetaId × TermMetaId)) (ms : List TermMetaId) : Bool :=
  ms.all fun a => ms.all fun b => decide (repOf B a = repOf B b) == decide (repOf A a = repOf A b)

/-- **A pair with the identifications of its own metavariables that make it one open term**: the
metavariables of the pair, and the assignments of them (`assignments`) under which its two sides
are one term modulo the theory.  An identification of more metavariables makes the pair one term
exactly when it identifies the pair's own as one of these does (`pairFits_spec`). -/
def pairFits (T : GTheory Sig) (pq : Sig.GTermPattern × Sig.GTermPattern) :
    List TermMetaId × List (List (TermMetaId × TermMetaId)) :=
  let mq := eqMetas pq.1 pq.2
  (mq, (assignments mq).filter fun B =>
    openEq T (pq.1.subst (assignSubst B)) (pq.2.subst (assignSubst B)))

/-- **The pairs of distinct metavariables of `ms` the context knows to be distinct**
(`knownDistinct`). -/
def knownDistinctPairs (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (ms : List TermMetaId) :
    List (TermMetaId × TermMetaId) :=
  ms.flatMap fun a => (ms.filter fun b => knownDistinct defs n neqs a b).map fun b => (a, b)

/-- **An assignment fits the parts of an equation**: it identifies none of the pairs the context
knows distinct (`kd`, `knownDistinctPairs`), and it identifies the metavariables of each pair of the
equation as one of the pair's fitting identifications does (`fits`, `pairFits`), the first pair it
does not stopping the test.  For the pairs of `l = r` (`argwisePairs`) it is `assignmentFits`
(`assignmentFitsPairs_eq`). -/
def assignmentFitsPairs (kd : List (TermMetaId × TermMetaId))
    (fits : List (List TermMetaId × List (List (TermMetaId × TermMetaId))))
    (A : List (TermMetaId × TermMetaId)) : Bool :=
  (kd.all fun ab => decide (repOf A ab.1 ≠ repOf A ab.2))
    && fits.all fun g => g.2.any fun B => samePartition A B g.1

/-! ## Names as atoms

An equation may mention names, and over public names as well as fresh ones: `g^~a = g^(~x·~a)`
with `g` a metavariable sorted public, or `h(~k, 'c') = h(x, y)`.  A metavariable can denote one of
the names the sides mention, of its sort.  So each such name is replaced by a metavariable of its
own (`nameTable`, `replaceNames`), above those of the equation, and the identifications are those
of all these metavariables that give each class one sort and at most one name (`admissible`).  The
cases put the names back (`nameOf`).  Over fresh names alone the open comparison is exact by the
open-comparison law, as before; with public names it is exact where the carrier is generic
(`GTheory.generic`, `openEq_of_generic`): renaming the values back into the encoding's atoms keeps
two terms apart only where the renaming is into names that the terms do not mention, which the
replacement of every name ensures. -/

mutual
/-- The names of a pattern, in order. -/
def patNames : Sig.GTermPattern → List Sig.GTermPattern
  | .metaVar _ => []
  | .fresh n => [.fresh n]
  | .const c => [.const c]
  | .func _ args => patNamesList args

/-- `patNames` of every pattern of the list. -/
def patNamesList : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => patNames p ++ patNamesList ps
end

/-- Each name of the list, once (its last occurrence), with a metavariable of its own, from `k` on. -/
def nameTableAux (k : Nat) : List Sig.GTermPattern → List (TermMetaId × Sig.GTermPattern)
  | [] => []
  | p :: ps => if p ∈ ps then nameTableAux k ps else (⟨k⟩, p) :: nameTableAux (k + 1) ps

/-- One above every metavariable of the list. -/
def namesBase : List TermMetaId → Nat
  | [] => 0
  | m :: ms => max (m.val + 1) (namesBase ms)

/-- Whether a name may be denoted by a metavariable of `l = r`: a fresh one, or a public one where
public names join (`pub`). -/
def joinable (pub : Bool) : Sig.GTermPattern → Bool
  | .fresh _ => true
  | .const _ => pub
  | _ => false

/-- The names of `l = r` a metavariable may denote (`joinable`), each once, with the metavariables
that stand for them, above those of the equation. -/
def nameTable (pub : Bool) (l r : Sig.GTermPattern) : List (TermMetaId × Sig.GTermPattern) :=
  nameTableAux (namesBase (l.metas ++ r.metas)) ((patNames l ++ patNames r).filter (joinable pub))

/-- The metavariable that stands for the name `p`, if any. -/
def nameVar (tbl : List (TermMetaId × Sig.GTermPattern)) (p : Sig.GTermPattern) :
    Option TermMetaId :=
  (tbl.find? fun e => decide (e.2 = p)).map (·.1)

/-- The name a metavariable stands for, or the metavariable. -/
def nameOf (tbl : List (TermMetaId × Sig.GTermPattern)) (m : TermMetaId) : Sig.GTermPattern :=
  match tbl.find? (fun e => decide (e.1 = m)) with
  | some e => e.2
  | none => .metaVar m

mutual
/-- Each name of the table replaced by its metavariable. -/
def replaceNames (tbl : List (TermMetaId × Sig.GTermPattern)) : Sig.GTermPattern → Sig.GTermPattern
  | .metaVar m => .metaVar m
  | .fresh n => ((nameVar tbl (.fresh n)).map .metaVar).getD (.fresh n)
  | .const c => ((nameVar tbl (.const c)).map .metaVar).getD (.const c)
  | .func f args => .func f (replaceNamesList tbl args)

/-- `replaceNames` of every pattern of the list. -/
def replaceNamesList (tbl : List (TermMetaId × Sig.GTermPattern)) :
    List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => replaceNames tbl p :: replaceNamesList tbl ps
end

/-- Whether a metavariable denotes a fresh name: the name it stands for is one, or it is sorted
fresh. -/
def atomFresh (tbl : List (TermMetaId × Sig.GTermPattern)) (fresh : List TermMetaId)
    (m : TermMetaId) : Bool :=
  match tbl.find? (fun e => decide (e.1 = m)) with
  | some e => match e.2 with
    | .fresh _ => true
    | _ => false
  | none => fresh.contains m

/-- An identification of the atoms `as` that gives each class one sort and at most one name. -/
def admissible (tbl : List (TermMetaId × Sig.GTermPattern)) (fresh : List TermMetaId)
    (as : List TermMetaId) (A : List (TermMetaId × TermMetaId)) : Bool :=
  as.all fun a => as.all fun b =>
    decide (repOf A a ≠ repOf A b) ||
      (atomFresh tbl fresh a == atomFresh tbl fresh b &&
        (decide (a = b) || !((tbl.any fun e => decide (e.1 = a)) &&
          tbl.any fun e => decide (e.1 = b))))

/-- Whether `l = r` is split over public names too: some metavariable of it is not sorted fresh. -/
def splitsPublic (fresh : List TermMetaId) (l r : Sig.GTermPattern) : Bool :=
  !(eqMetas l r).all (fresh.contains ·)

/-- The identifications of `l = r` that fit it, with the table of its names (`nameTable`), when
every metavariable of it denotes a fresh name or a public name (`fresh`, `pub`), and, where some
denotes a public name, the carrier is generic and the sides apply no destructor; `none` otherwise.
The names are replaced by their metavariables (`replaceNames`), and the identifications are those of
all of them that are admissible (`admissible`).  The equation is compared in the pairs it splits
into at argument-wise heads (`argwisePairs`), none fitting where two different such heads meet; each
pair once for every identification of its own metavariables (`pairFits`), and the pairs the context
knows distinct once (`knownDistinctPairs`): the identifications `assignmentFits` keeps
(`fittingAssignments_eq`). -/
def fittingAssignments (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (fresh pub : List TermMetaId)
    (l r : Sig.GTermPattern) :
    Option (List (TermMetaId × Sig.GTermPattern) × List (List (TermMetaId × TermMetaId))) :=
  let ms := eqMetas l r
  let sp := splitsPublic fresh l r
  if ms.all (fun m => fresh.contains m || pub.contains m)
      && (!sp || (l.constructorOnly && r.constructorOnly && T.generic)) then
    let tbl := nameTable sp l r
    let l' := replaceNames tbl l
    let r' := replaceNames tbl r
    some (tbl, match argwisePairs T.argwise l' r' with
      | some ps =>
          ((assignments (eqMetas l' r')).filter (admissible tbl fresh (eqMetas l' r'))).filter
            (assignmentFitsPairs (knownDistinctPairs defs n neqs ms) (ps.map (pairFits T)))
      | none => [])
  else none

/-! ## Distributing a union

An equation `u(x, y) = u(~a, ~b)` at a union `u` the carrier records (`GTheory.unions`), whose
side `u(~a, ~b)` has parts that are one element each under every valuation of the context
(`unionAtom`: names, metavariables sorted fresh or public, applications of argument-wise symbols),
holds
exactly when the elements `~a`, `~b` are distributed over the parts `x`, `y` of the other side,
each part taking at least one: `x = ~a ∧ y = ~b` or `x = ~b ∧ y = ~a`.  Tamarin finds them as the
unifiers modulo AC.  Each case equates every part with the union of its share (`unionCases`); the
existing moves go on from these equations.  The cases cover every valuation by the union's law
(`AC.UnionLaw`): the elements of the two sides are one multiset, and each part's elements are a
nonempty part of it (`unionSplit_complete`, `AtomPartitionSound.lean`). -/

/-- **The parts of `p` at `u`**: the leaves of its tree of binary applications of `u`. -/
def unionParts (u : Sig.FunSym) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] => if f = u then unionParts u a ++ unionParts u b else [.func f [a, b]]
  | p => [p]

/-- **The union of patterns at `u`**: `p` for `[p]`, a right comb of `u` otherwise. -/
def unionOf (u : Sig.FunSym) : List Sig.GTermPattern → Sig.GTermPattern
  | [] => .func u []
  | [p] => p
  | p :: ps => .func u [p, unionOf u ps]

/-- **A part that is one element at `u`** under every valuation that gives the metavariables
`fresh` fresh names and those of `pub` public names: a name, such a metavariable, or an application
of another symbol at which the carrier normalizes argument-wise. -/
def unionAtom (T : GTheory Sig) (fresh pub : List TermMetaId) (u : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar m => fresh.contains m || pub.contains m
  | .fresh _ | .const _ => true
  | .func f _ => f != u && T.argwise f

section Distributions

variable {α : Type}

/-- The ways to choose a sublist of a list, each with the rest. -/
def sublistSplits : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: as => (sublistSplits as).flatMap fun sr => [(a :: sr.1, sr.2), (sr.1, a :: sr.2)]

/-- The ways to distribute a list over `n` nonempty parts, in order. -/
def distributions : Nat → List α → List (List (List α))
  | 0, l => if l.isEmpty then [[]] else []
  | n + 1, l => (sublistSplits l).flatMap fun sr =>
      if sr.1.isEmpty then [] else (distributions n sr.2).map (sr.1 :: ·)

end Distributions

/-- **`l = r` split at a union**: `l` an application of `u` to two arguments, `u` a union of the
carrier, no destructor and binary, and the parts of `r` one element each (`unionAtom`). -/
def unionSideAt? (T : GTheory Sig) (fresh pub : List TermMetaId) (l r : Sig.GTermPattern) :
    Option (Sig.FunSym × Sig.GTermPattern × Sig.GTermPattern) :=
  match l with
  | .func u [_, _] =>
      if T.unions.contains u && !Sig.isDestructor u && Sig.funArity u == 2
          && (unionParts u r).all (unionAtom T fresh pub u) then some (u, l, r)
      else none
  | _ => none

/-- **The union an equation is split at**, with the side split and the side distributed over it,
in either orientation (`unionSideAt?`). -/
def unionSide? (T : GTheory Sig) (fresh pub : List TermMetaId) (l r : Sig.GTermPattern) :
    Option (Sig.FunSym × Sig.GTermPattern × Sig.GTermPattern) :=
  (unionSideAt? T fresh pub l r).orElse fun _ => unionSideAt? T fresh pub r l

/-- **The cases of `l = r` at the union `u`**, `r`'s parts one element each: one per way to
distribute the parts of `r` over those of `l` (`distributions`), a part of `l` that is one element
taking one, each with the equations of the parts of `l` with the unions of their shares. -/
def unionCases (T : GTheory Sig) (fresh pub : List TermMetaId) (u : Sig.FunSym)
    (l r : Sig.GTermPattern) : List (List (Sig.GTermPattern × Sig.GTermPattern)) :=
  let ls := unionParts u l
  (((distributions ls.length (unionParts u r)).filter fun d =>
      (ls.zip d).all fun pd => !unionAtom T fresh pub u pd.1 || pd.2.length == 1).map
    fun d => (ls.zip d).map fun pd => (pd.1, unionOf u pd.2)).eraseDups

/-- **The split of `l = r` at a union** (`unionSide?`, `unionCases`), if it has one. -/
def unionSplit (T : GTheory Sig) (fresh pub : List TermMetaId) (l r : Sig.GTermPattern) :
    Option (List (List (Sig.GTermPattern × Sig.GTermPattern))) :=
  (unionSide? T fresh pub l r).map fun (u, l, r) => unionCases T fresh pub u l r

end Tamalean.Engine.Refutation.Checker
