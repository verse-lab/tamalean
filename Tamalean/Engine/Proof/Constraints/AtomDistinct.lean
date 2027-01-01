module

public import Tamalean.Engine.Proof.Constraints.SortedClash

/-!
# Closing a branch on an equation that distinct fresh names cannot satisfy

The DH agreement lemmas end in equations such as `(g^y₁)^x₁ = (g^y₂)^x₂` between terms
built from fresh nonces.  Tamarin solves them by unification modulo the theory and splits
on the unifiers.  Tamalean splits instead on whether two nonces are equal (a sound case
distinction), and closes every branch in which the nonces that remain are pairwise
distinct and the two sides still differ modulo the theory.

The closer compares the two sides with the open comparison of `OpenEquality`, which encodes
every metavariable as its own fresh atom.  That comparison is exact here: when every
metavariable denotes a fresh name and distinct metavariables denote distinct names, the
valuation is an atom renaming, and equality modulo the theory survives renaming the names
back (`Normalization.FreshSubstStable`, applied to the inverse renaming).  So if the
encodings differ, so do the terms.

Soundness needs the carrier's open-comparison law (`GTheory.freshSubstStable`), which every
carrier has, and that neither side mentions a fresh name (otherwise a metavariable might denote
it), unless neither side has a metavariable.  Two sides without one denote the same terms under
every valuation, which the comparison normalizes as they are, so it is exact whatever names they
mention: it tells two different names apart, fresh or public, since every carrier fixes names
(`GTheory.atomsFixed`), as Tamarin's unification fails on two different names.

The proofs about these definitions are in `AtomDistinctSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Distinctness, read off the context -/

/-- Metavariables the context pins to a fresh name. -/
def freshMetas (ctx : Ctx Sig) : List TermMetaId :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isFresh (.metaVar m)) => some m
    | _ => none

/-- `freshMetas`, closed under the context's definitions (`closeUnderDefs`): a rule
parameter pinned fresh and renamed to an older metavariable keeps its sort. -/
def freshMetasR (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (ctx : Ctx Sig) :
    List TermMetaId :=
  closeUnderDefs defs n (freshMetas ctx)

/-- Metavariables the context pins to a public name. -/
def pubMetas (ctx : Ctx Sig) : List TermMetaId :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isConst (.metaVar m)) => some m
    | _ => none

/-- `pubMetas`, closed under the context's definitions (`closeUnderDefs`). -/
def pubMetasR (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (ctx : Ctx Sig) :
    List TermMetaId :=
  closeUnderDefs defs n (pubMetas ctx)

/-- A negated equation of the context whose two sides resolve to `?a` and `?b`. -/
def knownDistinct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (a b : TermMetaId) : Bool :=
  neqs.any fun uv =>
    let u := resolveN defs n uv.1
    let v := resolveN defs n uv.2
    (decide (u = .metaVar a) && decide (v = .metaVar b))
      || (decide (u = .metaVar b) && decide (v = .metaVar a))

/-- Every two distinct metavariables of the list are known distinct. -/
def pairwiseDistinct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) : List TermMetaId → Bool
  | [] => true
  | a :: as => as.all (fun b => decide (a = b) || knownDistinct defs n neqs a b)
      && pairwiseDistinct defs n neqs as

/-! ## The closer -/

/-- `l = r` (after substituting the definitions) cannot hold: both sides are over fresh
names only, pairwise known distinct, and the open comparison separates them.  A side's fresh
name is allowed where neither side has a metavariable. -/
@[nospecialize]
def distinctClash (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (l r : Sig.GTermPattern) : Bool :=
  let l' := resolveN defs n l
  let r' := resolveN defs n r
  let ms := l'.metas ++ r'.metas
  (ms.isEmpty || (l'.freshCeil == 0 && r'.freshCeil == 0)) && ms.all (fresh.contains ·)
    && pairwiseDistinct defs n neqs ms.eraseDups && !openEq T l' r'

/-- Whether a term is an application. -/
def isApp : Sig.GTerm → Bool
  | .func _ _ => true
  | _ => false

/-- A sort condition (`isFresh p`, `isConst p`) that `p` cannot meet: after substituting the
definitions it is built over pairwise-distinct fresh names only, and its open normal form is
an application, which renaming the names never turns into an atom.  (Tamarin's unification
is sorted; this is the check that `'g'^~x` is not a fresh name.) -/
@[nospecialize]
def openSortClash (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (c : GTermCondition Sig.toGTermSignature) : Bool :=
  let q := resolveN defs n (condPattern c)
  let ms := q.metas.eraseDups
  q.freshCeil == 0 && ms.all (fresh.contains ·) && pairwiseDistinct defs n neqs ms
    && isApp (T.normTerm (q.encodeMetas 0))

/-- The first two metavariables of the list not known distinct. -/
def undistinctPair (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) :
    List TermMetaId → Option (TermMetaId × TermMetaId)
  | [] => none
  | a :: as =>
      match as.find? fun b => !(decide (a = b) || knownDistinct defs n neqs a b) with
      | some b => some (a, b)
      | none => undistinctPair defs n neqs as

/-- **`openSortClash`, split on the names that may be one**: it holds, or two metavariables of the
pattern are not known distinct and it holds in both cases, split at most `k` deep: the first
defined as the second, and the two distinct.  `~x·~y` is no public name whether `~x` is `~y` or
not, as Tamarin's sorted unification binds a public variable to no product (`elim`,
`lib/term/src/Term/Unification.hs`). -/
@[nospecialize]
def openSortSplit (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (fresh : List TermMetaId) (neqs : List (Sig.GTermPattern × Sig.GTermPattern))
    (c : GTermCondition Sig.toGTermSignature) : Nat → Bool
  | 0 => openSortClash T defs n fresh neqs c
  | k + 1 => openSortClash T defs n fresh neqs c ||
      match undistinctPair defs n neqs (resolveN defs n (condPattern c)).metas.eraseDups with
      | some (a, b) =>
          openSortSplit T ((a, .metaVar b) :: defs) (n + 1) fresh neqs c k
            && openSortSplit T defs n fresh ((.metaVar a, .metaVar b) :: neqs) c k
      | none => false

theorem openSortSplit_of_clash {T : GTheory Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {fresh : List TermMetaId} {neqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    {c : GTermCondition Sig.toGTermSignature} (h : openSortClash T defs n fresh neqs c = true)
    (k : Nat) : openSortSplit T defs n fresh neqs c k = true := by
  cases k <;> simp [openSortSplit, h]

/-- **The distinct-names leaf closer.**  An equation that terms over pairwise-distinct fresh names
cannot satisfy, a sort condition that terms over fresh names cannot meet, and an equation of two
terms without metavariables whose normal forms differ, two different names among them.  A split
adds a pair known distinct or removes a metavariable, so the square of the fresh ones bounds its
depth. -/
def atomDistinctClash (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Bool :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let neqs := negEqs ctx
  let fresh := freshMetasR defs n ctx
  ((ctxEqPairs registry.theory ctx).any fun ab =>
      distinctClash registry.theory defs n fresh neqs ab.1 ab.2)
    || (sortConds ctx).any fun c =>
        openSortSplit registry.theory defs n fresh neqs c (fresh.length * fresh.length)

end Tamalean.Engine.Refutation.Checker
