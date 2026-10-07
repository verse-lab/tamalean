import Tamalean.Engine.Proof.Constraints.OpenEquality

/-!
# Closing a branch on a term that cannot have the required shape

Tamarin never lets a fresh-sorted `~sk`, or a DH term `'g'^~x`, unify with `sign(…)`: sorts
and the shape of the equational theory rule it out.  Tamalean's producer case splits keep
such branches, with the offending equation retained, and the syntactic closer cannot close
them under a theory with collapse rules (where a function application *can* normalize to an
atom, so "fresh ≠ function" is switched off carrier-wide).

`sortedClash` closes them with two per-symbol facts the carrier certifies:

* **argument-wise heads keep their head**: at a symbol with `GTheory.argwise f`, the normal
  form of `f(…)` is `f` applied to the normalized arguments — never an atom, and never
  another head;
* **the alien-head law** (`GTheory.alienOpaque_sound`): at a symbol of the theory, a
  foreign-headed normal form is a subterm of some normalized argument.  So a theory term
  whose arguments are atoms can never normalize to `sign(…)`.

Atoms are read off the context: a metavariable with an `isFresh`/`isConst` condition.  The
context's equations are substituted first (`OpenEquality`), so `isFresh(?k)` with
`?k = sign(…)` closes too.

Two shapes close a branch:

* a sort condition `isFresh p` / `isConst p` whose (resolved) `p` can never be an atom;
* a positive equation, after splitting along argument-wise heads, one of whose (resolved)
  sides has an argument-wise head that the other side can never have.

A second closer here, `sortConflict`, closes the contexts that give one term two sorts that
exclude each other: a pattern sorted fresh and public, and a concrete term sorted as a name it
is not.

The proofs about these definitions are in `SortedClashSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Heads of normal forms -/

/-- The head symbol of a term, if it is an application. -/
def headOf : Sig.GTerm → Option Sig.FunSym
  | .func f _ => some f
  | _ => none

mutual

/-- Some subterm is an application of `g`. -/
def hasHeadSub (g : Sig.FunSym) : Sig.GTerm → Bool
  | .fresh _ => false
  | .const _ => false
  | .func f args => decide (f = g) || hasHeadSubList g args

def hasHeadSubList (g : Sig.FunSym) : List Sig.GTerm → Bool
  | [] => false
  | t :: ts => hasHeadSub g t || hasHeadSubList g ts

end

/-! ## What a pattern's normal form may look like -/

mutual

/-- Whether the normal form of `p` may contain a `g`-headed subterm, given that the
metavariables in `atoms` denote atoms.  Only argument-wise heads are looked through. -/
def mayContain (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .concrete t => hasHeadSub g (T.normTerm t)
  | .func f args => if T.argwise f then decide (f = g) || mayContainList T atoms g args else true

def mayContainList (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    List Sig.GTermPattern → Bool
  | [] => false
  | p :: ps => mayContain T atoms g p || mayContainList T atoms g ps

end

/-- Whether the normal form of `p` may be `g`-headed, given that the metavariables in `atoms`
denote atoms.  At a symbol of the theory, the alien-head law reduces the question to the
arguments. -/
def mayBeHeaded (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .concrete t => headOf (T.normTerm t) == some g
  | .func f args =>
      if T.argwise f then decide (f = g)
      else if !T.alienOpaque f && T.alienOpaque g then args.any (mayContain T atoms g)
      else true

/-! ## The closer -/

/-- Metavariables the context pins to an atom. -/
def atomMetas (ctx : Ctx Sig) : List TermMetaId :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isFresh (.metaVar m)) => some m
    | .termCondition (.isConst (.metaVar m)) => some m
    | _ => none

/-- Sort conditions of the context. -/
def sortConds (ctx : Ctx Sig) : List (GTermCondition Sig.toGTermSignature) :=
  ctx.filterMap fun c => match c with
    | .termCondition cond => some cond
    | _ => none

/-- The pattern a sort condition constrains. -/
def condPattern : GTermCondition Sig.toGTermSignature → Sig.GTermPattern
  | .isFresh p | .isConst p => p

/-- A pattern whose normal form can never be an atom: an application at an argument-wise
head, or a concrete term whose normal form is an application. -/
def neverAtom (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func f _ => T.argwise f
  | .concrete t => (headOf (T.normTerm t)).isSome
  | .metaVar _ => false

/-- The argument-wise head of a pattern, if it has one. -/
def rigidHead (T : GTheory Sig) : Sig.GTermPattern → Option Sig.FunSym
  | .func f _ => if T.argwise f then some f else none
  | _ => none

/-- One side has an argument-wise head the other side can never have. -/
def headClash (T : GTheory Sig) (atoms : List TermMetaId) (a b : Sig.GTermPattern) : Bool :=
  match rigidHead T a with
  | some g => !mayBeHeaded T atoms g b
  | none => false

/-- The two shapes, after substituting the definitions `defs` (`n` rounds). -/
def sortedClashWith (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (atoms : List TermMetaId) (conds : List (GTermCondition Sig.toGTermSignature))
    (pairs : List (Sig.GTermPattern × Sig.GTermPattern)) : Bool :=
  (conds.any fun c => neverAtom T (resolveN defs n (condPattern c)))
  || (pairs.any fun ab =>
      let a := resolveN defs n ab.1
      let b := resolveN defs n ab.2
      headClash T atoms a b || headClash T atoms b a)

/-- **The sorted-clash leaf closer.** -/
def sortedClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let defs := ctxDefs registry.theory ctx
  sortedClashWith registry.theory defs (defs.length + 1)
    (closeUnderDefs defs (defs.length + 1) (atomMetas ctx)) (sortConds ctx)
    (ctxEqPairs registry.theory ctx)

/-! ## Two sorts on one term

Tamarin's unification is sorted.  It binds a variable only to a term whose sort is the
variable's or one below it (`elim` in `unifyRaw`, `lib/term/src/Term/Unification.hs`, by
`sortGeqLTerm`), and the sorts of fresh and of public names are incomparable, both below that
of messages (`sortCompare`, `lib/term/src/Term/LTerm.hs`).  So a fresh variable is no public
variable and no public name, a public variable is no fresh variable and no fresh name, and
neither is an application: a constraint system that needs one of these has no unifier.

Here a sort is a condition of the context on a pattern (`isFresh p`, `isConst p`), which says
what the normal form of the pattern's value is; the constraint language has these two and no
other.  `sortedClash` closes a condition on a pattern whose normal form is an application.
`sortConflict` closes the two other ways in which one term has incompatible sorts, each read
after the context's definitions:

* the context sorts one pattern both fresh and public: `isFresh ?x` next to `isConst ?x`, or
  next to `isConst ?y` with `?x = ?y` among the equations.  A case of the rule `pub` for the
  attacker's knowledge of a fresh name is of this kind;
* it sorts a concrete term whose normal form is not a name of that sort: `isFresh 'c'`, or
  `isConst` of a fresh name.

What it does not read is narrower than Tamarin's unification: a sort on an application of a
symbol at which the theory does not normalize argument-wise (`isFresh (fst(?x))` can hold), and
the sort that a fact gives its argument without a condition (the name of an `Fr` fact). -/

/-- The sort condition `c` asks of the concrete term that `r` is a name its normal form is not:
a fresh name for `isFresh`, a public one for `isConst`.  `r` is what the condition's own pattern
resolves to; a pattern that is no concrete term is not judged. -/
def sortMissed (T : GTheory Sig) (c : GTermCondition Sig.toGTermSignature)
    (r : Sig.GTermPattern) : Bool :=
  match c, r with
  | .isFresh _, .concrete t => !decide (T.normTerm t).IsFresh
  | .isConst _, .concrete t => !decide (T.normTerm t).IsConst
  | _, _ => false

/-- The two shapes, on the sort conditions `conds`, after substituting the definitions `defs`
(`n` rounds). -/
def sortConflictWith (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (conds : List (GTermCondition Sig.toGTermSignature)) : Bool :=
  -- what the context sorts public
  let pub := conds.filterMap fun c => match c with
    | .isConst p => some (resolveN defs n p)
    | .isFresh _ => none
  conds.any fun c =>
    let r := resolveN defs n (condPattern c)
    sortMissed T c r ||
      match c with
      | .isFresh _ => pub.contains r
      | .isConst _ => false

/-- **The sort-conflict leaf closer.**  A context with no sort condition is not looked at
further. -/
def sortConflict (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let conds := sortConds ctx
  !conds.isEmpty &&
    let defs := ctxDefs registry.theory ctx
    sortConflictWith registry.theory defs (defs.length + 1) conds

end Tamalean.Core.Refutation.Checker
