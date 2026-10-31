module

public import Tamalean.Engine.Proof.Constraints.OpenEquality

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

Next to it, `sortConflict` closes a branch on a sort condition no term meets: one term sorted
both fresh and public, or a closed term sorted as the other kind of name than its normal form.

The proofs about these definitions are in `SortedClashSound.lean`.
-/

@[expose] public section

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
  | .fresh _ | .const _ => false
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
  | .fresh _ | .const _ => false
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
head. -/
def neverAtom (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func f _ => T.argwise f
  | .metaVar _ | .fresh _ | .const _ => false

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

/-! ## A sort condition no term meets -/

/-- **A sort condition no term meets**, after the context's definitions: a term the context
sorts both fresh and public, or a closed term it sorts fresh (public) whose normal form is a
public (fresh) name.  No term is both (`Leaf.isFresh_isConst`), and Tamarin's unification, which
is sorted, has neither case; here the rule `pub`, whose parameter is public, can face a
metavariable the context sorts fresh, as the producer of the attacker's `KU` of a fresh name, a
chain can end at a constant of a message where the goal is a fresh name, with the equation
between the two, and an equation can define a fresh-sorted metavariable as a public constant, as
the base `'g'` that the variants of an exponentiation leave of `('g'^~a)^?y` when the exponents
cancel.  It is the search's judgement that a leaf is closed, which no reflected closer reads:
Lean's automation closes such a leaf. -/
def sortConflict (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := ctx.filterMap fun c => match c with
    | .termCondition (.isFresh p) => some (resolveN defs n p)
    | _ => none
  (!fresh.isEmpty && ctx.any fun c => match c with
    | .termCondition (.isConst p) => fresh.contains (resolveN defs n p)
    | _ => false)
  || ctx.any fun c => match c with
    | .termCondition cond =>
        let q := resolveN defs n (condPattern cond)
        q.metas.isEmpty &&
          match cond, registry.theory.normTerm (q.eval fun _ => .const "") with
          | .isFresh _, .const _ | .isConst _, .fresh _ => true
          | _, _ => false
    | _ => false

end Tamalean.Core.Refutation.Checker
