module

public import Tamalean.Engine.Proof.Constraints.OpenEquality

/-!
# Closing a branch on a term that cannot have the required shape

Tamarin never lets a fresh-sorted `~sk`, or a DH term `'g'^~x`, unify with `sign(…)`: sorts
and the shape of the equational theory rule it out.  Tamalean's producer case splits keep
such branches, with the offending equation retained, and the syntactic closer cannot close
them under a theory with collapse rules (where a function application *can* normalize to an
atom, so "fresh ≠ function" is switched off carrier-wide).

`sortedClash` closes them with three per-symbol facts the carrier certifies:

* **kept heads**: at a symbol with `GTheory.argwise f`, the normal form of `f(…)` is `f` applied
  to the normalized arguments, and at a symbol with `GTheory.keepsHead f` (a rewrite theory's
  shape-safe symbols, as the homomorphic encryption `henc` or an associative-commutative symbol
  without a unit) it is an application of `f` — never an atom, and never another head;
* **the alien-head law** (`GTheory.alienOpaque_sound`): at a symbol of the theory, a
  foreign-headed normal form is a subterm of some normalized argument.  So a theory term
  whose arguments are atoms can never normalize to `sign(…)`;
* **the heads of a table's results** (`GTheory.variants_sound`): at a symbol with a table of
  variants, the normal form of an application is that of a case's result, so its root is one
  the results of the cases its arguments allow may have (`tableMayHead`).  So the head of a
  ground equation, `verify(…)`, never normalizes to anything but `verify(…)` or `true()`, and
  `'g'^x` never to `verify(…)`.

Atoms are read off the context: a metavariable with an `isFresh`/`isConst` condition.  The
context's equations are substituted first (`OpenEquality`), so `isFresh(?k)` with
`?k = sign(…)` closes too.

Two shapes close a branch:

* a sort condition `isFresh p` / `isConst p` whose (resolved) `p` can never be an atom;
* a positive equation, after splitting along argument-wise heads, one of whose (resolved)
  sides has a kept head that the other side can never have.

Next to it, `sortConflict` closes a branch on a sort condition no term meets: one term sorted
both fresh and public, or a closed term sorted as the other kind of name than its normal form.

The proofs about these definitions are in `SortedClashSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Heads of normal forms -/

/-- The head symbol of a term, if it is an application. -/
def headOf : Sig.GTerm → Option Sig.FunSym
  | .func f _ => some f
  | _ => none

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

/-- The carrier's table of variants for `f` applied to `n` arguments, if it has one. -/
def variantsOf (T : GTheory Sig) (f : Sig.FunSym) (n : Nat) :
    Option (SymbolVariants Sig.toGTermSignature) :=
  T.variants.find? fun V => decide (V.sym = f) && V.arity == n

/-- **The carrier's table for a sort condition on `f` applied to `n` arguments**: its table for
sort conditions (`SymbolVariants.forSorts`), else the first (`variantsOf`). -/
def sortTableOf (T : GTheory Sig) (f : Sig.FunSym) (n : Nat) :
    Option (SymbolVariants Sig.toGTermSignature) :=
  match T.variants.find? fun V => V.forSorts && decide (V.sym = f) && V.arity == n with
  | some V => some V
  | none => variantsOf T f n

/-- **The head the normal form of a variant's argument pattern has**, when it surely has one: the
pattern's own head when the carrier normalizes argument-wise there or the pattern is a
normal-form pattern of the variant, and the head of its normal form when it is closed.  A name
is its own normal form, with no head. -/
@[nospecialize] def variantArgHead (T : GTheory Sig) (c : Variant Sig.toGTermSignature) :
    Sig.GTermPattern → Option Sig.FunSym
  | .func g as =>
      if T.argwise g || c.normal.contains (.func g as) then some g
      else if (GTermPattern.func g as).metas.isEmpty then
        headOf (T.normTerm ((GTermPattern.func g as).eval fun _ => .const ""))
      else none
  | .fresh _ | .const _ | .metaVar _ => none

/-- **What the shape of `p` says of the root of its normal forms**, given that the metavariables in
`atoms` denote atoms: `some none` where every one is an atom (a name, or such a metavariable),
`some (some h)` where every one is an application of `h` (an application of a symbol `h` at
which the carrier normalizes argument-wise), and `none` where the shape does not say. -/
def shapeHead? (T : GTheory Sig) (atoms : List TermMetaId) :
    Sig.GTermPattern → Option (Option Sig.FunSym)
  | .fresh _ | .const _ => some none
  | .metaVar m => if atoms.contains m then some none else none
  | .func h _ => if T.argwise h then some (some h) else none

/-- **A case of a table no instance of `f(args)` takes**: the shape of an argument says the root of
its normal forms (`shapeHead?`), and the case's pattern for it has another head
(`variantArgHead`).  `'g'^x` takes no case of `exp` whose base is `DH-neutral` or an
exponentiation. -/
@[nospecialize]
def caseExcluded (T : GTheory Sig) (atoms : List TermMetaId) (args : List Sig.GTermPattern)
    (c : Variant Sig.toGTermSignature) : Bool :=
  (args.zip c.args).any fun ap => match variantArgHead T c ap.2, shapeHead? T atoms ap.1 with
    | some h, some k => !decide (k = some h)
    | _, _ => false

/-- **The carrier keeps `f(args)` at its root**: `f` keeps its arguments (`GTheory.splitsArgs`), or
every case of `f`'s table that does not keep the application is excluded by the shapes of the
arguments (`caseExcluded`).  Then the normal form of an instance is `f` over the arguments' normal
forms: `henc(~v, hpk(~s))`, whose one rewriting case needs `pzero` for `~v`. -/
def rootKept (T : GTheory Sig) (atoms : List TermMetaId) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) : Bool :=
  T.splitsArgs f args.length ||
    match variantsOf T f args.length with
    | some V => V.cases.all fun c => c.keepsApplication f || caseExcluded T atoms args c
    | none => false

/-- How deep `boundArg` looks into a case's argument pattern: deeper than a table's patterns go. -/
def boundDepth : Nat := 8

/-- **The argument a case's metavariable `x` stands for**, nested in the case's argument pattern
`p` at the argument `a`: at `x` itself, `a`; below an application of one symbol on both sides,
whose case pattern is normal (a normal-form condition of the case, or a symbol that keeps its
arguments) and whose argument is kept at its root (`rootKept`), what the matching arguments say.
For `hdec(henc(?0, hpk(?1)), ?1)` at `hdec(henc(~v, hpk(~s)), ?2)`, `?0` stands for `~v`. -/
def boundArg (T : GTheory Sig) (atoms : List TermMetaId) (c : Variant Sig.toGTermSignature)
    (x : TermMetaId) : Nat → Sig.GTermPattern → Sig.GTermPattern → Option Sig.GTermPattern
  | _, .metaVar y, a => if y = x then some a else none
  | n + 1, .func h ps, .func h' as =>
      if decide (h = h') && ps.length == as.length &&
          (c.normal.contains (.func h ps) || T.splitsArgs h ps.length) && rootKept T atoms h as
      then (ps.zip as).findSome? fun pa => boundArg T atoms c x n pa.1 pa.2
      else none
  | _, _, _ => none

/-- **The result of a case may have the root `g`**, at the arguments `args`: where the result is
one of the case's argument patterns, or a metavariable nested in one (`boundArg`), by the shape of
the argument it stands for (`shapeHead?`), and by the head the result surely has
(`variantArgHead`); where neither says, it may.  The result `?0` of the case of `exp(?0, one)` is
the base: `'g'^x` normalizes to `'g'` there, an atom; that of `hdec(henc(?0, hpk(?1)), ?1)` at
`hdec(henc(~v, hpk(~s)), ?2)` is `~v`, a fresh name. -/
def caseMayHead (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym)
    (args : List Sig.GTermPattern) (c : Variant Sig.toGTermSignature) : Bool :=
  (match (c.args.zip args).find? (fun pa => decide (pa.1 = c.result)) with
    | some pa => match shapeHead? T atoms pa.2 with
        | some k => decide (k = some g)
        | none => true
    | none => match c.result with
      | .metaVar x =>
          match (c.args.zip args).findSome?
              (fun pa => boundArg T atoms c x boundDepth pa.1 pa.2) with
          | some a => match shapeHead? T atoms a with
              | some k => decide (k = some g)
              | none => true
          | none => true
      | _ => true) &&
  (match variantArgHead T c c.result with
    | some h => decide (h = g)
    | none => true)

/-- **The table of `f` allows the root `g` for `f(args)`**: `f` has no table of variants at the
number of `args` (`variantsOf`), or a case of it that `f(args)` may take (`caseExcluded`) has a
result that may have the root `g` (`caseMayHead`).  By the table's law an application normalizes
as the result of a case does, so where the table does not allow `g`, `f(args)` never normalizes
to an application of `g`.  At the head of a ground equation, whose table is the rule's two cases
(`GroundRules.ruleVariants`), the roots allowed are the head itself and the head of the
right-hand side: `verify(…)` normalizes to `verify(…)` or to `true()`, never to `senc(…)`.  And
`'g'^x` normalizes to `'g'` or to an exponentiation, never to `verify(…)`. -/
@[nospecialize] def tableMayHead (T : GTheory Sig) (atoms : List TermMetaId) (f g : Sig.FunSym)
    (args : List Sig.GTermPattern) : Bool :=
  match variantsOf T f args.length with
  | some V => V.cases.any fun c => !caseExcluded T atoms args c && caseMayHead T atoms g args c
  | none => true

/-- **The normal form of an instance of `p` may be a fresh name**, by the shape of `p`: a constant's
normal form is the constant, and an application at a symbol where the carrier normalizes
argument-wise is an application; a name, a metavariable or another application may. -/
def shapeMayFresh (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .const _ => false
  | .func f _ => !T.argwise f
  | .fresh _ | .metaVar _ => true

/-- **The result of a case may be a fresh name**, at the arguments `args`: not where the result is
one of the case's argument patterns and the shape of that argument says its normal form is no
fresh name (`shapeMayFresh`), nor where the result surely has a head (`variantArgHead`).  The
result `?0` of the case of `exp(?0, one)` is the base: `'g'^x` normalizes to `'g'` there, a
constant. -/
def caseMayFresh (T : GTheory Sig) (args : List Sig.GTermPattern)
    (c : Variant Sig.toGTermSignature) : Bool :=
  (match (c.args.zip args).find? (fun pa => decide (pa.1 = c.result)) with
    | some pa => shapeMayFresh T pa.2
    | none => true) &&
  (variantArgHead T c c.result).isNone

/-- **The table of `f` allows a fresh name for `f(args)`**: `f` has no table of variants at the
number of `args` (`variantsOf`), or a case of it that `f(args)` may take (`caseExcluded`) has a
result that may be a fresh name (`caseMayFresh`).  By the table's law an application normalizes
as the result of a case does, so where the table does not allow it, no instance of `f(args)` is a
fresh name: `'g'^(~x * y)` normalizes to `'g'` or to an exponentiation, never to a name, as
Tamarin's sorted unification modulo Diffie–Hellman finds no unifier of a fresh name with it. -/
def tableMayFresh (T : GTheory Sig) (atoms : List TermMetaId) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) : Bool :=
  match variantsOf T f args.length with
  | some V => V.cases.any fun c => !caseExcluded T atoms args c && caseMayFresh T args c
  | none => true

/-- Whether the normal form of `p` may be `g`-headed, given that the metavariables in `atoms`
denote atoms.  At a symbol whose head the carrier keeps, argument-wise or at the declared arity
(`GTheory.keepsHead`, a table's kept symbol such as `hpk`), only `g` itself.  At another symbol of
the theory, the alien-head law reduces the question to the arguments; at a symbol with a table of
variants, the table bounds the answer (`tableMayHead`), read only where the law leaves it open. -/
def mayBeHeaded (T : GTheory Sig) (atoms : List TermMetaId) (g : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .fresh _ | .const _ => false
  | .func f args =>
      if T.argwise f || (T.keepsHead f && args.length == Sig.funArity f) then decide (f = g)
      else (if !T.alienOpaque f && T.alienOpaque g then args.any (mayContain T atoms g) else true)
        && tableMayHead T atoms f g args

/-- **No instance of `p` is headed by a symbol of `hs`** (`mayBeHeaded`), given that the
metavariables in `atoms` denote atoms.  A theory whose admitted deconstruction at a symbol reads
only terms with one of a few heads skips a step whose premise fails this (`HeadLaw`). -/
def wrongHead (T : GTheory Sig) (hs : List Sig.FunSym) (atoms : List TermMetaId)
    (p : Sig.GTermPattern) : Bool :=
  hs.all fun h => !mayBeHeaded T atoms h p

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

/-- **The carrier keeps the head of `f(args)`**: it normalizes argument-wise at `f`, or keeps the
head there at the declared arity (`GTheory.keepsHead`). -/
def headKept (T : GTheory Sig) (f : Sig.FunSym) (args : List Sig.GTermPattern) : Bool :=
  T.argwise f || (T.keepsHead f && args.length == Sig.funArity f)

/-- A pattern whose normal form can never be an atom: an application whose head the carrier
keeps (`headKept`). -/
def neverAtom (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func f args => headKept T f args
  | .metaVar _ | .fresh _ | .const _ => false

/-- The head of a pattern, if the carrier keeps it (`headKept`). -/
def rigidHead (T : GTheory Sig) : Sig.GTermPattern → Option Sig.FunSym
  | .func f args => if headKept T f args then some f else none
  | _ => none

/-- One side has a head the carrier keeps, which the other side can never have. -/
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
def sortedClash (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : Bool :=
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
@[nospecialize]
def sortConflict (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig) : Bool :=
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

end Tamalean.Engine.Refutation.Checker
