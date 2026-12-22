module

public import Tamalean.Engine.Theory.XorNormalize
public import Tamalean.Engine.Proof.Checker.RedundancyShapes

/-!
# What the built-in criteria test under xor

The tests of normal deduction at xor (`normalApp`, `admits`, `deduction`) and the shapes of
patterns its forbidden patterns read (`AtomShape`, `atomShape`, `unadmitted`, `cancels`,
`cancelsTo`, and xor's own `unadmittedKey`, with its check `unadmittedKeyCheck`).  The search
runs them at every node; they are here, in the precompiled engine, so that it runs them
compiled.  What they say, and the criteria built from them, are in
`Metatheory/Theories/Xor/Deduction.lean` and `DeductionPatterns.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.Xor

open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests of normal deduction -/

section Tests

variable (xr zr : TSig.FunSym)

/-- **Two terms share no summand.** -/
def disjointSums (a b : GTerm TSig) : Bool :=
  (xflat xr zr a).all fun x => !(xflat xr zr b).contains x

/-- **The sum of two normal forms is normal up to the arrangement of its summands**: neither is
`zero`, and they share no summand. -/
def xorNormal (a b : GTerm TSig) : Bool :=
  decide (a ≠ .func zr []) && decide (b ≠ .func zr []) && disjointSums xr zr a b

/-- Tamarin's ↓-normal instances of the construction rules of xor. -/
@[noinline] def normalApp (g : TSig.FunSym) (args : List (GTerm TSig)) : Bool :=
  match args with
  | [a, b] => if g = xr then xorNormal xr zr a b else true
  | _ => true

/-- **A key that cancels part of the received sum and leaves part of it**: the received sum `t`
and the key `k` have a common summand, and `t` has a summand `k` has not. -/
def admitsKey (t k : GTerm TSig) : Bool :=
  (xflat xr zr t).any (fun x => (xflat xr zr k).contains x) &&
    (xflat xr zr t).any (fun x => !(xflat xr zr k).contains x)

/-- The deconstruction rules Tamarin has a normal instance for: at the first argument of `⊕`,
with a key that `admitsKey`. -/
@[noinline] def admits (g : TSig.FunSym) (i : Nat) (t : GTerm TSig) (keys : List (GTerm TSig)) : Bool :=
  decide (g = xr) && i == 0 &&
    match keys with
    | [k] => admitsKey xr zr t k
    | _ => false

end Tests

/-- The two symbols of xor. -/
@[noinline] def xorSymbols (xr zr : Sig.FunSym) (g : Sig.FunSym) : Bool :=
  decide (g = xr) || decide (g = zr)

/-- **The tests of normal deduction under xor**, for the theory symbols `inT`. -/
def deduction (xr zr : Sig.FunSym) (inT : Sig.FunSym → Bool) : TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp xr zr
  admits := admits xr zr
  notFollows := TheoryDeduction.notItself [xr]

/-! ## The shapes of patterns -/

/-- **What the normal form of every instance of a pattern is known to be, as an atom**: an
application of the argument-wise symbol `f` outside the theory, the fresh name `~n`, the
constant `'c'`, a fresh name or a public constant, or nothing. -/
inductive AtomShape (Sig : GProtocolSignature) where
  | head (f : Sig.FunSym)
  | fresh (n : Nat)
  | const (c : String)
  | name
  | unknown

section Shapes

variable (xr zr : Sig.FunSym) (inT : Sig.FunSym → Bool) (T : GTheory Sig)

/-- The shape of a pattern, with the test `sorted` of the terms a context sorts. -/
def atomShape (sorted : Sig.GTermPattern → Bool) : Sig.GTermPattern → AtomShape Sig
  | .func f args =>
      if T.argwise f && !inT f then .head f
      else if sorted (.func f args) then .name else .unknown
  | .fresh n => .fresh n
  | .const c => .const c
  | .metaVar x => if sorted (.metaVar x) then .name else .unknown

/-- **Two shapes of atoms whose terms differ**: by heads, by sorts, by names. -/
def AtomShape.apart : AtomShape Sig → AtomShape Sig → Bool
  | .head f, .head g => decide (f ≠ g)
  | .head _, .fresh _ | .head _, .const _ | .head _, .name => true
  | .fresh _, .head _ | .const _, .head _ | .name, .head _ => true
  | .fresh n, .fresh m => decide (n ≠ m)
  | .fresh _, .const _ | .const _, .fresh _ => true
  | .const c, .const d => decide (c ≠ d)
  | _, _ => false

/-- A shape that says something. -/
def AtomShape.known : AtomShape Sig → Bool
  | .unknown => false
  | _ => true

/-- **The summands of a pattern at the root**: the arguments of `⊕`, flattened, without `zero`. -/
def psummands : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] => if f = xr then psummands a ++ psummands b else [.func f [a, b]]
  | .func f [] => if f = zr then [] else [.func f []]
  | p => [p]

/-- **No instance of the pattern has two summands or more**: it is valued off the theory's
layer, or it is `zero`. -/
def atMostOne (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) : Bool :=
  offLayerPattern inT T sorted p || decide (p = .func zr [])

/-- **The deconstruction rule of `g` at position `i` has no admitted instance**: every rule but
`d_xor_0`. -/
@[noinline] def neverAdmits (g : Sig.FunSym) (i : Nat) : Bool :=
  !(decide (g = xr) && i == 0)

/-- **No instance of the pattern is admitted as the `KD` premise of `d_g_i`**: under `d_xor_0`,
the pattern's instances have at most one summand. -/
@[noinline] def unadmitted (g : Sig.FunSym) (i : Nat) (sorted : Sig.GTermPattern → Bool)
    (p : Sig.GTermPattern) : Bool :=
  decide (g = xr) && i == 0 && atMostOne zr inT T sorted p

/-- **`a` is an atom that is a summand of `b`, once, whose other summands are apart from it.** -/
def summandOf (sorted : Sig.GTermPattern → Bool) (a b : Sig.GTermPattern) : Bool :=
  (atomShape inT T sorted a).known && (psummands xr zr b).contains a &&
    ((psummands xr zr b).erase a).all fun q =>
      (atomShape inT T sorted q).apart (atomShape inT T sorted a)

/-- **No instance of the application of `g` to the patterns is a normal application**: a sum
with `zero`, of two equal patterns, or of an atom and a sum it is a summand of. -/
@[noinline] def cancels (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (ps : List Sig.GTermPattern) :
    Bool :=
  match ps with
  | [a, b] =>
      decide (g = xr) &&
        (decide (a = .func zr []) || decide (b = .func zr []) || decide (a = b) ||
          summandOf xr zr inT T sorted a b || summandOf xr zr inT T sorted b a)
  | _ => false

/-- **No instance of the pattern is the normal form of a normal application of `g`**: a normal
sum has two summands at least, and the pattern's instances at most one; `zero` is on the
theory's layer, and the pattern's instances are not. -/
@[noinline] def cancelsTo (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    Bool :=
  (decide (g = xr) && atMostOne zr inT T sorted p) ||
    (decide (g = zr) && offLayerPattern inT T sorted p)

/-! ## A key that cancels all of the received sum, or none of it -/

/-- The list with `p` once more, where a copy of `p` cancels it. -/
def toggle (p : Sig.GTermPattern) (ps : List Sig.GTermPattern) : List Sig.GTermPattern :=
  if ps.contains p then ps.erase p else p :: ps

/-- **A pattern's summands at the root, with each two equal ones cancelled.** -/
def keySummands (p : Sig.GTermPattern) : List Sig.GTermPattern :=
  (psummands xr zr p).foldr toggle []

/-- **The instances of two patterns differ**, by their shapes or by a negated equation of the
context (`neqs`). -/
def apartAtRoot (sorted : Sig.GTermPattern → Bool)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (a b : Sig.GTermPattern) : Bool :=
  (atomShape inT T sorted a).apart (atomShape inT T sorted b) ||
    neqs.any fun uv => (decide (uv.1 = a) && decide (uv.2 = b)) ||
      (decide (uv.1 = b) && decide (uv.2 = a))

mutual
/-- **The instances of two patterns differ** (`apartAtRoot`), or they are applications of symbols
the carrier normalizes argument-wise with two arguments at one position that differ. -/
def termsApart (sorted : Sig.GTermPattern → Bool)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) :
    Sig.GTermPattern → Sig.GTermPattern → Bool
  | .func f as, .func g bs => apartAtRoot inT T sorted neqs (.func f as) (.func g bs) ||
      (T.splitsArgs f as.length && T.splitsArgs g bs.length && argsApart sorted neqs as bs)
  | a, b => apartAtRoot inT T sorted neqs a b

/-- Two lists of arguments with two at one position that differ (`termsApart`). -/
def argsApart (sorted : Sig.GTermPattern → Bool)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) :
    List Sig.GTermPattern → List Sig.GTermPattern → Bool
  | a :: as, b :: bs => termsApart sorted neqs a b || argsApart sorted neqs as bs
  | _, _ => false
end

/-- **The instances of two patterns share no summand**: they are atoms, and differ
(`termsApart`). -/
def summandsApart (sorted : Sig.GTermPattern → Bool)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (a b : Sig.GTermPattern) : Bool :=
  (atomShape inT T sorted a).known && (atomShape inT T sorted b).known &&
    termsApart inT T sorted neqs a b

/-- **No instance of a received sum `p` and a key `k` is admitted by `d_xor_0`**: with equal
summands cancelled, each summand of `p` and each of `k` are equal or share no summand; and `p`
shares no summand with `k`, or has none that `k` lacks. -/
def unadmittedKey (sorted : Sig.GTermPattern → Bool)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (p k : Sig.GTermPattern) : Bool :=
  let ps := keySummands xr zr p
  let ks := keySummands xr zr k
  ps.all (fun x => ks.all fun y => decide (x = y) || summandsApart inT T sorted neqs x y) &&
    (ps.all (fun x => !ks.contains x) || ps.all (ks.contains ·))

open Tamalean.Engine.Refutation.Checker Tamalean.Engine.ForbiddenPattern in
/-- **The check of `kdUnadmittedKey`**: a node of `d_xor_0` whose received sum and key, read
after the context's definitions, `unadmittedKey` accepts, with the terms the context sorts and
its negated equations, after the definitions too. -/
@[noinline] def unadmittedKeyCheck (_ : LeafView Sig) (ctx : Ctx Sig) : Bool :=
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs T ctx.expand
  let res := fun p => resolveNorm T defs.get p
  let sorted : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ => (sortedTerms ctx).map res
  let neqs : Thunk (List (Sig.GTermPattern × Sig.GTermPattern)) :=
    Thunk.mk fun _ => (negEqs ctx).map fun uv => (res uv.1, res uv.2)
  ctx.any fun c => match c with
    | .node _ n => decide (n.rule.rule = AttackerRules.kdTheoryRule Sig xr 0) &&
        unadmittedKey xr zr inT T (fun q => sorted.get.contains q) neqs.get (res (n.σ ⟨0⟩))
          (res (n.σ ⟨1⟩))
    | _ => false

/-- **No instance of the two arguments of `⊕` is normal**: with equal summands cancelled
(`keySummands`), one has no summand left, or the two share a summand `u`, a known atom from which
every other summand of each is apart (`summandsApart`).  So the normal forms of the two share
`u`'s, or one is `zero`. -/
def sharedSummand (sorted : Sig.GTermPattern → Bool)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (a b : Sig.GTermPattern) : Bool :=
  let ps := keySummands xr zr a
  let ks := keySummands xr zr b
  ps.isEmpty || ks.isEmpty || ps.any fun u => ks.contains u &&
    (atomShape inT T sorted u).known &&
    ps.all (fun x => decide (x = u) || summandsApart inT T sorted neqs x u) &&
    ks.all (fun y => decide (y = u) || summandsApart inT T sorted neqs y u)

open Tamalean.Engine.Refutation.Checker Tamalean.Engine.ForbiddenPattern in
/-- **The check of `kuSharedSummand`**: a node of `ku_xor` whose arguments, read after the
context's definitions, `sharedSummand` accepts, with the terms the context sorts and its negated
equations, after the definitions too. -/
@[noinline] def sharedSummandCheck (_ : LeafView Sig) (ctx : Ctx Sig) : Bool :=
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs T ctx.expand
  let res := fun p => resolveNorm T defs.get p
  let sorted : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ => (sortedTerms ctx).map res
  let neqs : Thunk (List (Sig.GTermPattern × Sig.GTermPattern)) :=
    Thunk.mk fun _ => (negEqs ctx).map fun uv => (res uv.1, res uv.2)
  ctx.any fun c => match c with
    | .node _ n => decide (n.rule.rule = AttackerRules.kuApplyRule Sig xr) &&
        sharedSummand xr zr inT T (fun q => sorted.get.contains q) neqs.get (res (n.σ ⟨0⟩))
          (res (n.σ ⟨1⟩))
    | _ => false

end Shapes

end Tamalean.Engine.Theories.Xor
