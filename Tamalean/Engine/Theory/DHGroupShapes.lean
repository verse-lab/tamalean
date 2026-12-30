module

public import Tamalean.Engine.Theory.DHGroupNormalize
public import Tamalean.Engine.Proof.Checker.RedundancyShapes
public import Tamalean.Engine.Proof.Constraints.Heads
public import Tamalean.Engine.Proof.Constraints.GroupSplit
public import Tamalean.Engine.Proof.Constraints.GroupConflict
public import Tamalean.Engine.Proof.Invariants.InvariantCover
public import Tamalean.Engine.Proof.Sources.GraphSourceCases
public import Tamalean.Engine.Proof.Sources.GraphSources
public import Tamalean.Engine.Normalized.RegistryEvidence

/-!
# What the built-in criteria test under Diffie–Hellman

The tests of normal deduction at the symbols of the DH group (`normalApp`, `admits`,
`deduction`), the shapes of patterns its forbidden patterns read (`PatternShape`,
`patternShape`, `unadmitted`, `cancels`, `cancelsTo`), the group's table of heads (`heads`) and
the forbidden exponentiation (`forbiddenExpNode`, `forbiddenExpCheck`).  The search runs them at
every node; they are here, in the precompiled engine, so that it runs them compiled.  What they
say, and the criteria built from them, are in `Metatheory/Theories/DHGroup/Deduction.lean`,
`DeductionPatterns.lean`, `Heads.lean` and `ForbiddenExp.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.Checker

variable {TSig : GTermSignature} [Destructors TSig]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The tests of normal deduction -/

section Tests

variable (S : Symbols TSig)

/-- A binary application of `exp`. -/
def isExp (t : GTerm TSig) : Bool :=
  match t with
  | .func g [_, _] => decide (g = S.exp)
  | _ => false

/-- A unary application of `inv`. -/
def isInv (t : GTerm TSig) : Bool :=
  match t with
  | .func g [_] => decide (g = S.inv)
  | _ => false

/-- **The product of two normal forms is normal up to the arrangement of its factors**: neither
is `one`, at most one has a denominator, and no atom of one's numerator is in the other's
denominator. -/
def multNormal (a b : GTerm TSig) : Bool :=
  decide (a ≠ .func S.one []) && decide (b ≠ .func S.one []) &&
    ((gflat S.mult S.inv S.one a).2.isEmpty || (gflat S.mult S.inv S.one b).2.isEmpty) &&
    (gflat S.mult S.inv S.one a).1.all (fun x => !(gflat S.mult S.inv S.one b).2.contains x) &&
    (gflat S.mult S.inv S.one b).1.all (fun x => !(gflat S.mult S.inv S.one a).2.contains x)

/-- **The inverse of a normal form is an `inv` node**: it has a numerator and no denominator. -/
def invNormal (a : GTerm TSig) : Bool :=
  !(gflat S.mult S.inv S.one a).1.isEmpty && (gflat S.mult S.inv S.one a).2.isEmpty

/-- **The exponentiation of two normal forms is an `exp` node**: the base is no exponentiation
and not `DH-neutral`, the exponent is not `one`. -/
def expNormal (b x : GTerm TSig) : Bool :=
  !isExp S b && decide (b ≠ .func S.neutral []) && decide (x ≠ .func S.one [])

/-- Tamarin's ↓-normal instances of the construction rules of the DH group. -/
@[noinline] def normalApp (g : TSig.FunSym) (args : List (GTerm TSig)) : Bool :=
  match args with
  | [a, b] => if g = S.mult then multNormal S a b else if g = S.exp then expNormal S a b else true
  | [a] => if g = S.inv then invNormal S a else true
  | _ => true

/-- The deconstruction rules Tamarin has a variant for: at the base of `exp`, of an
exponentiation; at `inv`, of an inverse. -/
@[noinline] def admits (g : TSig.FunSym) (i : Nat) (t : GTerm TSig) (_keys : List (GTerm TSig)) : Bool :=
  i == 0 && ((decide (g = S.exp) && isExp S t) || (decide (g = S.inv) && isInv S t))

end Tests

/-- **The tests of normal deduction under Diffie–Hellman**, for the theory symbols `inT`. -/
def deduction (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) :
    TheoryDeduction Sig where
  inT := inT
  normalApp := normalApp S
  admits := admits S
  notFollows := TheoryDeduction.notItself [S.exp]

/-! ## The shapes of patterns -/

/-- **What the normal form of every instance of a pattern is known to be**: a term off the
theory's layer (a fresh name, a constant, an application of a constructor outside the theory),
an exponentiation, an inverse, `one`, `DH-neutral`, or nothing. -/
inductive PatternShape where
  | offLayer | exp | inv | one | neutral | unknown
  deriving DecidableEq

namespace PatternShape

/-- A shape of terms that are no exponentiation. -/
def noExp : PatternShape → Bool
  | .offLayer | .inv | .one | .neutral => true
  | _ => false

/-- A shape of terms that are no inverse. -/
def noInv : PatternShape → Bool
  | .offLayer | .exp | .one | .neutral => true
  | _ => false

/-- A shape of terms that are no product: every shape that says something. -/
def noMult : PatternShape → Bool
  | .unknown => false
  | _ => true

end PatternShape

section Shapes

variable (S : Symbols Sig.toGTermSignature) (inT : Sig.FunSym → Bool) (T : GTheory Sig)

/-- **The shape of a pattern**, with the test `sorted` of the terms a context sorts: off the
layer where normal construction's test says so (`offLayerPattern`), which it says of every
name; an exponentiation or an inverse of patterns off the layer, which nothing rewrites;
the two constants.  Any other application of a symbol of the DH group may normalize to
anything. -/
def patternShape (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) : PatternShape :=
  if offLayerPattern inT T sorted p then .offLayer
  else match p with
    | .func g [b, x] =>
        if decide (g = S.exp) && offLayerPattern inT T sorted b && offLayerPattern inT T sorted x
        then .exp else .unknown
    | .func g [a] =>
        if decide (g = S.inv) && offLayerPattern inT T sorted a then .inv else .unknown
    | .func g [] =>
        if g = S.one then .one else if g = S.neutral then .neutral else .unknown
    | _ => .unknown

/-- **The base under the exponentiations at the root of a pattern**: `c` for
`exp(exp(c, x), k)`. -/
def towerBase : Sig.GTermPattern → Sig.GTermPattern
  | .func g [b, x] => if g = S.exp then towerBase b else .func g [b, x]
  | p => p

/-! ## The tests -/

/-- **The deconstruction rule of `g` at position `i` has no admitted instance**: every rule but
the one at the base of `exp` and the one at `inv`. -/
@[noinline] def neverAdmits (g : Sig.FunSym) (i : Nat) : Bool :=
  !(i == 0 && (decide (g = S.exp) || decide (g = S.inv)))

/-- **No instance of the pattern is admitted as the `KD` premise of `d_g_i`**: under `d_exp_0`
its normal forms are no exponentiation; under `d_inv_0` they are no inverse, by their shape or
because the pattern is a tower of exponentiations over a base off the layer. -/
@[noinline] def unadmitted (g : Sig.FunSym) (i : Nat) (sorted : Sig.GTermPattern → Bool)
    (p : Sig.GTermPattern) : Bool :=
  i == 0 &&
    ((decide (g = S.exp) && (patternShape S inT T sorted p).noExp) ||
      (decide (g = S.inv) && ((patternShape S inT T sorted p).noInv ||
        offLayerPattern inT T sorted (towerBase S p))))

/-- **No instance of the application of `g` to the patterns is a normal application**: an
exponentiation of an exponentiation or of `DH-neutral`, or to the exponent `one`; a product with
`one`; an inverse of an inverse or of `one`. -/
@[noinline] def cancels (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (ps : List Sig.GTermPattern) :
    Bool :=
  match ps with
  | [a, b] =>
      if g = S.exp then
        decide (patternShape S inT T sorted a = .exp) ||
          decide (patternShape S inT T sorted a = .neutral) ||
          decide (patternShape S inT T sorted b = .one)
      else if g = S.mult then
        decide (patternShape S inT T sorted a = .one) ||
          decide (patternShape S inT T sorted b = .one)
      else false
  | [a] =>
      if g = S.inv then
        decide (patternShape S inT T sorted a = .inv) ||
          decide (patternShape S inT T sorted a = .one)
      else false
  | _ => false

/-- **No instance of the pattern is the normal form of a normal application of `g`**: a normal
exponentiation is an exponentiation, a normal product a product, a normal inverse an inverse,
and the pattern's normal forms are none. -/
@[noinline] def cancelsTo (g : Sig.FunSym) (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) :
    Bool :=
  if g = S.exp then (patternShape S inT T sorted p).noExp
  else if g = S.mult then (patternShape S inT T sorted p).noMult
  else if g = S.inv then (patternShape S inT T sorted p).noInv
  else false

end Shapes

/-! ## The table of heads -/

/-- **The table of heads of the DH group**: every argument is open but the exponent of a binary
`exp`; `exp` makes `exp`, `mult` and `inv` make `mult`, `inv` and `one`, `one` and `DH-neutral`
make themselves, and any other symbol any head. -/
def heads (S : Symbols TSig) : HeadTable TSig where
  opn f i n := !(decide (f = S.exp) && i == 1 && n == 2)
  made f g :=
    if f = S.exp then decide (g = S.exp)
    else if f = S.mult ∨ f = S.inv then decide (g = S.mult ∨ g = S.inv ∨ g = S.one)
    else if f = S.one then decide (g = S.one)
    else if f = S.neutral then decide (g = S.neutral)
    else true

/-! ## The forbidden exponentiation -/

/-- The group of exponents at the symbols. -/
abbrev exponentGroup (S : Symbols Sig.toGTermSignature) : SymbolGroup Sig.toGTermSignature :=
  ⟨S.mult, some S.inv, S.one, []⟩

/-- **A forbidden exponentiation, read off a node**: the node is of `d_exp_0`, its conclusion,
after the context's definitions and normalized, is `g^c` with `g` a public name, every atom
written in `c` is an atom in every instance, and each with a non-zero count survives, as the
product split reads it, in the exponent the node reads as `KU`. -/
def forbiddenExpNode (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature)
    (inT : Sig.FunSym → Bool) (ctx : Ctx Sig) (n : Node Sig) : Bool :=
  decide (theoryDeconstruction? inT n.rule.rule = some (S.exp, 0)) &&
    match resolveNorm registry.theory (ctxDefs registry.theory ctx)
        (.func S.exp [n.σ ⟨0⟩, n.σ ⟨1⟩]) with
    | .func f [.const _, cp] =>
        decide (f = S.exp) && patternAtomsOk registry (exponentGroup S) ctx cp &&
          ((exponentGroup S).atomsP cp).all fun q =>
            decide (patCoeff (exponentGroup S) q cp = 0) ||
              (splitPatternAtoms registry (exponentGroup S) ctx
                (resolveNorm registry.theory (ctxDefs registry.theory ctx) (n.σ ⟨1⟩))).contains q
    | _ => false

/-- **The check of the forbidden exponentiation**: the context has a node of a forbidden
exponentiation (`forbiddenExpNode`). -/
@[noinline] def forbiddenExpCheck (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature)
    (inT : Sig.FunSym → Bool) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .node _ n => forbiddenExpNode registry S inT ctx n
    | _ => false

end Tamalean.Engine.Theories.DHGroup
