module

public import Tamalean.Engine.Theory.Theory

/-!
# The heads a normal form may have

A pattern of a context stands for the normal forms of its instances, and an application of a
symbol of the theory to open terms may normalize to many things: under Diffie–Hellman,
`exp(?b, ?k)` normalizes to the value of `?b` when `?k` is `one`, and `mult(?a, ?b)` to an
exponentiation when `?b` is `one`.  Which heads are possible depends on the theory, and is
decided here by heads and positions, without normalizing anything: a closer that compares heads
must stay cheap for the kernel, and the normal form of a Diffie–Hellman term is not.

A carrier's **table of heads** (`HeadTable`) says two things about its normalizer:

* `opn f i n`: argument `i` of an application of `f` to `n` arguments is **open**: a subterm of
  its normal form there may surface in the normal form of the application.  Under
  Diffie–Hellman every argument is open except the exponent of `exp`, from which nothing is
  extracted.
* `made f g`: normalizing an application of `f` may itself put an application of `g` at an
  open position of the result: under Diffie–Hellman, `exp` makes `exp`, `mult` and `inv` make
  `mult`, `inv` and `one`.

Its law (`HeadTable.Law`, proved per carrier in `HeadsSound.lean` and for Diffie–Hellman in
`Metatheory/Theories/DHGroup/Heads.lean`) is that at a symbol at which the carrier is not argument-wise, an
application at an open position of the normal form is made by the symbol, or sits at an open
position of the normal form of an open argument.  At an argument-wise symbol the normal form is
the symbol applied to the normal forms of the arguments (`GTheory.argwise`), and no table is
needed.

From the table, three Booleans, each sound under every valuation that gives the metavariables
`atoms` names or public constants:

* `mayOpen T H atoms g p`: the normal form of `p`'s instance may have an application of `g` at
  an open position;
* `mayHead T H atoms g p`: the normal form of `p`'s instance may have the root `g`.
  `Refutation.Checker.mayBeHeaded` (`SortedClash.lean`) answers the same question with no table
  of heads, from the alien-head law and the carrier's tables of variants (`tableMayHead`), so it
  accepts every head at a symbol of the theory whose table does not rule it out;
* `chainMayReach T H atoms o g`: a chain of deconstruction steps from `KD` of `o`'s instance
  may end at an application of `g`.  Tamarin's `possibleRootSyms`, which its contradiction
  `hasImpossibleChain` reads (`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs`).
  It is `mayOpen`: under Diffie–Hellman with normal deduction a chain ends at a term at an open
  position of its start, or at an exponentiation of the base of one
  (`DHGroup.chainEnd_of_deconPath`).

And the check of a rule that a chain reads (`openSubB`): the term it concludes is a proper
sub-pattern of the term it reads as `KD`, reached through argument-wise symbols and open
positions of the table.  The impossible-chain closer reads it for every deconstruction rule of a
registry (`chainSubtermsB`, `ImpossibleChain.lean`), and Diffie–Hellman's check of a registry
for every destruction of the model (`DHGroup.chainReadersB`).

The proofs are in `Metatheory/Proof/Constraints/HeadsSound.lean`, and those about `openSubB` in
`Metatheory/Proof/Constraints/ImpossibleChainSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- **A carrier's table of heads**: which arguments of an application are open, and which heads
normalizing an application of a symbol may make. -/
structure HeadTable (TSig : GTermSignature) where
  /-- Argument `i` of an application of the symbol to `n` arguments is open. -/
  opn : TSig.FunSym → Nat → Nat → Bool
  /-- Normalizing an application of the first symbol may make an application of the second at
  an open position of the result. -/
  made : TSig.FunSym → TSig.FunSym → Bool

/-- The table that rules nothing out: every argument open, every head possible.  It is the
table of a carrier that is argument-wise at every symbol, such as the free carrier. -/
def HeadTable.all (TSig : GTermSignature) : HeadTable TSig where
  opn _ _ _ := true
  made _ _ := true

end Tamalean.Engine

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

variable (T : GTheory Sig) (H : HeadTable Sig.toGTermSignature)

/-- The heads at the root of the normal form of an application of `f` that do not come from an
argument: `f` itself where the carrier is argument-wise, else what the table says `f` makes. -/
def rootHead (f g : Sig.FunSym) : Bool :=
  if T.argwise f then decide (f = g) else H.made f g

/-! ## Ground terms -/

mutual

/-- The normal form of the term may have an application of `g` at an open position. -/
def mayOpenT (g : Sig.FunSym) : Sig.GTerm → Bool
  | .fresh _ => false
  | .const _ => false
  | .func f args => rootHead T H f g || mayOpenArgsT g f args.length 0 args

/-- `mayOpenT` at an open argument of an application of `f` to `n` arguments, the first of
the list being argument `i`. -/
def mayOpenArgsT (g f : Sig.FunSym) (n : Nat) : Nat → List Sig.GTerm → Bool
  | _, [] => false
  | i, a :: as => (H.opn f i n && mayOpenT g a) || mayOpenArgsT g f n (i + 1) as

end

/-- The normal form of the term may have the root `g`. -/
def mayHeadT (g : Sig.FunSym) : Sig.GTerm → Bool
  | .fresh _ => false
  | .const _ => false
  | .func f args =>
      if T.argwise f then decide (f = g)
      else H.made f g || mayOpenArgsT T H g f args.length 0 args

/-! ## Patterns -/

mutual

/-- The normal form of an instance of the pattern may have an application of `g` at an open
position, given that the metavariables in `atoms` denote atoms. -/
def mayOpen (atoms : List TermMetaId) (g : Sig.FunSym) : Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .fresh _ | .const _ => false
  | .func f args => rootHead T H f g || mayOpenArgs atoms g f args.length 0 args

/-- `mayOpen` at an open argument of an application of `f` to `n` arguments, the first of the
list being argument `i`. -/
def mayOpenArgs (atoms : List TermMetaId) (g f : Sig.FunSym) (n : Nat) :
    Nat → List Sig.GTermPattern → Bool
  | _, [] => false
  | i, p :: ps => (H.opn f i n && mayOpen atoms g p) || mayOpenArgs atoms g f n (i + 1) ps

end

/-- **The normal form of an instance of the pattern may have the root `g`**, given that the
metavariables in `atoms` denote atoms.  Decided by heads and positions. -/
def mayHead (atoms : List TermMetaId) (g : Sig.FunSym) : Sig.GTermPattern → Bool
  | .metaVar m => !atoms.contains m
  | .fresh _ | .const _ => false
  | .func f args =>
      if T.argwise f then decide (f = g)
      else H.made f g || mayOpenArgs T H atoms g f args.length 0 args

/-- **A chain of deconstruction steps from `KD` of an instance of `o` may end at an application
of `g`**: Tamarin's `possibleRootSyms`.  An application at an open position of the start, which
under Diffie–Hellman's table holds every exponentiation a chain may conclude
(`DHGroup.chainMayReach_sound`), and over a registry whose deconstructions conclude open
subterms every term a chain concludes (`chainLaw_of_subterms`). -/
def chainMayReach (atoms : List TermMetaId) (o : Sig.GTermPattern) (g : Sig.FunSym) : Bool :=
  mayOpen T H atoms g o

/-! ## Rules that conclude an open subterm -/

variable (argwise : Sig.FunSym → Bool)

mutual

/-- `ρ` is a proper sub-pattern of the pattern, reached through argument-wise symbols and open
positions of the table. -/
def openSubB (ρ : Sig.GTermPattern) : Sig.GTermPattern → Bool
  | .metaVar _ => false
  | .fresh _ | .const _ => false
  | .func f cs => argwise f && openSubArgsB ρ f cs.length 0 cs

/-- `openSubB` at an open argument of an application of `f` to `n` arguments, the first of the
list being argument `i`. -/
def openSubArgsB (ρ : Sig.GTermPattern) (f : Sig.FunSym) (n : Nat) :
    Nat → List Sig.GTermPattern → Bool
  | _, [] => false
  | i, c :: cs =>
      (H.opn f i n && (decide (c = ρ) || openSubB ρ c)) || openSubArgsB ρ f n (i + 1) cs

end

end Tamalean.Engine.Refutation.Checker
