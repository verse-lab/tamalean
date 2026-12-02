module

public import Tamalean.Engine.Theory.Clash
import Tamalean.Engine.Theory.ClashGated
import Tamalean.Engine.Theory.ACNormalize
import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Theory.FreshSubst
public import Tamalean.Engine.Theory.Variants
public import Tamalean.Engine.Theory.Groups

/-!
# A protocol's equational theory, as the semantics will consume it

The carrier for the modulo-E work, built so that **a protocol declaring no theory pays
nothing** — in reduction time and in proof obligations alike.

The fact and action normalizers are *fields with `fun x => x` defaults*, not values
derived from `normTerm` by mapping over arguments.  That is the whole design decision.
Deriving them would make them non-definitional at the identity, because
`List.map id args = args` is a theorem and not `rfl`, and a rewrite obligation would
then sit in front of every generic lemma about steps even for the free theory.  As
fields they *are* definitionally the identity — `GFactPattern.evalT_free` is `rfl` —
while `normFact_eq` / `normAction_eq` keep them honest against `normTerm`.

(Concrete goals were never at risk either way: `List.map id` on a literal list computes,
so `decide`/`rfl` facts about concrete traces are unaffected.  It is the generic lemmas
that this protects.)

`GTheory.free` is the default.  `GTheory.ofACSpec` installs the certified AC
spine normalizer for any `AC.ACSpec`; `GTheory.ofNormalizer` / `ofNormalizerWeak` accept
any certified user normalizer.  Concrete equational theories (DH, xor, multiset) are
instances of these constructors and live in a separate theory library, which imports
this one and is never imported by it; for example the multiset carrier is
`ofACSpec (AC.acSpec₁ mun)`.

The operational semantics wires this carrier into `GStep.premise` / `.label` /
`.conclusion`; valid transitions require the step and registry to use the same theory.
Consequently every observable fact and action in a valid trace, and every fact in its
reachable states, is normalized.  (`GStep.valuation` is retained as the rule-instance
witness; it is not an observable state or label payload.)  Boundary APIs normalize
queries before membership, and formula/constraint equality compares normal forms, so
reasoning modulo the theory reduces to ordinary syntactic reasoning over canonical
terms.

The exception is valuation recovery by syntactic pattern matching.  That free-algebra
argument is unsound for non-trivial theories, so what relies on it reads
`constructorStructural` and `argwise` to decide where it *is* sound: the gates of the
certificate checks (`CertCheck.lean`), the decomposition of an equation (`sharpTermGate`),
and the unification of a new node with its goal, which decomposes an equation of two
applications only at such a symbol (`GTheory.splitsAt`, `NodeBinding.lean`) and binds a
rule's parameter under every theory.  Theory-aware reductions use normalized evaluation,
normalized argument equations, and `clashTerm` instead.

The proofs about these definitions are in `TheorySound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Applying a term normalizer to a fact or an action -/

def GFact.mapTerms (nrm : Sig.GTerm → Sig.GTerm) : GFact Sig → GFact Sig
  | .In t => .In (nrm t)
  | .Out t => .Out (nrm t)
  | .Fr t => .Fr (nrm t)
  | .KD t => .KD (nrm t)
  | .KU t => .KU (nrm t)
  | .ProtoFact s args => .ProtoFact s (args.map nrm)

def GAction.mapTerms (nrm : Sig.GTerm → Sig.GTerm) : GAction Sig → GAction Sig
  | .Fresh t => .Fresh (nrm t)
  | .K t => .K (nrm t)
  | .KU t => .KU (nrm t)
  | .ProtoAction a args => .ProtoAction a (args.map nrm)

/-! A universally sound fallback clash test.  Without any algebra-specific
shape laws, only two closed terms can safely be separated by normalization;
open structured patterns conservatively return `false`. -/

def GTermPattern.clashNormalized (nrm : GTerm TSig → GTerm TSig) :
    GTermPattern TSig → GTermPattern TSig → Bool
  | .fresh n, .fresh m => decide (nrm (.fresh n) ≠ nrm (.fresh m))
  | .fresh n, .const c => decide (nrm (.fresh n) ≠ nrm (.const c))
  | .const c, .fresh m => decide (nrm (.const c) ≠ nrm (.fresh m))
  | .const c, .const d => decide (nrm (.const c) ≠ nrm (.const d))
  | _, _ => false

/-! ## The theory carrier -/

/-- The **strong** freshness law: normalizing a function application never yields a fresh
name.  Holds for the free theory and pure AC, but is falsified by every unit law
(`x ⊕ 0 = x` at `x := ~n`) and every destructor equation (`extract(sign(m,k)) = m`). -/
def NormFuncNotFresh {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args, ¬ (nrm (.func f args)).IsFresh

/-- The **weak** freshness law every theory satisfies: normalization may EXPOSE a fresh atom
already present in an argument; it never INVENTS one. -/
def NormFreshOccurs {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args n, nrm (.func f args) = .fresh n → ∃ a ∈ args, (GTerm.fresh n).IsSubterm (nrm a)

/-- **The subterm freshness law.**  A fresh atom occurring in the normal form of an
application occurs in the normal form of one of its arguments: normalization may *expose*
or *move* a fresh atom, never *invent* one.  Generalizes `NormFreshOccurs` from "the result
is `~n`" to "`~n` occurs in the result". -/
def NormFreshSubterm {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args n, (GTerm.fresh n).IsSubterm (nrm (.func f args)) →
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm (nrm a)

/-- **The public-name subterm law**: a public name occurring in the normal form of an application
occurs in the normal form of one of its arguments.  The counterpart of `NormFreshSubterm`. -/
def NormConstSubterm {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args c, (GTerm.const c).IsSubterm (nrm (.func f args)) →
    ∃ a ∈ args, (GTerm.const c).IsSubterm (nrm a)

/-- The weak law, generalized from fresh atoms to every **alien-headed** result.  Applying
a symbol *of the theory* (`inTheory f = true`) never produces a term headed by a symbol
*outside* it unless that term already sat inside an argument: rewrite rules mention only
the theory's own symbols and variables, so an alien head can only come from an argument.

This is what a `KU` source analysis needs once the theory has collapse rules.  With
`exp(x, one) = x`, or `(h(a) ⊕ k) ⊕ k = h(a)`, a construction step headed by a theory
symbol can conclude `KU(h(a))`; this law says the only way is that `h(a)` was a subterm of
a premise.  A proof obligation, discharged per theory. -/
def NormOpaqueOccurs {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig)
    (inTheory : TSig.FunSym → Bool) : Prop :=
  ∀ f args, inTheory f = true → ∀ g bs, nrm (.func f args) = .func g bs →
    inTheory g = false → ∃ a ∈ args, (GTerm.func g bs).IsSubterm (nrm a)

/-- **The subterm law**: a subterm of a normal form is a normal form.  It holds of every
normalizer that rewrites to irreducible terms; a normalizing constructor that sends canonical
arguments to a canonical result has it (`Normalization.isNormalized_of_subterm`, from
`TopCanon`), and so do the theories built from one. -/
def SubtermNormal {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ t u : GTerm TSig, nrm t = t → u.IsSubterm t → nrm u = u

/-- **The laws of an AC canonicalization** `ac` of the normalizer `nrm`: the part of the
normalizer that flattens and sorts the applications of the theory's associative-commutative
symbols, and rewrites nothing else (`AC.acNorm` of the theory's AC declarations).

* `head`: it keeps the root symbol of every application.  Flattening and sorting an application
  of an AC symbol rebuild an application of that symbol: its bag has at least two factors.
* `normal`: every normal form is its own canonical arrangement.  A normal form is already
  flattened and sorted, as Tamarin's normal forms are (its terms keep AC applications flattened
  and sorted, `fAppAC`); a rewrite theory says so as `RTheory.acNormal`.

With them, "the instance's normal form is its canonical arrangement" is a normal-form condition
that ignores the order and the bracketing of the factors (`Refutation.Checker.IrreducibleAC`):
an application under it has a normal form headed by its symbol, and an irreducible term meets
it. -/
structure ACCanonical {TSig : GTermSignature} (nrm ac : GTerm TSig → GTerm TSig) : Prop where
  head : ∀ (f : TSig.FunSym) (args : List (GTerm TSig)), ∃ bs, ac (.func f args) = .func f bs
  normal : ∀ t, ac (nrm t) = nrm t

/-- A protocol's equational theory, as the semantics will consume it.

The fact and action normalizers are **fields, not derived**, on purpose.  Deriving them
from `normTerm` by `mapTerms` would make them non-definitional at the identity
(`List.map id args = args` is a theorem, not `rfl`), which would put a rewrite in front
of every generic lemma about steps even for protocols that declare no theory.  As
fields with `fun x => x` defaults they *are* definitionally the identity; the coherence
obligations keep them honest. -/
structure GTheory (Sig : GProtocolSignature) where
  normTerm : Sig.GTerm → Sig.GTerm := fun t => t
  normFact : GFact Sig → GFact Sig := fun f => f
  normAction : GAction Sig → GAction Sig := fun a => a
  /-- Normalization is a projection onto normal forms. -/
  normTerm_idempotent : ∀ t, normTerm (normTerm t) = normTerm t := by
    intro t; rfl
  /-- Normalization may expose a fresh atom already present in an argument, but
  never invents one.  (The weak law; every equational theory satisfies it.) -/
  normFreshOccurs : NormFreshOccurs normTerm := by
    intro f args n h; simp at h
  /-- The normalizer never collapses a constructor to a fresh atom.  Unlocks closer
  disjuncts 4 and 7 and the attacker's constructor-freshness argument. -/
  freshSafe : Bool := false
  freshSafe_sound : freshSafe = true → NormFuncNotFresh normTerm := by
    intro h; simp at h
  /-- The normalizer invents no name: a fresh or a public name in the normal form of an application
  is in the normal form of an argument (`NormFreshSubterm`, `NormConstSubterm`).  The equational
  theories prove it, their equations mentioning no fresh name, where no ground equation has a
  public name for its right-hand side; a carrier that has it says so here, and the checker's
  substitution then writes a constraint it changes only below symbols at which the carrier
  normalizes argument-wise without renormalizing it (`Constraint.substituteNormal`). -/
  namesKept : Bool := false
  namesKept_sound : namesKept = true → NormFreshSubterm normTerm ∧ NormConstSubterm normTerm := by
    intro h; simp at h
  /-- Equality of normalized arguments is a congruence for function
  application.  This is the exact law needed to rewrite a subterm modulo the
  equational theory while keeping the surrounding term well-defined. -/
  normFunc_congr : ∀ f as bs, as.map normTerm = bs.map normTerm →
    normTerm (.func f as) = normTerm (.func f bs)
  normFact_eq : ∀ f, normFact f = f.mapTerms normTerm := by
    intro f; cases f <;> simp [GFact.mapTerms]
  normAction_eq : ∀ a, normAction a = a.mapTerms normTerm := by
    intro a; cases a <;> simp [GAction.mapTerms]
  /-- **The conditional law.**  Normalization fixes the atoms and is argument-wise at every
  non-destructor symbol.  Two consequences the checker lives on: it is the *identity* on
  destructor-free terms, and — by the trace invariant (`DestructorFree.lean`) — every term
  the checker ever sees is destructor-free.  This is what the reduction gates really ask for.
  A destructor layer over a free base sets it `true`; an AC carrier cannot (`pair(b,a)`
  reorders).

  Stated inline rather than as `GTheory.ConstructorStructural`, which is downstream. -/
  constructorStructural : Bool := false
  constructorStructural_sound : constructorStructural = true →
      (∀ n, normTerm (.fresh n) = .fresh n)
        ∧ (∀ c, normTerm (.const c) = .const c)
        ∧ (∀ f : Sig.FunSym, Sig.isDestructor f = false → ∀ args : List Sig.GTerm,
            normTerm (.func f args) = .func f (args.map normTerm)) := by
    intro h
    simp at h
  /-- **The argument-wise gate.**  The symbols at which normalization commutes with the
  arguments.  This is what the pattern-local gates and the unification of a new node with
  its goal read, so a carrier that admits its constructors here has its equations decomposed
  at them without having to claim that normalization is the identity.  The free theory
  admits every symbol; an AC carrier
  admits everything outside its declared symbols; a rewrite carrier admits its opaque
  symbols.  Defaults to admitting nothing, which asks the carrier for nothing.

  Stated inline rather than as `GTheory.ArgwiseFuncs`, which is downstream. -/
  argwise : Sig.FunSym → Bool := fun _ => false
  argwise_sound : ∀ f : Sig.FunSym, argwise f = true → ∀ args : List Sig.GTerm,
      normTerm (.func f args) = .func f (args.map normTerm) := by
    intro f h
    simp at h
  /-- Algebra-aware term non-coincidence.  A user-supplied normalizer gets the
  closed-term fallback automatically; theories can install a stronger verified
  test (as the AC carrier `ofACSpec` does). -/
  clashTerm : Sig.GTermPattern → Sig.GTermPattern → Bool :=
    GTermPattern.clashNormalized normTerm
  clashTerm_sound : ∀ {p q}, clashTerm p q = true → ∀ tv tv',
      normTerm (p.eval tv) ≠ normTerm (q.eval tv')
  /-- **The open-comparison law.**  Equality of normal forms survives putting terms back in
  for fresh atoms (`Normalization.FreshSubstStable`), so two *open* terms may be compared by
  normalizing encodings in which each metavariable is a reserved fresh atom
  (`Refutation.Checker.openEq`).  Every faithful carrier for fresh-free equations satisfies it
  (`Normalization.IsNormalizingFor.freshSubstStable`), and Tamarin's equations never mention a
  fresh name.  The default proves it for the identity normalizer. -/
  freshSubstStable : Normalization.FreshSubstStable normTerm := by
    exact Normalization.freshSubstStable_id
  /-- Normalization fixes atoms, as every `norm`-built carrier does, so an encoding atom stays
  an atom (`Refutation.Checker.openSortClash`).  The default proves it for the identity
  normalizer. -/
  atomsFixed : (∀ n, normTerm (.fresh n) = .fresh n) ∧ ∀ c, normTerm (.const c) = .const c := by
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  /-- **The subterm law** (`SubtermNormal`): a subterm of a normal form is a normal form.  With
  it, a normal-form condition on an application says that every argument's value is a normal
  form, which the renaming of a source table's case at a use reads
  (`Refutation.Checker.Constraint.renameSafe`).  The default proves it for the identity
  normalizer. -/
  subtermNormal : SubtermNormal normTerm := by
    intro _ _ _ _
    rfl
  /-- **The AC canonicalization**: the part of the normalizer that flattens and sorts the
  applications of the theory's associative-commutative symbols (Diffie–Hellman's `mult`, xor's
  `⊕`) and rewrites nothing else.  A normal-form condition up to the arrangement of the factors
  reads it (`Refutation.Checker.Constraint.irreducibleAC`): the instance's normal form is its
  canonical arrangement.  A rewrite theory's is the AC engine at its AC declarations
  (`AC.acNorm`).  Defaults to the identity, for a carrier without AC symbols, where that
  condition says what `irreducible` says. -/
  acCanon : Sig.GTerm → Sig.GTerm := fun t => t
  /-- **The AC law** (`ACCanonical`): the AC canonicalization keeps the root symbol of every
  application, and every normal form is its own canonical arrangement.  The default proves it for
  the identity. -/
  acCanon_law : ACCanonical normTerm acCanon := by
    exact ⟨fun _ args => ⟨args, rfl⟩, fun _ => rfl⟩
  /-- **The alien-head law.**  The symbols foreign to the theory: normalization at a symbol
  that is not foreign yields a foreign-headed result only by exposing a subterm of a
  normalized argument (`NormOpaqueOccurs`).  With it, the checker can rule out that a theory
  term over atoms equals, say, a signature (`Refutation.Checker.sortedClash`).  Defaults to
  "every symbol is foreign", for which the law says nothing and asks the carrier for
  nothing. -/
  alienOpaque : Sig.FunSym → Bool := fun _ => true
  alienOpaque_sound : NormOpaqueOccurs normTerm (fun f => !alienOpaque f) := by
    intro f _ hf
    simp at hf
  /-- **The variants of symbols.**  The tables of variants the carrier has two laws for: for each
  such symbol, the cases an application to normal forms normalizes by (`SymbolVariants.Cover`),
  and a case that does not keep the application rewrites it (`SymbolVariants.Rewrites`).  The
  checker splits an equation whose side is an application of such a symbol on its cases
  (`Reduction.variants`).  Defaults to none, which asks the carrier for nothing. -/
  variants : List (SymbolVariants Sig.toGTermSignature) := []
  variants_sound : ∀ V ∈ variants, V.Cover normTerm ∧ V.Rewrites normTerm := by
    intro V h
    cases h
  /-- **The groups at symbols.**  The groups the carrier has two laws for: for each, its
  operation, its inverse and its unit satisfy the group's equations (`SymbolGroup.Law`), and the
  degrees of its normal forms add up (`SymbolGroup.DegreeLaw`).  The checker solves an equation
  in such a group for a metavariable that occurs in it once, with coefficient `1` or `-1`
  (`Reduction.solveFor`).  Defaults to none, which asks the carrier for nothing. -/
  groups : List (SymbolGroup Sig.toGTermSignature) := []
  groups_sound : ∀ G ∈ groups, G.Law normTerm ∧ G.DegreeLaw normTerm := by
    intro G h
    cases h
  /-- **The torsion-free groups**, among those it records: the groups the carrier has
  torsion-freeness for (`SymbolGroup.TorsionFree`), where an equation `zᵍ = dᵍ` has the one
  solution `z = d`.  No move reads it yet.  Defaults to none.  A layer of further equations does
  not keep torsion-freeness in general, as it keeps the law; the frontend's destructor and ground
  layers
  keep it for a group whose operation and unit have no rule of theirs
  (`destrTop_torsionFree`). -/
  torsionFree : SymbolGroup Sig.toGTermSignature → Bool := fun _ => false
  torsionFree_sound : ∀ G ∈ groups, torsionFree G = true → G.TorsionFree normTerm := by
    intro _ _ h
    simp at h
  /-- **The commutative symbols.**  The symbols at which the carrier normalizes an application
  to two arguments as the one to the same arguments swapped (Diffie–Hellman's `mult`, xor's
  `⊕`).  At such a symbol the attacker's deconstruction rule at the second argument does what
  the one at the first does, which a redundancy criterion reads (`CommutativeDeconstruction`).
  Defaults to none, which asks the carrier for nothing. -/
  commutative : List Sig.FunSym := []
  commutative_sound : ∀ f ∈ commutative, ∀ a b : Sig.GTerm,
      normTerm (.func f [a, b]) = normTerm (.func f [b, a]) := by
    intro f h
    cases h

namespace GTheory

/-- **The free theory**: no equations, every normalizer definitionally the identity. -/
def free (Sig : GProtocolSignature) : GTheory Sig where
  freshSafe := true
  freshSafe_sound := fun _ => by intro f args; simp [GTerm.IsFresh]
  normFunc_congr := by simp_all
  constructorStructural := true
  constructorStructural_sound := fun _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ args => by simp⟩
  argwise := fun _ => true
  argwise_sound := fun _ _ _ => by simp
  clashTerm := GTermPattern.clash
  clashTerm_sound := by
    intro p q h tv tv'
    exact GTermPattern.clash_sound h tv tv'

/-- The theory satisfies the strong freshness law. -/
def FreshSafe (T : GTheory Sig) : Prop := NormFuncNotFresh T.normTerm

end GTheory

/-! ## Normalized evaluation -/

def GFactPattern.evalT (T : GTheory Sig) (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    GFact Sig := T.normFact (F.eval tv)

def GActionPattern.evalT (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : GAction Sig := T.normAction (A.eval tv)

def GTermPattern.evalT (T : GTheory Sig) (p : Sig.GTermPattern)
    (tv : Sig.TermValuation) : Sig.GTerm := T.normTerm (p.eval tv)

def GTheory.clashTermList (T : GTheory Sig) :
    List Sig.GTermPattern → List Sig.GTermPattern → Bool
  | p :: ps, q :: qs => T.clashTerm p q || T.clashTermList ps qs
  | _, _ => false

def GTheory.clashFact (T : GTheory Sig) :
    GFactPattern Sig → GFactPattern Sig → Bool
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b => T.clashTerm a b
  | .ProtoFact s as, .ProtoFact t bs =>
      decide (s ≠ t) || decide (as.length ≠ bs.length) || T.clashTermList as bs
  | _, _ => true

def GTheory.clashAction (T : GTheory Sig) :
    GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => T.clashTerm a b
  | .ProtoAction s as, .ProtoAction t bs =>
      decide (s ≠ t) || decide (as.length ≠ bs.length) || T.clashTermList as bs
  | _, _ => true

end Tamalean.Core
