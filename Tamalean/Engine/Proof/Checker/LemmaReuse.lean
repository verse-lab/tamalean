module

public import Tamalean.Engine.Proof.Checker.Instantiate
import Tamalean.Engine.Normalized.CarrierFaithful

/-!
# Reusing proved lemmas in a refutation

Tamarin's `[reuse]` lemmas are added to the constraint system of later proofs and
instantiated whenever an action matches their guard.  The guard is every action and every
equality among the conjuncts of the lemma's antecedent (`formulaToGuarded` in Tamarin's
`Guarded.hs`): an equality one side of which the actions fix binds the variables of its other
side, and one both sides of which are fixed must hold in the branch
(`Refutation.Search.guardedOf`, `Refutation.Search.matchEqGuards`).  Here a proved
trace-formula lemma becomes a `ReusableLemma`: its closed NNF.  Its certificate,
`ReusableLemma.Holds`, is that it holds on every valid trace; a lemma made from a proof
(`ReusableLemma.ofHolds`, `ofModuloHolds`) has it (`ofHolds_holds`, `ofModuloHolds_holds`), which
the tactics take; another lemma registers it as an instance of `CertifiedLemma`.  Seeding a lemma (`ReusableLemma.seed`,
which takes the certificate) adds it to a refutation's context as a formula constraint, with its variables moved above the context's (`shiftM`/`shiftT`), so that
instantiating it (`Reduction.instantiate`) can substitute the context's terms under its binders
without capture.  The search matches a guard as Tamarin does, also modulo the theory under a
carrier with AC or rewrite equations (`Refutation.Search.matchActModE`).  It takes each instance
once: it records the instances taken on a path, and takes only instances that add something the
context does not already hold.

`certify` seeds lemmas into the property's refutation, `certify_leaf` into the leaf it closes,
and `reuse` at any point of an interactive refutation.  A lemma that holds only on the traces some
criteria keep (`ReusableLemma.HoldsOn`, a lemma about `KU` proved over them, say) is seeded apart,
into refutations over those traces only: `certify … with_nonredundant [L]`, `certify_leaf …
with_nonredundant [L]`, `reuse_nonredundant [L]` (`ReusableLemma.seedOn`); never by
`certify_all_traces`.  A model registers the lemmas they seed
by default with a `DefaultLemmas` instance (none by default); `… with lemmas` passes them
explicitly instead.  A lemma the context already holds (a `reuse` before `certify_leaf`, say) is
not seeded again (`seededIn`).  The step-by-step tactics seed nothing.

A lemma proved under restrictions holds only on the traces they admit: it is not seeded, but
added to the restrictions of a goal whose restrictions contain its own
(`ReusableLemma.ofHoldsUnder`, `ofFullAttackerUnder`, `Core/NonRedundant/RestrictedReuse.lean`),
by `certify` and `certify_all_traces` on the statement, before they enter it.

The proofs about these definitions are in `LemmaReuseSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature}

/-- A closed lemma, ready to be seeded into a refutation: the data the tactics read.  Its
certificate is `ReusableLemma.Holds`. -/
structure ReusableLemma (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  /-- The lemma, in negation normal form. -/
  formula : NNFFormula Sig
  closed : formula.closed = true

/-- The ids of a formula's message and time binders. -/
def NNFFormula.binderIds : NNFFormula Sig → List Nat × List Nat
  | .tt | .ff | .atom _ _ => ([], [])
  | .and a b | .or a b => (a.binderIds.1 ++ b.binderIds.1, a.binderIds.2 ++ b.binderIds.2)
  | .allM _ x b | .exM _ x b => (x.val :: b.binderIds.1, b.binderIds.2)
  | .allT i b | .exT i b => (b.binderIds.1, i.val :: b.binderIds.2)

namespace ReusableLemma

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The formula seeded into a context: the lemma with its variables moved up by the offsets. -/
def seeded (L : ReusableLemma registry) (offM offT : Nat) : NNFFormula Sig :=
  L.formula.mapVars (shiftM offM) (shiftT offT)

/-- How far `φ`'s binders of one kind sit above `L`'s (`0` when either has none). -/
def binderOffset (ofL ofφ : List Nat) : Nat :=
  match ofL.min?, ofφ.min? with
  | some a, some b => b - a
  | _, _ => 0

/-- The formula `φ` is the lemma, seeded: the lemma with its variables moved up (`seeded`), at
the offsets `φ`'s binders show. -/
def seededAs (L : ReusableLemma registry) (φ : NNFFormula Sig) : Bool :=
  let (ms, ts) := L.formula.binderIds
  let (ms', ts') := φ.binderIds
  φ == L.seeded (binderOffset ms ms') (binderOffset ts ts')

/-- The lemma is already seeded in the context: a formula of the context is the lemma with its
variables moved up (`seededAs`).  Seeding it again would add nothing, so the tactics that seed
lemmas skip it. -/
def seededIn (L : ReusableLemma registry) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula φ => L.seededAs φ
    | _ => false

/-- **The seeded lemmas of a context**: its formulas that are one of `lemmas`, seeded
(`seededAs`).  They hold on every valid trace, whatever a leaf does with them, so the solved
check exempts them (`SolvedForm.firstFailure`). -/
def seededFormulas (lemmas : List (ReusableLemma registry)) (ctx : Ctx Sig) :
    List (NNFFormula Sig) :=
  ctx.filterMap fun c => match c with
    | .formula φ => if lemmas.any (·.seededAs φ) then some φ else none
    | _ => none

end ReusableLemma

/-- The lemmas `certify` and `certify_leaf` seed for a registry when no `with` clause gives them
(none unless a model registers some).  Each needs a certificate (`CertifiedLemma`) when it is
seeded. -/
class DefaultLemmas (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  lemmas : List (ReusableLemma registry)

instance (priority := low) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : DefaultLemmas registry := ⟨[]⟩

end Tamalean.Core
