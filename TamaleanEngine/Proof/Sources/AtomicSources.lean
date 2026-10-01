import TamaleanEngine.Proof.Sources.DerivedSources
import TamaleanEngine.Normalized.Freshness
import TamaleanEngine.Proof.Sources.SourceSets
import TamaleanEngine.Proof.Sources.ConsumeBridge
import TamaleanEngine.Syntax.Attacker

/-!
# Derived sources for **atomic** attacker facts

`DerivedSources` handles compound attacker facts; `Anchoring` handles the `KD` side of
self-anchored ones.  Both stop at an atomic term, because for a bare nonce the producers `pub`
and `gen_fresh` are genuine and cannot be excluded structurally.  This file closes the `KU`
half of that gap **generically**, so a protocol no longer writes its own honest-freshness
refinement.

## What replaces the missing sort

Tamarin states this source over a *fresh-sorted* query, `!KU(~t)`, and lists three cases —
`Coerce`, the protocol rule that emitted the nonce, and its own `fresh` rule.  We have no sorts,
so the fresh-sortedness has to come from the constraint context: `honestFreshSlot?` looks for a
slot that consumes `Fr t` under a rule the context records as *not* `gen_fresh`.

That guard buys more than sortedness — it also discharges Tamarin's third case up front. A
freshness resource is consumed once (`fresh_consumed_unique`), so if the context pins its
consumption to an honest rule, `gen_fresh` cannot have consumed it too, and the attacker cannot
have generated `t` himself.  `pub` goes by freshness, `kuApply` because a fresh atom is not a
function application.  One case survives: the coercion from `KD`.

Nothing here mentions a protocol.  The rule the context pins may be *any* registry rule other
than the attacker's generator.

The proofs about these definitions are in `AtomicSourcesSound.lean`.
-/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## The context guard -/

/-- Is this the attacker's own freshness generator?  Compared by rule **name**, which is sound
in the direction used below: different names imply different rules. -/
def isGenFreshRule (R : GLawfulProtocolRule Sig) : Bool :=
  decide (R.rule.name = (AttackerRules.genFresh Sig).rule.name)

/-- A context slot that consumes `Fr t` under a rule the context records, and that rule is not
`gen_fresh`.  This is the framework's stand-in for Tamarin's `~`-sorted query variable. -/
def honestFreshSlot? (t : Sig.GTermPattern) (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t && ctx.any (fun c' => match c' with
            | .ruleAt R slot' => decide (slot' = slot) && !isGenFreshRule R
            | _ => false) then
          some slot
        else none
    | _ => none).head?

/-! ## The generic source -/

/-- The single surviving case, guarded by the context. -/
def honestFreshKUAlternatives (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] }]

/-- The derived refinement for an atomic `KU` query. -/
def honestFreshKURefined (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hfs : registry.theory.FreshSafe) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t

/-- **The plug-in refinement.**  Matches any `KU` query; declines (falls back to raw sources)
unless the context pins the term to an honest freshness consumption. -/
def honestFreshKUSources (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined registry hstd hwf hfs t) }

/-! ## The alias-aware guard

The guard above compares the query pattern with the freshness pattern by *literal*
syntactic equality.  That is enough when one metavariable reaches both sides, and it is
exactly what fails in a real backward search: a producer split that cannot invert a
projection emits a `Constraint.eqTerm` instead of substituting, so the freshness
constraint sits on one metavariable and the `KU` query on another, joined only by a
**chain** of context equations.

In the signed-DH model the chain that pins a signing key is

    Fr(?21) … pk(?21) = pk(?20),  ?20 = ?14,  ?14 = ?7  … KU(?7)

— three links, and the first of them is a *congruence*: the equation the search recorded
is between two `pk` applications, not between the arguments.  `checkDecomposeTermEqReduction`
would peel it, but it is guarded by `Refutation.Checker.sharpTermGate`, which DH's carrier
fails at `pk`, so no reduction puts `?21 = ?20` into the context.  The closure below therefore
peels congruences itself, for the function symbols a `inj` flag marks — see
`HeadInjective` for the side condition that makes the peel sound, and why it cannot be
discharged generically.

Everything here is **additive**.  `honestFreshSlot?`, `honestFreshKURefined` and
`honestFreshKUSources` are untouched, because a guard that fires more often changes
`hasRefinement`, hence producer branch counts, hence every stored plan literal recorded
against them.  A protocol opts in by naming the aliased schema in its source list
instead; the two must not both appear, since a list holds at most one `KU` catch-all.

### Why a fuel parameter rather than a fixpoint

Plan acceptance is a kernel `decide` — see `NormalizationSpec`'s module docstring for the
same trade-off on the normalizer.  A well-founded recursion, whose equation lemmas are
proved rather than definitional, does not reduce in the kernel, so the closure is a
`Nat`-structural iteration run `ctx.length` times: one round per context constraint is
more than enough, since every link of a chain consumes a distinct constraint. -/

/-- **The side condition a congruence peel needs.**  For the symbols `inj` marks, two
same-headed applications with equal normal forms must have pairwise equal arguments —
congruence read backwards.

This is not derivable from `GTheory`'s interface, and it is genuinely false in general:
under DH, `exp(exp(g, x), y)` and `exp(exp(g, y), x)` normalize alike with different
arguments.  A protocol discharges it once for its own theory (for DH: every symbol but
`exp`, because `dhNorm` is argument-wise away from a binary exponentiation). -/
def HeadInjective (T : GTheory Sig) (inj : Sig.FunSym → Bool) : Prop :=
  ∀ f, inj f = true → ∀ as bs : List Sig.GTerm, as.length = bs.length →
    T.normTerm (.func f as) = T.normTerm (.func f bs) →
    ∀ p ∈ as.zip bs, T.normTerm p.1 = T.normTerm p.2

/-- The argument pairs a congruence peel exposes: empty unless both sides are
applications of one `inj`-marked symbol at equal arity. -/
def peelPairs (inj : Sig.FunSym → Bool) (a b : Sig.GTermPattern) :
    List (Sig.GTermPattern × Sig.GTermPattern) :=
  match a, b with
  | .func f as, .func g bs =>
      if f = g && inj f && as.length == bs.length then as.zip bs else []
  | _, _ => []

/-- **Every term pair the context forces equal**: its `mEq` constraints, plus the
argument pairs peeled off same-headed applications at `inj`-marked symbols. -/
def eqEdges (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) :
    List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.flatMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => (a, b) :: peelPairs inj a b
    | _ => []

/-- Terms one edge joins to `t`, in either orientation. -/
def eqNeighbors (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    List Sig.GTermPattern :=
  (eqEdges inj ctx).flatMap fun p =>
    (if p.1 = t then [p.2] else []) ++ (if p.2 = t then [p.1] else [])

/-- Add one term to an accumulator unless it is already present.  Keeping the
accumulator duplicate-free is what stops the iteration below from growing
exponentially in the number of rounds. -/
def eqInsert (acc : List Sig.GTermPattern) (u : Sig.GTermPattern) : List Sig.GTermPattern :=
  if acc.contains u then acc else u :: acc

/-- `eqInsert`, iterated over a list. -/
def eqInsertAll (acc : List Sig.GTermPattern) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => acc
  | u :: us => eqInsertAll (eqInsert acc u) us

/-- One round of closure: add every one-step neighbour of every term already collected.
`todo` is consumed structurally, so the recursion reduces in the kernel. -/
def eqExpandAux (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) (acc : List Sig.GTermPattern) :
    List Sig.GTermPattern → List Sig.GTermPattern
  | [] => acc
  | u :: us => eqExpandAux inj ctx (eqInsertAll acc (eqNeighbors inj u ctx)) us

/-- One round of closure. -/
def eqExpand (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) (acc : List Sig.GTermPattern) :
    List Sig.GTermPattern :=
  eqExpandAux inj ctx acc acc

/-- The rounds, bounded by a fuel parameter. -/
def eqClosureFuel (inj : Sig.FunSym → Bool) (ctx : Ctx Sig) :
    Nat → List Sig.GTermPattern → List Sig.GTermPattern
  | 0, acc => acc
  | n + 1, acc => eqClosureFuel inj ctx n (eqExpand inj ctx acc)

/-- Everything the context's equations join to `t`, up to chains of length
`ctx.length`. -/
def eqClosure (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    List Sig.GTermPattern :=
  eqClosureFuel inj ctx ctx.length [t]

/-- **The decidable alias test**: are `t` and `t'` joined by the reflexive–symmetric–
transitive closure of the context's term equations (and, at `inj`-marked symbols, their
congruence peels)? -/
def eqJoined (inj : Sig.FunSym → Bool) (t t' : Sig.GTermPattern) (ctx : Ctx Sig) : Bool :=
  (eqClosure inj t ctx).contains t'

/-! ### The guard, and the source it licenses -/

/-- `honestFreshSlot?`, with literal equality of the freshness pattern relaxed to the
context's equation closure. -/
def honestFreshSlotAliased? (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if eqJoined inj t t' ctx && ctx.any (fun c' => match c' with
            | .ruleAt R slot' => decide (slot' = slot) && !isGenFreshRule R
            | _ => false) then
          some slot
        else none
    | _ => none).head?

/-- The single surviving case, under the alias-aware guard. -/
def honestFreshKUAliasedAlternatives (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match honestFreshSlotAliased? inj t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] }]

/-- The alias-aware refinement for an atomic `KU` query. -/
def honestFreshKUAliasedRefined (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hfs : registry.theory.FreshSafe) (inj : Sig.FunSym → Bool)
    (_hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedAlternatives inj t

/-- **The alias-aware plug-in refinement.**  Matches any `KU` query; declines unless the
context pins the term — up to the closure of its term equations — to an honest freshness
consumption.  Opt-in: a protocol names this *instead of* `honestFreshKUSources`, never
both, since a source list holds at most one `KU` catch-all. -/
def honestFreshKUAliasedSources (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKUAliasedRefined registry hstd hwf hfs inj hinj t) }

end TamaleanCore.AtomicSources
