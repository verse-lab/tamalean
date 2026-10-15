import Tamalean.Engine.Proof.Sources.DerivedSources
import Tamalean.Engine.Proof.Sources.Anchoring
import Tamalean.Engine.Proof.Sources.AtomicSources

/-!
# Key-tracking extraction

`DerivedSources.Extractable` records *what* the attacker can deconstruct out of an output, but
deliberately drops the `KU` premises of each destruction step — sound for self-anchoring
(over-stating exposure errs safely), but it discards exactly what an atomic `KD` source needs:
*"you can get the nonce out of the first ciphertext, **if you know the key**"*.

This file is the keyed refinement.  `ExtractStepKeys` carries the destruction rule's
construction obligations (Tamarin's `d_0_sdec: [!KD(senc(x₁,x₂)), !KU(x₂)] → [!KD(x₁)]`
carries `!KU(x₂)` the same way); `ExtractableAbove` accumulates them along the chain; and the
strengthened anchoring lemma `kd_keyed_above_of_out_law` shows every reachable `KD(c)` is
keyed-extractable from an earlier output **with every accumulated key `KU`-reachable** — the
whole message-deduction provenance of a `KD` fact, in one statement.

`out_producer_protocol` closes the classification triangle: `KU` producers and `KD` producers
were classified in `DerivedSources`; here `Out` producers are shown to be protocol rules only
(no attacker rule concludes `Out`), so the anchor itself can be matched back against the
registry's `Out` conclusion patterns.

The proofs about these definitions are in `KeyedExtractionSound.lean`.
-/

namespace Tamalean.Core.DerivedSources.Keyed

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Flat keyed moves

The syntactic counterpart of `ExtractStepKeys`, extending `Anchoring`'s flat moves with the
**key positions**: which arguments of the carrier the destruction rule demands as `KU`.  For
`sdec(senc(m,k),k) → m` the carrier is `senc(m,k)`, the rhs sits at index 0, and the key `k`
is carrier argument 1 — so crossing an `senc` node exposes argument 0 and obliges `KU` of
argument 1, read straight off the parent term. -/

/-- Position of the first carrier argument equal to `q`. -/
def patIdx (q : Sig.GTermPattern) : List Sig.GTermPattern → Option Nat
  | [] => none
  | a :: as => if a = q then some 0 else (patIdx q as).map (· + 1)

/-- A **flat keyed move**: from a `head`-applied term of `arity` arguments, extract argument
`index`, obliging `KU` of the arguments at `keyIdxs`. -/
structure KeyedMove (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  index : Nat
  keyIdxs : List Nat

/-- The flat keyed move of one rewrite axiom, when it has one: a single carrier `g(c₁,…,cₙ)`,
a metavariable rhs among the `cᵢ`, and **every key argument occurring verbatim as a carrier
argument** (so the ground keys are read off the parent term).  `none` otherwise — the standard
casualty is asymmetric decryption `adec(aenc(m, pk(sk)), sk) → m`, whose key `sk` appears in
the carrier only *inside* `pk(·)`.

Note the granularity of a decline: the soundness pipeline (`extractStepKeys_move`,
`chain_collect`, `derivedFreshKD`) hypothesizes `keyedMoveOf.isSome` for **all** declared
axioms — a ground chain's steps are statically unknown, so the walk must account for every
axiom's move or for none.  One non-flat-keyed axiom therefore makes `derivedFreshKD`
uninstantiable for the whole registry (never unsound — the protocol falls back to a manual
refinement), not merely for queries that touch that destructor. -/
def keyedMoveOf (ax : GLawfulRewriteRule Sig.toGTermSignature) : Option (KeyedMove Sig) :=
  match ax.rule.args.filter (ax.rule.rhs.occursIn ·), ax.rule.rhs with
  | [.func g cargs], .metaVar y =>
      match patIdx (Sig := Sig) (.metaVar y) cargs,
            (ax.rule.args.filter (fun a => !ax.rule.rhs.occursIn a)).mapM
              (patIdx (Sig := Sig) · cargs) with
      | some i, some js => some { head := g, arity := cargs.length, index := i, keyIdxs := js }
      | _, _ => none
  | _, _ => none

/-- Every keyed move the declared axioms provide. -/
def keyedMovesOf (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (KeyedMove Sig) :=
  axioms.filterMap keyedMoveOf

/-! ## The collecting walk

`Anchoring.safeBelow` walks an output pattern through the positions the moves select and
*discards* what it finds.  `collectPos` is the collecting version: every reachable metavariable
position, together with the key patterns crossed to reach it — read off the parent node's
arguments at each move's `keyIdxs` — and the path to it: the moves crossed. -/

/-- **A position a collecting walk reaches in a pattern**: what is there (`pos`), the key
patterns crossed to reach it, and the path to it: for every move crossed, outermost first, its
index among the walk's moves and the argument it selects. -/
structure Reached (Sig : GProtocolSignature) (α : Type) where
  pos : α
  keys : List Sig.GTermPattern
  path : List (Nat × Nat)

mutual

/-- All reachable metavariable positions of a pattern, with accumulated key patterns and their
paths. -/
def collectPos (moves : List (KeyedMove Sig)) :
    Sig.GTermPattern → List (Reached Sig TermMetaId)
  | .metaVar x => [⟨x, [], []⟩]
  | .concrete _ => []
  | .func g args => collectArgs moves g args.length args 0 args

/-- The argument walk: descend only into positions some move selects, prefixing that move's
keys (the parent's arguments at `keyIdxs`) and the move itself. -/
def collectArgs (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) :
    Nat → List Sig.GTermPattern → List (Reached Sig TermMetaId)
  | _, [] => []
  | i, a :: as =>
      (moves.zipIdx.filter (fun m => decide (m.1.head = g) && decide (m.1.arity = n)
          && decide (m.1.index = i))).flatMap
        (fun m => (collectPos moves a).map
          (fun q => ⟨q.1, m.1.keyIdxs.filterMap (fun j => all[j]?) ++ q.2, (m.2, i) :: q.path⟩))
      ++ collectArgs moves g n all (i + 1) as

end

/-- **The registry's rule for each keyed move**, in the order of `keyedMovesOf`: the index of the
first rule that concludes what the equation's `kd` rule concludes, from premises among its own.
That is the `kd` rule itself, or the rule that made it redundant
(`AttackerRules.minimizeDestructionRules`). -/
def moveRules (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : List Nat :=
  axioms.filterMap fun ax => (keyedMoveOf ax).map fun _ =>
    registry.rules.findIdx fun r =>
      AttackerRules.subsumes Sig r.rule (AttackerRules.kdApplyRule Sig ax.rule)

/-- A walk's path as a derivation records it (`DerivationShape.extract`): each move replaced by
its rule in the registry (`moveRules`). -/
def rulePath (rules : List Nat) (path : List (Nat × Nat)) : List (Nat × Nat) :=
  path.map fun s => (rules.getD s.1 0, s.2)

mutual

/-- Reachable concrete subterms must be constants — else a ground chain could descend into
territory the pattern walk cannot see.  (A reachable compound concrete could be deconstructed
further; a reachable concrete fresh could *be* the queried atom without a substitutable
position.) -/
def posWF (moves : List (KeyedMove Sig)) : Sig.GTermPattern → Bool
  | .metaVar _ => true
  | .concrete c => match c with | .const _ => true | _ => false
  | .func g args => posWFArgs moves g args.length 0 args

def posWFArgs (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat) :
    Nat → List Sig.GTermPattern → Bool
  | _, [] => true
  | i, a :: as =>
      (!(moves.any (fun m => decide (m.head = g) && decide (m.arity = n)
          && decide (m.index = i))) || posWF moves a)
      && posWFArgs moves g n (i + 1) as

end

/-! ## The derived atomic `KD` source

Everything assembles here.  For an honestly-fresh query `KD(t)` (the `AtomicSources` context
guard), keyed anchoring traces the fact to a protocol output; the simulation lemma matches the
chain against the collecting walk; and two refinements make the derived cases *Tamarin-precise*
and *plan-compatible*:

* **The freshness gate.**  A case whose position carries the producing rule's own `Fr` premise
  can only be realized when that rule *is* the guard's recorded consumer — the freshness
  resource is consumed exactly once (`fresh_consumed_unique`).  Cases for every other rule
  (compared by full rule value) are dropped.  This is what collapses the registered-psk `KD` to the single `[Out t]` case
  (Tamarin: "`!KU(~psk)` has one source, because a key cannot be extracted from a ciphertext
  encrypted under it").

* **Generic pinning.**  In the kept case the producing step *is* the guard step, so any
  `premiseAt` view of it recorded in the context determines the rule's parameters: the unique
  non-clashing `ProtoFact` premise pattern matching the recorded fact yields bindings
  (`premisePin?`), and case ingredients are built with those instead of fresh metavariables —
  reproducing the hand-written refinements' pinned key patterns exactly. -/

/-- The context guard, returning the recorded consumer rule as well: a slot consuming `Fr t`
under a recorded non-`gen_fresh` rule. -/
def honestFreshSlotRule? (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (TimeMetaId × GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t then
          (ctx.filterMap fun c' => match c' with
            | .ruleAt R slot' =>
                if decide (slot' = slot) && !AtomicSources.isGenFreshRule R then
                  some (slot, R)
                else none
            | _ => none).head?
        else none
    | _ => none).head?

/-! ### Pinning -/

/-- The pin of one recorded premise view: `F'` (a `ProtoFact`) matches a **unique**
non-clashing premise pattern of `R`, and the resulting bindings mention only `F'`'s
metavariables (checked, so realization can transport them across the valuation extension). -/
def premisePin? (R : GLawfulProtocolRule Sig) (F' : GFactPattern Sig) :
    Option (Bindings Sig) :=
  match F' with
  | .ProtoFact _ _ =>
      match R.rule.premises.filter (fun fp => !fp.clash F') with
      | [P] =>
          match matchFactPat P F' [] with
          | some σ =>
              if σ.all (fun b => b.2.metas.all (· ∈ F'.metas)) then some σ else none
          | none => none
      | _ => none
  | _ => none

/-- The first pinnable premise view recorded at `slot`. -/
def ctxPin? (R : GLawfulProtocolRule Sig) (slot : TimeMetaId) (ctx : Ctx Sig) :
    Option (GFactPattern Sig × Bindings Sig) :=
  (ctx.filterMap fun c => match c with
    | .premiseAt F' slot' =>
        if slot' = slot then (premisePin? R F').map (fun σ => (F', σ)) else none
    | _ => none).head?

/-- The recorded premise view a pinned case matches against is read modulo the theory, so it
has to lie in the class too.  Unlike everything else the derivation reads, this is *context*
data, not a registry pattern — so the check is made at query time and a context whose view
fails it makes the refinement decline rather than claim a pin it cannot justify.  Under the
old (syntactic) gate the class is everything, so the check is vacuously true. -/
def pinPatternOK (ok : Sig.GTermPattern → Bool) (R : GLawfulProtocolRule Sig)
    (slot : TimeMetaId) (ctx : Ctx Sig) : Bool :=
  match ctxPin? R slot ctx with
  | some (F', _) => okFact ok F'
  | none => true

/-! ### The case data -/

/-- The per-case substitution: the reached position becomes the query term, pinned
metavariables their recorded patterns, everything else a ceiling-fresh metavariable. -/
def caseSubst (x : TermMetaId) (pin : Option (Bindings Sig)) (ceil : Nat)
    (t : Sig.GTermPattern) : TermMetaId → Sig.GTermPattern :=
  fun id =>
    if id = x then t
    else
      match pin with
      | some σ => if (σ.lookup id).isSome then σ.toSubst id else .metaVar ⟨id.val + ceil⟩
      | none => .metaVar ⟨id.val + ceil⟩

theorem caseSubst_ne {x id : TermMetaId} (h : ¬ id = x) (pin : Option (Bindings Sig))
    (ceil : Nat) (t : Sig.GTermPattern) :
    caseSubst x pin ceil t id =
      match pin with
      | some σ => if (σ.lookup id).isSome then σ.toSubst id else .metaVar ⟨id.val + ceil⟩
      | none => .metaVar ⟨id.val + ceil⟩ := by
  simp [caseSubst, h]

/-- **The derived cases** for an honestly-fresh `KD(t)` whose consumer rule is `R`: one case
per reachable metavariable position of a registry output, gated and pinned as described.

Each case records its derivation: the extraction along the position's path (`shape`:
`DerivationShape.extract` for the `KD` query, `DerivationShape.extractLift` for the `KU` query
that the same cases answer, `derivedFreshKUFlat_along`), and its steps: the `KD` of every term
the path passes through (`pathSteps`).  The position is the query itself (`caseSubst`), so the
case needs no equation. -/
def freshKDCases (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (t : Sig.GTermPattern) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) (ctx : Ctx Sig) (shape : List (Nat × Nat) → DerivationShape := .extract) :
    List (FactSourceCase Sig) :=
  let rules := moveRules registry axioms
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.flatMap fun fp =>
      match fp with
      | .Out op =>
          (collectPos (keyedMovesOf (Sig := Sig) axioms) op).filterMap fun q =>
            if GFactPattern.Fr (.metaVar q.1) ∈ lr.rule.premises then
              if lr.rule = R.rule then
                some { description := "derived: extracted from the honest output"
                       ingredientFacts :=
                         .Out (op.subst (caseSubst q.1 ((ctxPin? R slot ctx).map (·.2))
                             next.term t))
                           :: q.2.map (fun k => .KU (k.subst
                             (caseSubst q.1 ((ctxPin? R slot ctx).map (·.2))
                               next.term t)))
                       derivation := some (shape (rulePath rules q.path))
                       concluded := pathSteps (op.subst (caseSubst q.1
                         ((ctxPin? R slot ctx).map (·.2)) next.term t)) (rulePath rules q.path) }
              else none
            else
              some { description := "derived: received in an output"
                     ingredientFacts :=
                       .Out (op.subst (caseSubst q.1 none next.term t))
                         :: q.2.map (fun k => .KU (k.subst
                           (caseSubst q.1 none next.term t)))
                     derivation := some (shape (rulePath rules q.path))
                     concluded := pathSteps (op.subst (caseSubst q.1 none next.term t))
                       (rulePath rules q.path) }
      | _ => []

/-! ### The registry check, split into its protocol half and its carrier-side gate -/

/-- **The walk over the registry**: every `Out` conclusion's reachable positions are
well-formed.  This is the part of the check that says something about the *protocol*; the
carrier-side gate is separate. -/
def outputsPosWalk (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op => posWF (keyedMovesOf (Sig := Sig) axioms) op
      | _ => true

/-! ### The patterns the keyed derivation reads modulo the theory

Exactly four families, and the gate below names exactly them:

* every **premise** pattern of every rule — the `KD` carriers and the `KU` key obligations of a
  deconstruction step, the `Fr` resource of the honest producer, and (this is the one the
  key-blind `Anchoring` gate does not need) the `ProtoFact` premise a *pinned* case matches the
  recorded context view against;
* every `KD`, `KU` and `Out` **conclusion** pattern — the deconstruction rhs, the coercion
  conclusion, and the anchor output itself.

`ProtoFact` conclusions, and `In` conclusions, are never read: nothing in the derivation
evaluates them. -/

/-- `KeyedPatternsOK`, decided on the registry. -/
def keyedPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.premises.all (okFact ok)
      && lr.rule.conclusions.all fun
        | .KD p => ok p
        | .KU p => ok p
        | .Out p => ok p
        | _ => true

/-- **The pattern-local gate for the keyed derivation.**  The four pattern families the
derivation reads modulo the theory are built from symbols the carrier is argument-wise at.
A free carrier admits every symbol, so the gate is vacuous there (`GTerm.argwiseAlong_all`) —
which is what the deleted identity-normalizing carrier flag used to provide. -/
def keyedGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool) : Bool :=
  keyedPatternsB registry (GTermPattern.argwiseAlong argwise)

/-- The registry walk gated on the pattern-local carrier condition. -/
def outputsPosWFAlong (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (argwise : Sig.FunSym → Bool) : Bool :=
  keyedGateAlong registry argwise && outputsPosWalk registry axioms

/-- Every collected position of every registry output carries the atomicity flag. -/
def collectAtomicOK (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op =>
          (collectPos (keyedMovesOf (Sig := Sig) axioms) op).all (fun q => atomic lr.rule q.1)
      | _ => true

end Tamalean.Core.DerivedSources.Keyed
