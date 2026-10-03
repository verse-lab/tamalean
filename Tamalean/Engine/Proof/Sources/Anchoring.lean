import Tamalean.Engine.Proof.Sources.DerivedSources

/-!
# Deciding self-anchoring from the registry

`DerivedSources.SelfAnchored` is the obligation of the output-anchored `KD` refinement: no reachable
`Out(o)` **exposes** the queried term except by being it.  This file turns that into a `Bool` check
on the registry, plus a soundness theorem (in `AnchoringSound.lean`) — so a protocol discharges
self-anchoring by `decide` rather than by a hand-written extraction argument.

## How it works

Extraction only ever descends through a destructor axiom's **carrier**.  For the common flat
carrier `g(x₁,…,xₙ)` with the rhs among the `xᵢ`, that is one **move**: from a `g`-applied term,
take argument `i`.  `safeBelow` then walks an output pattern through exactly those moves and
checks that nothing reachable is headed by the queried symbol.  Two things are deliberately
*not* walked, and they are what make realistic protocols pass:

* argument positions no move selects — a hash argument, or an encryption **key**;
* the output's own root, which may legitimately *be* the queried term.

## What is left to the protocol

A metavariable the walk does reach must be known to hold an **atom** (otherwise the attacker
could place a queried term there).  That is a sorting fact about the protocol, supplied here as
the oracle hypothesis — `AtomicOracleNorm`, stated on the *normal form* of the recorded
valuation, which is what a rule's `isFresh`/`isConst` side condition actually pins.
`RegistrySources.registryAtomic_oracle` derives it from the registry, by a fixpoint over
protocol-fact argument positions (`FreshPositions`).

## Modulo a collapsing carrier

The walk is syntactic, but a reachable `Out(o)` pins only `o`'s normal form.  The check is
therefore gated (`outputsGateAlong`) on the carrier being argument-wise — `ArgwiseAt`, the
same law `DerivedSources.anchoredGateAlong` consumes — at exactly the symbols the proof reads
modulo the theory: every `KD` carrier, every `Out` conclusion, and the queried head.  Under
that gate the raw extraction chain is pushed down to normal forms, where the walk decides.
A free carrier admits every symbol (`GTheory.free_argwise`), so the gate is vacuous there
(`GTerm.argwiseAlong_all`) and a free model decides exactly what it always did.

Conservative by design (a failing check never means "not self-anchored"): a non-flat carrier, or a
compound `.concrete` subterm inside an output, makes the check return `false`.

The proofs about these definitions are in `AnchoringSound.lean`.
-/

namespace Tamalean.Core.Anchoring

open Tamalean.Core Tamalean.Core.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## Extraction moves -/

/-- A **flat deconstruction move**: from a `head`-applied term of `arity` arguments, the
attacker extracts argument number `index`. -/
structure ExtractMove (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  index : Nat

/-- Is this ground term an atom (not a function application)? -/
def isAtomG (t : Sig.GTerm) : Bool :=
  match t with | .func _ _ => false | _ => true

/-- Position of the first carrier argument that *is* the metavariable `y`. -/
def argIdx (y : TermMetaId) : List Sig.GTermPattern → Option Nat
  | [] => none
  | a :: as => if a = GTermPattern.metaVar y then some 0 else (argIdx y as).map (· + 1)

/-- The flat move of one rewrite axiom, when it has one: a single carrier `g(c₁,…,cₙ)` whose
rhs is a metavariable appearing among the `cᵢ`.  `none` for a carrier that hides its rhs below
a constructor (e.g. `unwrap(wrap(⟨x,y⟩)) → x`) — such an axiom makes the whole check decline
rather than under-approximate the attacker.  Note `adec(aenc(m, pk(sk)), sk) → m` *passes*
this check (its rhs `m` is a direct carrier argument): what `adec` hides is its **key**
(`sk` vs `pk(sk)`), which only the keyed variant (`Keyed.keyedMoveOf`) inspects — key-blind
anchoring does not care. -/
def moveOf (ax : GLawfulRewriteRule Sig.toGTermSignature) : Option (ExtractMove Sig) :=
  match ax.rule.args.filter (ax.rule.rhs.occursIn ·), ax.rule.rhs with
  | [.func g cargs], .metaVar y =>
      match argIdx y cargs with
      | some i => some { head := g, arity := cargs.length, index := i }
      | none => none
  | _, _ => none

/-- Every move the declared axioms provide. -/
def movesOf (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) :
    List (ExtractMove Sig) :=
  axioms.filterMap moveOf

/-! ## The walk -/

mutual

/-- `safeBelow moves atomic f p`: nothing the attacker can extract from `p` — `p` itself
included — is headed by `f`. -/
def safeBelow (moves : List (ExtractMove Sig)) (atomic : TermMetaId → Bool) (f : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar x => atomic x
  | .concrete c => isAtomG c
  | .func g args => !decide (g = f) && safeArgs moves atomic f g args.length 0 args

/-- The argument walk: only positions some move selects are descended into. -/
def safeArgs (moves : List (ExtractMove Sig)) (atomic : TermMetaId → Bool) (f : Sig.FunSym)
    (g : Sig.FunSym) (n i : Nat) : List Sig.GTermPattern → Bool
  | [] => true
  | a :: as =>
      (!moves.any (fun m => decide (m.head = g) && decide (m.arity = n) && decide (m.index = i))
        || safeBelow moves atomic f a)
      && safeArgs moves atomic f g n (i + 1) as

end

/-- The check for an **output** pattern: only what lies below the root must be unreachable —
the root may legitimately be the queried term. -/
def outSafe (moves : List (ExtractMove Sig)) (atomic : TermMetaId → Bool) (f : Sig.FunSym) :
    Sig.GTermPattern → Bool
  | .metaVar x => atomic x
  | .concrete c => isAtomG c
  | .func g args => safeArgs moves atomic f g args.length 0 args

variable {registry : GRuleRegistry Sig}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}

/-! ## The registry check

Modulo a collapsing carrier a reachable `Out(o)` pins only `o`'s **normal form**, and the step
that produced it pins that normal form only through its `Out` pattern read at the step's
*normalized* valuation.  So the whole analysis runs downstairs, on normal forms: the raw chain
out of `o` is either empty — then `o` *is* the queried term — or it is normalized step by step
(`extractable_normTerm_law`) and the walk runs on `normTerm o`.  Three things are read modulo
the theory, and the pattern-local gate (`outputsGateAlong`) names exactly those:

* the `KD` carrier of every extraction step (`kdPatternsB`, shared with
  `DerivedSources.anchoredGateAlong`);
* the `Out` conclusion pattern of every rule (`outPatternsB`);
* the queried head `f` itself (`argwise f`) — nothing about the query's arguments, which is
  what keeps the decision a function of the head symbol alone.

The atomicity oracle is accordingly stated at the normalized valuation
(`AtomicOracleNorm`): a rule's `isFresh` side condition is checked on the normal form, so
`valuation x = sdec(senc(~n,k),k)` is a legal recording for a metavariable the rule flags
fresh — func-headed, with a fresh normal form.  The raw-valuation `AtomicOracle` is kept for
the syntactic case, where the two coincide. -/

/-- **The walk over the registry**: every `Out` conclusion passes `outSafe`.  This is the part
of the check that says something about the *protocol*; the carrier-side gate is separate. -/
def outWalk (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (f : Sig.FunSym) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op => outSafe (movesOf (Sig := Sig) axioms) (atomic lr.rule) f op
      | _ => true

/-! ### The `Out` patterns the proof reads at the normalized valuation -/

/-- `OutPatternsOK`, decided on the registry. -/
def outPatternsB (registry : GRuleRegistry Sig) (ok : Sig.GTermPattern → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun
      | .Out p => ok p
      | _ => true

/-! ### The decision procedure -/

/-- **The pattern-local gate for the decider.**  The three things the proof reads modulo the
theory are built from symbols the carrier is argument-wise at: every `KD` pattern of the
registry (the extraction carriers), every `Out` pattern of the registry (the producing steps'
conclusions), and the queried head.  At the free carrier (`argwise = fun _ => true`) all three
are vacuous (`GTerm.argwiseAlong_all`), which is what the deleted identity-normalizing
short-circuit used to provide. -/
def outputsGateAlong (registry : GRuleRegistry Sig) (argwise : Sig.FunSym → Bool)
    (f : Sig.FunSym) : Bool :=
  kdPatternsB registry (GTermPattern.argwiseAlong argwise)
    && outPatternsB registry (GTermPattern.argwiseAlong argwise)
    && argwise f

/-- The registry walk gated on the pattern-local carrier condition. -/
def outputsSafeAlong (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) (f : Sig.FunSym)
    (argwise : Sig.FunSym → Bool) : Bool :=
  outputsGateAlong registry argwise f && outWalk registry axioms atomic f

end Tamalean.Core.Anchoring
