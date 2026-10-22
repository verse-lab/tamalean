import Tamalean.Engine.Proof.Matching.CertCheck
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Raw sources for the covering (message-deduction) direction

For reachability we ask *"is fact `F` producible?"* and exhibit **one** source
chain (`factSourcesIdx`, match-based).  For secrecy / message deduction we ask the
dual: *"`F` is producible **only** these ways"* — we must **cover every** producer
of `F` (each branch then leads to some action on the property side, or is
impossible).

A `Sources registry F` *is* that covering set: a list of rules.  Its certificate,
`Sources.Sound`, states that they are a **subset of the registry** and **complete** (every
producer of an `F`-match fired one of them).  `rawSources F` is the auto-computed
over-approximation — every rule whose conclusion does not `clash` `F` (the registry already
contains the materialised attacker deduction rules `kuApply`/`kdApply`/…, so this covers them);
`rawSources_sound` is its certificate.

A **source-refinement** layer (Tamarin's "sources lemmas") lets a user inject a
*smaller* `Sources` schema, with a certificate for every instantiation
(`SourceRefinement.Sound`).  It may also attach an AND-OR refinement (`RefinedSources`, with its
certificate `RefinedSources.Sound`).  The outer list is a disjunction of source cases; the facts
within one case are conjunctive ingredient facts, which a case may relate by term equations.
The checker, rather than the refinement, turns those facts and equations into constraints.
Consequently a refinement can expose only source facts and equations between terms -- it
cannot inject an arbitrary property-specific consequence into a plan context.  A case may also
name the derivation it stands for (`DerivationShape`), which no checker reads, and record the
attacker steps of that derivation (`FactSourceCase.concluded`, `built`), which its certificate
covers as it covers the ingredient facts.

**Data and certificates.**  The search and the checker read only the data: `Sources`,
`RefinedSources` and `SourceRefinement` are plain data, and every bundle that builds them is a
data definition.  What makes a list of refinements usable in a proof is a separate certificate,
`∀ r ∈ refs, r.Sound`, which the checker's soundness theorems take as a hypothesis (`hrefs`).
Each bundle's certificate is its `…_sound` theorem; the tactics find the certificate of the
refinements they use through the class `CertifiedSources`.

**Over which traces.**  `…Sound` is about every valid trace.  A source may instead be certified
over the traces a model's redundancy criteria keep (`…SoundOn R.NonRedundant`, the class
`CertifiedSourcesOn`), and then leave out the cases the criteria rule out.  The checker over
non-redundant traces takes either certificate, so `certify` and the tactics that take a plan or a
step by hand use such a source; the checker over every trace takes the first only, so
`certify_all_traces` refuses it.  A model registers the sources of the first kind as its
`DefaultSources`, and those of the second as its `DefaultSourcesUnderCriteria`.

`resolveSources` matches schemas against the requested pattern and falls back to
`rawSources` when none applies; a refinement that declines a context with `none`
falls back to the selected immediate rules.

The proofs about these definitions are in `SourceSetsSound.lean`.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

open Refutation.Checker

/-- **The derivation a source case stands for**: how the attacker gets the queried fact from the
case's ingredient facts.  It is first-order data, and it is a shape, not a list of steps: the
steps depend on the instance (`DerivationShape.steps`, `Derivation.lean`), since the same case
coerces a ciphertext, takes a pair apart and rebuilds it, and builds a term without fresh names
from public names. -/
inductive DerivationShape where
  /-- `ku_f` from the ingredients `KU a₁, …, KU aₙ`. -/
  | construct
  /-- Ingredient 0 is `KD t`: lift it to `KU t`. -/
  | lift
  /-- Ingredient 0 is `Out o`, the others the keys' `KU`: `irecv`, then one deconstruction step
  per element of `path` (the index of the rule in the registry, and the argument it selects),
  down to `KD` of the position. -/
  | extract (path : List (Nat × Nat))
  /-- `extract path`, then lift the position to `KU`. -/
  | extractLift (path : List (Nat × Nat))
  /-- An extraction whose path may cross a symbol of the equational theory.  Ingredient 0 is
  `Out o`, the others the keys' `KU`: `irecv`, then one deconstruction step per element of
  `path`, down to `KD` of the position.  An element is the index of a rule in the registry, and
  the keys that are the rule's `KU` premises, in the rule's order, where the term it
  deconstructs does not determine them: their indices among the ingredient facts after the
  output.  A projection or a decryption names none.  A deconstruction rule of the theory does:
  `d_xor_0`, `[KD x, KU y] --> [KD x ⊕ y]`, with `x` the current term and `y` a key, cancels
  `y` out of the sum.  The step takes `KD` of the current term to `KD` of what the rule
  concludes at that instance. -/
  | extractModulo (path : List (Nat × List Nat))
  /-- `extractModulo path`, then lift the position to `KU`. -/
  | extractLiftModulo (path : List (Nat × List Nat))
  deriving DecidableEq, Repr

/-- The shape is an extraction modulo the equations: its path may cross a symbol of the theory.
The certificates of the recorded derivations (`DerivationSound.lean`) are for the other
shapes. -/
def DerivationShape.modulo : DerivationShape → Bool
  | .extractModulo _ | .extractLiftModulo _ => true
  | _ => false

/-- **The terms an extraction path passes through**, from the output `o` to the position it
reaches, both included: each element of the path selects an argument (its second component) of
the term before.  A path that selects no argument there ends early. -/
def pathTerms {TSig : GTermSignature} : GTermPattern TSig → List (Nat × Nat) →
    List (GTermPattern TSig)
  | p, [] => [p]
  | p, (_, i) :: rest => p :: match p with
      | .func _ args => match args[i]? with
        | some a => pathTerms a rest
        | none => []
      | _ => []

/-- **The attacker facts the steps of an extraction conclude**: the `KD` of every term its path
passes through (`pathTerms`), from the output it receives (`irecv`) to the position it reaches,
each deconstruction step's conclusion in between. -/
def pathSteps {Sig : GProtocolSignature} (o : Sig.GTermPattern) (path : List (Nat × Nat)) :
    List (GFactPattern Sig) :=
  (pathTerms o path).map .KD

/-- One named conjunctive fact-source case.  A list of `FactSourceCase`s is
interpreted as an OR, while `ingredientFacts` is interpreted as an AND.  Facts
in the same case may share term metavariables (for example
`Out (senc ⟨1,s⟩ k)` and `KU k`).  `description` is diagnostic metadata and
does not affect materialization or soundness.

`equations` and `derivation` make a case say exactly when and how it yields the queried fact.
The equations are part of the case: the checker materializes them with the facts.  The
derivation is data no checker reads; a case without one (`none`) covers its fact without saying
how the fact comes about, which is no error.

`concluded` and `built` record the attacker's steps of the derivation in the context.
`concluded`: the attacker facts a step concludes before the query, each a recorded conclusion
(`conclusionAt`) at a slot of its own; an extraction records the `KD` of every term its path
passes through.  `built`: the step that builds the queried `KU` where the derivation names its
rule, a construction's `ku_f`: a node at a slot of its own, the rule with its instance (the
arguments), with its actions there (it logs `KU` of the term), before the query, as a reduction
adds a step (`nodeBody`).  So the merges and the ordering of deconstruction before
construction, which read recorded conclusions, logged `KU` and the rules at the slots, see them
(`FactSourceCase.RecordsSteps`, `DerivationSound.lean`), and the step's premises are the node's.
The search does not chase a recorded conclusion: it is no fact the case needs, but one its
derivation makes. -/
structure FactSourceCase (Sig : GProtocolSignature) where
  description : String
  ingredientFacts : List (GFactPattern Sig)
  /-- Equations the case holds with: where the query has a variable facing structure. -/
  equations : List (Sig.GTermPattern × Sig.GTermPattern) := []
  /-- How the queried fact comes about from the ingredients; `none`: the case records none. -/
  derivation : Option DerivationShape := none
  /-- Attacker facts a step concludes before the query: those the derivation concludes on its
  way to the queried fact. -/
  concluded : List (GFactPattern Sig) := []
  /-- The step that builds the queried `KU`, where the derivation names its rule: the node of
  its instance, which logs the `KU` before the query. -/
  built : Option (Node Sig) := none
  deriving DecidableEq

namespace FactSourceCase

/-- Human-readable rendering used when inspecting computed source alternatives: the ingredient
facts, the equations, and a flag on a case that records no derivation. -/
def toString (sourceCase : FactSourceCase Sig) : String :=
  let facts := sourceCase.ingredientFacts.map (·.toString)
    ++ sourceCase.equations.map fun e => s!"{e.1.toString} = {e.2.toString}"
  let body := String.intercalate " ∧ " facts
  let shown :=
    if body.isEmpty then sourceCase.description else s!"{sourceCase.description}: {body}"
  if sourceCase.derivation.isSome then shown else s!"{shown} (no recorded derivation)"

instance : ToString (FactSourceCase Sig) := ⟨toString⟩

/-- Turn conjunctive ingredient facts into checker constraints.  Each fact
gets its own fresh time slot because the facts need not coexist in one state,
plus an `ltIdx` edge placing it strictly before the consuming query slot.
The old context is retained unchanged, so shared term metavariables also remain
shared with the query and with other facts in the case. -/
def materializeFrom (querySlot : TimeMetaId) (nextSlot : Nat) :
    List (GFactPattern Sig) → Ctx Sig
  | [] => []
  | F :: rest =>
      Constraint.factInState F ⟨nextSlot⟩ :: Constraint.ltIdx ⟨nextSlot⟩ querySlot ::
        materializeFrom querySlot (nextSlot + 1) rest

/-- The recorded conclusions of a case: each fact concluded by the step at a slot of its own
(`conclusionAt`), from `nextSlot` on, with an `ltIdx` edge placing it before the query slot. -/
def materializeConcluded (querySlot : TimeMetaId) (nextSlot : Nat) :
    List (GFactPattern Sig) → Ctx Sig
  | [] => []
  | F :: rest =>
      Constraint.conclusionAt F ⟨nextSlot⟩ :: Constraint.ltIdx ⟨nextSlot⟩ querySlot ::
        materializeConcluded querySlot (nextSlot + 1) rest

/-- The step a case records that builds the queried `KU`: its node at the slot `slot`, with its
side conditions and actions (`nodeBody`), before the query slot. -/
def materializeBuilt (querySlot : TimeMetaId) (slot : Nat) : Option (Node Sig) → Ctx Sig
  | none => []
  | some n => nodeBody n ⟨slot⟩ ++ [Constraint.ltIdx ⟨slot⟩ querySlot]

/-- **An ingredient that the case's building step logs**: a `KU` premise of the node of `built`.
The checker exploits that node's premises when it adds it (`withExploit`), as Tamarin does: the
`KU` of each is logged before the node, so the case does not place it in a state as well
(`materializeKept`, `FactSourceCase.checked`). -/
def exploited (sourceCase : FactSourceCase Sig) (G : GFactPattern Sig) : Bool :=
  (G matches .KU _) && sourceCase.built.any fun n => n.premises.contains G

/-- **The ingredient facts a case places in a state**: `materializeFrom` without the facts `drop`
selects, each kept fact at the slot it has there, the slots of the others left unused. -/
def materializeKept (drop : GFactPattern Sig → Bool) (querySlot : TimeMetaId) (nextSlot : Nat) :
    List (GFactPattern Sig) → Ctx Sig
  | [] => []
  | F :: rest =>
      if drop F then materializeKept drop querySlot (nextSlot + 1) rest
      else Constraint.factInState F ⟨nextSlot⟩ :: Constraint.ltIdx ⟨nextSlot⟩ querySlot ::
        materializeKept drop querySlot (nextSlot + 1) rest

/-- What `materializeKept` places, `materializeFrom` places. -/
theorem mem_materializeFrom_of_mem_materializeKept {drop : GFactPattern Sig → Bool}
    {querySlot : TimeMetaId} :
    ∀ {nextSlot : Nat} {Fs : List (GFactPattern Sig)} {c : Constraint Sig},
      c ∈ materializeKept drop querySlot nextSlot Fs →
        c ∈ materializeFrom querySlot nextSlot Fs
  | _, [], _, h => by simp [materializeKept] at h
  | _, F :: rest, c, h => by
      simp only [materializeKept] at h
      split at h
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (mem_materializeFrom_of_mem_materializeKept h))
      · simp only [materializeFrom, List.mem_cons] at h ⊢
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (mem_materializeFrom_of_mem_materializeKept h))

/-- **The constraints of a case**: its equations, as term equations, its ingredient facts at
the slots from `nextSlot` on (`materializeFrom`), its recorded conclusions at the slots after
those (`materializeConcluded`), and its building step at the slot after those
(`materializeBuilt`). -/
def added (sourceCase : FactSourceCase Sig) (querySlot : TimeMetaId) (nextSlot : Nat) :
    Ctx Sig :=
  sourceCase.equations.map (fun e => Constraint.eqTerm e.1 e.2)
    ++ materializeFrom querySlot nextSlot sourceCase.ingredientFacts
    ++ materializeConcluded querySlot (nextSlot + sourceCase.ingredientFacts.length)
      sourceCase.concluded
    ++ materializeBuilt querySlot
      (nextSlot + sourceCase.ingredientFacts.length + sourceCase.concluded.length)
      sourceCase.built

/-- The case on the context `ctx`: its constraints (`added`), with the slots of its ingredient
facts from `nextSlot` on, in front of the old context.  The checker gives the next slot of the
context's supply. -/
def materialize (sourceCase : FactSourceCase Sig) (querySlot : TimeMetaId) (nextSlot : Nat)
    (ctx : Ctx Sig) : Ctx Sig :=
  sourceCase.added querySlot nextSlot ++ ctx

end FactSourceCase

/-- An AND-OR refinement of one source query.

`alternatives` is allowed to inspect the current context, so a protocol lemma
may apply only when its provenance hypotheses are present.  Its output is
nevertheless restricted to `FactSourceCase`: the checker itself materializes only
reachable ingredient facts at independent fresh slots.  It is given the supply of the context
(`Supply`), and takes the term metavariables that are local to a case from it: from `next.term` on.
It does not scan the context for its ceiling.

This is the data the checker reads; its certificate is `RefinedSources.Sound`. -/
structure RefinedSources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) where
  alternatives : Supply → Ctx Sig → Option (List (FactSourceCase Sig))

/-- **A refinement with further cases in front of its own**, where it gives any.  The cases
`extra` need not cover anything: a list that covers still covers with more cases
(`RefinedSources.Sound.withCases`).  They are for cases that say more than the covering ones,
such as a recorded derivation, and that the search should try first; they read the context, and
take no new name. -/
def RefinedSources.withCases {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (R : RefinedSources registry F) (extra : Ctx Sig → List (FactSourceCase Sig)) :
    RefinedSources registry F where
  alternatives := fun next ctx => (R.alternatives next ctx).map (extra ctx ++ ·)

/-- A **covering set of sources** for a fact pattern `F`: a list of rules.  A user
refinement may additionally attach a transitive AND-OR refinement; raw sources leave that
field empty and retain the immediate producer behaviour.  This is the data the checker reads;
its certificate is `Sources.Sound`. -/
structure Sources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) where
  /-- The covering rules. -/
  rules : List (GLawfulProtocolRule Sig)
  /-- Optional transitive/cyclic AND-OR source refinement. -/
  refined : Option (RefinedSources registry F) := none

/-- **Auto-computed raw sources** (over-approximation): every registry rule with a
conclusion that does not `clash` `F` (sound by `rawSources_sound`). -/
def GRuleRegistry.rawSources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    Sources registry F where
  rules := registry.rules.filter fun lr =>
    lr.rule.conclusions.any fun fp => !registry.theory.clashFact fp F

/-! ## The argument equations of two facts

Two fact patterns that denote one ground fact have equal arguments, position by position.
The reduction that identifies two nodes of one step adds these equations, parameter by parameter
(`nodeEq`).  A producer's conclusion against the fact it produces is another matter: there
the rule's pattern is unified with the fact (`unifyFact`, `NodeBinding.lean`), which binds the
rule's parameters where it can and keeps an equation only where it cannot, as for an open
query `Out ?m` facing a structured conclusion `Out (senc psk body)`.
-/

/-- The argument equalities imposed when two fact patterns denote the same
ground fact.  Callers keep source and query metavariables in disjoint namespaces
before invoking this function. -/
def sourceFactEquations : GFactPattern Sig → GFactPattern Sig →
    Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b => some [(a, b)]
  | .ProtoFact s as, .ProtoFact t bs =>
      if s = t && as.length = bs.length then some (as.zip bs) else none
  | _, _ => none

/-- A user-provable **source-refinement schema** (Tamarin's "sources lemma").
`pattern` is matched against a producer query. For every matcher substitution,
the user supplies a possibly sharper source set for the instantiated pattern, and proves it
complete in the certificate `SourceRefinement.Sound`. Thus one refinement applies uniformly to
queries that differ in metavariable names or instantiate a schema variable with a structured
term. -/
structure SourceRefinement (registry : GRuleRegistry Sig) where
  pattern : GFactPattern Sig
  sourcesFor : (σ : Bindings Sig) → Sources registry (pattern.subst σ.toSubst)
  /-- A hint for the plan search, which no checker reads: chase the facts this schema resolves
  only where no other move applies, a bounded number of times on a path
  (`Search.lastResortMoves`).  For schemas whose cases a search rarely needs, such as the
  extracted cases of `KU` of a constructor application (`ConstructorSources`). -/
  lastResort : Bool := false

/-- **A schema with further cases in front of its refinements' own**
(`RefinedSources.withCases`), given the matcher substitution: the rules, the pattern and the
search hint stay. -/
def SourceRefinement.withCases {registry : GRuleRegistry Sig} (r : SourceRefinement registry)
    (extra : Bindings Sig → Ctx Sig → List (FactSourceCase Sig)) : SourceRefinement registry where
  pattern := r.pattern
  sourcesFor := fun σ =>
    { r.sourcesFor σ with refined := (r.sourcesFor σ).refined.map (·.withCases (extra σ)) }
  lastResort := r.lastResort

/-- Try one source-refinement schema against `F`. Matcher soundness transports
the schema's instantiated source set to the exact dependent type
`Sources registry F`. -/
def SourceRefinement.resolve? {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) (F : GFactPattern Sig) : Option (Sources registry F) :=
  match h : matchFactPat r.pattern F [] with
  | none => none
  | some σ =>
      have heq : r.pattern.subst σ.toSubst = F := GFactPattern.matchFactPat_sound h
      some (heq ▸ r.sourcesFor σ)

/-- The covering sources for `F`: the first schema that matches `F`, otherwise the
auto-computed raw sources. The returned sources always concern the
exact query `F`; with no refinements this reduces to `rawSources`. -/
def GRuleRegistry.resolveSources (registry : GRuleRegistry Sig) :
    List (SourceRefinement registry) → (F : GFactPattern Sig) → Sources registry F
  | [], F => registry.rawSources F
  | r :: rest, F =>
      match r.resolve? F with
      | some sources => sources
      | none => registry.resolveSources rest F

/-- The **default source refinements** of a registry.  A protocol development
registers its (typically fully derived) refinement list once:

```
instance : DefaultSources registry := ⟨mySources⟩
instance : CertifiedSources mySources := ⟨mySources_sound⟩
```

and every tactic front-end (`certify`, `refute_enter`, `chase`, `origin`, `certify_leaf`,
…) then resolves sources without a `using` clause.  The class holds the data the search and the
checker read; the certificate is the list's `CertifiedSources` instance, which a tactic needs
when it closes a goal.  These are the sources certified over every trace; a model registers
those that only its redundancy criteria make sound as `DefaultSourcesUnderCriteria`, which the
tactics over non-redundant traces put in front of these.  The `tamarin_theory` frontend registers
the sources it derives from the registry (`RegistrySources.derivedDefaultSources`) for every
model without an equational builtin whose registry checks pass, and the sources of the exposure
analysis (`Exposure.tableSources`) for every model over multiset union, at priority `mid`, so an
instance a model declares at the default priority overrides them.  An explicit
`using refs` *replaces* the default (the user's refinements take priority; to
*extend* the default instead, write `using myRefs ++ DefaultSources.sources`).
The low-priority blanket instance below keeps the default at `[]` — the raw
auto-computed sources — until a protocol registers one.

Two consequences to keep in mind:

* Resolution happens **per tactic invocation**, not per proof: a `using` clause
  on `refute_enter` is *not* remembered by subsequent bare `chase`/`rstep`/…
  steps — they resolve the instance again.  A proof that deviates from the
  registered default must say `using` on every step (soundness is never at
  stake — each step is checked against the refs it actually used — but branch
  shapes follow the refs).
* Registering an instance changes the meaning of every **downstream** bare
  `check`/`check_open`/step tactic for that registry.  A file that wants the raw
  sources `[]` restores them with a `local instance` of higher priority
  (as `Tamalean/Test/Spthy/MinimalSpthy.lean` does, to show where `certify` stops without
  the derived ones). -/
class DefaultSources (registry : GRuleRegistry Sig) where
  sources : List (SourceRefinement registry)

instance (priority := low) (registry : GRuleRegistry Sig) : DefaultSources registry :=
  ⟨[]⟩

/-- **The default source refinements of a registry that only its redundancy criteria make
sound**: sources certified over the traces the model's criteria keep
(`CertifiedSourcesOn criteria.NonRedundant`), and not over every trace.  A model registers them
next to its `DefaultSources`:

```
instance : DefaultSourcesUnderCriteria registry := ⟨mySources⟩
instance : CertifiedSourcesOn criteria.NonRedundant mySources := ⟨mySources_soundOn⟩
```

`certify` and the tactics that take a plan or a step by hand, which work over non-redundant
traces, then resolve sources, without a `using` clause, in these first and in the
`DefaultSources` after them: `DefaultSourcesUnderCriteria.sources ++ DefaultSources.sources`.
`certify_all_traces`, which proves a lemma over every trace, uses the `DefaultSources` alone.
There is no default instance: a registry without one has no such sources, and the tactics then
use its `DefaultSources` as they are.  The frontend registers none. -/
class DefaultSourcesUnderCriteria (registry : GRuleRegistry Sig) where
  sources : List (SourceRefinement registry)

/-- **Why a model has no default sources**: the `tamarin_theory` frontend registers this for
every registry it gives no `DefaultSources`, with the reason (an equational builtin with
cancellation, a layer of ground equations, or the registry checks that fail).  `certify` adds it
to a report that stops for want of a source when it ran on the raw sources alone.  It is
diagnostic text: nothing reads it for a proof. -/
class SourcesDiagnostic (registry : GRuleRegistry Sig) where
  why : String

/-!
Refinements are most natural to *state* over **terms** — "the intruder can
construct an instance of `t` only via these ingredients" — even though the engine
reasons over facts. A user provides a `TermSourceRefinement` instance whose proof
is uniform over matcher substitutions; it expands to a fact-level schema for
`KU t`.
-/

/-- A term-facing source-refinement schema. `ingredients σ` may specialize the
covering rule set to an instantiation; the certificate `TermSourceRefinementSound` proves that
it still covers every producer of that instantiated `KU` fact. -/
class TermSourceRefinement (registry : GRuleRegistry Sig) (t : Sig.GTermPattern) where
  ingredients : Bindings Sig → List (GLawfulProtocolRule Sig)
  /-- Optional transitive AND-OR refinement for each matcher instance. -/
  refined : ∀ (σ : Bindings Sig), Option
    (RefinedSources registry (.KU (t.subst σ.toSubst))) := fun _ => none

/-- Expand a term refinement into the fact-level `SourceRefinement` for `KU t`. -/
def TermSourceRefinement.toRefinement {registry : GRuleRegistry Sig} (t : Sig.GTermPattern)
    [inst : TermSourceRefinement registry t] : SourceRefinement registry :=
  { pattern := .KU t
    sourcesFor := fun σ =>
      { rules := inst.ingredients σ
        refined := inst.refined σ } }

end Tamalean.Core
