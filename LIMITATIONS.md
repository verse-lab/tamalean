# Current limitations

This document records the known limitations of the active `TamaleanCore` and
`TamaleanMinimalExample` stack as of 2026-07-16. It does not describe the legacy
`TamaleanMinimal` implementation.

The distinction between the following statuses matters:

- **Representable**: the syntax and deep embedding can express the property.
- **Checkable**: a supplied refutation plan can be verified for that property.
- **Searchable**: automation can construct such a plan.

At present, representability is substantially ahead of checking, and checking
is intentionally ahead of plan search.

Most items below are soundness-safe incompleteness: they cause a plan or match to
be rejected, retain conservative branches, or fall back to a broader source set.
Section 7.1 is different—it is a fidelity caveat in the formal trace model and
requires an explicit invariant audit or strengthening.

## 1. Source refinements and matching

### 1.1 Refinement matching is directional projection matching

`SourceRefinement.resolve?` matches the refinement schema against the requested
fact using `matchFactPat schema query []`.

This supports:

- renaming schema metavariables, such as `KU(?0)` matching `KU(?17)`;
- instantiating a schema metavariable with structure, such as `KU(?0)` matching
  `KU(senc(?4,?5))`;
- repeated schema metavariables when the corresponding query subpatterns are
  syntactically identical.

It does not support a structured schema facing an open query metavariable. For
example, this fails:

```text
schema: KU(senc(?m, ?k))
query:  KU(?x)
```

This is a safe incompleteness: failure selects the conservative `rawSources`
fallback.

The projection matcher also distinguishes a concrete term containing a function
application from the structurally corresponding pattern-level function node.
Those patterns can evaluate to the same ground term but do not currently match.
Likewise, a nonlinear schema such as `pair(?x,?x)` does not match
`pair(?a,?b)` by adding the query equation `?a = ?b`; it requires the two query
subpatterns to be syntactically identical.

Lifting this limitation is not just adding the reverse matcher case. The match
would impose a new equation:

```text
?x = senc(?m, ?k)
```

The current result type, `Sources registry F`, must cover producers for every
valuation of `F`. Sources specific to encrypted terms do not cover arbitrary
values of `?x`, so returning them for `KU(?x)` without recording the equation
would be unsound.

A complete lift therefore needs one of the following:

1. apply a structured refinement only after existing context constraints prove
   that the query has the required shape; or
2. let refinement resolution return proof-carrying conditional cases, each with
   query-meta equations, and add those equations to the corresponding checker
   branch.

The second design is closest to Tamarin preprocessing. It requires a syntactic
unifier with separate schema/query namespaces, an occurs check, equation
constraints, a valuation soundness bridge, and checker support for applying the
resulting substitution or retaining the equations.

The existing `Bindings.toSubstOffset`, `freshVal`, and
`toSubstOffset_eval` machinery handles fresh *schema* parameters and should be
reusable. It does not currently solve or constrain query metavariables.

### 1.2 Matching is syntactic, not equational

Matching and clash checking operate in the free constructor term algebra. There
is no matching or unification modulo associativity/commutativity, Diffie-Hellman,
XOR, multisets, or user rewrite equations. No finite-variant preprocessing is
implemented.

### 1.3 Refinement selection is first-match

`resolveSources` selects the first matching refinement. There is currently no:

- ambiguity or overlap diagnostic;
- specificity ordering;
- composition of multiple matching refinements;
- preprocessing cache or indexing by the outer fact/function symbol.

List ordering therefore determines which valid refinement is used. This affects
performance and plan shape, but not soundness because every selected result
carries its own coverage proof.

The `sourcesFor` obligation is quantified over every `Bindings` value, rather
than only substitutions actually returned by the matcher. This keeps the first
interface simple but can make user proofs stronger and less ergonomic than
necessary.

The immediate rule-list contract `SourcesCovered` remains unconditional. A
`Sources` value may now additionally carry a `SourceNormalizer`: a computable,
context-aware reduction with a semantic proof that at least one returned branch
is realised. This is how the MinimalPSK nonce analysis uses `Secret(A,B,s)` and
reachable `KU(s)` to surface `Reveal(X)` without introducing a separate
`SourceAnalysis` wrapper. If the normalizer declines a context with `none`, the
checker conservatively falls back to the immediate covering rules.

Normalizer selection still happens only after the directional schema matcher.
Consequently, a broad schema such as `KU(?x)` is needed when the producer query
is open; the normalizer can then inspect the context. A structured schema such
as `KU(senc(?m,?k))` is still not selected for `KU(?x)`. There is also only one
normalizer per selected `Sources` value, with no composition/overlap diagnostics.

The convenience `TermSourceRefinement` wrapper creates refinements only for `KU`
but can carry an optional normalizer. Fact-level refinements for `KD` or other
constructors can be written directly with `SourceRefinement`.

### 1.4 Refinements are used only by fact-producer reductions

Refinement lists are threaded through `checkReduction`, `checkPlan`, their
soundness theorems, and the `check plan using refs` tactic syntax. A `producer F`
reduction first validates the protocol-derived immediate raw certificate. If a
user refinement matches, its proof-carrying normalizer or sharper one-step cover
is used. With no matching refinement, the checker performs bounded recursive
raw-source saturation. Thus, `check plan` with `[]` means automatic protocol-only
preprocessing, not an empty or theorem-specific source table.

Refinements do not currently affect action-origin enumeration or other
reductions, and the selected rules still require the producer reduction to scan
their conclusions for matching instances.

## 2. Default source analysis

`rawSources F` remains the proved one-step coverage primitive. Above it,
`RawSources.Cert` names exact conclusion sites and checks both that every named
site is possible and that no non-clashing registry conclusion was omitted.
`rawSourcePreprocess` materializes and recursively composes those cases.

The default free-term analysis now provides:

- conditional message equations when directional projection matching cannot
  instantiate an open query;
- all producer actions, side conditions, premises, and producer-before-consumer
  ordering constraints;
- alternatives between producers and conjunction across all premises;
- dependency-graph loop detection with alpha-insensitive repeated-chain checks;
- bounded saturation, with explicit `loopBreaker`, `openKnowledge`,
  `depthBound`, and `unsupported` partial leaves;
- a proved conservative interpreter: every realized input reaches a realized
  saturated or partial branch.

The default bound is three processed open obligations per branch. Callers can
run `rawSourcePreprocess` with another bound; exhaustion never discards the open
`factInState` constraint. A user may handle such a leaf with a proved
`SourceRefinement` or explicit plan steps.

Still missing are simplification of impossible cases from accumulated
freshness/sort/equality constraints, a congruence solver for the emitted message
equations, a minimal loop-breaker set, and unification modulo equational
theories. Full finite-variant/equational parity with Tamarin is intentionally
deferred.

## 3. Attacker deduction

The registry already materializes generic attacker rules, including public
knowledge, attacker-generated fresh values, KU/KD coercion, constructor
application, network input/output, and destructor rules derived from declared
subterm-convergent rewrite axioms.

Several soundness ingredients also exist, including rule-outs for public terms,
attacker-generated fresh values, and constructor applications producing a fresh
secret. The recursive `Covered` abstraction exists separately.

The structural checker now exposes the data needed for a conservative
attacker-deduction chase:

- `consumes` now supports ordinary persistent facts through `factInState`
  (`K(s) -> KU(s)`), while retaining the specialised `frPremise` result for
  linear `Fr` facts;
- matched `producer` branches now expose their actions and substituted premises;
  `Fr` premises additionally receive a `frPremise` view, so ordinary producer
  recursion and freshness collisions are expressible;
- matched producer and action-origin branches expose rule identity and
  substituted side conditions, in addition to actions and premises;
- non-projectable producer conclusions add conditional message equations;
- every producer adds its strict producer-before-consumer ordering constraint.

More fundamentally, raw KD deduction has cyclic symbolic shape: `KD(t)` may be
produced from `KD(pair(t,x))`, which may itself come from a still larger carrier.
No fixed finite plan tree uniformly unfolds all such traces. The raw
preprocessor now computes cyclic fact classes from the registry dependency graph
and stops repeated alpha-insensitive shapes as explicit loop-breaker leaves.
`CyclicCover.lean` separately proves the well-founded semantic kernel for cyclic
back-edges. The remaining gap is automatic discharge of a partial loop-breaker
leaf as a checked cyclic cover; currently the user may provide that proof or a
sharper source refinement.

Producer and action-origin reductions still use exact syntactic constraint
lookup. Producer matching now retains non-projectable cases with equations, but
the checker does not yet solve or rewrite by those equations. Multiple
conclusion/action sites may also create duplicate branches.

`freshUnique` chooses the first two syntactically matching fresh-premise slots;
a plan cannot explicitly select a different pair when several are present.

These gaps still matter for automatically generated attacker-deduction plans and
the reveal branches of the remaining agreement lemmas, but no longer block the
first nonce-secrecy theorem.

## 4. Formula reductions and contradiction checking

The checker has a single NNF formula representation, but its reduction
vocabulary covers only part of that language.

Currently supported:

- conjunction decomposition into one strengthened branch;
- disjunction decomposition into two branches;
- exact complementary signed atoms;
- a special, sound instantiation of `∀ #i. ¬A@i` against an observed `A@j`;
- opening the positive action shape `∃ #i. A@i` at a fresh time slot;
- contradiction between an observed action and
  `∀ X : msg. ∀ #i. ¬A(X)@i` when the negative action's metas are exactly the
  bound message variable;
- contradiction between two distinct `ruleAt` constraints at the same slot;
- equality introduced by the fresh-uniqueness reduction.

Currently missing:

- general existential witness introduction beyond the positive action/time
  shape;
- general universal instantiation for message and time variables;
- quantifier-aware formula reductions beyond the two checked action shapes;
- direct closure of an explicit `ff` formula;
- arithmetic closure for inequalities in the Boolean structural checker;
- congruence or rewriting for message equalities;
- normalization or canonicalization of arbitrary symmetric equality atoms.

Formula lookup is syntactic and bound identifiers are not alpha-normalized.
Hand-written plans therefore depend on the reflector's exact term/time meta-ID
allocation.

The `contra` closer is deliberately small: it recognizes syntactic complements
and the universal negative-action shape. It is not a general Lean contradiction
tactic. The interactive `replay` tactic uses `omega`/`simp_all`, but that does not
extend the acceptance power of `checkPlan`.

## 5. Property DSL and shallow reflection

The deep `TraceFormula` language supports actions, time order/equality, message
equality, Boolean connectives, and message/time quantifiers. The user-facing DSL
and `check` reflector expose a smaller fragment.

Known limitations include:

- the DSL antecedent contains only observed actions combined with `&` and `|`;
- `check` reconstructs antecedent observations from the supplied plan. If a
  reduction consumes an action introduced later by the plan, direct matching may
  fail and the tactic falls back to reflecting the actual antecedent under the
  source-order universal message variables. More complicated antecedent
  disjunctions, associations, repeated observations, and reductions duplicated
  across branches remain brittle or unsupported;
- message equality exists in `TraceFormula`, but shallow equality reflection
  currently accepts only `Nat` timepoint equality;
- reflected message quantifiers use sort `.msg`; the DSL does not expose
  `.fresh` and `.pub` quantifier sorts;
- arbitrary user predicates, subterm predicates, natural-number message terms,
  and let-bindings are not part of the property DSL;
- only `GTerm` and `Nat` quantified domains are reflected;
- an unused Lean universal binder is treated as implication rather than as an
  `allM`/`allT` quantifier;
- the tactic expects the `GRuleRegistry.forallTraces` theorem shape and is not a
  general `Prop` reflection procedure.

Additional DSL restrictions:

- the outer property syntax requires at least one message and one time binder;
- the registry is resolved through the caller name `registry`;
- action/function names rely on constructor naming conventions;
- there is no general universal-message syntax, general implication syntax,
  term equality, truth constants, binder-sort syntax, or user predicates;
- timepoint reflection recognizes bound variables, not arbitrary time
  expressions.

There are also two overlapping tactic paths (`tamarin_check` and refutation
`check`) with different accepted fragments and certificate formats. Features in
one should not be assumed to exist in the other.

## 6. Refutation plans and automation

`Refutation.Plan` is finite proof data and `checkPlan` has a generic soundness
theorem. The current project direction intentionally assumes that a plan is
provided and checks it.

Limitations:

- `RefutationSearch` does not yet construct plans;
- there is no completeness theorem saying every valid property in a fragment
  has an accepted plan;
- plans refer to exact syntactic formulas and patterns, so changes in reflection
  order, binder numbering, or normalization can require plan updates;
- source branch ordering follows registry/source-list ordering and therefore
  affects the required ordering of plan children;
- the interactive `replay` tactic does not support every structural checker
  reduction (notably formula decomposition), so it is not a complete debugger
  for accepted plans;
- tactic-side plan inspection expects reducible concrete list/tree syntax rather
  than arbitrary opaque plan-producing definitions.

These are automation and ergonomics limitations, not soundness gaps: an accepted
plan is still lifted to a kernel-checked contradiction proof.

### 6.1 Zero-hint nonce-secrecy certificate search

MinimalPSK now synthesizes and checks the certificates needed for the first
nonce-secrecy theorem without rule-name, registry-site, provenance-path,
ciphertext-shape, or guard hints. This does not synthesize the surrounding
refutation plan: `nonceSecrecyWoHonestyPlan` remains supplied proof data, while
automation constructs the certificate carried by its generic
`triggerSecrecy` reduction. The plan checks with `checkPlan registry []`; no
`SourceRefinement` is constructed or supplied.

This search is downstream from the property-independent raw-source database.
Its `SecrecyProblem` is therefore proof-step input, not input to raw source
precomputation.

The current boundaries are:

- **Search is specialized and incomplete.** `AutoNonceAnalysis` and the two
  materializers are untrusted, MinimalPSK-specific search procedures. The
  property-facing `SecrecyProblem` (trigger pattern, protected term, and escape
  pattern) is currently written explicitly rather than extracted automatically
  from an arbitrary reflected formula. Candidate selection is heuristic and
  has no completeness theorem.
- **Checking is generic and fail-closed.** The Core checkers independently
  recheck registry coverage, matching, premise anchors, provenance paths,
  attacker-source disciplines, constructor guards, extraction protection, and
  output classifications. Search failure means only that no certificate was
  found. It is not a counterexample, and it does not weaken the soundness of an
  accepted certificate.
- **Provenance paths are deterministic.** Trigger and output tables may cover
  several registry sites, but every `ProvenanceCert.FactPath` hop must name one
  producer which alone covers every non-clashing origin of that intermediate
  fact. Facts with several possible producers need a future branching
  provenance-tree certificate; enumerating several independent linear paths is
  not enough for the current singleton-hop checker.
- **Discovery is fuel-bounded.** Protocol-state ancestry and symbolic
  extraction search share a finite fuel parameter, defaulting to `8`.
  Insufficient fuel yields unresolved evidence or synthesis failure. The fuel
  bounds discovery only: accepted paths are checked independently, and the
  semantic attacker-deduction theorems are not bounded by trace length.
- **The supported trigger explanation is narrow.** A trigger origin must show
  either direct honest `Fr(secret)` provenance or one accepted constructor
  input with an honestly fresh designated guard key. The accepted-input case
  can recover secret freshness from an exact honest replay, but does not yet
  express multi-stage acceptance, several alternative guards, or a branching
  combination of accepted inputs.
- **Output classification is conservative.** Every registry `Out` site must be
  classified as emitting the open escape action in the same rule or as carrying
  a checked honestly fresh guard. There is no general certificate case for an
  output which is irrelevant for some other semantic reason, nor for a
  disclosure established only by an earlier or later protocol step. Extra
  unclassified outputs therefore make synthesis fail safely.
- **The registry must satisfy the admitted attacker discipline.** The checks
  require the expected generated `KU` and `KD` producers, `isend` as the source
  of reachable `In` facts, freshness side conditions on `Fr` payloads, and the
  registry's `Fr`-generation uniqueness discipline. A custom attacker or input
  rule is rejected until the corresponding generic certificate interface is
  extended.
- **The checker-facing property shape is still specific.** The Core bridge
  proves `trigger(v) ∧ reachable KU(secret(v))` implies an existential instance
  of an open escape action. The checked reduction supports arbitrary trigger and
  escape schemas, but it does not relate the escape witness or time to the
  trigger valuation and therefore does not prove the stronger
  `Reveal(X)@r ∧ Honest(X)@i` branch.

Thus “zero-hint” currently means zero protocol-source hints for this
certificate-backed MinimalPSK plan step. It does not mean complete generic
protocol preprocessing or automatic plan construction.

## 7. Term theory and rewrite semantics

The intended trace term algebra is free and constructor-built. Destructor
symbols may appear in declared rewrite rules, from which attacker destruction
steps are derived, but destructor applications are banned from protocol fact and
action *patterns*. Section 7.1 records the remaining valuation-level gap.

Consequences:

- rule patterns cannot explicitly contain stuck destructor applications;
- protocol rules must encode successful destructor use through constructor
  patterns;
- equality is syntactic rather than equality modulo the rewrite system;
- variant-based matching and rewriting are absent;
- only the currently checked subterm-convergent rewrite-rule format is accepted.

Supporting general equational theories would be a substantially larger project
than lifting syntactic projection matching.

### 7.1 Ground valuation well-formedness is not yet enforced

The rule validator checks that pattern syntax has correct arities and contains
no destructor symbols. However, `GStep.valuation` is currently an arbitrary total
term valuation. A metavariable in a valid pattern can therefore be instantiated
with a ground function application of the wrong arity or with a
destructor-containing ground term.

Consequently, comments claiming that every term in every trace is well-formed
and constructor-only are stronger than the currently enforced semantics. This
needs either:

- a well-formed/constructor-only predicate on rule valuations and transitions;
- an intrinsically well-formed ground-term representation; or
- a proof that every parameter value is constrained by well-formed premises or
  side conditions, together with a rule-validity check enforcing that discipline.

Until then, the no-stuck-terms restriction is guaranteed syntactically for rule
patterns, not for arbitrary values substituted for their metavariables.

## 8. Trace reasoning not currently automated

The active checker does not provide general automation for:

- trace induction;
- arbitrary temporal arithmetic or ordering cycles;
- general guarded universal uniqueness conditions;
- joint reasoning where one observed action supplies facts needed while chasing
  another observation;
- action-at-a-known-time obligations such as `Honest(X)@i` unless they reduce to
  the currently recognized syntactic contradiction shapes.

Some supporting results exist for linear/fresh collisions and hidden-parameter
renaming, but they are not a general trace constraint solver.

## 9. MinimalPSK property status

In `TamaleanMinimalExample`:

- executable traces are constructed;
- the constant-role `running_implies_fresh` reachability property is proved;
- register/fresh collision and several structural formula examples are checked;
- the first target `Secret(A,B,s) -> not (Ex #j. K(s)@#j) |
  (Ex X #r. Reveal(X)@#r)` is proved by the accepted finite
  `nonceSecrecyWoHonestyPlan`, using an automatically synthesized and checked
  `triggerSecrecy` certificate with no source refinements;
- the full running/fresh-or-reveal statement is not proved;
- noninjective agreement is not proved;
- injective agreement is not proved.

The standalone nonce-based uniqueness argument used by injective agreement is
already implemented and proved. The full injective agreement theorem remains
blocked by its correspondence/Reveal branch and by composing that branch with
the guarded formula shape. The other remaining security properties chiefly
require attacker deduction, joint observation reasoning, and quantified formula
reductions.

## 10. Rough difficulty of lifting matcher limitations

There are now three materially different remaining targets:

1. **Solving the emitted free-term equations** — moderate. Raw producer cases
   already freshen both namespaces and emit a complete argument-wise equality
   decomposition. The checker does not yet orient, substitute, congruence-close,
   or detect occurs-check contradictions from those equations.
2. **Applying a structured refinement under accumulated equations** — moderate
   to high. `SourceRefinement.resolve?` still uses directional schema matching.
   A partial raw case can be handled manually, but automatic selection of a
   sharper schema may require solving its query equations first.
3. **Unification modulo rewrite/AC/DH-style theories** — high. This requires
   normalization or finite variants and theory-specific completeness arguments;
   it is the intentionally deferred full-parity item.

Producer premises, alternatives, conjunction, rule identity, side conditions,
conditional conclusion equalities, and ordering now form the checked free-term
vertical slice. Equational or finite-variant unification remains a separate,
substantially larger research stage.

## 11. Status of older design documents

The root design Markdown files are useful historical records, but several of
their milestone tables are stale. In particular:

- fresh/linear uniqueness and timepoint-bound work described as pending has
  landed;
- guarded negation and quantifiers are now representable but not generally
  reducible by the structural checker;
- `joint-conjunction-design.md` retracts its early sibling-fact proposal later in
  the same document;
- `clean-core-plan.md` is a blueprint rather than a current task list;
- the main `README.md` still primarily documents the legacy libraries.

Use this file and executable definitions/tests in `TamaleanCore` and
`TamaleanMinimalExample` for current status.

Some prose in older design documents is aspirational about general
`simp_all`/`omega`/`grind` closure. The verified Boolean checker instead has the
narrower behavior documented in Sections 3 and 4.
