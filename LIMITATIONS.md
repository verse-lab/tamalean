# Current limitations

This document records the known limitations of the active stack, `Tamalean.Engine` and
`Tamalean.Core` (with `Tamalean.Theories` and the example libraries), as of 2026-09-30.

The distinction between the following statuses matters:

- **Representable**: the syntax and deep embedding can express the property.
- **Checkable**: a supplied refutation plan can be verified for that property.
- **Searchable**: automation can construct such a plan.

At present, representability is substantially ahead of checking, and checking
is intentionally ahead of plan search.

Most items below are soundness-safe incompleteness: they cause a plan or match to
be rejected, retain conservative branches, or fall back to a broader source set.
Sections 7.1 and 8 are different—they are fidelity caveats in the formal trace
model: 7.1 requires an explicit invariant audit or strengthening, and 8 records
where a lemma's statement reads differently from Tamarin's. Section 3.1 is
different again: it records two deliberate differences from Tamarin's trace
semantics, and the theorem that makes them safe. Section 3.2 records Tamarin's chain
goals, which the search unfolds for the attacker facts no source abstracts, and the backstops
it needs without Tamarin's normal-form conditions.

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

A nonlinear schema such as `pair(?x,?x)` does not match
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
2. let refinement resolution return certified conditional cases, each with
   query-meta equations, and add those equations to the corresponding checker
   branch.

The second design is closest to Tamarin preprocessing. It requires a syntactic
unifier with separate schema/query namespaces, an occurs check, equation
constraints, a valuation soundness bridge, and checker support for applying the
resulting substitution or retaining the equations.

The existing `Bindings.toSubstOffset`, `freshVal`, and
`toSubstOffset_eval` machinery handles fresh *schema* parameters and should be
reusable. It does not currently solve or constrain query metavariables.

### 1.2 Matching is syntactic; comparison is modulo the theory

Matching operates in the free term algebra: the projection matcher and
refinement selection. There is no matching modulo associativity/commutativity,
Diffie-Hellman, XOR, multisets, or user rewrite equations, and no unification
modulo them beyond the two things below: the unification of a new node with its
goal, which is the part of unification that is valid for every carrier, and the
first steps for Diffie-Hellman and xor. No finite-variant preprocessing is
implemented.

**Unification of a new node with its goal: what every carrier allows, and no
more.** A reduction that adds a node for a goal (`producer`, `producerAt`,
`solveAction`, `solvePremise`, `chainStep`)
unifies the rule's pattern with the goal
(`Engine/Proof/Checker/NodeBinding.lean`), as Tamarin does when it inserts a
node:

- a parameter of the rule that faces a pattern of the goal is **bound** to it:
  the node's instance has that pattern, and no equation is recorded. This needs
  nothing of the theory;
- the equation of two applications of one symbol is **decomposed** into the
  equations of their arguments where the carrier normalizes argument-wise at
  that symbol (`GTheory.splitsAt`), and only there;
- every other pair is **kept as an equation** of the case.

What this is not:

- it is no unification modulo the theory. An equation of two applications of
  a symbol of the theory is kept whole and binds nothing: modulo
  Diffie-Hellman, `exp(?y, ?z) = exp('g', ~a)` does not give `?y = 'g'`. The
  closers decide such an equation, or the moves on equations solve it (below);
- **the reduction substitutes nothing in the rest of the context.** A
  metavariable of the context that faces a pattern of the rule stays in an
  equation, which the context's definitions read as its definition
  (`ctxDefs`). Tamarin applies the unifier to the whole constraint system.
  Here that is a reduction of its own (`substitute`, §4), which the search
  takes at once over Diffie-Hellman and not yet over the other theories (§6).
  Where it is not taken, a fact recorded earlier under that metavariable keeps
  its spelling, and the search restates it along the equation where it still
  has to chase it (`rewriteFact`, §6), a search step each;
- it is not sorted. A parameter with a sort (`~x`, `$A`) is bound to a
  metavariable or a name of the goal whatever the context says of that one's
  sort, and one that faces an application of a function symbol keeps its
  equation, where Tamarin's sorted unification rejects the pair for a term in
  normal form. The closers that compare a name with a term decide these
  (`sortedClash`, `atomDistinctClash`), a case in which one name is sorted
  both fresh and public, or a public constant fresh, is closed in Lean's
  context (§3.2), and a sorted metavariable equated with an application of a
  symbol with a table of variants is evaluated by them (`defVariants`, below);
- on its own it does not shorten the plans of the corpus. Of the 158 plans
  `certify` finds in it, 152 have the size they had: every plan over xor and
  over multiset union, and every plan over a model without an equational
  builtin but one lemma's, which loses a node. Four plans over Diffie-Hellman
  would gain a node: in `forward_secrecy`, the attacker's knowledge of the key
  `?9^?8` would be restated along the equation that defines the received `?9`
  as `'g'^~x` before it is chased, where the equation was part of a whole
  equation of two signatures before, which no step restated along. Over
  Diffie-Hellman the search substitutes that definition instead (§6), and
  those four plans take 44, 44, 43 and 22 nodes, where they took 46, 46, 45
  and 22 before the unification and would take 47, 47, 46 and 23 with it
  alone. What changes is the node a case records, and which equations a later
  step has to read.

**Unification modulo Diffie-Hellman and xor: the first steps only.** An
equation whose side is an application of a symbol with a table of variants in
the carrier, or an equation in a group the carrier records, is solved by
checked reductions (`Engine/Proof/Constraints/Irreducible.lean`,
`Engine/Proof/Checker/SolveFor.lean`), not by a unification algorithm:

- the split on the variants of the application (`variants`): one case per
  variant of the carrier's table for its symbol (`GTheory.variants`; under
  Diffie-Hellman, the five ways the carrier normalizes `exp(b, e)`), with
  Tamarin's normal-form condition N1 as a constraint of the branch
  (`Constraint.irreducible p`: the instance of `p`, with the valuation's values
  normalized first, is a normal form);
- the decomposition of an equation between two irreducible applications of
  one symbol into the equations of their arguments (`irreducibleEq`);
- the same split of an application where it stands, with no equation
  (`variants t t`): each case equates `t` with the variant's result, or marks it
  irreducible. The search takes it for the term of a `KU` it chases by the rules
  (§3.2);
- the same split, taken to a term whose normal form a constraint asks for
  (`Engine/Proof/Checker/DefVariants.lean`), which each case replaces by that
  constraint on the variant's result: the definition of a metavariable
  (`defVariants`), and a sort condition on an application (`sortVariants`).
  `~x = ('g'^~a)^?y`, the end of a chain of deconstruction steps equated with
  a fresh name, becomes `~x = 'g'^~a` (with `?y = one`), `~x = DH-neutral`,
  `~x = ?b` for the base `?b` of `'g'^~a`, or `~x = t` for an irreducible
  exponentiation `t`, and none has a solution; a source case that
  instantiates a rule's fresh parameter with the tower leaves the sort
  condition on the tower itself, with no equation, and the cases sort the
  variant's result. `variants` keeps the equation it splits: were that a
  definition, every reader of the context would still resolve the
  metavariable to the application (`ctxDefs` reads the oldest definition),
  and the equation of the variant's result with it through that;
- the solution of an equation in a group the carrier records for a
  metavariable that occurs in it once, at the group's level, with
  coefficient `1` or `-1` (`solveFor`; `GTheory.groups`, with the law
  `SymbolGroup.Law`; under Diffie-Hellman, the exponents, `mult` with `inv`
  and `one`; under xor, every term, `⊕` with `zero`, each its own inverse):
  `?E·~y = ?F·~x` becomes `?E = ?F·~x·~y⁻¹`, and `?m ⊕ ~k = ~n ⊕ ~k` becomes
  `?m = ~n`, which then is substituted, and the end of a chain through
  `d_xor_0`, `~r ⊕ ?k = h(…)`, becomes `?k = ~r ⊕ h(…)`. The equation is
  replaced by the definition, which implies it back. Tamarin unifies such an
  equation modulo AC; in a group the unifier is one definition, so this split
  has one case where Tamarin's may have several.

What this is, and is not:

- the kernel checks that the cases of a split **cover** every solution (the
  law of the carrier's table, `SymbolVariants.Cover`, proved for `exp` under
  Tamarin's Diffie-Hellman theory and kept by the frontend's destructor and
  ground layers). It never checks that a case is a unifier: a case that is
  none is unsatisfiable, and stays in the plan until a leaf closes it. The
  two splits that replace a constraint drop it and do not derive it back:
  that a case implies it is a property of a table whose cases are instances
  of the theory's equations, as those of `exp` are, and not of the covering
  law; under another table a case would say less than the context. The
  frontend records a table for `exp` only, and two groups: the exponents of
  Diffie-Hellman and the sums of xor. Multiset union has neither inverses nor
  a unit, so it is no group, and its equations are not solved so;
- **termination of unification is not proved**, and neither is the finite
  variant property. Every move adds a constraint its context did not have, or
  replaces an equation by a definition, and a search that does not finish
  ends out of fuel. The search splits each side of an equation once per path;
- **the case of `solveFor` may lack a metavariable of its context**: one that
  occurs only in the equation and cancels there (`?0·?9 = ?1·?9` gives
  `?0 = ?1`). The case says what the context says of the same valuation
  (`solveFor_extends`). Down a plan the name stays taken: the plan checker
  carries the supply of new names from the root, which only grows, so a later
  reduction takes its new metavariables above `?9`, and the plan checker's
  theorem in the form that extends the valuation is about every plan
  (`checkLeafPlan_extends`). A step tactic checks one reduction on a context
  by itself, from the context's ceilings: on the case alone `?9` is free
  again (`Tamalean/Test/Checker/SolveFor.lean` has both);
- **equations between exponents are solved only for a variable of coefficient
  `1` or `-1`**. The other linear moves over the integers (a change of
  variables for other coefficients, a root `z^g = d^g`) are not implemented,
  so `?x·?x = ~a` stays open unless every variable in it is a fresh name
  (`splitAtoms`). The search never solves for a variable with a sort (`~x`,
  `$A`), nor one the definitions identify with such a variable: a fresh name
  is no product. An equation whose only variables of coefficient `±1` are
  sorted stays as it is; where it has no solution (`~z = ~x·~y`, `~z = ~x⁻¹`),
  the degrees of the group close it (below), and the coefficients of the
  exponents refute it in Lean's context too (§4.1). Nothing is proved about
  progress: a leaf with an equation between exponents is not solved, and no
  trace is built from it. The exists-trace lemma `exec` of `dh.spthy` needs
  no such leaf: `certify 52` builds its trace from the first leaf of its
  search that gives one (§6);
- **equations between sums are solved only for a variable among the
  summands.** Under xor a metavariable that occurs among the summands of the
  two sides an odd number of times, and nowhere else in them, is solved for:
  it is the sum of the other summands, read off the normalizer, so `~k` is
  gone from the solution of `?m ⊕ ~k = ~n ⊕ ~k`. A one-time pad whose
  ciphertext `~n ⊕ k` is read by the pattern `m ⊕ k`
  (`Tamalean/Test/Spthy/spthy/xor_pad.spthy`) needs it: `certify` was stuck at
  that equation on three of its lemmas, and now proves them, the exists-trace
  one by a trace it builds. Here too the search never solves for a variable
  with a sort. What stays open:
  - an equation with no variable among its summands, such as
    `<~a, ~b> ⊕ ~c = <?x, ?y> ⊕ ~d`, which Tamarin's unification modulo xor
    solves by matching the summands of the two sides with one another: no
    move, unless every variable in it is a fresh name (`splitAtoms`). Two
    open leaves of the search on the pair-gap model (§6) end at one;
  - a fresh name equated with a sum of names that the context does not know
    distinct, `~z = ~x ⊕ ~y`: the equation defines the sorted `~z`, which the
    search does not solve for. The search judges the leaf closed by the
    degrees of the sum (two summands, a name one, modulo 2; below), and the
    multiplicities of the summands refute it in Lean's context too (§4.1), as
    they do a sum of two distinct names equated with `zero`, and a sum of two
    names equated with a hash;
  - a solution substituted into a sum is rewritten into its normal form
    (`normalize`, §6): `<~s, ?y> ⊕ (~c ⊕ <~s, ?y> ⊕ <~a, ~b>)` becomes
    `~c ⊕ <~a, ~b>`. That closes no leaf by itself. Sixteen open leaves of
    the search on the pair-gap model ended at a fact with such a sum, which
    no step supplied as it was written; none does now, and they end at what
    was behind it: a fact with the normal form that no step supplies either
    (eight), a step that takes one fresh name twice, which a closer now
    closes (`freshTwiceClash`, §4.1), or an attacker fact whose source case
    records no derivation. The search left 55 leaves open as before, one of
    them the attack. Since it closes such a step and reads the degrees of
    the group (below) it left 13: four at a fact that no step supplies,
    six at an attacker fact, two at an equation with no variable among its
    summands, and the attack. Since the chase bound and the last-resort
    bound defer a chase instead of withholding it, it leaves 18, one of
    them the attack;
- an irreducible pattern is about the pattern as written: under the sorted
  normal form of `mult`, `irreducible (mult(?a, ?b))` fixes the order of the two
  values, which Tamarin's condition modulo AC does not. The split never states
  it of such a pattern: it names an argument whose instance need not be a
  normal form by a new metavariable. Tamarin's condition modulo AC is a
  constraint of its own (`irreducibleAC p`): the normal form of the pattern's
  instance is that instance with the factors of the theory's AC symbols
  flattened and sorted (the carrier's AC canonicalization, `GTheory.acCanon`,
  the AC engine at the theory's AC symbols, with its law `ACCanonical`: it
  keeps the root symbol of an application, and every normal form is its own
  canonical arrangement). So it ignores the order and the bracketing of the
  factors, and an application under it has a normal form headed by its
  symbol, which the closer by heads reads (below). Decomposition
  (`irreducibleEq`), the variant split and the renaming of a source table's
  goal read only `irreducible`: `mult(a, b)` equals `mult(b, a)`;
- the search proposes these reductions only where it has no other move, so
  it does not solve the equations of a constraint system first, as Tamarin's
  simplifier does;
- a leaf with an irreducible application that cannot be one (equal to a term
  with another head, or with the arguments of a variant that rewrites it: an
  exponentiation over `DH-neutral`, over an exponentiation, or to the exponent
  `one`) is closed in Lean's context (§4.1), with the Diffie-Hellman group's
  lemma set; the search's test for it (`irreducibleClash`) compares patterns
  as they stand after the context's definitions, and does not see such a leaf
  when only the equations of the theory show it. Where an argument of the
  application is a metavariable that the context defines as an application of
  a symbol with a table (the base a split named, `?b = ('g'^~a)^~c`), the
  search evaluates the definition first (`defVariants`), and the test reads
  the variant's result. The test reads the table generically, so a theory
  that records one needs the lemmas in its lemma set for such a leaf. The part
  of the test that compares heads and sorts is a reflected closer the kernel
  evaluates (`irreducibleHead`): an irreducible application equated with an
  argument-wise application of another symbol, a name the context sorts, a
  name or another irreducible application of another symbol. It
  normalizes no term, so an exponentiation equated with `DH-neutral`, one with
  the exponent `one` or over an exponentiation stays in Lean's context;
- a construction node is marked irreducible (`constructionNormal`, Tamarin's
  N1 for the instances of a construction rule) at the symbols whose normal
  applications are their own normal forms, as the criteria's evidence names
  them: under normal deduction `exp` and `inv`; and irreducible up to the
  arrangement of AC factors (`irreducibleAC`) at the symbols whose normal
  applications are their own normal forms up to that arrangement: under normal
  deduction `mult`. A normal product is a `mult` node whose factors are those of
  its two arguments (`DHGroup.normal_mult`), so its normal form is its
  canonical arrangement (`DHGroup.DHCarrier.normal_mult_acCanon`): at most one
  argument has a denominator, so the normal form has the arguments' inverses
  as they stand. A product of two denominators would not meet the condition,
  its normal form has one inverse, `(y₁·y₂)⁻¹`, where the product has two;
  normal deduction keeps no such construction. A `ku_mult` or `ku_inv` node
  that would conclude an irreducible exponentiation is closed by heads
  (`irreducibleHead`), and neither is a case of `KU(exp(?0, ?1))`'s entry;
- **products have no table**: `mult` and `inv` are solved in the group only
  (`solveFor`). What answers a group term that faces another term is its
  **degree** (`SymbolGroup.degree`, `Engine/Theory/Groups.lean`): its atoms of
  a kind counted with their signs, of all atoms or of those with one head,
  modulo 2 under xor. A carrier's normalizer keeps it on normal forms
  (`SymbolGroup.DegreeLaw`: cancelling an atom against its inverse, or two
  copies under xor, changes no degree), and so does identifying atoms of one
  kind, so a group term whose degree is the same in every instance never
  equals a term of another. The search judges such a leaf closed
  (`Search.groupConflict`, run compiled, like the sort conflict): an equation
  whose sides differ in degree, or a sort condition on a group term whose
  degree is not a name's (`1`, and `0` at every head). An atom whose degree it
  knows is a sorted metavariable, a name, an application of a symbol the
  carrier normalizes argument-wise, or one the context says irreducible:
  `(~a·~b)·(~c·~d)⁻¹`, of degree `0`, is no fresh name, no hash and no
  irreducible exponentiation; `~a·~b·~c⁻¹`, of degree `0` at the hashes, is no
  hash; `~x ⊕ h(m)` and `<a, b> ⊕ ~c` are no fresh name and no pair. Such a
  leaf is closed in Lean's context by the theory's lemmas on degrees
  (`tamalean_dh_degree`, `tamalean_xor_degree`; `DHCarrier.degreeLaw` and
  `XorCarrier.degreeLaw` prove the law for every carrier the frontend builds
  over the theory), which the leaf tactics give `grind` on such a leaf only,
  with the carrier's argument-wise symbols stated (`LeafTheory.groupAttrs`,
  `Leaf.withGroupFacts`): on every other leaf they only cost instances, and
  with them `grind` did not close a Diffie-Hellman leaf a test pins
  (`Tamalean/Test/Tactics/GrindLeavesDHSynthetic.lean`). Nothing here assumes
  the model multiplication restricted: a model that sends `~x·~y` reaches the
  same leaves, and a leaf is closed only where no instance meets it. A product
  of degree `1` whose metavariables are all fresh names, sorted as a name
  (`~a·k₁·k₂⁻¹`), is one where some of them are one: the search splits on the
  pairs of its names (`splitEq`), and the closers refute the case where they
  are distinct. Where one step takes its names (`~a·~b·~c⁻¹`, from a rule
  with three `Fr` premises), a case that identifies two of them is a step
  that takes one fresh name twice, which its closer closes
  (`freshTwiceClash`, §4.1): such a product is no name
  (`Tamalean/Test/Spthy/ProductAtoms.lean`). What stays open: a group term
  with an unsorted metavariable whose coefficient is not `±1`
  (`h(m) = ?x·?x·?y`, which can have solutions, and for which no linear move
  over the integers is implemented); an application against a group term
  with an atom of its own head (`h(?0) = h(?3)·~a·~b⁻¹`, which has
  solutions); and an exponentiation that is not known irreducible inside a
  product, whose degree the search does not know;
- the searches on Tamarin's CSF'12 Diffie-Hellman examples reach these
  moves; §8 has where they end.

The one exception is in the untrusted plan search: a reuse lemma's guard is
matched against the context's observations modulo the theory, as Tamarin
matches it (both sides normalized by the carrier's normalizer, then matched
modulo AC; `MatchModulo.lean`), and the checker re-checks every instance the
search proposes. Like Tamarin's matching on normal forms, the matcher never
binds a variable to a unit and never undoes a cancellation. Unlike Maude, it
gives up (proposes no instance) on an AC pattern that repeats an unbound
variable (`x * x`). It also gives up on an AC pattern whose `k` unbound
variables would share the subject's `r` remaining elements in more than
`dealCap` ways (`k ^ r`), except in the search's last tier (`backstopMoves`),
which the search consults only where no other tier offers a move. It
matches a commutative but non-associative symbol positionally. Each of these
only costs an instance the search does not take, never soundness.

Comparison, by contrast, is modulo the registry's equational theory (§7):
constraints hold of normalized evaluations (`Constraint.holds`), message
equality is equality of normal forms (`GTheory.TermEq`), and clash checking uses
the theory's own clash test (`GTheory.clashTerm`: syntactic for the free theory,
gated by what the normalizer preserves for the AC and rewrite carriers,
`ClashGated.lean`, and closed terms only for a bare normalizer). The equations
that the unification of a new node with its goal keeps (above) are constraints
of the case, and the closer decides them modulo the theory (`checkCloserT`,
§4).

### 1.3 Refinement selection is first-match

`resolveSources` selects the first matching refinement. There is currently no:

- ambiguity or overlap diagnostic;
- specificity ordering;
- composition of multiple matching refinements;
- preprocessing cache or indexing by the outer fact/function symbol.

List ordering therefore determines which valid refinement is used. This affects
performance and plan shape, but not soundness because every refinement a proof
uses is certified for the traces the proof is about: over every trace
(`SourceRefinement.Sound`, the hypothesis `∀ r ∈ refs, r.Sound` of
`checkLeafPlan_sound_all`), or over the traces the model's redundancy criteria keep
(`SourceRefinement.SoundOn R.NonRedundant`, the hypothesis of `checkLeafPlan_sound`
and `checkReductionR_step`; below).

The `sourcesFor` certificate is quantified over every `Bindings` value, rather
than only substitutions actually returned by the matcher. This keeps the first
interface simple but can make user proofs stronger and less ergonomic than
necessary.

The immediate rule-list contract `SourcesCovered` remains unconditional. A
`Sources` value may additionally carry AND--OR source cases, certified with it
(`Sources.Sound`, `RefinedSources.Sound`). The outer
list is a disjunction; the `ingredientFacts` within each case are conjunctive.
The high-level intuition is that a term might have been constructed by either
case (thus, a disjunction) but requiring all ingredients of this case, i.e.,
the case's ingredients. A case may also state term equations
(`FactSourceCase.equations`), which its certificate proves with the facts. The
checker materialises the facts and the equations itself, so a refinement cannot
inject property-specific actions or contradictions. If a refinement declines a
context with `none`, the checker falls back to the immediate covering rules.

**A certificate is over every trace, or over the traces the criteria keep.**
`Sources.Sound`, `RefinedSources.Sound` and `SourceRefinement.Sound` are about
every valid trace. `…SoundOn NR` is the same statement with one more hypothesis,
`NR dt`, for a predicate `NR` on traces (`SourceSetsSound.lean`); for the traces
a model's criteria `R` keep, `NR` is `R.NonRedundant` (§8). A source certified so
may leave out the cases the criteria rule out. `…Sound` is the case of the
predicate that keeps every trace (`…soundOn_true`), it gives `…SoundOn NR` for
every `NR` (`….Sound.soundOn`), and a certificate over more traces gives one
over fewer (`….SoundOn.weaken`). Which tactic takes which:

- `certify` and the tactics that take a plan or a step by hand work over
  non-redundant traces, and take either certificate: their proofs go through
  `checkLeafPlan_sound` (a plan) or `checkReductionR_step` (a step), which take
  `∀ r ∈ refs, r.SoundOn R.NonRedundant`;
- `certify_all_traces` proves a lemma over every trace and takes the
  certificate over every trace only: its proof goes through
  `checkLeafPlan_sound_all`. Sources that have a certificate under the model's
  criteria alone are refused before the search, by name.

The plan check reads the sources as data and no certificate, so with a source
that is sound under the criteria only, `checkLeafPlan` can accept a refutation of a
context that a redundant trace realizes; the hypothesis of `checkLeafPlan_sound_all` is
what keeps that out (`Tamalean/Test/Sources/SourcesUnderCriteria.lean` has the
source, the context and the trace). Limits:

- no source of the library is certified under criteria only: the derived
  sources (§3) are sound over every trace, and the frontend registers no other.
  The test's source is for one fact of one model, with a proof by hand;
- the certificate is for the criteria it names. A statement over explicit
  criteria `R'` (`TraceFormula.HoldsNonRedundant registry R' φ`) takes sources
  certified over the traces `R'` keeps, and a model's sources, certified under
  the model's criteria, have no certificate for it unless `R'` keeps fewer
  traces and someone states that (`SoundOn.weaken`); the tactic then reports
  the missing certificate;
- reusable lemmas have no counterpart yet: a lemma another search may seed has
  to hold on every valid trace (§8).

A case may name the derivation it stands for (`FactSourceCase.derivation`, a
`DerivationShape`): how the attacker gets the queried fact from the ingredient
facts. No checker reads it, and a case without one is no error: it covers its
fact without saying how the fact comes about. A list of refinements whose every
case records a derivation that crosses no symbol of an equational theory has a
second certificate, `ExactSources` (`DerivationSound.lean`, §3), which no
tactic reads yet either.

Refinement selection still happens only after the directional schema matcher.
Consequently, a broad schema such as `KU(?x)` is needed when the producer query
is open; the refinement can then inspect the context. A structured schema such
as `KU(senc(?m,?k))` is still not selected for `KU(?x)`. There is also only one
selected refinement, with no composition/overlap diagnostics.

Refinements, hand-written or derived (§3), are `SourceRefinement` values for a
fact schema of any kind (`KU`, `KD`, or a protocol fact). The convenience
`TermSourceRefinement` wrapper (`SourceSets.lean`, unused by the models) expands a
`KU`-only term refinement, optionally with AND--OR cases, into a
`SourceRefinement`.

### 1.4 Refinements are used only by fact-producer reductions

Refinement lists are threaded through `checkReduction`, `checkPlan`, their
soundness theorems, and the `using refs` clause of every tactic that resolves
sources (`check plan using refs`, `certify using refs`, …). A `producer F`
reduction first tries the selected AND--OR refinement and
otherwise branches over `(registry.resolveSources refs F).rules`. Without
`using`, a tactic takes the registry's `DefaultSources` instance: a list the
model registers itself, else the list the `tamarin_theory` frontend derives from
the registry for a model without an equational builtin whose registry checks
pass (`RegistrySources.lean`, §3), else `[]` — conservative raw-source behavior
(`SourceSets.lean`). The refinements are data; a tactic that closes a goal also
needs their certificate, an instance of `CertifiedSources` for the list (the
frontend registers one for the sources it derives; a model registers one for
each list it names).

A model may also register sources that only its criteria make sound, as its
`DefaultSourcesUnderCriteria`, with an instance of
`CertifiedSourcesOn criteria.NonRedundant` for the list (§1.3). The tactics over
non-redundant traces then take both lists without `using`, these first:
`DefaultSourcesUnderCriteria.sources ++ DefaultSources.sources`; and for a list
of a `using` clause they accept either instance, also part by part of an
appended list. `certify_all_traces` takes the `DefaultSources` alone. There is
no default `DefaultSourcesUnderCriteria` instance, and the frontend registers
none: for every existing model the tactics run with the list they ran with.

Refinements do not currently affect action-origin enumeration or other
reductions, and the selected rules still require the producer reduction to scan
their conclusions for matching instances.

**Source tables are read by `solveAction`, not by `producer`.** An entry of a
source table (`SourceEntry`, `Sources/SourceCases.lean`) answers an action goal,
`KU(t)` logged at a slot, where a refinement answers a fact in a state; its cases
are contexts with nodes, edges and chains, where a refinement's are ingredient
facts and equations (`FactSourceCase`). So a table is no `RefinedSources`, and it
is not in the refinement list: the checker reads it from the criteria's data
(`CriteriaData.table`, empty in `RedundancyCriteria.checkerData`), and
`solveAction` at a slot without a node takes the cases of the first entry that
applies there, the rules' elsewhere (`tableSolveActionCases?`). A plan that reads
a table is proved by `checkLeafPlan_sound_table` (`…_all_table` over every
trace), which takes the table's certificate (`TableCoversOn`, given by
`SourceEntry.tableCoversOn` from its entries' `CheckedOn`); the step tactics
check with the criteria's own data and read no table.

**Graph sources: the format, the checker, and the sources an invariant proves.** A source in
the form of a part of a constraint graph (`GraphSource`,
`Sources/GraphSources.lean`) is a goal and its cases at a use. The goal is a
`KU` action, or any action, at a slot where the using context has no node, or,
as Tamarin's `PremiseG`, a node whose premise at a given position the source
solves. A case is a fragment of a context, as an entry's leaf is: nodes at local
slots with their premises exploited, edges and chains among them, `KU` actions
with orderings, equations and sort conditions. A source's certificate is in the
extending form every reduction's case has (`GraphSource.ExtendsOn`). A table
entry is a graph source (`SourceEntry.toGraphSource`, with its goal as an action
goal or as a premise goal), certified by its own certificate
(`SourceEntry.graphExtendsOn`), and the table's certificate is proved from its
entries' as graph sources (`TableCoversOn.of_graphExtendsOn`). The check at a
use is an entry's: the goal occurs (a node of the goal among the using context's
nodes, every other constraint in its expansion, `Constraint.foundInCtx`), the
use is below the supply, and the renaming is safe for every case; a source's own
test, its guard, only makes it decline. The plan checker's `solveAction`, at a
slot without a node, and its `solvePremise` take the cases of the first graph
source of the criteria's data that applies (`CriteriaData.graphSources`,
`checkReductionFromG`), before the table and the rules, as Tamarin's
`solveWithSource` does; a plan that reads graph sources is proved by
`checkLeafPlan_sound_graph` (`…_all_graph` over every trace), which takes each
source's certificate (`Test/Sources/GraphSources.lean`).

The sources an invariant proves are graph sources too, with their steps as
nodes (`Test/Sources/InvariantGraphSources.lean`): the exposure analysis
(`Exposure.graphSource`), the keyed origin (`KeyedOrigin.graphSource`) and the
possibility analysis of Diffie–Hellman keys (`PossCover.keyGraphSource`). Each
answers `KU(t)` logged at a slot without a node. A case names the step that logs
it: a `coerce`, whose `KD` premise stays open, or a construction whose
application can normalize to `t` (`CollapseLaw`: `exp`, `mult` and `inv` under
Diffie–Hellman, `⊕` under xor), and before it the witness the invariant finds, a
node with its premises exploited: the step of the rule that output the name at
a terminal site, for the exposure analysis; the receipt of an honest output of
the keyed term or its construction, for the keyed origin. An honest
Diffie–Hellman key has no case. Each certificate is the invariant's proof,
which finds the witness in the trace (`exposure_origin`,
`KeyedOrigin.source_steps`, `keyGuard_secret`), with the renaming lemma
(`GraphSource.extendsOn_of_goalCoversOn`, `GraphSourceCasesSound.lean`). On
LAK06 the extraction from the name's own outputs goes in front of the
analysis's cases (`TheoryExtraction.ownOutputGraphCases`,
`GraphSource.withCases`), which keeps the certificate.

The constructions at the goal are cases only over every trace: normal
construction, among the criteria of a model over Diffie–Hellman or xor, keeps
no trace in which a construction at a symbol of the theory concludes a term off
the theory's layer, such as a name or a signature. So such a source has two
forms. The one without those constructions is certified over the traces the
criteria keep (`DefaultGraphSourcesUnderCriteria`, `CertifiedGraphSourcesOn`),
and `certify` reads it. The one with them is certified over every trace
(`DefaultGraphSources`, `CertifiedGraphSources`), and `certify_all_traces`
reads it. The first certificate follows from the second
(`GraphSource.ExtendsOn.of_union`, `GraphSourceSplitSound.lean`): every case
left out has a construction at the goal at a symbol of the theory, which the
model checks by `decide` (`stepsAreTheoryConstructions`), and that construction
would conclude the goal's term, which is off the layer
(`onLayer_of_constructionAtGoal`). `dh.spthy`'s base model and LAK06 register
both forms. A model over multiset union whose carrier collapses no constructor
to a name registers one (`emitExposureSources`, `FreshSafeOnConstructors`),
which both tactics read: it has no construction at a collapsing symbol.
`certify` and `certify_all_traces` hand the graph sources to the search and to
the plan checker, in place of the model's default sources
(`DefaultGraphSources.refs`, none for these models). The search reads them as
the plan checker does: its cases are the plan checker's reduction's
(`Search.prunedCasesR` reads `checkReductionFromG`), it logs a `KU` in a state
where a graph source applies (`tableKuLog?`, `sourceApplies`) and solves the
logging by `solveAction` (`originMove?`), and the plan it returns is converted
with the same cases (`Search.leafPlanOf`). On the Diffie–Hellman case study
`certify`'s five plans have 217 nodes, against 250 with the source refinements
and 316 with the constructions at the goal; no verdict changes. Not there yet:

- the step tactics, `check` and the search for a trace read no graph source:
  they read the source refinements these restate (`DefaultSources`), which
  stay until the graph sources replace them;
- the completeness statements are about data whose graph sources are the
  entries of a table of the scope, with no table on the table path
  (`ModelScope.graphTable`, `GraphTable`), as the frontend registers a model's
  tables: the contexts the checker reaches follow the plan checker
  (`Reached`, `checkReductionFromG`), which is there the checker with the table
  (`GraphTable.checkReductionFromG_eq`), so each conjunct's arm for a table and
  each move lemma cover the cases an entry adds as a graph source. The models
  that register other graph sources, the invariant sources of Diffie–Hellman,
  xor and multiset union, are outside the scope (they are outside it by their
  carrier too); an entry is computed and checked with data that has no graph
  source (`TableScope.checked`);
- no precomputed goal for a protocol premise (Tamarin's `protoGoals`): the format
  admits a premise goal, and a checked plan on it is an entry, but no table has
  one, and the premises of protocol facts are solved by the rules;
- a use of a premise goal matches the instance of the goal's node against that of
  the node at the premise's slot, so a source is for one rule's premise; Tamarin
  matches the premise's fact, for every rule with such a premise, and rewrites the
  premise's position on the case's edges;
- a case keeps its equations as constraints, where Tamarin applies the case's
  substitution (as for table entries, §2).

## 2. Default source analysis

`rawSources F` is a proved conservative over-approximation: it retains every
registered rule with a conclusion that does not clash with `F` under the
registry's theory (`GTheory.clashFact`). It is exhaustive but deliberately
imprecise.

`rawSources` itself does not perform:

- full syntactic unifiability filtering;
- recursive KU/KD saturation;
- source-chain simplification;
- removal of impossible sources using sorts, freshness, or side conditions.

The derived refinements of §3 do part of this; they are supplied as refinement
lists (`using`, or a registry's `DefaultSources`). Any narrower result must carry
a coverage proof.

**Source tables.** Tamarin precomputes its sources by solving a goal once on an
empty constraint system. The counterpart here is a table of checked plans
(`Sources/SourceCases.lean`): an entry is a plan run on the bare goal, the open
leaves the plan checker returns are its cases, and one theorem covers every
entry of every model at every use of its goal (`SourceEntry.covers`; over every
trace `SourceEntry.covers_all`). A model's table is computed by an untrusted
unfolding of each bare goal (`Search/SourceUnfold.lean`) and emitted with its
certificate by the commands `source_table` (with the model's criteria) and
`source_table_all_traces` (`Tactics/SourceTables.lean`,
`Test/Sources/SourceTables.lean`): the kernel evaluates the plan checker on each
entry, and each contradictory leaf is a theorem proved in Lean's context. Not
there yet:

- the frontend registers every structural model's table with its criteria as
  its graph sources (`emitSourceTables`: `DefaultGraphSourcesUnderCriteria`,
  with its certificate, `SourceEntry.graphSources`), with or without derived
  source families, and its table over every trace (`DefaultGraphSources`) only
  where it derives no families: over every trace, where no criterion closes a
  case, the table's cases by sending rule multiply the branches of a search that
  fails (`MinimalPSK`'s nonce secrecy over every trace, in
  `Test/Search/DeadEnds.lean`: under a minute with the families, over twenty
  minutes with the table), so `certify_all_traces` keeps the families where the
  model has them. The frontend keeps an entry only where the
  kernel decides it is in the completeness statements' scope
  (`SourceEntry.scopeB`, `TableScope.of_scopeB`); the search solves a goal an
  entry left out by the rules. `certify` reads the table in place of the derived
  families, and the search solves a `KU` goal an
  entry applies to by `solveAction` (`originMove?`), logging a `KU` in a state
  first (`tableKuLog?`). `check`, `rclose`, the step tactics and the search for
  a trace read no table: they read the derived families, which stay until they
  go;
- the unfolding solves a premise with one producer through at most 4 edges
  (`tamalean.sourceTableDepth`), and not one whose producer is a rule already on
  the path from the sending step (a loop breaker, as in Tamarin); the bounded
  search that drops a branch has fuel 0 (`tamalean.sourceTableFuel`);
- a contradictory leaf of an entry's plan is an obligation of the entry's
  certificate (`SourceEntry.CheckedOn`); a leaf the search judges contradictory
  that `omega` and `grind` do not close is emitted as a case, which is sound and
  useless, and the command reports it (none on the four models of the test);
- no table over a theory that is no destructor layer over free constructors
  (Diffie–Hellman, xor, multiset union): its own deconstruction rules multiply
  the chains up to the search's bound on their steps, and the command refuses
  such a registry;
- only `KU` goals have entries, of a constructor application or of a fresh
  name: none for a protocol fact (a premise with one producer is solved inside
  an entry, through a bounded number of edges; an entry of a premise goal is a
  graph source, which the format admits, §1.4) and none for a destructor;
- **goals in normal form**: an entry of a symbol with a table of variants
  (Diffie–Hellman's `exp`) has the goal `KU(exp(?0, ?1))` with
  `irreducible (exp(?0, ?1))` (`Search.tableGoals`), as Tamarin's goal is a
  term in normal form: without it the entry covers every message
  (`exp(t, one) = t`). A use needs the condition in the using context, which
  the variant split before a `KU` is chased adds (`Search.kuSplit?`, which
  makes the split of a term with one case too where such an entry exists).
  Where a use's pattern for `?1` is a product, the renaming of a case's
  condition is safe all the same: a metavariable under the goal's own
  condition has a normal-form value, by the carrier's subterm law
  (`GTheory.subtermNormal`, `SourceEntry.normalMetas`). An entry declines
  where a substitution dropped the condition (the substitute of a definition
  must have normal-form instances by its shape to keep it), and the search
  then solves the `KU` by the rules;
- **no entries for the symbols of a recorded group** (`mult`, `inv`, xor's `⊕`)
  **or for union symbols** (`Search.groupSymbols`): no use could establish
  their normal-form condition, and Tamarin has no sources for its implicit
  symbols either. A `KU` of a product is solved by the rules;
- a case keeps its equations as constraints, where Tamarin applies the case's
  substitution;
- an entry applies where its goal's constraints occur in the context as they
  are, renamed; the goal of a fresh name, `isFresh` of the query, is found as the
  sort condition the `fr` node of the step that takes `Fr` of it brings
  (`Constraint.foundIn`);
- the renaming must be safe for every case at the use
  (`Constraint.renameSafe`), which is tested at each use, not once per entry.

**Open: retiring the exposure analysis.** The models over an equational builtin
get their sources from analyses checked over every rule (`ExposureCover`,
`InvariantCover`, `KeyedOrigin`, §3); the exposure analysis's cases record a
derivation only where deconstructions that need no key bring the name out of
the output. For
`certify`, the plan is to retire them model by model, once the model's lemmas
prove with its table of checked plans computed modulo the theory instead.
Whether `certify_all_traces` keeps the exposure analysis on a builtin model is
undecided: it uses it as today, and nothing makes it decline. Nothing is
retired yet, and no table over a theory is emitted (the command refuses one).
What each model still needs, besides goals in normal form (above):

- [ ] **Diffie–Hellman**: the signed example (`Examples/DH`: the hand-written
  `ExposureLaw`, `PossibilityLaw` and `SignatureCheck` sources, read by
  `Certified.lean` and `Lemmas.lean`; `Test/Reuse/LemmasDH.lean`), and the
  `.spthy` tests `Test/Spthy/DHExponent.lean`, `DHExponentProduct.lean`,
  `DHReceivedKey.lean`: a table over the theory under normal deduction (the
  command's refusal lifted where the criteria's forbidden patterns end the
  chains), a closer for a chain whose end its start cannot reach, a refined
  entry for `sign` (Tamarin's `types` lemma, by induction), and the table read
  before the generic `KU` source;
- [ ] **xor, LAK06** (`Examples/Xor`: the `ExposureLaw` sources, `Secrecy.lean`,
  `Lemmas.lean`; `Test/Reuse/LemmasXor.lean`, `Test/Attacker/XorGap.lean`,
  `Test/Search/DeadEndsXor.lean`, `Test/Sources/DerivationsXor.lean`): the
  criterion that no `d_xor` follows a `d_xor`, without which a chain through
  `d_xor` has no bound and the table is refused;
- [ ] **multiset union**: every model under `builtins: multiset`, whose
  frontend registers the exposure analysis's sources (`emitExposureSources`):
  `multiset_secrecy.spthy`, `multiset_forward.spthy`, `union_elements.spthy`,
  `union_gap.spthy`, read by `Test/Sources/MultisetSources.lean`,
  `Test/Attacker/UnionGap.lean`, `Test/Attacker/UnionGapBefore.lean`,
  `Test/FullAttacker/Multiset.lean`, `Test/Redundancy/UnionElements.lean` and
  `Test/Tactics/GrindLeavesMultiset.lean`: a chain step through `d_union` to one
  element of a known bag, and the lemma that such a chain ends at a
  sub-multiset.

## 3. Attacker deduction

The registry already materializes generic attacker rules, including public
knowledge, attacker-generated fresh values, KU/KD coercion, constructor
application, network input/output, destructor rules derived from declared
subterm-convergent rewrite axioms, for the symbols of an equational
builtin with cancellation (Diffie-Hellman, xor), Tamarin's
theory-deconstruction rules (`kdTheoryRule`, `Attacker.lean`), and, for
multiset union, Tamarin's union deconstruction (`kdUnionRule`).

The destructor rules are the ones Tamarin's `destructionRules` derives
(`AttackerRules.kdApplyRules`): a rule for every function application between
an equation's root and its right-hand side, so `dec(enc(g(x), k), k) = x` gets
`[KD(g(x)), KU(k), KU(k)] --> [KD(x)]` besides the outermost rule, and
redundant rules are removed as Tamarin's `minimizeIntruderRules` removes them.
The outermost rule of an equation with one carrying argument is named `kd_f`
after its destructor; the others carry Tamarin's names with `kd` for `d`
(`kd_0_0_dec_enc` for Tamarin's `d_0_0_dec_enc`).

A rule is redundant when another rule has the same conclusions and a subset
of its premises, an exact duplicate included. Removing it or keeping it
changes which rules a trace's steps may name, but not the messages the
attacker derives or the actions of the traces, so no lemma's verdict depends
on it. Two differences from Tamarin's rule set remain, and neither changes
those messages or actions:

- an axiom with a ground right-hand side keeps its outermost rule, which
  Tamarin omits because the attacker can build the right-hand side (the
  frontend puts ground equations in their own layer, so no generated model has
  one);
- minimization compares rules syntactically, as Tamarin does, but Tamalean
  numbers each equation's variables by first occurrence, where Tamarin keeps
  the names the equation uses. So the two can remove different redundant
  rules, in either direction. With `mc2(<x, y>, h(x)) = x`, Tamalean drops
  `[KD(<x, y>), KU(h(x))] --> [KD(x)]`, which implicit pairing's `kd_fst`
  makes redundant; Tamarin keeps it, because its `fst` rule is stated over
  `x.1` and `x.2`. With `f(k, senc(m, k)) = m` next to
  `leak(senc(m, k)) = m`, Tamarin drops `f`'s rule, which `leak`'s makes
  redundant; Tamalean keeps `kd_f`, because it numbers `k` first in `f` and
  `m` first in `leak`.

Under `builtins: multiset` Tamarin's attacker has two rules for the union,
taken modulo AC (`multisetIntruderRules`): `d_union: [KD(x ++ y)] --> [KD(x)]`
and `c_union: [KU(x), KU(y)] --[KU(x ++ y)]-> [KU(x ++ y)]`. Tamalean's has
these two, and no other rule at the union. `c_union` is the union symbol's
construction rule (`ku_mun`), and `d_union` is its union deconstruction
(`d_mun`, `AttackerRules.kdUnionRule`), which the frontend adds for the union
symbol alone; the union symbol gets no theory-deconstruction rule (the
`[KD(x), KU(y)] --> [KD(x ++ y)]` that the symbols of Diffie-Hellman and xor
get), since Tamarin has none for it. So the attacker rules of a multiset
model are Tamarin's, rule for rule, apart from the differences every model
has (no construction rule for a destructor, below; `fr`'s action, §3.1; the
equality check `iequality`, which concludes and logs nothing): the test
`Tamalean/Test/Attacker/UnionGap.lean` pins the generated list against the
message theory Tamarin shows. A step's premise is the
normal form of `x ++ y` at its valuation, so the one rule concludes every
non-empty proper sub-multiset of a deconstructed union, as Tamarin's rule
does modulo AC (`kdUnionStep_instance`, `UnionDeconstruction.lean`;
`Multiset.kdUnionStep_submultiset`, `Tamalean/Theories/Multiset/Attacker.lean`).
Without the rule the attacker who receives `~s ++ 'a'` never learns `~s`, and a
secrecy lemma that Tamarin falsifies is true of the model
(`Tamalean/Test/Attacker/UnionGap.lean` checks Tamarin's attack as a witness, and
`UnionGapBefore.lean` proves the lemma over the rules without it).
Tamarin's solver does not apply `c_union` in trace mode: it reads the `KU` of
a union as the `KU` of its elements, which it adds at earlier nodes
(`insertAction`). Tamalean states that as a redundancy criterion of a multiset
model, *union elements* (§8): on its non-redundant traces the elements of a
known union are known before it, and the checker splits a logged `KU` of a
union into its elements', which `certify`'s search does as soon as the `KU`
appears (§8). Three differences from Tamarin remain for a multiset
model, none of them in a lemma stated over every trace that does not mention
`KU`:

- **The construction of a union is binary.** `ku_mun` is the `c_union` of
  Tamarin's message theory, a rule with two premises, so a union of three
  elements is built from a union of two, whose `KU` is logged. Tamarin's
  solver never places a `c_union` node, so for it a known union needs its
  elements and nothing else: it verifies an exists-trace lemma with
  `KU('x' ++ 'y' ++ 'z') @ i` and no `KU` of a union of two of the three names
  (`no_two_element_union_public` in
  `Tamalean/Test/Spthy/spthy/union_elements.spthy`). In Tamalean that lemma has
  no witness in a model that sends no such union: the step that logs the `KU`
  of the three-element union is then a construction from a known union of
  two (an argument on the rules, not a theorem in Lean). Where the model
  sends the union the two agree: the attacker coerces it after its elements,
  which is Tamarin's trace and a non-redundant one
  (`no_two_element_union`, `Tamalean/Test/Redundancy/UnionElements.lean`). So
  a lemma that mentions the `KU` of a proper sub-union of a known union can
  have another verdict than in Tamarin, over every trace and over the
  non-redundant ones; a lemma on the `KU` of a union and of its elements is
  read as Tamarin reads it over the non-redundant traces.
- **A message variable for a part of a union.** Tamarin splits `KU(x ++ y)`
  into `KU(x)` and `KU(y)` for message variables `x` and `y`, as if each stood
  for an element. In one file it verifies
  `KU(x ++ y) @ i ⇒ ∃ j. KU(x) @ j & j < i` and falsifies its instance at
  `x = 'x' ++ 'y'`, `y = 'z'` (`part_before_union`,
  `part_before_union_instance`, same file). Tamalean's checker splits on a
  part of a union only when it denotes an element under every valuation (a
  term with a sort, an application of another symbol, a closed term that is
  no union), and the lemma with the variables is false over the model's
  non-redundant traces, as its instance is (`part_before_union_nonRedundant`,
  `UnionElements.lean`).
- **Nothing restricts what the union deconstruction concludes.** Tamarin's
  solver extends a deconstruction chain from the `KD` of a union by one
  element at a time (`solveChain`); Tamalean's `d_mun` concludes every
  sub-multiset, as the rule does modulo AC. No lemma's verdict depends on it
  (the rule logs nothing, and a `KD` fact is in no lemma), and no search
  chases a `KD` through a union: a multiset model's sources are the exposure
  analysis's, which name outputs and no deconstruction chain (below), and the
  checker's chain reductions, whose case for `d_mun` covers every split of the
  union, are steps of plans written by hand (§3.2).

Tamarin also gives the attacker a construction rule for every public function
symbol, destructors included (`c_sdec`, `c_fst`, …). So its attacker can build
irreducible terms such as `sdec(m, k)` for an `m` that is not an encryption
under `k`. Tamalean's default attacker cannot: it has no construction rule for a
destructor (`kuApplyRules` skips them), and every term of a trace is
destructor-free under the hypotheses of §7.1 (`DestructorFree.lean`). For the
lemmas Tamarin accepts this makes no difference, which is proved for every model
that meets the bridge's requirements (below; models without an equational
builtin can, with or without ground equations): no protocol pattern contains a
destructor, so such a term can be replaced by a public name that occurs nowhere
else. Such a construction rule would be a lawful rule: rule validity
(`GProtocolRule.valid`) asks constructor-only patterns of protocol rules only,
and that every rule of a registry is constructor-only is the registry's check
(`GRuleRegistry.constructorOnlyB`, part of `Grounded`), which the default
attacker and constructor-only protocol rules pass
(`GRuleRegistry.constructorOnly_of_default`) and which the destructor-freeness of
traces rests on. A registry records it in a flag with its proof
(`GRuleRegistry.constructorOnly`, `constructorOnly_sound`), which the frontend sets
once where it defines the model and the gates of syntactic matching read
(`CertCheck.lean`), so no proof checks the rules' patterns again (the flag
defaults to the check itself).

The attacker with those rules exists as a registry: the *full registry* of a
registry, `GRuleRegistry.withDestructorConstructions`
(`Tamalean/Core/FullAttacker/`), is its rules followed by the construction rule of
every destructor symbol (`AttackerRules.destructorConstructions`), over the same
theory, so that a model built the standard way has a construction rule for every
function symbol, as in Tamarin. Its statements are about the registry's equations
(its `ModuloTheory` instance), its flag says that it is not constructor-only, and
its traces include stuck terms: `Tamalean/Test/FullAttacker/FullRegistry.lean`
checks a trace in which the attacker builds `sdec('a', 'b')` and sends it. The full
registry has every trace of the registry, so for every formula a lemma that holds
against the full attacker holds against the registry's, and a witness or an attack
on the registry is one on the full registry (`Inclusion.lean`).

The converse is proved for the *stuck-invariant* formulas
(`TraceFormula.stuckInvariantB`: no `KU` action, time quantifiers guarded by
actions or by equalities with guarded time points, closed, every term pattern
constructor-only, no message quantifier over public names; Tamarin's
wellformedness check asks the last two of every lemma), on a model that meets
`DestructorConstructions.Requirements`: a normalizer that reads the model's destructor equations and has, at constructors, no equation but its
ground ones and those of a builtin theory whose normalization commutes with the
swap below (`GTheory.DestructorNormal`, `GTheory.SwapLaw`); a check the kernel
decides per model (`DestructorConstructions.okB`: the attacker's knowledge rules
the only ones concluding `KU`, with `coerce` and `pub`; fresh names from `fr` only;
constructor-only rules and side conditions; and a closed walk from the top of every
destructor equation, whose argument patterns apply argument-wise symbols only); and
where the attacker's knowledge comes from (`DestructorConstructions.KUOrigin`):
when he knows an argument-wise application he has not received, he knows its
arguments, or deconstruction steps give him its `KD`. Without cancellation the
first case always holds, the knowledge coming from the construction at the head
(`KUOrigin.of_roots`); under a theory whose constructions cancel, the second
comes from the normal-construction evidence the frontend emits for the model
(`KUOrigin.of_normalConstruction`, `Origin.lean`): the theory's deconstruction
rules replay the cancelling constructions back to a received term. Such a
lemma holds against the full attacker exactly when it holds against the
registry's, and has a witness against the one exactly when it has one against the
other, over normalized traces and modulo the equations
(`ModuloTheory.holds_withDestructorConstructions_iff`,
`ModuloTheory.sat_withDestructorConstructions_iff`, `Bridge.lean`). The proof
simulates a trace of the full registry by one of the registry (`Simulation.lean`):
every stuck term is swapped with a public constant that occurs nowhere else, which
`pub` builds, and a destructor construction that reduces is replaced by the walk
down its equation, through the deconstruction rules where the attacker received
the term and through his knowledge of the arguments where he built it. A ground
equation (`verify(sign(m, k), m, pk(k)) = true`) needs no case of its own: the
construction at its head (`c_verify`) is a rule of the registry, fired at the
swapped values, and the swap keeps the instances of the equation's left-hand side
and only those, so the step concludes the swapped normal form, `true` or the
unreduced check. Under a builtin theory the swapped normal form is renormalized
(`GTerm.swapNorm`): the swap followed by normalization is a renaming of normal
forms when normalizing at the theory's symbols commutes, up to normalization, with
every map that commutes with them (`GTheory.SwapLaw.theory`), which each builtin
proves for its carriers, with ground equations through `GTheory.swapLaw_withGround`.
Over multiset union the union's normal form depends only on the multiset of its
elements, so normalizing before or after the swap gives the same result
(`RTheory.UnionAt.swap_theory`, `Union.lean`), and the union never cancels, so the
knowledge comes from the constructions (`KUOrigin.of_roots`); a model with
`builtins: multiset` meets the requirements, with or without ground equations,
and its two lemmas hold against the full attacker
(`Tamalean/Test/FullAttacker/Multiset.lean`).
Over xor a sum's normal form depends only on the parities of its summands'
counts, so normalizing before or after the swap gives the same result
(`Tamalean.Theories.Xor.Swap.swap_theory`, for every normalizer that is xor's at
`⊕` and `0`, so for the ground layer over it too); xor cancels, and the walk takes
the deconstruction steps of `KUOrigin.of_normalConstruction` before the covering
rule. The LAK06 case study and three other models over xor (one with
`builtins: xor, signing`) meet the requirements, and LAK06's
`noninjectiveagreementTAG` holds against the full attacker
(`Tamalean/Test/FullAttacker/Xor.lean`).
Over Diffie-Hellman a canonical group expression is determined by the
coefficients of its atoms, the normalized image of a product has the sums of the
factors' coefficients, and the exponent layer follows by the tower rule
(`Tamalean.Theories.DHGroup.Swap.swap_theory`, for every normalizer that is the
group's at its symbols, so for the ground layer over it too); the group cancels,
and the walk takes the deconstruction steps of `KUOrigin.of_normalConstruction`.
The Diffie-Hellman case study (with its signature check as a ground equation) and
two other models over Diffie-Hellman meet the requirements, and `dh.spthy`'s
`ni_agreement_init` holds against the full attacker
(`Tamalean/Test/FullAttacker/DH.lean`).
MinimalPSK, `minimal.spthy` and a model with `builtins: signing` meet the
requirements, and their lemmas hold against the full attacker
(`Tamalean/Test/FullAttacker/Bridge.lean`).

What is not covered: a lemma that mentions `KU` is not stuck-invariant (the simulation logs
`KU` differently; §8).

**The tactics take a lemma stated against the full attacker**
(`ModuloTheory.Holds registry.withDestructorConstructions φ`, or `TraceFormula.Holds`
over it). `certify`, `certify_all_traces`, `check`, `check_open`, `refute_enter` and
the step tactics carry it to the registry's attacker through the bridge first, and
go on from there as with a lemma over the registry (§8). They find the model's
requirements as an instance, `FullAttackerRequirements`
(`Tamalean/Core/FullAttacker/Instance.lean`), which the frontend declares for every
model it generates: without an equational builtin, over multiset union, over xor and
over Diffie-Hellman, with ground equations or without (for a model with ground
equations, for it and for `baseRegistry`, the model without them). Most of the check
holds of every registry built the standard way, the default attacker's rules and then
protocol rules (`okB_of_default`), so the kernel decides only what reads the model's
protocol rules and destructor equations; a model with ground equations decides it once,
for `baseRegistry`, and carries it over to the model, whose rules are the same
(`okB_of_sameRules`). The declaration costs, in instructions retired by `lean` on the
model's file, 0.5–1.1·10⁹ on `dh.spthy`'s (+2 to 3 %, for its two registries; 0.05 s of
kernel time), and nothing that three runs tell from their own spread on MinimalPSK's and
LAK06's. The side condition is decided by the kernel when
the goal is entered. A lemma the bridge does not take is refused before any search,
naming the part that fails: `KU`, a time point that no action or equality with a
guarded time point guards, a formula that is not closed, a destructor in a term (by name), a quantifier over public names, or the
model. A model without the instance is one that failed the requirements, whose reason
the frontend records as a `FullAttackerDiagnostic`, with the parts of `okB` that fail
(`DestructorConstructions.checks`; no model the frontend accepts fails them so far), or
a registry built by hand without the instance. The
refusal points to the statement against the registry's attacker, and, for a formula
the bridge to non-redundant traces does not take either, to `certify_all_traces` or
to the statement over non-redundant traces. An exists-trace lemma against the full
attacker, and the negation of a lemma, need no condition: `certify` builds the trace
against the registry's attacker and lifts it by the inclusion. Where its search shows
that the registry's attacker has no such trace, it says that this says nothing about
the full attacker unless the bridge takes the formula, and `witness` checks a trace
written against the full registry directly, stuck terms included.
`Tamalean/Test/FullAttacker/Tactics.lean` proves this way, against the full attacker,
MinimalPSK's lemmas, two of the signing model, one of a multiset model, LAK06's
`helpingSecrecy`, one of a model over xor with `builtins: signing`, `dh.spthy`'s
`ni_agreement_init` and `forward_secrecy`, and one of `minimal.spthy`, and pins every
refusal.

**The frontend states a model's lemmas against the full attacker.** `tamarinProperty`
elaborates to `ModuloTheory.Holds registry.withDestructorConstructions φ`, and the
`.spthy` reader states the same for a lemma over every trace, and `ModuloTheory.Sat`
over the same registry for an exists-trace lemma. So a theorem stated with either is
about the attacker that applies every function symbol, as Tamarin's lemma is, and the
tactics cross the bridge to the registry's attacker, where the search and the checker
work, themselves: a proof script is what it was. What follows from that:

- **`K` only.** A lemma against the full attacker mentions the attacker through `K`,
  the action of his sending a message, which both attackers log alike. `KU`, the
  action of the steps that conclude his knowledge fact, they do not log alike, so the
  bridge takes no lemma that mentions it (§8). The frontend still elaborates such a
  lemma, and the tactics refuse it; a lemma on `KU` is stated explicitly against the
  registry's attacker, with the formula from `tamarinFormula`
  (`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)` for `certify`,
  `ModuloTheory.Holds registry (tamarinFormula …)` for `certify_all_traces`). The
  lemmas on `KU` of the examples and the tests are so stated: MinimalPSK's three on
  the payloads the attacker knows (`CertifiedProofs.lean`), the reused ones
  (`secrecy_KU` and the others of `Tamalean/Test/Reuse/Lemmas.lean`), and `dh.spthy`'s
  sources lemma `types`. Restated over `K`, a lemma on `KU` that has it in its
  antecedent alone is a lemma against the full attacker, which says of the attacker's
  sending a message what the other says of his knowing it, and which `certify` proves
  (`secrecy_K`, `secrecy_K_ordered`, `secrecy_K_ordered_honest`, `secrecy_K_eq`). Where
  the consequent of a lemma on `KU` says that the attacker knows a message, the
  restatement says that he sends it, which is another lemma, and false: `types` is of
  that kind, and so are MinimalPSK's three, `first_message_KU` and
  `chain_origin.spthy`'s `got_origin`, and each restatement is refuted by an attack the
  kernel checks (`first_payload_pair_over_K_false`, …, `types_over_K_false`; all in
  `Tamalean/Test/FullAttacker/Frontend.lean`).
- **A lemma on `KU` read from a `.spthy` file** is stated against the full attacker
  as every other, over every trace. That is not Tamarin's reading of it, which is
  over its normal dependency graphs (§8), and no tactic proves it there: it is
  restated by hand against the registry's attacker. An attack on it, and a witness of
  an exists-trace lemma on it, are traces of the registry's attacker, which `certify`
  and `witness` take as they are (`Tamalean/Test/Redundancy/UnionElements.lean`).
- **A time point that an equality alone fixes** (§8) fails the side condition of
  this bridge as of the one to non-redundant traces: stated with `tamarinProperty`,
  such a lemma is refused by every tactic, and it is proved, by `certify_all_traces`,
  as a statement against the registry's attacker
  (`Tamalean/Test/DSL/Equalities.lean`, `secret_step_honest`).
- **Reuse.** The tactics seed lemmas that hold on every trace of the registry's
  attacker. A lemma proved against the full attacker is one
  (`ReusableLemma.ofFullAttacker`, by the inclusion).
- **Proofs by hand** against the registry's attacker (an induction over its traces,
  as LAK06's `noninjectiveagreementTAG` and the transfer of `dh.spthy`'s lemmas from
  the model without its ground equation) end with the bridge, applied to the model's
  requirements and to the formula's side condition, by `decide`
  (`ModuloTheory.holds_withDestructorConstructions_of_holds`,
  `Modulo.holds_full_of_base`).
- **Cost.** A proof through the bridge has one application of it and the side
  condition's evaluation more; the plan and its check are the ones of the lemma
  against the registry's attacker. Measured with nothing else running on the machine,
  three runs each, before and after the statements moved: on MinimalPSK's
  `CertifiedProofs.lean` the kernel takes 3.9–4.2 s before and 3.8–4.0 s after, the
  search 1.5–1.7 s and 1.5–1.6 s, and `lean` retires 152.0–153.6·10⁹ instructions
  before and 152.7–154.1·10⁹ after; on `dh.spthy`'s `Certified.lean`, whose plans are
  checked over the model without its ground equation, the kernel takes 5.8–6.1 s and
  5.9–6.2 s, the search 4.7–4.9 s and 4.8–4.9 s, with 279.1–280.3·10⁹ and
  280.5–281.1·10⁹ instructions.

Several soundness ingredients also exist, including rule-outs for public terms,
attacker-generated fresh values, and constructor applications producing a fresh
secret. The recursive `Covered` abstraction exists separately.

The structural refutation checker's attacker-deduction chase has these pieces:

- matched `producer` branches now expose their actions and substituted premises;
  `Fr` premises additionally receive a `frPremise` view, so ordinary producer
  recursion and freshness collisions are expressible;
- matched producer and action-origin branches expose rule identity and
  substituted side conditions, in addition to actions and premises;
- a producer's conclusion is unified with the fact (§1.2): its parameters that
  face a part of the fact are bound to it, the others are renamed above the
  context's metavariables, and the equations the unification keeps are exposed;
- producer branches record that the producer came strictly before the consumer
  (`ltIdx`), and refined source cases place each ingredient fact before the
  query the same way (`FactSourceCase.materializeFrom`).

More fundamentally, raw KD deduction has cyclic symbolic shape: `KD(t)` may be
produced from `KD(pair(t,x))`, which may itself come from a still larger carrier.
No fixed finite plan tree uniformly unfolds all such traces. `CyclicCover.lean`
proves the well-founded kernel for a finite cyclic cover (back-edges are
sound because every followed premise lies before its producer). What bounds the
chase in a proof is a source refinement, and the framework derives such
refinements: for standard registries (`GRuleRegistry.Standard`: `Anchoring`,
`KeyedExtraction`, `ConstructorSources`), and, for atomic `KU`
facts, also over an equational builtin's rules (`StandardWith`:
`AtomicSources`). What those refinements ask of a model is derived from the
registry too (`RegistrySources.lean`): which terms to anchor, from the rules'
`Out` conclusions whose head passes the anchoring walk, and which rule variables
hold names, from the largest set of fact positions that always hold a fresh name
(`FreshPositions.lean`, whose invariant is proved once for every registry). The
`tamarin_theory` frontend registers the resulting list
(`derivedDefaultSources`) as the `DefaultSources` of every model without an
equational builtin whose registry checks pass. Otherwise it records why as the
registry's `SourcesDiagnostic`, which `certify` adds to a report that stops for
want of a source, and logs it under `set_option tamalean.sourcesInfo true`; MinimalPSK (`MinimalPSK.lean`)
and the model read from `minimal.spthy` (`Tamalean/Test/Spthy/MinimalSpthy.lean`)
use it, and neither has a hand-written refinement
(`Tamalean/Test/Sources/MinimalPSKDerived.lean` pins the derived list down). Models over an equational builtin get no derived sources (the
theory-deconstruction rules of Diffie-Hellman and xor build `KD` facts the
derivation reads as extracted from outputs, and a union deconstruction is no
destructor equation's rule); they get their sources from analyses checked over every rule
(`ExposureCover`, `InvariantCover`, `KeyedOrigin`). A model over Diffie-Hellman
or xor registers them in its own file; a model over multiset union gets the
exposure analysis's from the frontend.

**The sources of a model over multiset union.** The frontend registers the
sources of the exposure analysis as the `DefaultSources` of every model under
`builtins: multiset`, with their covering certificate (`emitExposureSources`;
for a model with ground equations, of `baseRegistry`, the model without them,
since the carrier's laws are stated for the builtin with destructor equations;
`registry` then records why it has none). They answer one query: the `KU` of a
fresh name that a protocol rule drew has one case per output through which
the name can reach the attacker, and none when there is no such output.

- The analysis is checked over every rule, and follows a name from a rule's
  conclusion back into a premise through argument-wise heads and, for the
  model's union symbols, through a union (`Exposure.strictSites`). That is
  what follows the attacker's union deconstruction, and a protocol rule that
  takes a union apart. It rests on the converse of the carrier's exposure law
  at a union, what a sub-multiset exposes, the multiset exposes
  (`Exposure.UnionExposure`), which the multiset theory's package proves from
  the elements of a normal form
  (`Tamalean/Theories/Multiset/Exposure.lean`). Without the union symbol the
  analysis rejects a multiset model at its union deconstruction, and a symbol
  with cancellation has no such law
  (`Tamalean/Test/Sources/MultisetSources.lean` pins both).
- The table of the analysis is computed by the compiled code when the model
  is read, emitted as data, and re-checked by the kernel
  (`<registry>_exposureTable_valid`).
- So `certify` proves the secrecy of a name that no output exposes: a key
  that only encrypts, a name sent only under a hash
  (`key_secret`, `hashed_secret`, `MultisetSources.lean`).
- The frontend registers the same analysis as a graph source, which
  `certify` reads in place of the sources (`emitExposureSources`, where the
  carrier collapses no constructor to a name, `FreshSafeOnConstructors`, §1.4).
  Its case for a name is a `coerce` whose `KD` premise is open, with the
  step that output the name before it; the search solves the premise by a
  chain from a received output, through the deconstructions. So it asks for
  the key of an encryption: `certify` proves the secrecy of `~s` sent only
  as `senc(~s ++ 'a', k)` under a secret key, which Tamarin verifies
  (`secret_s`, `MultisetSources.lean`), and which the refinement alone did
  not prove: its one case is that the encryption was sent.

What a multiset model's sources do not do, each of which stops `certify`:

- **No refinement follows a deconstruction under a key.** An open position
  is one a deconstruction can bring to the root, and the message of an
  encryption is one. For a name sent as `senc(~s ++ 'a', k)` the
  refinement's one case is that the encryption was sent; it does not ask for
  the key, so the tactics that read the refinements (the step tactics) do
  not prove the secrecy of `~s`. The refinements that follow a chain of
  deconstructions and ask for its keys are the derived ones (`Anchoring`,
  `KeyedExtraction`), which are stated for a structural carrier without union
  deconstruction: `deconShape_inversion` is false with the rule.
- **A chain through a union has no bound.** The graph source's `coerce` has
  its `KD` premise solved by a chain from a received output; a chain step
  through the union deconstruction leaves the `KD` of a union of unknown
  elements, which is again an output of some step, and the search chases
  such outputs until its fuel runs out (`secret_s` of `union_gap.spthy`,
  false, where the refinement's case recorded no derivation and the report
  said so: `Tamalean/Test/Attacker/UnionGap.lean`).
- **No source for the `KU` or `KD` of anything else.** The `KU` of a pair or
  of a union is split, and needs none. The `KU` of another application
  (`senc(…)`, `h(…)`) and every `KD` have none, as in a model over
  Diffie-Hellman or xor, and `certify`, which refuses raw sources for attacker
  facts, stops there.
- **Most cases of the refinement record no derivation.** A case records one
  only where deconstructions that need no key bring the name out of the
  output: the output itself, or a pair's projections
  (`ExposureCover.siteCase`). No trace is built from a leaf that used a case
  under a key or a union: the search for a trace, which reads the
  refinements, proves no exists-trace lemma there, and `certify` reports no
  attack on a false secrecy lemma of a multiset model whose name only a union
  deconstruction brings out (`Tamalean/Test/Attacker/UnionGap.lean`, above,
  and the attack by `witness`). The cases that do record one over a builtin, those extracted
  from the outputs of a name's own step through a symbol of the theory
  (`TheoryExtraction`, which the xor models put in front of their exposure
  source's), are not registered for a multiset model: no move through a union
  is stated (`TheoryMove`), and the frontend adds none.

The analyses and source theorems that are still stated for a registry without
union deconstruction (`StandardWith thys`, whose union symbols default to
none), and what each needs at the rule:

- the atomic `KU` sources (`AtomicSources`) and the `KU` sources at an
  argument-wise symbol (`TheorySources`) read only which rules conclude `KU`,
  which the classification gives for every list of union symbols; they would
  generalize as they stand. For a multiset model the exposure sources answer
  the atomic query;
- fresh origin and keyed origin are inductions over attacker knowledge
  (`knowledge_induction`, which has a case for the union deconstruction).
  Their case there needs that a subterm of the normal form of a sub-multiset,
  other than a union, is a subterm of the multiset's, which follows from the
  elements of a normal form (`GTheory.UnionCarrier.mem_bag`) and is not
  stated;
- the invariant analysis (`InvariantCover`) is checked over every rule
  already; no domain of it is about unions;
- the derived sources (above).

What covers a multiset model's registry besides (`StandardWith thys unions`,
`ProtocolSplit … thys unions`) is the classification of the rules that
conclude `KU` and `KD` (`ku_producer`, `kd_producer`) and the induction over
attacker knowledge.

Every case of the derived sources names its derivation
(`FactSourceCase.derivation`): a construction, the lift of a `KD` to a `KU`, or
an extraction from an output along a recorded path of deconstruction rules,
with the lift for a `KU` query. A case extracted from an output at a position
that the query does not determine also states the equation of the position and
the query (`positionEq`, `ConstructorSources.lean`), so it stands for no
instance at which the output does not contain the queried term. The cases of
the other sources name no derivation: the sources from the analyses over every
rule, and the hand-written sources of the Diffie–Hellman case study.

The exposure sources of the two xor models (LAK06 and the pair-gap test) have,
in front of the analysis's cases, the cases *extracted from the outputs of the
step that generated the name* (`TheoryExtraction.ownOutputCases`,
`Tamalean/Engine/Proof/Sources/TheoryExtraction.lean`): the output the context
records for that step, `KU` of every key crossed to reach the name in it, and
the derivation along that path. The path may cross a sum: the key is then the
sibling, cancelled by the theory's deconstruction rule `d_xor_0`
(`Xor.cancelMoves`), and the derivation is a shape modulo the equations
(`DerivationShape.extractModulo`, `extractLiftModulo`), whose steps name their
rule and the keys that are its `KU` premises. These cases do not cover: the
attacker can cancel a summand without knowing it (from `KU` of the sum and `KD`
of the summand, with `d_xor_1`), and a name can leave through another step's
output. So the analysis's cases stay, without a derivation, and the list keeps
its covering certificate, since more cases keep a cover
(`SourceRefinement.Sound.withCases`). A proof refutes both kinds of case; a
trace is built from a leaf that an extracted case solved. A model states the
moves through its theory's symbols as data (`TheoryMove`); only xor has them.
LAK06's graph source has the same cases as steps, in front of the analysis's
own (`TheoryExtraction.ownOutputGraphCases`, `GraphSource.withCases`): the step
that took the name, the receipt of its output, and the chain from the receipt
to the `coerce` of the name, which the search unfolds along the deconstruction
rules, `d_xor_0` included.

`DerivationShape.steps` (`Derivation.lean`) runs a recorded derivation on a
ground instance and returns the attacker's steps as witness steps, which the
witness check replays (`Tamalean/Test/Sources/Derivations.lean`). The steps
depend on the instance and on what the attacker knows there: a ciphertext or a
name is coerced, a pair is projected and rebuilt, a term without a fresh name
is built from public names, a known fact is not derived again, and an
extraction that would conclude a `KD` after the `KU` of the same term gives no
steps. Where the criteria include the fresh-names criterion
(`CriteriaData.freshNames`), an extraction to `KD` of a term without a fresh
name becomes the construction of its `KU` from public names. A step of a path
modulo the equations is the rule's instance at the current term and the named
keys, and it reaches what that instance concludes after normalization, which
is no argument of the current term: `d_xor_0` at `<~s, ~t> ⊕ ~m` and the key
`~m` reaches `<~s, ~t>` (`Tamalean/Test/Sources/DerivationsXor.lean`). This is
data, which attack extraction assembles (§6).

That the steps run is a theorem (`DerivationShape.run_sound`,
`DerivationSound.lean`), proved for each shape of derivation. From a state that
supplies the ingredient facts and that the knowledge agrees with, the steps
`run` returns are a *derivation run* (`Derivation.Run`): each fires, derives
one attacker fact that the knowledge before it lacked (its only conclusion,
with only `KU` logged), consumes nothing but the output an `irecv` receives,
and meets the criteria on single steps (no `coerce` of a transparent
application; under the fresh-names criterion no `KD` of a term without a fresh
name). The run ends in a state that yields the queried fact, and the knowledge
`run` returns agrees with that state. A case that records a derivation has
this as its certificate (`FactSourceCase.DerivationSound`), unless the
derivation is one modulo the equations (below); a list of sources
whose every case has it is *exact* (`SourceRefinement.Exact`, the class
`ExactSources`), and the frontend registers the instance for the sources it
derives (`derivedDefaultSourcesStructural_exact`), so MinimalPSK and the model
read from `minimal.spthy` have it and prove nothing for it
(`Tamalean/Test/Sources/DerivationCertificates.lean`). What the theorem asks,
and what it does not say:

- **a structural normalizer** (a model without an equational builtin or ground
  equations), and **a well-formed instance built from constructors**: a
  construction step concludes the application at the declared arity, in normal
  form, so at an instance with a wrong arity or a destructor symbol a step may
  conclude another fact than the one it is for. The queried fact's terms must
  therefore be shown well-formed and destructor-free by whoever applies the
  certificate (§7.1);
- **the state need not hold every ingredient fact, and need not end holding the
  queried one.** An extraction that resumes at a known `KD` does not need its
  output, which was consumed when it was received, and the lift does not read
  `KD` of a term without a fresh name (`Knowledge.Supplies`). Under the
  fresh-names criterion an extraction to `KD t`, for a `t` without a fresh
  name, leaves `KU t` and no `KD t` (`Derivation.Yields`);
- **the merges and the ordering of deconstruction before construction are not
  claimed for a trace.** They relate pairs of steps, also of different
  derivations. A run gives what an assembly needs for them: each step's fact is
  new to the knowledge threaded through the run, so the steps of one run, or of
  runs composed through one knowledge, derive no fact twice
  (`Derivation.Run.mergedKU`, `mergedKD`), and a step concludes no `KD t` for a
  known `KU t` where the criteria order the two. Two things `run` leaves to its
  caller: a construction (`construct`) does not look at whether `KD` of the
  term it builds is known, and the lift builds a term without a fresh name from
  public names even when its `KD` is known, which the ordering allows only
  because the fresh-names criterion keeps such a `KD` out of a trace. Between
  derivations, and between a derivation and the leaf's own steps, the solved
  check reads the steps the cases record (below);
- **nothing reads the certificate yet.** No tactic takes `ExactSources`, and
  the completeness statements take it only as a requirement of their scope
  (§6.1): that a trace built from an open leaf is a valid non-redundant
  trace is still decided by the kernel on each trace (§6), not proved once. The
  solved check (§6) reads whether the case that solved a fact records a
  derivation, not the certificate;
- the cases that record no derivation (above) have no certificate, so the
  sources of the Diffie–Hellman and xor case studies are not exact;
- **the shapes modulo the equations have no certificate.** `run_sound`,
  `FactSourceCase.derivationSound` and `RefinedSources.exact_of_recorded` take
  the hypothesis that the shape is none of them (`DerivationShape.modulo`). A
  step of a theory-deconstruction rule reaches a term that is no argument of
  the one it deconstructs, which the proof for an extraction uses, and a model
  with such rules has no structural normalizer. `run` still checks each such
  step at the instance, and the kernel checks the trace built from them.

A case also records the attacker steps of its derivation in the context it
adds (`FactSourceCase.concluded`, `built`), as the derived sources' cases do:
an extraction the `KD` that the receipt and each deconstruction step conclude,
each a recorded conclusion at a slot of its own before the query
(`pathSteps`), and a construction of `KU(f(t₁, …, tₙ))` the node of `ku_f` at
`t₁, …, tₙ` before the query, with the `KU` it logs, as a reduction adds a
step (`nodeBody`); a lift records nothing, since which projections it takes
depends on the instance. The case's certificate covers them as it covers its
ingredient facts (`ConcludedBefore`, `BuiltBefore`), and hand-written sources,
which record none, keep theirs. A list of sources whose every case records the
steps of its derivation, and no building step but a construction's, records
its steps (`FactSourceCase.RecordsSteps`, the class `StepRecordingSources`);
the frontend registers the instance for the sources it derives
(`derivedDefaultSourcesStructural_recordsSteps`), a requirement of the scope of
the completeness statements (§6.1). So the merges and the ordering of
deconstruction before construction, which the search and the solved check
read off the leaf, see the derivation's steps: where the attacker decrypts a
ciphertext he received and a construction case builds it again, the ordering
puts a `coerce` at the construction's step, and two rules at one step close
the leaf, as in Tamarin. The search does not chase a `KD` such a recorded
conclusion settles. Plans grow where the ordering then logs a key's `KU`, and
by the logging of a construction node's `KU` premises, which the search logs
and merges as it does a node's: MinimalPSK's nonce secrecy takes 103 plan
nodes, against 92 before, and its agreement lemmas three more each.

Producer and action-origin reductions also use exact syntactic constraint
lookup. The rule's conclusion, or its action, is unified with the fact or the
action looked up (§1.2): a case has the rule's node (identity, side conditions,
sibling actions, premises) and the equations the unification kept. Multiple
matching conclusions/actions may also create duplicate branches.

`freshUnique` equates every pair of slots whose fresh premise names the same
nonce (syntactically, or after substituting the context's definitions under a
carrier that keeps equations), and every pair of slots of `fr` steps that
generate it (after the definitions, under every carrier), so no pair has to be
selected.

These gaps do not block any of the `minimal.spthy` security lemmas: the secrecy
and agreement tiers (including injective agreement) are proved by `certify`
(`CertifiedProofs.lean`).

### 3.1 Deliberate differences from Tamarin: `fr` logs an action, and freshness is stated on it

Tamarin's built-in Fresh rule is `[] --[]-> [Fr(~x)]`: it logs no action
(`mkFreshRuleAC`, `lib/theory/src/Theory/Constraint/Solver/Reduction.hs`). That a
name is generated at most once is a condition on rule instances: two Fresh-rule
instances with the same conclusion `Fr(t)` are one node (constraint rule DG4,
`enforceNodeUniqueness` in `lib/theory/src/Theory/Constraint/Solver/Simplify.hs`).
Tamalean differs in two ways, on purpose:

1. **`fr` logs a built-in action.** The attacker's `fr` rule (`AttackerRules.fr`,
   `Attacker.lean`) is `[] --[Fresh(~x)]-> [Fr(~x)]`, where `Fresh` is the built-in
   `GAction.Fresh` (`GActionPattern.Fresh` in a rule). It is a constructor of its
   own, next to `K` and `KU`, so it is never a protocol action: no protocol rule can
   log it (`GProtocolRule.actionsProtocolOnly`), and a model's own action named
   `Fresh` is a `ProtoAction`. It has no surface spelling: in the property DSL and
   in a `.spthy` file, `Fresh(…)` is a protocol action, as in Tamarin, so
   `minimal.spthy`'s `Fresh(~n)` (logged by `I_1_send`) is read verbatim. A
   statement about the built-in action is written in Lean with the constructors;
   renderings print it `FreshBuiltin(t)`.
2. **Trace validity is stated on that label.** `GDetailedTrace.FreshUnique`
   (`Semantics.lean`) says that two steps whose labels contain the same built-in
   `Fresh t` are the same step. Tamarin's DG4 — two steps concluding the same
   `Fr t` are the same step — is the predicate `GDetailedTrace.FreshInstanceUnique`,
   a theorem here, not a definition, on every registry that passes the check
   described below.

The reason is refinement. A refinement proof relates an implementation's observable
traces to the model, so the generation of a name, and the assumption that it happens
once, must be on the trace. Stated on the label, the assumption is decided by the
observable trace alone: a trace of `Traces'` whose labels never repeat a `Fresh t` is
a trace of `Traces` (`GRuleRegistry.mem_Traces_of_mem_Traces'_of_freshUnique`),
and inclusion of observable traces transfers to valid ones
(`GRuleRegistry.Traces'_inclusion_to_Trace_inclusion`).

Both differences are safe:

- **Formulas that do not mention the built-in action keep their truth value.** Every
  step keeps its position, and only `fr`'s label, which is empty in Tamarin, gains
  one action; no step is inserted or removed. So on every trace, a formula that does
  not mention `GAction.Fresh` has the value it has without the action.
- **The two readings of freshness coincide.** On the traces of a registry that passes
  the decidable check `GRuleRegistry.frFromFreshB` (`Freshness.lean`), label
  uniqueness and DG4 are equivalent
  (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`). The check asks that every
  rule concluding `Fr p` or logging the built-in `Fresh p` have `fr`'s shape: no
  premises, the sole action `Fresh p`, the sole conclusion `Fr p`, and `isFresh p`.
  The equivalence uses the sole action and the sole conclusion; the empty premises
  are what make `FreshInstanceUnique` DG4, which is about the nodes of the Fresh
  rule.

  The check constrains only attacker-role rules. A protocol-role rule can neither
  conclude `Fr` (`conclusionsProtocolOnly`, Tamarin's well-formedness check 3) nor
  log a built-in action (`actionsProtocolOnly`), but attacker-role rules skip both
  checks. A hand-built attacker rule can therefore log `Fresh` or conclude `Fr` in
  another shape; its registry fails `frFromFreshB`, and the equivalence says nothing
  about it. Every registry built the standard way, the default attacker rules
  followed by protocol-role rules, passes the check
  (`GRuleRegistry.frFromFresh_of_default`), and the `tamarin_theory` command, which
  the `.spthy` reader goes through, emits every model in that shape. The case
  studies also check it by `decide` (`Tamalean/Test/Semantics/FreshLabel.lean` for
  MinimalPSK, `Tamalean/Test/Semantics/FreshLabelDH.lean` for `dh.spthy`, and the models'
  source analyses, which need it).

  On such a registry the valid traces are the executions Tamarin considers, step
  for step, and they differ from Tamarin's traces only in `fr`'s label. So every
  all-traces and exists-trace statement about a case study that does not mention
  the built-in action means what it means in Tamarin. That follows from the
  equivalence together with the first point; no single theorem states it.

A formula that does mention the built-in action says something Tamarin cannot
express: when a name was generated. That time is not canonical. A Fresh step has no
premises, so it can be scheduled anywhere before the step that consumes its `Fr`, and
an all-traces lemma about it quantifies over every such schedule. Only "generated no
later than consumed" is robust, as in `generation_precedes_use`
(`Tamalean/Test/Semantics/FreshLabel.lean`). A lemma that places the generation after
some other step fails, since the `fr` step can move to the start of the trace; one
that places it before some other step holds only if that step cannot come before the
consumer.

### 3.2 Chains of deconstruction steps

Tamarin solves a `KD` premise by a chain goal: it adds the node that receives some
output, and a chain from that node's `KD` to the premise (`solvePremise`), and it
unfolds the chain forward, one deconstruction rule at a time (`solveChain`, both in
`lib/theory/src/Theory/Constraint/Solver/Goals.hs`). Both checkers have the mechanism,
the one over every trace and the one over non-redundant traces, on the chain between two
positions of nodes, as Tamarin has it. The search unfolds it, for the attacker facts no
source abstracts.

What exists:

- the constraint `Constraint.chain s k t l`: the `KD` conclusion `k` of the step at
  `#s` reaches the `KD` premise `l` of the step at `#t` through edges and
  deconstruction steps. It means a path of the trace (`DeconPath`,
  `Tamalean/Core/Normalized/DeconChain.lean`): conclusion `k` of `#s` supplies the
  premise, or it supplies the `KD` premise of a later step of a deconstruction rule,
  from whose conclusion the path goes on, every link an edge as the trace's provider
  assignment says. Reading the provider assignment is what makes the case "the chain
  ends" an edge: a meaning that only asked for some chain of deconstruction steps from
  the one `KD` to the other would not say that the premise's provider is the chain's
  last step. A chain orders its two ends, which every reader of orderings reads in the
  expansion; `Constraint.holdsB` decides it on a concrete trace by walking back from
  its end along the provider assignment (`Witness.pathB`, proved sound); a leaf in
  Lean's context states it as its ordering and `DeconPath`;
- `Reduction.solvePremise t l` on a `KD` premise of a node, when the registry's
  evidence records that only `irecv` and deconstruction rules conclude `KD`
  (`RegistryEvidence.kdFromOutputs`): one case, a node of `irecv` at a new slot, which
  receives a new message variable, and the chain from its conclusion to the premise.
  The node's `Out` premise is a goal, solved next by `solvePremise` on it (Tamarin
  solves it in the same step). Without the evidence the premise has the cases of
  every rule that concludes `KD`, as any premise. The kernel decides the registry fact
  (`GRuleRegistry.kdFromOutputs`) once per model: the frontend registers it in the
  registry's evidence, which is no part of the criteria's data. Every registry of the
  examples and the tests passes, by evaluation (71 of 71, among them the models over
  Diffie-Hellman, xor and multisets and those with ground equations), and the evidence
  of each of the 60 registries the frontend generates records it. That includes the
  models over multiset union: the fact is about the registry, the reductions read no
  criterion, and the union deconstruction `d_mun` has the shape of a deconstruction
  rule;
- a `KD` in a state that is no node's premise, which a source case with a `KD`
  ingredient leaves, is chased as any fact in a state: `producer` by the rules that
  conclude `KD`, a node of `irecv` or of a deconstruction rule, whose `KD` premise
  `solvePremise` then solves by a chain. The search's last tier proposes that chase
  where nothing explains the `KD` (`explainMoves`);
- `Reduction.chainStep s k t l`: the chain ends, an edge from its start to its end,
  with the equations between the parts of the two `KD` terms; or its first link goes
  into the `KD` premise of a step of one of the registry's deconstruction rules, one
  case per rule whose `KD` premise the theory does not tell apart from the chain's
  start: the rule's node at a new slot, unified with the start (`NodeBinding.lean`),
  its conclusion recorded next to it, its `KU` premises logged before it, the edge into
  its `KD` premise and the chain from its conclusion. The merge of two `KD`
  conclusions, the ordering of a deconstruction before a construction, the fresh-names
  pattern and the cycle closer read such a step, each on the term after the context's
  definitions;
- both are sound on every valid trace, proved in the form that extends the context's
  valuation (`kdPremiseBranch_extends`, from `deconPath_of_premise`, which walks the
  provider assignment back from the premise to an `irecv` step;
  `chainStepAtBranches_extends`; `Tamalean/Core/Proof/Checker/KdChainsSound.lean`).
  `chainStep` needs no fact about the registry;
- `Tamalean/Test/Checker/Chains.lean` pins the cases of both reductions, where they are
  refused, and a trace that realizes them under a provider assignment written by hand.
  It proves, by plans written by hand with Tamarin 1.10.0's cases, the secrecy lemma of
  two models on which the derived sources decline: one that sends a received message on
  under a key, whose decryption of the wrapped message closes as in Tamarin (the
  ordering of the chain's step before the logging of the message, then a cycle), and
  one with asymmetric decryption. It also proves a lemma over every trace by a plan with
  two chain steps, which the plan checker over every trace checks
  (`checkLeafPlan_sound_all`): `got_origin` of `chain_origin.spthy`, which mentions
  `KU`, so that the bridge to non-redundant traces does not apply;
- once a step of the context concludes a `KD`, the search has the moves of the
  criteria for it, among its eager moves: it merges the step with another that
  concludes the same `KD`, orders it before a logging of the term's `KU`, whatever
  the term is, a message variable too, and first logs that `KU` where the context
  has it in a state, or adds the step that sent the message where the context has
  it as an `In` premise (`Search.orderLogMoves`). On the first model, from the
  context the hand plan has after the chain's step, the search's first move is the
  plan's (`kdBeforeKu`): the receiving step's node has had the step that sent the
  message, and its `KU` logged, since it was added. The leaf closes.

The search, where an attacker fact has no source (`Search.rawAttackerMoves`,
`Search.chainMoves`, `Tamalean/Engine/Search/RefutationSearch.lean`):

- an attacker fact that no source refinement abstracts in the context, which was a dead end
  ("no source"), is solved as Tamarin solves it: a `KU` that is no trivial goal (a message
  variable nothing constrains, a public name, an application the criteria split) by the
  rules that conclude it (`producer` over the registry's rules: the construction rule of its
  head, or a `coerce`), a `KD` premise of a node by a chain (`solvePremise`). These moves come
  only where the search has no other, after the chases of last-resort schemas and the moves for
  a leaf that is not yet a trace: a search that succeeded before takes the moves it took, so no
  plan changes
  (`certifyStats` on the examples and tests, but for the models without sources: identical);
- a `KU` whose term is an application of a symbol with a table of variants (Diffie-Hellman's
  `exp`) is split on them first, where it stands (`variants t t`, `Search.kuSplit?`, §1.2):
  every rule that concludes `KU` reads the head of the term, and `Y^~x`, with `Y` a message
  the attacker sends, stands for every normal form of its instances, `DH-neutral` and
  `'g'^~x` among them. The cases say what the term rewrites to, or mark it irreducible,
  against which the cases of the rules whose conclusion never has its head close at once
  (`irreducibleClash`). A term whose arguments' sorts leave it one case, its own (`'g'^~x`
  with `~x` fresh, `oneCase`), is not split, unless a source table has an entry for its
  symbol in normal form (`tableNeedsNormal`), whose use needs the condition the split adds;
  nor is one a normal-form condition marks. The
  secrecy of `Y^~x` in `dh_received_key.spthy` is false, and `certify` finds the attack, where
  it stopped at `rawChaseBound` before, its first case, a `coerce`, followed through other
  sessions' shares (`Test/Spthy/DHReceivedKey.lean`). No plan of the examples and tests
  changes. A `KU` that a source refinement abstracts is chased as before, and no other reader
  of a head splits first: the chain step's clash test, the tests on patterns of normal
  deduction and the solved check read an unmarked application as possibly anything, as before.
  The completeness statements (§6.1) are unchanged: their scope's carrier has no table of
  variants, over which no `KU` is split (`AttackerMoves.kuSplit?_eq_none`), and the split
  supplies no data of its own (`AttackerMoves.dco_of_kuSplit?`);
- the chains of a context are goals ranked before every other chase, as in Tamarin: the
  receiving node's `Out` premise first (`solvePremise`, by an edge), then the chain's first
  link (`chainStep`). A chain whose start is a message variable after the definitions waits;
- `KU` of an application of a constructor is an ordinary goal: the solved check no longer takes
  it as settled where its arguments' `KU` are (it still does for a head the criteria split),
  so a leaf must have its construction step, or a `coerce` with a chain. On the examples and
  tests, one leaf of a failing search that was solved is not any more (the initiator's side of
  the attack on nonce secrecy without its compromise escape, `Test/Search/DeadEnds.lean`, whose
  hash the last-resort bound then withholds);
- the solved check: every chain has ended, was unfolded, or waits at a message variable
  (`chainSettled`); a `KD` premise into which an edge or a chain leads is explained;
- `certify` proves `secret` of `chain_wrapped.spthy` (23 nodes) and of `chain_aenc.spthy` (77
  nodes), finds the attacks on `secret_no_escape` and on `secret` of `deep.spthy` and the witness
  of `secret_reachable`, and `certify_all_traces` proves `got_origin` (9 nodes), each as Tamarin
  does (`Test/Checker/Chains.lean`). On the raw sources alone `certify` proves
  `runningImpliesFresh` of `minimal.spthy` (72 nodes, 22 with the derived sources) and the
  corollary of nonce secrecy without it (`Test/Reuse/Lemmas.lean`).

Backstops of the search for these moves. None of them withholds a move: past each backstop, the
search defers the move to its last tier (`Search.backstopMoves`), which it consults only where no
other tier offers a move. So a search that takes a move in another tier takes the move it took
before, and the fuel ends a path that keeps taking such moves:

- `rawChaseBound` (3): `KU` facts chased by the rules on one path;
- `chainDepthBound` (3): steps of a theory's deconstruction rules, of the chains toward one
  premise. A step of a destructor rule is not counted (`Search.destructorRule`: a rule of a
  destructor equation, a builtin's or a model's own, told by its shape): it concludes a proper
  part of the term it reads, or a new message variable, at which the chain waits, so a chain of
  such steps ends by itself, and `certify` follows one of six steps (`chain_nested.spthy`,
  `Test/Checker/Chains.lean`). A chain through a theory's deconstruction rule need not end:
  `d_xor_0` reads any term `x` and concludes `x ⊕ y`, so the rule applies to every start, and
  the chain goes on from a larger term; on the xor gap's model with raw sources the starts grow
  `xor(pair(~5, ~6), ~7)`, `xor(xor(pair(~5, ~6), ~7), ?9)`, …, and over Diffie–Hellman a
  report names the chains the bound stops (`Test/Search/DeadEnds.lean`). The union
  deconstruction, whose `KD` premise is equated with the chain's start as a whole, is counted
  with them. Tamarin excludes such steps by
  its normal-form conditions (no two `d_xor` steps in a row, CSF'18's N13; no `d_exp` into the
  `KD` premise of `d_exp`; a deconstruction's `KD` premise headed by its symbol, the trivial
  variants dropped). Of Tamarin's restrictions of these rules every model over xor or
  Diffie-Hellman has one among its criteria, that the rule at the second argument of a
  commutative symbol is not used (§8). The others need, in their eliminations, a combined key:
  merging two `d_xor` steps from `KD x` with keys `y` and `z` into one with key `y ⊕ z` needs
  `KU(y ⊕ z)`, and when `y ⊕ z` is a single name the attacker has not derived it, and the
  derivation it has goes through new deconstruction steps (normal construction's route), which
  can form the same shape again. For Diffie-Hellman they are one criterion, normal deduction,
  proved for the models that pass the multiplication restriction, which have it among their
  criteria (§8): its forbidden patterns close the case of a rule Tamarin does not have
  (`d_exp_1`, `d_mult_0`, `d_mult_1`), of `d_exp_0` on a term that is no exponentiation and of
  `d_inv_0` on one that is no inverse, and of a `d_exp_0` directly after another. A chain from
  an output of such a model takes one `d_exp_0` at most before it ends: from `'g'^~x` it
  reaches `('g'^~x)^?k`, and neither `d_exp_0` nor `d_inv_0` follows. On the 44 lemmas of
  Tamarin's CSF'12 examples over Diffie-Hellman, 42 searches stopped at this bound before and
  none does now; the chain steps on the paths to their leaves are `d_exp_0` and the two
  projections alone.
  The bound counts the steps of the theory's deconstruction rules only (`Search.chainDepth`):
  a projection, or another step of a destructor rule, concludes a proper part of the term it
  reads and ends by itself, so a chain into `<a, <b, 'g'^~x>>`, two `kd_snd` and one
  `d_exp_0`, counts one step. The bound stays at 3. Past it, the search takes the next step of
  two kinds of chains only in its last tier, and the fuel ends such a chain:
  - a chain whose start has a message variable as its base, such as `?X^~y`, where `d_inv_0` and
    `d_exp_0` can alternate, since the tests on patterns cannot tell what `?X` is;
  - a chain through `d_xor`, for which the criterion is not proved;
- `rawLeafBound` (8): open leaves below the first such move of a path. Past this budget,
  `certify`'s search explores each later case by the steps that cost no fuel only
  (`goGreedyBudget`). The search drops no case. Each later case ends in one of three ways: the
  search closes it; it reaches a leaf with no move; or it reaches a leaf whose move costs fuel,
  where the search fails, out of fuel, and reports the leaf as not explored further. `refute`
  leaves such a case open, unexplored. Without the budget a failing search grew with the fuel
  like a power of two: LAK06's reader agreement, whose xor source declines the attacker's
  knowledge of a hash, had 146 open leaves at fuel 10 and 322 at fuel 14 (search alone, 9 s and
  50 s), and the search at the default fuel did not end within the hour; with the budget, the
  search leaves 33 leaves in 2 s. A search that succeeds has no open leaf, so the budget changes
  no plan. This is the one bound that does not defer its moves to the end: deferring the later
  cases' steps that cost fuel until after the rest of the search, with the fuel as the only
  limit, means exploring every case, as without the budget.

The pinned reports of failing searches over raw sources changed with this
(`Test/Search/DeadEnds.lean`, `Test/Search/DeadEndsXor.lean`, `Test/Spthy/MinimalSpthy.lean`).

What does not exist:

- no reduction unfolds a whole chain at once, as Tamarin's precomputed sources do: a
  chain of `n` steps is `n` nodes of a plan; no source table is built from chains;
- of Tamarin's normal-form conditions on chains, the clause of `forbiddenEdge` for two
  exponentiations is a forbidden pattern of the models with normal deduction (`kdTwice`, §8),
  and the `illegalCoerce` end case one of every model. Its clause for xor's rules and the
  computed rules of a chain from a union are not there. Its test of the root symbols a chain's
  end can have (`hasImpossibleChain`) is proved under Diffie–Hellman but read by no closer:
  on a trace with normal deduction a chain from `KD(o)` ends at a term at an accessible
  position of `o`, or at an exponentiation of the base of one (`DHGroup.chainEnd_of_deconPath`,
  for a registry whose destructions pass `DHGroup.chainReadersB`), and the Boolean
  `chainMayReach` (Tamarin's `possibleRootSyms`, decided by heads and positions) is sound by
  it (`DHGroup.chainMayReach_sound`). A chain that ends after one exponentiation leaves a leaf
  that equates `('g'^~x)^?k` with a term of another root. No closer closes it; the search
  decides it by the variants of the tower (§1.2): against `h(…)` by the split of the
  equation, and against a fresh or a public name, which the equation defines, by the split
  that replaces the definition (`defVariants`), or the sort condition where a source case
  put the tower in a rule's fresh parameter (`sortVariants`). The secrecy of `~x` after
  `Out('g'^~x)` is proved so (`Tamalean/Test/Spthy/DHExponent.lean`);
- no reflected closer for the case of the rule `pub` in a plan that traces the attacker's
  knowledge of a fresh name through the rules, in which one name is sorted both fresh and
  public. Tamarin's unification is sorted and has no such case. Here no reflected closer
  discharges that leaf: the sort closer reads a sort on a term that is no atom, and a head that
  an equation cannot have. The search judges it closed (`Search.sortConflict`), and Lean's
  automation closes it, where the translation lemma `Leaf.isFresh_isConst` says that no
  term is both (§4.1). The same judgement closes a leaf that sorts a closed term as the
  other kind of name, `isFresh('g')`, which a context has once an equation defines a
  fresh-sorted metavariable as a public constant, or where a chain ends at a constant of a
  message and the goal is a fresh name;
- every kind of constraint costs every proof, with or without a chain: the certified
  proofs of MinimalPSK and of Diffie-Hellman took 2.6% and 2.4% more instructions
  when a chain constraint was added to the type than before it, with the same plans.
  The kernel makes 264 and 432 thousand case analyses of a constraint on the two
  files, and each unfolds a term with one minor premise per constructor of the
  constraint type (505 nodes with seven constructors, 589 with eight). The position of
  the constructor in the type does not matter. What would remove the cost is fewer
  constructors, fewer case analyses per scan of a context, or a constraint type whose
  rarely read constructors sit under one.

Where the cases of `chainStep` differ from Tamarin's:

- Tamarin does not extend a chain that starts at a message variable: it waits until
  the variable has a value. The checker accepts the reduction there, with every
  deconstruction rule as a case;
- Tamarin drops the case in which a chain ends at a `coerce` of a pair (N2). Here the
  case exists, and the forbidden pattern `illegalCoerce` closes it;
- Tamarin excludes some pairs of consecutive rules (two exponentiations, two steps of
  an xor rule), and computes the rules of a chain that starts at a multiset union
  from the term. The reduction does neither: over an equational builtin it has one
  case per rule of the shape, which is sound, and more than Tamarin has. The criteria's
  patterns then close cases Tamarin does not have: the rule at the second argument of a
  commutative symbol (`d_xor_1`, `d_mult_1`, by `kdSecondArgument`, §8), and, for a
  model over Diffie-Hellman with normal deduction, the rules without a variant in
  Tamarin, a `KD` premise that is no exponentiation or no inverse, and an
  exponentiation directly after another (`kdUnadmittedRule`, `kdUnadmittedPremise`,
  `kdTwice`). Two steps of an xor rule in a row are not excluded. At a union
  that is one case for `d_mun`, whose `KD` premise `x ++ y` is equated with the chain's
  start as a whole (the union is not argument-wise), so that it stands for every split
  of the union modulo AC; no plan of the tests takes it.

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
- equality introduced by the fresh-uniqueness reduction;
- contradiction between an observed `P`/`Q` pair and the or-shaped escape
  `∀ X : msg. ∀ #r. ¬P(X)@r ∨ ¬Q(X)@i` at a shared syntactic witness;
- rewriting an observation or a reachable fact along a context
  equation (`rewriteObserved`, `rewriteFact`), and decomposing a function-headed
  equation into per-argument equations (`decomposeTermEq`). An equation one
  side of which the context records as no application is read after the
  context's own equations are substituted as definitions: `?y = h(h(?x))` next
  to the definition `?y = h(?x)` is `h(?x) = h(h(?x))`, and is decomposed; and
  when a substituted side is a metavariable, the equation of the substituted
  sides is added, which then defines it. The decomposition is refused below a
  symbol at which the theory does not normalize argument-wise, as before;
- substituting a definition (`substitute x t`): where the context has the
  equation of the metavariable `?x` with `t`, in either orientation, as a
  constraint or below symbols at which the theory normalizes argument-wise, and
  `?x` does not occur in `t`, the context with `?x` replaced by `t` in every
  other constraint, a node's instance included. The defining equation stays.
  It is Tamarin's application of its substitution to the constraint system
  (`substSystem`), for one definition, and is sound under every theory. It
  replaces less than Tamarin does in two places, each sound because a
  constraint left as it is holds as it did: a normal-form condition
  (`Constraint.irreducible`) has `?x` replaced only when the instance of `t`
  is a normal form whenever the values are (a metavariable, or an application
  at argument-wise symbols: not `'g'^~x`), and a formula in which a binder
  would capture a variable of `t` is left as it is, where Tamarin renames the
  bound variable. An equation below a symbol that is not argument-wise
  (`exp(?x, a) = exp(t, b)`) defines nothing, and is refused;
- opening a positive time existential `∃ #i. ψ`, whatever its body, at a
  fresh slot (`openExistsFormula`), and a message existential `∃ x. ψ` at a
  fresh metavariable (`openExistsMsg`), as Tamarin's `S_∃` does;
- instantiating the leading message and time universals of any context
  formula (a seeded lemma, or a universal of the negated goal) at bindings the
  plan supplies, dropping the disjuncts the context refutes and closing the
  branch when none remain (`instantiate`);
- moving attacker knowledge between facts and actions: a reachable `KU t` was
  logged as the action `KU t` (`kuLog`), and a logged `KU t` is reachable
  right after it, with no step in between (`kuFact`, recording
  `Constraint.adjacent`), each under a fact about the registry's rules that the
  frontend decides once per model and both checkers read (`RegistryEvidence`), as
  the uniqueness of fresh names reads that only `fr` concludes `Fr`. A received
  `In t` needs no reduction: its sending step comes with its node (below);
- equality introduced by the certified linear-lineage collision
  (`chainUnique` over `chainCollision_sound`), and by two consumers of such a
  lineage (`consumerCollide`);
- the producer of a fact at a slot the plan names (`producerAt`), where
  `producer` takes the frontmost occurrence of the fact;
- an action solved at its slot (`solveAction`), Tamarin's two arms: at a slot
  with no node, a case per action of a rule that can be it, the rule's node at
  the slot; at a node, a case per action of the node, with the equations of the
  arguments;
- the premises of a step that a reduction adds, exploited at once, as Tamarin
  inserts a node: a `KU` premise is logged before the step, an `In` premise gets
  the `isend` step that sent it (its edge, and its own `KU` logged before it), and
  an `Fr` premise the `fr` step that generated it (its edge), each under a fact
  about the registry's rules (`kuLogged`, `inOnlyFromSend`, `frOnlyFromFr`). The
  step a source case builds its fact with (a construction's `ku_f`,
  `FactSourceCase.built`) is exploited too (`FactSourceCase.checked`), and the
  case no longer places its arguments' `KU` in a state as well;
- the premise of a node by its position (`solvePremise`): a node of the
  providing step at a fresh slot, and an edge from its conclusion to the
  premise (`Constraint.edge`), which names the trace's provider of the premise
  (`Providers`); and edge uniqueness (`edgeUnique`), as Tamarin enforces it:
  two edges into one premise come from one conclusion, for every premise, and
  two out of one linear conclusion go to one premise. The search solves so the
  premises of protocol facts that no source refinement resolves, and the
  others through their facts (`producer`);
- merging two instances of a rule the context identifies as one step: the two
  nodes parameter by parameter (`nodeEq`), as Tamarin unifies two instances
  position by position;
- the case split of a negated ordering `¬(#a < #b)` into `#a = #b` and
  `#b < #a` (`splitNotBefore`, Tamarin's `S_{¬,⋖}`);
- case splits on whether two metavariables are equal modulo the equational
  theory (`splitEq`) and on the ways of identifying the fresh names of an
  equation (`splitAtoms`);
- the split of an equation whose side is an application on the variants of
  its symbol (`variants`), under a carrier that records a table of variants for
  the symbol (Diffie-Hellman's for `exp`), and the decomposition of an equation
  between two irreducible applications of one symbol (`irreducibleEq`), at any
  symbol (§1.2);
- the same split on the definition of a metavariable, or on a sort condition
  on an application, which the cases replace by the equation, or the sort, of
  the variant's result (`defVariants`, `sortVariants`, §1.2);
- contradictions compared modulo the equational theory after substituting the
  context's own equations (`openContra`), a sort condition or equation that
  the theory's normal-form heads rule out (`sortedClash`), and an equation that
  pairwise-distinct fresh names cannot satisfy, or of two terms without
  metavariables whose normal forms differ, two different names among them,
  fresh or public (`atomDistinctClash`), as Tamarin's unification fails on two
  different names;
- the occurs check (`occursClash`): an equation that, after substituting the
  context's own equations, is `?x = t` with `?x` strictly inside `t`. It fires
  only when every symbol on the way from the root of `t` to `?x` is one at
  which the theory normalizes argument-wise (`GTheory.argwise`): every symbol
  without equations, the constructors of a theory with destructor equations,
  the symbols outside the AC, Diffie–Hellman or xor part. Below any other
  symbol it declines, because the symbol may disappear:
  `?x = sdec(senc(?x, k), k)` holds for every `?x`. Tamarin's unification
  fails on such an equation below every symbol, on terms in normal form, so
  this check is narrower: `?x = sdec(?x, k)` and `?x = ?x * y` under an AC
  symbol without a unit have no solution either, and are not closed;
- contradiction between a time-guarded universal such as
  `∀ #j. ¬A@j ∨ ¬(#j < #i)` and an observed `A` that the context's `<`/`=`
  atoms order before `#i` (`timeGuardClash`), and between `¬(#a < #b)` and
  atoms that order `#a` before `#b` (`orderClash`);
- a cycle among the context's `<` atoms, taken between the classes of the slots
  its `=` atoms identify, as `#i < #j`, `#j < #k`, `#k = #i` (`cyclicOrder`,
  Tamarin's contradiction `Cyclic`). It reads the `<` and `=` atoms only;
- a slot the context orders strictly between two slots it says no step lies
  between (`Constraint.adjacent`, which `kuFact` records): one of the two is
  then ordered before itself by `before` (`adjacentClash`). The orderings must
  name the two slots as they stand: an adjacency whose slots the orderings
  reach only through an `=` atom is not refuted;
- a negated `#a = #b` whose slots the context's `=` atoms identify, in either
  orientation and transitively (`slotEqClash`). The "exact complementary
  signed atoms" above are compared as they stand, so they give `¬(#a = #b)`
  next to `#a = #b` only;
- an irreducible application that a sort condition says is a name, or that an
  equation of the context equates with a term whose normal form has another
  head, and an irreducible application whose arguments are those of a variant
  of the carrier's table that rewrites it, such as an exponentiation with the
  exponent `one`, the base `DH-neutral`, or a base that is an irreducible
  exponentiation (`irreducibleClash`). Patterns are compared as they stand after the
  context's definitions are substituted. The part of it that compares heads and
  sorts is also a reflected closer (`irreducibleHead`, below), which reads the
  condition up to the arrangement of AC factors (`irreducibleAC`) too: an
  application under it has a normal form headed by its symbol. The test reads
  that condition only through that closer;
- a step that takes one fresh name at two of its premises (`freshTwiceClash`):
  a node of the context two of whose `Fr` premises have one term after the
  context's definitions, on a registry whose evidence records that only `fr`
  concludes `Fr`. No step of a valid trace consumes `Fr t` twice
  (`fresh_consumed_once`: the trace produces it at most once). It reads the
  node, which a realized leaf does not state with its multiplicity.

The closers in this list are the search's judgement that a leaf is closed: they
run compiled, untrusted. The kernel evaluates only those that compare terms
modulo an equational theory (`atomDistinctClash`, `openContra`,
`clashEquation`), the step that takes one fresh name twice (`freshTwiceClash`)
and the criteria's forbidden patterns (§8), at a leaf a plan hints to them. A leaf any other closer judges closed is closed in Lean's
context (§4.1); the reductions read some of the closers' tests (`instantiate`
drops the disjuncts that `before`, the classes of the slots and the theory's
clashes refute), whose soundness stays proved.

Currently missing:

- direct closure of an explicit `ff` formula;
- arithmetic closure for inequalities in the search's closers,
  beyond chaining the context's `<`, `=` and adjacency atoms (`before`,
  `TimeGuard.lean`) and finding a cycle among its `<` and `=` atoms
  (`cyclicOrder`, `SlotClasses.lean`): no closer reads a negated ordering
  `¬(#a < #b)` that the context does not decide. A plan splits it
  (`splitNotBefore`). A negated equality `¬(#a = #b)` of two slots the context
  does not order is not split into the two orders, as Tamarin splits it: the
  trace built from a leaf gives two such slots two positions, in either order;
- congruence closure for message equalities: an equation is used one at a time
  (`rewriteObserved`, `rewriteFact`, `decomposeTermEq`), substituted as the
  definition of a metavariable by the closer that reads it (`openContra`), or
  substituted into the context by a plan's step (`substitute`, one definition
  at a time). So the occurs check reads an
  equation one side of which resolves to a metavariable: `?y = h(?x)` next to
  `?y = h(h(?x))` is closed only once a plan has decomposed the second on its
  substituted sides (`decomposeTermEq`), which gives `?x = h(?x)`;
- the time points of a disjunct that `instantiate` weighs: an ordering between
  two slots of one class is not refuted there (a negated `#a = #b` is, where
  the context's `=` atoms make its slots one class, `sameSlot`, as Tamarin
  substitutes such slots into one). The disjunct stays in the instance, and the
  closers read it once it is an atom of the context;
- normalization or canonicalization of arbitrary symmetric equality atoms.

Formula lookup is syntactic and bound identifiers are not alpha-normalized.
Hand-written plans therefore depend on the reflector's exact term/time meta-ID
allocation.

The `contra` closer is deliberately small: it recognizes the contradiction
shapes listed above and nothing else. It is not a general Lean contradiction
tactic. It is the search's judgement only: a leaf it judges closed is proved in
Lean's context (§4.1), and a leaf it does not judge closed is one the search
does not close, even where `omega` and `grind` would (`check_open` closes the
leaves of a supplied plan whatever the search judges).

### 4.1 Leaves closed in Lean's context

Every leaf of a proof is closed by Lean's own automation, except one that only a
closer modulo an equational theory without a lemma set for Lean's context or a
criterion's forbidden pattern closes, and one a closer modulo a theory judged
closed that Lean's automation does not close, which falls back to that closer
(below):
by `grind_leaf` on a leaf by hand; by `check`, `check_open` and
`check_open_partial` on every leaf of a supplied plan; by `certify`,
`certify_all_traces`, `certify_leaf`, `rclose` and the combinators that close a
leaf by a plan of the search (`chase`, `close_suffix`, `saturate`, `refute`) on
every leaf of that plan the search hints there; and by the step tactics
(`rstep`, `chase`, `origin`, `collide`) on every case of their reduction the
search's syntactic closer judges closed, at once
(`Tamalean/Engine/Tactics/LeafAutomation.lean`). The leaf's constraints become
hypotheses in one step (`Leaf.ctxRealized_elim`,
`Tamalean/Core/Proof/Leaves/Realize.lean`), over a valuation of normal forms:
a term is a constructor tree at the symbols the carrier normalizes
argument-wise and `T.normTerm` of the application at the others, a time point
is a `Nat`. The prelude states them as terms and the kernel checks that they
are the constraints' meaning; no `simp` runs. `omega` runs first, then `grind`
with the translation lemmas of the attribute `tamalean_leaf` only
(`Leaves/Lemmas.lean`: one rule per step, a step's premises and conclusions in
the states around it, sorts, the uniqueness of fresh names, the criteria's
merges and ordering, the carrier's alien-head and weak freshness laws over
atoms, sizes), and the lemma set of the registry's theory when the model has
one (`Leaf.LeafTheory`, which the frontend emits for a model over
`diffie-hellman`: the tower law, `mult` through `grind`'s AC module, an `exp`
node over an atom, and the coefficients of the exponent group,
`Tamalean/Theories/DHGroup/Leaves.lean`; over `multiset`: the union through
the AC module, a union no atom nor other constructor, and the multiplicities
and number of its elements, `Tamalean/Theories/Multiset/Leaves.lean`; and over
`xor`: `⊕` through the AC module, a summand's multiplicity modulo 2, and a sum's
summands as a polynomial in a ring of characteristic 2 for equalities by
nilpotence and the unit,
`Tamalean/Theories/Xor/Leaves.lean`), with its limits pinned; on a leaf the
search judged closed by the degrees of a group (§1.2), the theory's lemmas on
degrees besides, with the carrier's argument-wise symbols stated
(`LeafTheory.groupAttrs`). The tactics may fail; what they produce, the kernel
checks.

**The plans the kernel checks.** Every plan the kernel checks has an explicit
leaf for every case of every reduction (`LeafPlan`, checked by `checkLeafPlan`,
`Tamalean/Engine/Proof/Checker/LeafPlanChecker.lean`, sound by
`checkLeafPlan_sound`, and over every trace by `checkLeafPlan_sound_all`): no
closer runs on a case that is not a leaf, and each leaf has a hint, in Lean's
context or by one named closer (`NamedCloser`: `clashEquation`, `openContra`,
`atomDistinct`, `freshTwice`, a forbidden pattern, `irreducibleHead`), the only
test the kernel evaluates there.
A step re-derives its one reduction (`checkReductionR_step`) and keeps every
case: no closer prunes a case in the kernel. The search decides the hints
(`Search.leafHint`, `Tamalean/Engine/Search/LeafHints.lean`). Its judgement
that a leaf is closed is the closers' of §4, run compiled; the hint follows the
closer that closes the leaf:

- in Lean's context when it is one Lean's automation stands in for: the
  syntactic closer, the sort and head clashes, the closers on time points, the
  occurs check; the three that compare terms modulo the theory
  (`atomDistinctClash`, `openContra`, `clashEquation`) where the registry's
  theory has a lemma set for Lean's context (a `Leaf.LeafTheory` instance,
  which the frontend emits over Diffie–Hellman, xor and multiset union; the
  search reads it as `CriteriaData.theoryLeaves`) or the carrier is
  constructor-structural (a destructor layer over a free base, where the
  realized terms are constructor trees); and `openContra` where its
  contradiction is one of syntactic equality after the context's definitions
  (`Search.openContraSyn`); except a leaf whose first such closer is the
  irreducibility test (`irreducibleClash`), which goes to the reflected closer
  that compares the heads where that closes it (`irreducibleHead`, sound by
  `irreducibleHead_sound`): the kernel decides it by heads and sorts, where a
  proof in Lean's context reads the theory's lemma set;
- else by the first closer that closes it: a closer that compares terms modulo
  an equational theory without a lemma set, a step that takes one fresh name at
  two of its premises (`freshTwiceClash`, which reads the step's node after the
  context's definitions and the registry's evidence that only `fr` concludes
  `Fr`, sound by `fresh_consumed_once`: a realized leaf states the two premises
  as one fact, without its multiplicity), or a criterion's forbidden pattern.

The leaf tactics close a theory's leaves with its lemma set: made Lean goals,
all 87 leaves of the plans `certify` finds for the five Diffie–Hellman lemmas
of `Tamalean/Examples/DH/Certified.lean` close, among them the 11 the closer
`atomDistinctClash` judges closed (a DH term over a nonce said to be a fresh
name, which the weak freshness law or the shape of an `exp` node over an atom
refutes) and the 4 `openContra` judges closed (`(g^x)^y` against `(g^y)^x`, by
the tower law and the AC module). `set_option tamalean.certifyTheoryLeaves
false` keeps such leaves with their reflected closers, for measurements: on
`Examples/DH/Certified.lean`, whose 15 theory leaves are the most of a file,
Lean's context costs instructions and not kernel time (294 G against 279 G; the
leaves take 2.2 s against 1.6 to 1.7 s, the kernel 5.7 to 6.0 s against 6.0 to
6.4 s, two runs each, alone on the machine).

A leaf in Lean's context is proved first from the constraints the closer that
judged it closed needs: the search turns constraints off, in chunks and then one
by one, as long as that closer still closes the rest (`Search.leafKeep`,
`Leaf.ctxRealized_sublist`). On the Diffie–Hellman plans a leaf keeps two to
eight of some seventy constraints, and `grind` works on those and the
registry's facts; a leaf whose closer compares terms skips `omega`. For a leaf
`sortedClash` judges closed, the search names the clash (`Search.sortedWitness`:
a sort condition about a free constructor's application, directly or through a
chain of equations, or an equation the alien-head law forbids), and one lemma
of the proof library proves the leaf from those constraints (`Leaf.directProof`);
`grind` runs only where the search has no witness or the direct proof fails.
These are 55 of the 87 Diffie–Hellman leaves. If `grind`
does not close a leaf from those, the tactic proves it from its constraints
without the facts of steps (facts in states, premises, conclusions, consumed
fresh names, nodes), which no closer reads, when the closer closes those too
(`Search.leafKeepWide`), as before; a source table's leaves are proved from
these alone. The leaves go from the search to the tactic as data, and
the kernel compares them with the obligations the checker returns. A leaf the
search sends to Lean's context that `omega` and `grind` do not close falls back
to its reflected closer if a closer modulo the theory judged it closed (below),
and otherwise makes the tactic fail with an error that names the closer that
judged it closed and shows the leaf realized.

**A theory's leaf falls back; a generic gap is reported.** A leaf in Lean's
context that a closer modulo an equational theory (`atomDistinctClash`,
`openContra`, `clashEquation`) judged closed keeps that closer as its fallback
(`Search.LeafPlanData.fallbacks`). When `omega` and `grind` do not close the
leaf, the tactic checks with the kernel's evaluator that the closer accepts it
(it does: the search's test is the kernel's closer,
`Search.SearchCloser.holds_named`), hints the leaf to the closer instead
(`Search.LeafPlanData.fallBack`), and the kernel evaluates the closer on it when
it checks the plan; `tamalean.certifyStats` counts such a leaf as one by a
reflected closer as a fallback. The generic closers have no kernel version any
more, so there is nothing to fall back to: a leaf one of them judged closed that
`omega` and `grind` do not close is a gap between the search's judgement and
Lean's automation, and the tactic fails on it with the error above (so it does
for a fallback the kernel's evaluator does not accept). This is a deliberate
choice: such a gap is a missing translation lemma, to be added to
`tamalean_leaf`, and a proof never rests on a generic closer the kernel
evaluates in its place; a theory's leaf that falls back is a missing lemma of
the theory's set, which the theory's closer covers. No leaf of the tests and
examples is a gap, and only three fall back: a product of three distinct names
sorted fresh, which the Diffie–Hellman group's lemma set does not refute
(`Tamalean/Test/Spthy/ProductAtoms.lean`;
`Tamalean/Test/Tactics/GrindLeavesFallback.lean` makes two Diffie–Hellman leaves
fall back, with a lemma set for the model that states nothing;
`Tamalean/Test/Checker/LeafPlans.lean` pins the error). Of the
plans `certify` finds for MinimalPSK's lemmas, all 80 leaves go to Lean's context and
close (`Tamalean/Test/Tactics/GrindLeavesMinimal.lean`); so do all 87 of those
for the five lemmas of `Examples/DH/Certified.lean`, the 15 modulo the theory
among them (`Tamalean/Test/Tactics/GrindLeavesDH.lean` pins two of the
lemmas). Of the 587 leaves of the 129 plans `certify` and `certify_leaf` found in
the repository before the tests of group terms against atoms, 585 go to Lean's
context and close there, none by its fallback; the other 2 are a forbidden
pattern (`Tamalean/Test/Redundancy/FreshNames.lean`).
A plan written by hand is turned into one with explicit leaves by the same
conversion (`Search.leafPlanOf`); a leaf of it that the search does not judge
closed is left to Lean's context, which `check` refuses and `check_open` takes.

What Lean's automation does not close, so the hints send it elsewhere:

- a contradiction that needs the equations of a theory without a lemma set
  for Lean's context (none is left among the frontend's builtins), or what its
  lemma set does not state: beyond the lemma sets, `grind` sees `T.normTerm` as
  an uninterpreted function. The DH group's set covers the tower law, AC, an
  `exp` node over an atom and the coefficients of fresh names in a product; an
  `exp` over another base, or an exponent over other atoms, it does not
  describe. The hint does not see this (it is per theory, not per leaf): such a
  leaf goes to Lean's context, and falls back to its reflected closer there;
- a criterion's forbidden pattern: no lemma states a criterion as a fact about
  steps. The fresh-names criterion's (`kdFresh`) is the one `certify` relies on;
- what a plan's reductions add: where a fact or an action comes from is a case
  analysis over the registry's rules, its sources, which no lemma gives (the
  seed of the register collision, `Tamalean/Test/Checker/CheckVsCheckOpen.lean`,
  which `check_open_partial` hands back);
- shapes the lemmas do not state: the alien-head and weak freshness laws are
  for a binary symbol over atoms, the sizes for unary and binary applications,
  two rules are told apart by their names only (two distinct rules with one name
  are not), and no lemma is about a chain of deconstruction steps (a chain
  constraint is a hypothesis `DeconPath …` that no lemma uses).

Limits of the hints:

- the search judges a leaf closed by the closers: a contradiction no closer
  recognizes leaves the leaf open even where `omega` and `grind` would find it
  (§9);
- the hint for the three comparisons modulo the theory is per theory (whether
  it has a lemma set) and carrier, and for `openContra` per leaf, not per
  comparison: under an equational theory without a lemma set a leaf
  `atomDistinctClash` or `clashEquation` closes goes to the reflected closer
  even where `grind` would close it;
- the limits of `grind` matter where the theory does: at smaller limits 84 of
  the 87 Diffie–Hellman leaves close on their parts (the other 3, which
  `atomDistinctClash` judged closed, would fall back to it), and 81 on the whole
  leaf, as `grind_leaf` takes it (the limits are pinned, `Leaf.leafGrind`).

## 5. Property DSL and shallow reflection

The deep `TraceFormula` language supports actions, time order/equality, message
equality, Boolean connectives, and message/time quantifiers. The user-facing DSL
and `check` reflector expose a smaller fragment.

Known limitations include:

- the DSL antecedent contains observed actions, message equalities `s = t`
  (equality modulo the equational theory, as in Tamarin), timepoint equalities
  `#i = #j` and orderings `#i < #j`, combined with `not`, `&` and `|`;
- `check` reconstructs antecedent observations from the supplied plan. If a
  reduction consumes an action introduced later by the plan, direct matching may
  fail and the tactic falls back to reflecting the actual antecedent under the
  source-order universal message variables. More complicated antecedent
  disjunctions, associations, repeated observations, and reductions duplicated
  across branches remain brittle or unsupported;
- message equality is reflected only as equality modulo the theory
  (`registry.theory.TermEq s t`, which the DSL's `s = t` elaborates to);
- reflected message quantifiers use sort `.msg`; the DSL does not expose
  `.fresh` and `.pub` quantifier sorts;
- arbitrary user predicates, subterm predicates, natural-number message terms,
  and let-bindings are not part of the property DSL;
- only `GTerm` and `Nat` quantified domains are reflected;
- an unused Lean universal binder is treated as implication rather than as an
  `allM`/`allT` quantifier;
- the tactics expect a lemma stated by its formula:
  `ModuloTheory.Holds registry.withDestructorConstructions φ` against the full
  attacker (what `tamarinProperty` states, §3), `ModuloTheory.Holds registry φ`
  against the registry's, `TraceFormula.Holds` of either over
  normalized traces, or a statement over non-redundant traces
  (`ModuloTheory.HoldsNonRedundant registry φ` or `TraceFormula.HoldsNonRedundant`,
  §8). They are not a general `Prop` reflection procedure, and none enters a
  statement written in Lean over `GRuleRegistry.forallTraces`, which names no
  formula: such a statement is proved in Lean, or stated with `tamarinProperty`.

Additional DSL restrictions:

- the outer property syntax requires at least one message and one time binder;
- the registry is resolved through the caller name `registry`;
- action/function names rely on constructor naming conventions;
- there is no general universal-message syntax, general implication syntax,
  truth constants, binder-sort syntax, or user predicates;
- timepoint reflection recognizes bound variables, not arbitrary time
  expressions;
- as in Tamarin, every variable and timepoint of the `All` prefix must be
  guarded (`checkGuarded`): it occurs in an antecedent action, or an antecedent
  equality whose other side is guarded fixes it. Unguarded formulas are
  rejected;
- the DSL accepts a term that applies a destructor (`fst(x)`), which Tamarin's
  well-formedness check and the `.spthy` reader reject; `certify` takes such a
  lemma against the registry's attacker, but it is outside the scope of the
  completeness statements (§6.1), and its search can stop at a leaf it has no
  move for.

Lemmas can also be read from a `.spthy` file (`tamarin_theory_file`), in
Tamarin's own formula grammar. What the core cannot represent is an error
reported at its `path:line:column`, never skipped: among others restrictions,
`last(#i)`, predicates, the subterm relation, macros, the nat sort, processes,
equivalence lemmas, a lemma quantifier over fresh or public names, and a
reducible function symbol in a lemma term (the module doc of
`TamarinFile.lean` has the full list).

The legacy `tamarin_check` tactic path, which accepted a different fragment
with its own certificate format, has been removed; refutation plans are the
only proof path.

## 6. Refutation plans and automation

`Refutation.Plan` is finite proof data. A plan is either supplied (`check`,
`check_open`) or synthesized by the untrusted search (`RefutationSearch.lean`),
which `certify`, `certify_all_traces` and the step tactics run
(`RefutationInteractive.lean`); either way it becomes a plan with an explicit
leaf for every case, which the kernel checks with `checkLeafPlan`, over
non-redundant traces for every tactic but `certify_all_traces`, which checks
over every trace (§8), and whose leaves are closed in Lean's context or by the
one closer modulo a theory its hint names (§4.1).

Limitations:

- the search is one greedy pass (`goGreedyMin`), run once, with no backtracking
  or retry; a goal it does not close fails. The failure names one dead end among
  the leaves it could not close (`SearchGoals.lean`), with the path of moves to
  that leaf and the leaf drawn as `visualize` draws it. A leaf is *solved*
  (below), or the report names the first condition of the solved check it
  fails, and what the search has for that condition: the fuel ran out (with the
  move the search would take next); a gate of the search withholds the move,
  which is a missing source (the fact, resolved through the leaf's definitions,
  the step that consumes it, and the refinement that declined it) or a chain
  that waits at a message variable; the fact was solved by a source case that
  records no derivation, and the leaf is unverifiable; the checker accepts a
  move that the search does not propose there; or the checker accepts no move,
  and the search is *stuck*, which the report says in that word, with the
  reason where it is a gap listed below or the leaf is outside the scope the
  check is designed for. No bound withholds a move: past `chaseBound` and
  `lastResortBound` the search defers a chase, and past `protoChaseBound`,
  `reuseChainBound`, `rawChaseBound` and `chainDepthBound` it defers the move
  to its last tier, which it consults only where it has no other move, so that
  the fuel ends such a path. The report also lists the headlines of the other
  leaves that fail. Which reductions answer
  a failing condition is a table for the reports alone: nothing is proved about
  it;
- **the solved check.** A leaf is solved when it passes
  `SolvedForm.solvedB` (`Tamalean/Engine/Search/SolvedCheck.lean`), a Boolean,
  total and structural test of its context and of its certificate (the instance
  of each step and the source case that solved each attacker fact, recovered
  from the leaf's path and validated against the context). The context is read
  as it is: two instances of one rule at one step are one where their
  parameters are equal after the definitions, modulo the theory, as the
  search equates two nodes (`nodeEq`), and the construction takes two steps
  whose values have one normal form for one step (`SolvedForm.sameStep`).
  It is meant to say that the leaf describes a non-redundant trace that the
  trace's construction builds. **That is not proved outright**: the check is
  the definition on which a solved-form theorem (a solved leaf has a valid
  non-redundant trace that realizes it, and gives an attack) and progress (a
  leaf that is neither solved nor closed has a move the search takes) are
  stated, each with the gaps that remain as hypotheses (§6.1). Of the first,
  the last step is proved. The construction records, with its trace, how the trace realizes
  the leaf (`SolvedForm.buildRealized`, a `Witness.Realization`: the value of
  each metavariable of the context, and the time point of each of its slots,
  below), and a trace that replays, generates each fresh name once, passes
  the built-in criteria (`Witness.nonRedundantB`) and realizes the context
  under those valuations (`Witness.realizesB`) is a valid non-redundant trace
  that realizes the leaf
  (`Builtin.realized_of_realizesB`,
  `Tamalean/Core/Search/SolvedFormSound.lean`). That the construction's trace
  replays, generates each fresh name once and passes the criteria is proved
  too, on every leaf: an invariant the construction keeps by design
  (`SolvedForm.sound_of_buildRealized`, attack extraction, below); and that it
  realizes the leaf's steps, observed actions and sort conditions where their
  slots have time points, and its formulas but for the seeded lemmas and the
  universals (§6.1). What is not
  proved is that it realizes the rest of the context on every leaf the solved
  check accepts. Two models in the scope had a solved leaf whose trace
  falsified a formula of it, both through a public name the construction
  drew: a disequation and a universal it violated
  (`Tamalean/Test/Search/SolvedFormulas.lean`, which also pins a model whose
  solved leaf kept a universal while the saturation did not match its guard
  after the definitions); the construction's public names have a prime now,
  the saturation matches after the definitions, and `certify` finds the three
  attacks.
  `Tamalean/Test/Search/SolvedCheck.lean` tests that on every
  open leaf of the corpus: every leaf the check accepts builds a trace on
  which the kernel evaluates them to true, and the witness check against the
  lemma's negation too. (Two searches over MinimalPSK had leaves whose traces
  the criteria did not keep, the attacker building a ciphertext he had
  received, while a source case recorded its derivation as state facts only;
  the cases record the attacker steps of their derivations now, §3, which the
  check reads.) A report's "solved" therefore still means "probably
  false, a candidate attack": what makes an attack is the kernel's check of
  the trace `certify` builds.
  `Witness.realizesB` decides every constraint of a context on a witness,
  under given valuations, as `Constraint.holds` states it
  (`Tamalean/Engine/Normalized/ConstraintEval.lean`; sound by
  `Witness.ctxRealized_of_realizesB`): a fact in a state on the state the
  replay reaches, what a step has on the step, a sort condition on the normal
  form, and a formula by the witness evaluator (below), so a formula with a
  quantifier that evaluator does not decide is not found to hold. One more
  formula is decided, by what it says: that no step lies between two slots
  (the second is at most one after the first). The time points are the
  construction's, and nothing searches for others: a class of slots with a
  step is at the position of its step (where the trace already has the step's
  conclusion or its fresh name, at the step that concluded or generated it);
  a class without a step that observes an action, at the step that logs the
  action; and a class that only places facts in a state, or that only
  orderings and negated time equalities mention, at the earliest cut after
  every class the context orders before it at which the trace has concluded
  each of its facts. A time point is recorded only where it places
  its class (`SolvedForm.Group.placedB`): the step there is of the class's
  rule with its instance's values, or, for a class without a step, logs the
  class's actions and concludes what the class records, and the state there
  has the facts the class places in it; where the step found is another one
  (the trace had what the class's step concludes, from another step, or the
  criteria put a `coerce` in its place), or the state lacks a fact (a linear
  fact consumed before the cut), the class gets none; so does a class whose
  time point would break an ordering of the leaf with a time point recorded
  before (`SolvedForm.orderedB`), or would be that of a class the leaf
  separates from it by a negated time equality (`SolvedForm.apartB`). The
  construction's state carries this (`SolvedForm.Built.Sound.placed`,
  `ordered`, `apart`), and the realization is read off a run that gives a
  time point to every class of the slots at which the leaf places something,
  and of the slots of its orderings, negated time equalities, edges and
  chains (`SolvedForm.constructPlaced`, `SolvedForm.needsTimePoint`); a run
  that does not is a failure of the solved check's last condition. No solved
  leaf of the corpus is such a leaf.
  The check is asked of open leaves that the checker reaches from a seed of
  the scope (§6.1), and does not test what a closer or a forbidden pattern
  closes (a negated equality of two slots of one class, a cycle, a refuted
  negated ordering, a slot between two adjacent ones, a step that takes one
  fresh name twice, a `coerce` of a transparent application, a `KD` of a term
  without a fresh name), nor what the invariant of reached contexts gives
  (every step a node of a rule of the registry, its actions observed, every
  universal guarded). The conditions, in the order they are tested, with
  Tamarin's counterpart: equations and sorts (a solved equation store, sorted
  unification, and the instance of every irreducible pattern a normal form);
  classes and instances (one rule instance per node); the layout (every
  negated ordering decided); the steps' instances (a node is a rule
  instance); supplies (every premise has an edge: here, every premise of a
  linear protocol fact of a node has one, every other occurrence of a
  protocol fact or an output has a step that concludes it, a linear fact as
  many as consume it, and a fresh name is taken by the steps of one class);
  observed actions; attacker facts (no open `KU` goal: each is concluded by a
  step, solved by a source case that records a derivation or concluded by a
  step such a case records, or trivial);
  formulas (connectives and existentials opened, no guarded universal with a
  new instance, the seeded lemmas exempt from both but read as formulas of the
  leaf, as the search reads them); pairing (with the split of a
  logged `KU` of a union on its elements, for a model over multiset union, as
  Tamarin's `insertAction` splits it); the merges; deconstruction before
  construction; and that the construction of the trace runs and gives every
  class of the leaf's slots a time point that places it. A failure is one
  of 25 kinds in five groups, by what answers it (`SolvedForm.Failure`):
  equations and sorts, the constraint graph, the goals (premises, actions,
  attacker facts, formulas), the normal forms of the criteria, and the
  assembly. Where it differs from Tamarin's
  notion of a solved constraint system:
  - it is laxer on `KU` of a constructor application other than a pair, which
    is an open goal in Tamarin until a rule solves it: here it is trivial when
    its arguments' `KU` are settled, since its construction rule then derives
    it;
  - it reads every premise of a node but a `KU` and a `KD` by its edge (a
    protocol fact, linear or persistent, an output, a received message, a fresh
    name), and a failure names the premise position; it still counts the
    steps that supply a fact at a slot without a node (a source case's
    ingredient), whose supplier the construction's layout finds, and the last
    condition fails where there is none. The construction inserts no `fr` and
    no `isend` of its own: an `Fr` or an `In` premise brings its step as a node,
    and a `K` at a slot without a step is a goal, whose origin
    (`solveAction`) adds the `isend` node;
  - it rejects a universal guarded by `KU` (or the built-in `Fresh`), which it
    does not decide: the steps the construction adds log such actions, and the
    leaf does not record them. Such a leaf is reported as stuck, outside the
    fragment;
  - a leaf of a step tactic (`chase`, `steps?`, `visualize`, `refute`) has no
    recorded path, and so no certificate: the check runs with an empty one,
    and where it fails, the report is the goal table's, as before the check
    (its most telling blocked goal, or "nothing left to do", with a note that
    the leaf is not checked);
  - the scope it is designed for (§6.1) is a model without an equational
    builtin whose rules apply no destructor, with the four built-in criteria
    and sources that record derivations, and a seed that records every step
    as a node, applies no destructor, has no universal guarded by `KU`, and
    no existential without a guard the witness evaluator reads.
    Outside it the check runs as it is, a condition it does not test may be
    what the leaf fails, and a report says which of these the leaf is
    outside of. A leaf whose path does not replay has no certificate, and the
    report says so. A model over multiset
    union is outside it: union elements, its criterion that the elements of a
    union are known before it, is no condition of the check.
    `certify_all_traces` runs its search without criteria, so its leaves are
    outside: of the four criteria's conditions only one is left there (two time
    points that log one `KU` are not solved, since the construction derives a
    message once).

  The goal table (`openGoals`), which says which gate withholds a move, has
  one entry per fact pattern, not per occurrence, and leaves out what no goal
  of the search stands for: the move `rewriteFact`, collisions
  of fresh values, and the moves for a leaf that is not yet a trace (below).
  It still orders the leaves `certify` builds a trace from (a leaf with no
  goal open or blocked first): the check is not asked there, and every leaf
  is tried;
- **collisions of fresh values** are taken eagerly: two steps that consume one
  fresh name are identified as soon as both are there, at every node and before
  any other move, with the checker's reductions (`freshUnique`, `chainUnique`,
  `consumerCollide`, then `nodeEq` for the equations between the two rule
  instances), the names compared after the context's definitions are
  substituted. This is what Tamarin's simplifier does for `Fr` facts
  (`enforceNodeUniqueness`, `enforceEdgeUniqueness`: the constraint rules DG4
  and DG3). Two steps so identified each came with a rule instance, and the
  step has one: the search equates the two nodes, parameter by parameter
  (`nodeEq`), as part of the same eager moves, as Tamarin unifies two merged rule
  instances. The moves cost no fuel.
  The checker keeps the equations, and the search substitutes them at once, for
  every model (below), as Tamarin applies its unifier, so the younger step's
  facts take the older step's names. A branch in which one `Fr` fact is consumed at two
  different premise positions of one step is closed by a closer
  (`freshTwiceClash`), where Tamarin identifies the two Fresh instances that
  supply them (DG4) and finds two edges out of one linear conclusion (DG3).
  Two `fr` steps of one name are identified too, DG4 itself: `freshUnique` on
  the name equates the steps that generate it as well as those that take it,
  the generated names compared after the context's definitions. Usually the
  collision of the steps that take the name has merged them already, since an
  `fr` step comes with an edge into the premise it supplies, or edge
  uniqueness has; the search takes the move on the generated name last among
  the collisions (`pendingGenerated`), where neither did, as where a lemma
  observes the built-in `Fresh` itself. Two steps that consume one linear fact
  with no fresh name to identify them are not merged;
- **equations are kept, not substituted**, except by the search (next
  item). The one a new node's unification
  with its goal leaves is kept too (§1.2): where a part of the rule's pattern faces a
  metavariable of the context, the equation defines that metavariable, and the
  facts recorded under it keep their spelling. Where the search substitutes no
  definition (next item), it restates a fact in a
  state along such an equation (`rewriteFact`), which gives the chase its
  query under the defined term (`KU(?m)` as `KU(exp('g', ~x))`, the form the
  source refinements match), one search step per fact. It does not restate a
  fact the path has explained, one it chased or a premise an edge of the
  context ends at (`Memo.explained`): the copy would be the premise the fact
  already is, and would be chased again. A restating the proof does not need
  is dropped from the plan, and costs search time only. Tamarin has none of
  these steps: it substitutes;
- **substitution of definitions** is eager, for every model. The search substitutes a
  definition `?x = t` of the context as soon as it has one, before any other move (`substitute`,
  `substitutionMove?`), as Tamarin's simplifier applies its substitution, and
  its bookkeeping follows: a fact it has chased stays chased under the new
  spelling, and a premise an edge solves stays solved. So it restates no fact
  along such an equation (`rewriteFact`), and `forward_secrecy` of `dh.spthy`
  takes 44 plan nodes, against 47 without the substitution. Three things differ from Tamarin:
  - **a sorted metavariable defined as an application keeps its equation**:
    `~x = 'g'^?y` is not substituted. Tamarin's sorted unification rejects the
    pair for a term in normal form; here the closers decide it, and the ones
    that compare a name with a term modulo the theory read a sorted
    metavariable and its equation;
  - **the plan keeps a substitution only where a step needs it.** The search
    finds its steps on the substituted context. A substitution is dropped
    from the plan when the steps below it check on the context as it was,
    each spelled with `?x` for `t` again where the context then refuses it
    (`respell`): the checker's readers resolve definitions themselves. On the
    certified proofs of `dh.spthy` every substitution is dropped so. A plan
    the kernel checks therefore mostly works on contexts with their equations
    kept, as before; the substituted contexts are the search's;
  - **a collision through a lineage of two observations of one action**
    (`chainUnique`) is not proposed for an action that has an application of
    a symbol of the theory inside once a definition is substituted
    (`Commit(…, 'g'^~x)` where the step had `Commit(…, ?X)`): the lineage
    certificate does not read below such a symbol, and the reduction names the
    action as the context has it. Two consumers of one linear fact are found
    all the same, the lineage being taken of the fact with such arguments as
    metavariables. No proof over Diffie–Hellman in the corpus uses the first;
- **a term that a substitution leaves reducible is rewritten into its normal
  form**, by a checked reduction (`normalize p q`: the context with `p`
  replaced by `q`, where the two are equal modulo the theory as open terms,
  `openEq`, and `q` has no metavariable that `p` lacks). After a
  substitution, or the solution of an equation in a group, and once no
  substitution is pending, the search rewrites a subterm of the context's
  patterns that is not normal with its metavariables read as atoms
  (`normalizationMove?`), innermost first: the solution of an equation
  between exponents is a product with an inverse, and a later substitution
  leaves `'g'^(~a·((~b·~c)·~a⁻¹)·~b⁻¹)` where `'g'^~c` is meant. Tamarin
  has no such step: it keeps every term of a constraint system in normal
  form, and a system with a term that is not is contradictory
  (`hasNonNormalTerms`). What the step does not do:
  - **a term that a rule's own pattern builds over a node's instance stays.**
    With `Y^~x` in a rule and `'g'^~b` for `Y`, the node's fact reads
    `('g'^~b)^~x`, which the context stores nowhere: the reduction rewrites
    the entries of the instance, not what the rule builds over them. The
    search then leaves that term where the context does record it, so that
    a fact next to a node stays spelled as the node reads it. In Tamarin
    that instance is one of another variant of the rule. So a context is
    not in normal form after the step, and two terms of one value can still
    be two patterns, where one of them is built by a rule;
  - **a normal-form condition is never rewritten**: it is about its pattern
    as written;
  - **a product is not rewritten for the order of its factors alone**
    (`rearranges`): `?b·?a` is no normal form, and its normal form `?a·?b`
    has its symbols and leaves. Nothing in it cancels, and a product that a
    rule builds cannot be reordered;
  - **the one-step tactics are not offered it**: `steps?` and `chase` ask
    about one context, without the path that says a substitution came before
    it.
  The step is dropped from a plan where the plan below checks without it,
  as every step with one case is. One that stays keeps the substitution
  above it, which is then not spelled back: `unblinded_registered` of
  `dh_exponent_product.spthy` takes 27 plan nodes, against 23 before, and
  about a fifth more kernel time. No other plan of the examples and the
  tests changes, and no lemma is proved by it that was not;
- **moves for a leaf that is not yet a trace.** A leaf without a move is tried
  as an attack (below). A leaf that lacks what a trace needs and has no move is
  neither closed nor a trace. For four such things the search has a move,
  tried only at a node where no other move is accepted, so a search that
  succeeds without them takes the steps it would take without them:
  - an equation whose sides differ once the context's definitions are
    substituted is decomposed on its substituted sides (`decomposeTermEq`, §4).
    Tamarin solves an equation when it is added; this search does so before
    its first step only, and otherwise here, last, so a contradiction between
    two equations is found late: a lemma whose antecedent has `s = h(x)` and
    `s = h(h(x))` on MinimalPSK is not proved within the default fuel, and the
    same lemma on a one-rule model is;
  - an action observed at a step that is none of the actions its rule instance
    brought: it is solved at the step (`solveAction`), a case per action of the
    node, with the equations of the arguments, as Tamarin unifies such an action
    with an action of the node's instance;
  - a negated ordering `¬(#i < #j)` the context leaves open is split
    (`splitNotBefore`), at the cost of a proof step. Tamarin splits it when it
    is inserted;
  - an occurrence of a protocol fact or an output that no step supplies gets
    its producer: a second premise of a fact pattern the search has chased
    once, at another step, by an edge at its position (`solvePremise`) where
    it is the premise of a node, else by `producerAt`. The attacker's
    knowledge is not treated so: a message is derived once, by the source case
    that solved its first occurrence.

  The last of them chases an occurrence once on a path before the search's
  last tier: an occurrence that its chase left without a supplier is chased
  again only there (`supplyMoves`), where the search has no other move, and a
  path that keeps chasing it ends when its fuel does; a leaf where it stays so
  is not solved (supplies, or an equation that does not hold) and gives no
  trace (no step of it supplies the occurrence). A second chase adds the same
  source cases at fresh names, which supply it no better. One such leaf is
  known: where the producer's
  conclusion is the fact only modulo xor or multiset union, and no move solves
  the equation between the two (under xor, one without a variable among its
  summands, §1.2; Tamarin unifies them modulo the theory): an output
  of a covering exposure case in the xor pair-gap model (below), and in
  Tamarin's `minimal_multiset.spthy`, whose `Reachable` `certify` does not
  prove, the rule's output `~x' ++ $A` against the `~x ++ y` from which the
  attacker learns `~x` (the solution `~x' = ~x`, `y = $A` makes the step the
  one that chose `~x`);
- **attack extraction.** When its search fails, `certify` builds a trace from
  each open leaf in turn, in the order in which a failure is reported
  (`SolvedForm.build`, `Tamalean/Engine/Search/SolvedForm.lean`), and reports
  the first as an attack once the kernel has run the witness check on it
  (`Witness.check`, as `witness` does; for a lemma stated over the traces the
  built-in criteria keep also `Witness.nonRedundantB`, those criteria decided
  on the witness and proved sound for them; for a lemma stated over the traces
  other criteria keep, which that check does not decide, the witness check
  alone, and the bridge of §8 takes the attack to them where the formula is
  bridgeable, no trace being built where it is not). Only a trace the kernel
  accepts is called an attack. The trace reported is the one built or its
  redundancy elimination: the construction keeps the built-in criteria by
  design, and the criteria the statement is over (the model's, for a lemma over
  every trace) may be others, a theory's or a model's own, whose elimination
  (`RedundancyCriteria.eliminate`) may change the trace. `certify` runs the
  trace through it (`Search.eliminateWitness`,
  `Tamalean/Engine/Search/Elimination.lean`); where the result differs and the
  Boolean the kernel evaluates is true on it, the result is the trace checked
  and reported, and the report says so (for a bridgeable formula it is a trace
  the criteria keep that violates it:
  `Witness.eliminate_of_check_of_bridgeable`). Where that Boolean is false on
  the result, the trace as built is reported, with a note: for a formula that
  mentions `KU`, that the trace is redundant under those criteria and that
  eliminating its redundancy removes the violation (or the witness). Over the
  built-in criteria, which the kernel's check decides, the trace built is one
  they keep, and has no note. The elimination runs interpreted, the proof
  library not being precompiled, in at most a few milliseconds on the corpus,
  where it changes no trace `certify` builds;
  `Tamalean/Test/Search/ReportedTraces.lean` has a model of its own criteria
  ("public names first") where it changes the trace, and a lemma on `KU` whose
  violation it removes. The construction is untrusted, and what is proved about
  it is an invariant its state carries with its proof (`SolvedForm.Built.Sound`,
  `sound_of_build`): its trace replays, generates each fresh name once, and
  meets the built-in criteria, which it keeps by design (where a step would
  break them, it reuses the step that concluded the fact, puts a `coerce` in
  place of a construction after a deconstruction, or leaves the step out:
  `SolvedForm.admission`). Otherwise
  the instance of each step is its node's, and the source case that solved
  each attacker fact is recovered from the leaf's path; a variable the leaf
  leaves open becomes a fresh name of the attacker's own, or a public name
  `A'`, `B'`, …, `AA'`, … (a prime, which no quoted name of Tamarin contains,
  so the name is none the model or the lemma mentions); two
  instances of one rule at steps the leaf identifies are taken for one
  instance, parameter by parameter (`instanceEquations`, which the search's
  `nodeEq` has made the leaf's own wherever it took it); and the
  attacker's steps are the derivations the source cases record (§3), each
  message derived once. It records how its trace realizes the leaf (the
  solved check, above), which `certify` neither reads nor has computed: an
  attack is a trace that violates the lemma, whether or not it realizes the
  leaf it was built from. When a leaf gives no trace, the report names the first
  constraint the construction could not meet, and the leaf stays a candidate.
  `certify_all_traces` builds no trace (§8): at a solved leaf, or one its
  search is stuck at, its report points to `certify`.
  A leaf in which a persistent fact is used through two patterns has two steps
  that take one fresh name, which the search identifies (above): nonce secrecy
  without its escape (the key is registered for the responder, the initiator
  and the reveal) gives its 20-step attack, and `minimal.spthy`'s `executable`
  (the initiator and the responder each chase their `!Psk`) its 17-step happy
  path (`Tamalean/Test/Search/AttackExtraction.lean`).
  Its limits:
  - a fact that a source case without a recorded derivation solved (§3) fails
    the solved check, and the leaf is reported as unverifiable;
  - **over an equational builtin, one attack and two witnesses so far.** A
    model with a builtin
    has no derived sources. `certify` finds Tamarin's attack on the xor
    pair-gap model (`Tamalean/Test/Attacker/XorGap.lean`: the attacker receives
    `<~s, ~t> ⊕ ~m` and `~m`, cancels and projects; 11 steps, which the kernel
    checks modulo xor in about 40 ms), from the extracted cases of that model's
    source (§3). The rule has three `Fr` premises and two outputs, so its
    instances at one step are among those the search leaves two and the
    construction takes for one. The search takes about 0.3 s there, with 55
    open leaves: for an attack on an all-traces lemma it explores every branch
    before a trace is built, and the branches in which a fresh name would be a
    sum are not closed. For an exists-trace lemma, and the negation of a lemma,
    the search instead stops at the first leaf whose trace the kernel's
    Boolean accepts (`Search.hunt`), as Tamarin stops at its first solved
    constraint system; where none does, the plan search runs again and gives
    its report. It
    builds the witness of an exists-trace lemma of a one-time pad over xor
    (`Tamalean/Test/Spthy/XorPad.lean`, five steps), whose steps exchange
    protocol facts only, once the equation between the ciphertext and the
    pattern that reads it is solved (§1.2), and the 23-step witness of
    `dh.spthy`'s `exec` (`Examples/DH/Certified.lean`): the signature source
    records how the attacker receives each signed message and lifts it to
    `KU` (`KeyedOrigin`), so the construction replays the honest run. The
    signature source refines `KU` of a signature only: a construction case for
    its `KD` could not name the output that echoes the built signature, so it
    would record no derivation, and no plan of `dh.spthy`'s five security
    lemmas used one. A model whose attacker takes signatures apart
    (`getMessage(sign(m, k)) = m`) leaves a `KD` of a signature to the sources
    the frontend derives for it, which record their derivations; over
    `signed_reveal.spthy`, with the signature source in front of them,
    `certify` proves two lemmas and finds the attack on a third, and the list
    is exact (`Tamalean/Test/Sources/SignatureSource.lean`). The frontend
    derives no sources for a model whose output echoes a received variable
    where the attacker's deconstructions reach it (`<'ack', sign(n, sk)>` with
    `n` received). A goal
    over every trace of a model with ground equations, such as `exec`, is
    searched for
    over the model without them (`GroundBase`, which `tamarin_theory`
    declares), whose sources the search has, and the kernel checks the trace
    over the model with them. `exec` needs fuel 29: at the default fuel the
    first branch runs out before it solves the chain to Alice's share, and the
    plan search then explores the rest. The other
    traces over a builtin remain witnesses
    written out by hand, those of a model over multiset union among them: its
    sources are the exposure analysis's (§3), whose cases record no derivation
    under a key or a union, and no cases are extracted through a union as they
    are through xor
    (`Tamalean/Test/Attacker/UnionGap.lean` has the report on the four-line
    model, and its attack by `witness`). LAK06's `executable` and the attack on its
    `noninjectiveagreementREADER` stop at the attacker's knowledge of a hash,
    `KU(h(…))`, for which a model with a builtin has no source (the exposure
    source refines `KU` of an honest fresh name only), and the attack also needs
    the reader's nonce chosen as a sum of others: an equation between sums,
    which the search solves for a variable where it reaches one (§1.2), and
    does not reach here;
  - a leaf at a bound or out of fuel is tried like any other, and usually has
    a premise that no step supplies;
  - the trace is checked against the lemma by the witness evaluator, in the
    fragment described below;
- **a contradiction no closer recognizes.** A branch is closed where the
  search's closer finds a contradiction (§4), and a leaf with one that it does
  not find, and that no move leads away from, is neither closed nor a trace:
  the solved check rejects it, no trace is built from it, and the report says
  that the search is stuck there. The closer finds a cycle among the orderings and
  equalities of time points, a negated equality of two time points the context
  identifies, a slot between two with no step between them, and an equation
  that fails the occurs check. Four contradictions it does not find are now
  reached by a move (above): negated orderings and equalities that together
  leave two time points no order (the negated ordering is split, and each case
  closes); two equations that define one metavariable as two terms, one
  strictly inside the other (the second is decomposed on its substituted
  sides, and the occurs check closes the result); an action a step cannot
  have logged; and two rules at two slots that the context's equalities
  identify through a third slot only (`nodeEq`, which the checker accepts with
  no case). What still has neither a closer nor a move that ends (the solved
  check's failing condition in brackets):
  - a `KD` of a message variable that nothing constrains, a name of the
    attacker's own under the leaf's valuation, whose `KU` comes first: Tamarin
    forbids the chain from a message variable. Where a step of the leaf
    concludes the `KD`, and the leaf has the variable's `KU` in a state or as an
    `In` premise, the search logs that `KU`, orders the step before the logging,
    and the cycle closer closes the leaf, as Tamarin's N6 does; wherever the
    leaf orders a `KU` of the variable before the step, it is closed
    (`leafCloses_of_kuBeforeKD`, §6.1). Where the leaf does not record where
    the variable comes from, the search's last tier records it
    (`provenanceMoves`): an edge into a premise that carries the variable (an
    output, a persistent fact, an `Fr` or a `KD`); a received message has its
    sending step, with its `KU` logged, from the moment its node is added. Where
    those
    moves are done and the leaf still orders no `KU` of the variable before a
    step that concludes its `KD`, the leaf is stuck there (deconstruction
    before construction; stuck). No model of the scope is known to reach such
    a leaf; a rule that binds a variable of an output in no premise, which the
    scope excludes, does;
  - an output that a source case extracts from although the attacker built its
    message himself: the leaf records the output, not the `KD` the extraction
    starts with, so only the last condition, the construction itself, fails;
  - an equation between two applications of a symbol at which the theory does
    not normalize argument-wise (Diffie–Hellman's exponentiation, xor) that
    neither the open comparison nor a split on fresh names settles, nor the
    moves of §1.2 (the variants of the symbol, a solution in a group): under
    xor, an equation between sums with no variable among the summands;
- the bounds are constants of the search, and none of them withholds a move:
  past each bound, the search defers the move to a later tier, and the fuel
  ends a path that keeps taking such moves;
- an exists-trace lemma (`Sat`), and the negation of an all-traces lemma
  (`¬ Holds`), are proved by a witness trace, which the kernel checks: the
  replay of its steps, the uniqueness of its fresh names, and the formula on its
  labels, by an evaluator proved sound (`TraceEval`, `Witness`). `certify` builds
  the trace: it searches for a proof of the opposite all-traces lemma over
  non-redundant traces, and closes the goal with the trace of the first open
  leaf that gives one, or its redundancy elimination under those traces'
  criteria, with the limits of attack extraction above (where the elimination
  removes what a formula with `KU` needs, the trace as built proves the goal,
  and a note says so). A
  non-redundant trace is a trace, so that search needs no bridge and the goal
  may mention `KU`. When the search proves the opposite lemma, no non-redundant
  trace proves the goal; for a formula the bridge of §8 does not apply to, that
  says nothing about every trace, the report says so, and the trace is written
  out by hand (`KU(x) @ i & KU(x) @ j ⇒ i = j` fails on the trace with two `pub`
  steps for one name, which no search over non-redundant traces finds).
  `certify` proves `minimal.spthy`'s `executable` (`SpthyLemmas.lean`, and on
  the model read from the file). It proves the same goals stated over
  non-redundant traces (`SatNonRedundant`, `¬ HoldsNonRedundant`), where the
  kernel also
  evaluates the built-in criteria on the trace (`Witness.nonRedundantB`). That
  covers the built-in criteria without normal construction. For a model over
  Diffie-Hellman or xor, for a model over multiset union, whose criteria
  include union elements (§8), which that check does not decide, and for
  criteria of a model's own, `certify` takes such a goal through the bridge
  of §8 where its formula is bridgeable: the kernel checks the trace alone,
  and the bridge takes it to the traces the criteria keep
  (`Witness.satNonRedundant_of_check_of_bridgeable`,
  `Witness.not_holdsNonRedundant_of_check_of_bridgeable`); where it is not
  (it mentions `KU`, say), `certify` refuses the goal, and for a lemma so
  stated it builds no attack when its search fails. `witness` takes none of
  these goals. There such a statement is proved in Lean, with the criterion
  decided on the trace by evaluation (`Witness.not_holdsNonRedundant_of_check`,
  as in `Tamalean/Test/Redundancy/UnionElements.lean`).
  `witness w` checks a trace the user writes out. The evaluator decides guarded
  formulas: a message quantifier needs a guard (an action, or an equation whose
  other side is fixed further out, or has its variables guarded in turn) in
  which its variable occurs at a position that normalization keeps, so not
  under a theory symbol such as `⊕` or `^`, and a time quantifier needs an
  action at its timepoint or an equality with a time point bound further out,
  or with one guarded in turn, as Tamarin's guarded fragment allows
  (`Act(a) @ #i & #j = #i`, in either order of `#i` and `#j`, and
  `Act(y) @ #i & x = y`, in either order of `x` and `y`). Outside that fragment
  `witness` names the quantifier it does not decide. Sources lemmas and
  invariant proofs (`dh.spthy`'s `types`, LAK06's `noninjectiveagreementTAG`) are
  proved by hand;
- there is no completeness theorem without hypotheses: the two statements of
  §6.1 take every known gap as one;
- plans refer to exact syntactic formulas and patterns, so changes in reflection
  order, binder numbering, or normalization can require plan updates;
- source branch ordering follows registry/source-list ordering and therefore
  affects the required ordering of plan children;
- tactic-side plan inspection expects reducible concrete list/tree syntax rather
  than arbitrary opaque plan-producing definitions.

These are automation and ergonomics limitations, not soundness gaps: an accepted
plan is still lifted to a kernel-checked contradiction proof. (Under the opt-in
development mode `tamalean.nativeCheck`, compiled code checks the plan instead,
and the proof trusts the Lean compiler.)

### 6.1 The completeness statements and their gaps

`Tamalean/Core/Search/Completeness.lean` states the two theorems by which
`certify` ends in a checked proof, a checked attack, or out of fuel, over the
leaves the search reaches (`SearchReachable`) and does not close at once: a
solved leaf yields an attack, and every other open leaf has a move
(`SearchReachable.move_of_unsolved`). The first comes in two forms. The general
one, whatever the criteria the search runs with
(`SearchReachable.attack_of_solved_anyCriteria`, on `AnyCriteriaScope`): the
trace built from the leaf passes the witness check against the lemma's
negation and is a valid trace that realizes the leaf, so that the lemma is
false over every trace and, where the bridge of §8 applies, over the traces
any criteria keep (`SearchReachable.not_holds_of_solved_anyCriteria`); it is
the statement for the criteria `Witness.nonRedundantB` does not decide (normal
deduction and normal construction, commutative deconstruction, union
elements), once their carriers are in the scope. The strong one, where the
search runs with the built-in criteria (`SearchReachable.attack_of_solved`, on
`Scope`): the trace also passes those criteria and they keep it, so that the
lemma is false over the traces they keep whatever its formula
(`SearchReachable.not_holds_of_solved`). From them it
states that the search `certify` runs is never stuck
(`synthPlanE_never_stuck`): with any fuel it finds a plan, or fails at one
leaf at least, and at each it has a move that costs fuel, or the leaf gives
an attack. No bound of the search withholds a move (§3.2): past each bound,
the search defers the move to a later tier (`deferredMoves`,
`backstopMoves`), and it explores every case of a step, past the leaf budget
with no fuel (`goGreedyCases_length`). So each gap below is a leaf at which
the search has no move at all. The search is a total function, structural on its fuel and on its
run of steps that cost none (at most `freeRunBound` in a row), and the leaves
it fails with are leaves of `SearchReachable` (`synthPlanE_leaves`, in
`Tamalean/Core/Search/Driver.lean`, proved); with more fuel it gives the
same answer unless it ran out of fuel, the same plan or the same failure at
leaves without a move (`synthPlanE_more_fuel`, proved). From the
never-stuck statement it states what `certify` gets
(`certifyData_never_stuck`): with any fuel, what the search answers it,
asked for an attack, is the plan the search found, converted and encoded
(`leafPlanData`), or a trace on which the Boolean the kernel evaluates
before an attack is reported is true (`Search.Wanted.accepts`: the witness
check against the lemma's negation, and the built-in criteria where the
statement is over the traces they keep; the witness check alone over every
trace and over criteria `Witness.nonRedundantB` does not decide, the tactic
then taking the bridge), or a failure only where every leaf the search failed
with ran out of fuel; with no gap more. What `certify` takes of the search
is proved (`Tamalean/Core/Search/CertifyData.lean`): every plan the search
returns is one it keeps (`synthPlanE_kept`): its judgement (`planChecksR`)
accepts it, each move with the cases it explored, and the data of its steps
apply no destructor, its minimisation (a step dropped, a substitution
respelled, a closing suffix minimised) being kept only where that test
accepts the result, so that the minimisation stays untrusted; `leafPlanOf`,
a total function, converts such a plan, every leaf hinted, the oracle's
tests being the search's (`synthPlanE_leafPlanOf`); the leaves it hands to
Lean's context are contexts the checker reaches, whose nodes are of the
registry's rules, so that the plan and those leaves encode
(`synthPlanE_leafPlanData`); every open leaf is tried for a trace
(`mem_leavesByPriority`), a trace is taken exactly when the kernel's
Boolean is true on it (`leafTrace_eq_ok`), and a trace always encodes
(`encodeWitness_isSome`), so that a leaf that gives an attack makes
`certifyData` return one (`certifyData_trace`). These statements start from
any seed `ctx₀`. From the last one, `certify_never_stuck` states the same of
the lemma `φ` that `certify` is given: `certify` searches from the seed of the
lemma, `Seed.seedOf φ`, with the reused lemmas seeded into it
(`Seed.certifySeed`, in `Tamalean/Engine/Search/Seed.lean`), which the tactic
computes by evaluating `seedOf φ` in the kernel and checks against the seed it
reflects from the goal (`enterSeed`). A trace of the model realizes that seed
exactly where it violates a closed lemma (`Seed.seedOf_spec`, in
`Tamalean/Core/Search/SeedSound.lean`), the theorem by which `certify` enters
the goal. So the gap between the seed and the lemma is closed there
(`EvaluatorGap.of_certifySeed`), where the witness evaluator decides the
lemma's negation; the seed covers the free slots of its formulas with an
action (`SlotsCovered.of_certifySeed`, in
`Tamalean/Core/Search/GuardedSeed.lean`), where the lemma is guarded as
Tamarin asks, which the statements from a seed take as a hypothesis
(`SlotsCovered ctx₀`); and the statement about the lemma takes the seed's part
of the scope as checks the kernel decides on the lemma (`LemmaScope`). The seeded
lemmas, which the solved check exempts, hold on the built trace where the
reused lemmas hold on every valid trace (`LemmasHold`, `LemmasHold.of_reused`:
the certificates `certify` takes; trivially where none is reused), a
precondition of the statements, not a gap. Each statement is proved
from hypotheses, one for each gap, every one a field marked
`TODO (completeness gap)` with the smallest model where it fails today and
what would discharge it. A gap is closed by proving its field and removing
it, and its row below; `Tamalean/Test/Search/Completeness.lean` pins the
count of each structure.

**The scope** (`Scope`), decided per model and per seed: a model, a seed, and
the criteria. The model and the seed are the scope over any criteria
(`AnyCriteriaScope`), on which the invariant and the general form of the attack
hold. The model (`ModelScope`): a carrier without an equational builtin (structural,
argument-wise at every constructor, no table of variants, no group), rules that apply no destructor, in their patterns and
their side conditions (`GRuleRegistry.constructorOnlyB`,
`sidesConstructorOnlyB`), whose side conditions are sort conditions on
variables (`sidesOnVariablesB`), the attacker's rules the checker builds steps of
(`fr`, `isend`, `irecv`, `coerce`) and the construction rule `ku_f` of every
constructor, whose node a source case records, only `isend` concluding `In`,
only `fr` concluding `Fr`, and every rule that logs a `KU` concluding it
(`kuConcludedB`), sources that record a derivation in every case,
record its attacker steps, a construction's step as a node (§3), keep a
context without destructors, keep its names without a prime, and keep its
applications at their arities (`ExactSources`, `StepRecordingSources`,
`DestructorFreeSources`, `PrimeFreeSources`, `WellFormedSources`: the frontend
registers the five for the sources it derives),
with no last-resort schema of a protocol fact or an
output (`noStepFactLastResortB`: the check counts the occurrences of such a
fact one by one, and the search chases them one by one, but not through a
last-resort schema), symbol tables, harvested from the rules, with every
fact and action symbol of the signature, so that a plan and a context reach
the tactic (`TablesComplete`; the frontend's models have them, their enums
being their rules' symbols), rules none of whose public names has a prime
(`GRuleRegistry.unprimedNamesB`, as no quoted name of Tamarin has: the
construction gives the public variables a solved leaf leaves open the names
`A'`, `B'`, …, so that these names are none a rule mentions), no rule that logs
a `KU` or a `K` together with another action (`GRuleRegistry.attackerActionsAloneB`,
Tamarin's reserved names: no protocol rule logs `K` or `KU`, and each of the
attacker's rules logs one action), and a source
table of checked plans: each entry's
leaves are the plan checker's on its plan from its goal, with no sources and
criteria data without a table (the first part of the certificate
`source_table` emits), its goal is as a seed is (no constraint but formulas, no
destructor, its universals decided, no public name with a prime, every application
at its arity; every binder of its formulas occurs in its body), its plan's data
apply no destructor, have no name with a prime and have every application at its
arity, and each of
its cases contains a
node at the slot of its goal, as each case of a precomputed source of Tamarin
does (`TableScope`). The entries' leaves are then contexts the checker reaches from
their goals, at which the invariant below holds, as a case of the table needs.
An entry's goal may sort its name fresh (`Ctx.formulasAndSortsB`): the using
context has that sort condition as it is, from the `fr` node of the step that
takes `Fr` of the name, so a case may leave it out (`termCondition_mem_caseAt`),
and `source_table` keeps only the entries the kernel decides are in the scope
(`SourceEntry.scopeB`). The model's table reaches the search as its graph
sources (`ModelScope.graphTable`). The seed
(`SeedScope`): it records every step as a node, has no constraint but formulas
(`Ctx.formulasOnlyB`, as `enterSeed` builds it), applies no destructor
(`Ctx.constructorOnlyB`), its universals are guarded by actions other than `KU`
and `Fresh` (`Ctx.guardedUniversalsB`),
and its existentials and universals are guarded as the witness evaluator decides
them (`Ctx.guardedExistentialsB`, `Ctx.decidedUniversalsB`: the evaluator's own
positive and negative guards, an action in which the variable occurs at an
argument-wise position, an equation whose other side is fixed further out, or one
through a variable bound inside it), and every binder of its formulas occurs in
its body (`Ctx.bindersOccurB`, as in a guarded formula, whose bound variables
occur in its guards; the negation `∃x. ⊥` of `All x. T` is outside), none
of its public names has a prime (`Ctx.unprimedNamesB`, as for the rules), and
every application of it is at its symbol's arity (`Ctx.wellFormedB`, as the
frontend checks of every lemma; a lemma written in Lean that applies `pair` to
one argument is outside); with
the universals, Tamarin's guardedness, read on the seed. The scope asks the same
guards of the source table's goals. For the statement about a lemma
(`LemmaScope`), the seed's part is four checks the kernel decides on the
lemma and its reused lemmas: the lemma is closed, the context `certify`
searches from passes the checks above, the one on names included
(`Ctx.seedScopeB`), the witness evaluator decides the lemma's negation
(`TraceEval.decidesB`: every quantifier of it has the guards the evaluator
reads, as the antecedent's actions guard the outer ones), and the lemma is
guarded as Tamarin asks when it loads a lemma (`TraceFormula.guardedB`,
Tamarin's `formulaToGuarded`: each block of universals is an implication whose
antecedent's actions and equations, read as Tamarin's `remainingUnguarded`
reads them, guard its variables, each block of existentials has a body whose
actions and equations guard them, in every subformula, the variables of a
block distinct). So the seed covers its slots (`SlotsCovered.of_certifySeed`):
each time point of the lemma's prefix has an action of the antecedent, or a
time equation of it to one, and its slot is an observation's. Guardedness
implies none of the other three: closedness is another of Tamarin's checks,
the evaluator reads a variable of an action at an argument-wise position only,
and the seed's part refuses a guard `KU`, which Tamarin admits. Of the lemmas
of the tests and the examples, the one `certify` is given that is not guarded,
`All a #i. Act(a)@#i ==> not (Ex y. not (Other(y)@#i))`
(`Test/Semantics/GuardedEqualities.lean`), was outside already: the evaluator
does not decide its negation. The criteria
(`CriteriaScope`): the four
built-in ones with their forbidden patterns, as the data the search runs with,
and a search that substitutes a context's definitions as soon as it has them
(`CriteriaData.eagerSubstitution`), as `certify` does by default for every
model. This last condition is on the tool's configuration, not on a model: it
excludes only the search with `set_option tamalean.certifySubstitution false`,
which is there for measurements.
MinimalPSK's model and criteria are in it, with the
instances the frontend registers for its derived default sources; the seed of
its nonce secrecy is in it, and in the scope of the statement about the
lemma.

**The invariant** (`Invariant`), over every context the checker reaches from
the seed by reductions it accepts, in any plan, written by hand or not, whose
data apply no destructor, have no public name with a prime and have every
application at its arity, taken from a supply that bounds the context (above its
metavariables and slots, so that the names a case takes are new) (`Reached`;
the search's leaves are such contexts, `SearchReachable.reached`, proved, and so
are a plan's leaves: both carry a bounding supply down from the root, every case
of a checked reduction being bounded by its supply,
`checkReductionFromR_bounds`). The data are
what a plan supplies of its own and a case then contains: the bindings of an
instance and the target of a rewriting (`Reduction.dataConstructorOnly`,
`Reduction.dataUnprimed`, `Reduction.dataWellFormed`). The
checker does not refuse other data, and a plan with them is sound; its leaves
are just outside the statements. The search skips such moves (`acceptedMoves`,
`Reduction.dataChecked`; its two generators that supply data test them, the
saturation's bindings and a rewriting's target, so the filter drops nothing they
propose), which no lemma of the tests and examples proposes. The invariant is what the
solved check rests on: the check does not test what it gives. Each conjunct is
proved by induction over `Reached`, one lemma per checker, from the scope.
Proved, in `Core/Search/Invariant/`: no step is recorded loosely, outside a node
(`Reached.noRule`); no pattern applies a destructor (`Reached.noDestructor`);
no normal-form condition, where the carrier has no table of variants
(`Reached.noNormalForm`); every node is of a rule of the registry
(`Reached.nodesOfRegistry`, from the attacker's rules the scope asks of the
registry, the sources' rules being the registry's, and a source case recording
its construction as a node of `ku_f` for a constructor `f`); every node's side
conditions are recorded as sort conditions (`Reached.sidesRecorded`, where every
side condition of a rule is a sort condition on a variable, so that a
substitution or a rewriting of a node's instance rewrites the recorded condition
alike); every universal is guarded by actions other than `KU` and `Fresh`, or
states an adjacency (`Reached.guardedUniversals`: the openings and substitutions
of formulas are capture-checked and keep what the check reads of a universal, an
instance whose substitution would capture a variable renames its binders apart
first, which keeps it too, a rewriting keeps the metavariables of a pattern in a
context without destructors, and the slot `kuFact` binds is new); every edge joins two
facts, and every node's action is observed at the node's slot as an action,
that every solution of the context's equations makes one (`Reached.edgesUnified`,
`Reached.actionsUnified`); every chain starts at the slot of a node of `irecv`
or of a deconstruction rule (`Reached.chainStarts`: only the case of
`solvePremise` on a `KD` premise and the unfolding of a chain add a chain, each
with that node); every chain runs from a node whose rule concludes a `KD` at the
chain's conclusion to a node whose rule has a `KD` premise at the chain's
premise (`Reached.chainsAtKD`: the two reductions add a chain only between such
positions, and whether a node carries `KD` at a position is its rule's, which
no substitution, rewriting or renaming changes), so that at an open leaf, whose
nodes at one slot are of one rule, the checker accepts the next step of every
open chain; every premise recorded loosely, a copy that `splitEq` or
`splitAtoms` makes along the equations it adds, is a premise of a node at its
slot that every solution makes one with it (`Reached.consumptionsTied`); no
public name of a pattern of it, or of a rule of one of its nodes, has a prime
(`Reached.namesUnprimed`: `Reached` follows only the reductions whose data,
what a plan supplies of its own, have no such name, `Reduction.dataUnprimed`, as
it follows only those whose data apply no destructor; the search's moves meet
it at a context that has no such name, which every context the checker reaches
is, `SearchNamesUnprimed.of_scope`, since the search builds its data from the
context; and the sources' cases and the source table's leaves keep it,
`PrimeFreeSources`, `TableScope`), so that the names the construction gives
the variables a solved leaf leaves open, `A'`, `B'`, …, are faithful (the
conjunct `Reached.namesUnprimed` is an instance, at the test `GTerm.unprimed`,
of one development proved once for any test on the concrete terms of a context,
its names, which needs no condition of the test: `Reached.allConcrete`,
`SearchNames.dac_of_mem_acceptedMoves`, `AllConcreteSources`,
`RegistrySources.derivedDefaultSourcesStructural_allConcrete`); every
application of every pattern, fact and action of it, a node's instance
included, is at its symbol's arity (`Reached.wellFormed`, in
`Core/Search/Invariant/WellFormed.lean`, the proof of `Reached.noDestructor`
lemma for lemma: the rules are well formed by their validity, `Reached` follows
only the reductions whose data are well formed, `Reduction.dataWellFormed`, and
the sources' cases and the source table's leaves keep it, `WellFormedSources`,
`TableScope`; no reduction of the scope writes a normal form it computes, and
outside the scope the variant splits and the normal forms of an AC carrier, which
flattens a symbol's factors and sorts them, would need a law that they keep each
symbol's arity, which the code's normalizers keep by rebuilding binary
applications but no carrier states), so that two applications of one symbol have
one number of arguments; and every node has an instance that covers its rule's
parameters, so that the node's premises mention only metavariables of its
instance (`Reached.takersCover`, in `Core/Search/Invariant/TakersCover.lean`:
every node a reduction adds is the node of an instance of its rule, a node of
`fr` or `isend` with one pattern for the rule's one parameter, or the step of
`ku_f` that a source case records to build `KU(f(args))`, at the instance
`args`, which the well-formed query gives `f`'s arity; a substitution and a
rewriting keep the length of a node's instance, and a renaming, as a case of a
source table does, rebuilds the node from its instance). #248 stated the last
conjunct for the nodes that take a fresh name only, since a query could apply
`f` to fewer arguments than its arity; the name is its. The
edges, the actions and the premises recorded loosely are stated over the
solutions of the
equations, and not after the context's definitions: those change as the context
grows, and an edge's two facts need not be equal after them on a context no
closer closes (where the context defines `?x` as `f(?w)`, `solvePremise` at a
premise `F(?x)` by a rule concluding `F(f(z))` records `f(?z') = ?x`, which the
definitions do not take, and joins `F(f(?z'))` with `F(f(?w))`, until the
search decomposes the equation). Every solution solves `f(?z') = ?x` and
`?x = f(?w)`, so it makes the two facts one; a solution does not see the
context's definitions, whatever they are; and at a leaf that passes the solved
check's condition on equations, the resolution by the definitions is a solution,
so that the two facts of every edge, and every action and its observation, have
one value after the definitions, as the construction reads them
(`SolvedForm.edgesJoin_of_edgesUnified`,
`SolvedForm.actionsObserved_of_actionsUnified`). Values are compared, not
patterns: a rewriting into a term of the same value changes a pattern and keeps
its value. Two patterns with one value under every valuation are one
(`GTermPattern.eq_of_eval_eq`): a closed term has one spelling, the pattern of
its names and applications (`GTerm.toPattern`). Every conjunct is proved, at
every context the checker reaches (`Reached.invariant`), and at the leaves of a
source table of the scope, which are such contexts. Three more facts are
proved over `Reached` the same way: every formula is one the witness
evaluator decides, or a statement that no step lies between two slots
(`Reached.decidedFormulas`: the openings, instances and
substitutions keep what the evaluator reads of a quantifier, its guards' positions
and the variables of their other sides); a realization of a reached context
realizes the seed (`Reached.holds_seed`: every case puts constraints in front of
its context, or says what it says); and every binder of a formula of a reached
context occurs in its body (`Reached.bindersOccur`, in
`Core/Search/Invariant/BindersOccur.lean`: the openings and substitutions are
capture-checked and keep the bound variables of every atom, an instance whose
substitution would capture renames its binders by injective maps first, a
rewriting keeps the metavariables of a pattern, and the bound slot of the
statement `kuFact` adds occurs in its body).

**The construction** (`SolvedForm.lean`) carries an invariant of its state with
its proof (`SolvedForm.Built.Sound`): the trace it builds, from any leaf,
replays, generates each fresh name once (it adds a step only where it fires in
the state it threads and generates no name the trace has generated), and meets
the built-in criteria, which it keeps by design (where a step would break them
it reuses the step that concluded the fact, puts a `coerce` in its place or
leaves it out, `SolvedForm.admission`; `SolvedForm.sound_of_buildRealized`).
Every slot of a solved leaf's steps, facts, observed actions, orderings,
negated time equalities, edges and chains has a time point
(`BuiltFromSolved.timed`, `SolvedForm.needsTimePoint`; a class that only
orderings and negated time equalities mention gets a cut, `SolvedForm.Built.cut`):
the last condition of the solved check runs the construction and asks it to
place every such class (`SolvedForm.constructPlaced`), and where it gives one
none the leaf fails the check, a case of `blocked` below. The layout
backtracks over the orders of the classes, its order of preference first
(`SolvedForm.scheduleBack`), so the construction places every class wherever
some order does
(`SolvedForm.constructPlaced_of_placedInOrder`). It explores every order only
where every order fails, as on a leaf outside the scope (xor: `XorPairGap` with
its own sources) whose derivation is nested too deep in every order: 399
assemblies, in 4 ms. A trace built from a leaf that fails an earlier condition
of the check keeps the order of preference (`SolvedForm.readyForAssembly`): on
such leaves every order often fails, and the orders are many (a leaf of LAK06
with 36 classes takes more than 20000 assemblies). At those time points the trace realizes the
leaf's nodes, premises, conclusions, observed actions, sort conditions, and
facts in a state (`BuiltFromSolved.holdsB`, `BuiltFromSolved.states`,
`Tamalean/Core/Search/RealizationSound.lean`): the construction records a
time point only where it places the slot's class, at the class's own step or,
without one, at a step that logs the class's actions and concludes what it
records, where the state has the facts the class places there
(`SolvedForm.Group.placedB`, carried by its state); on a leaf that
passes the condition on classes and instances it reads the leaf as the solved
check does, without equations between the instances of one step
(`SolvedForm.instanceEquations_eq_nil`); and the check's conditions on
equations and sorts, classes and instances, the steps' instances and observed
actions relate the leaf's patterns to that step's values. The leaf has no step
outside a node and no normal-form condition (the invariant), and the two facts
of each of its edges are one on the trace (`BuiltFromSolved.edge_facts`, from
`SolvedForm.edgesJoin_of_edgesUnified`), the source's time point before the
target's (`BuiltFromSolved.edge_lt`): the construction records a time point
only where it keeps the leaf's orderings with those recorded before
(`SolvedForm.orderedB`, carried by its state), only where no class the leaf
separates from the slot's class by a negated time equality has it
(`SolvedForm.apartB`, carried by its state too), and only where it leaves no
step between two slots the leaf says are adjacent (`Constraint.adjacent`, which
`kuFact` adds): the class of the later slot gets its time point only where the
earlier's has one, at most one before it (`SolvedForm.adjacentB`), so these
statements hold on the trace (`SolvedBuilt.adjacent`). A guarded universal of
a solved leaf holds on the trace at every value of its binders at which the
saturation reads a match (`SolvedForm.MatchRead`,
`SolvedForm.SolvedBuilt.evalT_universal`,
`Tamalean/Core/Search/UniversalsHold.lean`): the solved check finds the
saturation proposing nothing there, so the instance is not useful
(`SolvedForm.usefulInstance_eq_false`), and the leaf has its residual, whose
disjuncts are instances of the universal's body, or makes one of them true
(`validIn`); at values at which a guard is false, its negation holds. The
saturation reads such a match at every value of the binders at which the guards
hold, where what is left of it holds (`SolvedForm.GuardsLeft`,
`SolvedForm.matchRead_of_guardsLeft`, `Tamalean/Core/Search/GuardsMatch.lean`):
two resolved patterns of the leaf with one value under the construction's
faithful names are one
(`SolvedForm.eq_of_eval_openNames`), and the syntactic matcher finds the
bindings, through the action guards and then through the equation guards,
whatever their order: it reads them in passes, each pass reading the guards one
side of which has its binders bound, and the equation guards of a universal
that `guardedOf` reads as guarded bind its binders in some order
(`SolvedForm.mem_matchEqGuards_of_guardedOf`). The layout's depth-first order
of a leaf's orderings lays out the class of each ordering's earlier slot before
its later one's on a leaf the search reaches and leaves open
(`OpenReachable.layoutOrder_lt`): such a leaf has no cycle of orderings, which
`cyclicOrder` would close, and without one the order follows every ordering
(`SolvedForm.layoutOrder_follows`, `Tamalean/Core/Search/LayoutSound.lean`).
The construction prefers the depth-first order of these orderings and of those
a source case's derivation relies on, from the slots of its ingredients to the
slots of the conclusions it records (`SolvedForm.derivationEdges`): the leaf
orders both before the fact the case explains, and not one before the other,
and a derivation run from an earlier step's output can leave no step between a
slot without a step and the step the leaf orders after it. The preference is the
first order the layout tries; where it leaves a class without a time point, the
layout tries the other orders.

The trace built from a solved leaf (`ConstructionGaps`):

| Hypothesis | The gap | Where it fails today |
|---|---|---|
| `edgeProviders` | the leaf's edges name the providers of a provider assignment of it, at their time points (that the greedy providers are then a provider assignment of it that names every edge's provider is proved, `BuiltFromSolved.providers`, and so, with the order of its time points, `BuiltFromSolved.edge_lt`, that the trace realizes the edges: the greedy choice keeps an assignment it can be completed to; without such an assignment it can fail, an edge into a later premise taking the only linear conclusion an earlier one has) | no model known |
| `guardsMatched` | what is left of the saturation's reading of a match of each guarded universal of the leaf at every value of its binders at which its guards hold on it (`SolvedForm.GuardsLeft`), where the construction's names are faithful (they are at every leaf the search reaches, `Reached.namesUnprimed`, `openNamesFaithful_of_unprimedNamesB`, proved) and the seeded lemmas hold on every valid trace (`LemmasHold`, which the field takes); that the saturation then reads a match is proved (`BuiltFromSolved.matchRead`, `SolvedForm.MatchRead`: two resolved patterns of the leaf with one value under the faithful names are one, and the syntactic matcher finds the bindings at the binders' values), and so is that the universal then holds (`SolvedBuilt.evalT_universal`; where the leaf has the instance's residual, or one of its disjuncts holds there, only as a seeded lemma, which the check reads as a formula of the leaf, it holds since the seeded lemmas hold), and that the statements that no step lies between two slots hold (`SolvedBuilt.adjacent`). Left: every step of the trace with an action a guard matches is the step of a class with a node or one that observes its `K`, the steps the construction adds included, so that the leaf observes each guard's action at a slot of its binder's time point (`SolvedForm.GuardsObservedAt`; `Built.Sound` records none of this); and the checker refutes the guards of the instance at the match (`SolvedForm.InstanceRead`). The checker gives every instance a residual: where a binder of the body would capture a variable of the match, it renames the binders apart first (`NNFFormula.substApart`). It refutes a time equality between two slots where the leaf's time equalities make them one class (`sameSlot`), as Tamarin substitutes such slots into one; the guard holds on the trace where its two slots have one time point, so what is left of it is that the construction gives the slots a guard compares two time points where they are two classes. It need not: a class takes the position of a step that stands for it, which can be another class's (a class without a step, or one whose attacker step the trace has already), a class that only places facts in a state takes its cut, a slot without a time point has `0`, and `Built.Sound` keeps two classes apart only where a negated time equality of the leaf separates them (`Built.Sound.apart`) | no model in the scope known. (`SolvedGuardOrder` in `Test/Search/SolvedFormulas.lean`, the true lemma `All a #i. A(a) @ #i ==> Ex x y z #j. B(x) @ #j & y = z & y = x & z = x` over `P: [ ] --[ A('d'), B('c') ]-> [ ]`, failed while the matcher of the equation guards (`matchEqGuards`) read them in one pass, in order: the negation's universal has the equation `y = z` before the equations that bind its sides, the matcher returned no match there, and `certify` ended at a solved leaf whose built trace falsified the universal. The matcher now reads the equation guards in passes, and `certify` proves the lemma with the equations in either order. `SolvedUniversal` in `Test/Search/SolvedFormulas.lean` failed while the saturation did not match a guard after the definitions, and `SolvedUniversalNames` there, `Pub: [ ] --[ Got($x), Cs('A', …, 'Z', 'A1', 'P0') ]-> [ ]` with `All x #i. Got(x) @ #i ==> Ex #j. Got('P0') @ #j`, while the construction gave the open public variable the name `P0`, which the rules mention; the saturation now matches after the definitions, the construction gives the variable the name `A'`, and `certify` finds both attacks. `SolvedTwoSends` there, with two receipts of one message and a universal guarded by `K`, realizes its leaf: the search gives each `In` premise its own sending step. `SolvedEqChain` there, the true lemma `All #i. A() @ #i & (All #x. B() @ #x & #x = #i ==> F) ==> not (Ex #k #j. D() @ #k & C() @ #j & #k = #j & #j = #i)` over `R: [ ] --[ A(), B(), C(), D() ]-> [ ]`, failed while the checker refuted a time equality only where the leaf had that equality: with the fuel for three steps, `certify` ended at a solved leaf with `#3 = #4`, `#4 = #0` and the step of `R` at `#3`, whose instance of the universal kept the guard `¬(#0 = #3)`, and the built trace falsified the universal. The instance now closes the branch, and `certify 3` proves the lemma. `CaptureLater`, `CaptureInner` and `MinimalPSK` in `Test/Search/CaptureAvoiding.lean`, seeds of real lemmas with a free name renamed to the number of an inner binder, which the statements from a seed admit, failed while the checker rejected an instance whose substitution would capture a variable: the saturation skipped it, and the search missed the attack of the false `All #b. B('c') @ #b ==> Ex #j. B('c') @ #j & (All #k. C('c') @ #k ==> #k < #j)` over `PB: [ ] --[ B('c') ]-> [ ]` and `PC: [ ] --[ C('c') ]-> [ ]`, missed the proof of a true lemma, and on MinimalPSK accepted 8 solved leaves whose trace failed the witness check. The checker now renames the binders apart, and the search finds the attack, the proof and only real attacks) |
| `chainsWaiting` | the leaf's chains that were neither ended nor unfolded hold on it: a path of deconstruction steps. On a solved leaf these start at a message variable they wait at, which the construction derives by the source cases' derivations, not along the chain (a chain that has ended, the leaf having the edge from its start to its end, holds with the edge, `BuiltFromSolved.holdsB_chain_of_edge`; one that was unfolded holds along its unfoldings, `BuiltFromSolved.holdsB_chain`: every chain of a reached context starts at a step of `irecv` or of a deconstruction rule, `Reached.chainStarts`, so the edge from its start goes into the `KD` premise of a deconstruction step) | no model known |

An open leaf that fails the solved check, by the group of its failure
(`GraphMoves`, `GoalMoves`, `NormalFormMoves`, `AssemblyMoves`; the failures on
equations and sorts have no gap left): a move answers it, a closer of the search
closes it, or no open leaf fails so ("never"). A reducible instance of a normal-form condition
is proved never to occur in the scope (`leafFailure_ne_reducible`: no
normal-form condition without a table of variants, `Reached.noNormalForm`), and
so is a universal guarded by `KU` or `Fresh` (`leafFailure_ne_unrecordedGuard`:
every universal of a reached context is one the check decides,
`Reached.guardedUniversals`), and a `⊥` has a move, its instance with no
binding, which the checker accepts with no case
(`acceptedMoves_ne_nil_of_falsum`). A formula the leaf has not opened is proved
to have a move, its opening: a conjunction, a disjunction and `∃#i` over atoms
one of which is at `#i`, which the search reads as the check does
(`acceptedMoves_ne_nil_of_unopened`); and every other existential
(`acceptedMoves_ne_nil_of_unopened_msg`, in
`Tamalean/Core/Search/OpeningMoves.lean`). The search reads a formula as
opened only where the check does (`openedIn`), whatever its path opened, so a
formula whose instance its eager substitution changed is opened again; the check
reads an existential of a message as opened also at an instance whose witness a
substitution replaced by its definition; and every binder of a context the
checker reaches occurs in its body (`Reached.bindersOccur`), so the opening is
capture-free and its instance mentions the supply's next name.
A guarded universal with an instance the check finds has a move
(`saturationMove?_isSome_of_uninstantiated`, in
`Tamalean/Core/Search/FormulaMoves.lean`): the check asks the saturation on the
leaf's expansion, from an empty path, with the seeded lemmas not instantiated
but read as formulas of the leaf (`saturationMove?`'s `exempt`), and the
search's last tier, with no instance taken, finds a move wherever it does: the
two read one context, and over a structural carrier every match the check
accepts, that tier walks and accepts. Before, the check read the leaf without
its seeded lemmas, and an instance whose result was one of them was new to the
check and not to the search, which had no move
(`Tamalean/Test/Reuse/SeededResult.lean`).
Two instances of one rule at one class of slots whose parameters the check
does not find `equated` are proved to have a move, the eager `nodeEq`
(`acceptedMoves_ne_nil_of_twoInstances`, in
`Tamalean/Core/Search/GraphProgress.lean`); a negated equation the check
finds `equated`, and a negated action that its slot's class logs, in a class
with a node or an observed action, are proved closed by `openContra`, which
takes two slots of one class of the context's time-point equalities for one
time point (`leafFailure_ne_disequation`, `openContra_of_negatedLogged`),
every carrier having the open comparison's law (`GTheory.freshSubstStable`);
and a constraint the check finds at no step's instance is proved to be one of
the leaf itself, not of a node's record (`mem_of_notOfStep`), and no fact of a
node at its slot under every solution of the equations
(`notOfStepUnanswered_of_leafFailure`, in
`Tamalean/Core/Search/InstanceProgress.lean`): every premise a reached context
records loosely, the copies of `splitEq` and `splitAtoms`, is such a fact
(`Reached.consumptionsTied`). Without a source table and without graph sources, the check reports no fact
in a state at a slot where the leaf observes no sending (`K`)
(`notOfStepLeft_of_leafFailure`): in a leaf the search reaches, every such fact
is a premise of a node at its slot, or is at a slot that no constraint mentions
but facts in a state, orderings and statements that no step lies between two
slots (a formula mentions its free slots), which is in a class of its own
(`SearchReachable.factsPlaced`, in `Tamalean/Core/Search/QuietSlots.lean`). The `KD` that `kdBeforeKu` places in
the state at the slot of a logged `KU` is such a premise: the checker adds it
only with the `coerce` there, as Tamarin adds the `coerce` node of a `KU` with
its `KD` premise (`kdBeforeKu_case_placed`). The search instantiates a universal
only at the slots of observations, and no other move of it merges such a slot
or adds a node there. A fact solved only by a source case without a derivation is
proved never to occur (`leafFailure_ne_inexact`: the leaf's certificate is
recovered from its path, whose explanations are cases of the model's sources,
which the scope asks to be exact, `SolvedForm.certificateOf_derivation`). Proved too: an undecided
negated ordering has its split (`acceptedMoves_ne_nil_of_notBefore`), and an
action at a slot whose class has no step its origin, by the rules or by an
entry of the source table, where every case of an entry contains a node at the
slot of the goal, as the scope asks (`acceptedMoves_ne_nil_of_actionWithoutStep`,
`accept_solveAction_table`), in `Tamalean/Core/Search/ProgressMoves.lean`; and a pending merge or eager split
has a move (`hasMove_of_unmerged`, `hasMove_of_unsplit`): the check calls the
generators of the eager moves on the leaf's expansion as the search does, and
the search accepts every move they propose, with progress
(`Tamalean/Core/Search/EagerMoves.lean`; a split under the resolved pattern
needs that a context's definitions have no cycle, so that resolving a resolved
pattern changes nothing, `resolveN_ctxDefs_resolveN`); and so has a pending
ordering, which the search proposes under the conclusion's pattern where the
checker would read the `KD` in a state instead (`hasMove_of_unordered`,
`Tamalean/Core/Search/OrderMoves.lean`). A `KD` of a
message variable that the leaf records as concluded after a `KU` of it, which
it logs at another slot or has in a state and orders before the conclusion,
is closed (`leafCloses_of_kuBeforeKD`): no ordering move is pending, so the
conclusion is ordered before every logging of the variable's `KU`, and a `KU`
in a state after one, which closes a cycle that `cyclicOrder` finds
(`cyclicOrder_of_cycle`); this is Tamarin's forbidden chain
(`hasForbiddenChain`). Where the leaf does not record where such a variable
comes from, the search's last tier records it (`provenanceMoves`: an edge into
a premise that carries the variable, and the sending of a received message that
carries it),
and the checker accepts each such move with progress
(`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`,
`Tamalean/Core/Search/ProvenanceMoves.lean`). A sort
condition the leaf does not meet is closed by `sortConflict` or `sortedClash`
(`leafCloses_of_sort`): it is one the leaf records, a side condition of a step's
instance included, since every node's are (`sort_of_firstFailure`, from
`Reached.sidesRecorded`), and a structural carrier, argument-wise at every
constructor, judges its term without destructors after the same definitions
(`not_sortUndecided`). A fresh name nodes of two classes take has a move, the
eager `freshUnique`, where the search restates every consumption of it
recorded under a metavariable the definitions rename
(`splitEq`) (`hasMove_of_freshTwice`, `Tamalean/Core/Search/FreshMoves.lean`).
The search, which substitutes definitions as the scope asks, leaves no other
consumption at a leaf without a move (`not_unrestatedFresh_of_eager`): a
consumption under a pattern the definitions change mentions a defined
metavariable, which the node that records the consumption mentions too, since
its instance covers its rule's parameters (`Reached.takersCover`), so that the
substitution of the definition is a move, or the metavariable is sorted and
defined as an application, which the closers close. A fresh name that two
`fr` steps of two classes generate has a move too, the eager
`freshUnique` on the name, which equates the steps that generate it, under
every carrier (`hasMove_of_freshGenerated`): the steps the check reports are
nodes that take the name or nodes that generate it
(`freshTwice_takesOrGenerates`). So the gap on a fresh name that two classes
take is removed. An equation
the leaf does not satisfy has a move, the decomposition of the smallest that
fails, or is closed (`not_equation_of_noMove`,
`Tamalean/Core/Search/EquationMoves.lean`): where the search has no move, the
case of a decomposition adds nothing the leaf lacks, so the leaf has the
argument equations, one of which fails and is smaller; heads that clash close
the leaf (`sortedClash`). A metavariable's equation that the leaf has already
is one its definitions do not read, and they read every equation of a
metavariable they can but for their occurs check, so the other side has the
metavariable below constructors only, which the occurs check closes
(`occursPair_of_unread`, `occursClash`). The search substitutes definitions,
as the scope asks, so every equation that fails at a leaf without a move is
between sides the definitions leave alone (`resolved_of_eager`): the closers
then close it, two different names, fresh or public, by `atomDistinctClash`
under every carrier (`leafCloses_of_names`: it compares two sides without
metavariables by their values, and every carrier fixes names); two
applications of one head with two arities never occur, the leaf being well
formed (`Reached.wellFormed`). So the gap on equations is removed. An action
observed at a
step that no instance of its class logs has a move, its origin: at a slot with
a node the search's last tier proposes it for every such goal of the goal
reader (`actionMoves`), and each of its cases adds an equation the leaf lacks;
at a slot without a rule, the origin of an action other than a `KU` or a `K` is
a chase (`hasMove_of_foreignAction`). Two rules at one
class of slots have a move: at one slot the closer closes the leaf, at two the
search takes `nodeEq`, which the checker accepts with no case
(`hasMove_of_twoRules`; the search proposes `nodeEq` for two nodes of different
rules too, which the closers, reading one slot or one equality of slots, miss
where a third slot identifies the two). An occurrence that no step supplies
has a move, but where a step supplies it modulo the theory (the row
`unsupplied`): the search's last tier proposes one for every goal of the goal
reader that no step supplies an occurrence, keyed by its premise position
where it has one, whatever the path's bookkeeping says (`supplyMoves`,
`acceptedMoves_ne_nil_of_unsupplied`, `Tamalean/Core/Search/AttackerMoves.lean`).
A `KU` or a `KD` that nothing explains has a move: the search's last tier
proposes one for every such goal of the goal reader (`explainMoves`), read with
the explanations of the path's source cases that the path's bookkeeping records,
case by case (`Memo.withCase`), which are the certificate the check recovers from
the path (`SearchReachable.certificate_eq`): the chase of the `KU`, of the `In`
it is needed for, or of the `KD`, that the leaf places in a state, and, at a slot
without a rule, the fact a logged `KU` comes from (`kuFact`) or the origin of a
logged `K` (`solveAction`, by the rules or by an entry of the source table). Every
`KU` and `KD` the check reports is placed so (`kuPlaced_of_leafFailure`,
`kdPlaced_of_leafFailure`), and every case of the sources of the scope adds a fact
or a step (`sourcesAddSlots_of_scope`), so the move progresses
(`acceptedMoves_ne_nil_of_unexplained`, `…_of_unexplainedKD`, in
`Tamalean/Core/Search/ProgressMoves.lean`).
The rows below say what is left. No model in the scope is known where any of them
fails.

| Hypothesis | The gap |
|---|---|
| `notOfStep` | never, for a fact in a state or a conclusion of the leaf itself that no node at its slot has (`NotOfStepLeft`): with a source table, on the table path or as graph sources (every structural model of the frontend has one), a fact at a fresh slot of an entry's leaf; and a source case's conclusion the certificate does not read. The check, which compares facts as patterns after the definitions, finds a node's fact where it is one under every solution of the equations: two patterns with one value under every valuation are one. The facts `kuFact` and the source cases place at fresh slots, and their copies, stay at slots without a step in the leaves the search reaches without a source table and without graph sources (`SearchReachable.factsPlaced`), and the `KD` that `kdBeforeKu` places in a state is the premise of the `coerce` it adds with it (the checker adds that `KD` only with its `coerce`, as Tamarin does) |
| `unsupplied` | a move for a fact at a slot without a node (a source case's ingredient), which the check counts (no linear fact a step consumes), that a step of the leaf supplies modulo the theory (`suppliedModulo`: a recorded conclusion, at a class that can come before it, with every argument `equated`), not as a pattern after the definitions, which is how the check counts its suppliers: the search does not chase it again, since another chase adds the same source cases at fresh names. Every premise of a node but a `KU` and a `KD` is read by its edge, its failure names the position, and its solution is proved to be a move (`acceptedMoves_ne_nil_of_unsuppliedAt`); every other counted fact has its move in the search's last tier, whatever the path's bookkeeping says, and every case of the sources of the scope adds a fact or a step (`sourcesAddSlots_of_scope`) |
| `foreignAction` | a move for a `KU` or a `K` observed at a slot without a rule whose class has a step, or at a class without a node where another observed action differs from it (`ForeignUnanswered`): the search takes the origin of such a `KU` through the reachable `KU` (`originMove?`), and not where the leaf has that `KU` after the slot already. The checker accepts the origin by the rules there too, but with it in the search's last tier `certify` loses the attack on `known_late` (`Test/Search/ReportedTraces.lean`): the leaf the attack is built from today is closed, and the leaf of the other case fails the check on two loggings of one `KU`, which the search does not merge where the criteria do not. Every other such action is proved to have a move, its origin, which the search's last tier proposes at a slot with a node (`actionMoves`) |
| `negatedLogged` | a move, at a slot whose class has neither a node nor an observed action, at a leaf that has opened all its formulas, where the search has a source table, on the table path or as graph sources (every structural model of the frontend has one). Everywhere else it is proved: at a leaf with a formula it has not opened, the opening is a move (`acceptedMoves_ne_nil_of_not_openedIn_any`); without a source table and without graph sources, from a seed that covers those slots (`SlotsCovered`: the slot's class has a node or an observed action, or a formula guards it, every way of opening it giving the slot an action or an equality with a covered slot), every leaf the search reaches covers them (`SearchReachable.slotsCovered`, `Tamalean/Core/Search/CoveredSlots.lean`): it opens an existential of a slot at a slot its body guards, and instantiates a universal only at the slots of observations and the free slots of its equation guards, where the checker may take any slot; at a leaf that has opened all its formulas a covered slot is anchored (`SlotsCovered.anchored`), and `openContra` closes the leaf. The statements from a seed take that the seed covers its slots as a hypothesis: MinimalPSK's seed `[¬Finish()@#0]` does not, and reaches the case with no move. The seed of a closed lemma guarded as Tamarin asks does (`SlotsCovered.of_certifySeed`, `Tamalean/Core/Search/GuardedSeed.lean`), so the statement about the lemma does not take it: the seed of `All #i #j. A()@#i & not (B()@#j) ==> F` does not cover `#1`, and Tamarin refuses the lemma, `#j` unguarded (`Test/Search/Completeness.lean`). A source table's leaves are any checked plan's, which can instantiate a universal at any slot (an entry goal `[A()@#0, ∀#k. ¬B()@#k ∨ ¬C()@#k]` and a plan that instantiates it at a fresh `#5`) |
| `kdOfVariable` | a move for a `KD` of a free message variable that the leaf orders after no `KU` of it (`KUBeforeKD`), at a leaf where the moves that record where such a variable comes from are done (`provenanceMoves` proposes none): every output, persistent fact, `Fr` or `KD` premise that carries the variable has an edge or a chain into it (a received message has its sending step, with its `KU` logged, as a node). Where such a move is pending, the search takes it, and the checker accepts it with progress (`acceptedMoves_ne_nil_of_provenanceMoves_ne_nil`); where the leaf orders a `KU` of the variable before a step that concludes the `KD`, the leaf is closed (`leafCloses_of_kuBeforeKD`). Left is the proof that a leaf where the moves are done orders such a `KU`: a walk back along its orderings, through the variables of the rules, which the scope's groundedness binds in premises (`GRuleRegistry.Grounded`), to a received message, and through the source cases' ingredients and recorded steps, at slots without a node, before which no move orders a producer. A rule that binds a variable of an output in no premise, `[] --> [!St(x)]`, makes the search stop at such a leaf, and the scope excludes it (`Test/Search/ProvenanceMoves.lean`) |
| `blocked` | an order of the classes that gives each class of the leaf's slots a time point that places it (at its own step, or, without a step, where the state has the facts the leaf places there, and after the classes the leaf orders before it), on a leaf whose constraints pass the check (`PlacedInOrder`), or a move at the leaf, so that the field as it was before, which asked for a move, implies it. The layout backtracks over the orders, its order of preference first, so the construction succeeds wherever some order does (`constructPlaced_of_placedInOrder`, and the leaf does not fail the check at the assembly, `leafFailure_ne_assembly`). Before, the field asked in effect that the order of preference succeed, which a leaf with two steps of one instance, whose source case takes the output of the second (`[In(x)] --[Got(x)]-> [Out(h(x))]`, `[In(h(y))] --[Fin(y)]-> []`), refuted for the order of the leaf's orderings alone; backtracking finds another order there, and so does the order of preference with the orderings of a source case's derivation (`SolvedForm.derivationEdges`). What is left is a leaf that every order refuses: the assembly of a class throws (a case the conditions do not cover, such as an output that a source case extracts from although the attacker built the message himself), the trace had what a class's step concludes from another step, the criteria put a `coerce` in its place or left it out, the state at the cut of a class without a step lacks a fact the leaf places there, or a time point would break an ordering, be that of a class the leaf separates from it, or leave a step between two slots the leaf says are adjacent. No model is known for any of them (`PlacementProbes` in `Test/Search/SolvedCheck.lean`: two extractions from one output, a pair the attacker receives and could build, a ciphertext forwarded with its key, a persistent fact whose only producer the leaf could order after its use; every class is placed in every order tried) |

The never-stuck statement takes none more: the path of every leaf the search
reaches replays into its certificate, so that its check runs
(`SearchReachable.certificate`, in `Tamalean/Core/Search/PathReplays.lean`: every
move the search takes is checked with its pruned cases, and where it takes a
source case the replay keeps the same cases), and that certificate is the one the
leaf's bookkeeping records (`SearchReachable.certificate_eq`); nor does the
statement on what `certify` gets.

Outside the statements, and assumed of `certify`: that `omega` and `grind`
close every leaf the plan hands to Lean's context (or its fallback closer
does), so that the kernel accepts the plan, and the resources the search and
the kernel take. `certifyData` only produces data: nothing is assumed of
`grind` in the statements, which stop where the tactic takes the data. The
tactic's rebuilding of the data as literal terms is not verified either: a
wrong term is one the kernel refuses, never a theorem.
Below an attacker move by the rules or a chain, the search explores a
step's cases with fuel while their open leaves stay within `rawLeafBound`. It
explores the later cases by the steps that cost no fuel only, and it fails, out
of fuel, where a later case needs a step that costs fuel. So with more fuel a
search that ran out of fuel may explore fewer cases with fuel, and the leaves it
fails with do not grow monotonically with the fuel. Under a
ground equation, multiset union, xor or Diffie-Hellman the gaps differ (the
module's documentation), and nothing is stated yet.

**Lemmas that apply a destructor are outside the statements.** The context
a search starts from, the lemma's seed, has to apply no destructor
(`Ctx.constructorOnlyB`, decided on the seed). A lemma such as
`All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)`,
over `rule R: [In(z)] --[A(z), B(z)]-> []`, puts `fst(x)` into an
observation, which the definition of `x` makes `fst(<?1, ?2>)`: a term that
is no normal form, which no reduction rewrites and no closer reads, and
`certify` is stuck on such a leaf (the check says so:
`Tamalean/Test/Search/Completeness.lean`). Without destructors the leaves'
patterns are normal forms over a structural carrier, so that equality modulo
the theory between them is their equality after the definitions. The bridge
to the full attacker and the `.spthy` reader refuse such a lemma already; a
lemma stated against the registry's attacker reaches `certify` as it is.
*Not done: how to lift it.* Each destructor equation of the model is
subterm-convergent, so it gives a table of two variants for its destructor
symbol: the argument matches the equation's left-hand side and the
application reduces, or it does not and the application is irreducible (a
normal-form condition on it). With that table the existing variant splits
(`Reduction.variants`, `defVariants`, `sortVariants`) would split a
destructor application of a leaf into the two, and the rewriting into the
normal form (`Reduction.normalize`) would take the first; the search would
then resolve such terms as it resolves those of the theories with tables.
The scope's conditions on the carrier and the seed would be dropped then.

## 7. Term theory and rewrite semantics

Trace terms are taken modulo the registry's theory, a term normalizer
(`GTheory`, `Theory.lean`). A `GTheory` need not be certified
(`GTheory.ofNormalizer`): a `tamarinProperty` is a statement modulo `E` only
through the registry's `ModuloTheory` instance, which names `E` and proves the
normalizer faithful to it (`ModuloTheory.lean`), typically from a
`NormalizerCert` (`NormalizationSpec.lean`). A frontend model's theory is the
certified theory of its equational builtin, if any (Diffie-Hellman, xor,
multiset: `Tamalean.Theories`), with the model's destructor axioms layered on it
(`RTheory.withDestructors`) and ground equations above those
(`RTheory.withGround`), and the frontend registers the instance. Every step's
premises, actions, and conclusions are the normalized instances of its
patterns, and `tamarinProperty` states a property over `E`-classes
(`ModuloTheory.Holds`).
Destructor symbols may appear in declared rewrite rules, from which attacker
destruction steps are derived, but destructor applications are banned from
protocol fact and action *patterns*. Section 7.1 records the remaining
valuation-level gap.

Consequences:

- protocol rule patterns cannot explicitly contain stuck destructor applications,
  and neither can the default attacker's;
- protocol rules must encode successful destructor use through constructor
  patterns;
- equality is equality of normal forms, but matching is syntactic (§1.2);
- variant-based matching and rewriting are absent;
- a model's own equations must be subterm-convergent destructor axioms
  (`GRewriteRule.valid`) or have a ground right-hand side, one equation per
  head, and a model has at most one equational builtin.

Any further equational theory needs its own normalizer and, for statements
modulo `E`, a faithfulness proof (for example from a `NormalizerCert`).

### 7.1 Ground valuation well-formedness is not yet enforced

The rule validator checks that pattern syntax has correct arities and, for a
protocol rule, contains no destructor symbols (`GProtocolRule.valid`). An
attacker rule may apply a destructor symbol; that no rule of a registry does is
the registry's check (`GRuleRegistry.constructorOnlyB`), which every registry the
frontend generates passes (`GRuleRegistry.constructorOnly_of_default`). However,
`GStep.valuation` is currently an arbitrary total term valuation. A metavariable
in a valid pattern can therefore be instantiated with a ground function
application of the wrong arity or with a destructor-containing ground term.

What a trace records is the normalized instance. For a registry whose rules are
variable-originating and constructor-only (`Grounded`) and whose carrier
preserves destructor-freeness and reflects it
at metavariables, every term of every reachable state and action label is proved
destructor-free (`reachable_destructorFree`, `trace_destructorFree`,
`DestructorFree.lean`). If its normalizer is moreover structural (a model without
an equational builtin or ground equations), every such term is also proved
well-formed (`reachable_wellFormed_of_structural`, `trace_wellFormed_of_structural`,
`WellFormed.lean`): normalized, the value of a step's metavariable is a subterm of a
term of one of its premises, or an atom. A carrier with the construction laws, which a
layer of ground equations over such a normalizer has, and so have the frontend's carriers
over Diffie-Hellman, with or without ground equations (`constructionLaws_withDestructors`,
`constructionLaws_withGround`, `Theories/DHGroup/FreshNames.lean`), gives both for every
term of every reachable state (`reachable_constructible`, `Constructible.lean`), for a
registry whose rules bind every variable of a conclusion at a premise position below
symbols at which the normalizer is argument-wise. For any other registry arity
well-formedness of trace terms is not enforced, so comments claiming that every
term in every trace is well-formed are stronger than the semantics there. This
needs either:

- a well-formed/constructor-only predicate on rule valuations and transitions;
- an intrinsically well-formed ground-term representation; or
- a proof that every parameter value is constrained by well-formed premises or
  side conditions, together with a rule-validity check enforcing that discipline.

Until then, the no-stuck-terms restriction is guaranteed syntactically for the
patterns of protocol rules and of a registry that passes its check, and for
trace terms only under the hypotheses above.

## 8. Lemmas that mention `KU`, and redundancy criteria

Tamarin's constraint solver rules out attacker derivations for which an
equivalent derivation always remains: the attacker constructs a pair from its
components instead of coercing it, derives each message once, and so on. In
Tamalean's terms these are *redundancy criteria*, and the traces a model's
criteria keep are its *non-redundant* traces: Tamarin's normal-form conditions
(CSF'12, §V-C, N1–N7) are redundancy criteria in this sense, and its normal
dependency graphs are the non-redundant traces.

A lemma written with `tamarinProperty` or read from a `.spthy` file is stated
over every trace of the full attacker (`ModuloTheory.Holds
registry.withDestructorConstructions φ`, §3), and one written out against the
registry's attacker over every trace of that (`ModuloTheory.Holds registry φ`).
For a formula that mentions no `KU`
action, whose time quantifiers are all guarded, and that is closed
(`TraceFormula.bridgeableB`), that is Tamarin's reading: a redundancy
elimination only adds and drops `KU` labels and silent steps, which such a
formula cannot see (Tamarin's Lemma 19; the bridge is
proved for all criteria, see below). A time point is guarded as in Tamarin's
guarded fragment: by an action of its block's guard, or by an equality of the
guard whose other side is guarded or bound further out, the actions read first,
then the equalities once each, in order (`NNFFormula.timeGuarded`), so
`Secret(A, B, s) @ i & j = i ⇒ Honest(A) @ j` is bridgeable, as the property DSL
and Tamarin accept it; `Tamalean/Test/Semantics/GuardedEqualities.lean` compares
twelve formulas with Tamarin 1.10.0's verdicts. The check asks nothing of message
variables, which Tamarin also requires to be guarded: the bridges do not need it.
It also accepts a few formulas Tamarin rejects, soundly: a guard among the negated
atoms of a universal's consequent, or an action under a further quantifier of its
block's kind. For a lemma that mentions `KU` the
readings may differ, against either attacker; the examples below are against the
registry's, where such a lemma is stated explicitly (§3):

- an all-traces lemma with `KU` is at least as strong as Tamarin's, and can be
  false although Tamarin proves it: `KU(<'1', x>) @ i ⇒ ∃ j. KU(x) @ j`
  (`certify_all_traces`, which proves over every trace, fails on it), which
  `certify` proves over the model's non-redundant traces (both in `Tamalean/Test/Redundancy/Pairing.lean`), as is
  `KU(h('c')) @ i ⇒ ∃ j. KU('c') @ j & j < i` in a model that sends `h('c')`
  (`Tamalean/Test/Redundancy/FreshNames.lean`), and so is `KU(x) @ i & KU(x) @ j ⇒ i = j` (`Tamalean/Test/Redundancy/Merges.lean`);
  the first one also over the non-redundant traces of a Diffie-Hellman model and of
  an xor model whose constructions can cancel to a pair (`Tamalean/Test/Redundancy/NormalConstruction.lean`);
- an exists-trace lemma with `KU` is at most as strong as Tamarin's.

**Which tactic proves which statement.** `certify` and the tactics that work by
hand (`check`, `check_open`, `check_open_partial`, `refute_enter` and the step
tactics) search and check over non-redundant traces only. A statement over
non-redundant traces is entered as it is, and a lemma over every trace is taken
there through the bridge; a lemma against the full attacker is taken to the
registry's attacker first, through the bridge to it (§3). Where the bridge does not apply (the formula mentions
`KU`, has a time point that no action or equality with a guarded time point
guards, or is not closed; or the model
declares no criteria), the tactic refuses the goal at once, before any search,
and names the reason and two ways forward:

- state the lemma over the model's non-redundant traces,
  `ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)` (`Redundancy.lean`;
  `Tamalean/Test/Redundancy/NonRedundantTraces.lean` has examples), which is
  Tamarin's reading of it. There is no DSL or `.spthy` syntax for it: a lemma
  with `KU` read from a file stays a statement over every trace of the full
  attacker, which no tactic takes, and its
  statement over non-redundant traces is written by hand. It refers to the
  criteria of the `HasRedundancyCriteria` instance in scope, so what such a
  theorem means depends on the criteria the model declares; a lemma stated over
  every trace never does;
- prove it over every trace with `certify_all_traces`: the same search without
  redundancy criteria, and the kernel checking its plan with `checkLeafPlan`
  and no criteria (`checkLeafPlan_sound_all`).
  Tamarin has no counterpart: it proves a lemma over its normal dependency
  graphs alone. The tactic only proves. It builds no trace, so the sources it
  runs with need only cover every case, and when its search ends in a solved
  leaf, or one it is stuck at, its report points back to `certify`, on the
  negated goal or on the lemma stated over non-redundant traces.

Limits of this split:

- a lemma stated over non-redundant traces cannot yet be reused by another
  search (`with [...]`): a reusable lemma has to hold on every valid trace
  (`ReusableLemma.Holds`). A lemma proved over every trace can, whether `certify`
  proved it through the bridge or `certify_all_traces` proved it there, and so can
  one proved against the full attacker (`ReusableLemma.ofFullAttacker`, §3). So the
  lemmas on `KU` that are reused (`secrecy_KU`, `first_message_KU`, …) keep their
  statements over every trace of the registry's attacker, written out, and are
  proved by `certify_all_traces`. A source
  can be certified over non-redundant traces alone (§1.3); a lemma cannot yet;
- there are no step tactics over every trace: a proof by hand is over
  non-redundant traces;
- a goal that a trace proves is `certify`'s, over every trace and over
  non-redundant traces (§6); `certify_all_traces` refuses it.

**Every model declares the built-in criteria** (`Builtin.criteria`,
`RedundancyBuiltin.lean`), which so far are five packages, *normal construction*,
*pairing*, *fresh names*, the *merges* and *deconstruction before construction*;
a model over multiset union declares a sixth on top of pairing and the merges, *union
elements*, with fresh names on top of it (`Builtin.unionCriteria`, `RedundancyUnion.lean`),
and a model over Diffie-Hellman
or xor another, *deconstruction at the first argument of a commutative symbol*
(`Builtin.withCommutative`, `RedundancyCommutativeSound.lean`, below). A model over
Diffie-Hellman whose rules pass the multiplication restriction also has *normal
deduction*, right after normal construction (`Builtin.deductionCriteria`,
`RedundancyDeductionCriteria.lean`, below), and deconstruction before construction on top,
with fresh names in the same criterion (`Builtin.deductionOrderFreshCriteria`; without them,
`Builtin.deductionOrderCriteria`; `RedundancyDeductionOrder.lean`, below). A package
belongs to what it is about: pairing to implicit pairing, which every model has,
normal construction and the commutative symbols to Diffie-Hellman and xor, normal
deduction to Diffie-Hellman, union elements to multiset union.
Which models get which, as the frontend decides them once per model in the kernel,
whether the checker's evidence lets them split a logged pair eagerly (below), and
which default sources the frontend registers for them (§3):

| Model | normal construction | normal deduction | pairing | eager splitting | fresh names | merges | deconstruction before construction | union elements | default sources |
|---|---|---|---|---|---|---|---|---|---|
| no equational builtin, no ground equation | – | – | ✓ | ✓ | ✓ | ✓ | ✓ | – | derived from the registry |
| ground equations, no equational builtin | – | – | ✓ | ✓ | ✓, unless a rule takes a variable from below a ground equation's head alone | ✓ | ✓ | – | derived, for the model without its ground equations |
| multiset union, with or without ground equations | – | – | ✓ | ✓, of pairs and of unions | ✓, on top of union elements, unless a rule takes a variable from below a ground equation's head alone | ✓ | – | ✓ | the exposure analysis's (with ground equations: for the model without them) |
| Diffie-Hellman or xor, with or without ground equations | ✓ | ✓ under Diffie-Hellman, when every rule passes the multiplication restriction | ✓ | ✓ | ✓ under Diffie-Hellman, with deconstruction before construction, unless a rule takes a variable from below a symbol of the group, a destructor or a ground equation's head alone | ✓ | ✓ under Diffie-Hellman with normal deduction | – | none: the model's file registers its analyses |

Pairing is Tamarin's
normal-form condition N2 for implicit pairing's `pair` (`RedundancyPairing.lean`).
No `coerce` step concludes `KU(<a, b>)`: the attacker can take the pair apart
and rebuild it. Its redundancy elimination replaces such a `coerce` by the
projections (`kd_fst`, `kd_snd`), the components' own derivations (split again if
they are pairs, `coerce` otherwise) and `ku_pair`, whose label is the replaced
step's. The frontend declares it for every model, and decides its requirements
(the projection and construction rules, a normalizer that is argument-wise at
`pair`) once, in the kernel. Its forbidden pattern is Tamarin's `illegalCoerce`: a
context that names a `coerce` of a pair, read off the `KU` the context records as
the step's conclusion or the `KD` it records as its premise (a search records the
premise of an attacker's step and not its conclusion), after the context's
definitions: a `coerce` of `?x` is one of a pair once the context has
`?x = <a, b>` among its equations. For a model whose normalizer brings no
argument-wise head to the root of another constructor's application
(`GTheory.KeepsArgwiseRoots`, `RootHeads.lean`), the frontend also registers the
checker's evidence for eager splitting (below): there only `ku_pair` constructs a
pair, so a logged `KU(<a, b>)` always follows the logged `KU(a)` and `KU(b)`. The
kernel decides that law once per model: a structural normalizer has it (a model
without an equational builtin), a rewrite theory has it when every constructor is
argument-wise or keeps its head (`RTheory.rootsKeptB`: multiset union, whose AC
normal forms keep the root; the union deconstruction of such a model concludes
`KD` and logs nothing, so it is none of the steps that log `KU`: it can conclude
`KD(<a, b>)` from `KD(<a, b> ++ c)`, and the `coerce` of that pair is what the
criterion rules out), and a ground
layer keeps the law of the theory below it, since a ground equation's right-hand
side is a constant (`RTheory.withGround_keepsArgwiseRoots`). Under Diffie-Hellman or
xor it fails: a construction can cancel to a pair (`(<a, b>^x)^(x⁻¹)` under
Diffie-Hellman, `<a, b> ⊕ c ⊕ c` under xor). There normal construction rules such
constructions out, and gives the same evidence.

Normal construction is the part of Tamarin's normal-form condition N1 (the rule
instances of a normal dependency graph are ↓-normal) that concerns the conclusion
of a construction step (`RedundancyNormal.lean`): a construction at a symbol of the
theory (`exp`, `mult`, `inv`, `one` and `DH_neutral` under Diffie-Hellman, `⊕` and
`zero` under xor) concludes an application of a symbol of the theory, never a pair
or another of the *layer atoms* (`Theory/LayerAtoms.lean`) its premises carry, so
`ku_exp(<a, b>^x, x⁻¹)` and `ku_xor(<a, b> ⊕ c, c)` are ruled out. A ↓-normal
instance of Tamarin's `c_exp` or `c_xor` concludes the application itself, up to AC,
so its root stays on the theory's layer; Tamarin's condition asks more (every term of
the instance normal), and the criterion asks what eager splitting reads. Its
redundancy elimination replaces such a step by another derivation of its `KU w`.
The layer atom `w` is a layer atom of one of the step's premises (the theory's
layer-atom law); following how that premise was obtained, back through the
constructions that keep `w` as a layer atom of an argument, either a step made `w`
itself known by construction, and then `KU w` is known and the step is dropped, or a
`coerce` of a deconstructed term started the chain, and then the theory's
deconstruction rules (`d_exp`, `d_xor`: `AttackerRules.kdTheoryRule`) replay the
constructions as deconstructions, with their own valuations, down to `KD w`, and a
`coerce` makes it `KU w`. A coerced pair is then taken apart and rebuilt by pairing's
elimination, which comes next. The replacement concludes what the step concluded and
logs only `KU` actions, so the trace stays valid with the same labels. The package
comes first among the built-in criteria, and pairing's elimination keeps it (it
inserts no construction at a theory symbol). The frontend decides its requirements
once per model, in the kernel (`NormalConstruction.okB`: the default attacker's
shape, fresh names from `fr` alone, `coerce`, the theory's symbols constructors that
are not argument-wise and have their deconstruction rule at every argument
position), with the theory's layer-atom law proved once per theory
(`Tamalean.Theories.DHGroup.rtheory_layerAtomsClosed`, `Tamalean.Theories.Xor.xorTheory_layerAtomsClosed`)
and lifted through the model's destructors and ground equations
(`RTheory.withDestructors_layerAtomsLaw`, `RTheory.withGround_layerAtomsLaw`), and
with the carrier's law that every other constructor keeps its root off the theory's
layer (`GTheory.OffLayerRoots`: it is argument-wise there, or a ground head, which
normalizes to itself or to a constant, `RTheory.withGround_offLayerRoots`). It
declares the package for every model over Diffie-Hellman or xor, the Diffie-Hellman
case study, whose signing equation is a ground equation, and the xor case study
among them.
On the non-redundant traces of a model with the package only `ku_pair` concludes a
pair (`transparentSplit_normal`), so the frontend registers the evidence for eager
splitting for it too, with that proof as its certificate
(`Builtin.normalEvidence_sound`). Tamarin 1.10.0 verifies
`KU(<'1', x>) @ i ⇒ ∃ j. KU(x) @ j` on a model that leaks `<'1', ~n>^~k` and `~k`,
and on its xor analogue, in two steps and without a warning; `certify` proves it over
those models' non-redundant traces, in one split, and it is false over every trace
(`Tamalean/Test/Redundancy/NormalConstruction.lean`).
Its forbidden pattern `kuOffLayer` is a context that names a step of the construction
rule of a symbol of the theory and makes the term the step concludes one that is not
an application of a symbol of the theory under any valuation. An attacker's step
records no conclusion, and a construction logs the `KU` of the term it concludes, so
the pattern reads the `KU` the context logs at the step (`ForbiddenPattern.ofLoggedResolved`),
after the context's definitions, and the terms the context's equations equate that
term with. Such a term is one the context sorts (`~x`, `$A`: a fresh name, a public
constant), an application of a constructor outside the theory (a pair, `h(t)`: the
carrier keeps its root off the layer, `GTheory.OffLayerRoots`), or a closed term whose
normal form is none (a constant). An application of a symbol of the theory to open
terms may normalize to anything, as may an application of a destructor and a variable
without a sort: the pattern leaves them. So of the sources of `KU(~x)` by the rules,
the cases of `ku_exp`, `ku_mult` and `ku_inv` (of `ku_xor` under xor) are closed, as
are those of `KU('c')` and `KU(<a, b>)`; and the secrecy of a name that no rule sends
is proved by `certify` under both theories, with those cases closed by the pattern
(the same file). It closes no case of a chain: normal deduction's patterns do, for a
model that has it (below).

Deconstruction at the first argument of a commutative symbol is the part of Tamarin's
deconstruction rules being taken modulo AC that Tamalean's rules per argument position
do not have (`RedundancyCommutative.lean`). At `mult` or `⊕` the rule at the second
argument, `[KU x, KD y] --> [KD f(x, y)]` (`d_mult_1`, `d_xor_1`), does what the rule at
the first does with the arguments swapped; Tamarin has one `d_xor` and no deconstruction
at `mult`. The criterion keeps the traces without a step of the rule at the second
argument of a symbol the carrier records as commutative (`GTheory.commutative`: a rewrite
theory records its associative-commutative symbols, with the law that the normalizer
agrees on `f(a, b)` and `f(b, a)`, `RTheory.rNorm_comm`). Its elimination swaps such a
step into the rule at the first argument, with the same premises, conclusion and label:
every transition stays the same transition, so the trace stays valid with the same
labels, and every built-in criterion holds, since each reads, of a step that concludes no
`KU` fact, only its conclusion and label (`Builtin.criteria_map`). It comes last, since
normal construction's elimination inserts deconstructions at any argument. Its forbidden
pattern `kdSecondArgument` names a step of such a rule, so the case of a chain step for
`d_xor_1` or `d_mult_1` is closed (`Tamalean/Test/Redundancy/CommutativeDeconstruction.lean`).
The frontend decides its requirements once per model, in the kernel
(`CommutativeDeconstruction.okB`: each commutative symbol a constructor with two
arguments whose rule at the first argument is in the registry), and declares it for
every model with normal construction; the checker's evidence is that of the built-in
criteria below it (`ReductionEvidence.extend`). The exponent of `exp`, which is not
commutative, keeps its rule (`d_exp_1`), which Tamarin does not have either: removing it
is a criterion whose elimination turns the deconstructions after it into constructions.
That criterion is normal deduction (below). A model that has it admits no deconstruction
at `mult` at all: this criterion then holds of every trace normal deduction keeps, its
elimination finds no step to swap, and its pattern closes nothing that normal deduction's
`kdUnadmittedRule` does not. It stays among such a model's criteria all the same.

The factor invariant is the fact that Tamarin's other restrictions of the Diffie-Hellman
rules rest on (CSF'12, extended version, Lemma 13), proved for the registries that pass a
multiplication restriction (`Tamalean/Theories/DHGroup/FactorInvariant.lean`). It
is no criterion: it holds of every trace, and so far no reduction and no pattern reads it;
the elimination of normal deduction does (below). A position of a term is *accessible* when no exponent lies above it,
and an *accessible factor* is an atom of the signed bag of a product at such a position
(`DHGroup.Accessible`, `DHGroup.AFactor`, `Factors.lean`). On every run of such a registry,
for every fact a step concludes and every product at an accessible position of it, every
atom of the product's bag is known, itself or its inverse, as `KU` or as `KD`, in the state
before the step (`DHGroup.factor_invariant`); hence every atom of the bag of a known term is
known up to inverse (`FactorRestricted.atoms_known`), which is what closes the known terms
under multiplication.

The check (`DHGroup.multRestrictedB`, `MultRestricted.lean`) asks of a rule what the proof of
the invariant needs, which of a conclusion is less than Tamarin's `multRestrictedReport'`
asks. It reads a conclusion at its accessible positions only, so an exponent of a conclusion
may hold anything, a product or a variable that no premise has. The term at an accessible
position is given to the rule, or a variable of sort public or fresh, or an application that
is no product, with its arguments covered, of an exponentiation the base alone, or a name. A
term is *given* when a premise
exposes it, or when the attacker can make it before the step by multiplying: it is built by
`mult`, `inv` and `one` from the terms of the rule's `KU`, `KD` and `In` premises, each as a
whole. A premise term exposes itself and what its arguments expose: below a symbol at which
the carrier normalizes argument-wise, below `inv`, and in the base of an exponentiation. The
exponent of an exponentiation, a product, and an application of any other symbol of the
theory, a destructor or the head of a ground equation, are exposed only as a whole. `mult`
is such a symbol in a premise, as in the paper's definition of a `*`-restricted protocol.
The term of an `In` premise counts as known where the attacker alone sends
(`DHGroup.sendsKnown`): every rule of the registry that concludes an `In` fact has made its
term from terms the attacker knows, as `isend` has, the one such rule of a model.

What is given is read modulo the group laws of `mult`, `inv` and `one`, over the factors as
they are written (`DHGroup.sameProduct`, `DHGroup.rooted`): a term is given when it is equal
to a term that a premise exposes or to its inverse, and when a power of it is equal to a term
the attacker can make, so that its exponents are a rational combination of the known
terms'. So `[St(x*y)] --> [Out(inv(y)*inv(x))]` passes, and
`[In(x*y), In(x)] --> [Out(y)]`, which divides one received term by the other, and
`[In(x*x), In(y*y*y)] --> [Out(y*x)]`, whose conclusion has `(x*x)*(x*x)*(x*x)*(y*y*y)*(y*y*y)`
for a sixth power. The combination is looked for by an elimination without fractions that
the kernel runs, and its result is checked: nothing is proved of the elimination, and that it
finds every such combination is not. It gives up where the root, or a power of a known term
in the product, would be above 16 (`DHGroup.eliminateBound`); the term is then not given by
it, and the rule fails unless it passes otherwise.

Nothing the check asks can be dropped: for each, the test has a model that fails by one rule,
which fails by that alone, and a run on which the rule concludes a product with a factor that
nobody knows before the step (`Tamalean/Test/Theories/DHFactorInvariant.lean`).
`[In('g'^e)] --> [Out(e)]` sends the exponent `~a*~b` of a received `'g'^(~a*~b)`;
`[In(x*y)] --> [Out(x)]` reads `~a` and sends `~a*inv(~b)`; `[In(fst(x))] --> [Out(x)]` reads
`~c` and sends `<~c, ~a*~b>`, and `[In(verify(s, k))] --> [Out(s)]` reads `true` and sends a
signature of `~a*~b`; `[Fr(~x), Fr(~y)] --> [Out(~x*~y)]` multiplies two names it has just
generated; `[In(<x, y>)] --> [Out(x*y)]` multiplies the components of a pair that the
attacker forwarded without taking it apart; and in a registry with a rule that sends past
the attacker, `[In(x), In(y)] --> [Out(x*y)]` multiplies two names so sent. The check is not
complete in the other
direction. It compares the factors of a product as they are written, not modulo the theory:
`x^(y*z)` and `(x^y)^z` are two factors. And it knows the terms of `KU`, `KD` and `In`
premises only: `[St(x*x)] --> [Out(x*x*x)]` fails, though the factors of an instance of its
conclusion are factors of the instance of its premise.

The attacker's rules are checked with the model's, so nothing is assumed of them: all pass,
`ku_mult`, `d_mult_0` and `d_mult_1` because they multiply the terms of two `KU` or `KD`
premises, and the rules Tamarin's attacker has not (`d_exp_1`, the deconstructions at `mult`,
`d_inv_0` of any term, constructions that cancel, the full attacker's destructor
constructions) are among them. The carrier's part is proved once and lifted through a
model's destructor and ground equations (`AFactorsClosed`, `FactorCarrier.withDestructors`,
`FactorCarrier.withGround`); the kernel evaluates the check. `dh_exponent.spthy`,
`dh_exponent_product.spthy`, whose rule `Gen` publishes `'g'^(~x*~y)`, and the signed
Diffie-Hellman example pass; and the 24 of Tamarin's CSF'12 examples that are over
Diffie-Hellman pass as the reader represents them. The frontend emits the requirement
(`DHGroup.FactorRestricted`) with those of normal deduction (below); a model that fails the
check keeps the criteria without normal deduction, and loses nothing it had before.

Normal deduction is the criterion that the attacker's steps at the symbols of an equational
theory are Tamarin's (`RedundancyDeduction.lean`), generic in the tests a theory supplies
(`TheoryDeduction`): a construction at a theory symbol does not cancel (its application to
the normalized arguments is its own normal form up to the arrangement of an
associative-commutative symbol's arguments, Tamarin's N1 for the construction rules); a
deconstruction at one reads a `KD` the theory admits (the rules Tamarin has a non-trivial
variant for); and no deconstruction at a symbol of a declared list reads the `KD` that an
earlier one at that symbol concluded (Tamarin's `forbiddenEdge`, stated on facts). A model
over Diffie-Hellman whose rules pass the multiplication restriction has it among its
criteria, right after normal construction and before pairing; no other model has it. The
elimination (`NormalDeduction.eliminate`,
`RedundancyDeductionSimulation.lean`) is the papers' induction (CSF'12, extended version,
Lemma 1; CSF'18, Theorem 1): a fold over the trace that builds the new trace alongside and
keeps, between the states of the two runs, that everything known stays known, as `KU` or as
`KD` (`Answers`). That is less than the other eliminations keep, and it has to be:
`d_exp_0(~h, ~y)` on a received `~h` concludes `KD(~h^~y)`, which no trace that meets the
criterion concludes; its counterpart has `KU(~h^~y)`. A step that logs only `KU` and
concludes only knowledge the new run has is answered by nothing (every `coerce`, every
equality check); a construction or a deconstruction at a theory symbol, at any argument, by
the theory's closure (`TheoryClosure`: from known arguments, steps that meet the criterion
and after which the application's normal form is known); a destruction by itself where the
new run has its carrier as `KD`, and where it has it only as `KU`, by nothing or by the
deconstruction rule further down its equation, since the carrier was then built from its
arguments; every other step by itself, after a `coerce` of each `KU` premise the new run has
only as `KD`. A step that would derive a `KU` or a `KD` fact again is left out as a block is
appended, so the new run meets the merges as it grows, which the closure at `exp` reads. For
a registry with the requirements the result is a valid trace that meets the criterion, with
the labels that are no `KU` actions (`eliminate_valid`, `eliminate_criterion`,
`kuFreeLabels_eliminate`), and the criterion implies normal construction's. Under
Diffie-Hellman (`Theories/DHGroup/Deduction.lean`, `DeductionClosure.lean`,
`NormalDeduction.lean`) the tests are: at `exp`, a construction's base is no exponentiation
and not `DH-neutral` and its exponent not `one`, a deconstruction reads an exponentiation at
the base, and none follows another; at `mult`, neither argument of a construction is `one`,
at most one has a denominator and no atom of one's numerator is in the other's denominator,
and there is no deconstruction; at `inv`, the argument of a construction has a numerator and
no denominator, and a deconstruction reads an inverse. The closure at `mult` and `inv`
builds a normal form from its atoms, each known up to inverse by the factor invariant and
made known by a `coerce`, or by `d_inv_0` and a `coerce`; the closure at `exp` constructs
where the base is no exponentiation or was built by `ku_exp`, and takes one exponentiation
with the merged exponent where `d_exp_0` concluded the base (CSF'12, extended version, pp.
29–32). The requirements (`DHGroup.DeductionRequirements`) are normal construction's, the
multiplication restriction, that the theory symbols are the five of the DH group, and that
every rule that reads `KD` is `coerce`, the equality check, a deconstruction rule of a
theory symbol, or a destruction whose walk down its carrier is closed
(`NormalDeduction.walkOk`: the symbols on the way to the conclusion's term are
argument-wise, and the registry has the deconstruction rule of every level); the kernel
decides each but the carrier's laws, and `dh_exponent.spthy` and the signed Diffie-Hellman
example pass. For an equation whose right-hand side sits deeper in its carrier
(`dec(enc(g(x), k), k) = x`) a destruction of a term the new run has only as `KU` is moved
onto the rule one or more levels down (`rebaseOnto`, as deconstruction before construction's
`rebaseWalk`, under a normalizer that is argument-wise on the path only). A model that
publishes a product of two names fails the requirements by the restriction, and there the
criterion would lose traces: after `Out(~a*~b)` and `Out(~b)` the attacker knows `~a` only by a
deconstruction of the product (`Tamalean/Test/Redundancy/NormalDeduction.lean`, where the
kernel evaluates the elimination on traces).

Among a model's criteria normal deduction is a `RedundancyStep` on top of normal
construction (`NormalDeduction.step`, `RedundancyDeductionCriteria.lean`), whose criterion
its elimination's result meets, since normal deduction implies it. The eliminations after
it keep it. Pairing's inserts `coerce`s, projections and constructions of `pair`, which are
steps outside the theory, anywhere in the trace (`normalDeduction_pairingEliminate`, with
`PairwiseOrdered.rewrite` for the part of the criterion on pairs of steps); the merges
remove steps; and the elimination of deconstruction at the second argument of a commutative
symbol changes no step at a theory symbol, since the theory admits no deconstruction there
(`normalDeduction_commutativeEliminate`). So the criteria of such a model are normal
construction, normal deduction, pairing, the merges and the commutative criterion
(`Builtin.deductionCriteria`, `Builtin.nonRedundant_iff_deduction`), and the checker's
evidence for them is eager splitting and the merges (`Builtin.deductionEvidence`). Fresh
names are no criterion of their own among them, since `d_exp` concludes no subterm of its `KD`
premise; deconstruction before construction comes on top of them, with fresh names in the same
criterion (below).

It has four forbidden patterns, each proved from the criterion and generic in a theory's
tests on the patterns of a context (`NormalDeduction.PatternTests`; Diffie-Hellman's are in
`Theories/DHGroup/DeductionPatterns.lean`):

- `kdUnadmittedRule`: a step of a deconstruction rule of the theory that has no admitted
  instance. Under Diffie-Hellman `d_exp_1`, `d_mult_0` and `d_mult_1`, whatever their
  arguments;
- `kdUnadmittedPremise`: a node of a deconstruction rule whose `KD` premise, after the
  context's definitions, has no admitted instance: under `d_exp_0` a term that is no
  exponentiation, under `d_inv_0` one that is no inverse. A pattern stands for the normal
  forms of its instances, and an application of a symbol of the DH group to open terms may
  normalize to anything: `mult(?a, ?b)` is `'g'^~x` at `?a = 'g'^~x`, `?b = one`, and
  `inv(?a)` is one at `?a = inv('g'^~x)`. So the test accepts what is the same under every
  valuation that realizes the context (`DHGroup.patternShape`): a term the context sorts, a
  closed term, or an application of a constructor outside the theory, whose normal form is
  off the theory's layer; `one` and `DH_neutral`; an exponentiation or an inverse of terms
  off the layer, which is its own normal form; and, under `d_inv_0`, a tower of
  exponentiations over a base off the layer, whose normal form is the base or an
  exponentiation of it whatever the exponents are (`DHGroup.towerBase`,
  `DeductionRequirements.tower_normal`). It accepts no application of `mult`, of `inv` to an
  open term, or of a destructor, and no metavariable without a sort;
- `kdTwice`: an edge of the context from the conclusion of `d_exp_0` into the `KD` premise
  of another `d_exp_0`, Tamarin's `forbiddenEdge` for two exponentiation rules. It reads the
  edge: two such steps that the context only orders are not closed, since the later one may
  read a `KD` that a third step concluded. A realized edge says that the two facts are one
  and that its source is the earlier step, which is what the criterion excludes;
- `kuCancels`: a node of a construction rule whose arguments, after the definitions, are
  those of no normal application: `ku_exp` whose base is an exponentiation of terms off the
  layer or `DH_neutral`, or whose exponent is `one`; `ku_mult` with an argument `one`;
  `ku_inv` of an inverse of a term off the layer, or of `one`. It reads the node's
  arguments, not the term the step logs: `ku_exp('g'^~x, ?k)` logs what the normal
  `ku_exp('g', ~x*?k)` logs.

The second and the fourth read which pattern stands at which parameter of a rule. A node
says that and its loose record does not, so the plan checker and the search now hand a
forbidden pattern the context itself, where they handed it the expansion
(`NamedCloser.check`, `Search.patternCloses`); the patterns that read loose records expand
what they are given, as before, and the two new constructors are
`ForbiddenPattern.ofNode` and `ForbiddenPattern.ofEdge` (`RedundancyPatternsSound.lean`).

The frontend emits the requirements for a model over `diffie-hellman`
(`{registry}NormalDeduction`, by `emitNormalDeduction`), and the kernel decides the
multiplication restriction, the five symbols and the rules that read `KD` once per
registry: with the criteria and their evidence that is 0.05 s of the kernel's time for
`dh_exponent.spthy`, for `dh_exponent_product.spthy` and for KEA+ with adversarial key
registration of Tamarin's CSF'12 examples (29 rules with the attacker's), and 0.12 s for
STS-MAC, whose signature check is a ground equation and which therefore has two
registries. A model that fails a check keeps the criteria without normal deduction
(`Builtin.withCommutative`), and with `set_option tamalean.criteriaInfo true` the frontend
says which of its rules fail the restriction. Of the repository's models over
Diffie-Hellman, 22 have the criterion, among them the signed Diffie-Hellman example,
`dh_exponent.spthy`, `dh_exponent_product.spthy` and the two `braces` fixtures, and 9 have
not, each by a rule that fails the restriction (`P2` of `FbPrec`, which publishes the
product `'g'^~x * ~y`, and models the tests write to fail it); one more, whose rule reads
below the head of a ground equation, has it for its registry without the equation only. The
24 of Tamarin's CSF'12 examples over Diffie-Hellman have it.

What it changes in a search. No plan of the repository's examples and tests changes, for a
model over Diffie-Hellman or any other (171 plans, 45 attacks and 15 witnesses, as
`tamalean.certifyStats` logs them), and the kernel checks the certified Diffie-Hellman
proofs in the time it took (5.2 s). A search that failed can now end: for
`[Fr(~x)] --[Secret(~x)]-> [Out(h(~x))]` over `diffie-hellman`, the secrecy of `~x` was
stuck at a leaf that equates `h(~x)^?k` with a fresh name, the end of a chain through
`d_exp_0`, and is now proved by a plan of 23 nodes, 8 of whose 15 leaves the patterns close
(`Tamalean/Test/Redundancy/NormalDeduction.lean`). On the 44 lemmas of the CSF'12 examples,
run one by one through `certify` with fuel up to 60, 42 searches stopped at
`chainDepthBound`, one at `rawChaseBound` and one was stuck, and no lemma was proved or
refuted. Now none stops at `chainDepthBound`, and six end with an attack that the kernel
checks: both lemmas of JKL-TS1-2004, of UM under eCK and of its variant without KCI, which
Tamarin 1.10.0 falsifies too. The other 38 are no proofs yet: 19 searches are stuck at a
leaf the solved check does not accept, where a `KU` fact with an exponent that is not
normalized (`exp($g, mult(mult(~?22, mult(mult(~?17, ~?19), inv(~?22))), inv(~?17)))`) is
none of its step's instance's; 12 at a leaf that equates a hash with a nested product of
fresh names, `h(…) = mult(mult(~?8, ~?20), inv(mult(~?27, ~?48)))`, which no closer decided
then (the degrees of a group close it now, §1.2, not measured on these examples since); six
stop at `protoChaseBound` on `Ltk` (the STS examples),
and one at `rawChaseBound`. Thirteen of them ended at a leaf with an irreducibility
condition on a term that is no normal form (`exp(exp(exp($g, ~?20), ~?8), inv(~?20))`,
whose base an earlier split defined as an exponentiation), and many more of their open
leaves sorted a tower over `'g'` fresh or public, until the search evaluated such a term by
the variants of its symbol (`defVariants`, `sortVariants`, §1.2): of the 330 open leaves
the 44 reports list, 101 were of the first kind and 50 of the second, and now 4 are, in the
NAXOS examples, where the exponent of the irreducible pattern is `one` by the group's law
and not as written.

Not done: xor, which needs its own tests and its own closure of the known terms; Tamarin's
other conditions on these rules (N7; the chain that starts at a variable the attacker
already knows; the conditions on products and inverses on the `KU` side); and
recording that the conclusion of a construction node and the `KD` premise of `d_exp_0` are
irreducible, which the criterion justifies. The search's bounds are as they were.

Union elements are Tamarin's condition on the `KU` of a multiset union
(`RedundancyUnion.lean`). It is no numbered normal-form condition of the paper;
it is what the solver does. A `KU` action of a union is never solved by a rule
instance in trace mode (`openGoals`, `Goals.hs`; the construction rule `c_union`
"is never applied in trace mode", `IntruderRules.hs`). Instead `insertAction`
(`Reduction.hs`) adds, for a `KU` action of `m₁ ++ … ++ mₙ` at a node, the `KU`
action of every argument `mₖ` of the flattened union at an earlier node, and
again when a substitution changes the term (`substGoals`). Nothing else is asked:
`illegalCoerce` (`solveChain`) rules out a `coerce` of a pair, an inverse or a
product and has no clause for a union, and no contradiction check mentions one.
`tamarin-prover` 1.10.0 confirms the reading on a model that sends
`~a ++ ~b ++ 'c'` (`Tamalean/Test/Spthy/spthy/union_elements.spthy`): it verifies
that `KU(a)`, and `KU('c')`, come before `KU(a ++ b ++ 'c')`, finds no trace in
which the union is known before `a`, and finds a trace in which the union is
known and no union of two of its elements is. So the criterion is *elements
first* (`ElementsFirst`): every step that logs `KU` of a union comes after steps
that log the `KU` of each of its elements, where the elements of a normal form
`u(b, e)` are its flattened arguments (`unionElements`, `AC.bag`), none of them
a union. It does not forbid the `coerce` of a union whose elements are known;
Tamarin has no such condition, and with it a known union of three sent elements
would need a known union of two, which Tamarin's trace above does not have.
The criterion sits on top of pairing and the merges, with fresh names on top of it
(below). Deconstruction before construction is not among the criteria: its requirements
read the union's deconstruction `d_union`, whose premise is a union, at which the
normalizer is not argument-wise (below). The construction rule at the union reads the `KU` of two terms whose
elements are the union's, each logged before with its own elements before it, so
only a `coerce` of a union can log it before its elements
(`elementsFirst_of_coerce`). The redundancy elimination (`unionEliminate`)
replaces each `coerce` of a union `u(b, e)` by a derivation that makes the
elements known first (`unionDeriveKU`): the union deconstruction takes `b` out,
`b` is derived the same way, then `e`, and then the union is coerced; a pair met
on the way is projected, derived from its components and rebuilt, as pairing's
elimination does, so the result still coerces no pair. The derivation concludes
what the `coerce` concluded from facts it had and logs only `KU` actions, so the
trace stays valid with the same labels. It can derive a fact the trace derives
elsewhere, so the eliminations of the two merges run again after it; a merge
drops a step only when an earlier step concluded what it derives, and that step
logged it, so the merges keep the criterion (`elementsFirst_mergeEliminate`).
The frontend decides the package's requirements once per model, in the kernel
(`UnionElements.Requirements`: what eager splitting of pairs asks, the union
symbol a binary constructor with its union deconstruction, `coerce`, and the
carrier's law for the union, `GTheory.UnionCarrier`, proved once for the multiset
theory and kept by a layer of destructor equations and by a layer of ground
equations, `Tamalean/Core/Theory/UnionNormalForm.lean`), and declares it for
every model over multiset union, with or without ground equations. The package
has no forbidden pattern. Its evidence for the checker is eager splitting of a
union (below), whose certificate is the criterion itself.

Fresh names are Tamarin's forbidden-`KD` condition (`hasForbiddenKD` in
`Theory/Constraint/Solver/Contradictions.hs`, a condition of the implementation that
is not among the paper's N1–N7; `RedundancyFresh.lean`): no step concludes `KD(t)` for
a term `t` without a fresh name, since the attacker can build such a message from
public names. (Tamarin also exempts a term with a private function symbol; Tamalean
has none.) Its redundancy elimination replaces a `coerce` of such a `KD(t)` by the
construction of `t` (`pub` for its constants, `ku_f` for its applications), and
removes every other step that reads or concludes such a `KD`: the reception of such
a message, an equality check on one, and every destruction with such a `KD`
premise, whose conclusion has no fresh name either. It rests on every reachable
term being destructor-free and well-formed (§7.1), so that it can be built, and on
normalization inventing no fresh name in a destructor-free term. A structural
normalizer has both laws, and so has a layer of ground equations
(`verify(sign(m, k), m, pk(k)) = true`) over the model's destructor equations: a
ground equation's head normalizes to itself or to its right-hand side, a public
constant or a nullary constructor (`GTheory.ConstructionLaws`,
`RTheory.withGround_constructionLaws`, `Tamalean/Core/Normalized/Constructible.lean`).
The frontend proves these laws for the model's carrier, decides the rest of the
requirements once per model in the kernel (`FreshNames.okB`: variable origination,
with every variable of a conclusion in a subterm of the conclusion that a premise
has below symbols at which the normalizer is argument-wise only; `pub` and every
construction rule; and rules whose `KD` conclusion each of their `KD` premises keeps
below such symbols), and declares the package for exactly the models that pass: those without an equational
builtin, with or without ground equations, and those over multiset union (below). The subterms are Tamarin's own
well-formedness condition on reducible function symbols in a rule's premises
(`multRestrictedReport'` replaces every premise subterm with a reducible head by a
variable, and that subterm by the same variable wherever a conclusion repeats it
whole, and asks that the variables of the conclusions stay bound): a conclusion that
repeats such a subterm whole takes its value from the premise's term, which is
reachable, so constructible (`GTermPattern.coveredBy_constructible`), and
`[In(verify(s, m, p))] --> [Out(verify(s, m, p))]` passes. The check is needed: the
rule `[In(verify(s, m, p))] --> [Out(m)]` receives `true` with `m` the stuck
destructor application `fst('c')`, which no construction rule builds. A valid trace
then coerces `fst('c')` and sends it, and no trace that meets the criterion logs
`K(fst('c'))` (`Tamalean/Test/Redundancy/GroundCriteria.lean`), so the criterion would drop
a trace that no elimination replaces. With the package, a model that sends
`sign('m', 'k')` no longer has the trace that receives and coerces it, on which `certify`
found an attack on `KU(sign('m', 'k')) @ i ⇒ ∃ j. KU('m') @ j & j < i`; Tamarin proves the
lemma. `certify` still stops at the case where `ku_verify` logs the `KU`: the checker has
no table of the variants of a ground equation's head (`verify(x, y, z)` normalizes to itself
or to `true`), so it cannot refute `verify(?0, ?1, ?2) = sign('m', 'k')`. Under
Diffie-Hellman or xor a theory-deconstruction rule (`d_exp`, `d_xor`) can conclude a message
with a fresh name from a `KD` without one, so the elimination cannot remove the steps that
read such a `KD`: under Diffie-Hellman the criterion is part of deconstruction before
construction instead, whose first pass keeps the `KU` (below), and xor's version is still to
come. Over multiset union nothing cancels, and the check descends through the union as Tamarin's
abstraction does (multiset union is irreducible for Tamarin): normalizing a union keeps the
elements of its parts' normal forms, not the parts, so what holds of every element of a union's
normal form and is closed under unions holds of each part's normal form
(`GTheory.UnionGate`, `GTheory.keptAt`, `GTermPattern.argwiseSubterms_transfer`). So
`[In(x ++ y)] --> [Out(x)]` passes, and the union deconstruction `d_union` passes the closure
of the rules that read `KD`. The carrier's construction laws hold because the normal form of a
union is the comb of its elements (`GTheory.ConstructionLaws.of_union`, with a ground layer
`RTheory.withGround_constructionLaws_union`). The package sits on top of union elements: its
elimination puts in constructions only, removes steps that log nothing and keeps every `coerce` of
a term with a fresh name, so the elements of a union stay known before it
(`elementsFirst_freshEliminate`), and the merges run again after it (`unionFreshStep`). A trace
that takes a public element out of a received union now builds it with `pub`
(`Tamalean/Test/Redundancy/UnionElements.lean`). All ten registries of the repository's eight models over
multiset union gain fresh names (a census of the frontend's registries; no other registry's criteria
change), and so do the test's models that forward a part of a received union, with and without a
ground equation. The registry of the test's model with `[In(verify(s, m, p))] --> [Out(m)]` keeps
union elements without fresh names. Its forbidden pattern `kdFresh` is a context that places `KD(t)`
in a state, or records it as the conclusion of a step (as a step of a chain of
deconstruction steps is recorded, §3.2), for a `t` no instance of which has a fresh
name: a ground `t` without one, or a `t` that, after the context's definitions, has
no fresh name and no variable but public-sorted ones (`KD(h($A))`; `KD(?x)` with
`?x = h('c')` among the equations). This is Tamarin's test
(`neverContainsFreshPriv`: no variable of sort message or fresh), which it applies
after its substitution. `KD` of a term with a fresh-sorted or an unsorted variable
is not forbidden: the first stands for a fresh name, and the second may stand for a
term with one.

The merges are Tamarin's normal-form conditions N5↑ and N5↓ (`Tamalean/Test/Redundancy/Merges.lean`): no step
derives a `KU` fact, or a `KD` fact, that an earlier step concluded, where a step
derives a fact when it is its only conclusion and the step logs only `KU` actions,
as every attacker rule that concludes knowledge does (`coerce`, `pub`, `gen_fresh`
and the construction rules derive the `KU` they log, `irecv` and the deconstruction
rules the `KD` they conclude). On a model's traces that is exactly Tamarin's
statement, no two steps conclude one `KU` fact, nor one `KD` fact
(`kuMerged_iff`, `kdMerged_iff`). `KU` and `KD` facts are persistent, so the redundancy
elimination drops every such repeated derivation: its conclusion is already in the
state, and it logs only `KU` actions. Facts are compared as normal forms, equal
exactly when they are equal modulo the equations, so no normalizer is involved and
the merges hold for every model, Diffie-Hellman, xor, multiset union and ground
equations included. They come after pairing and fresh names, whose eliminations
insert steps; theirs only removes steps, so it keeps the criteria before it. The
frontend also registers the checker's evidence for them for every model
(`Builtin.evidence`, `Builtin.mergeEvidence`), after deciding in the kernel that the
registry's rules derive the knowledge they log or conclude (`MergeFacts`): on a
non-redundant trace two steps logging one `KU`, or concluding one `KD`, are one
step.

Deconstruction before construction is Tamarin's normal-form condition N6
(`Tamalean/Test/Redundancy/DeconstructionFirst.lean`): no step concludes `KD(t)` after a step concluding
`KU(t)`, and a step concluding `KU(t)` after a step concluding `KD(t)` is a `coerce`
unless `t` is a pair. It comes after the merges, which it needs. Its redundancy
elimination has two passes. The first drops every step that concludes `KD(t)` for a
`KU(t)` concluded before it, and every equality check on such a `KD`; a destruction
that reads such a dropped `KD(u)` is *rebased*: `KU(u)` came first, by a construction
(a `coerce` would have needed an earlier `KD(u)`, which is kept), whose arguments are
known, and the pass walks down the destruction's equation along the path to its
right-hand side to the first argument the attacker has by deconstruction, and fires
Tamarin's deconstruction rule of that level (the one `kdRulesOf` generates there, or a
rule that covers it), with the same conclusion. For an equation whose right-hand side
sits directly below its carrier's root (every builtin's) the walk stops at once: the
conclusion is known. The second pass turns a construction of a `KU(t)` after a
`KD(t)` into `coerce t`. Both keep the conclusions and labels of the steps they keep,
in order, and the steps they drop log nothing, so they keep the earlier criteria (the
new `coerce`s are of terms that are not pairs) and every label of the trace. The
rebasing rests on one law of the normalizer: no construction concludes an application
of another symbol at which normalization is argument-wise (`GTheory.KeepsArgwiseRoots`).
A structural normalizer has it, and a layer of ground equations keeps it
(`RTheory.withGround_keepsArgwiseRoots`: `verify(…)` normalizes to itself or to
`true`). The frontend proves the law for the model's carrier, decides the rest of the
requirements once per model in the kernel (`DeconstructionFirst.okB`: fresh names from
`fr` alone, the merges' requirements, `coerce`, only the attacker's `coerce`, `pub`,
`gen_fresh` and construction rules concluding `KU`, rules concluding `KD` that log
nothing, and every rule reading `KD` the equality check, `coerce`, or a destruction
whose walk down its equation is closed under the registry's rules, `walkClosed`, and
goes through argument-wise symbols only, `walkArgwise`), and declares the package for
exactly the models that pass: those without an equational builtin, with or without
ground equations. A theory-deconstruction
rule (`d_exp`, `d_xor`) has a `KD` premise that does not carry its conclusion: a model
with normal deduction has the package with another first pass (below), and xor's version
is still to come. So is multiset union's: `d_union` reads `KD(N)` of a union `N` and concludes
`KD` of a part `x` with `(x ++ y)↓ = N`, which need not be an argument of the construction
that built `N` first (`N = a ++ b ++ c` built from `a ++ b` and `c`, `x = a ++ c`), so the walk
cannot descend. A later `coerce` of such a part needs its `KU`, which only a construction from
the part's elements gives (union elements has them known); the inserted constructions then
make the order of `KD` after `KU` a property of the new run, as in the first pass with normal
deduction, which is about `d_exp` and not `d_union`. Tamarin's chain condition N6′
(`hasForbiddenChain`) is still to come too, as a condition of its own, which needs chain goals in the search (the checker has them,
§3.2: on the model of its test, the ordering on a chain's step and the cycle closer
close the branch that the condition closes, and the search takes those moves once the
step is there). For a model
without an equational builtin, the four packages are Tamarin's attacker-general
normal-form conditions N2, forbidden-`KD`, N5 and N6 (N1 holds by construction:
traces consist of normal forms). Unlike the other three, deconstruction before
construction tells no two lemmas apart: its elimination (the structural one; with
normal deduction it keeps the labels apart from `KU` actions) keeps the label of every
step it keeps, `KU` actions included, in order, and drops only steps that log
nothing, so a guarded formula has the same truth value on a trace and on its
elimination (Tamarin's Lemma 19; stated in Lean only for formulas without `KU`,
below). A lemma holds over the traces the four packages keep exactly when it holds
over those the first three keep; the package changes how lemmas are proved, not
which ones hold.

Under Diffie-Hellman with normal deduction the package is the last of the model's
criteria, after the commutative criterion (`Builtin.deductionOrderCriteria`,
`RedundancyDeductionOrder.lean`), with the same criterion and the same evidence for the
checker (`Builtin.deductionOrderEvidence`). Its first pass is no removal: after
`ku_exp('g', ~a)`, an echo and its reception, `d_exp_0('g'^~a, ~b)` reads a `KD` that the
pass drops, and normal deduction admits no other step that concludes `KD('g'^(~a*~b))`,
since `'g'` is no exponentiation. The pass builds the counterpart step by step, as normal
deduction's elimination does, keeping every fact that is no `KD` and each `KD` as `KD` or
as `KU` (`AnswersKU`): a `KD` whose `KU` came first is dropped, with the `coerce`s and
equality checks that read it; a destruction that read it moves down the walk
(`rebaseOnto`); a deconstruction at a symbol of the group that read it is answered by the
group's block (`OrderClosure`, `Theories/DHGroup/DeductionOrder.lean`): `q^w` was built by
`ku_exp(q, w)`, so the merged exponent `(w*x)↓` is built from its atoms and
`ku_exp(q, (w*x)↓)` concludes `KU(q^((w*x)↓))`. The pass comes after pairing, so an atom
that is a pair the run knows only as `KD` (a rule may send `inv(<~n, ~m>)`) is rebuilt from
its components, projecting only those the run does not know (`kuFromKD`), never coerced.
Its result meets every earlier criterion, the merges because what would be derived twice
is left out, and has the labels of the trace apart from `KU` actions. The requirements are
normal deduction's, the commutative criterion's and that the carrier's commutative symbols
are the group's, which the kernel decides once per model. The ordering then closes the
case of a chain from a message the attacker sent, at the chain's end
(`Tamalean/Test/Redundancy/DeductionOrder.lean`).

With fresh names the same first pass is Tamarin's forbidden-`KD` condition too, and the two are
one criterion (`DeductionOrder.freshStep`, `Builtin.deductionOrderFreshCriteria`), with the
pattern `kdFresh` and the evidence's flag `freshNames`. Fresh names' own elimination removes every
step that reads `KD` of a term without a fresh name, which needs each such step to conclude a
subterm of what it reads; `d_exp_0('g'^~x, inv(~x))` reads a `KD` with a fresh name and concludes
`KD('g')`. Here the run keeps the `KU` instead:

- where a step would conclude `KD(t)` of a `t` without a fresh name that the run does not know,
  its answer is the construction of `KU(t)` from public names (`constructKU`), so that
  deconstruction becomes `pub('g')`;
- a later step that reads `KD(t)` is answered as any step whose `KD` premise the run has only as
  `KU`, and normal deduction's requirement on the rules that read `KD` (`readerOkB`) makes every
  such step one the pass answers;
- the derivation of `KU` from `KD` builds a component without a fresh name instead of projecting
  it, and the group's block takes the flag: `d_inv_0` of a `KD` the run has concludes a term with
  a fresh name, since the run has `KD` of no other.

The constructions meet normal deduction, since every application of a symbol of the group in a
normal form is a normal application (`DHCarrier.normalApp_of_normal`,
`Theories/DHGroup/FreshNames.lean`: of the two factors of a normal product at most one has a
denominator, since the comb of a normal form has the inverse of its denominator as one element).
They run, since every term of a reachable state is destructor-free and well-formed (§7.1). The
requirements (`DeductionOrder.FreshRequirements`) are:

- fresh names' check of the rules without the part on the rules that read `KD`
  (`FreshNames.constructOkB`: variable origination, every variable of a conclusion in a subterm
  that a premise has below argument-wise symbols only, which the symbols of the group are not,
  `pub` and the construction rules), which the kernel decides once per model;
- the carrier's construction laws, proved once for the frontend's carriers over Diffie-Hellman
  (`constructionLaws_withDestructors`, `constructionLaws_withGround`);
- the group's law above.

A model that fails the check keeps the criteria without fresh names
(`Builtin.deductionOrderCriteria`), and with `set_option tamalean.criteriaInfo true` the frontend
names its rules that fail. The check is needed: an instance of `[In(x^e)] --> [Out(x)]` at
`x = 'h'^fst('c')`, `e = inv(fst('c'))` receives `'h'` and sends a term with a stuck destructor,
which no construction builds. Tamarin's well-formedness check reports that rule too, since it
replaces the premise term `x^e`, whose head is reducible, by a variable. It reports products
outside exponents as well, and the check rejects a variable that a premise has below a product
alone (`[In(x*y), In(x)] --> [Out(y)]`). As Tamarin, which replaces a reducible premise term by
the same variable wherever a conclusion repeats it whole, the check accepts
`[!Pk(A, 'g'^e)] --> [Out('g'^e)]`: the conclusion takes the value of `'g'^e` from the premise's
term. Of the repository's 31 models with deconstruction before construction under
Diffie-Hellman (36 registries), 29 have fresh names (34 registries). The signed Diffie-Hellman
example is among them on both its registries, and so is the test's model with that rule. The
other two have one of the two rejected rules above (`Divides` of
`Tamalean/Test/Theories/DHFactorInvariant.lean`, and the test's `[In(x^e)] --> [Out(x)]`).
No other model's criteria change: the check now also accepts two rules of
`Shapes` in that test file, whose model fails it on its other rules. Tamarin applies the
condition under xor too; its version is still to come
(`Tamalean/Test/Redundancy/DeductionFresh.lean`, where the kernel evaluates the elimination on
traces).

What it changes in a search. Of the 97 files whose `certify` statistics are compared (209 plans,
83 attacks and witnesses, the Diffie-Hellman example and every test over Diffie-Hellman among
them), no plan, attack or witness changes: none of their searches reaches a context with a `KD`
of a term without a fresh name. The kernel's time grows by 1.0 s in all (+0.9 %), from the check
of the rules and the carrier's laws, about 0.05 s to 0.2 s for each model over Diffie-Hellman. A
lemma on `KU` that the criteria without fresh names do not prove now holds over a model's
non-redundant traces, as in Tamarin: under a model over Diffie-Hellman that sends `h('c')`,
`KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i`, which the trace that receives `h('c')` and
coerces it violates, and which `certify` proves with the `coerce` case closed by `kdFresh`.

A model
may add its own (`RedundancyCriteria.extend` with a `RedundancyStep`, whose
author proves only trace-level facts: the elimination keeps the trace valid,
establishes the criterion, keeps the earlier ones, and keeps the labels that are
not `KU` actions). `TraceSurgery.lean` has the generic lemmas those proofs are
made of: runs of rewritten traces (monotonicity, removal, insertion,
replacement), the labels an elimination keeps, fresh-name uniqueness (which reads
only those labels), and what removals and local rewritings keep of step-local and
pairwise criteria. `Tamalean/Test/Redundancy/NoIEquality.lean` is a complete criterion built from them, and
`Tamalean/Test/Semantics/GuardedInvariance.lean` shows, for each side
condition of the bridge, a formula without it that tells apart two traces with
the same labels once `KU` actions and silent steps are dropped. The soundness of
a lemma over every trace never depends on the criteria; they only affect proof
search. The bridge from every trace to the non-redundant ones is proved for all
criteria (`RedundancyCriteria.holds_iff`, and `RedundancyCriteria.sat_iff` for
witnesses), from Tamarin's Lemma 19: a
bridgeable formula has the same value on any two traces with the same labels once
`KU` actions and silent steps are dropped (`TraceFormula.evalT_congr_kuFreeLabels`,
`GuardedInvariance.lean`), and an elimination keeps those labels. No atom of the
property logic compares a time point with the length of a trace or names its last
position, so no atom besides `KU` actions has to be excluded. The negation of a
bridgeable formula is bridgeable, so the bridge also turns a counterexample on any
trace into one on a non-redundant trace (`RedundancyCriteria.eliminate_counterexample`).

A criterion may also contribute *forbidden patterns* (`RedundancyStep.patterns`,
`ForbiddenPattern`): decidable properties of a refutation context that no
non-redundant trace realizes, each with its proof. The checker over non-redundant
traces closes a leaf whose context has one (`checkCloserR`), and
`RedundancyPatterns.lean` builds them for criteria on single steps, on facts in a
state and on ordered pairs of steps, and for a step or a fact whose shape is read
after the context's definitions (`ofStepResolved`, `ofFactResolved`: the shape is
given the substitution of the definitions, and the test of the context's
public-sorted metavariables, and its author proves it sound for every substitution
that keeps the value of every pattern; a fact is read where the context places it
in a state and where it records it as a conclusion of a step, and its author's
statement is that no step concludes it), and for a term whose `KU` a step logs
(`ofLoggedResolved`: read after the definitions and off the terms the context's
equations equate it with, with the test of the terms the context sorts; an attacker's
step records no conclusion, and its action stands next to its node). The checker
also keeps, for criteria, the
*evidence* of the reductions that are sound only on their non-redundant traces
(`ReductionEvidence R`, a class indexed by the criteria, in `RedundancyChecker.lean`:
the criteria themselves know no checker), as data, with its certificate apart
(`ReductionEvidenceSound R`). Every criteria have evidence that enables
nothing (`ReductionEvidence.none`), and the frontend registers the built-in criteria's
for every model (`Builtin.evidence` for the models that split, `Builtin.mergeEvidence`
for the others, each with its certificate, `Builtin.evidence_sound`,
`Builtin.mergeEvidence_sound`). There are four such reductions, and the checker over
every trace rejects them: eager splitting (`Reduction.kuImplicit`), Tamarin's
`insertAction`, which adds to a logged `KU(f(a₁, …, aₙ))` the logged `KU aₖ` at earlier
slots, for a head `f` the evidence names, sound by the certificate's `TransparentSplit`,
and which adds to a logged `KU` of a union the logged `KU` of each part of the pattern, under
nested unions, that denotes an element under every valuation, for a union symbol the
evidence names, sound by the certificate's `UnionSplit` (a message variable without a sort
is no such part: it may stand for a union, whose own `KU` need not be logged);
the merges (`Reduction.kuUnique`, `Reduction.kdUnique`), Tamarin's constraint rules N5↑
and N5↓, which add the equality of two slots that log one `KU` or record one conclusion
`KD`, sound by the certificate's `KUUnique` and `KDUnique`; and the ordering of
deconstruction before construction (`Reduction.kdBeforeKu`), Tamarin's constraint rule
N6 (`exploitUniqueMsgOrder`), which orders a recorded conclusion `KD(t)`, or `KD(t)` in a
state, before a logged `KU(t)`, and makes that step a `coerce` when `t` is an
application of a symbol the normalizer keeps argument-wise and not of a transparent
head, sound by the certificate's `KDBeforeKU`; from a `KD(t)` in a state it puts
`KD(t)` in the state at the `KU`'s slot only for such a `t`, as the premise of that
`coerce`: Tamarin solves a `KU` by `coerce` by adding the `coerce` node, whose `KD`
premise becomes a goal, and has no fact in a state that no step takes. Each of the
four takes the `KU` and the `KD` it is about under the reduction's own pattern, as
the context records them, and otherwise under patterns that are the reduction's after the context's
definitions (`ctxDefs`, `resolveN`): a context keeps its equations and does not
substitute them, so it can log `KU(?x)` with `?x = <a, b>` among them, which is
split as the pair, or log `KU(?x)` and `KU(h(?y))` with `?x = h(?y)`, which are
merged. That is sound because a realization of the context satisfies its
definitions (`resolveN_sound`), and the definitions are computed only when the
recorded patterns do not match, so a plan that needs none of it is checked as
before. So the search over non-redundant traces (`checkPlanR`) accepts every plan
the one over every trace (`checkPlan`) accepts, and more: plans that split eagerly,
merge or order, and leaves closed by a pattern. The checker and the search take the data they read from the
criteria, the patterns' checks, the heads the evidence names and the merges and the
ordering it enables
(`CriteriaData`, read off by `RedundancyCriteria.checkerData`), and not the criteria,
which describe traces; the checker's soundness takes the criteria. The proof search uses
the evidence (it merges and splits eagerly, below), and `certify` closes a leaf by a
pattern (below).

`certify` and the tactics that work by hand enter every goal over non-redundant
traces, with the hypothesis `hnonredundant : R.NonRedundant dt` in scope of the
step tactics and of the leaves `check_open_partial` leaves to the user; their
proofs go through `checkLeafPlan_sound` (a plan), `checkReductionR_step` (a step)
and, for a lemma over every trace, the bridge, whatever the plan uses. Which traces a goal is refuted over follows from the
tactic and is never read off a plan. `certify` searches over those traces. Before any
other move it merges two slots that log one `KU` (a younger one into the oldest), as
Tamarin's simplifier does (`enforceNodeUniqueness`), and solves the younger logging
by the older one's; a step's `KU` premises are logged when its node is added, as Tamarin
inserts the `KU` action of a `KU` premise at once (the constraint rule DG2_{2,u},
`exploitPrem`), and it logs a reachable `KU(t)` of a term the context logs that no node's
premise has logged; it orders a logged `KU(t)`, for an application `t` of a symbol
that is no transparent head, after every `KD(t)` the context has in a state or as a
recorded conclusion at another slot, so that its step is a `coerce`, as Tamarin's
simplifier orders them (`exploitUniqueMsgOrder`), also at a slot whose step is
known: a step there that is no `coerce` closes the branch; where a step concludes
the `KD(t)` it orders the two for every `t`, a message variable too, and first logs
the `KU(t)` that the context has in a state, or adds the step that sent `t` where
the context has `In(t)`, as Tamarin has those `KU` actions from the start
(`orderLogMoves`); and it splits
a logged `KU` of a pair (and a reachable one, once logged) into its components'
`KU`, as Tamarin's `insertAction` does, and never solves the
pair's own `KU` as a goal; a `KU` of a public name is no goal either, as in Tamarin.
In all of this it compares terms after the context's definitions, read once per
node (`eagerMoves`), as Tamarin compares them after its substitution
(`substSystem`): two loggings recorded under two patterns that the equations make
one message are merged, and a logged `KU(?x)` that they make a pair's is split.
It splits a logged `KU` of a union (and a reachable one, once logged) into the `KU` of the
parts that denote elements, and never solves the union's own `KU` as a goal, as Tamarin does not;
a part is an element once the context gives it a sort, which the step that binds it does, so the
split of one union is taken again when a part becomes an element, and the elements it logs a
second time are merged with their first logging.  It reads a union after the context's
definitions too: a logged `KU(?x)` that the equations make a union's is split as one, and a
union with a variable that they make a union or a sorted variable is split under what it
resolves to.  These splits cost no fuel and end: a split
adds the `KU` of proper parts of the term it splits, and is taken only when one of them has no
`KU` logged before, so a union is split at most once per part of its pattern
(`Tamalean/Test/Redundancy/UnionElements.lean` proves the element-before-union lemmas with it).
Over them `certify` also closes a leaf that a forbidden pattern of the criteria
matches, and solves a logged `KU(t)` whose deconstruction a pattern forbids by the
rules that log it, as Tamarin solves such a goal by its construction rules alone
(the forbidden `KD` kills its `coerce` case): so it proves
`KU(h('c')) @ i ⇒ ∃ j. KU('c') @ j & j < i` over the non-redundant traces of a model
that sends `h('c')`, as Tamarin does (`Tamalean/Test/Redundancy/FreshNames.lean`). A
reachable `KU(h('c'))`, the premise of the step that sends it, is solved by its sources
instead, and the derived sources, which are sound over every trace, keep the case that the
attacker received it, which no pattern closes: `certify` fails on
`K(h('c')) @ i ⇒ ∃ j. KU('c') @ j` there, and proves it with a source certified under the
criteria that has the construction alone (§1.3,
`Tamalean/Test/Sources/SourcesUnderCriteria.lean`). The search of the step
tactics (`chase`, `refute`) closes leaves by the search's closer only; `certify_leaf`
closes the rest. `certify` merges two recorded conclusions `KD` of one term too, but
the search's reductions record the conclusions of protocol steps only, so this merge
never fires in a search today (a hand-written plan can use it), and neither do the
ordering of a concluded `KD` of a variable and the loggings for it: they are taken
on a context that has a step of a chain, which only a plan written by hand builds
(§3.2).
What these tests still do not read, so that an open leaf can have it:
- terms are compared as patterns after substitution, not modulo the equations: two
  loggings of terms that are equal only modulo Diffie-Hellman or xor are not merged
  (Tamarin compares normal forms modulo AC);
- for a `KD` in a state, the ordering is proposed for an application of a symbol
  that is no transparent head; such a `KD` and a logged `KU` of one fresh name, of
  one variable or of one pair are not ordered by the search (the reduction accepts
  them). For a `KD` that a step concludes it is proposed for every term;
- which logged `KU(t)` the search solves by the rules that log it is still decided
  on the term as recorded (`kdForbidden`), so a `KU(h($A))` is solved through its
  sources, whose `KD` cases the pattern then closes;
- a reachable `KU(?x)` that the equations make a pair's is logged and split at
  once, and the search still rewrites the fact along the equation afterwards, a
  step that adds nothing;
- Tamarin's chain condition N6′ as a condition of its own, the versions of fresh
  names modulo Diffie-Hellman and xor, and of the ordering modulo xor (above).

`certify_all_traces` runs the same search with the data of no criteria, where it
neither splits eagerly, merges nor orders and closes no leaf by a pattern, and
its plan is checked over every trace (`checkLeafPlan_sound_all`). `set_option
tamalean.certifyStats true`, off by default,
has `certify`, `certify_all_traces` and `certify_leaf` log the size of the plans
they check, their eager splits and merges, and the traces they are checked over,
for measurements only (the proof is the same).

## 9. Trace reasoning not currently automated

The active checker does not provide general automation for:

- trace induction;
- arbitrary temporal arithmetic (the search judges a leaf closed by a cycle
  among the orderings and equalities of time points that its context records,
  §4; a leaf closed in Lean's context gets `omega`, which decides the linear
  arithmetic of its time points, §4.1);
- general guarded universal uniqueness conditions;
- joint reasoning where one observed action supplies facts needed while chasing
  another observation;
- action-at-a-known-time obligations such as `Honest(X)@i`, beyond what the
  recognized contradiction shapes (§4) and the origin of an action at a step
  that has a rule give (§6): the search takes that origin only where it has no
  other move.

Some supporting results exist for linear/fresh collisions and hidden-parameter
renaming, but they are not a general trace constraint solver.

## 10. MinimalPSK property status

In `Tamalean.Examples.Minimal`:

- `minimal.spthy`'s `executable` is proved by bare `certify`, which builds the
  17-step happy path from a leaf of its search and has the kernel check it
  (`SpthyLemmas.lean`, and on the model read from the file,
  `Tamalean/Test/Spthy/MinimalSpthy.lean`); the same run written out by hand
  (`ExampleTraces.lean`) is what the tests of the witness check run on;
- the constant-role `running_implies_fresh` reachability property is proved;
- register/fresh collision and several structural formula examples are checked;
- every trace lemma of `minimal.spthy` that holds — the full `nonce_secrecy`
  (with the `Reveal ∧ Honest` escape), both noninjective agreement lemmas,
  injective agreement, and the full running/fresh-or-reveal statement — is
  stated against the full attacker (§3) and
  proved by `certify` over the registered derived sources
  (`CertifiedProofs.lean`, collected in `SpthyLemmas.lean`), and so is every
  all-traces lemma of the model read from the file itself
  (`Tamalean/Test/Spthy/MinimalSpthy.lean`), by bare `certify` over the sources the
  frontend derives from its registry. The running/fresh-or-reveal statement is
  about MinimalPSK's own `Fresh` action, which its initiator logs (as in
  `minimal.spthy`), not the built-in `Fresh` that the attacker's `fr` rule logs
  (§3.1);
- the weaker first target
  `Secret(A,B,s) -> not (Ex #j. K(s)@#j) | (Ex X #r. Reveal(X)@#r)`
  (`nonceSecrecyWoHonestyProperty`) is proved by `certify` too;
- three lemmas on the attacker's knowledge of the messages' payloads
  (`first_message_payload`, `first_payload_pair`, `reply_payload_pair`) mention
  `KU`, which neither the bridge of §3 from the full attacker nor the bridge of
  §8 to non-redundant traces takes: they are stated against the registry's
  attacker and proved over every trace, as stated, by `certify_all_traces`;
- MinimalPSK has no hand-written sources and no stored plans: no proof in
  `CertifiedProofs.lean` has a `using` clause, so that file is the regression of
  the derived sources. The plan-taking tactics (`check`, `check_open`,
  `check_open_partial`, the step tactics) are tested on plans of a few nodes
  (`Tamalean/Test/Checker/CheckVsCheckOpen.lean`).

Every `minimal.spthy` lemma that holds is now covered. The small plans of the
tactic tests name fresh metavariables by index, which depends on the checker's
deterministic freshening.

## 11. Rough difficulty of lifting matcher limitations

There are three materially different targets:

1. **More complete free-term unification as a standalone algorithm** — moderate.
   Implement two-sided metavariable bindings, namespaces/freshening, occurs
   checking, substitution composition, and soundness. Existing substitution and
   valuation lemmas reduce the proof burden.
2. **Using structured refinements on open checker queries** — moderate to high.
   In addition to unification, this requires conditional source cases and
   propagating query equations through contexts, reductions, plan checking, and
   soundness. This is the correct next design if Tamarin-style preprocessing is
   the goal.
3. **Unification modulo rewrite/AC/DH-style theories** — high. This requires
   finite variants or theory-specific unification and completeness arguments;
   the certified normalizers (§7) decide equality modulo the theory, but the
   matcher is free-term and is not close to providing it accidentally.

For the completed first secrecy theorem, the broad `KU(?x)` refinement inspects
the honest freshness evidence exposed by the plan. The structured first-message
refinement is selected later, once the plan has exposed that structured query.
Conditional producer equations preserve non-projectable raw-source branches but
do not make structured refinements selectable for an open query.

Producer premises, rule identity, side conditions, and producer ordering
(`ltIdx`) now form a completed vertical slice. First-class conditional
refinement selection with query-side substitution is larger because the
substitution must be threaded through the context and its soundness proof.
Equational or variant unification is a separate, substantially larger research
stage.

## 12. Status of older design documents

The other root Markdown files are partly historical records. In particular:

- `timepoint-constraints-design.md` describes increments of the deleted
  certificate path, as its own status line says; its principle, the constraint
  store as the hypothesis context and `omega` as the solver, is what the leaf
  tactics of §4.1 do;
- guarded negation and quantifiers are representable, but the structural
  checker reduces them only in the shapes of §4 (`instantiate`,
  `openExistsFormula`, `openExistsMsg`, the closers).

Use this file and executable definitions/tests in `Tamalean.Engine`, `Tamalean.Core` and the
example libraries for current status.

Some prose in older design documents is aspirational about general
`simp_all`/`omega`/`grind` closure. The leaf tactics (§4.1) close a leaf with
`omega` and `grind` where the leaf is a Lean goal, `certify`'s leaves among them
where its search hints them there; the verified Boolean checker has the
narrower behavior documented in Sections 3 and 4, and the search judges a leaf
closed by it.
