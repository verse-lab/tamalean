# Current limitations

This document records the known limitations of the active stack, `Tamalean.Engine` and
`Tamalean.Core` (with `Tamalean.Theories` and the example libraries), as of 2026-10-31.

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

## 1. Sources and matching

### 1.1 The use of a source is directional projection matching

A graph source applies where its goal matches the goal it is asked about: an action source matches
its goal's action against the logged action (`GraphSource.useAtAction?`, `matchActionPat goal
query []`), a premise source its goal node's instance against the node's
(`GraphSource.useAtPremise?`, `matchTermPatList`).

This supports:

- renaming the goal's metavariables, such as `KU(?0)` matching `KU(?17)`;
- instantiating a metavariable of the goal with structure, such as `KU(?0)` matching
  `KU(senc(?4,?5))`;
- repeated metavariables of the goal when the corresponding query subpatterns are
  syntactically identical.

It does not support a structured goal facing an open query metavariable. For
example, this fails:

```text
goal:  KU(senc(?m, ?k))
query: KU(?x)
```

This is a safe incompleteness: the source does not apply, and the reduction takes the cases of
the next source, or of the rules.

A nonlinear goal such as `pair(?x,?x)` does not match
`pair(?a,?b)` by adding the query equation `?a = ?b`; it requires the two query
subpatterns to be syntactically identical.

Lifting this limitation is not just adding the reverse matcher case. The match
would impose a new equation:

```text
?x = senc(?m, ?k)
```

A source's certificate covers its goal where the goal occurs (`GraphSource.ExtendsOn`). Cases
for encrypted terms do not cover arbitrary values of `?x`, so using them for `KU(?x)` without
recording the equation would be unsound.

A complete lift therefore needs one of the following:

1. use a structured source only after existing context constraints prove
   that the query has the required shape; or
2. let the use of a source return the query-meta equations, and add them to each of its cases.

The second design is closest to Tamarin preprocessing. It requires a syntactic
unifier with separate goal/query namespaces, an occurs check, equation
constraints, a valuation soundness bridge, and checker support for applying the
resulting substitution or retaining the equations.

### 1.2 Matching is syntactic; comparison is modulo the theory

Matching operates in the free term algebra: the projection matcher and
the use of a source. There is no matching modulo associativity/commutativity,
Diffie-Hellman, XOR, multisets, or user rewrite equations, and no unification
modulo them beyond the two things below: the unification of a new node with its
goal, which is the part of unification that is valid for every carrier, and the
first steps for Diffie-Hellman and xor. No finite-variant preprocessing is
implemented.

**Unification of a new node with its goal: what every carrier allows, and no
more.** A reduction that adds a node for a goal (`solveAction`, `solvePremise`,
`chainStep`)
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
  takes at once (§6). Where it is not taken, a fact recorded earlier under that
  metavariable keeps its spelling; the search restates no fact along the
  equation: it solves the premises of nodes at their positions (§6);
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
  has one case where Tamarin's may have several;
- the split of two atoms of an equation in a group the carrier records into
  equal or apart (`splitGroupAtoms`, `Engine/Proof/Checker/GroupAtoms.lean`):
  two leaves of its sides below the group's symbols (`SymbolGroup.atomsP`),
  after the context's definitions. One case has the equations of their
  arguments where both are applications of one symbol the carrier normalizes
  argument-wise, and their own equation otherwise; the other has their
  negated equation. Sound by excluded middle, for every carrier. The search
  splits two hashes or two pairs with as many arguments, a name and a sorted
  metavariable of its sort, or two sorted metavariables of one sort, one pair
  at a time and once per path (`Memo.atomSplit`), and only where it accepts
  no other move for a leaf that is not yet a trace (`completionMoves`): of
  `h(?0) = h(?3)·~a·~b⁻¹` it splits `h(?0)`, `h(?3)` (`?0 = ?3`, or apart),
  then `~a`, `~b`. Tamarin's unification modulo AC matches the factors or
  the summands of the two sides with one another; here a case that is no
  unifier stays until a leaf closes it.

What this is, and is not:

- the kernel checks that the cases of a split **cover** every solution (the
  law of the carrier's table, `SymbolVariants.Cover`, proved for `exp` under
  Tamarin's Diffie-Hellman theory and kept by the layer of the model's
  equations, destructor and ground ones). The carrier records a second law of a
  table, that a case that does not keep the application rewrites it
  (`SymbolVariants.Rewrites`, proved for `exp` and kept by the same layer, and for
  the table of each ground equation's head, `destrTop_ruleVariants_rewrites`),
  which `Cover` does not give:
  a case that keeps every application covers them whatever the other cases
  say. It never checks that a case is a unifier: a case that is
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
  so `?x·?x = ~a·~a` stays open unless every variable in it is a fresh name
  (`splitAtoms`); `?x·?x = ~a`, which has no solution, is closed by the
  divisibility test (below). The carrier records which of its groups are
  torsion-free, where `z^g = d^g` has the one solution `z = d`
  (`GTheory.torsionFree`, `SymbolGroup.TorsionFree`: Diffie-Hellman's
  exponents, by their coefficients, kept by the layer of the model's
  equations for a group whose operation and unit have no rule of theirs; a
  carrier with other further equations records none); no move reads that
  record yet. The search never solves for a variable with a sort (`~x`,
  `$A`), nor one the definitions identify with such a variable: a fresh name
  is no product. An equation whose only variables of coefficient `±1` are
  sorted stays as it is; where it has no solution (`~z = ~x·~y`, `~z = ~x⁻¹`),
  the degrees of the group close it (below), and the coefficients of the
  exponents refute it in Lean's context too (§4.1). Nothing is proved about
  progress: a leaf with an equation between exponents is not solved, and no
  trace is built from it. The exists-trace lemma `exec` of `dh.spthy` needs
  no such leaf: `certify 52` builds its trace from the first leaf of its
  search that gives one (§6);
- **a sort condition on a group term is named**: `isFresh(?x·?y)`, or a sum
  sorted fresh with a variable among its summands, which no closer decides,
  moves onto a new metavariable `?k` (`nameTerm`), with the equation of the
  term with `?k`, which `solveFor` then solves for an unsorted variable
  (`isFresh(?k)`, `?y = ?k·?x⁻¹`). The naming is the first of the search's
  fallback tiers (`Search.nameTermMove?`, `goalTiers`): it comes where the
  chases and the equation splits have no move, and before the splits and the
  evaluations by variants, the moves that complete a trace, the raw attacker
  moves and the chases past the bounds. A heuristic that ranks across tiers
  is offered it with the moves of the other tiers (`goalMovesAcross`), and
  Tamarin's ranking (`Heuristic.tamarinSmart`) ranks it with the moves that
  have no goal in Tamarin, whose unification answers a sort condition on a
  product, not as a split;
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
    solves by matching the summands of the two sides with one another, is
    split on two of its atoms at a time (`splitGroupAtoms`, above): the two
    pairs (`?x = ~a` and `?y = ~b`, or apart), then the two names. Where an
    atom is apart from every other, the atom conflict (below) closes the
    equation if it is counted differently on the two sides: the case where
    the pairs are apart closes at once, since `<~a, ~b>` is counted once on
    the left only, whatever `~c` and `~d` are. An equation whose sides share
    a summand is not cancelled otherwise. Two open leaves of the search
    on the pair-gap model (§6), out of fuel at the default bound, have the
    split as their next move; on their shape the search ends at solutions in
    which two names of two steps are one, every other case closed
    (`Tamalean/Test/Checker/GroupAtoms.lean`). A third leaf there, `zero`
    equated with a sum of fresh names, one public name and pairs, closes: the
    public name is apart from every other summand, by its sort or its head,
    and counted once (`Tamalean/Test/Search/DeadEnds.lean`);
  - a fresh name equated with a sum of names that the context does not know
    distinct, `~z = ~x ⊕ ~y`: the equation defines the sorted `~z`, which the
    search does not solve for. The search judges the leaf closed by the
    degrees of the sum (two summands, a name one, modulo 2; below), and the
    multiplicities of the summands refute it in Lean's context too (§4.1), as
    they do a sum of two distinct names equated with `zero`, and a sum of two
    names equated with a hash;
  - a solution substituted into a sum is written in its normal form (§6):
    `<~s, ?y> ⊕ (~c ⊕ <~s, ?y> ⊕ <~a, ~b>)` becomes `~c ⊕ <~a, ~b>`. That
    closes no leaf by itself. Sixteen open leaves of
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
  `one`) is closed by the reflected closer of the search's test for it
  (`irreducibleClash`, `NamedCloser.irreducible`, §4.1), sound by the laws of
  the carrier's tables: a case that does not keep the application rewrites it
  (`SymbolVariants.Rewrites`), which the covering law does not give. The test
  compares patterns as they stand after the context's definitions, and does
  not see such a leaf when only the equations of the theory show it; it reads
  a normal-form condition only on an application, since one on a
  metavariable says nothing of the application the definitions make it.
  Where an argument of the application is a metavariable that the context
  defines as an application of a symbol with a table (the base a split named,
  `?b = ('g'^~a)^~c`), the search evaluates the definition first
  (`defVariants`), and the test reads the variant's result. The test reads the
  table generically. The part of the test that compares heads and sorts is a
  closer of its own, which the oracle tries first (`irreducibleHead`): an
  irreducible application equated with an argument-wise application of another
  symbol, a name the context sorts, a name or another irreducible application
  of another symbol. It normalizes no term;
- a construction node is marked irreducible (`constructionNormal`, Tamarin's
  N1 for the instances of a construction rule) at the symbols whose normal
  applications are their own normal forms, as the criteria's evidence names
  them: under normal deduction `exp` and `inv`; and irreducible up to the
  arrangement of AC factors (`irreducibleAC`) at the symbols whose normal
  applications are their own normal forms up to that arrangement: under normal
  deduction `mult`, and `⊕` under xor. The checker accepts the reduction over a
  carrier with a table of variants or a recorded group (Diffie-Hellman's, xor's);
  its soundness does not read that gate, which keeps the carriers with neither
  without normal-form conditions (`Invariant.normalConditions`, `NormalConditions.noNormalForm`). A normal sum is a sum of
  two terms that share no summand, neither `zero`, so its summands are theirs
  (`Xor.DeductionCarrier.xflat_xor_perm`) and its normal form is its canonical
  arrangement (`Xor.DeductionCarrier.normal_xor_acCanon`). A normal product is a `mult` node whose factors are those of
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
  copies under xor, changes no degree), which the carrier records with each
  of its groups next to the group's equations, which do not give it (proved
  for the exponents and xor's sums, kept by the destructor and ground
  layers), and so does identifying atoms of one
  kind, so a group term whose degree is the same in every instance never
  equals a term of another. The search judges such a leaf closed
  (`Checker.groupConflict`, a reflected closer, sound by the degree law, §4.1): an equation
  whose sides differ in degree, or a sort condition on a group term whose
  degree is not a name's (`1`, and `0` at every head). An atom whose degree it
  knows is a sorted metavariable, a name, an application of a symbol the
  carrier normalizes argument-wise, or one the context says irreducible:
  `(~a·~b)·(~c·~d)⁻¹`, of degree `0`, is no fresh name, no hash and no
  irreducible exponentiation; `~a·~b·~c⁻¹`, of degree `0` at the hashes, is no
  hash; `~x ⊕ h(m)` and `<a, b> ⊕ ~c` are no fresh name and no pair. Lean's
  context closes such a leaf too, by the theory's lemmas on degrees
  (`tamalean_dh_degree`, `tamalean_xor_degree`; `DHCarrier.degreeLaw` and
  `XorCarrier.degreeLaw` prove the law for every carrier the frontend builds
  over the theory), which the leaf tactics give `grind` on a leaf of a plan by
  hand, with the carrier's argument-wise symbols stated (`LeafTheory.groupAttrs`,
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
  (`Tamalean/Test/Spthy/ProductAtoms.lean`). The degrees count `h(?0)` and
  `h(?3)` as atoms of one head; the search also counts atoms one by one
  (`Checker.atomConflict`, a reflected closer), sound by the coefficient law
  (`SymbolGroup.CoeffLaw`, the per-atom form of the degree law, which gives it:
  `DegreeLaw.coeffLaw`). For an atom `u` of an equation, every other term
  the sides sum is either an atom apart from `u`, which counts `u`'s normal
  form `0` times, or free: a term that may be anything (an unsorted
  metavariable, say), or an atom not known apart from `u`, which counts it
  some integer number of times. So the difference of the counts of `u` on
  the two sides is, modulo the group's modulus (2 under xor), a combination
  of the free terms' differences; where their greatest common divisor and
  the modulus do not divide it, the leaf is closed. Two atoms are apart by a
  negated equation of the context (after its definitions), the theory's clash
  test, the heads of their normal forms, or their sorts:
  `h(?0) = h(?3)·~a·~b⁻¹` with `h(?0) ≠ h(?3)` counts `h(?0)` once on the left
  and not at all on the right, whatever `~a` and `~b` are, so the cases of its
  split on atoms (`splitGroupAtoms`, above) where the hashes are apart close;
  `?x·?x = ~a` counts `~a` once and `?x` twice, and `2` does not divide `1`;
  `?x ⊕ ?x ⊕ ~a = zero` likewise, modulo 2. A term a sort condition says is a
  name is closed the same way: it counts its own normal form once, so the
  counts of its terms and the modulus must have `1` for greatest common
  divisor; `isFresh(?x·?x)`, which the definitions make of `?x·?x = ~a` where
  `~a` is a sorted metavariable, has `2`
  (`Tamalean/Test/Checker/GroupAtoms.lean`). What stays open: an equation
  whose free terms' counts have a greatest common divisor that divides every
  atom's (`h(m) = ?x·?x·?y`, which can have solutions, and for which no linear
  move over the integers is implemented); and an exponentiation that is not
  known irreducible inside a product, whose degree the search does not know;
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
`dealCap` ways (`k ^ r`), except in the search's last tier (`goalTiers`),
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

### 1.3 Source selection is first-match

`solveAction` and `solvePremise` take the cases of the first graph source that applies
(`graphActionCases?`, `graphPremiseCases?`). There is currently no:

- ambiguity or overlap diagnostic;
- specificity ordering;
- composition of multiple matching sources;
- preprocessing cache or indexing by the outer fact/function symbol.

List ordering therefore determines which valid source is used. This affects
performance and plan shape, but not soundness because every source a proof
uses is certified for the traces the proof is about: over every trace
(`CertifiedGraphSources`, the hypothesis of `checkLeafPlan_sound_all_graph`), or over the traces
the model's redundancy criteria keep (`CertifiedGraphSourcesOn R.NonRedundant`, the hypothesis of
`checkLeafPlan_sound_graph`; below).

**A certificate is over every trace, or over the traces the criteria keep.**
`GraphSource.ExtendsOn NR` is about the valid traces a predicate `NR` on traces keeps; for every
trace, `NR` keeps every trace, and for the traces a model's criteria `R` keep, `NR` is
`R.NonRedundant` (§8). A certificate over every trace gives one over the traces
any predicate keeps (`CertifiedGraphSources.extendsOnOn`). Which tactic takes which:

- `certify` and the tactics that take a plan or a step by hand work over
  non-redundant traces, and take either certificate: their proofs go through
  `checkLeafPlan_sound_graph` (a plan) or the step's soundness, which take
  the sources certified over the traces `R` keeps;
- `certify_all_traces` proves a lemma over every trace and takes the
  certificate over every trace only: its proof goes through
  `checkLeafPlan_sound_all_graph`. Sources that have a certificate under the model's
  criteria alone are refused before the search, by name.

The plan check reads the sources as data and no certificate, so with a source
that is sound under the criteria only, `checkLeafPlan` can accept a refutation of a
context that a redundant trace realizes; the hypothesis of `checkLeafPlan_sound_all_graph` is
what keeps that out (`Tamalean/Test/Sources/SourcesUnderCriteria.lean` has the
source, the context and the trace). Limits:

- the certificate is for the criteria it names. A statement over explicit
  criteria `R'` (`TraceFormula.HoldsNonRedundant registry R' φ`) takes sources
  certified over the traces `R'` keeps, and a model's sources, certified under
  the model's criteria, have no certificate for it unless `R'` keeps fewer
  traces and someone states that; the tactic then reports
  the missing certificate;
- a lemma another search may seed holds on every valid trace, or on the traces
  the search's criteria keep, seeded only into a search over those
  (`with_nonredundant`, §8).

Source selection still happens only after the directional matcher (§1.1).
Consequently, a broad goal such as `KU(?x)` is needed when the query is open; the source can
then inspect the context with its guard. A structured goal such as `KU(senc(?m,?k))` is still
not selected for `KU(?x)`.

### 1.4 Which sources the tactics read

Every premise is solved at its position in a node (`solvePremise`), and a `KU` at its logging
(`solveAction`). Every tactic reads the registry's graph sources, its source tables among them
(below), and a
`using S` clause names handwritten graph sources (`List GraphSource`), which the tactics
read in front of them. A tactic that
closes a goal also needs the certificate of the graph sources of its `using`
clause: an instance of `CertifiedGraphSources` for the list, or, for sources
that only the model's criteria make sound, of `CertifiedGraphSourcesOn
criteria.NonRedundant`, also part by part of an appended list;
`certify_all_traces` refuses the second kind and names them.

**Source tables reach the checker as graph sources.** An entry of a source table
(`SourceEntry`, `Sources/SourceCases.lean`) answers an action goal, `KU(t)`
logged at a slot; its cases are contexts with nodes, edges and chains. A table is
registered as graph sources, each entry as one (`SourceEntry.graphSources`, below), so
`solveAction` at a slot without a node takes the cases of the first entry that
applies there, the rules' elsewhere (`graphActionCases?_graphSources`), and a plan
that reads a table is proved as one that reads graph sources, with the entries'
certificates (`SourceEntry.graphSourcesExtendOn`, `…_all` over every trace); the step
tactics read it too, as `certify`'s plans do (`applyReductionCore`). There is no other way
into the checker for a table.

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
(`SourceEntry.graphExtendsOn`). The check at a
use is an entry's: the goal occurs (a node of the goal among the using context's
nodes, every other constraint in its expansion, `Constraint.foundInCtx`), the
use is below the supply, and the renaming is safe for every case; a source's own
test, its guard, only makes it decline. The plan checker's `solveAction`, at a
slot without a node, and its `solvePremise` take the cases of the first graph
source of the criteria's data that applies (`CriteriaData.graphSources`,
`checkReductionFromG`), before the rules, as Tamarin's
`solveWithSource` does; a plan that reads graph sources is proved by
`checkLeafPlan_sound_graph` (`…_all_graph` over every trace), which takes each
source's certificate (`Test/Sources/GraphSources.lean`).

The sources an invariant proves are graph sources too, with their steps as
nodes (`Test/Sources/InvariantGraphSources.lean`): the exposure analysis
(`Exposure.graphSource`). It answers `KU(t)` logged at a slot without a
node. A case of the exposure analysis names the step that logs it: a `coerce`,
whose `KD` premise stays open, or a construction whose application can
normalize to `t` (`CollapseLaw`: `exp`, `mult` and `inv` under Diffie–Hellman,
`⊕` under xor), and before it the witness the invariant finds, a node with its
premises exploited: the step of the rule that output the name at a terminal
site. Its certificate is the
invariant's proof, which finds the witness in the trace (`exposure_origin`),
with the renaming lemma
(`GraphSource.extendsOn_of_goalCoversOn`, `GraphSourceCasesSound.lean`).

For their criteria `dh.spthy` and LAK06 register table entries
(refined by `types` on `dh.spthy`, whose entry of `KU(sign(?0, ?1))` is
Tamarin's refined source of a signature); over every trace neither registers
a source.
A model over multiset union whose carrier collapses no constructor to a name
registers the exposure analysis (`emitExposureSources`,
`FreshSafeOnConstructors`), which both tactics read: it has no construction at
a collapsing symbol.
Every tactic hands the graph sources to the search and to the plan checker:
`certify`, `certify_leaf`, the step tactics, the plans by hand (`check`,
`check_open`, `refute_enter`), the search for a trace and the panel read those
for the criteria, `certify_all_traces` those over every trace. The search reads them as
the plan checker does: its cases are the plan checker's reduction's
(`Search.prunedCasesR` reads `checkReductionFromG`), it solves a logged `KU`
that a graph source applies to by `solveAction` (`originMove?`,
`sourceApplies`), and the plan it returns is converted
with the same cases (`Search.leafPlanOf`). Not there yet:

- the completeness statements are about data whose graph sources are the
  entries of a table of the scope, as the frontend registers a model's
  tables, other action sources, each of whose cases keeps the invariant with
  the goal behind it and records a step at the goal's slot
  (`ModelScope.graphSources`, `GraphScope`, `GraphSource.KeepsInvariant`), or
  premise sources, each of whose cases keeps the invariant with the goal's side
  conditions and actions behind it and has a step at a slot of its own
  (`GraphSource.PremiseKeepsInvariant`, `GraphSource.InScope`), each case of
  either bringing its normal-form conditions at heads where the carrier keeps a
  normal application under renaming (`GraphSource.HeadsKept`), and,
  for the statement about a `.spthy` lemma, certified over the traces the
  criteria keep (`LemmaScope.sourcesCertified`): the contexts the checker reaches follow the
  plan checker (`Reached`, `checkReductionFromG`), whose cases are there a
  graph source's at a slot without a node, a premise source's at a premise, or
  the checker's (`checkReductionFromG_cases`), so each conjunct's arm for a case
  of an action source, the transport of a premise source's case into the using
  context (`PremiseImported.invariant`), and each move lemma cover the cases any
  such source adds. Of
  the invariant sources, the exposure analysis is proved to keep the
  invariant: each of its cases, with
  its goal behind it, is built of parts that fit, none of which writes a
  normal-form condition
  (`Exposure.graphSource_keepsInvariant`, `GraphSource.KeepsInvariant.ofParts`),
  where its table is the analysis's and the rule of each terminal site logs an
  action or reads no `KD` (`Exposure.witnessesFollowedB`, decided per model).
  The test admits LAK06's table entry
  with its table, and the exposure analysis the frontend registers for
  `multiset_secrecy.spthy`, each with its certificate. A table with entries
  refined by lemmas (its sources for the criteria's traces) is in the scope
  where each entry passes the test (`SourceEntry.inScopeB`, on the entry's
  start, its seeds in front of its goal, no seed an atom) and the seeds hold on
  the criteria's traces (`SeedsCertified`, which the table's certificate gives:
  `SeedsCertified.ofChecked`), as NSLPK3's table refined by `types` is
  (`Test/Sources/RefinedEntryNonRedundant.lean`); a model over Diffie–Hellman,
  xor or multiset union is in it only modulo its carrier's gaps (`CarrierGaps`),
  as WireGuard is; an entry is computed and checked with data that has no graph source
  (`TableScope.checked`);
- an entry may start from its goal with proved lemmas in front, its seeds,
  whose instances its plan may take and which its cases leave out
  (`SourceEntry.seeds`); its certificate cites each lemma's theorem
  (`SourceEntry.CheckedOn.seedsHold`). `source_table with [thm]`, placed after
  the theorems, computes every entry of the model's table so and registers the
  table as the model's sources, followed by the frontend's premise table where
  it made one (`source_table … goals [q] with [thm]`, the entries of the goals
  asked for only); it takes the theorems themselves and reads off their
  statements whether each holds over every trace or over the traces the
  criteria keep. A lemma stated under restrictions
  (`ModuloTheory.HoldsUnder`, `HoldsNonRedundantUnder`) and an exists-trace
  lemma refine no table: no lemma ready to be seeded is made of them. A second
  line for one model needs a name of its own (`source_table T with [...]`). The
  unfolding refines a partial deconstruction
  with the seeds' instances, as Tamarin's refined sources do (§2); such an
  entry is outside the scope. A case of a refined entry keeps no formula but
  the atoms that are not negated, with the atoms of each existential its leaf
  has not opened, as Tamarin removes the formulas from its refined sources
  (`removeFormulas`; `SourceEntry.unseed`);
- the entries of protocol-fact premises (Tamarin's `protoGoals`) are a table of
  their own, which the frontend registers beside every source table it makes,
  whatever the model's carrier: with the model's criteria, and over every trace
  where it makes that source table too (a model over multiset union gets
  neither, its graph source being the exposure analysis):
  `source_table T for registry premises`
  computes one entry per premise of a rule that is a protocol fact
  (`Search.unfoldPremiseEntry`), whose goal is the rule's node and whose plan
  solves the premise and then the producers' premises with one producer, as a
  `KU` entry does; it reaches the checker as premise sources
  (`SourceEntry.graphSourcesWithPremises`, certified by
  `SourceEntry.graphSourcesWithPremisesExtendOn`;
  `Test/Sources/PremiseEntries.lean`: NSLPK3's entries have Tamarin's sources of
  protocol facts, case for case; `Test/Sources/RefinedEntryNonRedundant.lean`:
  `nonce_secrecy` solves one premise where the refined table alone leaves it
  eleven). The completeness statements admit such an entry as a premise
  source where the kernel decides it is in the scope (`SourceEntry.premiseScopeB`,
  `PremiseTableScope`): its goal is the node of a protocol rule, every case has a
  step at a slot of its own, and the plan checker returns the entry's leaves with
  the goal's side conditions and actions behind them from the goal with them
  behind it, so each case, renamed into a using context that has the goal's node,
  keeps the invariant there (`PremiseTableScope.premiseKeepsInvariant`,
  `GraphScope.ofTables`). An entry whose plan substitutes into a metavariable of
  the goal's node fails the test, and stays outside. The statement about a
  `.spthy` lemma is about the data `certify` builds with the model's table and
  its table of premise goals (`builtinData`): MinimalPSK's
  (`Test/Search/Completeness.lean`), NSLPK3's
  (`Test/Sources/PremiseEntries.lean`, `Test/Sources/RefinedEntryNonRedundant.lean`)
  and the induction examples' (`Test/Tactics/TraceInduction.lean`), each premise
  table in the scope by the kernel's verdict, and WireGuard's and `dh.spthy`'s
  corollaries, modulo their carriers' gaps (`Examples/WireGuard/Completeness.lean`,
  `Examples/DH/Completeness.lean`);
- a use of a premise goal matches the instance of the goal's node against that of
  the node at the premise's slot, so a source is for one rule's premise; Tamarin
  matches the premise's fact, for every rule with such a premise, and rewrites the
  premise's position on the case's edges. So the table of premise goals has an
  entry per premise of a rule where Tamarin has a source per fact (NSLPK3: 10
  entries for 5 facts), each unified with the rule's premise when it is
  computed, where Tamarin unifies at a use;
- a case keeps its equations as constraints, where Tamarin applies the case's
  substitution (as for table entries, §2).

## 2. Default source analysis

`rawSources F` (`Sources/TraceFacts.lean`, which hand proofs read) is a proved conservative
over-approximation: it retains every
registered rule with a conclusion that does not clash with `F` under the
registry's theory (`GTheory.clashFact`). It is exhaustive but deliberately
imprecise.

`rawSources` itself does not perform:

- full syntactic unifiability filtering;
- recursive KU/KD saturation;
- source-chain simplification;
- removal of impossible sources using sorts, freshness, or side conditions.

Any narrower result must carry a coverage proof.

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
entry, and with it the reflected closer of each contradictory leaf (§4.1). Not
there yet:

- the frontend registers every structural model's table with its criteria as
  its graph sources (`emitSourceTables`: `DefaultGraphSourcesUnderCriteria`,
  with its certificate, `SourceEntry.graphSources`), and its table over every
  trace (`DefaultGraphSources`), both computed by the same unfolding (below).
  `certify` and `certify_all_traces` run their search with no heartbeat limit,
  on a thread of its own (its fuel bounds it); the kernel's checks keep their
  limits, and the kernel's evaluations (`kernelWhnf`) and a table's unfolding
  are not charged to the elaborator's heartbeats either. Every table keeps
  every entry, certified; the kernel decides of each whether it is in the
  completeness statements' scope (`SourceEntry.scopeB`), and one that is not is
  marked in its documentation (`T.entry<k>`): a certified source the search
  uses all the same. A completeness statement about a model whose table has
  such an entry takes the table of its entries in the scope
  (`ModelScope.graphSources`, `TableScope.of_scopeB`), with the carrier's
  certificate modulo its gaps (`CarrierGaps`) where the carrier is outside the
  scope too, until the scope admits the entry. WireGuard's carrier is outside
  the scope, and all 14 entries of its table are in it, `exp`'s and `verify`'s
  among them (`Examples/WireGuard/Completeness.lean`). Every tactic reads the tables, and the search
  solves a `KU` goal an entry applies to by `solveAction` (`originMove?`);
- the unfolding solves a premise with one producer through at most 4 edges
  (`tamalean.sourceTableDepth`) from the sending step, or in a refined table
  from a step that solves an action of a sources lemma (as Tamarin saturates its
  refined sources), and not one whose producer is a rule already on the path
  from that step (a loop breaker, as in Tamarin); the bounded
  search that drops a branch has fuel 0 (`tamalean.sourceTableFuel`, or the
  command's `fuel` clause);
- every contradictory leaf the search judges closed has a reflected closer, so an
  entry's certificate has no obligation in Lean's context for one
  (`SourceEntry.CheckedOn`): its leaves in Lean's context are its cases;
- over a theory that is no destructor layer over free constructors
  (Diffie–Hellman, xor, multiset union), whose own deconstruction rules
  multiply the chains up to the search's bound on their steps, a table only
  where normal deduction is among the criteria, which ends the chains
  (Diffie–Hellman and xor, with or without ground equations): the frontend
  registers it, the table over every goal with the criteria; none over every
  trace, where no criterion ends the chains, and none over multiset union,
  whose criteria are union elements without normal deduction (the exposure
  analysis is its source). A destructor layer with ground equations (`builtins:
  signing`) has its whole table: its ground equations bring no deconstruction
  rule, and the command reads this off the model's own theory: every symbol that is
  no destructor and has an argument is argument-wise or the head of a ground
  equation (`GTheory.structuralOrGroundLayerB`). Sizes: `dh.spthy`, 6
  entries and 24 cases, about 5 s of kernel; LAK06, 2 entries and 6 cases,
  0.5 s. Over Diffie–Hellman with ground equations (`dh.spthy`), the model
  reads its whole table refined by its sources lemma `types`
  (`source_table with [types]`, `Dh.registry_refinedTable`, with `types`
  proved by `certify by_induction`);
  the entries have Tamarin's refined cases (three for a signature, `c_sign`,
  `Alice_recvAndSend`, `Bob_recvAndSend`; two for `pk`; one for `verify`;
  three for `format`; two for a fresh name, `Corrupt_Ltk` and `fresh`; nine
  for `exp`, where Tamarin has 166, its variants unfolded:
  `Test/Sources/RefinedEntry.lean`). The raw table is not enough there: each
  of its entries has a partial deconstruction (Alice's echoed `Y`, read out of
  her signed output), which a use follows into another of Alice's signatures
  without end (`ni_agreement_init` gets no verdict in five minutes with the
  raw table alone), as Tamarin needs `types [sources]` for this model. The
  model file names the lemma: the reader drops the attribute `[sources]`, so
  nothing registers the refined table from the `.spthy` file yet. A refined
  case keeps open the premises of the steps the refinement adds (Bob's
  `Setup_Bob` in two cases of `exp`), which Tamarin solves. A chain that ends at
  `'g'^(~x * ?y)` where the goal sorts a fresh name is closed at fuel 0
  (`variantSortClash` with `tableMayFresh`: no variant of the exponentiation
  makes it a name), so no entry needs more fuel. Reading a table can make a
  failing search dearer: on LAK06's `noninjectiveagreementREADER`, which
  `certify` does not falsify, the search with the entry of `KU(h(?0))`
  runs out of fuel after about three minutes, with 1,024 other open leaves,
  since no leaf it stops at for want of a move gives an attack
  (`Test/Search/DeadEndsXor.lean` pins the report with the fresh name's entry
  alone). Where a leaf gives one, the
  search stops there, as Tamarin stops at its first solved constraint system:
  on `dh_received_key.spthy` `certify` finds the attack with the table in
  about the time it takes to read the model (2 s of user time for the whole
  file, `Test/Spthy/DHReceivedKey.lean`; 85 s when the search explored every
  branch before it built a trace).
  A partial deconstruction
  stays a case of an entry unless a lemma it is refined by closes it; the
  unfolding splits a seed's instance only where a chain waits at a message
  variable. A composed theory (Diffie–Hellman with signing, …) is to get its
  sources generically, from generated tables, not from certificates per
  combination;
- a model's own table has entries for `KU` goals only, of a constructor
  application or of a fresh name, and none for a destructor. The entries of
  protocol-fact premises are a table of their own (`source_table … premises`,
  §1.4), which the frontend registers for a model outside the completeness
  scope by its carrier only. Inside an entry of either kind a premise
  with one producer is solved through a bounded number of edges; a premise with
  several producers stays open, where Tamarin splits every premise that is no
  loop breaker (in the WireGuard model the only such premises are its two loop
  states, which are Tamarin's loop breakers);
- **goals in normal form**: an entry of a symbol with a table of variants
  (Diffie–Hellman's `exp`, the head of a ground equation) has the goal
  `KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))` (`Search.tableGoals`), as
  Tamarin's goal is a term in normal form: without it the entry covers every
  message (`exp(t, one) = t`), and the entry of `verify(?0, …)` every message
  `true()` too. A use needs the condition in the using context, which the
  variant split before a `KU` is chased adds (`Search.kuSplit?`, which makes
  the split of a term with one case too where such an entry exists, and the
  split at a ground equation's head, whose table the search otherwise splits
  on equations only).
  Where a use's pattern for `?1` is a product, the renaming of a case's
  condition is safe all the same: a metavariable under the goal's own
  condition has a normal-form value, by the carrier's subterm law
  (`GTheory.subtermNormal`, `SourceEntry.normalMetas`). An entry declines
  where a substitution dropped the condition (the substitute of a definition
  must have normal-form instances by its shape to keep it), and the search
  then solves the `KU` by the rules. A goal with the condition is in the
  completeness statements' scope where its condition is one as the checker
  writes it, on an application whose arguments have normal-form instances under
  normal values, over a carrier with a table of variants or a group
  (`SourceEntry.scopeB`, `TableScope.normalConditions`): the cases of such an
  entry keep the invariant, its conditions included (`normalConditions_keeps`).
  A signing model's own table has the
  entry for `verify`, which applies after the variant split
  (`Tamalean/Test/Search/GroundTables.lean`);
- **no entries for the symbols of a recorded group** (`mult`, `inv`, xor's `⊕`)
  **or for union symbols** (`Search.groupSymbols`): no use could establish
  their normal-form condition, and Tamarin has no sources for its implicit
  symbols either. A `KU` of a product is split into the `KU` of its atoms
  (the product split), where the context tells which atoms survive, and solved
  by the rules otherwise;
- a case keeps its equations as constraints, where Tamarin applies the case's
  substitution;
- an entry applies where its goal's constraints occur in the context as they
  are, renamed; the goal of a fresh name, `isFresh` of the query, is found as the
  sort condition the `fr` node of the step that takes `Fr` of it brings
  (`Constraint.foundIn`);
- the renaming must be safe for every case at the use
  (`Constraint.renameSafe`), which is tested at each use, not once per entry.

**Open: retiring the analyses.** The models over an equational builtin get
their sources from analyses checked over every rule (`ExposureCover`,
`InvariantCover`, §3). For `certify`, the plan is to retire them model by model, once the model's lemmas
prove with its table of checked plans computed modulo the theory instead.
Under their criteria LAK06 reads the table the frontend computes, and `dh.spthy`
its whole table refined by `types`. Over every trace, which
no proof of either model needs, neither registers a source. The keyed origin,
the source of a signature `dh.spthy` registered over every trace, is retired:
its entry in the table refined by `types` is Tamarin's refined source of a
signature; so is the possibility analysis of Diffie–Hellman keys, which gave
an honest key no source case: with the table refined by `types`, `certify`
proves `forward_secrecy` without it. The exposure analysis remains the
source of the models over multiset union, and the invariant of the hand proof
of LAK06's `noninjectiveagreementTAG` (`Examples/Xor/Secrecy.lean`).
What each model still needs, besides goals in normal form (above):

- [ ] **Diffie–Hellman**: the signed example (`Examples/DH`, read from its
  `.spthy` file; `Test/Reuse/LemmasDH.lean`), and the
  `.spthy` tests `Test/Spthy/DHExponent.lean`, `DHExponentProduct.lean`,
  `DHReceivedKey.lean`: entries for the other goals, under normal deduction (the
  frontend registers the table over every goal, and the model file refines
  the whole table by `types`), the refined table registered from the `.spthy`
  file's `[sources]`, and the table read before the generic `KU` source;
  `types` is proved by `certify by_induction` over the traces the criteria
  keep, with the raw table and the premise table, and that is its statement
  (`Types.types`, restated by hand there, Tamarin's reading of a lemma
  about `KU`), over the model itself (`Types.lean`, a plan of 58 nodes); the
  proof seeds the model's refined table;
- [ ] **xor, LAK06** (`Examples/Xor`: the `ExposureLaw` table, `Secrecy.lean`,
  `Lemmas.lean`; `Test/Reuse/LemmasXor.lean`, `Test/Attacker/XorGap.lean`,
  `Test/Search/DeadEndsXor.lean`): for its criteria the frontend registers
  LAK06's table (normal deduction is among its criteria), the entries of
  `KU(h(?0))` and of `KU` of a fresh name, which has three cases and no partial
  deconstruction, since LAK06 outputs no sum at the root; over every trace it
  has no source. The exposure analysis
  stays as the invariant of the hand proof of `noninjectiveagreementTAG`
  (`secrecy_invariant`), which `certify by_induction` does not prove yet: it
  stops at a leaf whose contradiction is an occurs check through the xor
  group. A model that
  outputs a sum (the pair-gap test) gets cases where a `d_xor` step leaves its
  key open and a projection follows (§3.2): a split of the step on the variants
  of the sum would end them;
- [ ] **multiset union**: every model under `builtins: multiset`, whose
  frontend registers the exposure analysis's source (`emitExposureSources`):
  `multiset_secrecy.spthy`, `multiset_forward.spthy`, `union_elements.spthy`,
  `union_gap.spthy`, read by `Test/Sources/MultisetSources.lean`,
  `Test/Attacker/UnionGap.lean`, `Test/Attacker/UnionGapBefore.lean`,
  `Test/FullAttacker/Multiset.lean`, `Test/Redundancy/UnionElements.lean` and
  `Test/Tactics/GrindLeavesMultiset.lean`: the chain step through `d_union` to one
  element of a known bag is there over the non-redundant traces (§3.2); the
  completeness statements do not admit the models yet (`BuiltinIncluded.unions`).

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
- **The chain step at a union takes one element out.**
  Tamarin's solver extends a deconstruction chain from the `KD` of a union by
  one element at a time (`solveChain`, `mkDUnionRule args`,
  `Goals.hs`:306-318); Tamalean's `d_mun` concludes every sub-multiset, as the
  rule does modulo AC. The criteria of a model over multiset union state
  Tamarin's step as *one element out* (§8): on the non-redundant traces `d_mun`
  concludes an element of the union it reads. The checker over those traces
  and the search read it: their chain step at `d_mun` has one case per part of
  the union (§3.2), each a step that reads the union and concludes the part,
  where over every trace it has one case for every split. A message variable
  among the parts, which may be a union, has two cases: the variable is the
  element, or an element of it is (Tamarin counts it an element). `certify`
  finds Tamarin's attack on `secret_s` of `union_gap.spthy` so
  (`Tamalean/Test/Attacker/UnionGap.lean`).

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
proves for its carriers, with ground equations among the model's equations through
`GTheory.swapLaw_addGround`.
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
`⊕` and `0`, so for the layer of a model's equations over it, with ground equations or
without); xor cancels, and the walk takes
the deconstruction steps of `KUOrigin.of_normalConstruction` before the covering
rule. The LAK06 case study and three other models over xor (one with
`builtins: xor, signing`) meet the requirements, and LAK06's
`noninjectiveagreementTAG` holds against the full attacker
(`Tamalean/Test/FullAttacker/Xor.lean`).
Over Diffie-Hellman a canonical group expression is determined by the
coefficients of its atoms, the normalized image of a product has the sums of the
factors' coefficients, and the exponent layer follows by the tower rule
(`Tamalean.Theories.DHGroup.Swap.swap_theory`, for every normalizer that is the
group's at its symbols, so for the layer of a model's equations over it, with ground
equations or without); the group cancels,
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
over Diffie-Hellman, with ground equations or without. Most of the check
holds of every registry built the standard way, the default attacker's rules and then
protocol rules (`okB_of_default`), so the kernel decides only what reads the model's
protocol rules and destructor equations. The declaration costs, in instructions retired
by `lean` on the model's file, 0.5–1.1·10⁹ on `dh.spthy`'s (+2 to 3 %, measured when the
frontend declared it for a second registry too, the model without its ground equation;
0.05 s of kernel time), and nothing that three runs tell from their own spread on MinimalPSK's and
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
  attacker (`with`), and, over the traces the criteria keep, lemmas proved over
  them only (`with_nonredundant`, §8). A lemma proved against the full attacker is
  one of the first kind (`ReusableLemma.ofFullAttacker`, by the inclusion). A lemma
  proved against the full attacker under restrictions is reused on a lemma against
  the full attacker whose restrictions contain its own
  (`ReusableLemma.ofFullAttackerUnder`, §5): it is added to them, and the bridge then
  applies to it as to every restriction.
- **Proofs by hand** against the registry's attacker (an induction over its traces,
  as LAK06's `noninjectiveagreementTAG`) end with the bridge, applied to the model's
  requirements and to the formula's side condition, by `decide`
  (`ModuloTheory.holds_withDestructorConstructions_of_holds`).
- **Cost.** A proof through the bridge has one application of it and the side
  condition's evaluation more; the plan and its check are the ones of the lemma
  against the registry's attacker. Measured with nothing else running on the machine,
  three runs each, before and after the statements moved: on MinimalPSK's
  `CertifiedProofs.lean` the kernel takes 3.9–4.2 s before and 3.8–4.0 s after, the
  search 1.5–1.7 s and 1.5–1.6 s, and `lean` retires 152.0–153.6·10⁹ instructions
  before and 152.7–154.1·10⁹ after; on `dh.spthy`'s security lemmas, whose plans were then
  checked over the model without its ground equation, the kernel takes 5.8–6.1 s and
  5.9–6.2 s, the search 4.7–4.9 s and 4.8–4.9 s, with 279.1–280.3·10⁹ and
  280.5–281.1·10⁹ instructions.

Several soundness ingredients also exist, including rule-outs for public terms,
attacker-generated fresh values, and constructor applications producing a fresh
secret. The recursive `Covered` abstraction exists separately.

The structural refutation checker's attacker-deduction chase has these pieces:

- the branches of `solvePremise` and `solveAction` expose the rule identity, the
  substituted side conditions, the actions and the premises of the step they add;
  the `Fr` premises of a node are the fresh names it takes (`Node.freshTaken`), so
  freshness collisions are expressible;
- the conclusion of the step that supplies a premise is unified with the premise
  (§1.2): its parameters that face a part of the premise are bound to it, the
  others are renamed above the context's metavariables, and the equations the
  unification keeps are exposed;
- the edge that a branch of `solvePremise` adds orders the supplying step before
  the consumer.

More fundamentally, raw KD deduction has cyclic symbolic shape: `KD(t)` may be
produced from `KD(pair(t,x))`, which may itself come from a still larger carrier.
No fixed finite plan tree uniformly unfolds all such traces. What bounds the
chase in a proof is a source: the model's table of checked plans (§2), and, for a
model over an equational builtin, graph sources from analyses checked over every
rule (`ExposureCover`, `InvariantCover`): a model over multiset union gets the
exposure analysis's from the frontend.

**The sources of a model over multiset union.** The frontend registers the
exposure analysis as the graph source of every model under `builtins: multiset`
whose carrier collapses no constructor to a name (`FreshSafeOnConstructors`),
with its certificate (`emitExposureSources`; for a model with ground equations,
over the layer of all its equations: the carrier's laws are stated for the
builtin with any layer of equations, ground ones included); elsewhere
the model has no source.
It answers one query: the `KU` of a fresh name that a protocol rule drew has one
case per output through which the name can reach the attacker, and none when
there is no such output.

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
- The heads it reads as argument-wise are the carrier's, and the head of a
  ground equation (`verify`) whose every position the analysis keeps closed
  (`Exposure.groundArgwise`): the carrier is not argument-wise there, but the
  normal form of such an application exposes no name whether the equation
  applies or not (`Exposure.argwiseExposure_groundArgwise`). So a model with
  ground equations gets the table it would get if `verify` were a constructor
  (`GroundUnion`, `MultisetSources.lean`).
- The table of the analysis is computed by the compiled code when the model
  is read, emitted as data, and re-checked by the kernel
  (`<registry>_exposureTable_valid`).
- So `certify` proves the secrecy of a name that no output exposes: a key
  that only encrypts, a name sent only under a hash
  (`key_secret`, `hashed_secret`, `MultisetSources.lean`).
- Its case for a name is a `coerce` whose `KD` premise is open, with the
  step that output the name before it; the search solves the premise by a
  chain from a received output, through the deconstructions. So it asks for
  the key of an encryption: `certify` proves the secrecy of `~s` sent only
  as `senc(~s ++ 'a', k)` under a secret key, which Tamarin verifies
  (`secret_s`, `MultisetSources.lean`).

- The chain from a received output takes one element out of a union at each
  step through the union deconstruction (§3.2), so a name that only a union
  deconstruction brings out is reached: `certify` finds the attack on
  `secret_s` of `union_gap.spthy`, which Tamarin falsifies
  (`Tamalean/Test/Attacker/UnionGap.lean`).

What a multiset model's sources do not do, each of which stops `certify`:

- **No source for the `KU` or `KD` of anything else.** The `KU` of a pair or
  of a union is split, and needs none. The `KU` of another application
  (`senc(…)`, `h(…)`) and every `KD` have none, as in a model over
  Diffie-Hellman or xor, and `certify` solves them by the rules
  (`rawAttackerMoves`), until its bounds or its fuel stop it.
- **No extraction through a union.** No case of a multiset model's source
  lays out how a name comes out of an output through a union: its source is the
  exposure analysis's, and it has no table (§2). The search unfolds the chain
  from the output instead, one element at a time (above).

The analyses and source theorems that are still stated for a registry without
union deconstruction (`StandardWith thys`, whose union symbols default to
none), and what each needs at the rule:

- fresh origin is an induction over attacker knowledge
  (`knowledge_induction`, which has a case for the union deconstruction).
  Its case there needs that a subterm of the normal form of a sub-multiset,
  other than a union, is a subterm of the multiset's, which follows from the
  elements of a normal form (`GTheory.UnionCarrier.mem_bag`) and is not
  stated;
- the invariant analysis (`InvariantCover`) is checked over every rule
  already; no domain of it is about unions.

What covers a multiset model's registry besides (`StandardWith thys unions`,
`ProtocolSplit … thys unions`) is the classification of the rules that
conclude `KU` (`ku_producer_classification`) and the induction over attacker
knowledge.

The two xor models (LAK06 and the pair-gap test) take a fresh name's source for
their criteria from the table entry of `KU(?0)` (§2), whose cases receive the
outputs and unfold the chains from them along the deconstruction rules,
`d_xor_0` included; over every trace LAK06 has no source.

Action-origin reductions also use exact syntactic constraint lookup. The
rule's action is unified with the action looked up (§1.2): a case has the rule's node (identity, side conditions,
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
- `Reduction.chainStep s k t l`: the chain ends, an edge from its start to its end,
  with the equations between the parts of the two `KD` terms; or its first link goes
  into the `KD` premise of a step of one of the registry's deconstruction rules, one
  case per rule whose `KD` premise the theory does not tell apart from the chain's
  start (under Diffie-Hellman it tells a tower of exponentiations over a name or a
  constant, such as `('g'^~x)^?k`, apart from a signature, a `format`, a pair, another
  name and a tower over another one, as Tamarin's unification modulo the theory finds no
  unifier there: `towerApart`, proved from the theory's tower law): the rule's node at a
  new slot, unified with the start (`NodeBinding.lean`), its conclusion recorded next to
  it, its `KU` premises logged before it, the edge into its `KD` premise and the chain
  from its conclusion. The merge of two `KD`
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
  two models whose source tables leave attacker facts to the rules: one that sends a received message on
  under a key, whose decryption of the wrapped message closes as in Tamarin (the
  ordering of the chain's step before the logging of the message, then a cycle), and
  one with asymmetric decryption. It also proves a lemma over every trace by a plan with
  two chain steps, which the plan checker over every trace checks
  (`checkLeafPlan_sound_all`): `got_origin` of `chain_origin.spthy`, which mentions
  `KU`, so that the bridge to non-redundant traces does not apply;
- once a step of the context concludes a `KD`, the search has the moves of the
  criteria for it, among its eager moves: it merges the step with another that
  concludes the same `KD`, orders it before a logging of the term's `KU`, whatever
  the term is, a message variable too. On the first model, from the
  context the hand plan has after the chain's step, the search's first move is the
  plan's (`kdBeforeKu`): the receiving step's node has had the step that sent the
  message, and its `KU` logged, since it was added. The leaf closes.

The search, where an attacker fact has no source (`Search.rawAttackerMoves`,
`Search.chainMoves`, `Tamalean/Engine/Search/RefutationSearch.lean`):

- an attacker fact that no source abstracts in the context, which was a dead end
  ("no source"), is solved as Tamarin solves it: a `KU` that is no trivial goal (a message
  variable nothing constrains, a public name, an application the criteria split) by the
  rules that log it (`solveAction` on its logging, over the registry's rules: the construction
  rule of its head, or a `coerce`), a `KD` premise of a node by a chain (`solvePremise`). These
  moves come only where the search has no other, after the moves for a leaf that is not yet a
  trace: a search that succeeded before takes the moves it took, so no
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
  symbol in normal form, as a graph source (`sourceNeedsNormal`), whose use needs the condition
  the split adds. Such an entry makes the split at the head of a ground equation too, whose
  table the search otherwise splits on equations only;
  nor is one a normal-form condition marks. The
  secrecy of `Y^~x` in `dh_received_key.spthy` is false, and `certify` finds the attack, where
  it stopped at `rawChaseBound` before, its first case, a `coerce`, followed through other
  sessions' shares (`Test/Spthy/DHReceivedKey.lean`). No plan of the examples and tests
  changes. A `KU` that a source abstracts is chased as before, and no other reader
  of a head splits first: the chain step's clash test, the tests on patterns of normal
  deduction and the solved check read an unmarked application as possibly anything, as before.
  The completeness statements (§6.1) are unchanged: their scope's carrier has no table of
  variants, over which no `KU` is split (`AttackerMoves.kuSplit?_eq_none`), and the split
  supplies no data of its own (`AttackerMoves.dck_of_kuSplit?`);
- the chains of a context are goals ranked before every other chase, as in Tamarin: the
  receiving node's `Out` premise first (`solvePremise`, by an edge), then the chain's first
  link (`chainStep`). A chain whose start is a message variable after the definitions waits;
- `KU` of an application of a constructor is an ordinary goal: the solved check no longer takes
  it as settled where its arguments' `KU` are (it still does for a head the criteria split),
  so a leaf must have its construction step, or a `coerce` with a chain. On the examples and
  tests, one leaf of a failing search that was solved is not any more (the initiator's side of
  the attack on nonce secrecy without its compromise escape, `Test/Search/DeadEnds.lean`);
- the solved check: every chain has ended or was unfolded (`chainSettled`); a chain that
  starts at a message variable is, where the criteria order deconstruction before
  construction, a `KD` of a message variable at its start, read there by position
  (`orderGoals`), Tamarin's forbidden chain, which no solved system has; a `KD` premise of a
  step is explained only by an edge or a chain into it, as in Tamarin, where a `KD` premise is
  solved by a chain: that some step of the leaf concludes the `KD` does not order that step
  before the premise (`attackerGoals`);
- `certify` proves `secret` of `chain_wrapped.spthy` (9 nodes with the model's source table, 22
  by the rules alone) and of `chain_aenc.spthy` (23 and 65 nodes), finds the attacks on
  `secret_no_escape` and on `secret` of `deep.spthy` and the witness
  of `secret_reachable`, and `certify_all_traces` proves `got_origin` (5 nodes), each as Tamarin
  does (`Test/Checker/Chains.lean`). On the raw sources alone `certify` proves
  `runningImpliesFresh` of `minimal.spthy` (72 nodes) and the
  corollary of nonce secrecy without it (`Test/Reuse/Lemmas.lean`).

Backstops of the search for these moves. None of them withholds a move: past each backstop, the
search defers the move to its last tier (`Search.goalTiers`), which it consults only where no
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
  criteria (§8); for xor too, with ground equations or without (§8), whose patterns
  close `d_xor_1`, a `d_xor_0` on a term with one summand and a `d_xor_0` directly after
  another. Under Diffie-Hellman its forbidden patterns close the case of a rule Tamarin does not have
  (`d_exp_1`, `d_mult_0`, `d_mult_1`), of `d_exp_0` on a term that is no exponentiation and of
  `d_inv_0` on one that is no inverse, and of a `d_exp_0` directly after another. A chain from
  an output of such a model takes one `d_exp_0` at most before it ends: from `'g'^~x` it
  reaches `('g'^~x)^?k`, and neither `d_exp_0` nor `d_inv_0` follows; nor does a step of a
  destructor rule, or an end at a signature, a `format` or a pair, since the theory tells
  those apart from that tower (`Test/Theories/DHTowerClash.lean`). On the 44 lemmas of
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
  - a chain through `d_xor`: normal deduction under xor ends it after one `d_xor_0`
    (`kdTwice`), but the step leaves its key open, the chain's end solves for it
    (`solveFor`) as the received sum plus the target, and the search takes that sum from
    another output, one summand larger each round. Tamarin's split of the key by the
    summands it cancels, which the criterion makes sound, is not there yet. The split
    of two atoms of an equation in a group (§1.2) does not reach it: the identification
    the pair-gap model's attack needs, `<?a, ?b> = <~s, ~t>` inside the key
    `<?a, ?b> ⊕ <~s, ~t> ⊕ ~m`, is in a definition `solveFor` made of the chain's end,
    and no equation in the group is left to split. At fuel 40 the search on the
    model is out of fuel as at 26, with or without the model's source;
- `rawLeafBound` (8): open leaves below the first such move of a path. Past this budget,
  `certify`'s search explores each later case by the steps that cost no fuel only
  (`goUntil`). The search drops no case. Each later case ends in one of three ways: the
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
  and so is its clause for xor's rules under xor; the `illegalCoerce` end case is one of every
  model. Its clause for the computed rules of a chain from a union is not there. Its test of
  the root symbols a chain's end can have (`hasImpossibleChain`) is the forbidden pattern
  `impossibleChain` of the built-in criteria, the last of their patterns
  (`ChainHeads.pattern`), where the model's requirements have a table of heads with its chain
  law (`DeductionOrder.Requirements.chains`): a leaf with a chain whose end, after the
  context's definitions, is an application of an argument-wise symbol `g` that no chain from
  its start reaches (`chainMayReach`, Tamarin's `possibleRootSyms`, decided by heads and
  positions) is closed. The frontend gives the table that opens every position to a model whose
  deconstruction rules each conclude an open subterm of what they read (`chainSubtermsB`: the
  free carrier, with destructor and ground layers), sound on every trace
  (`chainLaw_of_subterms`), and the table that closes the exponent to a model over
  Diffie–Hellman whose destructions pass `DHGroup.chainReadersB`, sound on the traces that meet
  normal deduction (`DHGroup.DeductionRequirements.chainLaw`): there a chain from `KD(o)` ends
  at a term at an accessible position of `o`, or at an exponentiation of the base of one
  (`DHGroup.chainEnd_of_deconPath`). A model over xor or multiset union gets no table, and the
  closer declines there. Two differences from Tamarin's test: a chain from a term without fresh
  names, for which Tamarin's set of roots is empty, is closed by `kdFresh` instead, which reads
  the conclusion at the chain's start; and the closer reads an end whose root is a function
  symbol only, where Tamarin compares the sort of a name at the end too (a chain from `'g'^~x`
  to `KD(~x)`). So a chain from `'g'^~x` to `h(…)` is closed before its first step, and one that
  ends after one exponentiation at a fresh or a public name still leaves a leaf that equates
  `('g'^~x)^?k` with the name. The search decides it by the variants of the tower (§1.2): by the
  split that replaces the definition (`defVariants`), or the sort condition where a source case
  put the tower in a rule's fresh parameter (`sortVariants`). The secrecy of `~x` after
  `Out('g'^~x)` is proved so (`Tamalean/Test/Spthy/DHExponent.lean`);
- no reflected closer for the case of the rule `pub` in a plan that traces the attacker's
  knowledge of a fresh name through the rules, in which one name is sorted both fresh and
  public. Tamarin's unification is sorted and has no such case. Here no reflected closer
  discharges that leaf: the sort closer reads a sort on a term that is no atom, and a head that
  an equation cannot have. The search judges it closed (`Checker.sortConflict`), and Lean's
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
  an xor rule). The reduction does not: over an equational builtin it has one
  case per rule of the shape, which is sound, and more than Tamarin has. The criteria's
  patterns then close cases Tamarin does not have: the rule at the second argument of a
  commutative symbol (`d_xor_1`, `d_mult_1`, by `kdSecondArgument`, §8), and, for a
  model over Diffie-Hellman with normal deduction, the rules without a variant in
  Tamarin, a `KD` premise that is no exponentiation or no inverse, and an
  exponentiation directly after another (`kdUnadmittedRule`, `kdUnadmittedPremise`,
  `kdTwice`). Two steps of an xor rule in a row are not excluded.
- Tamarin computes the rules of a chain that starts at a multiset union from the term:
  one instance of `d_union` per flattened argument, `[KD(a₁ ++ … ++ aₙ)] --> [KD(aₖ)]`
  (`solveChain`, `mkDUnionRule args`, `Goals.hs`:306-318). Over every trace the
  reduction has one case for `d_mun`, whose `KD` premise `x ++ y` is equated with the
  chain's start as a whole (the union is not argument-wise), so that it stands for every
  split of the union modulo AC. Over the traces the criteria of a multiset model keep,
  where `d_mun` concludes an element (one element out, §8), it has Tamarin's cases
  instead (`checkChainStepR`, `takeOutUnifiers`): for each part of the start under its
  nested unions, a step of `d_mun` that concludes the part and whose second argument is
  the union of the other parts, so that its premise is the start again, modulo AC.
  Where the part is a message variable without a sort, which may be a union, a second
  case takes an element `x₀` of it out, with the variable equated with `x₀ ++ x₂`;
  Tamarin counts such a variable as an element (§3). A start with one part, an
  element, has no case: the union deconstruction reads a union. The soundness of these
  cases rests on one element out and on the carrier's laws for the union, among them
  that a union cancels (`GTheory.UnionCarrier.cancel`, from `bag_perm` and
  `eq_of_perm`: a normal form is the multiset of its elements). The search reads them
  through the checker, and the step at the union still counts toward the chain's depth
  bound (`chainDepthBound`).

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
- contradiction between two nodes of distinct rules at the same slot;
- equality introduced by the fresh-uniqueness reduction;
- contradiction between an observed `P`/`Q` pair and the or-shaped escape
  `∀ X : msg. ∀ #r. ¬P(X)@r ∨ ¬Q(X)@i` at a shared syntactic witness;
- rewriting an observation along a context equation (`rewriteObserved`), and
  decomposing a function-headed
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
- equality introduced by the certified linear-lineage collision
  (`chainUnique` over `chainCollision_sound`), and by two consumers of such a
  lineage (`consumerCollide`);
- an action solved at its slot (`solveAction`), Tamarin's two arms: at a slot
  with no node, a case per action of a rule that can be it, the rule's node at
  the slot; at a node, a case per action of the node, with the equations of the
  arguments;
- the premises of a step that a reduction adds, exploited at once, as Tamarin
  inserts a node: a `KU` premise is logged before the step, an `In` premise gets
  the `isend` step that sent it (its edge, and its own `KU` logged before it), and
  an `Fr` premise the `fr` step that generated it (its edge), each under a fact
  about the registry's rules (`kuLogged`, `inOnlyFromSend`, `frOnlyFromFr`) that
  every registry the frontend builds has, proved once (`RegistryEvidence.ofSplit`),
  and both checkers read (`RegistryEvidence`),
  as the uniqueness of fresh names reads that only `fr` concludes `Fr`;
- the premise of a node by its position (`solvePremise`): a node of the
  providing step at a fresh slot, and an edge from its conclusion to the
  premise (`Constraint.edge`), which names the trace's provider of the premise
  (`Providers`); and edge uniqueness (`edgeUnique`), as Tamarin enforces it:
  two edges into one premise come from one conclusion, for every premise, and
  two out of one linear conclusion go to one premise. The search solves every
  premise of a node so;
- merging two instances of a rule the context identifies as one step: the two
  nodes parameter by parameter (`nodeEq`), as Tamarin unifies two instances
  position by position;
- the case split of a negated ordering `¬(#a < #b)` into `#a = #b` and
  `#b < #a` (`splitNotBefore`, Tamarin's `S_{¬,⋖}`);
- case splits on whether two metavariables are equal modulo the equational
  theory (`splitEq`), on the ways of identifying the fresh names of an
  equation (`splitAtoms`), and on whether two atoms of an equation in a group
  are equal or apart (`splitGroupAtoms`, §1.2);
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
  the theory's normal-form heads rule out (`sortedClash`; at a symbol with a
  table of variants, the roots the results of its cases allow, so that
  `verify(…)` is never a signature and `'g'^x` never `verify(…)`), and an equation that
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
  `?x = sdec(senc(?x, k), k)` holds for every `?x`. It also follows `?x` into
  an application the context says is irreducible (`Constraint.irreducible`,
  after the definitions), whose normal form is its head over its arguments'
  normal forms: on the signing model the split on `verify`'s variants leaves
  `irreducible verify(?3, ?0, pk(~?1))` with `verify(?3, ?0, pk(~?1)) = ?0`,
  which it closes. Tamarin's unification fails on such an equation below
  every symbol, on terms in normal form, so this check is narrower:
  `?x = sdec(?x, k)` and `?x = ?x * y` under an AC symbol without a unit have
  no solution either, and are not closed;
- contradiction between a time-guarded universal such as
  `∀ #j. ¬A@j ∨ ¬(#j < #i)` and an observed `A` that the context's `<`/`=`
  atoms order before `#i` (`timeGuardClash`), and between `¬(#a < #b)` and
  atoms that order `#a` before `#b` (`orderClash`);
- a cycle among the context's `<` atoms, taken between the classes of the slots
  its `=` atoms identify, as `#i < #j`, `#j < #k`, `#k = #i` (`cyclicOrder`,
  Tamarin's contradiction `Cyclic`). It reads the `<` and `=` atoms only;
- a slot the context orders strictly between two slots it says no step lies
  between (`Constraint.adjacent`): one of the two is
  then ordered before itself by `before` (`adjacentClash`). The orderings must
  name the two slots as they stand: an adjacency whose slots the orderings
  reach only through an `=` atom is not refuted;
- on a context with a last position (`Constraint.last L`, Tamarin's `last`):
  a slot of the trace (a node's, an observed action's, an edge's or a chain's
  end) that the ordering puts after `L`, read with `#s ≤ L` for every slot of
  the trace (Tamarin's `NodeAfterLast`); a negated ordering that this ordering
  refutes; and `¬(#t < L')`, `L'` of `L`'s class, where nodes of two rules
  stand at `#t` and at `L'` (`lastClash`, Tamarin's `nonUnifiableNodes` read
  by rules only). Only a context built with a last position has one: no
  reduction adds it;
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
- a fresh name taken twice (`freshTwiceClash`): a node of the context two of
  whose `Fr` premises have one term, or two nodes of different rules whose `Fr`
  premises have a term in common, after the context's definitions, on a
  registry whose evidence records that only `fr` concludes `Fr`. No step of a
  valid trace consumes `Fr t` twice (`fresh_consumed_once`: the trace produces
  it at most once), and two steps that consume it are one step
  (`fresh_consumed_unique`), of one rule. It reads the nodes, which a realized
  leaf does not state with its multiplicity.

The closers in this list are the search's judgement that a leaf is closed: they
run compiled, untrusted. The kernel evaluates only those that compare terms
modulo an equational theory (`atomDistinctClash`, `openContra`,
`clashEquation`), the fresh name taken twice (`freshTwiceClash`)
and the criteria's forbidden patterns (§8), at a leaf a plan hints to them. A leaf any other closer judges closed is closed in Lean's
context (§4.1); the reductions read some of the closers' tests (`instantiate`
drops the disjuncts that `before`, the classes of the slots and the theory's
clashes refute, and, with a last position `L`, `L < #s` for `#s` a slot of
the trace and `¬(#t < L)` where a slot of the trace lies after `#t`), whose
soundness stays proved. Every closer in this list but the
irreducibility test has its soundness proved (`checkCloserF_contra_sound`,
`sortConflict_sound`, `occursClash_sound`, `timeGuardClash_sound`, …), the
syntactic closer on a context's expansion with its nodes, as the search runs it;
no plan the kernel checks reads those of the closers it does not evaluate.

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
  (`rewriteObserved`, `decomposeTermEq`), substituted as the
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
tactic. It is a reflected closer: a leaf it judges closed is closed by it, which
the kernel evaluates on the few constraints the search names, sound by
`checkCloserF_contra_sound` (§4.1), and a leaf it does not judge closed is one
the search does not close, even where `omega` and `grind` would (`check_open`
closes the leaves of a supplied plan whatever the search judges).

### 4.1 Leaves closed in Lean's context

`certify` closes every leaf of the plans its search finds by the reflected
closer of the test that judged the leaf closed, which the kernel evaluates on
the few constraints the search names (below), and none in Lean's context
(§6.1, `leafPlanOf_leanLeaves_nil`), under every theory: the three tests that
fire only over a theory with a table of variants or a group (Diffie–Hellman, xor),
the irreducibility test beyond the comparison of heads (`irreducibleClash`),
a group term no term it is equated with or sorted as meets (`groupConflict`),
and an equation whose sides count an atom differently, or a term sorted as a
name whose terms' counts have a common divisor (`atomConflict`), have
reflected closers too, sound by the laws the carrier records of its tables and
groups (§1.2). So do `certify_all_traces`, `certify_leaf`, `check`, `rclose`, the
combinators that close a leaf by a plan of the search (`chase`, `close_suffix`,
`saturate`, `refute`) and the source-table command; the step tactics (`rstep`,
`chase`, `origin`, `collide`) close every case of their reduction the search's
syntactic closer judges closed, at once, by that reflected closer
(`NamedCloser.closes`).

Lean's own automation closes the other leaves
(`Tamalean/Engine/Tactics/LeafAutomation.lean`): a leaf by hand (`grind_leaf`),
and a leaf of a supplied plan that no test of the search closes (`check_open`,
`check_open_partial`). The leaf's
constraints become hypotheses in one step (`Leaf.ctxRealized_elim`,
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
`Tamalean/Theories/Xor/Leaves.lean`), with its limits pinned; on a leaf of a
supplied plan (`check_open`), the theory's lemmas on the degrees of a group
(§1.2) besides, with the carrier's argument-wise symbols stated
(`LeafTheory.groupAttrs`). The tactics may fail; what they produce, the kernel
checks. A leaf that `omega` and `grind` do not close makes the tactic fail
with an error that shows the leaf realized
(`Tamalean/Test/Checker/LeafPlans.lean`).

**The plans the kernel checks.** Every plan the kernel checks has an explicit
leaf for every case of every reduction (`LeafPlan`, checked by `checkLeafPlan`,
`Tamalean/Engine/Proof/Checker/LeafPlanChecker.lean`, sound by
`checkLeafPlan_sound`, and over every trace by `checkLeafPlan_sound_all`): no
closer runs on a case that is not a leaf, and each leaf has a hint, in Lean's
context or by one named closer (`NamedCloser`), the only test the kernel
evaluates there, and only on the constraints at the positions the hint names
(`Ctx.atPositions`): those the search finds the closer needs, turning
constraints off, in chunks and then one by one, as long as the test still holds
(`Search.closerPositions`, `Search.leafKeep`), of which it holds
(`Search.leafHint_closer_check`). A closer that holds of some of a leaf's
constraints closes the leaf (`CtxRealized.atPositions`). There is one named
closer for each test the search judges a leaf closed by: the syntactic closer
(`syntactic`, `checkCloserF` on the leaf's
expansion and its nodes), the comparisons modulo the theory (`clashEquation`,
`openContra`, `atomDistinct`), the clashes of sorts and heads (`sortedClash`),
the six tests on time points (`timeGuard`, `order`, `cyclic`, `slotEq`,
`adjacent`, `last`), the occurs check (`occurs`), a sort condition no term meets
(`sortConflict`), a fresh name taken twice, by one step or by two steps of
different rules (`freshTwice`), the comparison of an irreducible application's head
(`irreducibleHead`), each forbidden pattern of the criteria, the
irreducibility test beyond heads (`irreducible`), the group conflict
(`groupConflict`) and the atom conflict (`atomConflict`). Each is the search's
own definition, and each is sound by
that test's theorem
(`NamedCloser.check_sound`: `checkCloserF_sourceView_sound`,
`clashEquation_sound`, `openContra_sound`, `atomDistinctClash_sound`,
`sortedClash_sound`, `timeGuardClash_sound`, `orderClash_sound`,
`cyclicOrder_sound`, `slotEqClash_sound`, `adjacentClash_sound`,
`lastClash_sound`, `occursClash_sound`, `sortConflict_sound`, `freshTwiceClash_sound`,
`irreducibleHead_sound`, each pattern's certificate, and, by the carrier's
rewriting law of its tables and degree law of its groups,
`irreducibleClash_sound`, `groupConflict_sound` and `atomConflict_sound`). A
step re-derives its one reduction (`checkReductionR_step`) and keeps every
case: no closer prunes a case in the kernel. The search decides the hints (`Search.leafHint`,
`Tamalean/Engine/Search/LeafHints.lean`): the first named closer that closes
the leaf, under every theory, in the oracle's order (`Search.closerOrder`: the
search's, then the comparison of heads, the patterns, and last the three tests
of a theory with a table of variants or a group).

**A large plan, in pieces.** The kernel keeps what it evaluates until the end
of the declaration it checks, so its memory grows with the plan it checks in
one declaration. A plan of more nodes than `tamalean.kernelPieceNodes` (200 by
default; 0 checks every plan whole) is checked in pieces
(`Engine/Tactics/RefutationInteractive.lean`, `pieceCuts`): whole cases of its
reductions are cut out, the largest first, bottom up, until what is left of
each reduction fits. Each piece is an auxiliary theorem: the supply the checker
carries to the case bounds the context it reaches it with, and
`checkLeafPlanFrom` accepts the piece from them, with the starts of the pieces
cut out of it as its leaves; the supply and the context are written out as the
search computes them (`Search.reachAt`). In the plan above, the case is a leaf
in Lean's context, closed by that theorem (`checkLeafPlanPiece_sound` and its
forms, `Core/Proof/Checker/LeafPlanCheckerSound.lean`). Every piece is checked
by the kernel, so nothing is trusted that was not before, and what the kernel
keeps for each declaration's check grows with that declaration's piece only.
Where the search cannot compute the context a piece starts from, the plan is
checked whole (trace class `tamalean.kernelPieces`). A case with a leaf in
Lean's context (only a plan by hand has one) is not cut out. The bound counts nodes, which is
only a proxy for what a piece costs: on WireGuard's second step lemma of
`sources` under an earlier induction on its latest time point (1370 nodes), a
node near the top of one of its seven branches costs
the kernel some 300 ms, one further down 30 to 100 ms, so pieces of at most
100 nodes left the goal's declaration with the tops of the seven branches, 91
nodes that took 28 s and 7.9 GB, where pieces of at most 200 nodes, a branch
each, take 16 s and 5.3 GB each. Measured (laptop, one run each, peak memory
of the whole Lean process; whole: the plan in one declaration): NSLPK3's `nonce_secrecy` (353 nodes),
whole 15.1 s and 5.6 GB, in pieces of at most 200 nodes 14.0 s and 2.9 GB, of
at most 100 nodes 13.9 s and 1.9 GB; WireGuard's step lemmas 1 and 2 of
`sources` (1251 and 1370 nodes), whole stopped past 10 GB, in pieces of at most
200 nodes 42.5 s and 2.4 GB, and 111 s and 5.3 GB.
Source tables are not cut: the plan of each entry is still checked in one
declaration (WireGuard's raw constructor table: 423 to 597 nodes, 2.7 GB).
The kernel checks each piece, as each leaf proved in Lean's context, within
`maxHeartbeats` counted from the start of that check, as a declaration of its
own, and that check is not charged to the goal's heartbeats
(`Leaf.mkAuxTheoremOwnBudget`): with `Elab.async false` it runs on the tactic's
thread, whose heartbeat counter is put back after it, and with the default
`Elab.async` on a thread of its own. Before, with `Elab.async false`, NSLPK3's
`nonce_secrecy` over the refined entries stopped at the default 200,000
heartbeats, which the tactic's own work (161,000) fits.

On the constraints the search names a closer costs little: of 1 to 8
constraints of leaves of up to some two hundred, where the syntactic closer
takes 5.0 s on the whole leaf of 168 constraints of MinimalPSK's nonce secrecy
and 2.6 ms on the three it needs. End to end, `certify` takes less time: the file of MinimalPSK's 13 lemmas
(`Examples/Minimal/CertifiedProofs.lean`) elaborates in 8.4 s instead of 9.6 s,
that of the five Diffie–Hellman lemmas (`Examples/DH`, then proved over the model without its
ground equation) in 13.9 s
instead of 14.4 s, within the noise there (medians of five runs alone on the
machine; 8.4 to 8.6 s against 9.3 to 11.7 s, and 12.7 to 15.4 s against 14.0 to
16.7 s).

Of the 827 leaves of the 222 plans `certify` finds in the examples and the
tests (111 files), all 827 go to a reflected closer: the syntactic closer 289,
`freshTwiceClash` 279, `clashEquation` 69, `openContra` 62, `timeGuardClash` 43,
the forbidden patterns 30, `groupConflict` 11, `atomDistinctClash` 10,
`sortedClash` 9, `cyclicOrder` 6, `sortConflict` 6, `irreducibleHead` 6,
`orderClash` 4, `occursClash` 2, `irreducibleClash` 1 (over Diffie–Hellman).
270 of the 279 `freshTwiceClash` leaves went to the syntactic closer, after a
substitution and `freshUnique`, until the closer took two steps of different
rules that take one fresh name. The 12 leaves of the two tests of a
theory went to Lean's context until these had closers
(`Test/Checker/DefVariants.lean`, `Test/Spthy/DHExponentProduct.lean`,
`Test/Spthy/ProductAtoms.lean`), and 769 of the 816 leaves of an earlier count
(95 files) did before any test had one.

**The lemma sets.** The leaf tactics close the leaves of `certify`'s plans too,
made Lean goals: all 61 of MinimalPSK's
(`Tamalean/Test/Tactics/GrindLeavesMinimal.lean`) and all 108 of the plans
`certify` found for the five Diffie–Hellman lemmas of `Tamalean/Examples/DH`
when they were proved over the model without its ground equation, among them
the 22 `openContra` closes
modulo the theory (such as `(g^x)^y` against `(g^y)^x`, by the tower law and
the AC module) (`Tamalean/Test/Tactics/GrindLeavesDH.lean` pins two of the lemmas). `certify`
does not need them: with a lemma set for the Diffie–Hellman model that states
nothing it proves `ni_agreement_init` all the same, two of whose leaves
`grind` with the translation lemmas alone does not close
(`Tamalean/Test/Tactics/CertifyWithoutLemmaSet.lean`), and of a product of
three distinct names sorted fresh `grind` with the group's lemma set does not
close two (`Tamalean/Test/Spthy/ProductAtoms.lean`). No leaf of `certify`'s plans
goes to Lean's context, so it reads no lemma set; `grind_leaf` reads a theory's
lemma set, and `check_open` its lemmas on degrees besides.

What Lean's automation does not close:

- a contradiction that needs the equations of a theory without a lemma set
  for Lean's context (none is left among the frontend's builtins), or what its
  lemma set does not state: beyond the lemma sets, `grind` sees `T.normTerm` as
  an uninterpreted function. The DH group's set covers the tower law, AC, an
  `exp` node over an atom and the coefficients of fresh names in a product; an
  `exp` over another base, or an exponent over other atoms, it does not
  describe; a leaf of that shape in Lean's context makes the tactic fail;
- a criterion's forbidden pattern: no lemma states a criterion as a fact about
  steps;
- what a plan's reductions add: where a fact or an action comes from is a case
  analysis over the registry's rules, its sources, which no lemma gives (the
  seed of the register collision, `Tamalean/Test/Checker/CheckVsCheckOpen.lean`,
  which `check_open_partial` hands back);
- shapes the lemmas do not state: the alien-head and weak freshness laws are
  for a binary symbol over atoms, the sizes for unary and binary applications,
  two rules are told apart by their names only (two distinct rules with one name
  are not), and no lemma is about a chain of deconstruction steps (a chain
  constraint is a hypothesis `DeconPath …` that no lemma uses).

Limits:

- the search judges a leaf closed by its tests: a contradiction no test
  recognizes leaves the leaf open even where `omega` and `grind` would find it
  (§9);
- the limits of `grind` matter where the theory does (they are pinned,
  `Leaf.leafGrind`).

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
  An all-traces lemma that is a conjunction at the top is entered conjunct by
  conjunct (`certify`, `certify_all_traces`, `refute_enter`), each its own goal
  and search; an exists-trace one is proved by one trace.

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
reported at its `path:line:column`, never skipped: among others diff-mode
restrictions (`[left]`, `[right]`), `last(#i)`, predicates, the subterm relation, macros, the nat sort, processes,
equivalence lemmas, a lemma quantifier over fresh or public names, and a
reducible function symbol in a lemma term (the module doc of
`TamarinFile.lean` has the full list). Tamarin's preprocessor (`#ifdef`,
`#else`, `#endif`, `#define`) is read as `tamarin-prover` reads it without
`-D` (the reader has no such option), so a flag is defined only by a
`#define` in the file; `#include` is an error.

Restrictions (`restriction`, `axiom` and embedded `_restrict(φ)`) are read, and the
file's lemmas are stated over the traces they admit (`ModuloTheory.HoldsUnder`,
`SatUnder`, `Tamalean/Core/NonRedundant/Restrictions.lean`); the tactics prove such a
lemma as the lemma of one formula, the restrictions' conjunction implying it. What is
not supported:

- the seed is that formula's: the restrictions and the lemma's negation as one formula,
  which the search opens, at the cost of a few steps of fuel; Tamarin puts the
  restrictions next to the lemma's own negation;
- source tables are computed without restrictions (they hold on every trace, so on the
  admitted ones), so Tamarin's pruning of sources by its safety restrictions is absent;
- a lemma proved under restrictions `Rs` is reused only on a statement whose own
  restrictions contain `Rs`, element by element as the kernel compares them
  (`TraceFormula.restrictionsIn`), and is added to them: the statement under its
  restrictions and the lemma is the same statement (`ModuloTheory.HoldsUnder.reuse`,
  `Tamalean/Core/NonRedundant/RestrictedReuse.lean`; `ReusableLemma.ofHoldsUnder`,
  `ofFullAttackerUnder` in a `with` clause). `certify` and `certify_all_traces` do it on
  the statement, before they enter it; `reuse`, `reuse_nonredundant` and
  `certify_leaf`, on a refutation already entered, refuse such a lemma. A restriction
  equal to one of the goal's in meaning but written otherwise does not count;
- under `by_induction`, a reused lemma is a restriction like the others: one that may
  fail on a prefix of a trace it holds on (an existential consequent, say) is part of
  each induction hypothesis rather than a formula of the step case, as Tamarin treats
  such a restriction, and a step case does not get it as a fact about its own trace;
- a `.spthy` theory's `[reuse]` lemmas are reused automatically only in a theory with
  restrictions, by `certify` and `certify_all_traces` without a `with` clause, and only
  where a theorem of the same file proves them, found by its statement
  (`NAME.Lemmas.l`); in a theory without restrictions `reuse` is skipped and a lemma is
  reused through `with`. Tamarin's `[sources]` lemmas are not reused by either path:
  source tables play their part (§2);
- the DSL (`tamarin_theory … end`, `tamarinProperty`) has no restrictions: a statement
  under restrictions is written as `ModuloTheory.HoldsUnder registry [r₁, …] φ`;
- `_restrict(φ)` in which `#NOW` occurs twice, or with a term of `*`, `⊕` or `+` that
  mixes the rule's variables with the formula's, is an error (Tamarin builds a rule
  action with a time point, or rewrites the flattened arguments); so is an unguarded
  restriction, on which Tamarin aborts when it proves;
- the completeness statements are about any lemma formula in their scope, so about the
  formula a restricted lemma is proved as where it is in it; no statement or test
  instance names restrictions yet.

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
over every trace (§8), and whose leaves are closed by the one reflected closer
their hint names, or in Lean's context (§4.1).

Limitations:

- the search is one greedy pass (`synthPlanE`), run once, with no backtracking
  or retry; a goal it does not close fails. The failure names one dead end among
  the leaves it could not close (`SearchGoals.lean`), with the path of moves to
  that leaf and the leaf drawn as `visualize` draws it. A leaf is *solved*
  (below), or the report names the first condition of the solved check it
  fails, and what the search has for that condition: the fuel ran out (with the
  move the search would take next); a gate of the search withholds the move,
  which is a missing source (the fact, resolved through the leaf's definitions,
  and the step that consumes it) or a chain
  that waits at a message variable; the checker accepts a
  move that the search does not propose there; or the checker accepts no move,
  and the search is *stuck*, which the report says in that word, with the
  reason where it is a gap listed below or the leaf is outside the scope the
  check is designed for. No bound withholds a move: past `chaseBound` the
  search defers a chase, and past `protoChaseBound`,
  `reuseChainBound`, `rawChaseBound` and `chainDepthBound` it defers the move
  to its last tier, which it consults only where it has no other move, so that
  the fuel ends such a path. The report also lists the headlines of the other
  leaves that fail. Which reductions answer
  a failing condition is a table for the reports alone: nothing is proved about
  it;
- **Tamarin's smart ranking** (`Heuristic.tamarinSmart`, the default of every
  model through a blanket instance, `DefaultHeuristic.ofTamarinSmart`, as it is
  Tamarin's default; a model's own instance, `certify … ranked_by` or
  `tamalean.heuristic` give another, `Heuristic.searchOrder` the search's own
  order) ranks the moves of every tier after the simplification tiers as
  Tamarin's `smartRanking` ranks its goals, with these differences
  (`Tamalean/Engine/Search/TamarinRanking.lean`): Tamarin's fact annotations
  `[+]` and `[-]` are not supported (the reader skips them with a warning, so
  on such a model a search is not at equal guidance with Tamarin's); loop
  breakers are computed on the protocol rules rather than their variants, and
  without Tamarin's exclusion of `[no_precomp]` premises; a one-case source is
  an entry of this tool's source table, whose cases can differ from
  Tamarin's precomputed source; a move that replaces a constraint makes the
  goal on it the newest; the unification of an equation, which Tamarin makes
  inside the step that inserts the equation (`SplitNow`: an edge, a chain's
  end, a source's case, an action, a formula), is a move of its own here,
  ranked first, and so it is for the equations of two rule instances at one
  step, which Tamarin unifies later (`setNodes`, `SplitLater`) and, where
  they have more than one unifier, ranks as a split of its equation store;
  for a source's case all of its unification with the use comes first, the
  split on the variants of a side of its equations included, which also
  splits the variants of a protocol rule whose term that side is, a split
  Tamarin keeps as a goal of the case and ranks by its size; the `KU` of an
  application of a symbol with a table of variants that the leaf does not
  know to be irreducible, and whose split leaves more than one case, is no
  open goal, as Tamarin's rule modulo AC names such an application by a
  message variable until it splits the rule's variants
  (`TamarinRanking.variantVar`), but where the search has no split of that
  application (the head of a ground equation, whose table it splits on
  equations only, unless a source asks for the application in normal form)
  the `KU` waits after every open goal, where Tamarin's split of the rule's
  variants is a goal ranked by its size.
  A model's oracle (`oracle := some o`, Tamarin's `O`, which WireGuard's port
  uses, `Tamalean/Examples/WireGuard/Oracle.lean`) gives each open goal a
  priority or none, one goal at a time, with the leaf and the lemma's name:
  an oracle that orders a goal by the other goals, or the goals it ranks
  alike in another order than the smart one, has no port.
  Where the constraint systems differ, the two tools
  solve different goals: `Tamalean/Test/Search/TamarinRanking.lean` compares
  the plans with Tamarin's proofs step by step, and CI fails where, from the
  goals both tools have, a pinned plan picks a different goal, or where the
  comparison is not the committed `scripts/tamarin-ranking/comparison.txt`
  (fix the ranking, or regenerate the file and explain the new alignment);
- **the solved check.** A leaf is solved when it passes
  `SolvedForm.solvedB` (`Tamalean/Engine/Search/SolvedCheck.lean`), a Boolean,
  total and structural test of its context and of its certificate (the instance
  of each step, which the context's nodes give). The context is read
  as it is: two instances of one rule at one step are one where their
  parameters are equal after the definitions, modulo the theory, as the
  search equates two nodes (`nodeEq`), and the construction lays each class
  of slots out as one step (`SolvedForm.laidTrace`).
  It is meant to say that the leaf describes a non-redundant trace that the
  trace's construction builds. In the scope of §6.1 that is proved
  (`SearchReachable.attack_of_solved`, `…_anyCriteria`): the check is
  the definition on which the solved-form theorem (a solved leaf has a valid
  non-redundant trace that realizes it, and gives an attack) and progress (a
  leaf that is neither solved nor closed has a move the search takes) are
  stated, and no gap remains. The theorem's last step is this: the
  construction records, with its trace, how the trace realizes
  the leaf (`SolvedForm.buildRealized`, a `Witness.Realization`: the value of
  each metavariable of the context, and the time point of each of its slots,
  below), and a trace that replays, generates each fresh name once, passes
  the built-in criteria (`Witness.nonRedundantB`) and realizes the context
  under those valuations (`Witness.realizesB`) is a valid non-redundant trace
  that realizes the leaf
  (`Builtin.realized_of_realizesB`,
  `Tamalean/Core/Search/SolvedFormSound.lean`). That the construction's trace
  replays, generates each fresh name once and passes the criteria is decided
  by the solved check's last condition, on the trace (`SolvedForm.traceFailure`);
  that it realizes the leaf's steps, observed actions and sort conditions,
  and its formulas but for the seeded lemmas and the
  universals (§6.1). Outside the scope, it is not
  proved that the trace realizes the rest of the context on every leaf the
  solved check accepts. Two models in the scope had a solved leaf whose trace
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
  lemma's negation too. Outside the scope, a report's "solved" therefore still
  means "probably false, a candidate attack". In every case, what makes an
  attack is the kernel's check of the trace `certify` builds.
  `Witness.realizesB` decides every constraint of a context on a witness,
  under given valuations, as `Constraint.holds` states it
  (`Tamalean/Engine/Normalized/ConstraintEval.lean`; sound by
  `Witness.ctxRealized_of_realizesB`): what a step has on the step, a sort
  condition on the normal form, and a formula by the witness evaluator (below), so a formula with a
  quantifier that evaluator does not decide is not found to hold. One more
  formula is decided, by what it says: that no step lies between two slots
  (the second is at most one after the first). The time points are the
  construction's, and nothing searches for others: the construction reads the
  trace off the leaf's graph (`SolvedForm.laidTrace`), as Meier's thesis
  (Theorem 5) and Schmidt's (Theorem 3.36) read a trace off a solved
  constraint system. Each class of slots is one step at a position of its
  own: a class with a node its node's step; a class without one that observes
  a `KU`, the attacker's derivation of it (`pub`, `gen_fresh` after an `fr` in
  front, the construction rule of an application) or a copy of a node's step
  that logs it; a class with neither, a dummy `fr` of a name of its own. The
  classes are laid out in the depth-first order of the orderings of the
  leaf's expansion, an edge's and a chain's included, after an `fr` for each
  name of the attacker's own a `gen_fresh` takes. Every slot the leaf names
  is at its class's position (`SolvedForm.laidRealization`). The
  construction cannot fail; whether its trace is one is the check's last
  condition (below).
  The check is asked of open leaves that the checker reaches from a seed of
  the scope (§6.1), and does not test what a closer or a forbidden pattern
  closes (a negated equality of two slots of one class, a cycle, a refuted
  negated ordering, a slot between two adjacent ones, a fresh name taken twice
  by one step or by two steps of different rules, a `coerce` of a transparent
  application, a `KD` of a term without a fresh name), nor what the invariant
  of reached contexts gives (every step a node of a rule of the registry, its
  actions observed, every universal guarded). The conditions, in the order they are tested, with
  Tamarin's counterpart: equations and sorts (a solved equation store, sorted
  unification, and the instance of every irreducible pattern a normal form);
  classes and instances (one rule instance per node); the layout (every
  negated ordering decided); the steps' instances (a node is a rule
  instance); supplies (every premise has an edge: here, every premise of a
  linear protocol fact of a node has one, every other occurrence of a
  protocol fact or an output has a step that concludes it, a linear fact as
  many as consume it, and a fresh name is taken by the steps of one class);
  observed actions; attacker facts (no open `KU` goal: each is concluded by a
  step, or trivial);
  formulas (connectives and existentials opened, no guarded universal with a
  new instance, the seeded lemmas exempt from both but read as formulas of the
  leaf, as the search reads them); pairing (with the split of a
  logged `KU` of a union on its elements, for a model over multiset union, as
  Tamarin's `insertAction` splits it); the merges; deconstruction before
  construction; and that the trace read off the leaf's graph replays,
  generates each fresh name once, meets the criteria and keeps the leaf's
  statements that no step lies between two slots. A failure is one
  of 23 kinds in five groups, by what answers it (`SolvedForm.Failure`):
  equations and sorts, the constraint graph, the goals (premises, actions,
  attacker facts, formulas), the normal forms of the criteria, and the
  trace. Where it differs from Tamarin's
  notion of a solved constraint system:
  - with criteria written by hand that split another head than a pair, one
    with a projection for every argument (`TransparentHead`), it is laxer on
    `KU` of an application of that head, which is an open goal in Tamarin until
    a rule solves it: here it is settled when its arguments' `KU` are
    (`kuStanding`). The `KU` of an application of any other constructor is a
    goal, as in Tamarin;
  - it reads every premise of a node but a `KU` and a `KD` by its edge (a
    protocol fact, linear or persistent, an output, a received message, a fresh
    name), and a failure names the premise position; two edges into one premise
    from two conclusions, or out of one linear conclusion into two premises, that
    the leaf does not identify are a failure of their own, which the eager
    `edgeUnique` answers, as Tamarin's `enforceEdgeUniqueness` keeps a solved
    system free of them. It reads a step's facts off its node. The construction
    inserts no `isend` of its own,
    and an `fr` only in front, for a name of the attacker's own, and for a
    class with neither a node nor an observed action: an `Fr` or an `In`
    premise brings its step as a node, and a `K` at a slot without a step is a
    goal, whose origin (`solveAction`) adds the `isend` node;
  - it reads no negated action at a class with neither a node nor an observed
    action as a failure: the dummy `fr` there logs no action of the leaf, and
    Tamarin calls such a system solved;
  - it rejects a universal guarded by the built-in `Fresh`, which it does not
    decide: the `fr` steps the construction adds in front of the leaf's steps
    log such actions, and the leaf does not record them. Such a leaf is
    reported as stuck, outside the fragment. A universal guarded by `KU` is
    read as any other guarded universal, as Tamarin matches a guard against
    every action of a system, `KU` among them (`impliedFormulas` over
    `allActions`, `Theory/Constraint/System.hs`): the trace read off a solved
    leaf logs a `KU` only where the leaf observes it, at a node's slot or at
    the slot of a class without a node, whose step logs that one `KU`
    (`SolvedForm.SolvedBuilt.observed_of_logged`);
  - a leaf of a step tactic (`chase`, `steps?`, `visualize`, `refute`) has no
    recorded path, and so no certificate: the check runs with an empty one,
    and where it fails, the report is the goal table's, as before the check
    (its most telling blocked goal, or "nothing left to do", with a note that
    the leaf is not checked);
  - the scope it is designed for (§6.1) is a model without an equational
    builtin whose rules apply no destructor, with the built-in criteria,
    and a seed that records every step
    as a node, applies no destructor, has no universal guarded by the
    built-in `Fresh`, and no existential without a guard the witness
    evaluator reads.
    Outside it the check runs as it is, a condition it does not test may be
    what the leaf fails, and a report says which of these the leaf is
    outside of. A model over multiset
    union is outside it: union elements, its criterion that the elements of a
    union are known before it, is no condition of the check.
    `certify_all_traces` runs its search without criteria, so its leaves are
    outside: of the four criteria's conditions only one is left there (two time
    points without a node that log one `KU` are not solved).

  The goal table (`openGoals`), which says which gate withholds a move, has
  one entry per fact pattern, not per occurrence, and leaves out what no goal
  of the search stands for: collisions of fresh values, and the moves for a leaf that is not yet a trace (below).
  It does not choose the leaf `certify` builds a trace from: that is the
  first leaf the search stopped at for want of a move, not of fuel, and no
  other leaf is tried;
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
  facts take the older step's names. Then the search renames the younger
  step's slot to the older one's in every constraint but their time equation
  (`substituteSlot`, at no fuel): the two nodes become one node, and their
  edges, observations and orderings one each, as Tamarin applies a node
  equation to its whole constraint system (`solveNodeIdEqs`, `substSystem`).
  The younger slot is the larger one, and it is renamed whether or not it is a
  last position: a last position is renamed with the rest, and two equal last
  positions become one, as Tamarin renames its last node (`substLastAtom`) and
  merges two last nodes (`insertLast`). The record of an opened existential is
  renamed with the rest, so the existential stays opened, as Tamarin
  substitutes its solved formulas with the system. Two nodes equal only modulo
  the theory keep their two slots.
  A branch in which one `Fr` fact is consumed at two
  different premise positions of one step is closed by a closer
  (`freshTwiceClash`), where Tamarin identifies the two Fresh instances that
  supply them (DG4) and finds two edges out of one linear conclusion (DG3).
  The same closer closes a branch in which two steps of different rules take
  one fresh name, at once: identified, they would be one step of two rules.
  Such a branch is typically a source case of a goal that brings in a second
  step taking a name the branch's step takes; Tamarin's simplifier drops it
  without showing it (DG4, then the unification of the two rule instances
  fails).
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
  facts recorded under it keep their spelling. The search restates no fact
  along such an equation: it solves the premises of nodes at their positions,
  and substitutes the definitions (next item), as Tamarin does;
- **substitution of definitions** is eager, for every model. The search substitutes a
  definition `?x = t` of the context as soon as it has one, before any other move (`substitute`,
  `substitutionMove?`), as Tamarin's simplifier applies its substitution, and in rounds: after
  one substitution it takes the definitions after it in the same order, each where it is
  pending at the context the earlier ones leave, with no other test in between (`substRound`),
  as Tamarin applies its whole substitution in each round of its simplifier; and
  its bookkeeping follows: a fact it has chased stays chased under the new
  spelling, and a premise an edge solves stays solved; `forward_secrecy` of
  `dh.spthy` took 44 plan nodes, against 47 without the substitution. Three things differ from Tamarin:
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
- **the checker writes the constraints in normal form**: what a reduction
  adds (`Supply.case`), every constraint a substitution changes
  (`Constraint.substituteNormal`), and the goal's context the tactics start
  from (`Ctx.toNormal`: the seed of a lemma or of a step case, with its reused
  lemmas, for `certify`; the seed `refute_enter` leaves and `check` checks a
  plan from), each term in its open normal form with the arguments of an AC symbol
  in the carrier's order (`Constraint.toNormal`, `normNodeTerm`), as Tamarin
  keeps every term of a constraint system in normal form. A lemma may so write
  its terms another way than their normal forms. A constraint holds
  exactly where its normal form does (`Constraint.holds_toNormal`), and so
  does the instance of a universal and what the replacements of an equational
  theory (`solveFor`, `defVariants`, `sortVariants`) put in: over the
  carriers of the completeness statements, a destructor-free constraint is
  its own normal form, which their proofs read (`ReplaceFits.map_toNormal`).
  A substitution renormalizes each constraint it changes, whole. The open
  normal form encodes a term's names and metavariables by one map, whatever
  the term (`GTermPattern.encode`), so it is its own normal form
  (`normPat_idem`), and the reading of a term is idempotent
  (`normNodeTerm_idem`). A constraint whose terms apply symbols
  at which the carrier normalizes argument-wise only is its own normal form
  and is written as it is (`Constraint.argwiseOnly`). What this does not do
  yet:
  - **a normal-form condition stays as written, and so do the terms of an
    atom that mention a variable a formula binds**, by design (below); their
    largest subterms that mention none are in normal form
    (`GTermPattern.normFree`);
  - **a term whose normal form applies a destructor, puts a symbol at another
    arity or names something the term does not keeps its head as written**
    (`normNodeTerm`), its arguments read in normal form in turn. Such a head
    can still be reducible: `fst(<fst(?x), ?y>)` is `fst(?x)`, whose normal
    form applies a destructor, and so does that of the pair below the head,
    so the term is kept as written (`Test/Checker/OpenNormalForm.lean`);
  - **nothing rewrites such a head into its normal form later.** A
    substitution makes one too: `fst(?z)` with `?z` defined as
    `<fst(?x), ?y>` is written `fst(<fst(?x), ?y>)`. Tamarin has no such
    term: a node with a term that is not in normal form makes the constraint
    system contradictory (`hasNonNormalTerms`, in
    `Theory/Constraint/Solver/Contradictions.hs`). Inside the completeness
    statements' scope no rule and no datum applies a destructor, so no such
    term arises. Outside it, the step that rewrote a subterm into its normal
    form (`normalize`) was taken by no plan of the tests and the examples,
    and is gone;
  - **the readers still compare patterns modulo the theory where they did**,
    though every context the checker reaches from the goal's is in normal
    form (`Reached.normal`: each constraint is its own normal form, but what
    the normal form leaves as written, above). Over the completeness
    statements' carriers, whose constructors have no equations, the normal
    form is the pattern itself (§6.1);
- **a term that a rule's own pattern builds over a node's instance stays in
  the node.** With `Y^~x` in a rule and `'g'^~b` for `Y`, the node's
  fact reads `('g'^~b)^~x`, which the context stores nowhere: the
  substitution rewrites the entries of the instance, not what the rule builds
  over them. The reductions that unify a goal with a node's fact
  (`solvePremise`, `solveAction`, a chain's step) read it in normal form
  instead (`Node.premiseN?`, `Node.actionsN`, `NodeNormal.lean`),
  `'g'^(~b·~x)`, and the checker writes the term in normal form where the
  context records it, so the two meet. A normal form that would apply a
  destructor, put a symbol at another arity or name something the term
  does not is not read (`normNodeTerm`). The passes that read a context
  after its definitions read so too (`resolveNorm`): the solved check
  reads the steps' premises, conclusions and actions in normal form, and
  compares the facts it looks for with them in normal form (`View`); the
  merges compare the logged `KU` and the concluded `KD`, and the ordering
  of a `KD` before a `KU` the `KD`, in normal form (`Resolved.norm`,
  `concludesKDAfter`); and the forbidden patterns read the terms they test
  so. The sorts and the equations the solved check reads, the eager
  splits, the `KU` side of the ordering and the trace built from a leaf
  read terms after the definitions as they stand; the trace normalizes
  them. Over a carrier structural at constructors every read is the term
  as it stands (`normNodeTerm`); over one that normalizes an application
  of a constructor argument by argument a term without destructors is its
  own normal form, so the completeness proof reads the terms of its
  leaves as before (`normNodeTerm_of_constructorOnly`). In Tamarin that
  instance is one of another variant of the rule, whose facts are normal.
- **moves for a leaf that is not yet a trace.** A leaf without a move is tried
  as an attack (below). A leaf that lacks what a trace needs and has no move is
  neither closed nor a trace. For five such things the search has a move,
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
  - a premise position of a node that no step supplies, of a fact pattern the
    search has solved once at another step, is solved at its position
    (`solvePremise`), and the search's last tier solves every such position
    (`supplyMoves`). The attacker's knowledge is not treated so: a message is
    derived once, by the case that solved its first occurrence;
  - an equation in a group that the open comparison does not settle, with two
    atoms of one kind that are neither equated nor apart: the two are split
    into equal or apart (`splitGroupAtoms`, §1.2), one pair at a time, at the
    cost of a proof step, and once per path.

  A solution adds the edge from the supplier's conclusion to the premise, and
  keeps the equation between the two where the conclusion is the premise only
  modulo the theory. Where no move solves that equation (under xor, one over
  summands that are pairwise apart, §1.2; Tamarin unifies the two modulo the
  theory), the leaf is not solved and gives no trace. Known case: in Tamarin's
  `minimal_multiset.spthy`, whose `Reachable` `certify` does not prove, the
  rule's output `~x' ++ $A` against the `~x ++ y` from which the attacker
  learns `~x` (the solution `~x' = ~x`, `y = $A` makes the step the one that
  chose `~x`);
- **attack extraction.** When its search fails, `certify` builds a trace from
  the first leaf the search stopped at for want of a move, and from no other; a
  leaf where the fuel ran out gets none (`SolvedForm.build`,
  `Tamalean/Engine/Search/SolvedForm.lean`). It reports that trace as an attack
  once the kernel has run the witness check on it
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
  violation it removes. The construction is untrusted: it reads the trace off
  the leaf's graph (the solved check, above), and the kernel's check decides
  whether it is one. The instance of each step is its node's; a variable the leaf
  leaves open becomes a fresh name of the attacker's own, or a public name
  `A'`, `B'`, …, `AA'`, … (a prime, which no quoted name of Tamarin contains,
  so the name is none the model or the lemma mentions); a class without a
  node that observes a `KU` gets the attacker's derivation of it, and a class
  with neither a node nor an observed action a dummy `fr` of a name of its
  own. It records how its trace realizes the leaf (the
  solved check, above), which `certify` neither reads nor has computed: an
  attack is a trace that violates the lemma, whether or not it realizes the
  leaf it was built from. When the trace read off a leaf is none, the report names the step that
  cannot fire, the fresh name generated twice, or the redundant step, and the
  leaf stays a candidate.
  `certify_all_traces` builds no trace (§8), nor does `certify` where it asks
  for no attack (below): their search stops at the first leaf with no move,
  where no plan closes the goal any more, and the report is about that leaf;
  at a solved leaf, or one its search is stuck at, the report of
  `certify_all_traces` points to `certify`.
  A leaf in which a persistent fact is used through two patterns has two steps
  that take one fresh name, which the search identifies (above): nonce secrecy
  without its escape (the key is registered for the responder, the initiator
  and the reveal) gives its 20-step attack, and `minimal.spthy`'s `executable`
  (the initiator and the responder each chase their `!Psk`) its 17-step happy
  path (`Tamalean/Test/Search/AttackExtraction.lean`).
  Its limits:
  - **over an equational builtin, two witnesses so far.** `certify` does not
    find Tamarin's attack on the xor pair-gap model
    (`Tamalean/Test/Attacker/XorGap.lean`: the attacker receives
    `<~s, ~t> ⊕ ~m` and `~m`, cancels and projects, 11 steps): it runs out of
    fuel, on a `KU` of an xor sum that grows by one output of the rule each
    round; the attack is expected back once the search handles xor as Tamarin
    does. For every goal, an all-traces lemma, an exists-trace lemma and the
    negation of a lemma alike, one search runs: it stops at the first leaf it
    reaches for want of a move, not of fuel, whose trace the kernel's Boolean
    accepts (`Search.synthPlanUntil`), as Tamarin stops at its first solved
    constraint system; where it reaches none, its plan or its report is the
    answer. It
    builds the witness of an exists-trace lemma of a one-time pad over xor
    (`Tamalean/Test/Spthy/XorPad.lean`, five steps), whose steps exchange
    protocol facts only, once the equation between the ciphertext and the
    pattern that reads it is solved (§1.2), and the 23-step witness of
    `dh.spthy`'s `exec` (`Examples/DH/Lemmas.lean`): the cases of the
    signature's source are the receipt of each signed message and its `coerce`,
    as nodes (the table entry refined by `types`), so the construction replays
    the honest run. That source covers `KU` of a signature only, and no plan of
    `dh.spthy`'s five security lemmas needs a `KD` of one. Over
    `signed_reveal.spthy`, whose attacker takes signatures apart
    (`getMessage(sign(m, k)) = m`), `certify` proves two lemmas and finds the
    attack on a third with the model's source tables
    (`Tamalean/Test/Sources/SignatureSource.lean`). A goal over every trace
    of a model with ground equations is searched for over the model itself,
    with its sources, as a proof is and as Tamarin searches one theory with
    all of its equations, over a builtin too: `dh.spthy`'s `exec` over the
    model's table refined by `types`. A search over the model without the
    equations could miss an attack, since a trace of it may be none of the
    model's (an honest signature's check is `true` in the model): the
    attack with a junk signature of `Tamalean/Test/Search/GroundTables.lean`
    is found over the model. `exec` needs
    fuel 27 over the model (29 over the model without its ground equation,
    where it was searched before): at the default fuel 26 the search gives no
    verdict in five minutes. The other
    traces over a builtin remain witnesses
    written out by hand, but for a model over multiset union whose name a
    union deconstruction brings out: the chain step at a union takes one
    element out (§3.2), and `certify` finds the attack on the four-line model
    of `Tamalean/Test/Attacker/UnionGap.lean`, which also has it by `witness`.
    LAK06's `executable` is a trace written
    out by hand, and `certify` does not find the attack on its
    `noninjectiveagreementREADER`: it solves the attacker's knowledge of a hash,
    `KU(h(…))`, by the rules, and finds the reader's received value as a sum of
    names, as Tamarin does, but runs out of fuel
    (`Tamalean/Test/Search/DeadEndsXor.lean`; §8);
  - a trace is built from each leaf the search stops at for want of a move,
    in its order, and the search stops at the first whose trace is accepted:
    on the models the completeness statements cover, every such trace is
    accepted, so that is the first such leaf (`certifyData_first_stuck`);
    where none is, the report is about the first and says why. A leaf where
    the fuel ran out is not tried, so an attack such a leaf would give needs
    more fuel;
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
    those moves are done, a leaf of the scope has a cycle of orderings, which
    the closer closes (`VariableWalk.cyclicOrder_of_kdOfVariable`, §6.1). A
    rule that binds a variable of an output in no premise, which the scope
    excludes, leaves the leaf stuck there (deconstruction before
    construction; stuck);
  - an equation between two applications of a symbol at which the theory does
    not normalize argument-wise (Diffie–Hellman's exponentiation, xor) that
    neither the open comparison nor a split on fresh names settles, nor the
    moves of §1.2 (the variants of the symbol, a solution in a group, the
    split of two atoms), nor the atom conflict (§1.2), which closes the case
    known before it: under xor, an equation between sums over atoms that are
    pairwise apart, whose degrees agree, where an atom is counted differently
    on the two sides;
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
  stated it builds no attack when its search fails: its search then stops at
  the first leaf with no move, as `certify_all_traces`'s does, and reports
  that leaf. `witness` takes none of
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
  `witness` names the quantifier it does not decide. Invariant proofs (LAK06's
  `noninjectiveagreementTAG`) are proved by hand; sources lemmas about `KU`
  (`dh.spthy`'s `types`, NSLPK3's) are restated by hand over the model's
  non-redundant traces and proved there by `certify by_induction` (§9);
- the completeness statements of §6.1 hold for their scope only (a structural
  carrier, Tamarin's intruder, the built-in criteria, a guarded lemma); there the
  plan the kernel checks has no obligation, so they state that `certify` proves
  the lemma (`certify_proves`), but not that its search ends;
- plans refer to exact syntactic formulas and patterns, so changes in reflection
  order, binder numbering, or normalization can require plan updates;
- source branch ordering follows registry/source-list ordering and therefore
  affects the required ordering of plan children;
- tactic-side plan inspection expects reducible concrete list/tree syntax rather
  than arbitrary opaque plan-producing definitions.

These are automation and ergonomics limitations, not soundness gaps: an accepted
plan is still lifted to a kernel-checked contradiction proof. (Under the opt-in
development mode `tamalean.nativeCheck`, compiled code checks the plan instead,
and the proof trusts the Lean compiler; CI rejects the option outside its own test, and
any declaration whose proof depends on the compiler.)

### 6.1 The completeness statements and their gaps

`Tamalean/Core/Search/Completeness.lean` states the two theorems by which
`certify` ends in a checked proof, a checked attack, or out of fuel, over the
leaves the search reaches (`SearchReachable`) and does not close at once: a
solved leaf yields an attack, and every other open leaf has a move
(`SearchReachable.move_of_unsolved`). `SearchReachable` steps by any move the
search accepts, not only the one it takes first, and by the substitution of any
equation of a leaf it reaches, whatever the leaf test says of the leaf, as a round
of substitutions takes them (`SearchReachable.substitute`), so the statements hold
whatever order a heuristic gives the moves (`CriteriaData.heuristic`,
`certify … ranked_by h`, a model's `DefaultHeuristic`): a heuristic changes
which leaves the search reaches, the plan's size and whether the fuel
suffices, not what the statements say. The first comes in two forms. The general
one, whatever the criteria the search runs with on top of the built-in ones
(`SearchReachable.attack_of_solved_anyCriteria`, on `AnyCriteriaScope`): the
trace built from the leaf passes the witness check against the lemma's
negation and is a valid trace that realizes the leaf (but its last position,
which only the step case of an induction has, and which the trace need not end
at), so that the lemma is false over every trace and, where the bridge of §8 applies, over the traces
any criteria keep (`SearchReachable.not_holds_of_solved_anyCriteria`); it is
the statement for the criteria `Witness.nonRedundantB` does not decide (normal
deduction and normal construction, commutative deconstruction), once their
carriers are in the scope. The strong one, where the
search runs with the built-in criteria (`SearchReachable.attack_of_solved`, on `Scope`)
and their theory has no symbols (`NoTheorySymbols`): the trace also passes the
checks of the criteria's data, and the built-in criteria keep it, so that the lemma is
false over the traces they keep whatever its formula
(`SearchReachable.not_holds_of_solved`). Over Diffie-Hellman and xor the built-in criteria
are the criteria too, and the attack is in the general form. From them it
states that the search `certify` runs is never stuck
(`synthPlanE_never_stuck`): with any fuel it finds a plan, or fails at one
leaf at least, and at each it has a move that costs fuel, or the leaf gives
an attack. No bound of the search withholds a move (§3.2): past each bound,
the search defers the move to a later tier (`goalTiers`), and it explores every case of a step, past the leaf budget
with no fuel (`goGreedyCases_length`). The search is a total function, structural on its fuel and on its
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
(`synthPlanE_leafPlanData`); the kernel's plan checker accepts the converted
plan, and the obligations it returns are exactly the leaves the conversion
hands to Lean's context, in their order, which the data encode as the goals
the tactic closes there (`checkLeafPlan_leafPlanOf`, `leafPlanData_accepted`):
the conversion walks the plan as the checker does, and a leaf it hints to a
reflected closer is one that closer accepts on the constraints at the positions
the hint names (`leafHint_closer_check`); the oracle hints no leaf to Lean's
context (`leafHint_ne_lean`), every test of the search being a reflected
closer, so that the plan hands none there and the checker accepts it with no
obligation (`leafPlanOf_leanLeaves_nil`; the statement says so: `d.leaves = []`
and `checkLeafPlan … = some []`); the search `certify` runs stops at the
first leaf it reaches for want of a move, not of fuel, whose trace is
accepted, and else answers what `synthPlanE` answers (`synthPlanUntil_eq`), a
trace is taken exactly when the kernel's Boolean is true on it
(`leafTrace_eq_ok`), and a trace always encodes (`encodeWitness_isSome`), so
that where the first leaf `synthPlanE` stopped at for want of a move gives an
attack `certifyData` returns it (`certifyData_trace`); on a model and a
seed of the scope it does (`certifyData_first_stuck`), every leaf without a
move giving an attack (`synthPlanE_stuck_attack`). These statements start from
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
lemma's negation; and the statement about the lemma takes the seed's part
of the scope as checks the kernel decides on the lemma (`LemmaScope`). The seeded
lemmas, which the solved check exempts, hold on the built trace where the
reused lemmas hold on every valid trace (`LemmasHold`, `LemmasHold.of_reused`:
the certificates `certify` takes; trivially where none is reused), a
precondition of the statements, not a gap. With the soundness theorem of the
plan checker (`checkLeafPlan_sound_graph`), the plan disjunct is the lemma
itself: where the data the search runs with are those of criteria `R` with
graph sources `G` whose certificates the checker's soundness theorem takes
(`D = R.checkerData.withGraphSources G`, a model's source table among the graph
sources and no table besides), as `certify` runs, `certify_proves` states that
`certify` proves the lemma over the traces `R` keeps, reports an attack the
kernel's check accepts, or runs out of fuel, with nothing proved in Lean's context
(`certifyData_plan_refutes` for the seed); MinimalPSK's nonce secrecy is an
instance (`Tamalean/Test/Search/Completeness.lean`). The data may carry an
order of the moves (`certify … ranked_by h`, a model's `DefaultHeuristic`) and
the induction hypotheses of a step case (`certify by_induction`)
(`CriteriaData.withHeuristic`, `CriteriaData.withHypotheses`): the plan checker
reads neither (`checkLeafPlan_withSearch`), and neither does the scope
(`Scope.withSearch`, `LemmaScope.withSearch`, `CasesScope.withSearch`), so
`certify_proves`, `certify_proves_lemma` (for any heuristic) and
`certify_never_stuck_cases` (for any heuristic, and for the hypotheses each step
case is searched with) are stated over the data `certify` runs with. On the data `certify`
builds for a model, the built-in criteria's own data with the graph sources the
frontend registers (`builtinData`: the model's source table, or the table
refined by its sources lemmas, `source_table … with`, followed by its table of
premise goals, which the frontend makes beside every source table), these premises are the scope's: the scope's table
condition asks that each entry be checked with the criteria's own data and have
no leaf closed in Lean's context, which is the entry's certificate
(`TableScope.checkedOn`), and it asks every other graph source to be certified
over the traces the built-in criteria keep (`LemmaScope.sourcesCertified`), as `certify`
reads a model's sources for its criteria. So `certify_proves_lemma` states that `certify` proves
a lemma of the scope as the `.spthy` file states it, over every trace against
the full attacker (`ModuloTheory.Holds` over
`GRuleRegistry.withDestructorConstructions`), reports an attack, or runs out of
fuel, assuming only conditions the kernel decides on the model and the lemma
(the scope, and `TraceFormula.stuckInvariantB` for the bridges) and the model's
declarations: its facts about its rules (`MergeFacts`), the requirements of the
built-in criteria, of fresh names and of deconstruction before construction, and those
of the bridge to the full attacker (`FullAttackerRequirements`), which the
frontend declares for every model it reads that meets them. MinimalPSK's nonce
secrecy is an instance. `certify by_induction` refutes Tamarin's step cases of a
lemma (§9), each a context like the seed of a lemma with a last position, which
the scope admits (`SeedScope.formulas`), so the statements from a seed apply to
each step case as they are: `certify_never_stuck_cases`
(`Tamalean/Core/Search/CompletenessInduction.lean`) states, for a lemma `φ` under
restrictions `Rs` whose step cases, with the reused lemmas seeded, are of the
scope (`CasesScope`, which the kernel decides on the lemma), that plans for all
of them, each searched with its induction hypotheses marked, prove `φ` under
`Rs` over the traces `R` keeps, and that the search for
each gives such a plan, an attack whose trace violates `φ` under `Rs`, or a
failure only where the fuel ran out. It asks that `R` keep the prefixes of the
traces it keeps (`RedundancyCriteria.PrefixClosed`), as the induction does:
every package of criteria the tactics build does. Criteria with the built-in
data that do not keep prefixes are outside it, and so outside every statement
about `certify by_induction`; the repository has none that an induction uses.
On the data `certify` builds for a model (`builtinData`), whose built-in
criteria keep prefixes, in any order of the moves and with each step case's
induction hypotheses marked, `certify_proves_lemma_cases` states that plans for
all the step cases prove the lemma as the `.spthy` file states it, against the full
attacker on every trace the restrictions admit (`ModuloTheory.HoldsUnder` over
`GRuleRegistry.withDestructorConstructions`; `ModuloTheory.Holds` where there is
no restriction), through the same bridge as `certify_proves_lemma`, with the
graph sources certified as that statement asks (`LemmaScope.sourcesCertified`)
and the bridges decided on the lemma under its restrictions
(`TraceFormula.stuckInvariantB`). `AlwaysStarts`, with and without `startsOnce`,
is an instance.
The trace read off a solved leaf realizes the leaf but its last
position: it need not end there, and it violates the lemma whatever its length
(`BuiltFromSolved.realized`, `EvaluatorGap.of_stepCase`). The manual's
`AlwaysStarts`, with and without the restriction `startsOnce`, and `BothStart`
are instances (`Tamalean/Test/Tactics/TraceInduction.lean`), and so are WireGuard's
`sources`, `loop_induction_resp` and `loop_induction_init`, by `certify_never_stuck_cases`
(the two loop lemmas also by `certify_proves_lemma_cases`; `sources` has `KU` actions, so it
is stated over the traces the criteria keep), and the negation of its `first_message_exec` by
`certify_proves_lemma`, modulo the gaps of WireGuard's carrier, with the tables `certify`
runs these proofs with: every entry of its raw table and of its table refined by `sources`
is in the scope, and its table of premise goals is admitted as premise sources
(`Tamalean/Examples/WireGuard/Completeness.lean`). So are `dh.spthy`'s seven lemmas, modulo
the gaps of its carrier: `types` by `certify_never_stuck_cases` (it has `KU` actions), and the
other six by `certify_proves_lemma`, the negation of the exists-trace `exec` and the five
security lemmas, the injective agreements among them, with the table refined by `types`
(`Tamalean/Examples/DH/Completeness.lean`). The only gaps are the fields of
the carrier's certificate (`CarrierGaps`, below), each marked `TODO (completeness gap)` with
the change that discharges it and WireGuard's counterexample to the fact its proof reads
today; a structural carrier has them all from the proofs
(`CarrierCertificate.of_structural`), and the statements take no other hypothesis on the
moves, the construction or the trace read off a leaf. `Tamalean/Test/Search/Completeness.lean`
pins the marked fields.

**The scope** (`Scope`), decided per model and per seed: a model, a seed, and
the criteria. The model and the seed are the scope over any criteria
(`AnyCriteriaScope`), on which the invariant and the general form of the attack
hold, where the criteria include the four built-in ones with their forbidden
patterns and no union elements (`BuiltinIncluded`): Tamarin's normal-form
conditions are criteria of every model, and a model can only add criteria on top
of them. Two searches are outside it, future work:

- `certify_all_traces`, whose search runs without the built-in criteria (it
  proves lemmas over every trace and reports no attack). Covering it needs a
  search that handles two loggings of one `KU` without the merges: the check
  counts a `KU` as settled only by a step ordered before it, and the search
  gives each logging its own derivation. That is also the way to attack traces
  from `certify_all_traces`. Example: the leaf `Unmerged` in
  `Tamalean/Test/Search/ReadOffGaps.lean`, with no criteria, whose trace read
  off the graph does not replay, and which has no move.
- a union-element criterion, that of multiset union: the trace read off a
  solved leaf derives a class without a node that observes a `KU` by the
  construction of its term (`SolvedForm.kuStep`), whose two arguments the
  criterion's split does not log (it logs the union's elements). The condition is revisited
  when the statements cover the builtin equational theories. The model (`ModelScope`): a carrier without an equational builtin (structural,
argument-wise at every constructor, no table of variants, no group), rules that apply no destructor, in their patterns and
their side conditions (`GRuleRegistry.constructorOnlyB`,
`sidesConstructorOnlyB`), whose side conditions are sort conditions on
variables (`sidesOnVariablesB`, which rule validity asks of every protocol rule:
in Tamarin a sort belongs to a variable, `~x` or `$x`, and no side condition is
on a term), Tamarin's intruder: the attacker's rules the
checker builds steps of (`fr`, `isend`, `irecv`, `coerce`), those that derive a
name (`pub`, `gen_fresh`: `GRuleRegistry.nameRulesB`) and the construction rule
`ku_f` of every constructor, only `isend` concluding `In`, only copies of `fr`
concluding `Fr` or logging `Fresh`, and `fr` itself the only rule concluding
`Fr` (`frOnlyFromFrB`), every rule that concludes `KU p` logging it and every
rule that logs `KU p` concluding it (`kuLoggedB`, `kuConcludedB`), so that the
search logs every `KU` premise of a node before the node, as Tamarin does
(without `pub`, or with an attacker rule `[] --[]-> [KU('z')]` that concludes a
`KU` it does not log, the search leaves a leaf whose trace is no trace without a
move, `Tamalean/Test/Search/ReadOffGaps.lean`; every registry the frontend builds
has Tamarin's intruder, `Test/Checker/RegistryEvidence.lean`; these facts about a
registry's rules hold of every registry the frontend builds, proved once from its
shape and its rules' validity, `RegistryFacts.ofSplit`, so no model decides
them), symbol
tables, harvested from the rules, with every
fact and action symbol of the signature, so that a plan and a context reach
the tactic (`TablesComplete`; the frontend's models have them, their enums
being their rules' symbols), rules none of whose public names has a prime
(`GRuleRegistry.unprimedNamesB`, as no quoted name of Tamarin has: the
construction gives the public variables a solved leaf leaves open the names
`A'`, `B'`, …, so that these names are none a rule mentions), no rule that logs
a `KU` or a `K` together with another action (`GRuleRegistry.attackerActionsAloneB`,
Tamarin's reserved names: no protocol rule logs `K` or `KU`, and each of the
attacker's rules logs one action), every `Fr` premise taking a name or a variable
over a carrier whose constructors have equations (`GRuleRegistry.frTakesAtomB`;
Tamarin's wellformedness check asks a fresh or a message variable,
`freshFactArguments` in `Theory/Tools/Wellformedness.hs`, and the frontend warns
where a rule's `Fr` takes anything else), and a source
table of checked plans: each entry's
leaves are the plan checker's on its plan from its start, its seeds (if any) in
front of its goal, with the criteria's own
data, without graph sources, under the checks as the registry's evidence,
where every rule concluding a `KU` logs it (the first part of the certificate
`source_table` emits, with the model's evidence, which is the checks' own
record), no leaf of it is closed in Lean's context, its start is as a seed is
(no constraint but formulas, no destructor, its universals decided, no public name with a prime, every application
at its arity; every binder of its formulas occurs in its body), no seed is an
atom, its plan's data
apply no destructor, have no name with a prime and have every application at its
arity, and each of
its cases contains a
node at the slot of its goal, as each case of a precomputed source of Tamarin
does (`TableScope`). The entries' leaves are then contexts the checker reaches from
their starts, at which the invariant below holds; a case leaves the seeds out,
which no field of the invariant reads (`Invariant.of_keepsButFormulas`), so the
invariant holds at it too, as a case of the table needs. The statement about a
`.spthy` lemma asks, beside the table, that the seeds of its entries hold on the
traces the criteria keep (`SourcesCertified`, `SeedsCertified`), which the
theorems a refined table cites give.
An entry's goal may sort its name fresh (`Ctx.formulasSortsAndNormalB`): the using
context has that sort condition as it is, from the `fr` node of the step that
takes `Fr` of the name, so a case may leave it out (`termCondition_mem_caseAt`),
and `source_table` keeps every entry and marks the ones the kernel decides are
outside the scope (`SourceEntry.scopeB`): a table with such an entry is outside
the scope, and a statement about its model takes the table of its entries in
the scope. The model's table
reaches the search as its graph
sources, next to other sources the scope admits (`GraphSource.InScope`): premise
sources (§1, `GraphSource.PremiseKeepsInvariant`), and action sources each of whose
cases keeps the invariant below with the goal behind it and contains a node at
the goal's slot (`ModelScope.graphSources`, `GraphScope`,
`GraphSource.KeepsInvariant`), which the table's entries are too
(`TableScope.keepsInvariant`), and which a source that gives no case is once its
goal is an action (`GraphSource.KeepsInvariant.of_noCases`). So is a source each of whose cases, with its goal
behind it, is built of parts that fit (`GraphSource.KeepsInvariant.ofParts`,
`Invariant.ofParts`): steps of rules of the registry under instances that pass
the shape tests, each with its side conditions, actions and exploited premises,
and followed where it logs no action and reads or concludes a `KD`; orderings;
equations and observed actions that pass the shape tests; edges between
identical facts; chains between `KD` positions from a step a chain starts at.
The exposure analysis is one (`Exposure.graphSource_keepsInvariant`), on a
registry with the model's part's checks on its rules, attacker, side conditions
and evidence, where its table is the analysis's (`entryValid`, which also gives
that each witness concludes no `KD`) and the rule of each terminal site logs an
action or reads no `KD` (`Exposure.witnessesFollowedB`, decided per model): the
case adds no edge or chain after its witness. Their certificates are over the
criteria's traces, which the model's part does not know, so the statement about a lemma
asks them (`LemmaScope.sourcesCertified`, beside a table of the scope, whose
entries need none). The model's part asks nothing of the rules
that conclude `KD`: every node records the conclusions of its rule instance,
which the merges and the ordering moves read, and where the registry's
evidence does not say that only `irecv` and the deconstruction rules conclude
`KD` (`RegistryEvidence.kdFromOutputs`), `solvePremise` on a `KD` premise has a
case per rule that concludes it, as on any premise. So a registry with a rule
such as `[KU x] --> [KD x]` is in the model's part, and passes the checks of the
requirements of fresh names and of deconstruction before construction
(`Test/Checker/Chains.lean`). The seed
(`SeedScope`), which the tactics write in normal form before the search
(`Ctx.toNormal`, as Tamarin keeps every term of a constraint system in normal form),
so that it is in normal form (`SeedScope.normal`, which no check decides:
`Ctx.normal_toNormal`) and the checks below read it so: it has no constraint but
formulas, as `enterSeed` builds it, and
the last position the step case of an induction has (`Ctx.formulasAndLastB`), so
it records every step as a node, applies no destructor
(`Ctx.constructorOnlyB`), its universals are guarded by actions other than the
built-in `Fresh` (`Ctx.guardedUniversalsB`; a guard `KU` is admitted, as Tamarin
admits any action as a guard, `formulaToGuarded` in
`Theory/Constraint/System/Guarded.hs`, so a sources lemma's step cases, whose
negated consequents have `∀ #k. ¬ KU(x) @ #k ∨ …`, are in),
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
one argument is outside), and its universals bind every binder at argument-wise
positions of the guard that binds it, in the order the saturation reads the guards
(`Ctx.guardsArgwiseB`, §6.2); with
the universals, Tamarin's guardedness, read on the seed. A lemma may write a term
another way than its normal form, such as `exp(exp('g', ~x), one)` for
`'g'^~x`, or a product's factors in another order than the carrier's: its seed
in normal form is what the search starts from and what the checks read
(`Test/Search/SeedNormalForm.lean`). The scope asks the same
guards of the source table's starts (each entry's seeds in front of its goal). For the statement about a lemma
(`LemmaScope`), the seed's part is four checks the kernel decides on the
lemma and its reused lemmas: the lemma is closed, the context `certify`
searches from (the seed with the reused lemmas seeded into it, in normal form)
passes the checks above, the one on names included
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
time equation of it to one, and its slot is an observation's; the statements
no longer need it, a negated action at a slot nothing guards holding on the
dummy `fr` its class gets in the trace. Guardedness
implies none of the other three: closedness is another of Tamarin's checks,
the evaluator reads a variable of an action at an argument-wise position only,
and the seed's part refuses a guard of the built-in `Fresh`, which Tamarin does
not have. Of the lemmas
of the tests and the examples, the one `certify` is given that is not guarded,
`All a #i. Act(a)@#i ==> not (Ex y. not (Other(y)@#i))`
(`Test/Semantics/GuardedEqualities.lean`), was outside already: the evaluator
does not decide its negation. `certify` evaluates these conditions on the lemma
and on the context it searches from before it searches, and warns of a lemma
that fails one, with the condition and where it fails; a search that then ends
without a verdict at a leaf with no move points back to the warning in its
report (`Search.certifyScopeIssues`, `Engine/Search/ScopeWarning.lean`; each
step case of `certify by_induction` is checked as `CasesScope` asks). The
tests pin every such warning, so the pins list the lemmas of the tests outside
these conditions; the examples have none. The criteria
(`CriteriaScope`): the built-in criteria (`Builtin.criteria`, §8) with
its forbidden patterns, as the data the search runs with, and a search that substitutes a
context's definitions as soon as it has them
(`CriteriaData.eagerSubstitution`), as `certify` does by default for every
model. This last condition is on the tool's configuration, not on a model: it
excludes only the search with `set_option tamalean.certifySubstitution false`,
which is there for measurements.
MinimalPSK's model and criteria are in it, with the
instances the frontend registers for its derived default sources; the seed of
its nonce secrecy is in it, and in the scope of the statement about the
lemma.

Before, the criteria's part named the built-in criteria of that time,
which took fresh names and deconstruction before construction as options (since
deleted). Every model of that
scope is in this one (`CriteriaScope.of_checks`: the built-in criteria's requirements follow
from the checks those criteria took, `DeconstructionFirst.okB` with the carrier's
roots law and fresh names' construction check), with two conditions added. The
registry is the default attacker followed by protocol rules (`ProtocolSplit`):
every registry of the frontend is, and a registry built by hand with another
attacker rule is not, such as `withLeak` in `Tamalean/Test/Checker/Chains.lean`
(an attacker rule `[KU x] --> [KD x]`), which is in the model's part of the
scope and passed both old checks, and now leaves the statements. And the
carrier records no commutative symbol, which `CriteriaScope.of_checks` takes as
a hypothesis of its own: the requirements it builds from the checks read it.
The model's part of the scope does not ask it: no proof
of the statements reads the carrier's commutative symbols. Every model the
frontend builds over a structural carrier meets the hypothesis: a structural
carrier cannot record a constructor as commutative, and no carrier in the
repository records a destructor as commutative. So the commutative criterion's
elimination never applies to such a model; no operator is known for which a
commutative destructor would be useful. A rule
that destructs its own `KD` premise (`[KD x, KU k] --> [KD x]`) stays in: normal
deduction's check of the rules that read `KD` takes it (`NormalDeduction.readerOkB`).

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
instance, the term an equation of a group is solved for (`solveFor`) and the two
sides of a split by the variants of an equation, which must pass the shape tests
of the scope (`Reduction.dataPasses`, `ShapeTest.scope`: no destructor, every
symbol at its arity, no public name with a prime). The
checker does not refuse other data, and a plan with them is sound; its leaves
are just outside the statements. The search skips such moves (`acceptedMoves`,
`Reduction.dataChecked`, the first two tests, each on its own; its generators that supply data test them, the
saturation's bindings, the solution of an equation in a group and the sides of
a split by variants, so the filter drops nothing they propose), which no lemma
of the tests and examples proposes. The invariant is what the
solved check rests on: the check does not test what it gives. It is the central
list of the invariants the search maintains: one structure with one documented
field per invariant (`Invariant`, `Core/Search/Invariants.lean`), filled in one
place (`Reached.invariant`), whose readers take its fields. The table below has
one row per field, and `Test/Search/Completeness.lean` pins their number, 15,
so that the list and the structure cannot drift apart. Every field is proved by
induction over `Reached`, from the scope. All but one rest on a framework: every
case of every reduction is described once as pieces in front of its context,
each with the data the checker built it from
(`Core/Search/Invariant/Decompositions.lean`), so that an invariant gives one
obligation per kind of piece that writes a kind of constraint it constrains
(its category), and every other piece keeps it for free
(`Core/Search/Invariant/Pieces.lean`): the split of an equation by the variants of
a table puts a variant's equations and normal-form conditions in front, and the
normal-form condition of a construction one condition (`Piece.normal`), and the
split of two atoms of a group equation their equations or their negated
equation (`splitGroupAtoms_decomposition`); the
substitution of a definition, which rewrites the whole context, has one
obligation, free for an invariant that reads only the context's graph; and the
reductions of an equational theory that drop a constraint and put in front what
implies it
(`solveFor`, `defVariants`, `sortVariants`, and the naming of a sorted group
term, `nameTerm`) are replacements (`Replaced`,
`Core/Search/Invariant/Replacements.lean`), with one obligation, free for an
invariant that reads no equation and no sort condition of its context
(`LocalInv.replaces_of_frame`). A replacement drops only equations and sort
conditions, adds only equations, sort conditions and normal-form conditions
that pass the shape tests where the context does, gives a sort condition it
drops the normal form of one it keeps or adds under every solution of its
equations, and implies what it drops under every solution of its equations and
on every trace: `solveFor` by the
group's law, `nameTerm` by the equation of the term with its new metavariable,
and a variant's case where the table says what the application is
(`TableLaws`). So no move of a group is outside the framework. These fourteen run as
one conjunction, in one run of the generic theorem (`Reached.invariantOn`): the
shape tests first, since the rewrite obligation of a conjunct may read them
(`LocalInv.RewritesWhere`). The substitution and the replacements keep every
invariant for every carrier (`Invariant.rewrites`, `Invariant.replaces`). The
checker writes what a case adds, and what a substitution changes, in normal form
(`Supply.case`, `Constraint.substituteNormal`), as Tamarin keeps the terms of its
constraint systems normal (`substSystem`,
`Theory/Constraint/Solver/Reduction.hs`): so a case is the case of its pieces or
of the substitution with each constraint as it is or in normal form
(`Respelled`), and every invariant is kept so, for every carrier
(`Invariant.respells`, `Core/Search/Invariant/Respelled.lean`). The normal form
keeps a constraint's kind and the graph, the value of every term modulo the
theory, which the side conditions, actions, edges and logged `KU` premises are
stated over, the shape tests, and, of a formula, its skeleton and where its atoms
mention the bound variables, which is all the check and the witness evaluator
read of a quantifier (`sim_toNormal`, `esim_toNormal`). No context need be in
normal form. That
no formula says that no step lies between two slots (`noAdjacency`) has no
obligations of its own:
the run proves the formulas decided without such statements (the witness
evaluator decides none, so neither the seed nor a source table's goal of the
scope has one), which gives it with `decidedFormulas`. A case of a graph source
renames its leaf into the using context, which has the source's goal, so the
run asks every case of every graph source to keep the invariant with the goal
behind it (`GraphSource.KeepsInvariant`). A source table's leaves are contexts
the checker reaches from the entries' starts (their seeds in front of their
goals), so the same run gives them the invariant, and their cases, which leave
the seeds out, keep it too: no field reads a formula that is no atom
(`Invariant.readsNoFormula`, `Invariant.of_keepsButFormulas`), and no seed is an
atom (`SourceEntry.seedsNoAtomB`) (`TableScope.invariant`). The table's entries
keep it as graph sources (`TableScope.keepsInvariant`).
A premise source's goal is a node, which
does not keep the invariant by itself: its actions are observed nowhere and its
side conditions are recorded nowhere. So the run asks each case of a premise
source to keep the invariant with the goal's side conditions and actions behind
it (`GraphSource.PremiseKeepsInvariant`), and a case renamed into a using
context that has the goal's node keeps it there, a part of the goal's body that
makes a constraint good being replaced by what the using context records for the
node it has, up to every solution of its equations, and written in normal form
like every other case, which keeps it (`Invariant.respells`), for every carrier
(`PremiseImported.invariant`, in one run of the generic theorem with premise
sources, `Reached.holdsP`, `Reached.invariantInScope`).
A premise table's leaves with that body behind them are contexts the checker
reaches from the goal with the body (the kernel checks the entry's plan a second
time from there, `SourceEntry.premiseScopeB`), so the same run gives them the
invariant (`PremiseTableScope.premiseKeepsInvariant`).

| Field | Meaning | Category | Pieces with an obligation | Rests on |
|---|---|---|---|---|
| `shape` | every pattern, fact, action and rule passes the shape tests of the scope (`ShapeTest.scope`): no destructor, every application at its symbol's arity, no public name with a prime | every category with a pattern | every piece that writes a pattern, and the substitution, proved once for every test | the rules pass the tests (`ModelScope.rules`, `ModelScope.names`, `ModelScope.sides`); the data of every step pass them; the seed's checks |
| `nodesOfRegistry` | every node is of a rule of the registry | nodes | a step, a recorded step, a `coerce`, a case of a graph source | the attacker's rules in the registry (`ModelScope.attacker`) |
| `takersCover` | every node has an instance that covers its rule's parameters | nodes | a step, a recorded step, a `coerce`, a case of a graph source; the substitution | |
| `sidesRecorded` | every node's side conditions are recorded as sort conditions, each on a pattern to which every solution of the equations modulo the theory gives the normal form of the parameter's pattern; at a leaf that passes the condition on equations, over a structural carrier, the two are one after the definitions (`SelfSided.sidesRecorded`) | nodes | a step, a recorded step, a `coerce`, a case of a graph source; the substitution; a replacement, which drops a sort condition only for one that every solution gives the same normal form, as `sortVariants` does with the condition on a variant's result (`ReplaceFits.sortsKept`) | side conditions on variables (`ModelScope.sides`) |
| `actionsUnified` | every node's action is observed at its slot, as an action to which every solution of the equations modulo the theory gives its normal form | nodes | with the edges, one invariant: a step, a recorded step, a `coerce`, an edge, a case of a graph source; the substitution | |
| `edgesUnified` | every edge joins two facts to which every solution of the equations modulo the theory gives one normal form | edges | with the actions | |
| `kuPremisesLogged` | for every `KU` premise of a node, an action observed at a slot ordered before the node (by an ordering, an edge or a chain) to which every solution of the equations modulo the theory gives the normal form of the premise's `KU`, from which the trace read off a leaf supplies the premise | nodes | a step and a recorded step (their node's `KU` premises, and those of the `isend` exploiting an `In` premise), a `coerce` (it has none), a case of a graph source; the substitution | the evidence that every rule concluding a `KU` logs it, the search's on a model of the scope (`ModelScope.kuLogged`) and a source table's (`TableScope.checked`) |
| `normalConditions` | every normal-form condition is on an application whose arguments have normal-form instances under normal values, over a carrier with a table of variants or a group (`Constraint.normalShapedB`); so none over a carrier with neither (`NormalConditions.noNormalForm`) | normal forms | a variant's case (the table's normal-form patterns are such applications, `TableLaws.normalApplied`, and a split instantiates them with such patterns); a construction node, marked only with a table or a group; a case of a graph source, renamed as the check at the use admits (`Constraint.renameSafe`); the substitution, which rewrites a condition only by such a pattern; a replacement, whose conditions are a variant's | the tables' law `TableLaws.normalApplied`, which the frontend decides with the shape check (`GTheory.variantsShapedB`); the conditions of a source table's goals (`TableScope.normalConditions`) |
| `chainStarts` | every chain starts at a node of `irecv` or of a deconstruction rule | chains | a chain, a case of a graph source | |
| `chainsAtKD` | every chain runs between positions of its nodes that carry `KD` | chains | a chain, a case of a graph source | |
| `followed` | every node whose rule logs no action, and reads or concludes a `KD`, has an edge or a chain from its slot: the checker adds such a step for a premise, with the edge into it, or as the start of a chain. Its readers look only at a `KD` a step reads or concludes, and a protocol rule does neither, so a source may add the step of a protocol rule that logs nothing with nothing after it, as the exposure analysis does with the step that took the name (`Alice_send` in `dh.spthy`) | nodes | a step and a recorded step (which say what their case adds with them), a `coerce` (it logs an action), a case of a graph source | |
| `guardedUniversals` | every universal is guarded by actions other than the built-in `Fresh`, or states that no step lies between two slots | formulas | a part, an opened existential, an instance, a case of a graph source; the substitution | the seed (`SeedScope.guarded`) |
| `guardsArgwise` | every guarded universal binds each binder, in the guard that binds it in the order the saturation reads the guards, below no symbol at which the carrier is not argument-wise (`Guarded.argwiseB`) | formulas | the same, run with the check's reading of universals | the seed and the table's starts (`SeedScope.guardsArgwise`, `TableScope.guardsArgwise`) |
| `decidedFormulas` | every formula is one the witness evaluator decides, or states that no step lies between two slots | formulas | the same | the seed and the table's starts (`SeedScope.guardedExistentials`, `SeedScope.decidedUniversals`, `TableScope.decided`) |
| `noAdjacency` | no formula says that no step lies between two slots (`∀#k. ¬(#a < #k) ∨ ¬(#k < #b)`, `adjEdges`), so that the trace read off a leaf keeps every such statement of the leaf, whatever its order | formulas | none of its own: the run proves the formulas decided without such statements, which gives this field with `decidedFormulas` | what `decidedFormulas` rests on: the witness evaluator decides no such statement, so the seed and the table's starts have none |
| `bindersOccur` | every binder of a formula occurs in its body | formulas | the same | the seed and the table's starts (`SeedScope.bindersOccur`, `TableScope.binders`) |

The shape tests read one leaf, or one application by its symbol and number of
arguments, at a time, so that one development keeps every such test
(`Core/Search/Invariant/Shape.lean`: substitution, matching, unification, the
context's definitions and the instances of rules and formulas keep it, the
rules pass it, `Reached` follows only the reductions whose data pass it, and the
source table's leaves keep it); the tests are three: no
destructor, so that every pattern is a normal form over a structural carrier; no
public name with a prime, so that the names the construction gives the variables
a solved leaf leaves open, `A'`, `B'`, …, are faithful (the search's moves pass
this test at a context that passes it, which every context the checker reaches
does, `SearchNamesUnprimed.of_scope`, since the search builds its data from the
context and from normal forms of its patterns, which have no such name over a
carrier with the shape law, `GTheory.ShapeLaw`); and every application at its
symbol's arity, so that two applications of one symbol have one number of
arguments (the search's filter tests it, with the first, of every datum,
`Reduction.dataChecked`; a carrier's law that its normal forms keep each symbol's
arity, which the code's normalizers keep by rebuilding binary applications, is
not stated, and the shape law does not need it). The shape law says that
normalizing a term without a destructor and a public name with a prime gives
one, and that the operations of the carrier's groups are no destructors. A
structural carrier without groups has it (`GTheory.ShapeLaw.of_structural`), and
so has the carrier the frontend builds over a rewrite theory, one application at
a time (`NormShapeStep`, `Core/Theory/ShapeLaw.lean`): a composable builtin whose
own symbols are no destructors (Diffie–Hellman, xor, multiset union, or none),
and the layer of the model's equations: its destructor equations, whose heads are
destructors, and its ground equations, whose right-hand sides are public names
without a prime or nullary constructors (`RTheory.withDestructors_shapeLaw`, whose
test on a ground right-hand side is `GTermPattern.rhsKept`).
The invariants of formulas give
one test per formula (`LocalInv.ofFormulas`), and four facts of it: a conjunct
and a disjunct pass it, so does the body of an existential, a capture-free
substitution keeps it, and so does the residual of an instance, whose
substitution renames the binders apart first where one would capture.
#248 stated `takersCover` for the nodes that take a fresh name only, since a
query could apply `f` to fewer arguments than its arity; the name is its. The
edges and the actions are stated over the solutions
of the equations modulo the carrier's theory (`Unifies`: every solution gives
the two sides of every equation one normal form), and not after the context's
definitions: those change as the context
grows, and an edge's two facts need not be equal after them on a context no
closer closes (where the context defines `?x` as `f(?w)`, `solvePremise` at a
premise `F(?x)` by a rule concluding `F(f(z))` records `f(?z') = ?x`, which the
definitions do not take, and joins `F(f(?z'))` with `F(f(?w))`, until the
search decomposes the equation). Every solution solves `f(?z') = ?x` and
`?x = f(?w)`, so it gives the two facts one normal form; a solution does not see
the context's definitions, whatever they are; and at a leaf that passes the
solved check's condition on equations, the resolution by the definitions is a
solution, for every carrier (`SolvedForm.unifies_resolve`), so that the two
facts of every edge, and every action and its observation, have one normal form
after the definitions under every valuation, as the construction reads them
(`SolvedForm.edgesJoin_of_edgesUnified`,
`SolvedForm.actionsObserved_of_actionsUnified`); over a carrier that commutes
with every constructor, two such facts without destructors are one
(`SolvedForm.resFact_eq_of_factsUnified`). Normal forms are compared, not
patterns: writing a constraint in normal form, or rewriting an observation along
an equation (`rewriteObserved`), changes a pattern and keeps its normal form, for
every carrier. Under signing, the observation
`Accepted(?0, verify(sign(?0, ?1), ?0, pk(?1)))` is written `Accepted(?0, true)`,
and the node's action stays as it is, of the same normal form. Two patterns with
one value under every valuation are one (`GTermPattern.eq_of_eval_eq`): a closed
term has one spelling, the pattern of
its names and applications (`GTerm.toPattern`). A realization of a reached context
realizes the seed (`Reached.holds_seed`): every case puts pieces in front of its
context, or says what it says. This relates two contexts, so it is no field.

**What the statements take of the carrier: its certificate** (`CarrierCertificate`,
`Core/Search/Completeness.lean`). The scope asks nothing of the carrier (`ModelScope`); the
statements take its certificate beside the scope (a field of `LemmaScope` and `CasesScope`, an
argument of the statements from a seed). It holds six laws the frontend proves for every
model (`TableLaws`, `SearchFacts`, `Normalization.Generic`, `GTheory.NamesKept`,
`GTheory.TableHeadsKept`, `GTheory.TableHeadsTabled`) and the gaps (`CarrierGaps`, below):
each the conclusion that a step of the proofs draws from a fact of the carrier that holds on a
structural carrier and is false over Diffie–Hellman, stated for any carrier. A structural carrier
without a table of variants or a group, argument-wise at every constructor, has it from the
proofs (`CarrierCertificate.of_structural`), whatever its rules, so no statement is weaker than
before; WireGuard's carrier
has it modulo the gaps, and the statements apply to WireGuard's lemmas
(`Examples/WireGuard/Completeness.lean`). That the contexts the checker reaches keep the
invariant, have no last position where the seed has none, and realize the seed is no gap: it holds
on every carrier whose tables of variants have their laws (`CarrierCertificate.invariant`,
`CarrierCertificate.noLast`, `CarrierCertificate.seedRealized`, from `TableLaws`). Nor is a pending
ordering of a `KD` before a `KU` (`movesAt_unordered`): the checker writes the `coerce` the move adds
in normal form, the `coerce` of the pattern's normal form over a carrier with equations at its
constructors (`coerce_toNormal`), and the generator reads a `coerce` there as the move's pattern,
since where the search has no other move, eager substitution leaves the logged `KU` as the
definitions resolve them (`logged_resolved_of_eager`). Nor is a `KD` of a message variable
(`movesAt_kdOfVariable`): the walk behind it follows the variable through the normal forms of the
facts the leaf links (`VariableWalk`, `Carries`), which are one modulo the theory, not one pattern;
a conclusion carries the variable only through a subterm a premise keeps
(`GRuleRegistry.argwiseGroundedB`, which fresh names ask of the model), since normalizing a term
without destructors invents no name (`GTheory.NamesKept`, a law of the certificate the frontend
proves for every model whose equations mention no name, `RTheory.withDestructors_namesKept`); and
the walk reads nothing of the rules that read `KD`, so Diffie–Hellman's deconstructions, which
read the `KD` of a variable, are in. Where a node concludes the `KD` of the variable only modulo
the theory (`d_exp_0` reading `KD(x)` and concluding `KD(x^one)`), the ordering move is not
proposed, and the walk goes on at the node's own premise `KD(x)`, at an earlier class.
Nor is most of a reducible normal-form condition (`reducible_residual`): such a condition is
reducible at its root only, and the carrier's covering law (`SymbolVariants.Cover`, a law of every
carrier) gives a case of the symbol's table that rewrites the application at the check's values;
the case's argument patterns are normal forms at its values (`TableLaws.argsNormal`), so they are
the check's values of the arguments. Where the case matches the resolved arguments as they stand
(`ResolvedCase`), as it does wherever the definitions resolve the arguments to terms in normal form
under the check's names, and wherever every argument pattern of the table's cases is at heads where
the carrier keeps a normal application under renaming (`ResolvedCase.of_headsKept`: the case of a
tower of exponentiations matches `exp('g', ?0)` and `?3·~4`, which the check's names read as
`~4·?3`), the closer of irreducible applications reads the case off the resolved arguments
(`rewritingVariant`);
where a normal-form pattern of the case reads an argument no condition marks, the search evaluates
that argument's definition by the variants of its symbol (`acceptedMoves_ne_nil_of_unevaluated`),
or substitutes it (`noMove_not_pending`, `pending_of_unequated`). Every normal-form condition of a
leaf the search reaches is `irreducible` at the head of a normal-form pattern of a table, which a
split by variants writes, or at a head a graph source brings of its own
(`OpenReachable.normalOrigins`, `GraphSource.BringsHead`); the entries of a source table and of a
table of premise goals bring none (`SourceEntry.not_bringsHead_of_checks`,
`PremiseTableScope.not_bringsHead`). Where the search substitutes definitions, no substitution is
pending at a leaf without a move, so a metavariable of the condition is undefined or defined by a
term whose instances need not be normal forms, whose own metavariables are undefined; a sorted
metavariable defined by an application, which the search keeps as it stands, has a sort condition
the leaf does not meet, a residual case of `sort` (`sort_residual_of_unmet`).
The gap keeps the residual cases (`ReducibleResidual`, `SubstitutedResidual`); over WireGuard's
data only the last two occur (`reducibleResidual_substituted`).
Nor is a fresh name nodes of two classes take (`movesAt_freshTwice`): every context the checker
reaches from a seed in normal form is in normal form (`Reached.normal`, through the invariant
framework's account of a case, `ReductionCase.normal`), the tactics write the seed in normal form
before the search (`Ctx.toNormal`, `SeedScope.normal`), and every `Fr` takes a name or a variable
(`ModelScope.frTakesAtom`), so the nodes of a leaf take fresh names in normal form
(`freshTakenNormal_of_normal`), which the check and the search then compare alike. Nor is a
formula the leaf has not opened (`movesAt_unopened`): the leaf is in normal form, so the opening of
a conjunction, a disjunction or an existential of a time point over an atom at it progresses; the
opening of an existential of a message adds its instance in normal form, which mentions the new
variable where the witness evaluator's guard of the bound variable is at an argument-wise path of
an atom (`mem_termMetas_toNormal_of_argwiseIn`), since the carrier normalizes such a path
argument by argument; and where the guards are empty, every disjunct of the body has `⊥` as a
conjunct (`NNFFormula.falsish`), and a false formula of the leaf has a move
(`acceptedMoves_ne_nil_of_falsish`).

The normal-form conditions of the built trace are proved over every carrier, modulo one property
of the carrier at the conditions' heads. The check accepts a condition at its own values, the
leaf's variables read as fresh atoms in their order; the construction gives them other names
(`SolvedForm.openNames`), primed public names to those the leaf sorts public, which the order of a
product's factors puts after every fresh name. No choice of the construction's names can follow
the check's order, since every public name comes after every fresh one, so the realization reads
that renaming the arguments of a normal application, and normalizing them again, keeps it normal
(`Normalization.RenamingKeeps`; up to the arrangement of AC factors for `irreducibleAC`). At an
argument-wise symbol it holds (`Normalization.RenamingKeeps.of_argwise`); at `mult`, with the
identity, it does not (kernel example in `Examples/WireGuard/Completeness.lean`). The law holds at
the heads of the tables' normal-form patterns over every carrier the frontend builds, a certificate
law (`GTheory.TableHeadsKept`, `{registry}_tableHeads`): at Diffie–Hellman's `exp`
(`DHGroup.withDestructors_renamingKeeps_exp`: a renamed normal base is no exponentiation, since a
renamed normal product keeps its coefficients and so never becomes a single atom) and at every head
of a rule of the model's equations (`RTheory.withDestructors_renamingKeeps_rule`: a match of the
renamed arguments renames back to one of the arguments). The conditions of a leaf the search
reaches are at those heads (`OpenReachable.normalHeadsKept`): a split by variants writes them
there, and the search marks a construction node only in a plan that closes the leaf
(`SearchUnmarked.unm_of_mem_acceptedMoves`), where the graph sources' cases bring their conditions
at such heads or at their goals' (`GraphSource.HeadsKept`). Every entry of a source table or of a
table of premise goals of the scope does, by its certificate (`TableScope.headsKept`,
`PremiseTableScope.headsKept`, from `SourceEntry.headsKept_of_checks`): the plan checker accepts the
marking of a construction node only where every leaf below it is closed by a reflected closer
(`LeafPlan.closesAll`; Tamarin stores no such condition in a constraint system either, and checks
its normal-form condition N1 as a contradiction, `hasNonNormalTerms` in
`Theory/Constraint/Solver/Contradictions.hs`), so an entry's cases, leaves of its plan, are reached
without a marking (`checkLeafPlan_reachedUnmarked`). Every other source the scope admits proves it
as an obligation of the scope, over a carrier with the certificate's `tables` and `heads`
(`GraphSource.KeepsInvariant.headsKept`, `GraphSource.PremiseKeepsInvariant.headsKept`), since a
source whose case had `irreducible mult(?0, ?1)` would let a solved leaf carry a condition the
built trace fails. A source whose cases bring no normal-form condition proves it whatever the
carrier: a source that gives no case (`GraphSource.KeepsInvariant.of_noCases`), and the
exposure analysis, whose cases are built of
parts, none of which writes such a condition (`GraphSource.KeepsInvariant.ofParts`). So the
normal-form conditions of the built trace need nothing beyond the certificate's laws and the scope.

`dh.spthy`'s carrier has WireGuard's shape (Diffie–Hellman, a layer of destructor equations,
one ground equation at `verify` and `true`), and the residual cases it reaches are WireGuard's,
each with its kernel-checked example on that carrier (`Tamalean/Examples/DH/Completeness.lean`).

| Gap (`CarrierGaps`) | Conclusion | Fact its proof reads today, and WireGuard's counterexample | Gap-map row |
|---|---|---|---|
| `realized` | the trace read off a solved leaf realizes it at a residual case (`RealizedResidual`), normal-form conditions included; elsewhere it is proved over every carrier with the certificate's laws (`CarrierCertificate.builtRealized`, `BuiltFromSolved.realized`), and that it is valid, generates each fresh name once and meets the criteria's checks over every carrier (`BuiltFromSolved.traced`) | the residual cases: `laws`, a carrier without the construction laws (a hand-written carrier whose normal form of `h(~0)` is `fst(~0)`; every carrier the frontend builds has them); `split`, criteria whose data split a head at which the carrier is not argument-wise (data written by hand with `exp` among their transparent heads; the criteria's own data never do). Over the scope with the built-in criteria neither occurs (`CriteriaScope.not_realizedResidual`), and so on WireGuard. The proof reads neither `TermFacts.constructorsNormal` nor `TermFacts.argwise`: `SolvedPre` reads only genericity, the saturation's matches compare normal forms modulo the theory (for universals that bind each binder at argument-wise positions of its guard, `SeedScope.guardsArgwise`, §6.2; the saturation matches a universal with its binders renamed apart from every variable of the leaf, `Guarded.apart`, so no binder it matches is one, `bindersApart_apart`), the supply of the classes without a node compares normal forms as the merges do (`GTheory.NamesKept`, the construction laws, `SplitArgwise`), and the normal-form conditions read the certificate's `heads` and the scope's `GraphSource.HeadsKept` (`OpenReachable.normalHeadsKept`) | 12, 13, 16, 17 |
| `equation` | … with an equation it does not satisfy that is a residual case (`EquationResidual`): elsewhere, over every carrier with the certificate's laws, the search substitutes the definitions every equation that fails reads, or a sorted metavariable's unmet sort condition has a move or a closer (`resolved_or_sortedUnmet`, `sort_residual_of_unmet`); the decomposition of the smallest equation that fails is a move or a closer closes the leaf at argument-wise heads (`equation_of_noMove`); and over a carrier with ground equations over a base (`GroundHeads`, which the frontend proves for every layer of a model's equations over free constructors or Diffie–Hellman), the moves and closers at a rule head and a right-hand side's head answer it (`groundEquation_of_noMove`); a side an irreducible pattern denotes only modulo the theory is a residual case of the normal-form conditions at that pattern, since where the check reads its condition as a normal form and no substitution is pending, renaming the check's names back keeps the application normal at its head (`OpenReachable.normalHeadsKept`), so the pattern after the definitions is an open normal form, which it is not (`CoveredModulo.substitutedResidual`) (`equation_residual`) | the residual cases: `sorted`, a side with a sorted metavariable defined by an application whose sort condition is a residual case of `sort` (`isFresh(?2)` with `?0·?0·?1·?1·?1 = ?2`); `base`, in every description of the carrier by `GroundHeads`, an equation at one of the base's heads (on WireGuard: `exp`, `mult`, `inv`, `one`, `DH-neutral`, `equationResidual_cases`; a carrier whose normalization makes a pattern without destructors larger has no description, and every equation is here); `ground`, a case the moves and closers at the ground heads leave (`GroundResidual`: a side the path split already, a metavariable below a ground head the search does not split and below a head that is neither argument-wise nor an application the leaf marks irreducible, `?0 = verify(?1, ?2, exp(?0, ?3), ?4)` with only `verify(…)` irreducible; no longer `?0 = verify(?1, ?2, <?0, ?3>, ?4)` with `verify(…)` irreducible, which the occurs check closes); `coveredModulo`, a side an irreducible pattern denotes only modulo the theory (`CoveredModulo`), where the definitions resolve the irreducible pattern to no open normal form (the side is one, `eqSidesNormal_of_normal`, and two open normal forms equal modulo the theory are one pattern) and the normal-form conditions leave a residual case (`SubstitutedResidual`: a sorted metavariable whose sort condition is a residual case of `sort`, or `unnormal`); no longer `?2 = exp(?3, ?4)` with an unsorted `?3 = exp(?5, inv(?4))` below the irreducible pattern, where the substitution of `?3`'s definition is a move. A WireGuard or `dh.spthy` leaf whose equations fail only at `verify`, `true` or argument-wise heads is in the gap only at a case of `ground` or of the sort conditions (`coveredModulo` there is one of `sort`, as `unnormal` does not occur, `tablesHeadsKept` in both models' completeness files) | 13, 14, 17 |
| `sort` | … with a sort condition it does not meet that is a residual case (`SortResidual`): elsewhere, over every carrier with the certificate's laws, the condition is one the leaf records (`sidesRecorded_of_eager`), and a closer closes the leaf (at an argument-wise head, a constant, a symbol whose table has a head in every case, an application a normal-form condition marks) or the search has a move (the evaluation by a table's variants, of the condition or of the sorted metavariable's definition; the decomposition of an equation between argument-wise applications that hides such a definition, at every step, as Tamarin's unification splits an equation between pairs; the naming of a group term) (`sort_residual`, `SortProgress.lean`, `PairProgress.lean`) | the residual cases: a sorted metavariable defined by a group term the search does not solve (`GroupUnsolved`): where the definition is an equation of the leaf with an unsorted metavariable of coefficient `±1`, the search's solution is a move, which the checker accepts since the carrier's group law (`SymbolGroup.Law`) states that the group is commutative and associative modulo the normalizer (`acceptedMoves_ne_nil_of_groupSolution`); left are a definition read off another equation (`isFresh(?x)` with `<?x, ?c> = <?a·?b, ?d>`: the search decomposes an equation between pairs only where it hides a definition by a symbol with a table the search splits on, `hidesDefinition`, and a group's symbol has none), a group off the arities 2 and 1 (none on WireGuard, decided by the kernel), and an equation without such a metavariable (`isFresh(?2)` with `?0·?0·?1·?1·?1 = ?2`, which has no move); a head with arguments with neither a table nor a group, of which WireGuard's carrier has none (decided by the kernel) | 13, 14 |
| `reducible` | … with a reducible normal-form condition that is a residual case (`ReducibleResidual`): elsewhere, over every carrier with the certificate's laws, the closer of irreducible applications closes the leaf, the search evaluates a definition, or a substitution is pending (`reducible_residual`) | the residual cases: `ac`, a condition up to the arrangement of AC factors that a graph source brings of its own (a source whose case has `irreducibleAC (?0·?1)`, with `?1` defined as `inv(?0)`); `untabled`, a condition at a symbol without a table at its arity brought by a graph source (`irreducible (inv(?0))` with `?0` defined as `inv(?1)`): the head of a table's normal-form pattern has a table, a law of the certificate that every carrier the frontend builds has by construction (`GTheory.TableHeadsTabled`); `sorted`, a sorted metavariable of the condition or of a definition of one of its metavariables, defined by an application the search keeps as it stands, whose sort condition is a residual case of `sort` (`irreducible (exp(?2, ?6))` with `isFresh(?2)` and `?0·?0·?1·?1·?1 = ?2`); `unnormal`, with the definitions substituted, an argument whose resolution, read with the check's names, is no normal form, as a product the checker wrote in normal form whose factors the check's names order otherwise, at a table with an argument pattern not at heads where the carrier keeps a normal application under renaming (`headsKept`: nullary symbols, symbols at which the carrier is argument-wise, heads of the tables' normal-form patterns), where no case of the table that the check's values take matches the resolved arguments as they stand (`ResolvedCase`): a case whose argument pattern reads the order of a product's factors, such as `inv(?0)·?1`. Where every argument pattern is at such heads, the case the check's values take matches (`ResolvedCase.of_headsKept`), as the case of a tower matches `?2 = ?3·~4`, read as `~4·?3`, in `irreducible (exp(?1, ?2))` with `irreducible (exp('g', ?0))` and `?1 = exp('g', ?0)`. No entry of a source table or of a table of premise goals brings a condition of its own, so where the data's graph sources are such entries, as the frontend registers a model's tables, only `sorted` and `unnormal` occur (`ReducibleResidual.substituted_of_tables`), and only `sorted` where every argument pattern of the tables is at such heads (`SubstitutedResidual.sortResidual_of_headsKept`), as on WireGuard and `dh.spthy` (`reducibleResidual_sort` in both completeness files) | 12, 13, 17 |
| `trace` | no open leaf that is a residual case (`TraceResidual`) fails only the trace check: elsewhere, over every carrier with the certificate's laws, at a leaf without a move the trace read off the leaf replays, generates each fresh name once and fails only the criteria (`trace_residual`, `OpenReachable.nonRedundantB_eq_false`), which it meets with the construction's facts, whatever the model's rules: the proof reads of them normal deduction's requirements, and with the construction's facts no rule deconstructs a theory's symbol (`OpenReachable.nonRedundantB_of_trace`, `SolvedForm.kd_reader_of_termFacts`) | the residual case, over a carrier without the construction's facts (`TermFacts`; WireGuard's: `exp(exp(g, ~0), one)` normalizes to `exp(g, ~0)`), at the one criterion that trace fails: `deconstructionFirst`, only a `KU` of a fresh name after its `KD` from a step that is no `coerce` (`nameCoercedPairB`), which is where Diffie–Hellman's deconstruction rules `d_exp_0`, `d_exp_1`, `d_mult_0`, `d_mult_1`, `d_inv_0` are (`d_exp_0` can read `KD(exp(exp(?y, ?c), inv(?c)))`, whose value is a fresh name, and conclude `KD(exp(?y, ?c))`). The rest of deconstruction before construction is no case, over the carrier's own laws (`SolvedLaid.deconstructionFirst_of_names`): no `KD` follows a `KU` of its term, as the orderings compare the two in normal form after the definitions; a construction after a deconstruction of an application at an argument-wise head that is not transparent is a `coerce`, as the logged `KU` of a leaf without a move is its own resolution and in normal form, with its value's head (`ku_h` after `irecv` of `h(~0, ~1)` on WireGuard is no case); a `KD` of a public name fails fresh names, which the trace meets; and a construction after a deconstruction of an application of a symbol at which the carrier is not argument-wise passes the criterion (`ku_exp` after `irecv` of `exp(~0, ~1)` on WireGuard), which asks for a `coerce` only where the carrier is argument-wise. It is not excluded on WireGuard. The `KD` merge is no case: the merges compare the nodes' conclusions `KD` after the definitions in normal form, and two of one value under the construction's names have one open normal form, by genericity (`OpenReachable.kdMerged_of_trace`, `SolvedLaid.normRes_eq_of_kd`); on WireGuard `irecv(?2)` and `irecv(?0)` with `?2` resolving to `exp(exp(?0, inv(?4)), ?4)` are merged. Fresh names are no case: the forbidden pattern of fresh names reads the premise that consumes a `KD` in open normal form after the definitions, and where the value has no fresh name, that normal form has none and the leaf sorts its variables public, since a name or a variable of it with a fresh value could be renamed apart without changing the normal form of the value, by genericity, which the carrier, inventing no name, does not allow (`OpenReachable.kdFreshNamed_of_trace`, `SolvedForm.normPat_freshFree_of_eval`); on WireGuard `coerce(?2)` with `?2` resolving to `exp(exp('g', ?4), inv(?4))` is closed. Pairing is no case: without the construction's facts the forbidden pattern of pairing reads every `coerce` premise of such a leaf with its value's head (`not_coerceCollapsed`), a variable premise in normal form after the definitions, an application premise as the checker writes it, in normal form, and as the definitions resolve it at a leaf without a move (`SolvedLaid.not_collapsed`), though on WireGuard `exp(<'a', 'b'>, one)` normalizes to `<'a', 'b'>` | 15, 16 |

**What the proofs of the certificate read of a structural carrier** (`CarrierFacts`). The proofs
of the gaps read the carrier through these facts (`CarrierFacts.of_structural`), and through that
it has no table of variants or group; every other proof takes the facts it uses. Each fact is a field of a structure of the place that
reads it, documented with its readers: the invariant's, which reads only the laws of the
tables of variants (`TableLaws`, `Core/Search/Invariant/Pieces.lean`), the search's
(`SearchFacts`,
`Core/Search/SearchConcrete.lean`), and those of terms that the moves and the criteria of the
trace read off a leaf read (`SolvedForm.TermFacts`, `Core/Search/SolvedFormSound.lean`). The
table has one row per fact, and `Test/Search/Completeness.lean` pins the number of fields of each
structure. A carrier the scope admits later must give these facts, or the proofs that read one
must change. Where a proof read the carrier for a law every carrier has, it reads that law
instead: normalization fixes names (`GTheory.atomsFixed`), as the sort conditions of the built
trace (`condB_of_sortMet`) and the closer of a sort condition (`leafCloses_of_sort`) read.
The frontend proves for every model, in the scope or not, the facts that hold of its carrier
whatever its builtin: the laws of its tables (`{registry}_tableLaws`), the shape law
(`{registry}_searchFacts`), genericity (`{registry}_generic`) and that normal forms invent no
name (`{registry}_namesKept`), as for WireGuard over
Diffie–Hellman with its ground equation (`Examples/WireGuard/Model.lean`). The other facts fail
over Diffie–Hellman: normalization does not commute with `exp`, and the argument-wise gate
refuses the group's symbols.

| Fact | Meaning | Read by | On a model of the scope |
|---|---|---|---|
| `TableLaws.sound` | every case of a table of variants says what the application is: at values that satisfy its side equations, the application of the symbol to its arguments has the normal form of its result (`SymbolVariants.Sound`) | a replacement by a variant's case implies the definition or the sort condition it replaces (`defVariants_replaced`, `sortVariants_replaced`) | no table; Diffie–Hellman's table of exponentiation has it (`Theories.DHGroup.expVariants_sound`), and so does every carrier of the frontend, a layer of the model's equations over its builtin, whose tables are consequences of the equations it decides (`TableLaws.of_soundModulo`, `RTheory.withDestructors_variants_soundModulo`) |
| `TableLaws.shaped` | every case of a table has the symbol's number of arguments, and patterns that pass the shape tests of the scope | what a split by variants and a replacement by a variant's case put in front passes the shape tests where the context does | no table |
| `TableLaws.argsNormal` | the argument patterns of every case have no fresh name, and each is a normal-form pattern of the case at a symbol where the carrier is not argument-wise and that has a table the search splits on, or has normal-form instances at normal values (`caseArgsB`) | the progress at a reducible normal-form condition: the values the covering law gives make the case's argument patterns the arguments themselves (`reducible_residual`) | no table; every carrier of the frontend, a layer of the model's equations over its builtin, by construction (`TablesArgsNormal.withDestructors`), where the builtin's tables have it as a theory states it (`RTheory.CaseArgs`: Diffie–Hellman's cases of `exp`, `exp(?0, ?1)`, `?0`, `one`, `DH-neutral`, `DHGroup.rtheory_caseArgs`; no table for xor, multiset union or no builtin) and the argument patterns of the ground equations are closed or mention no head of a ground right-hand side (`DestructorRules.groundArgsB`, which the kernel decides, reading no normalizer; `f(<true, x>) = true` fails it, and no carrier with that equation has the law) |
| `SearchFacts.shapes` | the carrier's shape law (`GTheory.ShapeLaw`): normalizing a term without a destructor and a public name with a prime gives one, and the operations of its groups are no destructors | the search's moves at a context that passes the shape tests supply data without a public name with a prime (`SearchFacts.dataPass`), so its leaves are contexts the checker reaches (`SearchNamesUnprimed.of_scope`) | a structural carrier without a group, which is the identity on terms without destructors (`GTheory.ShapeLaw.of_structural`) |
| `TermFacts.constructorsNormal` | normalization commutes with every constructor | the values of the trace read off a leaf that fails only the trace check are the construction's and the check's comparisons drop the normalizer: the criteria that trace meets (`SolvedPre.normTerm_eval`), but fresh names, which read the consuming premise's open normal form (`SolvedForm.normPat_freshFree_of_eval`); two observed `KU`s equal as open terms are one pattern (`SolvedPre.res_eq_of_eval`), which the criteria read; two facts without destructors of one normal form are one (`resFact_eq_of_factsUnified`). The realization of a solved leaf does not read it (`BuiltFromSolved.realized`): the saturation's matches compare normal forms modulo the theory (`matchRead_of_guardsObservedN`), and the replay of the classes without a node compares normal forms, as the merges do (`SolvedPre.classRep_eq_of_ku`, `SolvedPre.args_logged`), reading that the carrier invents no name (`GTheory.NamesKept`), has the construction laws, and is argument-wise at the heads the criteria split (`SplitArgwise`); nor do the rules, the replay and the fresh names of the trace read off a leaf that fails only the trace check, which read the same laws (`SolvedPre.rules_of`, `OpenReachable.nonRedundantB_eq_false`) | a structural carrier |
| `TermFacts.argwise` | the carrier's argument-wise gate admits every constructor | the criteria that the trace read off a leaf that fails only the trace check meets, and the moves of an equation, a sort condition and a fresh name two nodes take; the realization of a solved leaf, and the rules and the replay of the trace read off a leaf that fails only the trace check, read it only at the heads the criteria split (`SplitArgwise`), which the scope's criteria have over every carrier (`CriteriaScope.splitArgwise`) (over a carrier with ground equations, the cases of sort conditions and equations are stated without it, `GroundProgress.lean`, `GroundFailures.lean`; the progress statement reads those of equations, `equation_residual`, and reads the gate only at the heads of a description by `GroundHeads`) | a hypothesis of `CarrierCertificate.of_structural` |
| `TermFacts.generic` | the carrier is generic (`Normalization.Generic`): an injective renaming of fresh atoms into names two terms without destructors do not mention, fresh or public, reflects equality of their normal forms | the exactness of the check for the built trace: two patterns of a leaf the check does not equate have two values modulo the theory there (`evalT_ne_of_not_equated`), and two of one value are equal as open terms (`openEq_of_valuation_eq`, `actOpenEq_of_evalT_eq`, `SolvedPre.res_openEq_of_evalT`), so the disequations and the negated actions of the built trace hold, and the replay's fresh names are its own (`SolvedPre.not_taken`, `SolvedLaid.node_node`); on the roadmap's example, `¬(?x = ?y ⊕ ~a)` under xor holds on the trace whether `?x` and `?y` get fresh names or primed public ones | a carrier argument-wise at every constructor (`GTheory.generic_of_normArgwise`); under a theory, every rewrite theory whose equations mention no name (`ModuloTheory.generic`), which Diffie–Hellman's, xor's and multiset union's do not (`Test/Theories/Genericity.lean`) |

**The construction** (`Layout.lean`) reads the trace off the leaf's graph, and
cannot fail: every class of slots gets one step at a position of its own
(`SolvedForm.laidPos`, `SolvedForm.laidPos_inj`), and every slot the leaf names
its class's position (`SolvedForm.laidRealization_iv`, `BuiltFromSolved.timed`).
That the trace replays, generates each fresh name once, meets the criteria and
leaves no step between two slots the leaf says are adjacent is the solved
check's last condition (`SolvedForm.traceFailure`), decided on the trace; a leaf
that fails only it is none of the scope: the trace read off it replays,
generates each fresh name once, and meets the criteria
(`OpenReachable.nonRedundantB_eq_false`, `OpenReachable.nonRedundantB_of_trace`,
below).  The last of these holds on every
leaf of the scope, which says of no two slots that no step lies between them
(`Invariant.noAdjacency`), so the realization reads only the first three. The trace realizes the leaf's nodes,
whose conclusions are read off their rule instances, observed actions and sort conditions
(`BuiltFromSolved.holdsB`, `Tamalean/Core/Search/RealizationSound.lean`): the step of a class with a node is the
step of its first node (`SolvedForm.classStep`), one rule instance with every
other node of the class (the check's condition on classes and instances); the
step of a class without a node that observes a `KU` logs it, or the trace does
not replay (`SolvedForm.loggingStep`); and the check's conditions on equations
and sorts, classes and instances, the steps' instances and observed actions
relate the leaf's patterns to that step's values modulo the theory
(`normTerm_eval_eq_of_equated`). The leaf has no normal-form
condition (the invariant), and the two facts of each
of its edges are one on the trace (`BuiltFromSolved.edge_facts`, from
`SolvedForm.edgesJoin_of_edgesUnified`), the source's time point before the
target's (`BuiltFromSolved.edge_lt`): the layout's depth-first order of the
orderings of the leaf's expansion, which has the ordering of every edge and
chain, follows every ordering on a leaf the search leaves open, which has no
cycle of orderings, since `cyclicOrder` would close it
(`SolvedForm.layoutOrder_follows`, `Tamalean/Core/Search/LayoutSound.lean`). A
negated time equality holds: its two slots are two classes, since
`slotEqClash` would close the leaf, and two classes have two positions. A
negated action at a class with neither a node nor an observed action holds on
the dummy `fr` of the class, whose name is above every name of the leaf's
values (`SolvedForm.dummyStep`, `SolvedForm.dummyBase`). A guarded universal of
a solved leaf holds on the trace at every value of its binders at which the
saturation reads a match (`SolvedForm.MatchRead`,
`SolvedForm.SolvedBuilt.evalT_universal`,
`Tamalean/Core/Search/UniversalsHold.lean`): the solved check finds the
saturation proposing nothing there, so the instance is not useful
(`SolvedForm.usefulInstance_eq_false`), and the leaf has its residual, whose
disjuncts are instances of the universal's body, or makes one of them true
(`validIn`); at values at which a guard is false, its negation holds. The
saturation reads such a match at every value of the binders at which the guards
hold (`BuiltFromSolved.matchRead`, proved). The leaf observes each action
guard's action at a slot of its binder's time point
(`SolvedForm.SolvedBuilt.guardsObservedAt`,
`Tamalean/Core/Search/GuardsObserved.lean`): a guard is no built-in `Fresh`
(`Invariant.guardedUniversals`), and every step of the trace that logs another
action logs only actions the leaf observes at one slot laid out at the step's
position (`SolvedForm.SolvedBuilt.observed_of_logged`): the step of a class with
a node logs the node's actions, which the leaf observes at the node's slot
(`Invariant.actionsUnified`), the step of a class without a node logs the `KU`
the class observes and nothing else (`ModelScope.actionsAlone`), and the steps
in front and the dummy steps are `fr` steps, which log a `Fresh` alone. So a
`KU` guard is read as any other: the trace logs a `KU` only where the leaf
observes it. Two
resolved patterns of the leaf with one value under the construction's faithful
names are one (`SolvedForm.eq_of_eval_openNames`), so the syntactic matcher
finds the bindings, through the action guards and then through the equation
guards, whatever their order: it reads them in passes, each pass reading the
guards one side of which has its binders bound, and the equation guards of a
universal that `guardedOf` reads as guarded bind its binders in some order
(`SolvedForm.mem_matchEqGuards_of_guardedOf`). The checker reads the instance
at the match (`SolvedForm.instanceRead_of_bindsAt`,
`Tamalean/Core/Search/GuardsMatch.lean`): an action guard's instance is, after
the definitions, the observation it was matched against, at the same slot,
which refutes it; the two sides of an equation guard between two messages are
one after the definitions; and an equation guard between two time points holds
at slots of one class, which the checker refutes (`sameSlot`), since the layout
gives two slots one time point exactly where they are one class
(`SolvedForm.laidRealization_iv_eq_iff`). This was the gap `guardsMatched`.
Before it was proved, the matcher's and the checker's readings failed on leaves
of the scope, which the tests keep: `SolvedGuardOrder` in
`Test/Search/SolvedFormulas.lean`, the true lemma `All a #i. A(a) @ #i ==> Ex x
y z #j. B(x) @ #j & y = z & y = x & z = x` over `P: [ ] --[ A('d'), B('c')
]-> [ ]`, while the matcher read the equation guards in one pass, in order;
`SolvedUniversal` there, while the saturation did not match a guard after the
definitions; `SolvedUniversalNames` there, `Pub: [ ] --[ Got($x), Cs('A', …,
'Z', 'A1', 'P0') ]-> [ ]` with `All x #i. Got(x) @ #i ==> Ex #j. Got('P0') @
#j`, while the construction gave the open public variable the name `P0`, which
the rules mention (it now gives it `A'`); `SolvedEqChain` there, the true lemma
`All #i. A() @ #i & (All #x. B() @ #x & #x = #i ==> F) ==> not (Ex #k #j. D()
@ #k & C() @ #j & #k = #j & #j = #i)` over `R: [ ] --[ A(), B(), C(), D() ]->
[ ]`, while the checker refuted a time equality only where the leaf had that
equality; and `CaptureLater`, `CaptureInner` and `MinimalPSK` in
`Test/Search/CaptureAvoiding.lean`, while the checker rejected an instance
whose substitution would capture a variable (it now renames the binders apart,
`NNFFormula.substApart`). `SolvedTwoSends` there, with two receipts of one
message and a universal guarded by `K`, realizes its leaf.

The trace built from a solved leaf has no gap left on a structural carrier (on another, its
realization is proved over the certificate's laws but at the residual cases of the certificate's
gap `CarrierGaps.realized`). Its providers, read off the
leaf's edges, are a provider assignment of it that names the providers of the
edges (`BuiltFromSolved.edgeProviders`, from `SolvedLaid.providers` and
`SolvedLaid.edgesProvided`): every premise with an edge has its source, every
`KD` premise of a node has an edge, a class without a node has its premises
supplied by the criteria's split and the steps in front, and every linear
conclusion has one consumer. Under it the trace realizes the edges and the chains
(`BuiltFromSolved.holdsB_edge`, `BuiltFromSolved.holdsB_chain`). This was the
gap `edgeProviders`.

A chain of a solved leaf has ended or was unfolded (`chainUnfolded_of_solved`):
the check reads a chain that starts at a message variable as a `KD` of one, where
the criteria order deconstruction before construction, and as open otherwise.
So it holds where the edges do (`BuiltFromSolved.holdsB_chain`); what Tamarin
reads as a chain waiting at a variable is a `KD` of a message variable, which
no open leaf of the scope fails the check with once the moves that record where
the variable comes from are done (below).

An open leaf that fails the solved check, by the group of its failure (no group
has a gap left): a move answers it, a closer of the search
closes it, or no open leaf fails so ("never"). A reducible instance of a normal-form condition
is proved never to occur in the scope (`leafFailure_ne_reducible`: no
normal-form condition without a table of variants and a group, `NormalConditions.noNormalForm`), and
so is a universal guarded by the built-in `Fresh` (`leafFailure_ne_unrecordedGuard`:
every universal of a reached context is one the check decides,
`Invariant.guardedUniversals`), and a `⊥` has a move, its instance with no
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
substitution replaced by its definition, and an existential as opened at an
instance as given or in normal form, as the checker writes it
(`Ctx.containsNormal`); and every binder of a context the
checker reaches occurs in its body (`Invariant.bindersOccur`), so the opening is
capture-free and its instance mentions the supply's next name; the checker writes that instance in
normal form, which still mentions it where the witness evaluator's guard of the variable is at an
argument-wise path, and where the variable has no guard the body is false and a false formula of
the leaf has a move (`acceptedMoves_ne_nil_of_falsish`).
A guarded universal with an instance the check finds has a move
(`saturationMove?_isSome_of_uninstantiated`, in
`Tamalean/Core/Search/FormulaMoves.lean`): the check asks the saturation on the
leaf's expansion, from an empty path, with the seeded lemmas not instantiated
but read as formulas of the leaf (`saturationMove?`'s `exempt`), and the
search's last tier, with no instance taken, finds a move wherever it does: the
two read one context, and every match the check accepts, that tier walks and
accepts: both match against the same observations with the same normal forms,
and its matcher modulo the theory, without `dealCap`, finds every matcher the
check's capped one finds (`mem_matchActModE_uncapped`,
`mem_matchEqGuards_mono`). Before, the check read the leaf without
its seeded lemmas, and an instance whose result was one of them was new to the
check and not to the search, which had no move
(`Tamalean/Test/Reuse/SeededResult.lean`).
Two instances of one rule at one class of slots whose parameters the check
does not find `equated` are proved to have a move, the eager `nodeEq`
(`acceptedMoves_ne_nil_of_twoInstances`, in
`Tamalean/Core/Search/GraphProgress.lean`); a negated equation the check
finds `equated`, and a negated action that its slot's class logs or observes
(the only negated action the check reads as a failure), are proved closed by
`openContra`, which
takes two slots of one class of the context's time-point equalities for one
time point (`leafFailure_ne_disequation`, `openContra_of_negatedLogged`),
every carrier having the open comparison's law (`GTheory.freshSubstStable`);
and two edges that edge uniqueness makes one, and the leaf does not, are proved
to have a move, the eager `edgeUnique`, whose case adds the equality of two
slots of two classes (`acceptedMoves_ne_nil_of_sharedEdge`, in
`Tamalean/Core/Search/EdgeMoves.lean`). Proved too: an undecided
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
`Tamalean/Core/Search/ProvenanceMoves.lean`). Where these moves are done, the
leaf has a cycle of orderings, which `cyclicOrder` closes
(`VariableWalk.cyclicOrder_of_kdOfVariable`,
`Tamalean/Core/Search/VariableWalk.lean`): from a step that carries the
variable, a walk back along the leaf's orderings, which have no cycle, reaches
the variable's `KU` before the step. The walk follows the variable through the
normal forms of the facts the leaf links, which are one modulo the theory; the
rules keep the variable in a subterm a premise keeps, or sort it
(`GRuleRegistry.argwiseGroundedB`, which fresh names ask of the model), normal
forms invent no name (`GTheory.NamesKept`), and the check reads a sorted
variable as constrained; a premise the check reads by
its edge has its edge, a `KD` premise its edge or its chain (the moves are
done), which ends in an edge or starts at a `KD` of another such variable, and
a `KU` premise its logging before the step (`Invariant.kuPremisesLogged`). A
logged `KU` of a term with the variable is the variable's own, or logged by a
step of its class, or settled: concluded by a step, whose logging the merges
put in the class, or split, its arguments logged before it, or merged into an
older logging. Where a node concludes `KD` of the variable, the start of a
chain among them (`Invariant.chainStarts`), no ordering move is pending, so the conclusion comes before that logging: a cycle. Where the `KD`
is in a state, the premise of a step, an edge or a chain leads into it (the
moves are done): the edge comes from a node that concludes the `KD` of the
variable, and a chain ends in such an edge or starts at a `KD` of another such
variable (`false_of_kdPremise`). The argument reads nothing of the rules that
read `KD`, so the criteria with normal deduction, whose deconstructions of a
theory symbol read the `KD` of a variable, meet its requirements on the criteria
as the built-in ones do. A sort
condition the leaf does not meet is closed by `sortConflict` or `sortedClash`
(`leafCloses_of_sort`): it is one the leaf records, a side condition of a step's
instance included, since every node's are, after the definitions
(`sort_of_firstFailure`, from `Invariant.sidesRecorded`; where the search has no move, over every
carrier, `sidesRecorded_of_eager`), and a structural carrier, argument-wise at every
constructor, judges its term without destructors after the same definitions
(`not_sortUndecided`). Over every carrier with the certificate's laws, a condition
whose term is, after the definitions, an application of a symbol at which the carrier
is not argument-wise is closed or has a move outside two residual cases
(`sort_residual`, `Tamalean/Core/Search/SortProgress.lean`): a constant is closed
by `atomDistinctClash` (its normal form names nothing, `GTheory.NamesKept`), an
application of a symbol whose table has a head in every case by `variantSortClash`
(`verify`), and an application a normal-form condition marks by `irreducibleClash`;
an application of a symbol with a table the search splits on is evaluated by its
variants (`sortVariants`), and so is the definition of a sorted metavariable by
such an application, an equation of the leaf as it stands (`defVariants`), which
eager substitution leaves an application at a leaf without a move
(`appliesSymbol_of_sortedDef`); where the definition is read off an equation
between argument-wise applications instead (`<?x, ?c> = <exp(?b, ?e), ?d>`), the
search decomposes that equation, at every step, as Tamarin's unification splits an
equation between pairs (`argwiseEquationMoves`,
`acceptedMoves_ne_nil_of_unequated`, `Tamalean/Core/Search/PairProgress.lean`);
an application of a group's symbol is named (`nameTerm`); and the definition of a
sorted metavariable by a group term, an equation of the leaf in which an unsorted
metavariable has coefficient `1` or `-1`, is solved for it (`solveFor`,
`acceptedMoves_ne_nil_of_groupSolution`), which the checker accepts since the
carrier's group is commutative and associative modulo the normalizer
(`SymbolGroup.Law`). The gap `CarrierGaps.sort` asks for a move only at the
residual cases (`SortResidual`): a sorted metavariable defined by a group term
that the search does not solve (`GroupUnsolved`: the definition is read off
another equation, which the search does not decompose, since a group's symbol has
no table the search splits on; the group's symbols are off the arities 2 and 1;
or no unsorted metavariable has coefficient `1` or `-1`), and a head with
arguments with neither a table nor a group. A fresh name nodes of two classes take has a move, the
eager `freshUnique`, under every carrier (`hasMove_of_freshTwice`,
`Tamalean/Core/Search/FreshMoves.lean`): under a carrier that is not structural
the checker compares the names the nodes take after the definitions, as the
search groups them, and under a structural one, as they stand, where every node
takes the name as it stands.
The search, which substitutes definitions as the scope asks, leaves no node that
takes it under another pattern at a leaf without a move
(`not_unrestatedFresh_of_eager`): a pattern the definitions change mentions a
defined metavariable, which the node mentions too, since
its instance covers its rule's parameters (`Invariant.takersCover`), so that the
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
formed (`Invariant.shape`). So the gap on equations is removed over a carrier
argument-wise at every constructor (`movesAt_equation_of_argwise`). Over a carrier
with ground equations, which is not argument-wise at the heads of the equations
nor at those of their right-hand sides, the cases of sort conditions,
equations and normal-form conditions are stated from what such a carrier gives
(`GroundHeads`; equations in `Tamalean/Core/Search/GroundProgress.lean`, sort
conditions and the check's failures in `GroundFailures.lean`). The progress
statement reads the cases of equations (`equation_residual`), so the gap on
equations (`CarrierGaps.equation`) names only its residual cases
(`EquationResidual`): an equation that fails at one of a base's heads in every
description of the carrier by `GroundHeads`, one of the two cases below, a side
an irreducible pattern denotes only modulo the theory where the normal-form
conditions leave a residual case (below), and a sorted metavariable whose sort
condition is a residual case of the gap `sort`. No statement reads the cases of
sort conditions and normal-form conditions here: over such a carrier they are the gaps `sort` and `reducible`,
with their own residual cases. `GroundHeads` is stated over any base: the base's own heads
(Diffie–Hellman's `exp`, `mult`, `inv`, `one`, `DH-neutral`; none for free
constructors) are a parameter, and the progress cases hand an equation or a sort
condition with a side at one of them to the base's progress cases, as hooks that
are vacuous over a base without heads of its own and proved for no other base
yet. Every layer of a model's equations has `GroundHeads` over a base whose
normalizing constructor makes no application heavier
(`Normalization.NoHeavier`), with the base's heads its symbols at which it is not
argument-wise, given that each ground equation's head is at its rule's arity,
its right-hand side a nullary application and it names a metavariable only
inside its argument patterns (`GroundHeads.of_addGround`; one test decides the
rules' part, `GroundHeads.rulesB`); its tables say what the application is
(`GroundHeads.sound`, the law `TableLaws.sound`). The base's law is the one fact
beyond the certificate's laws: free constructors keep every application, and
Diffie–Hellman's group normalizes a product to a comb of at most its atoms with
at most one `inv`, and an exponentiation of an exponentiation to one
exponentiation (`DHGroup.top_noHeavier`); xor and multiset union have no proof of
it yet. The frontend emits the instance for every model with ground equations
over free constructors or Diffie–Hellman (`{registry}_groundHeads`), WireGuard's and
`dh.spthy`'s included (`Tamalean/Examples/WireGuard/Completeness.lean`,
`Tamalean/Examples/DH/Completeness.lean`). No signing model and
no model with ground equations over Diffie–Hellman is in the completeness
theorem's scope yet. A sort condition on an application of a ground head is
closed, by `variantSortClash` at a rule head and by `atomDistinctClash` at a
right-hand side's constant (`leafCloses_of_groundSort`; over every carrier, without
`GroundHeads`, the same two closers in `sort_residual`), so every equation that
fails at a leaf without a move is between sides the definitions leave alone
(`resolved_of_eager`, with `SortsClosed`). It is at a ground head or a base's
head, or equates a metavariable with a term that has it below one
(`equation_of_noMove`); where no side is at a base's head, the split by a rule
head's variants is a move, an irreducible application meets the closer by heads,
two of one rule head are decomposed, a right-hand side's constant clashes with
every other head outside the base. A decomposition adds its equations in normal
form, and the carrier makes no pattern without destructors larger
(`GroundHeads.size`, from the base's law), so the induction on the size of the
two sides reads them. A metavariable equated with a term that has it below
argument-wise heads and applications the leaf says are irreducible only meets
the occurs check that looks inside such applications (`occursClash`,
`leafCloses_of_occursPairIn`): `All z #i. Accepted(z, z) @ #i ==> z = true()`,
over a rule that logs `Accepted(m, verify(s, m, pk(k)))`, ends at
`verify(?3, ?0, pk(~?1)) = ?0` with `irreducible verify(?3, ?0, pk(~?1))`, where
no move applies, the closer closes it, and `certify` proves the lemma
(`Tamalean/Test/Search/GroundTables.lean`); the proof reads that closer, so the
leaf is no residual case. Two cases are left, the
open gaps on equations at the ground heads (`GroundResidual.split`,
`.occursUnmarked`; `groundEquation_of_noMove`, and
`groundEquation_of_failure` where the sort conditions at the base's heads are
closed): a side the path split already, whose case the path records (each recorded split
holds at every leaf the search reaches, as `SearchReachable.splitsHeld` states, where the
substitution and the replacements keep it and no move brings back a metavariable a recorded split
has and the context dropped, `SplitMoves`) but the proof at the leaf does not read yet; and a metavariable equated with a term that has it below
a ground head, which the search does not split, and below a head that is
neither argument-wise nor an application the leaf says is irreducible, as it
stands after the definitions (`?0 = verify(?1, ?2, exp(?0, ?3), ?4)` with only
`verify(…)` irreducible). Such an equation may have no solution all the same,
but a proof would read what that head does to its arguments' normal forms.
A side an irreducible pattern denotes only modulo the theory (`CoveredModulo`)
needs a pattern the definitions resolve to no open normal form (the side is
one, and two open normal forms equal modulo the theory are one pattern,
`eq_of_sameValue_normPat`); at a leaf the search reaches, it is a residual case
of the normal-form conditions at that pattern (`EquationResidual.coveredModulo`,
`CoveredModulo.substitutedResidual`): where the check reads the pattern's
condition as reducible, the analysis of a reducible condition answers it, and
where it reads it as a normal form with no substitution pending, the carrier
keeps the normal application under renaming at its head, as at every
normal-form condition of such a leaf (`OpenReachable.normalHeadsKept`), so the
pattern after the definitions is an open normal form. On WireGuard that
residual case is one of the sort conditions (`equationResidual_cases`).
Over a base without heads of
its own, a normal-form condition the leaf does not meet is closed where
its arguments have no rule head inside after the definitions
(`groundNormal_of_failure`, `Tamalean/Core/Search/GroundNormalForms.lean`): the
check's instance is then the encoding of the resolved application, whose
arguments are normal forms, so it reduces only by its rule, whose match on the
encodings is one on the resolved arguments, which `irreducibleClash` reads
(`rewritingVariant`). Left (`GroundNormalResidual`): a rule head inside an
argument, which the check normalizes and the closer reads as it stands, and a
condition up to the arrangement of AC factors, which no move over such a
carrier adds. An action
observed at a
step that no instance of its class logs has a move, its origin: at a slot with
a node the search's last tier proposes it for every such goal of the goal
reader (`actionMoves`), and each of its cases adds an equation the leaf lacks;
at a slot without a rule, the origin of an action other than a `KU` is a chase,
and the last tier proposes the origin of a `KU` or a `K` there too, where the
criteria merge two loggings of one `KU`, as the built-in ones do
(`knowledgeOrigin`): each case adds a step at the slot, by the rules or by an
entry of the source table (`hasMove_of_foreignAction`). Before, the search took
the origin of such a `KU` only where a source applies to it, and was stuck at a
leaf of the scope: the lemma that the attacker knows an accepted name before
any run starts, whose leaf observes the `KU` of the name at the class of the
step that starts the run (`Tamalean/Test/Search/Completeness.lean`). Where the criteria do not merge,
the search does not propose it, and keeps the attacks it finds: on `known_late`
(`Test/Search/ReportedTraces.lean`), whose criteria are not the built-in ones,
the origin would close the case whose leaf the attack is built from, and the
attack would come from the leaf of the other case, which logs one `KU` twice
with no merge: six steps that derive the name twice, instead of five. Two rules at one
class of slots have a move: at one slot the closer closes the leaf, at two the
search takes `nodeEq`, which the checker accepts with no case
(`hasMove_of_twoRules`; the search proposes `nodeEq` for two nodes of different
rules too, which the closers, reading one slot or one equality of slots, miss
where a third slot identifies the two). A premise position of a node that no
edge ends at has a move: the search's last tier proposes its solution for every
such goal of the goal reader, whatever the path's bookkeeping says
(`supplyMoves`, `acceptedMoves_ne_nil_of_unsuppliedAt`,
`Tamalean/Core/Search/AttackerMoves.lean`).
A `KU` or a `KD` that nothing explains has a move: the search's last tier
proposes one for every such goal of the goal reader (`explainMoves`), which reads
the leaf as the check does: the origin of the logging of a `KU`
premise, the solution at its premise position of the `KU`, of the `In` it is
needed for, or of the `KD`, that a node of the leaf has as a premise, and, at a
slot without a rule, the origin of a logged `KU` or `K` (`solveAction`, by the
rules or by an entry of the source table). Every `KU` and `KD` the check reports
is placed so (`kuPlaced_of_leafFailure`, `kdPlaced_of_leafFailure`): a premise of
a node, which the move solves at its position
(`acceptedMoves_ne_nil_of_unexplained`, `…_of_unexplainedKD`, in
`Tamalean/Core/Search/ProgressMoves.lean`).
No gap is left on the moves. At a leaf that fails only the check's last
condition, the trace read off the leaf (`SolvedForm.laidTrace`, which cannot
fail) replays, generates each fresh name once and keeps the leaf's adjacencies
(`OpenReachable.nonRedundantB_eq_false`): the laid steps are of rules of the
registry (`SolvedPre.rules_of`, in `Tamalean/Core/Search/LaidRules.lean`); every
premise with an edge has its edge's source, every `KD` premise of a node has an
edge (`SolvedLaid.kdSupplied`, in `LaidKD.lean`), a `KU` premise of a node a step
of the class of the `KU` that exploitation put before it, a class without a node
the `fr` in front or the steps that log its arguments (`SolvedLaid.steplessSupplied`),
and every linear conclusion one consumer; it generates each fresh name once
(`SolvedLaid.freshUnique`, in `LaidFresh.lean`); and the leaf has no adjacency
(`Invariant.noAdjacency`). And it meets the built-in criteria
(`OpenReachable.nonRedundantB_of_trace`, from `SolvedLaid.nonRedundantB_of`, in
`LaidCriteria.lean`): two steps of one value are two patterns of the leaf that are
one after the definitions, through the construction's faithful names (which
lie above every name of the leaf, its nodes' instances included). A `KU` a
step concludes is observed at a slot of its class, and a `KD` is a node's
conclusion at one, so the merges put two such steps in one class (both
merges), and the orderings put a `KD` before every `KU` of its term (the first
half of deconstruction before construction); a `KD` a step concludes is a node's,
which logs nothing, so an edge leaves it (`Invariant.followed`) into a `KD`
premise the leaf records in a state, and a `coerce` of a transparent application
and a `KD` of a term without a fresh name are closed by their forbidden patterns
(pairing, fresh names); and a step after a `KD` that concludes the `KU` of its
term is a `coerce`, or the term is transparent or an application of a symbol at
which the carrier is not argument-wise, since for an application the orderings are
done, and a name's `KD` is passed on to a `coerce` in the class of the `KU`
(`SolvedLaid.forward`). So no leaf fails only the trace check. Pairing
needs none of the construction's facts (`SolvedLaid.noTransparentCoerce_or_collapsed`,
`not_coerceCollapsed`): over every generic carrier that invents no name a
`coerce` of a transparent application is closed by its forbidden pattern. The
pattern reads a variable premise in normal form after the definitions, and the
open normal form of a pattern has the head of its value under the
construction's names wherever that head is argument-wise
(`SolvedForm.normPat_func_of_eval`, by genericity); it reads an application
premise as it stands, which at a leaf without a move is its own resolution
(`param_resolved_of_eager`) and in normal form, as the checker writes every
node (`OpenReachable.normal`). So no premise the pattern reads collapses to a
transparent application (`CoerceCollapsed`), pairing is no residual case of
`TraceResidual`, and the checker need not read application premises in normal
form. The `KD` merge needs none of them either (`OpenReachable.kdMerged_of_trace`):
the merges compare the nodes' conclusions `KD` after the definitions in normal
form, as they do the logged `KU`, and two conclusions of one value under the
construction's names are equal as open terms, by genericity, so they have one
open normal form (`SolvedLaid.normRes_eq_of_kd`). Nor do fresh names
(`OpenReachable.kdFreshNamed_of_trace`):
the forbidden pattern reads the consuming premise in open normal form after the
definitions, and a name or a variable of that normal form whose value under the
construction's names is a fresh name `~K` would survive renaming it apart: the
value with `~K` replaced has the normal form of the value, which has no fresh
name, so the two patterns are equal as open terms, by genericity, and have one
open normal form, which the renamed pattern, not having the name or the
variable, cannot have, the carrier inventing no name
(`SolvedForm.normPat_freshFree_of_eval`). Deconstruction before
construction needs them only at fresh names
(`SolvedLaid.deconstructionFirst_of_names`, in `LaidDeconstruction.lean`): the
orderings compare a `KD` and a `KU` in normal form after the definitions, so
the leaf orders the `KD` first, or a node at its slot reads the `KD` of the
logged term, whose premise has an edge from an earlier conclusion of the same
value, which the `KD` merges forbid; and at a leaf without a move a logged `KU`
is its own resolution and in normal form, so an application at an argument-wise
head keeps its value's head and the orderings put a `coerce` at its slot. Two
models outside the scope, which asks for Tamarin's intruder, have leaves whose
trace does not replay and no move (`Tamalean/Test/Search/ReadOffGaps.lean`): a
registry with an attacker rule that concludes a `KU` it does not log fails
`kuLoggedB` (`ModelScope.kuLogged`), so the search, whose evidence is the checks,
logs no `KU` premise before its node, and the trace read off a leaf has no step
that derives the `KU` of a public name a sending step takes, although the attack
exists; and a registry without `pub` (`ModelScope.nameRules`) has the `KU` of a
public name called trivial, which no rule derives, at a leaf no trace realizes.
Before, a construction assembled the trace message by message and backtracked
over the orders of the classes, up to 970 000 attempts on one leaf of the
corpus; the last gap, `blocked`, asked that the trace read off a leaf meet the
criteria.

The never-stuck statement takes no hypothesis on the moves either, nor does the
statement on what `certify` gets.

Nothing is assumed of `omega` or `grind`. The search's oracle hands Lean's
context no leaf (`leafHint_ne_lean`): every leaf goes to the reflected closer
of its test, which the kernel evaluates. So the converted plan of a lemma hands
no leaf to Lean's context, and the checker accepts it with no obligation
(`leafPlanOf_leanLeaves_nil`, `certify_never_stuck`), which proves the lemma
(`certify_proves`). Outside the
statements, and assumed of `certify`: the resources the search and the kernel
take, and the tactic's rebuilding of the data as literal terms, which is not
verified: a wrong term is one the kernel refuses, never a theorem. The
statements read the registry's evidence as the checks themselves
(`RegistryEvidence.ofChecks`), as the search does; the kernel checks the
plan with the model's record (`RegistryEvidence.ofSplit`), whose Booleans
are literals: `true` for the five facts every registry the frontend builds
has, proved once for all of them, and the kernel's value for the one about
the rules that conclude `KD`. That record is the checks' own record
(`RegistryEvidence.ofSplit_eq_ofChecks`, emitted for every model as
`<registry>Evidence_eq`). Where the kernel cannot evaluate that check, the
record holds the check itself, which a reduction then evaluates where it
reads it.
Below an attacker move by the rules or a chain, the search explores a
step's cases with fuel while their open leaves stay within `rawLeafBound`. It
explores the later cases by the steps that cost no fuel only, and it fails, out
of fuel, where a later case needs a step that costs fuel. So with more fuel a
search that ran out of fuel may explore fewer cases with fuel, and the leaves it
fails with do not grow monotonically with the fuel. Under a
ground equation, multiset union, xor or Diffie-Hellman the gaps differ (the
module's documentation), and nothing is stated yet. Under a ground equation the search splits
an equation with a side headed by the equation's head on that head's two variants, and only an
equation (`SymbolVariants.equationsOnly`), or a `KU` of such an application where a source
table's entry asks for it in normal form (`Search.kuSplit?`); a sort condition on such an application is closed
by `variantSortClash`. A trace goal runs over the model itself, with its sources, as a proof
does (`Tamalean/Test/Search/GroundTables.lean`).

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
destructor application of a leaf into the two, and the checker would write the
first in normal form; the search would then resolve such terms as it resolves
those of the theories with tables.
The scope's conditions on the carrier and the seed would be dropped then.

### 6.2 Universals that bind a variable below a product in their guards (to revisit)

The completeness statements leave out the lemmas whose negation has a universal
that binds a variable below a symbol at which the carrier does not normalize
argument by argument (`mult`, `exp`, `inv`, xor, multiset union, the head of a
ground equation, read off the carrier: `Search.argwiseGate`) in the guard that
binds it (`Ctx.guardsArgwiseB`, `SeedScope.guardsArgwise`; the same of a source
table's starts, `TableScope.guardsArgwise`, whose cases add the goal's formulas
to the context that uses them). The frontend admits `exp`, `inv` and `*` in
formulas, and such lemmas are certified or not as before; the statements say
nothing of them, and `certify` warns of them before it searches (below).

**Why.** The saturation reads a guarded universal's instances by matching its
action guards one at a time, in the formula's order, and then its equation
guards, in passes (`findGuardMatch`, `matchEqGuards`). Modulo the theory, a
guard binds a variable below a product at the factors the observation writes,
and a later guard can need other factors of the same product. On

```
builtins: diffie-hellman
rule R: [ Fr(~k), Fr(~l), Fr(~m) ] --[ Start(~k), B(~k*~l), C(~k*inv(~m)), D(~l*~m) ]-> [ ]
lemma guard_mult:
  "All k #i. Start(k) @ i ==> Ex x y #a #b #c. B(x*y) @ a & C(x) @ b & D(y) @ c"
```

the lemma is true (`x = ~k*inv(~m)`, `y = ~l*~m`), the negation's universal is
`∀x y #a #b #c. ¬B(x*y) @ #a ∨ ¬C(x) @ #b ∨ ¬D(y) @ #c`, the guard `B(x*y)`
binds `{x, y}` to `{~k, ~l}`, `C(x)` then fails, and the universal is never
instantiated. The search stops at a solved leaf whose trace violates the
universal, so `certify` reports that the trace built from the leaf is no attack:
a failure, never a wrong verdict. The lemma is outside the scope (`GuardMult` in
`Tamalean/Test/Search/GuardScope.lean`); the same lemma with the guards in the
order `C(x) & D(y) & B(x*y)` binds `x` and `y` in `C(x)` and `D(y)` and is
inside.

**The warning.** Before it searches, `certify` evaluates the condition on the
context it searches from, and warns of a lemma outside: it names the universal,
the variables, the symbol and the guard, here "the universal
`∀ ?1 ?2 #1 #2 #3. ¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2 ∨ ¬D(?2) @ #3` of the
lemma's negation binds `?1` and `?2` below the product `mult` in
`B(mult(?1, ?2))`", and, where another order of the action guards meets the
condition, that order: "Writing `C(?1)` and `D(?2)` before `B(mult(?1, ?2))`
puts the lemma inside". The order is the one a greedy pass finds (each step the
first guard left whose variables not bound yet sit at argument-wise positions
only; binding more variables never makes a guard fail, so the pass finds an
order wherever there is one), and it is proposed only where the context with
every such universal so written passes the condition itself; it puts the lemma
inside where that context passes every check of the seed and the lemma passes
its own (`Search.argwiseIssues`, `Engine/Search/ScopeWarning.lean`). The report
of the failure then points back to the warning.

**Multiset union.** Multiset union is among the symbols at which the carrier is
not argument-wise, so a variable bound below it in a guard is outside too. In
the benchmark corpus this is the common case, about 54 lemmas: counters written
`∃ z. x ++ z = y` (YubiKey, the `sqn_ue_nodecrease` lemma of 5G AKA), partially
matching sessions (`∃ rest. matchingCom ++ rest = com`), and the bulletin
boards of e-voting protocols. Union has no unit and no inverse, so matching
modulo AC finds every match there, apart from a pattern that repeats a
variable, and a proof without a change to the search should admit them. They
are left out for now: multisets get a separate pass after WireGuard, which
brings their coverage and their semantics in line with Tamarin's.

**What the condition is.** It is the symbolic run of the saturation's matcher
over the bound variables (`Guarded.argwiseB`): each binder sits only at
argument-wise positions of the first action guard that mentions it, or, bound by
an equation guard, of the side of it the saturation matches; a binder a guard
before it binds may sit anywhere (`¬B(x) ∨ ¬C(y) ∨ ¬D(x*y)` is in). This is what
the proof needs: at such a binder, matching modulo AC on normal forms binds it at
its value (`satRun_of_observedN`, `mem_matchEqGuards_of_guardedOfN`); below a
product it may bind another factorization, and below an exponentiation or an
inverse a normal form can change the shape around it (`exp(g, x)` at `x = one`
is `g`).

**What would lift it.** Matching the guards jointly modulo the theory, as one
unification problem, or trying every order of the guards. Matching modulo
Diffie–Hellman with inverses has no finite complete set of matchers in general,
so neither is clearly complete. To revisit once WireGuard is inside the
completeness statements without gaps.

## 7. Term theory and rewrite semantics

Trace terms are taken modulo the registry's theory, a term normalizer
(`GTheory`, `Theory.lean`). A `GTheory` need not be certified
(`GTheory.ofNormalizer`): a `tamarinProperty` is a statement modulo `E` only
through the registry's `ModuloTheory` instance, which names `E` and proves the
normalizer faithful to it (`ModuloTheory.lean`), typically from a
`NormalizerCert` (`NormalizationSpec.lean`). A frontend model's theory is the
certified theory of its equational builtin, if any (Diffie-Hellman, xor,
multiset: `Tamalean.Theories`), with the model's equations layered on it, its
destructor axioms and its ground equations in one layer (`RTheory.withDestructors`,
`DestructorRules.addGround`), and the frontend registers the instance. Every step's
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
- matching and rewriting are not variant-based: only an equation with an
  application of a symbol that has a table of variants is split on its
  variants (§1.2);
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
model's carrier with ground equations and no equational builtin has
(`RTheory.withDestructors_constructionLaws`), and so have the frontend's carriers over
Diffie-Hellman, with or without ground equations (`constructionLaws_withDestructors`,
`Theories/DHGroup/FreshNames.lean`), gives both for every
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
dependency graphs are the non-redundant traces of its attacker under them. A
Tamalean model's built-in criteria are not exactly those conditions (below), and
the registry's attacker has no construction rule for a destructor (§3), so no
theorem relates the model's non-redundant traces to Tamarin's normal dependency
graphs.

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
  `Tamalean/Test/Redundancy/NonRedundantTraces.lean` has examples), Tamalean's
  counterpart of Tamarin's reading of it. There is no DSL or `.spthy` syntax for it: a lemma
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
  runs with need only cover every case, and its search stops at the first leaf
  with no move, as `certify`'s stops at the first whose trace is accepted;
  when that leaf is solved, or one it is stuck at, its report points back to
  `certify`, on the negated goal or on the lemma stated over non-redundant
  traces.

Limits of this split:

- a lemma stated over non-redundant traces is reused by another search only over
  the same traces, and is written apart: `certify … with_nonredundant [L]`,
  `certify_leaf … with_nonredundant [L]` and `reuse_nonredundant [L]` seed a lemma
  that holds on the traces the goal's criteria keep (`ReusableLemma.HoldsOn`,
  `ReusableLemma.ofHoldsNonRedundant`, `CertifiedLemmaOn`, seeded by
  `ReusableLemma.seedOn` with the trace's `R.NonRedundant`), and `with [L]` only a
  lemma that holds on every valid trace (`ReusableLemma.Holds`), which also refuses
  the other with that reason. That is sound because `certify` refutes every lemma
  over the traces the criteria keep, one over every trace through the bridge, so a
  counterexample it refutes is on such a trace; `certify_all_traces` refutes over
  every trace and takes no lemma of the first kind (its goal has no
  `R.NonRedundant`). A source table's entry may seed such a lemma too
  (`source_table with [thm]`, which reads the kind off the theorem's statement),
  its certificate over the same traces citing `ReusableLemma.seeded_holdsOn`. A
  lemma proved over every trace, through the bridge or by `certify_all_traces`, or
  against the full attacker (`ReusableLemma.ofFullAttacker`, §3), is reused with
  `with`. The completeness statements take reused lemmas that hold on every trace
  (`LemmasHold.of_reused`); the other kind is outside them. A lemma proved under
  restrictions is neither: it becomes a restriction of the goal (§5), and the
  statements about a lemma under restrictions apply to the goal under its own and the
  reused one's;
- there are no step tactics over every trace: a proof by hand is over
  non-redundant traces;
- a goal that a trace proves is `certify`'s, over every trace and over
  non-redundant traces (§6); `certify_all_traces` refuses it.

**Every model gets one set of built-in criteria**, as Tamarin has one fixed set of
normal-form conditions for every theory (`Builtin.criteria`,
`RedundancyDeductionOrder.lean`): *normal construction*, *normal deduction*, *pairing*,
the *merges*, *deconstruction at the first argument of a commutative symbol*, and
*deconstruction before construction* with *fresh names* in the same criterion. A criterion
about a theory restricts only steps at its symbols, so on a model without them it holds of
every trace: there the set keeps exactly the traces of pairing, the merges, deconstruction
before construction and fresh names (`Builtin.nonRedundant_iff_empty`,
`RedundancyDeductionOrderFree.lean`). The frontend decides the set's requirements once per
model, in the kernel. A model that fails one gets an error naming the requirement and the
rules that fail it, and is declared without criteria: `certify` refuses its lemmas, and
`certify_all_traces` proves them over every trace. Of the test and example models, 16 fail
(12 over Diffie-Hellman fail the multiplication restriction, and 4 take a variable of a
conclusion from no subterm a premise keeps, where fresh names would be unsound); of the 254
corpus models the reader accepts, one (`tamarin/experiments/Partial_Eval_RoleScript`, for fresh
names).

**The one exception is a model over multiset union**: deconstruction before construction is not
proved under a union (below), so such a model keeps its own criteria, *one element out* and
*union elements* on pairing and the merges, with fresh names on top where it passes their
requirements (`Builtin.unionCriteria`, `RedundancyOneElementOut.lean`, `RedundancyUnion.lean`, on
`UnionElements.below`). The frontend says so in an info. These criteria, and the base they sit
on, go once deconstruction before construction is proved under a union and one element out and
union elements join the set.

Which models get which criteria, whether the checker's evidence lets them split a logged pair
eagerly (below), and which default sources the frontend registers for them (§3):

| Model | criteria | eager splitting | default sources |
|---|---|---|---|
| no equational builtin, with or without ground equations | the set, unless a rule takes a variable from below a ground equation's head alone (an error) | ✓ | derived from the registry |
| Diffie-Hellman or xor, with or without ground equations | the set, unless a rule fails the multiplication restriction, or a rule takes a variable from below a symbol of the theory, a destructor or a ground equation's head alone (an error) | ✓ | none: the model's file registers its analyses |
| multiset union, with or without ground equations | one element out, union elements, pairing, the merges, fresh names unless a rule takes a variable from below a ground equation's head alone | ✓, of pairs and of unions | the exposure analysis's (with ground equations: over the layer of all the model's equations) |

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
criterion rules out), and the layer of a model's equations keeps the law of the
theory below it, since a ground equation's right-hand side is a constant
(`RTheory.withDestructors_keepsArgwiseRoots`, with the check
`RTheory.layerRootsKeptB`). Under Diffie-Hellman or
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
and lifted through the layer of the model's destructor and ground equations
(`RTheory.withDestructors_layerAtomsLaw`), and
with the carrier's law that every other constructor keeps its root off the theory's
layer (`GTheory.OffLayerRoots`: it is argument-wise there, or a ground head, which
normalizes to itself or to a constant, `RTheory.withDestructors_offLayerRoots`). It
declares the package for every model over Diffie-Hellman or xor, the Diffie-Hellman
case study, whose signing equation is a ground equation, and the xor case study
among them.
On the non-redundant traces of a model with the package only `ku_pair` concludes a
pair (`transparentSplit_normal`), so the evidence of the built-in criteria enables
eager splitting for it too, with that proof in its certificate
(`Builtin.evidence_sound`). Tamarin 1.10.0 verifies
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
`KU` fact, only its conclusion and label (`normalConstructionCriterion_map`,
`pairingCriterion_map`, `ConclusionOnly.map`). It comes after them and before deconstruction
before construction, since normal construction's elimination inserts deconstructions at any
argument. Its forbidden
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
one lemma for both kinds); the kernel evaluates the check. `dh_exponent.spthy`,
`dh_exponent_product.spthy`, whose rule `Gen` publishes `'g'^(~x*~y)`, and the signed
Diffie-Hellman example pass; and the 24 of Tamarin's CSF'12 examples that are over
Diffie-Hellman pass as the reader represents them. The frontend emits the requirement
(`DHGroup.FactorRestricted`) with those of normal deduction (below); a model that fails the
check gets an error naming its rules, and no criteria (one set of criteria for every model).

Normal deduction is the criterion that the attacker's steps at the symbols of an equational
theory are Tamarin's (`RedundancyDeduction.lean`), generic in the tests a theory supplies
(`TheoryDeduction`): a construction at a theory symbol does not cancel (its application to
the normalized arguments is its own normal form up to the arrangement of an
associative-commutative symbol's arguments, Tamarin's N1 for the construction rules); a
deconstruction at one reads a `KD` the theory admits (the rules Tamarin has a non-trivial
variant for); and no deconstruction at a symbol of a declared list reads the `KD` that an
earlier one at that symbol concluded (Tamarin's `forbiddenEdge`, stated on facts). A model
over Diffie-Hellman whose rules pass the multiplication restriction has it among its
criteria, right after normal construction and before pairing, and so does a model over xor
whose rules that read `KD` its elimination covers (below); no other model has it. The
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
onto the rule one or more levels down (`rebaseOnto`, under a normalizer that is argument-wise
on the path only). A model that
publishes a product of two names fails the requirements by the restriction, and there the
criterion would lose traces: after `Out(~a*~b)` and `Out(~b)` the attacker knows `~a` only by a
deconstruction of the product (`Tamalean/Test/Redundancy/NormalDeduction.lean`, where the
kernel evaluates the elimination on traces).

Under xor (`Theories/Xor/Deduction.lean`, `DeductionClosure.lean`, `NormalDeduction.lean`)
the tests are Tamarin's two xor deconstruction rules instantiated in normal form, read on
Tamalean's `d_xor_0`, which has the steps of both: the received sum and the key share a
summand, and the sum has one the key has not. With `y` the common summands, `x` the rest of
the sum and `z` the rest of the key, that is `[KD(x⊕y), KU(y)] --> [KD(x)]` where `z` is
empty and `[KD(x⊕y), KU(y⊕z)] --> [KD(x⊕z)]` otherwise. There is no deconstruction at the
second argument, none follows another, and a construction's arguments are not `zero` and
share no summand. The closure is by the **leaves** of the known terms, read off the run: a
term whose `KD` the run first concludes by `d_xor_0`, or whose `KU` (and no `KD`) it first
concludes by `ku_xor`, has the leaves of that step's two premises; `zero` has none; every
other known term is its own leaf, and is extracted (the run has its `KD`, which no
`d_xor_0` of the run concludes, since the run derives nothing twice) or has one summand
(`pub`, `gen_fresh` and the constructions of other symbols conclude no sum). The sum of a
list of leaves is made known by induction on the list: take a summand `σ` of the sum and a
leaf `ℓ` that has it, and make the sum `v` of the others known; then `ku_xor(v, ℓ)` where
they share no summand, and `d_xor_0(ℓ, v)` otherwise, which is admitted, since they share
one and `σ` stays, on an `ℓ` with two summands, which is therefore extracted and which no
xor deconstruction concluded (none of the block's does: each concludes a term that was not
known). The argument is in no paper: CSF'18 proves the closure in its Theorem 1 by another
induction. The requirements (`Xor.DeductionRequirements`) are normal construction's, the
carrier's laws (`Xor.DeductionCarrier`: xor's bag law, normal forms that are xor-canonical,
the AC engine at `⊕` as the carrier's AC canonicalization; proved for xor with the model's
destructor equations), that the theory symbols are `⊕` and `zero`, and that every rule that
reads `KD` is one the elimination covers. There is no restriction on the protocol's rules.
On a trace that takes `d_xor_0(~a⊕~b, ~b⊕~c)` and then `d_xor_0(~a⊕~c, ~c)` on its
conclusion, the counterpart takes `d_xor_0(~b⊕~c, ~c)` and `d_xor_0(~a⊕~b, ~b)`, each on a
received sum (`Tamalean/Test/Redundancy/NormalDeductionXor.lean`, where the kernel evaluates
the elimination on traces).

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
names' own elimination does not apply on top of them, since `d_exp` and `d_xor` conclude no
subterm of their `KD` premise; deconstruction before construction comes on top of them, with
fresh names in the same criterion (below).

It has four forbidden patterns, each proved from the criterion and generic in a theory's
tests on the patterns of a context (`NormalDeduction.PatternTests`; Diffie-Hellman's are in
`Theories/DHGroup/DeductionPatterns.lean`):

- `kdUnadmittedRule`: a step of a deconstruction rule of the theory that has no admitted
  instance. Under Diffie-Hellman `d_exp_1`, `d_mult_0` and `d_mult_1`, under xor `d_xor_1`,
  whatever their arguments;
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
  open term, or of a destructor, and no metavariable without a sort. Under xor, under
  `d_xor_0`, a term with at most one summand (`Xor.atMostOne`): a term off the layer, or
  `zero`. A key that shares a summand with it cancels all of it. This ends a chain from a
  received nonce at its first link;
- `kdTwice`: an edge of the context from the conclusion of `d_exp_0` into the `KD` premise
  of another `d_exp_0`, Tamarin's `forbiddenEdge` for two exponentiation rules, and under xor
  of `d_xor_0` into `d_xor_0`. It reads the
  edge: two such steps that the context only orders are not closed, since the later one may
  read a `KD` that a third step concluded. A realized edge says that the two facts are one
  and that its source is the earlier step, which is what the criterion excludes;
- `kuCancels`: a node of a construction rule whose arguments, after the definitions, are
  those of no normal application: `ku_exp` whose base is an exponentiation of terms off the
  layer or `DH_neutral`, or whose exponent is `one`; `ku_mult` with an argument `one`;
  `ku_inv` of an inverse of a term off the layer, or of `one`. It reads the node's
  arguments, not the term the step logs: `ku_exp('g'^~x, ?k)` logs what the normal
  `ku_exp('g', ~x*?k)` logs. Under xor, `ku_xor` with an argument `zero`, with two equal
  arguments, or with a term of a known kind (an application of an argument-wise symbol, a
  name, a term the context sorts) that is a summand, once, of the other, whose other summands
  are apart from it by heads and sorts (`Xor.summandOf`); and by the term it logs, `ku_xor`
  equated with a term that has at most one summand, which no normal sum is.

The second and the fourth read which pattern stands at which parameter of a rule. A node
says that and the expansion does not, so the plan checker and the search now hand a
forbidden pattern the context itself, where they handed it the expansion
(`NamedCloser.check`, `Search.patternCloses`); the patterns that read the expansion expand
what they are given, as before, and the two new constructors are
`ForbiddenPattern.ofNode` and `ForbiddenPattern.ofEdge` (`RedundancyPatternsSound.lean`).

The frontend emits the requirements for a model over `diffie-hellman`
(`{registry}NormalDeduction`, by `emitNormalDeduction`), and the kernel decides the
multiplication restriction, the five symbols and the rules that read `KD` once per
registry: with the criteria and their evidence that is 0.05 s of the kernel's time for
`dh_exponent.spthy`, for `dh_exponent_product.spthy` and for KEA+ with adversarial key
registration of Tamarin's CSF'12 examples (29 rules with the attacker's), and 0.12 s for
STS-MAC, whose signature check is a ground equation (measured when the frontend emitted a
second registry for such a model, without its ground equations). A model that fails a check gets an error that says which of its rules fail the
restriction, and is declared without criteria. Of the repository's models over
Diffie-Hellman, 22 have the criterion, among them the signed Diffie-Hellman example,
`dh_exponent.spthy`, `dh_exponent_product.spthy` and the two `braces` fixtures, and 10 have
not, each by a rule that fails the restriction (`P2` of `FbPrec`, which publishes the
product `'g'^~x * ~y`, models the tests write to fail it, and `Verifies` of
`Test/Theories/DHFactorInvariant.lean`, whose rule reads below the head of a ground equation). The
24 of Tamarin's CSF'12 examples over Diffie-Hellman have it.

For a model over `xor` the frontend emits xor's requirements (`emitXorNormalDeduction`), whose
two checks, the symbols and the rules that read `KD`, the kernel decides once per registry.
The carrier's laws are proved for xor with any layer of equations
(`Xor.deductionCarrier_withDestructors`, `Xor.constructionLaws_withDestructors`), so with the
model's destructor equations and with its ground ones (`builtins: xor, signing`): a model with
ground equations has the criterion.
The construction laws ask that the right-hand side of an equation at a constructor's head be a
public constant or a nullary constructor (`DestructorRules.rhsConstructorB`), as for the other
builtins. Of the repository's registries over xor, all 25 have it, LAK06's and XorGap's
among them, and the two models with ground equations.

What it changes in a search, under xor. No plan of the 97 files whose `certify` statistics are
compared changes (158 plans, attacks and witnesses, among them those of LAK06 and of the other
models over xor), and no verdict. The patterns close what a failing search took before: for
`[Fr(~x)] --[Secret(~x)]-> [Out(h(~x))]` over `xor`, the secrecy of `~x` ran out of fuel in a
regress through `d_xor_0` from `h(~x)`, whose chain's end solved for the key, and is now proved
by a plan of 17 nodes (`kdUnadmittedPremise` closes the chain from the hash at its first link,
`Tamalean/Test/Redundancy/NormalDeductionXor.lean`). LAK06's READER search loses the same loop
on a reader's nonce: it now finds the reader's received value as a sum of five names, as
Tamarin does, and runs out of fuel splitting pairs of those names (`splitEq`), where Tamarin
splits the attacker's knowledge of a sum into the parts it is built from. XorGap's search still
runs out of fuel in its regress (with 60 open leaves besides, where there were 67): its
`d_xor_0` reads a sum that some keys admit, and the chain's end solves for the key, which
Tamarin's split of the key by the summands it cancels does not leave open; that split, which
the criterion makes sound, is not there yet. The two failing searches take longer, 13.1 s for
11.8 s and 7.9 s for 5.7 s of their files' time.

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

Tamarin's conditions on products and inverses on the `KU` side are the product split
(`ProductSplit.lean`, `RedundancyProductSplit.lean`), a built-in criterion: a step that logs
`KU` of a product or an inverse comes after steps that log `KU` of each of its atoms, as
`insertAction` (`Reduction.hs`) adds them and no `coerce` concludes a product (`illegalCoerce`,
`Goals.hs`). Its elimination reads the factor invariant: before a `coerce` of a product, the
block of the theory (`DHGroup/ProductSplit.lean`) makes each atom known, by `d_inv_0` where the
attacker has its inverse, and derives the product's `KU`. The checker splits a logged `KU` of a
product into the `KU` of the atoms that survive in every instance (`splitPatternAtoms`): a
pattern stands for the normal forms of its instances, so `~a*~b*inv(~c)` gives `~c` only where
the context says `~c` is apart from `~a` and `~b`; where it can not tell, it adds nothing and
the search leaves the `KU` to the rules. The solved check still asks a product's `KU` an origin
of its own.

Tamarin's forbidden exponentiation (N7, `hasForbiddenExp`, `Contradictions.hs:359-379`, checked
on every system and while sources are precomputed, `Sources.hs:183`) is the last built-in
criterion (`RedundancyForbidden.lean`, `DHGroup/ForbiddenExp.lean`): no `d_exp_0` step reads
`KU(e)` and concludes `KD(g^c)` with `g` without a fresh name and every atom of `c` an atom of
`e` (`forbiddenExp`). Tamarin asks the factors of `c` to be factors of `e` with their
multiplicities; the construction that replaces the step needs each atom once, so the criterion
asks each atom once. Its elimination is that of deconstruction before construction, whose first
pass hands such a step to the theory's block (the base from public names, the exponent from the
atoms of `e`, which the factor invariant makes known, then `ku_exp`), followed by the product
split's. The forbidden pattern `forbiddenExp` reads it off a `d_exp_0` node, with the product
split's reading of the exponent: an atom counts only where the context tells it apart from the
atoms that could cancel it, as the collision splits of the product split do; the closer acts
in the search and while a table of sources is computed. The base must be a public name as
written.

Not done: Tamarin's
other conditions on these rules (the chain that starts at a variable the attacker
already knows); and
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
The criterion sits on top of pairing, the merges and one element out (below), with fresh
names on top of it (below). Deconstruction before construction is not among the criteria: its requirements
read the union's deconstruction `d_union`, whose premise is a union, at which the
normalizer is not argument-wise (below). The construction rule at the union reads the `KU` of two terms whose
elements are the union's, each logged before with its own elements before it, so
only a `coerce` of a union can log it before its elements
(`elementsFirst_of_coerce`). The redundancy elimination (`unionEliminate`)
replaces each `coerce` of a union by a derivation that makes the elements known
first (`unionDeriveKU`): the union deconstruction takes each element out of the
union itself, one at a time, the element is derived the same way, and then the
union is coerced; a pair met on the way is projected, derived from its
components and rebuilt, as pairing's elimination does, so the result still
coerces no pair, and no union deconstruction in it concludes a union, so it
keeps one element out. The derivation concludes
what the `coerce` concluded from facts it had and logs only `KU` actions, so the
trace stays valid with the same labels. It can derive a fact the trace derives
elsewhere, so the eliminations of the two merges run again after it; a merge
drops a step only when an earlier step concluded what it derives, and that step
logged it, so the merges keep the criterion (`elementsFirst_mergeEliminate`).
The frontend decides the package's requirements once per model, in the kernel
(`UnionElements.Requirements`: what eager splitting of pairs asks, the union
symbol a binary constructor with its union deconstruction and its construction
rule, `coerce`, the check that only `coerce`, `iequality` and the union
deconstruction read `KD` of a union, and the carrier's law for the union,
`GTheory.UnionCarrier`, proved once for the multiset theory and kept by the layer
of the model's equations, destructor and ground ones,
`Tamalean/Core/Theory/UnionNormalForm.lean`), and declares it for every model
over multiset union, with or without ground equations. The package has no
forbidden pattern. Its evidence for the checker is eager splitting of a union
(below), whose certificate is the criterion itself.

One element out is Tamarin's chain step at a union
(`RedundancyOneElementOut.lean`). From `KD(a₁ ++ … ++ aₙ)` Tamarin's solver
extends a chain by one rule instance per flattened argument,
`[KD(a₁ ++ … ++ aₙ)] --> [KD(aₖ)]` (`solveChain`, `mkDUnionRule args`,
`Goals.hs`:307-318), so each step of its chains at a union concludes one
flattened argument (a message variable among them counts as an element there,
§3). The criterion (`OneElementOut`) says so of a trace: every step of the union
deconstruction concludes an element of the union it reads, a term that is no
union. Its redundancy
elimination (`oneOutEliminate`) replaces a step that concludes a union `z` from
a union `w` by the steps that take each element of `z` out of `w` itself
(`takeOutStep`: the carrier's law says that the union of an element with the
union of the others is the union, `GTheory.UnionCarrier.takeOut`). The steps
that read the dropped `KD(z)` are answered by what they read it for: a union
deconstruction of `z` concludes an element of `z`, or a union of such elements,
all known already, and goes; a `coerce` of `z` becomes the construction of `z`
from its elements (`unionBuild`: each element's `KU` derived from its `KD`
without coercing a pair, then the construction rule at the union along the
normal form of `z`); an equality check on `z` goes. No other rule reads `KD` of a
union, which the frontend checks (`unionReaderOkB`). Example
(`Test/Redundancy/UnionElements.lean`): from `~a ++ ~b ++ 'c'`, a trace takes
`~a ++ ~b` out and coerces it; the elimination takes `~a` and `~b` out of the
received union, coerces each, and builds `~a ++ ~b` with `ku_mun`. The result
logs only `KU` actions in place of what it removes, so the labels are kept, and
the merges run again after it. The criterion sits on pairing and the merges,
under union elements, whose elimination takes elements out one at a time too,
and fresh names, whose elimination puts in constructions only; it is a condition
on single steps, so every prefix of a trace keeps it. The chain step over the
non-redundant traces reads it (§3.2): its evidence is the union's (`UnionSplit`),
which includes one element out.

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
normalizer has both laws, and so has the layer of a model's equations with ground
equations among them (`verify(sign(m, k), m, pk(k)) = true`): a
ground equation's head normalizes to itself or to its right-hand side, a public
constant or a nullary constructor (`GTheory.ConstructionLaws`,
`RTheory.withDestructors_constructionLaws`, `Tamalean/Core/Normalized/Constructible.lean`).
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
lemma, and so does `certify` (`Tamalean/Test/Search/GroundTables.lean`): the case where
`ku_verify` logs the `KU`, with `verify(?0, ?1, ?2) = sign('m', 'k')`, is closed at once by the
heads of the ground equation's head's two variants (`GroundRules.ruleVariants`: `verify(x, y, z)`
normalizes to `true` or to itself, `Checker.tableMayHead`). Under
Diffie-Hellman or xor a theory-deconstruction rule (`d_exp`, `d_xor`) can conclude a message
with a fresh name from a `KD` without one, so the elimination cannot remove the steps that
read such a `KD`: the criterion's elimination is then the first pass of deconstruction before
construction, which keeps the `KU`, as part of that criterion (below). Over multiset union nothing cancels, and the check descends through the union as Tamarin's
abstraction does (multiset union is irreducible for Tamarin): normalizing a union keeps the
elements of its parts' normal forms, not the parts, so what holds of every element of a union's
normal form and is closed under unions holds of each part's normal form
(`GTheory.UnionGate`, `GTheory.keptAt`, `GTermPattern.argwiseSubterms_transfer`). So
`[In(x ++ y)] --> [Out(x)]` passes, and the union deconstruction `d_union` passes the closure
of the rules that read `KD`. The carrier's construction laws hold because the normal form of a
union is the comb of its elements (`GTheory.ConstructionLaws.of_union`, with ground equations
in the layer `RTheory.withDestructors_constructionLaws_union`). The package sits on top of union
elements: its elimination puts in constructions only, removes steps that log nothing and keeps
every `coerce` of a term with a fresh name, so the elements of a union stay known before it
(`elementsFirst_freshEliminate`), and the merges run again after it (`unionFreshStep`). A trace
that takes a public element out of a received union now builds it with `pub`
(`Tamalean/Test/Redundancy/UnionElements.lean`). All ten registries of the repository's eight models over
multiset union gain fresh names (a census of the frontend's registries; no other registry's criteria
change), and so do the test's models that forward a part of a received union, with and without a
ground equation. The registry of the test's model with `[In(verify(s, m, p))] --> [Out(m)]` keeps
union elements without fresh names. Its forbidden pattern `kdFresh` is a context that places `KD(t)`
in a state, or records it as the conclusion of a step (as a step of a chain of
deconstruction steps is recorded, §3.2), for a `t` no instance of which has a fresh
name: a `t` that after the context's definitions, read in open normal form
(`resolveNorm`), applies no destructor and has no fresh name and no variable but
public-sorted ones (`KD(h($A))`; `KD(?x)` with
`?x = h('c')` among the equations; under signing `KD(verify(sign(~m, ~k), ~m,
pk(~k)))`, whose normal form is `true`; under Diffie–Hellman
`KD(('g'^~x)^inv(~x))`, whose normal form is `'g'`). This is Tamarin's test
(`neverContainsFreshPriv`: no variable of sort message or fresh), which it applies
after its substitution, to terms its constraint systems keep in normal form
(`hasNonNormalTerms`). Its soundness reads that the value of `t` has the normal form
of the value of that reading, and the carrier's construction laws. `KD` of a term whose normal form has a fresh-sorted or an
unsorted variable is not forbidden: the first stands for a fresh name, and the second
may stand for a term with one. The reading is the term as written, not its normal form, in
two cases (`normNodeTerm`): over a carrier structural at constructors, a term that applies a
destructor, and over another carrier, a term whose normal form `normNodeTerm` declines. There
the pattern tests the term as written, which is sound but closes less: over symmetric
encryption `KD(sdec(senc('c', ~k), ~k))`, whose normal form is `'c'`, is not closed.
Neither case arises in a search inside the completeness statements' scope, whose carrier is
structural and whose rules and lemma apply no destructor, so that no term of its contexts
applies one. Before the pattern read normal forms, a search that
solved a premise by an output carrying a cancelling pattern
(`Out(<verify(sign(~m, ~k), ~m, pk(~k)), 'c'>)`) followed a branch with `KD(<true,
'c'>)` in every realization, which no trace the criteria keep realizes, and could run
out of fuel there (`Tamalean/Test/Redundancy/FreshNamesNormalForm.lean`).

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
equations included. They come after normal construction, normal deduction and
pairing, whose eliminations insert steps; theirs only removes steps, so it keeps the
criteria before it. The
frontend also registers the checker's evidence for them for every model with criteria
(`Builtin.evidence`, `Builtin.unionEvidence`), after deciding in the kernel that the
registry's rules derive the knowledge they log or conclude (`MergeFacts`): on a
non-redundant trace two steps logging one `KU`, or concluding one `KD`, are one
step.

Deconstruction before construction is Tamarin's normal-form condition N6
(`Tamalean/Test/Redundancy/DeconstructionFirst.lean`): no step concludes `KD(t)` after a step concluding
`KU(t)`, and a step concluding `KU(t)` after a step concluding `KD(t)` is a `coerce`
unless `t` is a pair or an application of a symbol at which the carrier is not
argument-wise (`nonArgwiseHead`; under Diffie–Hellman `exp`, `mult` and `inv`, under
xor `⊕`). The last exception makes the criterion weaker than N6, which asks for the
`coerce` there too (but at an inverse), so a theorem over the traces it keeps holds on
more traces. It asks what the checker enforces: the checker orders the two steps for
every term and adds the `coerce` only where the term is an application of a symbol
at which the carrier is argument-wise (`Reduction.kdBeforeKu`), since elsewhere a value
need not be an application of that symbol (`exp(<'a', 'b'>, one)` normalizes to
`<'a', 'b'>`, which pairing forbids to `coerce`). Tamarin's solver enforces the same:
its simplifier orders the two (`exploitUniqueMsgOrder`, `Simplify.hs`), and its
search rejects a `coerce` of a pair, an inverse or a product (`illegalCoerce`,
`Goals.hs`); neither asks the step with the `KU` action to be a `coerce`. The
elimination still puts a `coerce` at every term that is not a pair, which is more than
the criterion asks (`Test/Redundancy/DeductionOrderXor.lean`: a sum the attacker builds
after he receives it is kept, which N6 drops). It comes after the merges, which it needs. Its redundancy
elimination is the built-in criteria's, with normal deduction's first pass (below), which
on a model without theory symbols drops every step that concludes `KD(t)` for a `KU(t)`
concluded before it, with the equality checks and `coerce`s that read it, and moves a
destruction that read it down its equation (`rebaseOnto`) to the first argument the
attacker has by deconstruction; the second pass turns a construction of a `KU(t)` after
a `KD(t)` into `coerce t` (`coerceKnown`). An earlier first pass for models without
theory symbols alone, a removal with the same rebasing, is deleted: the built-in
criteria's first pass covers those models too. The frontend proves the carrier's law
that no construction concludes an application of another symbol at which normalization
is argument-wise (`GTheory.KeepsArgwiseRoots`; a structural normalizer has it, and the
layer of a model's equations keeps it, `RTheory.withDestructors_keepsArgwiseRoots`), decides a
check of the registry once per model in the kernel (`DeconstructionFirst.okB`: fresh
names from `fr` alone, the merges' requirements, `coerce`, only the attacker's `coerce`,
`pub`, `gen_fresh` and construction rules concluding `KU`, rules concluding `KD` that
log nothing, and every rule reading `KD` the equality check, `coerce`, or a destruction
whose walk down its equation is closed under the registry's rules, `walkClosed`, and
goes through argument-wise symbols only, `walkArgwise`), and declares both
(`DeconstructionFirst.Requirements`) for exactly the models that pass: those without an
equational builtin, with or without ground equations. A theory-deconstruction
rule (`d_exp`, `d_xor`) has a `KD` premise that does not carry its conclusion, so a model
over Diffie-Hellman or xor fails the check; there the first pass answers such a rule with
the theory's block (below). Multiset union's
version is still to come: `d_union` reads `KD(N)` of a union `N` and concludes
`KD` of an element `x` of `N` (one element out, above), which need not be an argument of the
construction that built `N` first (`N = a ++ b ++ c` built from `a ++ b` and `c`, `x = a`), so
the walk cannot descend. A later `coerce` of such a part needs its `KU`, which only a construction from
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
construction tells no two lemmas without `KU` apart: its elimination keeps the labels
apart from `KU` actions, in order, so such a formula has the same truth value on a
trace and on its elimination (Tamarin's Lemma 19, below).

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
one criterion (`DeductionOrder.freshStep`, `Builtin.criteria`), with the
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
  (`constructionLaws_withDestructors`, with ground equations or without);
- the group's law above.

A model that fails the check gets an error that names its rules that fail, and is declared
without criteria. The check is needed: an instance of `[In(x^e)] --> [Out(x)]` at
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
`Shapes` in that test file, whose model fails it on its other rules
(`Tamalean/Test/Redundancy/DeductionFresh.lean`, where the kernel evaluates the elimination on
traces). Tamarin applies the condition under xor too (below).

The criteria with normal deduction, deconstruction before construction and fresh names are
generic in the theory, so a model without theory symbols has them too, with the theory that has
none (`TheoryDeduction.empty`, `RedundancyDeductionOrderFree.lean`). Their requirements are then
the checks their proofs read, which the kernel decides once per model: the registry's shape,
`coerce` and fresh names from `fr` alone, the rules that read `KD`, no commutative symbol, the
carrier's law that keeps argument-wise roots, and what building a term from public names needs
(`DeductionOrder.Requirements.ofEmpty`, `DeductionOrder.FreshRequirements.ofConstruction`). That
is less than the requirements of fresh names and of deconstruction before construction among
the built-in criteria. There they keep exactly the traces that meet
pairing, the two merges, deconstruction before construction and fresh names
(`Builtin.nonRedundant_iff_empty`), the traces of the built-in criteria
with fresh names and deconstruction before construction: MinimalPSK and a model with `signing` in
`Tamalean/Test/Redundancy/BuiltinWithoutTheory.lean`. Every model without theory symbols and without a
union whose rules pass these checks declares them; a model that fails one keeps the built-in
criteria. Their data list eight forbidden patterns where those of the built-in criteria list two,
so a leaf the pattern of fresh names closes is reported as closed by `forbidden pattern 7`, where
it was `forbidden pattern 1`. `Witness.nonRedundantB` decides them on such a model
(`Builtin.nonRedundant_of_nonRedundantB`), so `certify` reports an attack
over them in the strong form, as over the built-in criteria, and reports a trace that passes
that check as it is built: their elimination orders deconstruction before construction in one
pass, which could move a deconstruction before a `coerce` of another term
(`Tamalean/Test/Search/SolvedCheck.lean`).

What it changes in a search. Of the 97 files whose `certify` statistics are compared (209 plans,
83 attacks and witnesses, the Diffie-Hellman example and every test over Diffie-Hellman among
them), no plan, attack or witness changes: none of their searches reaches a context with a `KD`
of a term without a fresh name. The kernel's time grows by 1.0 s in all (+0.9 %), from the check
of the rules and the carrier's laws, about 0.05 s to 0.2 s for each model over Diffie-Hellman. A
lemma on `KU` that the criteria without fresh names do not prove now holds over a model's
non-redundant traces, as in Tamarin: under a model over Diffie-Hellman that sends `h('c')`,
`KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i`, which the trace that receives `h('c')` and
coerces it violates, and which `certify` proves with the `coerce` case closed by `kdFresh`.

Under xor the ordering and the condition are one criterion too, as under Diffie-Hellman
(`DeductionOrder.freshStep`, `Builtin.criteria`), for every model over xor
with normal deduction,
with the pattern `kdFresh` and the evidence's flags `freshNames` and `kdBeforeKu`.
`d_xor_0(~n ⊕ 'c', ~n)` concludes `KD('c')`, which the first pass answers by `pub('c')`. Xor's block for a `d_xor_0` whose
`KD` premise the run has only as `KU` (`Xor.DeductionRequirements.orderClosure`,
`Theories/Xor/DeductionOrder.lean`) cannot only construct, as the group's does: after the
attacker builds `~a ⊕ ~b` from `~a` and `~b` and then receives it, `d_xor_0(~a ⊕ ~b, ~b ⊕ ~c)` on a
received `~b ⊕ ~c` concludes `KD(~a ⊕ ~c)`, and the run knows `~c` only inside `~b ⊕ ~c`, which no
construction cancels. The block makes the conclusion known by the leaves of the two premises, as
normal deduction's closure does (above): `ku_xor` where two parts share no summand, and `d_xor_0`
on an extracted leaf where they share one, here `d_xor_0(~b ⊕ ~c, ~b)`, a `coerce` of `~c` and
`ku_xor(~c, ~a)`. Unlike the closure, it derives a part's `KU` from its `KD` without coercing a pair
(`kuFromKD`), takes `d_xor_0` only to a sum the run does not know, and builds a sum without a
fresh name from public names. So the pass's run has xor deconstructions that the trace has not
(`OrderClosure.singles`), and a later step of the trace may read what one of them concluded: the
pass copies an xor deconstruction only where no such step of the run concluded its premise
(`kdBySingle`), and hands it to the block otherwise. The requirements are the first pass's, with
the check that the carrier's commutative symbols are xor's, which the kernel decides
(`Xor.DeductionRequirements.order`), and fresh names': the check of the rules
(`FreshNames.constructOkB`), the carrier's construction laws, proved for xor with the model's
destructor equations (`Xor.constructionLaws_withDestructors`: xor's normalizing constructor builds
a comb of `⊕` over summands of its arguments, or `zero`), and that a normal form at `⊕` is a
normal application (`Xor.DeductionCarrier.normalApp_of_normal`: its arguments have its summands
between them, each once, and neither is `zero`). Of the repository's registries over xor, the 20 with normal deduction have deconstruction before
construction with fresh names; the full registries of the two models with ground equations have
neither (a census of the frontend's registries; no registry over another theory changes)
(`Tamalean/Test/Redundancy/FreshNamesXor.lean`, where the kernel evaluates the elimination on
traces that receive a public name, project one, cancel a pad and deconstruct a sum the attacker
built, and where `certify` proves `KU(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j & #j < #i` over a model
over xor that sends `h('c')`, with the `coerce` case closed by `kdFresh`). What it changes
in a search: of the 108 files whose `certify` statistics are compared (223 plans, 92 attacks and 24
witnesses, LAK06's, XorGap's and every test over xor among them), no plan, attack or witness
changes, and no verdict: none of their searches reaches a context with a `KD` of a term without a
fresh name. The model's file takes about a second longer, for the kernel's checks of the
requirements.

The ordering under xor needs nothing of the theory beyond the first pass's block: the second pass
reads only `coerce` and the shape of the registry's rules, which normal deduction's requirements
give. The checker's evidence orders a deconstruction before a construction of one term
(`kdBeforeKu`), which the search reads, so a chain that waits at a message variable is closed by
the cycle of the ordering, as in a model without an equational builtin: the secrecy of a name under
a protocol over xor that wraps what it receives under a key the attacker has, on which `certify`
ran out of fuel, is proved by a plan of 27 nodes
(`Tamalean/Test/Redundancy/DeductionOrderXor.lean`). No plan, attack, witness or verdict of the
108 files whose statistics are compared changes, LAK06's and XorGap's among them, and the failure
reports of LAK06's READER lemma and of XorPairGap stay as they were: none of their searches reaches
a leaf that the ordering closes.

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
in a state, a premise of a node, and where it records it as a conclusion of a step, and its author's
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
for every model with criteria (`Builtin.evidence`, or
`Builtin.unionEvidence` for a model over multiset union, each with its certificate,
`Builtin.evidence_sound`, `Builtin.unionEvidence_sound`). There are four such reductions, and the checker over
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
`exploitPrem`); it orders a logged `KU(t)`, for an application `t` of a symbol
that is no transparent head, after every `KD(t)` the context has in a state or as a
recorded conclusion at another slot, so that its step is a `coerce`, as Tamarin's
simplifier orders them (`exploitUniqueMsgOrder`), also at a slot whose step is
known: a step there that is no `coerce` closes the branch; where a step concludes
the `KD(t)` it orders the two for every `t`, a message variable too; and it splits
a logged `KU` of a pair into its components' `KU`, as Tamarin's `insertAction` does, and never solves the
pair's own `KU` as a goal; a `KU` of a public name is no goal either, as in Tamarin.
In all of this it compares terms after the context's definitions, read once per
node (`eagerMoves`), as Tamarin compares them after its substitution
(`substSystem`): two loggings recorded under two patterns that the equations make
one message are merged, and a logged `KU(?x)` that they make a pair's is split.
It splits a logged `KU` of a union into the `KU` of the parts that denote elements, and never solves the union's own `KU` as a goal, as Tamarin does not;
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
instead, and the sources sound over every trace keep the case that the attacker received
it, which no pattern closes: `certify` fails on
`K(h('c')) @ i ⇒ ∃ j. KU('c') @ j` there, and proves it with a source certified under the
criteria that has the construction alone (§1.3,
`Tamalean/Test/Sources/SourcesUnderCriteria.lean`). The search of the step
tactics (`chase`, `refute`) closes leaves by the search's closer only; `certify_leaf`
closes the rest. `certify` merges two recorded conclusions `KD` of one term too, whatever
the nodes' rules (`mergeMoves`), among them the deconstruction steps of the chains the
search unfolds (§3.2), where the ordering of a concluded `KD` of a variable is taken
too.
What these tests still do not read, so that an open leaf can have it:
- terms are compared after the context's definitions in normal form, except where the
  reading keeps a term as written (`normNodeTerm`: over a carrier structural at
  constructors a term that applies a destructor, over another carrier a term whose normal
  form it declines): two loggings of such terms that are equal only modulo the theory are
  not merged;
- for a `KD` in a state, the ordering is proposed for an application of a symbol
  that is no transparent head; such a `KD` and a logged `KU` of one fresh name, of
  one variable or of one pair are not ordered by the search (the reduction accepts
  them). For a `KD` that a step concludes it is proposed for every term;
- which logged `KU(t)` the search solves by the rules that log it is still decided
  on the term as recorded (`kdForbidden`), so a `KU(h($A))` is solved through its
  sources, whose `KD` cases the pattern then closes;
- Tamarin's chain condition N6′ as a condition of its own (above).

`certify_all_traces` runs the same search with the data of no criteria, where it
neither splits eagerly, merges nor orders and closes no leaf by a pattern, and
its plan is checked over every trace (`checkLeafPlan_sound_all`). `set_option
tamalean.certifyStats true`, off by default,
has `certify`, `certify_all_traces` and `certify_leaf` log the size of the plans
they check, their eager splits and merges, and the traces they are checked over,
for measurements only (the proof is the same).

## 9. Trace reasoning not currently automated

The active checker does not provide general automation for:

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

**Trace induction is Tamarin's.** `certify by_induction` (and
`certify_all_traces by_induction`, `refute_enter by_induction`) proves a lemma by
Tamarin's induction (`ginduct`, Tamarin's `Theory/Constraint/System/Guarded.hs`): a
trace that violates the lemma has a shortest prefix that violates it, and on that
prefix the lemma holds before the last position. The tactic refutes the step case
of each conjunct (`Induction.stepCases`, in
`Tamalean/Engine/Search/InductionStep.lean`): the seed of the conjunct, the
restrictions, the hypothesis of every conjunct, and the constraint `last L`, the
prefix's last position, Tamarin's `sLastAtom`. The hypothesis is the conjunct
relativized to the positions before `L`, as Tamarin writes it with `last`: each
time point of a universal block gets the disjunct `¬(#t < L)` (Tamarin's
`last(#t)`), each of an existential block the conjunct `#t < L` (`¬last(#t)`). The
checker reads `last L` as Tamarin does (`Tamalean/Engine/Proof/Constraints/Last.lean`):
a node, an observed action or an end of an edge after `L` is a contradiction
(`lastClash`, Tamarin's `NodeAfterLast`), and an instance of a universal drops
what `L` decides. `Induction.holdsNonRedundant_of_stepCases` and
`Induction.holds_of_stepCases` (`Tamalean/Core/Search/InductionStepSound.lean`)
prove the lemma under its restrictions from refutations of its step cases, over
every trace and over the traces criteria keep where they keep the prefixes of the
traces they keep (`RedundancyCriteria.PrefixClosed`, proved for the built-in
criteria and each of their parts, and for union elements,
`Tamalean/Core/Proof/Checker/RedundancyPrefixClosed.lean`);
the tactics find the instance for the statement's criteria. A lemma against the
full attacker is first taken to the registry's attacker, as any lemma is.
Restrictions are read as Tamarin reads them: one that holds on every prefix of a
trace it holds on (`NNFFormula.safeIn`, which takes Tamarin's safety formulas and
more) is a formula of the step case; any other is also part of the hypothesis, as
Tamarin conjoins it to the counterexample. Also:

- the induction asks of a lemma what its proof needs (`Induction.casesReady`): the
  lemma and its restrictions are closed; each conjunct, under the restrictions
  that may fail on a prefix, holds on the empty trace, Tamarin's base case
  (`holdsOnEmpty`, a sufficient check: an action is false there and a negated
  one true, an ordering or an equation counts only where it holds at every
  valuation; a lemma each of whose universal blocks has an action in its guard
  passes); and every existential time point of a hypothesis is guarded by
  an action or an equality, so that a witness on the prefix is one of its
  positions, which a lemma and restrictions Tamarin takes as guarded meet. A
  lemma that fails one, and criteria without `RedundancyCriteria.PrefixClosed`,
  are refused with the reason;
- two nodes at `#t` and at `L` are known to be different positions only where
  they are of different rules (Tamarin also compares their instances);
- `certify_never_stuck_cases` (§6.1) states that `certify by_induction` proves
  a lemma whose step cases are of the scope, reports an attack on it, or runs
  out of fuel, over criteria that keep prefixes;
- the search marks the hypotheses (`CriteriaData.hypotheses`), and a heuristic sees
  which moves work on their instances (`Candidate.hypothesis`). By default `certify
  by_induction` ranks a step case by the model's heuristic, Tamarin's smart ranking
  unless the model gives another, with nothing of its own for the hypotheses, as
  Tamarin ranks a step case as any system (`Heuristic.forInduction`): an instance's
  disjunction is split right after the chain goals, and the actions its branch adds
  are solved before the `KU` goals. Where the model's heuristic is the search's own
  order, Tamarin's treatment of the hypotheses within it ranks them
  (`Heuristic.induction`). A `ranked_by` clause replaces either. The hypothesis's
  `last(#t)`, written `#t ≮ L`, is split into `#t = L` and `L < #t`, the second
  closed at once (`lastClash`), where Tamarin identifies `#t` with the last
  position (`insertLast`): one split and one leaf more per instance. NSLPK3's
  `types`, restated over its non-redundant traces, is proved so, by plans of 37 and
  39 nodes; in the search's own order it gives no verdict within 10 minutes.
  `dh.spthy`'s `types`, restated so too (`Types.types`), is proved by a plan of 58
  nodes
  (`Examples/DH/Types.lean`). The step tactics after `refute_enter by_induction`
  do not mark the hypotheses;
- `certify` and `certify_all_traces` run the searches of the step cases at once,
  and those of the conjuncts of a lemma that is a conjunction at the top
  (`onEachPartSearched`): each part is prepared in order, its search started as a
  task of Lean's thread pool while fewer than `tamalean.threads` run (`0`, the
  default: no bound but the pool's size, every hardware thread unless `lean -j`
  says otherwise; `1`: one part after the other, as before), and the parts are
  closed in order. Each part's search is the one it has alone, so the plans,
  the messages and the first error are the same whatever the number. Tamarin
  evaluates the cases of every proof step it reaches in parallel
  (`cutOnSolvedDFS`, `lib/theory/src/Theory/Proof.hs:902-933`); here one part's
  search runs on one thread: tasks inside the search were slower than the search
  alone on WireGuard, all of them reading the same shared inputs and calling the
  interpreted code of the model and the theories;
- the `.spthy` reader reads `[use_induction]` and `[sources]` and drops them: a
  lemma is proved by induction where its proof says `certify by_induction`.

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
  proved by `certify` over the model's source tables
  (`CertifiedProofs.lean`, collected in `SpthyLemmas.lean`), and so is every
  all-traces lemma of the model read from the file itself
  (`Tamalean/Test/Spthy/MinimalSpthy.lean`), by bare `certify` over the tables the
  frontend computes from its registry. The running/fresh-or-reveal statement is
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
  the source tables. The plan-taking tactics (`check`, `check_open`,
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
2. **Using structured sources on open checker queries** — moderate to high.
   In addition to unification, this requires conditional source cases and
   propagating query equations through contexts, reductions, plan checking, and
   soundness. This is the correct next design if Tamarin-style preprocessing is
   the goal.
3. **Unification modulo rewrite/AC/DH-style theories** — high. This requires
   finite variants or theory-specific unification and completeness arguments;
   the certified normalizers (§7) decide equality modulo the theory, but the
   matcher is free-term and is not close to providing it accidentally.

A broad `KU(?x)` source inspects the context with its guard (the honest freshness evidence
the plan has exposed, for a fresh name's entry). Conditional producer equations would make
structured sources selectable for an open query.

A step's rule, premises and conclusions are read off its node, and two steps
are ordered by `ltIdx`. First-class conditional
source selection with query-side substitution is larger because the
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
`omega` and `grind` where the leaf is a Lean goal, none of `certify`'s; the
verified Boolean checker has the narrower behavior documented in Sections 3 and
4, and the search judges a leaf closed by it.
