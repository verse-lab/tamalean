# Limitations

This document says what Tamalean's theorems state, what they rest on, what is outside their scope,
and which completeness gaps remain. The Lean sources cite its sections by number.

## Summary

**What a theorem states.** A lemma read from a `.spthy` file, or stated as
`model.Holds (tamarinFormula …)`, holds on every trace of the protocol against the textbook
attacker, the attacker of the message deduction rules of Tamarin's publications, which applies every
function symbol, destructors included, with terms taken modulo the model's equations
([§3](#3-attacker-deduction), [§7](#7-term-theory-and-rewrite-semantics)). The semantics is
Tamarin's, with deliberate differences: the attacker's `fr` logs a built-in `Fresh` action, and
freshness is stated on it
([§3.1](#31-deliberate-differences-from-tamarin-fr-logs-an-action-freshness-is-stated-on-it));
and time points range over the natural numbers.
The `.spthy` reader states no lemma that mentions `KU` or `KD` against the textbook attacker: the
command names the layer of each, the non-redundant traces (`restating_non_redundant [l]`) or every
trace of the registry's attacker (`restating [l]`), and a lemma it does not name is an error
([§8](#8-lemmas-that-mention-ku-and-redundancy-criteria)).

**What is trusted.** The Lean kernel, with the axioms `propext`, `Classical.choice` and
`Quot.sound`; the definitions a theorem is stated with (the trace semantics, the attacker's rules,
each builtin's equations); and, for a model read by a front end, its translation into Lean
([§5](#5-the-front-ends-and-the-property-dsl)). The search is not trusted: the kernel checks every
plan it finds, with a checker whose soundness is proved, and every attack trace it reports
([§6](#6-refutation-plans-and-automation)). The option `tamalean.check "native"`, used only by
the theorems under `Tamalean/Examples/Native/`, also trusts the Lean compiler, and `"none"` proves
nothing.

**What is out of scope.**

- Equational theories other than Diffie–Hellman, xor, multiset union, the module of group
  elements over the ring of exponents (`builtins: diffie-hellman-additive`, which is not Tamarin's)
  and additively homomorphic encryption (`builtins: additive-homomorphic-encryption`, neither)
  or one the model supplies (`with_theories`, [§7.4](#74-theories-described-per-symbol)),
  at most one per model, with destructor equations and ground equations on top. Any other
  equation is an error ([§7](#7-term-theory-and-rewrite-semantics)).
- Models over the module of group elements: the carrier has tables of variants at `mult`, `gmult`
  and `exp` alone, and there is no source table, neither over every trace nor for the traces the
  criteria keep ([§7.3](#73-the-module-as-a-builtin)).
- Models over additively homomorphic encryption: there is no source table, neither over every
  trace nor for the traces the criteria keep
  ([§7.5](#75-additively-homomorphic-encryption-as-a-builtin)).
- In a `.spthy` file: diff mode and equivalence lemmas, `last`, predicates, macros, processes, the
  nat sort, `rule (modulo AC)`, `#include`, unguarded lemmas or restrictions, and lemmas that
  mention `KU` or `KD` that no clause of the command names. Each is an error
  ([§5](#5-the-front-ends-and-the-property-dsl)).
- All-traces lemmas that mention `KU`: `certify` refuses them over every trace; they are proved over
  the non-redundant traces, or over every trace with `certify_all_traces` or by hand from
  `refute_enter` ([§8](#8-lemmas-that-mention-ku-and-redundancy-criteria)).
- Protocol rules that apply a destructor (`sdec(c, k)` in a rule): Tamarin accepts them, as does
  rule validity, which has no notion of destructor; the frontend rejects them, and the engine,
  whose protocol rules are constructor-only against the destructors it infers from the model's
  equations (`GRuleRegistry.rules_constructorOnly_of_default_protocol`), refuses them
  ([§7](#7-term-theory-and-rewrite-semantics)).
- Lemmas that apply a destructor: the `.spthy` reader rejects them, and `certify` refuses them
  against the textbook attacker; stated against the registry's attacker, they are outside the
  completeness statements ([§6.1](#61-the-completeness-statements-and-their-gaps)).
- Lemmas whose universals bind a variable below a product, an exponentiation or a union in their
  guards: `certify` runs on them but warns that they are outside the completeness statements
  ([§6.2](#62-universals-that-bind-a-variable-below-a-product-in-their-guards)).
- Models over multiset union: they keep their own redundancy criteria and are outside the
  completeness statements ([§6.1](#61-the-completeness-statements-and-their-gaps),
  [§8](#8-lemmas-that-mention-ku-and-redundancy-criteria)).
- A source table's entries are not applied to each other, as Tamarin applies its one-case sources
  to its other sources, and under Diffie–Hellman and xor tables exist only for the traces the
  criteria keep ([§2](#2-default-source-analysis)). Matching is syntactic, and only an equation at
  a symbol with a table of variants is split on its variants
  ([§1.2](#12-matching-is-syntactic-comparison-is-modulo-the-theory)).
- The search is one greedy pass with no backtracking, bounded by fuel
  ([§6](#6-refutation-plans-and-automation)). Some reasoning is not automated: arbitrary
  arithmetic on time points, joint reasoning across observations
  ([§9](#9-trace-induction-and-reasoning-that-is-not-automated)).
- Well-formedness of a step's valuation is proved only for some registries
  ([§7.1](#71-well-formedness-of-a-steps-valuation-is-not-enforced)).

**Completeness.** For every model, seed and lemma in the scope of
[§6.1](#61-the-completeness-statements-and-their-gaps), `certify` ends in a proof the kernel
checks, an attack the kernel checks, or out of fuel, whatever heuristic orders the moves
(`certify_proves_lemma`, `certify_never_stuck`). `certify` checks the scope before it searches and
warns about a lemma outside it. For a model without an equational theory and without ground
equations, the statements take no hypothesis beyond the scope. Over the additive builtins and
supplied theories with tables of variants, they need laws of those tables, which the frontend does
not prove. Over Diffie–Hellman, xor or ground
equations they hold modulo five gaps, the fields of `CarrierGaps`, each with its residual cases
and examples in [§6.1](#61-the-completeness-statements-and-their-gaps):

| Gap | What is not proved for every carrier |
|---|---|
| `realized` | the trace read off a solved leaf realizes the leaf |
| `equation` | an open leaf with an equation it does not satisfy has a move |
| `sort` | an open leaf with a sort condition it does not meet has a move |
| `reducible` | an open leaf with a reducible instance of a normal-form condition has a move |
| `trace` | no open leaf fails only the check of the trace read off it |

## Contents

1. [Sources and matching](#1-sources-and-matching)
   - [1.1 Using a source is directional matching](#11-using-a-source-is-directional-matching)
   - [1.2 Matching is syntactic; comparison is modulo the theory](#12-matching-is-syntactic-comparison-is-modulo-the-theory)
   - [1.3 Source selection is first-match](#13-source-selection-is-first-match)
   - [1.4 Which sources the tactics read](#14-which-sources-the-tactics-read)
2. [Default source analysis](#2-default-source-analysis)
3. [Attacker deduction](#3-attacker-deduction)
   - [3.1 Deliberate differences from Tamarin: `fr` logs an action, freshness is stated on it](#31-deliberate-differences-from-tamarin-fr-logs-an-action-freshness-is-stated-on-it)
   - [3.2 Chains of deconstruction steps](#32-chains-of-deconstruction-steps)
4. [Formula reductions and contradiction checking](#4-formula-reductions-and-contradiction-checking)
   - [4.1 How leaves are closed](#41-how-leaves-are-closed)
5. [The front ends and the property DSL](#5-the-front-ends-and-the-property-dsl)
6. [Refutation plans and automation](#6-refutation-plans-and-automation)
   - [6.1 The completeness statements and their gaps](#61-the-completeness-statements-and-their-gaps)
   - [6.2 Universals that bind a variable below a product in their guards](#62-universals-that-bind-a-variable-below-a-product-in-their-guards)
7. [Term theory and rewrite semantics](#7-term-theory-and-rewrite-semantics)
   - [7.1 Well-formedness of a step's valuation is not enforced](#71-well-formedness-of-a-steps-valuation-is-not-enforced)
   - [7.2 The exponent ring and the module against prime-order groups](#72-the-exponent-ring-and-the-module-against-prime-order-groups)
   - [7.3 The module as a builtin](#73-the-module-as-a-builtin)
   - [7.4 Theories described per symbol](#74-theories-described-per-symbol)
   - [7.5 Additively homomorphic encryption as a builtin](#75-additively-homomorphic-encryption-as-a-builtin)
8. [Lemmas that mention `KU`, and redundancy criteria](#8-lemmas-that-mention-ku-and-redundancy-criteria)
9. [Trace induction, and reasoning that is not automated](#9-trace-induction-and-reasoning-that-is-not-automated)
10. [What is proved for MinimalPSK](#10-what-is-proved-for-minimalpsk)

## 1. Sources and matching

### 1.1 Using a source is directional matching

A graph source applies where its goal matches the goal it is asked about: an action source matches
its goal's action against the logged action (`GraphSource.useAtAction?`), a premise source its goal
node's instance against the node's (`GraphSource.useAtPremise?`). The match may rename the goal's
metavariables (`KU(?0)` matches `KU(?17)`), instantiate one with structure (`KU(?0)` matches
`KU(senc(?4,?5))`), and repeat one where the query subpatterns it faces are syntactically
identical. It does not match a structured goal against an open query metavariable:

```text
goal:  KU(senc(?m, ?k))
query: KU(?x)
```

Nor does a nonlinear goal `pair(?x,?x)` match `pair(?a,?b)` by adding `?a = ?b`. This is safe:
the source does not apply, and the reduction takes the cases of the next source, or of the rules.
A source for an open query needs a broad goal such as `KU(?x)`, and can inspect the context with
its guard. The reverse match would impose `?x = senc(?m, ?k)`, which a source's certificate
(`GraphSource.ExtendsOn`) does not cover unless the use returns it and adds it to each case.

### 1.2 Matching is syntactic; comparison is modulo the theory

Matching (the projection matcher, the use of a source) works in the free term algebra: there is no
matching modulo AC, Diffie–Hellman, xor, multisets or user equations, and no finite-variant
preprocessing. Unification modulo the theory is limited to the unification of a new node with its
goal, which is valid for every carrier, and to first steps for the equational theories. Comparison,
by contrast, is modulo the theory (end of this section).

**Unifying a new node with its goal.** A reduction that adds a node (`solveAction`,
`solvePremise`, `chainStep`) unifies the rule's pattern with the goal, as Tamarin does when it
inserts a node (`Engine/Proof/Checker/NodeBinding.lean`). A rule parameter that faces a pattern is
bound to it; an equation between two applications of one symbol is decomposed only where the
carrier normalizes argument-wise at that symbol (`GTheory.splitsAt`), or at a symbol of the theory
that keeps its arguments at the declared arity (`GTheory.keepsArgs`: a table's kept symbols,
as the tally's `henc` and `pk`); every other pair stays an equation of the case, which the closers decide modulo the
theory. The same holds of the equation with which a chain ends (`unifyParts`) and of `decomposeTermEq`; the
closers' own split of the context's equations (`alignArgwise`) reads `GTheory.argwise` only. It
differs from Tamarin's:

- not modulo the theory: under Diffie–Hellman `exp(?y, ?z) = exp('g', ~a)` stays whole and does
  not give `?y = 'g'`; the closers or the moves below handle it;
- no substitution into the rest of the context: a metavariable that faces a rule pattern stays in
  an equation, read as its definition (`ctxDefs`). Tamarin applies the unifier to the whole
  constraint system; here that is the reduction `substitute` (§4), which the search takes at once;
- not sorted: a sorted parameter (`~x`, `$A`) is bound whatever the sort of what it faces, and one
  that faces a function application keeps its equation, where Tamarin's sorted unification rejects
  the pair. The closers `sortedClash` and `atomDistinctClash` decide these (see also §3.2).

**Unification modulo the equational theories: first steps only.** Checked reductions, not a
unification algorithm, solve an equation with an application of a symbol that has a variant table,
or an equation in a group the carrier records (`Engine/Proof/Checker/SolveFor.lean`), and cancel a
factor in a ring it records (`Engine/Proof/Checker/GroupMoves.lean`).
Under Diffie–Hellman and xor the frontend
records a variant table for `exp` only, and two groups: the Diffie–Hellman exponents (`mult`,
`inv`, `one`) and the xor sums (`⊕`, `zero`). Multiset union, with no inverses and no unit, is no
group, and its equations are not solved so. An equation at a union the carrier records
(`GTheory.unions`, an associative and commutative symbol with no further equation) is split by
`splitAtoms` on the ways to distribute the elements of one side over the parts of the other, where
that side's parts are names, metavariables sorted fresh or public, or applications of argument-wise
symbols:
`comb(?x, ?y) = comb(~a, ~b)` gives `?x = ~a ∧ ?y = ~b` and `?x = ~b ∧ ?y = ~a`. It does not apply
where both sides have other metavariables. A theory's table records every symbol that is only
associative and commutative as a union (`SymbolNormalizer.unions`), and the layer of a model's
equations and a list of theories (`TheoryList`) keep them: multiset union, and the `comb` of
`Tamalean/Examples/UserTheory`.

| Reduction | What it does | Example |
|---|---|---|
| `variants` | one case per variant of the table (`GTheory.variants`; five for `exp`); the case that keeps the application gets Tamarin's N1 (`Constraint.irreducible`) | `variants t t` splits a `KU` term the search chases by the rules (§3.2), and an application at which the occurs check stops on its way to a metavariable (`occursSplitTargets`): in `?0 = <?1, exp(?0, ?3)>`, `exp(?0, ?3)`, whose five cases the search closes (Tamarin's unification fails such an equation by its occurs check); and an atom below the group's symbols of a failing group equation, or of a sort condition's group term, where the counting closers (below) stop, since its value may be a product (`groupTargets`): in `isFresh(?2)` with `inv(exp(?0, ?1)) = ?2`, `exp(?0, ?1)`, whose cases `?1 = one` and the collapse of a tower end at solutions, and the other three close (`Tamalean/Test/Search/NestedVariants.lean`). Tamarin computes the variants of every reducible subterm of a rule before the search (`variantsProtoRule`, `lib/theory/src/Theory/Tools/RuleVariants.hs:60-80`) |
| `defVariants`, `sortVariants` | the same split on a metavariable's definition or on a sort condition | `~x = ('g'^~a)^?y` gives four cases (`~x = 'g'^~a` with `?y = one`, …), none solvable |
| `irreducibleEq` | decomposes an equation of two irreducible applications of one symbol | |
| `solveFor` | solves for a metavariable that occurs once, at the group's level, with coefficient `±1` (`SymbolGroup.Law`); one case, as the unifier in a group is one definition | `?E·~y = ?F·~x` gives `?E = ?F·~x·~y⁻¹`; `?m ⊕ ~k = ~n ⊕ ~k` gives `?m = ~n` |
| `splitGroupAtoms` | two atoms of a group equation: equal or apart (excluded middle); one pair at a time, once per path; the search splits two hashes or two pairs with as many arguments, two applications of one symbol with as many arguments that the leaf marks irreducible, a name and a sorted metavariable of its sort, or two sorted metavariables of one sort; Tamarin's AC unification matches the factors instead | `h(?0) = h(?3)·~a·~b⁻¹`: `h(?0)` vs `h(?3)`, then `~a` vs `~b`. From `exp(?0, ?1) = ?0·?1`, the split on the variants of `exp` leaves `exp(?2, ?1·?3) = ?1·exp(?2, ?3)` with both `exp` irreducible: equal, `irreducibleEq` gives `?1·?3 = ?3`, solved for `?1`, and the search ends where every equation holds; apart has no move and no solution, which only a count of atoms through the product shows (`Tamalean/Test/Checker/GroupAtoms.lean`). Tamarin never reaches that leaf: it drops a unifier that makes a term that is no normal form (`substCreatesNonNormalTerms`, `lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161`) and finds the solution in the variant where the exponent is `one` |
| `nameTerm` | a sort condition on a group term moves onto a new metavariable, which `solveFor` then solves | `isFresh(?x·?y)` gives `isFresh(?k)`, `?y = ?k·?x⁻¹` |
| `changeVar` | in a torsion-free group (`GTheory.torsionFree`), a step of Euclid's algorithm on two unsorted variables' coefficients: `?x = ?k·?y^(-q)` at a new `?k`, which every value of `?x` meets at `?k = ?x·?y^q` | `?x·?x·?y·?y·?y = ~a` gives `?k·?k·?y = ~a`, which `solveFor` solves |
| `root` | in a torsion-free group, where `l·r⁻¹` is `(?x·b⁻¹)^g`: `l = r` becomes `?x = b`, since `z^g = 1` only for `z = 1` | `?x·?x = ~a·~a` gives `?x = ~a` |
| `cancel` | in a commutative ring the carrier records (`GTheory.rings`: a table's ring entry, as the exponents of `diffie-hellman-additive`), a factor of every monomial of both sides that is never zero (`Checker.neverZero`) cancels, one factor at a time: `c·a = c·b` becomes `a = b` (`SymbolRing.CancelLaw`: normal forms denote integer polynomials, which have no zero divisors). A factor that may be zero stays: `?z·?x = ?z·?y` holds for `?z = DH_zero` | `~b·?y = ~a·~b` gives `?y = ~a` |

Limits:

- The kernel checks that a split's cases cover every solution (`SymbolVariants.Cover`, proved for
  `exp` under Tamarin's Diffie–Hellman theory), never that a case is a unifier: a case that is none
  is unsatisfiable and stays until a leaf closes it.
- Termination of unification is not proved, nor the finite variant property; a search that does
  not finish ends out of fuel. Inside a step, after its simplification, the search splits the
  equations the step's cases add (`unifyMove?`; by variants only after a source's case), as
  Tamarin unifies an equation when it inserts it; it takes these moves on other equations where
  its ranking puts them (§6).
- Beyond `solveFor`, a group equation is solved by `changeVar` and `root` only in a group the
  carrier records as torsion-free (`Search.linearMove`: Diffie–Hellman's exponents; xor's sums are
  not torsion-free). Where the one unsorted variable's coefficient does not divide another atom's,
  there is no move: `?x·?x = ~a` has no solution and `atomConflict` below closes it, but
  `?x·?x·~b = ~a` with `isFresh(~a)` has one (`~a = ~b`, `?x = one`), and the search stops there
  (`Tamalean/Test/Checker/GroupMoves.lean`). No trace is built from a leaf with an open exponent
  equation.
- In a ring, the search cancels only a factor of every monomial of both sides
  (`Search.ringCancelMoves`): it does not factor polynomials, so `(~1 + ~2)·?0 = (~1 + ~2)·?3`,
  whose one solution is `?0 = ?3`, has no move, and the checker's test does not read sums or
  negations (`Checker.neverZero`; `Tamalean/Test/Checker/RingCancel.lean`).
- A table's group whose product merges atoms of one key, by a linear merge into `g`
  (`hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)` of
  `Tamalean/Test/Theories/HEncGroup.lean`), is recorded with `g` keyed (`SymbolGroup.keyed`), and
  as not torsion-free, so with no `changeVar` or `root`. No degree counts an application of `g`,
  and the counting closers take none for an atom. Where two keyed atoms' keys may coincide, the
  group's table (`SymbolNormalizer.groupTable?`) has the merge's case, which makes them one: on
  `hadd(henc(?1, ?k), henc(?2, ~3)) = henc(~4, ~3)` the search finds `?k = ~3`,
  `padd(?1, ?2) = ~4`, and the solutions in which an encryption is `hzero`. The table's case that
  keeps the sum leaves the group's steps, which take the two atoms apart; no closer counts keyed
  atoms, so that case may end at leaves with no move (on the equation above, two, which hold no
  solution the merge's case misses).
  The table splits a sum only where its last part is a name, an atom, or an application at an
  argument-wise, kept or keyed head (`Search.boundedPart`), so two atoms of one key in a longer sum
  are brought together only as far as the context says what its parts are. A group with any other
  merge gets no record (`Tamalean/Test/Search/TableVariants.lean`).
- The search never solves for a sorted variable (`~x`, `$A`), or one the definitions identify with
  one: a fresh name is no product. Where such an equation has no solution (`~z = ~x·~y`,
  `~z = ~x⁻¹`, `~z = ~x ⊕ ~y`), the degree test below closes it, and Lean's context too (§4.1).
- Xor equations are solved only for a variable that occurs among the summands an odd number of times
  and nowhere else (enough for `Tamalean/Test/Spthy/spthy/xor_pad.spthy`). An equation such as
  `<~a, ~b> ⊕ ~c = <?x, ?y> ⊕ ~d`, which Tamarin's xor unification solves by matching summands, is
  split on atoms instead (`Tamalean/Test/Attacker/XorGap.lean` leaves 60 leaves open).
- `irreducible p` is about the pattern as written: under the sorted normal form of `mult`,
  `irreducible(mult(?a, ?b))` fixes the factors' order. Tamarin's condition modulo AC is the
  separate constraint `irreducibleAC p`; decomposition and variant splits read only `irreducible`.

**Closers for these leaves** (reflected closers, §4.1):

- `irreducibleClash`, `irreducibleHead`: an irreducible application equal to a term with another
  head, or with the arguments of a variant that rewrites it (`exp` over `DH-neutral`, over an `exp`,
  or to `one`). They compare patterns after the context's definitions, modulo the equations only
  where both are applications of one symbol (`sameValue`),
  except that the variant's arguments are matched against the arguments as they stand or
  normalized by the carrier (`normPat`), and an argument under the variant's normal-form pattern
  only has to be normal at its root in every instance (`rootNormal`): marked irreducible, at an
  argument-wise symbol, or with a table whose other cases do not apply (`variantPruned`, or by
  degrees, `degreePruned`). So `exp(?3, ?4)` marked irreducible, with `?3` defined as
  `exp('g'^~a, ~b)`, closes: its base normalizes to `'g'^(~a·~b)`, an exponentiation, and the tower
  rewrites. This is Tamarin's normal-form filter on a split's cases (`substCreatesNonNormalTerms`,
  `lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161-169`), read at a normal-form
  condition; Tamarin skips it where it is expensive (`solveRuleConstraints`,
  `lib/theory/src/Theory/Constraint/Solver/Reduction.hs:796`).
- `Checker.groupConflict`: the sides differ in degree (`SymbolGroup.degree`, atoms of a kind counted
  with signs, modulo 2 under xor), or a group term sorted as a name has no name's degree:
  `(~a·~b)·(~c·~d)⁻¹` is no fresh name, hash or irreducible `exp`; `~x ⊕ h(m)` is no pair.
- `Checker.atomConflict` counts each atom on both sides (`SymbolGroup.CoeffLaw`). It closes
  `h(?0) = h(?3)·~a·~b⁻¹` with `h(?0) ≠ h(?3)`, `?x·?x = ~a`, `?x·?x = DH_neutral`, and
  `?x ⊕ ?x ⊕ ~a = zero` (`Tamalean/Test/Checker/GroupAtoms.lean`).
- Both count a ground application in normal form of a symbol outside the group as an atom
  (`groundAtom`): `DH_neutral` and `'g'^~a` are atoms, `'g'^one` is not, as its normal form is `'g'`.
- `atomConflict` also reads an occurs check through the group, as Tamarin's unification has no
  unifier of a variable with a term that contains it (`lib/term/src/Term/Unification.hs:310-311`):
  a metavariable strictly inside an atom, on a path of argument-wise heads, applications the
  context says irreducible and the group's inverse, counts that atom `0` times, since the atom's
  normal form is larger than each of its arguments (`insideAtom_coeff`). So `?x·?y = <?x, ?y>`,
  `inv(?x) = h(?x)`, `'g'^?x = inv(?x)` with the `exp` irreducible, and `?x = inv('g'^?x)`, which
  `occursClash` leaves since its path passes the inverse, close
  (`Tamalean/Test/Checker/GroupOccurs.lean`). The path passes a product only where its other
  factors are names, since others may cancel.
- A product of fresh names sorted as a name (`~a·k₁·k₂⁻¹`) is split on pairs of its names; a case
  where one step takes a fresh name twice closes by `freshTwiceClash`.

Open: `h(m) = ?x·?x·?y` (it can have solutions); and a metavariable inside an atom only below a
product with other factors than names (`exp(?b, ?x·?y) = ?x·?y` with the `exp` irreducible
has no solution, which only the counts
of the atoms of the product's value show; `exp(?b, ?x·?y·?y) = ?x·?y` has one). An `exp` not known
irreducible inside a product or an inverse, whose degree the closers do not know, is split where it
stands (`variants t t`, above).

**One exception: lemma guards in the search.** The untrusted search matches a reuse lemma's guard
modulo the theory, as Tamarin does (normalize both sides, match modulo AC;
`Engine/Search/MatchModulo.lean`); the checker re-checks every instance. It proposes no instance
for an AC pattern that repeats an unbound variable (`x * x`) or has more than `dealCap` ways to
deal out the subject (except as a move it ranks, §6). This costs instances, never soundness.

**Comparison is modulo the theory** (§7). Constraints hold of normalized evaluations
(`Constraint.holds`), message equality is equality of normal forms (`GTheory.TermEq`), and clash
checks use the theory's test (`GTheory.clashTerm`): syntactic for the free theory, gated by what
the normalizer preserves for AC and rewrite carriers, closed terms only for a bare normalizer.

### 1.3 Source selection is first-match

`solveAction` and `solvePremise` take the cases of the first graph source that applies
(`graphActionCases?`, `graphPremiseCases?`), before the rules, as Tamarin's `solveWithSource` does.
There is no overlap diagnostic, specificity ordering, composition of matching sources or indexing:
list order decides which valid source is used. This affects performance and plan shape, not
soundness, since every source a proof uses is certified for the traces the proof is about.

**Certificates.** `GraphSource.ExtendsOn NR` is about the valid traces a predicate `NR` keeps:
every trace, or the non-redundant traces of the model's criteria `R` (`R.NonRedundant`, §8). One
over every trace gives one for any `NR` (`CertifiedGraphSources.extendsOnOn`).

- `certify` and the plan and step tactics work over non-redundant traces and accept either kind
  (`CertifiedGraphSources`, or `CertifiedGraphSourcesOn R.NonRedundant`).
- `certify_all_traces` proves a lemma over every trace and accepts only certificates over every
  trace (`CertifiedGraphSources`). It refuses sources
  certified only under the criteria, by name, before the search: the plan check reads sources as
  data, so such a source could refute a context that a redundant trace realizes
  (`Tamalean/Test/Sources/SourcesUnderCriteria.lean`). So do the step tactics, `certify_leaf` and
  `refute` on a goal `refute_enter` entered over every trace (§8), whose criteria are none.
- A certificate is for the criteria it names. A statement over explicit criteria `R'`
  (`TraceFormula.HoldsNonRedundant registry R' φ`) needs sources certified for `R'`; the tactic
  reports the missing certificate.

### 1.4 Which sources the tactics read

Every premise is solved at its position in a node (`solvePremise`), and a `KU` at its logging
(`solveAction`). The tactics read the registry's graph sources, the model's source tables among
them (§2), and, in front of these, the handwritten graph sources of a `using S` clause
(`List GraphSource`). A tactic that closes a goal needs an instance of `CertifiedGraphSources` for
the `using` list or, for sources that only the criteria make sound, of
`CertifiedGraphSourcesOn criteria.NonRedundant`. `certify`, `certify_leaf`, the step tactics, the
hand plans (`check`, `check_open_partial`, `refute_enter`), the trace search and the infoview panel read
the sources for the criteria; `certify_all_traces`, and the step tactics on a goal entered over
every trace (§8), read those over every trace.

**Graph sources.** A `GraphSource` (`Engine/Proof/Sources/GraphSources.lean`) is a goal and its
cases. The goal is an action at a slot where the using context has no node, or, like Tamarin's
`PremiseG`, a node whose premise at a given position the source solves. A case is a context
fragment (nodes, edges, chains, `KU` actions, orderings, equations, sort conditions). At a use the
checker tests that the goal occurs (`Constraint.foundInCtx`) and that the renaming is safe for
every case; a source's guard can only make it decline. A case keeps its equations as constraints,
where Tamarin applies the case's substitution. A source table reaches the checker only this way:
each entry (`SourceEntry`) is one graph source (`SourceEntry.graphSources`).

**The exposure analysis** (`Exposure.graphSource`) is a graph source that an invariant proves
(`exposure_origin`). It answers `KU(t)` at a slot without a node with the step that logs it and
the step that output the name. The frontend registers it for models over multiset union
(`emitExposureSources`), and, over every trace, for every model whose theory has a layer-atom
law: every equational theory but multiset union, and no equational builtin
(`emitTheoryExposureSource`), after the source
tables over every trace where the model has them, so a `KU` of a fresh name that both answer takes
the table's entry. Its certificate over every trace needs only the theory's layer-atom law
(`Exposure.graphSource_extendsOn_theoryNorm`), also where the carrier collapses applications to
names (Diffie–Hellman, xor). The frontend emits the analysis's table with the protocol fact
positions each entry followed, and the kernel checks the table at those positions when the model is
elaborated (`emitExposureTable`, `Exposure.tableValidAt`): the proofs need the positions closed,
which the check tests, not the greatest closed set that the compiled analysis computes, so the
kernel does not compute that fixpoint again (about 1 s of kernel time on WireGuard's model, where
computing it took 8 s; the model elaborates about 1 s slower than without the source, with the
same memory). Under the criteria
the models with source tables read these alone, which the completeness statements are about; with
the source after the tables `certify`'s plans on `dh.spthy` are the same, and with it in front of
them they grow and `forward_secrecy` runs out of fuel. Its open table opens every argument of a symbol of the
theory, so a name output only as an exponent (`'g'^~x`) has that output as a case
(`Tamalean/Test/Sources/FreshNamesAllTraces.lean`).

**The same analysis for a term headed by a protocol symbol** (`Exposure.headGraphSource`, the
analysis with a symbol as its target) answers `KU(f(?0, …))`, for a symbol `f` at which the
carrier is argument-wise (a signature, a public key), with the construction of `f` at the goal or
before it, or with the step that logs the goal and an output from which such a term can be
extracted before it. Its certificate over every trace needs only the theory's layer-atom law
(`Exposure.headGraphSources_extendsOn_theoryNorm`). The frontend registers it next to the source
of fresh names, the same way, for every protocol symbol of at least one argument at which the
carrier is argument-wise but `pair` (Tamarin's `absMsgFacts`, which leaves out its implicit
`pair`): the table with the positions each entry followed, checked by the kernel entry by entry,
after the source tables over every trace, and not under the criteria. A metavariable of an output
that the analysis cannot follow back gives a case with that output and no equation.

**Tables refined by lemmas.** An entry may start with proved lemmas in front, its seeds
(`SourceEntry.seeds`), whose theorems its certificate cites. `source_table with [thm]`, placed after
the theorems, computes the model's table so and registers it, with the premise table, as the
model's sources (`goals [q]` restricts the goals; a second line needs a name, `source_table T`).
It reads off each statement whether it holds over every trace or over non-redundant traces.
Lemmas under restrictions refine a table too: it is certified over the non-redundant traces the
restrictions admit, and `certify` reads it for a lemma under them; exists-trace lemmas refine no
table. As in Tamarin's refined sources,
a refined case keeps only the non-negated atoms (Tamarin's `removeFormulas`; `SourceEntry.unseed`).

**Premise tables** (Tamarin's sources of protocol facts). `source_table T for registry premises`
computes one entry per protocol-fact premise of a rule (`Search.unfoldPremiseEntry`); the frontend
registers one beside every source table it makes. NSLPK3's entries have Tamarin's cases
(`Tamalean/Test/Sources/PremiseEntries.lean`). A use matches the goal node's instance against the
node at the premise's slot, so an entry serves one rule's premise: Tamalean has one entry per
premise of a rule (NSLPK3: 10 entries for 5 facts), where Tamarin has one source per fact.

**Sources in the completeness statements** (§6.1). They admit the in-scope entries of the model's
tables (`ModelScope.graphSources`) and other sources that keep their invariant
(`GraphSource.KeepsInvariant`). The kernel decides scope per entry (`SourceEntry.inScopeB`,
`SourceEntry.premiseScopeB`); a premise entry whose plan substitutes into the goal node is outside.
Diffie–Hellman and xor
models are in the scope modulo their carrier's gaps (`CarrierGaps`); multiset models are not.

## 2. Default source analysis

**Raw sources.** `rawSources F` (`Metatheory/Proof/Sources/TraceFacts.lean`, read by hand proofs) is a
proved, conservative over-approximation: every rule whose conclusion does not clash with `F` under
the theory (`GTheory.clashFact`). It does no unifiability filtering, no recursive `KU`/`KD`
saturation, no source-chain simplification, and no pruning by sorts, freshness or side conditions.
A narrower result must carry a coverage proof.

**Source tables.** Tamarin precomputes its sources by solving each goal once on an empty constraint
system. Its counterpart here is a table of checked plans (`Engine/Proof/Sources/SourceCases.lean`):
an entry is a plan run on the bare goal, and the open leaves are its cases. One theorem covers every
entry at every use (`SourceEntry.covers`; over every trace `SourceEntry.covers_all`). An untrusted
unfolding computes the table (`Engine/Search/SourceUnfold.lean`); `source_table` (for the
criteria) and `source_table_all_traces` emit it with its certificate, which the kernel checks. The
frontend registers each structural model's tables (`emitSourceTables`), and every tactic reads
them. Every entry stays, certified; an entry outside the completeness scope (`SourceEntry.scopeB`)
is marked in its documentation (`T.entry<k>`) and still used by the search.

Limits of the tables:

- **Unfolding.** By default (`tamalean.sourceTableDepth` 0) the unfolding does as Tamarin: every
  protocol-fact premise of every protocol step of a case that is no loop breaker (Tamarin's,
  `Engine/Search/LoopBreakers.lean`), through any number of edges, one case per producer
  (`Search.PremiseBound`). Its cases carry whole sessions, so tables and leaves can grow, and a
  premise entry whose plan substitutes into its goal's node is outside the completeness
  statements' scope (§1.4). Unlike Tamarin, it also solves premises marked `[no_precomp]` (the
  reader drops the mark), and it does not apply one-case sources to the other sources
  (`saturateSources`). With a depth `n` above 0, a premise is solved only if it has one producer,
  through at most `n` edges, and not through a producer already on the path. The search that
  drops a branch has fuel 0 (`tamalean.sourceTableFuel`, or `fuel`). A partial deconstruction
  stays a case unless a seed closes it: `source_table with [thm]` (under the criteria) and
  `source_table_all_traces with [thm]` (over every trace, from theorems that hold on every trace)
  refine the whole table by proved lemmas, as Tamarin refines its sources with its sources lemmas.
- **Generated sources lemmas.** Tamarin's `--auto-sources` generates a sources lemma for the
  partial deconstructions it finds. Tamalean has no counterpart: such a lemma is written by hand
  and refines the table through `source_table with [thm]`.
- **Equational theories.** Under Diffie–Hellman, xor and multiset union the deconstruction rules
  multiply the chains up to the bound, so a table exists only where normal deduction is among the
  criteria: under Diffie–Hellman and xor for the criteria, none over every trace, where these
  models get the exposure analysis (§1.4). Multiset union gets the exposure analysis too, and so
  does the module of group elements, which has criteria but no table at all. A destructor layer with ground equations (`builtins: signing`)
  gets its whole table (`GTheory.structuralOrGroundLayerB`).
- **Goals.** Entries are for `KU` of a constructor application or a fresh name; none for a
  destructor, and none for `mult`, `inv`, `⊕` or multiset union (`Search.groupSymbols`): no use
  could establish their normal-form condition, and Tamarin has no sources for its implicit symbols
  either. A `KU` of a product is split into its atoms where the context tells which survive.
- **Goals in normal form.** The entry of a symbol with a variant table has a goal such as
  `KU(exp(?0, ?1))` with `irreducible(exp(?0, ?1))` (`Search.tableGoals`), as Tamarin's goal is a
  normal form; otherwise it would cover every message (`exp(t, one) = t`). The variant split before
  a `KU` chase adds the condition (`Search.kuSplit?`). Where a substitution dropped it, the entry
  declines and the search solves the `KU` by the rules. Renaming safety is tested at each use.
- **Cost.** A table can make a failing search dearer: on LAK06's `noninjectiveagreementREADER` the
  search runs out of fuel with over 1,000 open leaves (`Tamalean/Test/Search/DeadEndsXor.lean`).
  Where a leaf gives an attack the search stops there, as Tamarin stops at its first solved system.

**Sources per theory.**

- **Diffie–Hellman** (`Examples/DH`). The raw table is not enough: each entry has a partial
  deconstruction (Alice's echoed `Y`) that a use follows into another of Alice's signatures without
  end, as Tamarin needs `types [sources]` for this model. `Examples/DH/Types.lean` proves `types`
  by `certify by_induction` and refines the whole table with it (`source_table with [types]`); the
  reader ignores `[sources]`, so this line is written by hand. The refined entries have Tamarin's
  refined cases, except nine for `exp` where Tamarin has 166 with its variants unfolded
  (`Tamalean/Test/Sources/RefinedEntry.lean`), and solve the premises of the steps the
  refinement adds (`Setup_Bob`), as Tamarin does. Over every trace there is no table; with
  the sources the frontend registers, of fresh names and of `sign`, `pk` and `format`,
  `certify_all_traces` proves the four agreement lemmas
  (`Tamalean/Test/Sources/FreshNamesAllTraces.lean`), and not `forward_secrecy` (the agreed
  key needs an argument about Diffie–Hellman terms) nor `types` (a lemma on `KU`, stated over
  the non-redundant traces).
- **xor (LAK06)**: a table for the criteria (`KU(h(?0))` and a fresh name), the exposure analysis
  over every trace.
  The exposure analysis is the invariant of the hand proof of `noninjectiveagreementTAG`
  (`Examples/Xor/Secrecy.lean`), which `certify by_induction` does not prove.
- **Multiset union**: the exposure analysis (`Tamalean/Test/Sources/MultisetSources.lean`).

## 3. Attacker deduction

**The attacker's rules** (`Tamalean/Engine/Syntax/Attacker.lean`) are `fr` (§3.1), `pub`,
`gen_fresh` (the attacker's own fresh values), `irecv` and `isend` (the network), `coerce` (`KD` to
`KU`), a construction rule per
constructor (`AttackerRules.kuApplyRules`), and, from the model's equations, destructor rules
(`AttackerRules.kdApplyRules`), Tamarin's theory-deconstruction rules (`d_exp`, `d_xor`) for the
symbols of every equational theory but multiset union (`AttackerRules.kdTheoryRule`), and the union
deconstruction for multiset union (`AttackerRules.kdUnionRule`).

**Destructor rules** are those of Tamarin's `destructionRules`: one rule per function application
between an equation's root and its right-hand side, so `dec(enc(g(x), k), k) = x` also gets
`[KD(g(x)), KU(k), KU(k)] --> [KD(x)]`. The outermost rule is named `kd_f` after the destructor
`f`; the others carry Tamarin's names with `kd` for `d` (`kd_0_0_dec_enc`). As in Tamarin's
`minimizeIntruderRules`, a rule is removed when another has the same conclusions and a subset of
its premises. This changes which rules a step may name, but not the messages the attacker derives
or the actions of the traces, so no verdict depends on it. Two differences from Tamarin's rule set
remain, which do not change those messages or actions either:

- An equation with a ground right-hand side keeps its outermost rule, which Tamarin omits since the
  attacker can build the right-hand side. No generated model has one: the frontend takes no
  destructor rule from a ground equation.
- Tamalean numbers an equation's variables by first occurrence, where Tamarin keeps their names, so
  the syntactic comparison can remove different rules, in either direction (with
  `mc2(<x, y>, h(x)) = x`, Tamalean drops a rule that `kd_fst` makes redundant; Tamarin keeps it).

**Multiset union.** Tamarin's attacker has two rules at the union, modulo AC
(`multisetIntruderRules`): `d_union: [KD(x ++ y)] --> [KD(x)]` and
`c_union: [KU(x), KU(y)] --[KU(x ++ y)]-> [KU(x ++ y)]`. Tamalean has the same two (`d_mun` and the
construction rule `ku_mun`) and, as Tamarin, no theory-deconstruction rule at the union. So a
multiset model's attacker rules are Tamarin's, rule for rule, up to the differences of every model:
no construction rule for a destructor (below) and `fr`'s action (§3.1)
(`Tamalean/Test/Attacker/UnionGap.lean` pins the list). Tamarin's solver does not apply `c_union`
in trace mode: it reads the `KU` of a union as the `KU` of its elements, added at earlier nodes.
Tamalean states this as the redundancy criterion *union elements* (§8): on non-redundant traces
the elements of a known union are known before it, and the checker and the search split a logged
`KU` of a union into its elements'. Three points matter for lemmas that mention `KU`:

- **Construction is binary.** `ku_mun` has two premises, so a three-element union is built from a
  two-element one, whose `KU` is logged. So `no_two_element_union_public` (`KU('x' ++ 'y' ++ 'z')`
  and no `KU` of a two-name sub-union) has no witness in a model that sends no such union; where
  the model sends one, it has a witness (`Tamalean/Test/Redundancy/UnionElements.lean`).
- **A message variable may stand for a union.** The `KU` of a union is split on a part only when
  the part is an element under every valuation (a sorted term, another symbol's application, a
  closed non-union). So `KU(x ++ y) @ i ⇒ ∃ j. KU(x) @ j & j < i` is false over non-redundant
  traces (`part_before_union`).
- **A chain step at a union takes one element out**, as in Tamarin's solver (`solveChain`), though
  `d_mun` concludes every non-empty proper sub-multiset (`Multiset.kdUnionStep_submultiset`): the
  criterion *one element out* (§8) states this for the checker over non-redundant traces and for
  the search (§3.2). So `certify` finds Tamarin's attack on `secret_s` of `union_gap.spthy`.

**The textbook attacker, the top layer.** Tamalean's semantics has three layers. At the top is the
textbook attacker (`GRuleRegistry.textbook`, `Tamalean/Metatheory/Textbook/`), the attacker of the
message deduction rules `MD` of Tamarin's publications (Schmidt, Meier, Cremers, Basin, CSF 2012):
one knowledge fact `K`, the rules that receive and send messages and know public and own fresh
names, a rule that applies any function symbol to known messages, and over multiset union a rule
that takes a union apart, `[K(x ++ y)] --> [K(x)]`. The rules of CSF 2012 have no union, and so no
such rule; it only makes the attacker stronger. Tamarin's implementation does not use these rules:
it has no fact `K`, and splits the attacker's knowledge into `KU` and `KD`, the split attacker of
the middle layer (whose `d_union`, `[!KD(x ++ y)] --> [!KD(x)]`, takes a union apart); `K(x)` is
there only the action of its `isend`, `[!KU(x)] --[K(x)]-> [In(x)]`, the action lemmas read. In
the middle are the traces of the split attacker (`KU` and `KD`) over normal forms,
the attacker the prover searches; at the bottom the non-redundant traces. The bridge from the top
layer to the middle one passes through two internal steps: the split attacker with a construction
rule for every destructor (`GRuleRegistry.withDestructorConstructions`, below), and the traces
modulo the equations.
Its first step (`TraceFormula.holds_textbook_iff`) takes
the closed formulas without a `KU` action whose time points are guarded, for a model that meets a
check the kernel decides (`TextbookAttacker.okB`: every rule of the split attacker has a
counterpart or is derived by applications and at most one equation) and, over a union, the union
laws (`TextbookAttacker.UnionLaws`: among them, each destructor equation yields a name, a nullary
application or a direct argument of a symbol at which normalization is argument-wise). Models
without an equational builtin, with ground equations, over Diffie-Hellman, over xor, over
multiset union and over the module meet it.
The bridge from the top layer straight to the middle one (`SplitAttacker.holds_iff_normalized`,
`Tamalean/Metatheory/SplitAttacker/Numbered.lean`) composes these steps
for the stuck-invariant formulas (below),
and takes the model's requirements from one instance, `TextbookRequirements`, which the frontend
declares for every model that meets them (else a `TextbookDiagnostic` with the reason).

**Destructor constructions, the bridge's internal step.** Tamarin's split attacker has a
construction rule for every public function symbol, destructors included (`c_sdec`, `c_fst`, …),
so it can build stuck terms such as `sdec(m, k)` for an `m` that is no encryption under `k`.
Tamalean's default attacker has none for a destructor, and every term of a trace is
destructor-free under the hypotheses of §7.1 (`Tamalean/Engine/Normalized/DestructorFree.lean`); a
registry records that no rule applies a destructor in its flag `GRuleRegistry.constructorOnly`.
The registry `GRuleRegistry.withDestructorConstructions`
(`Tamalean/Metatheory/Textbook/DestructorConstructions/`) adds the construction rule of every destructor,
so its attacker applies every function symbol and builds stuck terms
(`Tamalean/Test/Textbook/DestructorConstructions/Registry.lean` sends `sdec('a', 'b')`). It has
every trace of the registry. The step between the two proves that they have the same lemmas for
*stuck-invariant* formulas (`TraceFormula.stuckInvariantB`): no `KU` action, every time point
guarded by an action or by an equality with a guarded time point, closed, constructor-only term
patterns, no message quantifier over public names (the last two are Tamarin's well-formedness
conditions on lemmas). The model must meet `DestructorConstructions.Requirements`: at
constructors, only ground equations and a builtin whose normalization commutes with renaming stuck
terms (`GTheory.SwapLaw`); a per-model check the kernel decides (`DestructorConstructions.okB`:
only the attacker's knowledge rules, `coerce` and `pub` conclude `KU`, fresh names come from `fr`
only, rules and side conditions are constructor-only); and an origin for the attacker's knowledge
(`DestructorConstructions.KUOrigin`). Models without an equational builtin, over multiset union,
over xor, over Diffie-Hellman and over the module meet them, with or without ground equations
(`TraceFormula.holds_withDestructorConstructions_iff`). The frontend proves these requirements
for a model as a field of its `TextbookRequirements`; no lemma is stated on this step.

**Lemmas are stated against the textbook attacker.** The `.spthy` reader gives the model's
statement `model.Holds φ` (`model.Sat ψ` for an exists-trace lemma; the model holds its
restrictions), and a lemma written in Lean is stated the same way, `model.Holds (tamarinFormula …)`;
the tactics take it through the model's bridge (`model_holds_iff`, for a stuck-invariant formula) to
`TraceFormula.Holds registry φ` (`TraceFormula.Sat`; under restrictions, of
`φ.restricted restrictions` and `φ.admitted restrictions`).
`certify`, `certify_all_traces`, `check`,
`check_open_partial`, `refute_enter` and the step tactics cross the bridge to the middle layer first
(`model_holds_iff`) and go on against the registry's attacker (§8), so a proof script
is unchanged. The kernel decides the side condition when the goal is entered. A lemma the bridge
does not take is refused before any search, naming the failing part (`KU`, an unguarded time
point, an open formula, a destructor, a quantifier over public names, or the model, with its
`TextbookDiagnostic`) and, for the first two, pointing to the statement on the middle or the bottom
layer. An exists-trace lemma or a negation is proved by a trace of the registry's attacker, which
the model's bridge takes to the textbook attacker (`model_sat_iff`, `model_holds_iff`) under the
same side condition. `witness` takes a trace of the registry's attacker, which the same bridge takes
to the textbook attacker (`Tamalean/Test/Textbook/Frontend.lean`, `types_over_K_false`).
`certify_proves_lemma` and `certify_proves_lemma_cases` (§6.1) conclude over the registry's
normalized traces. Consequences:

- **`K` only.** The textbook attacker has no `KU`: it logs `K` (sending) as the split attacker
  does, and nothing else. State a `KU` lemma against the registry's attacker with
  `tamarinFormula` (`ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)` for `certify`,
  `TraceFormula.Holds` for `certify_all_traces`). The `.spthy`
  reader states a lemma on `KU` or `KD` on the layer the command names (§8): against the textbook
  attacker it would say something else than Tamarin's reading over its normal dependency graphs
  (`Tamalean/Test/Frontend/Restating.lean`).
  Writing `K` for `KU` keeps the meaning only where `KU` is in the antecedent alone (`secrecy_K`);
  in the consequent it gives a different, false lemma (`types_over_K_false`,
  `Tamalean/Test/Textbook/Frontend.lean`).
- **Reuse and hand proofs.** `ReusableLemma.ofHolds` through the model's bridge (`ofHoldsRestricted`
  under restrictions, §5) reuses a lemma proved against the textbook attacker. A hand proof against
  the registry's attacker ends with `model_holds_iff` (`Tamalean/Examples/Xor/AgreementTag.lean`).
- **A model without the requirements.** A model the frontend declares no `TextbookRequirements`
  for gets a `TextbookDiagnostic` with the reason, and every tactic refuses its lemmas, an
  exists-trace lemma and an attack included, with that reason. Every model of the repository
  meets them.

**Sources bound the chase.** Raw `KD` deduction is cyclic (`KD(t)` may come from `KD(pair(t, x))`,
which may come from a larger carrier), so no finite plan tree unfolds all traces; a source bounds
the chase (§2). A multiset model whose carrier collapses no constructor to a name
(`FreshSafeOnConstructors`) gets the exposure analysis as its source (`emitExposureSources`): the
`KU` of a fresh name a protocol rule drew has one case per output that can expose it. So `certify`
proves the secrecy of a key that only encrypts, of a hashed name, and of `~s` sent only as
`senc(~s ++ 'a', k)` (`Tamalean/Test/Sources/MultisetSources.lean`). The analysis gives no source
for other `KU` or `KD` goals, which the rules solve (`rawAttackerMoves`) until bounds or fuel stop
the search, and no extraction through a union (the search unfolds the chain, §3.2). Fresh origin
(`fresh_origin`) is stated only for registries without union deconstruction.

### 3.1 Deliberate differences from Tamarin: `fr` logs an action, freshness is stated on it

Tamarin's built-in Fresh rule `[] --[]-> [Fr(~x)]` logs no action (Tamarin's `mkFreshRuleAC`), and a
name is generated at most once because two Fresh-rule instances with the same conclusion `Fr(t)`
are one node (Tamarin's constraint rule DG4, `enforceNodeUniqueness`). Tamalean differs on purpose:

1. **`fr` logs a built-in action.** `TextbookAttacker.fr` is `[] --[Fresh(~x)]-> [Fr(~x)]`, with the
   built-in action `GAction.Fresh`, a constructor next to `K` and `KU` that no protocol rule can log
   (`GProtocolRule.actionsProtocolOnly`). It has no surface syntax: in the DSL and in `.spthy` files
   `Fresh(…)` is a protocol action, as in Tamarin (`minimal.spthy`'s `Fresh(~n)` is read verbatim).
   Statements about it are written in Lean; renderings print it `FreshBuiltin(t)`.
2. **Trace validity is stated on that label.** `GDetailedTrace.FreshUnique`
   (`Tamalean/Metatheory/Normalized/Semantics.lean`): two steps whose labels contain the same built-in
   `Fresh t` are the same step. Tamarin's DG4 is `GDetailedTrace.FreshInstanceUnique`, a theorem
   here on every registry that passes the check below.

The reason is refinement: relating an implementation's observable traces to the model needs the
generation of a name, and its uniqueness, on the trace. A trace of `Traces'` whose labels never
repeat a `Fresh t` is a trace of `Traces` (`GRuleRegistry.mem_Traces_of_mem_Traces'_of_freshUnique`;
`GRuleRegistry.Traces'_inclusion_to_Trace_inclusion` transfers inclusion of observable traces to
valid ones). Both differences are safe:

- **Formulas that do not mention `GAction.Fresh` keep their truth value**: every step keeps its
  position, and only `fr`'s label, empty in Tamarin, gains one action.
- **The two readings of freshness coincide** on a registry that passes the decidable check
  `GRuleRegistry.frFromFreshB` (`Tamalean/Engine/Normalized/Freshness.lean`):
  `GRuleRegistry.freshUnique_iff_freshInstanceUnique`. The check asks that every rule that
  concludes `Fr p` or logs the built-in `Fresh p` have `fr`'s shape: no premises, the sole action
  `Fresh p`, the sole conclusion `Fr p`, and `isFresh p`. A protocol-role rule can neither conclude
  `Fr` (`conclusionsProtocolOnly`, Tamarin's well-formedness check 3) nor log a built-in action, so
  only a hand-built attacker rule can fail the check; the equivalence then says nothing. Every
  registry built the standard way passes it (`GRuleRegistry.frFromFresh_of_default`), so every model
  that `tamarin_theory` and the `.spthy` reader emit does (case studies:
  `Tamalean/Test/Semantics/FreshLabel.lean`).

So on such a registry the valid traces are Tamarin's executions, step for step, up to `fr`'s label,
and a statement that does not mention the built-in action means what it means in Tamarin (this
follows from the two points; no single theorem states it). A formula that mentions the action says
when a name was generated, which has no counterpart in Tamarin and is not canonical: a Fresh step
has no premises, so it can be scheduled anywhere before its consumer. Only "generated no later than
consumed" is robust (`generation_precedes_use`); "generated after step X" fails, and "generated
before step X" holds only if X cannot come before the consumer.

### 3.2 Chains of deconstruction steps

Tamarin solves a `KD` premise by a chain goal: it adds a node that receives some output and a chain
from its `KD` to the premise (`solvePremise`), then unfolds the chain one deconstruction rule at a
time (`solveChain`, in Tamarin's `Goals.hs`). The checker has this mechanism, sound on every
valid trace (`Tamalean/Metatheory/Proof/Checker/KdChainsSound.lean`; `Tamalean/Test/Checker/Chains.lean`).

- **The constraint** `Constraint.chain s k t l`: the `KD` conclusion `k` of `#s` reaches the `KD`
  premise `l` of `#t` through edges and deconstruction steps, along the trace's provider assignment
  (`DeconPath`, `Tamalean/Metatheory/Normalized/DeconChain.lean`).
- **`solvePremise`** on a `KD` premise has one case, an `irecv` node and a chain from it to the
  premise, when only `irecv` and deconstruction rules conclude `KD` (`GRuleRegistry.kdFromOutputs`,
  true of every generated model); otherwise one case per rule that concludes `KD`.
- **`chainStep`**: the chain ends (an edge, with the equations between the two `KD` terms), or its
  first link enters a deconstruction rule, one case per rule whose `KD` premise the theory does not
  tell apart from the start. Under Diffie-Hellman, `towerApart` tells a tower such as `('g'^~x)^?k`
  apart from signatures, pairs and other names, where Tamarin's unification finds no unifier either.

**The search** (`Search.rawAttackerMoves`, `Search.chainMoves`) solves an attacker fact that no
source abstracts as Tamarin does: a non-trivial `KU` by the rules that log it (its head's
construction rule, or a `coerce`), a `KD` premise by a chain.
Chains rank before every other chase; a chain
whose start is a message variable waits. A `KU` of an `exp` term is first split on its variants
(`Search.kuSplit?`, §1.2), since `Y^~x` stands for every normal form of its instances. A leaf is
solved only when every chain has ended or was unfolded and every `KD` premise has an edge or a
chain into it, as in Tamarin. Three backstops bound these moves:

- `rawChaseBound` (3): `KU` facts chased by the rules on one path. Past it (and past the next
  bound) an order that keeps the search's tiers, which the default one (§6) does not, defers the
  move to the last of them (`Search.goalTiers`), read only where no other tier offers a move; the
  fuel ends such a path.
- `chainDepthBound` (3): steps of a theory's deconstruction rules (and of `d_mun`) toward one
  premise; destructor-rule steps conclude proper parts and do not count. A theory rule need not end
  a chain (`d_xor_0` reads any `x` and concludes `x ⊕ y`); Tamarin's normal-form conditions exclude
  such steps, and Tamalean states them as the criterion *normal deduction* (§8). Two kinds
  of chains go past the bound: from a message-variable base such as `?X^~y` (`d_inv_0` and
  `d_exp_0` alternate), and through `d_xor`, whose key the chain's end solves for (`solveFor`) as a
  received sum, one summand larger each round. A key that cancels all of the received sum or
  none of it is excluded (`kdUnadmittedKey`, §8) where every summand of the sum is equal to or apart
  from every summand of the key, and the search splits on two fresh names of either until they are;
  this proves the one-time pad's secrecy (`Tamalean/Test/Redundancy/NormalDeductionXor.lean`). Two
  applications of one constructor, such as `pair(~a, ~b)` and `pair(~c, ~d)`, are not told apart,
  and the keys of `Tamalean/Test/Attacker/XorGap.lean` are sums of pairs: the search still runs out
  of fuel there.
- `rawLeafBound` (8): open leaves below a path's first such move. Past it, `certify` explores later
  cases by fuel-free steps only (`goUntil`) and reports a case that needs fuel as not explored
  (`refute` leaves it open). No case is dropped; a search that succeeds has no open leaf.

**What does not exist.** No reduction unfolds a whole chain at once, as Tamarin's precomputed
sources do: a chain of `n` steps is `n` plan nodes. Tamarin's `hasImpossibleChain` is the
forbidden pattern `impossibleChain` (`chainMayReach`), which needs a table of heads: free-carrier
models (`chainSubtermsB`) and Diffie-Hellman models (`DHGroup.chainReadersB`) get one; over xor and
multiset union the closer declines. It reads function-symbol roots only, where Tamarin also
compares a name's sort; the search decides a chain from `'g'^~x` that ends at a name by the tower's
variants (`defVariants`, `Tamalean/Test/Spthy/DHExponent.lean`).

**Where `chainStep`'s cases differ from Tamarin's.**

- At a chain from a message variable Tamarin waits; the checker accepts it, one case per rule.
- Tamarin drops a chain that ends at a `coerce` of a pair; here `illegalCoerce` closes the case.
- Tamarin excludes some consecutive rules (two exponentiations, two xor steps); the reduction has a
  case per rule, which is sound, and the criteria close the extra ones (`kdSecondArgument` for
  `d_xor_1` and `d_mult_1`; under normal deduction `kdUnadmittedRule`, `kdTwice`; §8).
- At a multiset union Tamarin computes the rules from the term (`mkDUnionRule`). Over every trace
  the reduction has one `d_mun` case whose premise `x ++ y` equals the whole start (every split
  modulo AC). Over the traces a multiset model's criteria keep (one element out, §8), it has one
  case per part of the start, which `d_mun` concludes (`takeOutUnifiers`), and a second case for an
  unsorted message-variable part, which may be a union, that takes an element out of it.

## 4. Formula reductions and contradiction checking

The reductions and closers cover only part of the checker's formula language. **Reductions:**
- formulas: a conjunction gives one branch, a disjunction two. `∃ #i. ψ` and `∃ x. ψ` open at a
  fresh slot or metavariable (`openExistsFormula`, `openExistsMsg`, Tamarin's `S_∃`). `instantiate`
  instantiates the leading universals of a context formula (a reused lemma, a universal of the
  negated goal) at bindings the plan supplies, and drops the disjuncts the context refutes;
- equations: `rewriteObserved`, `decomposeTermEq`, and `substitute` (Tamarin's `substSystem` for one
  definition), each refused below a symbol at which the theory does not normalize argument-wise
  (`exp(?x, a) = exp(t, b)` defines nothing). `substitute` replaces less than Tamarin, soundly: not
  in a normal-form condition (`Constraint.irreducible`) unless the instance stays normal (not for
  `'g'^~x`), nor where a binder would capture a variable (Tamarin renames it);
- case splits: `splitNotBefore` (`¬(#a < #b)` into `#a = #b` and `#b < #a`, Tamarin's `S_{¬,⋖}`;
  only `#a = #b` where the ordering with the last position puts `#a` at or before `#b`, §9),
  `splitEq`, `splitAtoms`, `splitGroupAtoms`, and, where the carrier records a table of variants,
  `variants`, `defVariants`, `sortVariants` and `irreducibleEq` (§1.2);
- steps: `solveAction` (Tamarin's two arms), `solvePremise` with edge uniqueness as in Tamarin
  (`edgeUnique`), and `nodeEq`. The premises a reduction adds are exploited at once, as Tamarin
  inserts a node: a `KU` premise is logged before the step, an `In` premise comes from its `isend`,
  an `Fr` premise from its `fr` (`RegistryEvidence`). Over the traces the criteria keep, a new
  construction node at the head of a table's normal-form pattern (`exp`) gets its normal-form
  condition at once, as Tamarin's node meets N1 from its insertion (`withConstructionNormal`); at
  `inv` and the products the search marks a construction node only in a plan that closes the
  leaf;
- collisions: fresh-name uniqueness, `chainUnique` (a linear lineage), `consumerCollide`.

**Closers.** A leaf is closed by one of these tests:
- complementary signed atoms, compared as they stand; an observed action against `∀ #i. ¬A@i`,
  `∀ X. ∀ #i. ¬A(X)@i` or `∀ X. ∀ #r. ¬P(X)@r ∨ ¬Q(X)@i`; two nodes of distinct rules at one slot;
- modulo the theory, after the context's equations are substituted: `openContra`; `sortedClash` (a
  head the normal forms rule out: `verify(…)` is never a signature, and an application of a symbol
  whose head the theory keeps, a shape-safe one as `henc(…)` or an AC symbol's, never a name);
  `atomDistinctClash` (two different names, as Tamarin's unification fails on them, or ground terms
  with different normal forms); `sortConflict`; and over a table of variants or a group,
  `irreducibleClash`, `groupConflict` and `atomConflict` (§1.2);
- the occurs check `occursClash`: `?x = t` with `?x` strictly inside `t`, only where every symbol on
  the path normalizes argument-wise (`GTheory.argwise`) or is an application the context says is
  irreducible (elsewhere it declines: `?x = sdec(senc(?x, k), k)` holds for every `?x`). It is
  narrower than Tamarin's unification: `?x = sdec(?x, k)` or `?x = ?x * y` (AC, no unit) have no
  solution either, yet stay open. Where the check stops at an application with a table of
  variants, the search splits that application where it stands (§1.2); where it stops at the
  group's inverse, `atomConflict` reads the check through the group (§1.2);
- time points: `timeGuardClash`, `orderClash`, `cyclicOrder` (a cycle of `<` atoms between the
  classes of `=` atoms, Tamarin's `Cyclic`), `slotEqClash`, `adjacentClash` (it misses an adjacency
  the orderings reach only through `=`), and `lastClash` (Tamarin's `NodeAfterLast`, §9);
- `irreducibleHead`, `irreducibleClash` (an irreducible application that is a name, has another head
  or is rewritten by a variant), `clashEquation`, `variantSortClash`, `sumAtomClash`, and
  `freshTwiceClash` (a fresh name taken twice).

The search runs these tests compiled and untrusted; each is proved sound, and the kernel evaluates
the one that judged a leaf closed (§4.1). A contradiction no test recognizes leaves the leaf open,
even where `omega` and `grind` would close it.

**Missing.** There is no closer for an explicit `ff`. Time arithmetic goes no further than chaining
`<`, `=` and adjacency atoms (`before`) and finding cycles: an undecided `¬(#a < #b)` needs a plan's
`splitNotBefore`, and an undecided `¬(#a = #b)` is not split into the two orders, as Tamarin splits
it. There is no congruence closure: equations are used one at a time, so `?y = h(?x)` next to
`?y = h(h(?x))` closes only after a plan decomposes the second into `?x = h(?x)`. `instantiate` does
not refute an ordering between two slots of one class.
Symmetric equality atoms between terms are not normalized.
Formula lookup is syntactic, without alpha-normalization, so a hand-written plan depends on the
seed's exact metavariable ids.

### 4.1 How leaves are closed

`certify` closes every leaf of its plans by the reflected closer of the test that judged it closed,
under every theory, and none in Lean's context (`leafPlanOf_leanLeaves_nil`, §6.1). So do the other
tactics that close a leaf by a search plan (`certify_all_traces`, `check`, `chase`, `refute`, …) and
the source-table command; the step tactics close the same way each case the syntactic closer judges
closed (`NamedCloser.closes`).

**The plans the kernel checks** (`LeafPlan`, `checkTreeFrom`, sound by `checkTree_sound`) have
an explicit leaf for every case of every reduction: no closer prunes a case in the kernel. Each leaf
names Lean's context or one closer (`NamedCloser`) with the positions of the constraints it needs,
and the kernel evaluates only that closer on those constraints. The search picks the closer
(`Search.leafHint`) and drops the constraints it does not need. There is one named closer per test
of §4 and per forbidden pattern (§8), each sound by its test's theorem (`NamedCloser.check_sound`).

**Large plans in pieces.** The kernel's memory grows with the plan it checks in one declaration. A
plan of more than `tamalean.kernelPieceNodes` nodes (default 200; `0`: whole) is checked in pieces,
each a kernel-checked auxiliary theorem with its own `maxHeartbeats` (`checkTree_sound`),
unless the search cannot compute a piece's context (trace class `tamalean.kernelPieces`). Source
tables are never cut.

**Lean's automation.** `grind_leaf` closes a leaf by hand; `check_open_partial` closes the leaves
of a supplied plan that no test closes (`Engine/Tactics/LeafAutomation.lean`). The
leaf's constraints become hypotheses (`Leaf.ctxRealized_elim`); `omega` runs, then `grind` with the
`tamalean_leaf` lemmas and the theory's lemma set (`Leaf.LeafTheory`, for `diffie-hellman`,
`multiset` and `xor`). A leaf left open makes `grind_leaf` fail and shows the leaf. This automation
does not close:
- what the lemma set does not state: `grind` sees `T.normTerm` as uninterpreted. The Diffie–Hellman
  set covers the tower law, AC, an `exp` node over an atom and the coefficients of fresh names, but
  not an `exp` over another base;
- a criterion's forbidden pattern, or where a fact comes from (a case analysis over the rules;
  `check_open_partial` hands it back, `Tamalean/Test/Checker/CheckVsCheckOpen.lean`);
- shapes the lemmas do not state: freshness laws beyond a binary symbol over atoms, two rules with
  one name, chains of deconstruction steps. The limits of `grind` are pinned (`Leaf.leafGrind`).

## 5. The front ends and the property DSL

The tactics take a lemma stated by its formula (`Model.Holds`, `TraceFormula.Holds`,
`HoldsNonRedundant`; §3, §8), not a general `Prop` such as a statement over
`GRuleRegistry.forallTraces`. They enter a top-level conjunction conjunct by conjunct.

**The `tamarinFormula` fragment.** The antecedent holds actions, `s = t` (modulo the theory,
`registry.theory.TermEq`), `#i = #j` and `#i < #j`, under `not`, `&` and `|`. The outer syntax needs
a message and a time binder; quantifiers have sort `.msg`; time terms are bound variables; there are
no predicates, natural-number terms, let-bindings, truth constants or binder sorts. An unused
binder is an error.

**Front-end checks.** `tamarin_theory … end` and `tamarin_theory_file "…"` (lemmas as
`NAME.Lemmas.l`, errors at `path:line:column`, no part of a model skipped silently) check the
following; the module docs of `TamarinFrontend.lean` and `TamarinFile.lean` list every check.
- Error in both: an unguarded lemma or restriction (Tamarin's `formulaToGuarded`). Every quantified
  variable, nested ones included, must occur in an action, or be fixed by an equality, among the
  conjuncts of its antecedent or body (`checkGuarded`, `checkConseqGuarded`); `Ex #k. #i < #k` in a
  consequent is unguarded. A formula built with the constructors, or a hand-written list for
  `TraceFormula.restricted`, is not checked; an unguarded one is read with time over `Nat`.
- Error in both: an action or function applied to another number of arguments than `actionArity` or
  `funArity` gives (it would match nothing and make the lemma vacuously true); a sort marker on a
  variable of an equation (`f(g($x, y)) = y`), since Tamalean's equations carry no sorts; a
  builtin's function name (`inv`, `exp`, `one`, …) or infix operator in an equation, as in Tamarin;
  `Ku`, `KD` and `Ded` in a rule, and `Out`, `In` and `Fr` as a rule's action, as Tamarin's
  wellformedness check reports them.
- Read as Tamarin reads them, in both: a special fact name in any capitalization (`OUT(t)` is the
  network fact `Out(t)`); a rule's `let` block, as one substitution in which a binding sees only
  the bindings before it (in `let a = h(b) b = 'c'`, `b` in `a`'s term is a variable of the rule);
  a public name `' a'`, which is `'a'` (the blanks after the opening quote are skipped, those
  before the closing one kept), and `''`, which is an error.
- Warning in both, as in Tamarin's wellformedness check: a rule variable that no premise binds
  (public ones excepted), and an `Fr` premise whose term is no variable.
- `tamarin_theory`: indexed variables (`x.1`) are an error, since Lean reads `x.1` as `x` then `.1`.
  A destructor in a lemma term (`fst(x)`) is accepted, but the tactics refuse the lemma against the
  textbook attacker, and over the registry it is outside the completeness
  statements (§6.1), and the search can stop at a leaf it has no move for. There are no
  restrictions: write `TraceFormula.Holds registry (φ.restricted [r₁, …])`.
- `tamarin_theory_file`: as in Tamarin, `x.1` is another variable than `x`, and `x.0` is `x`.
  Errors: diff mode (`[left]`, `[right]`), `last(#i)`, predicates, the subterm relation, macros, the
  nat sort, fresh constants, processes, equivalence lemmas, a lemma quantifier over fresh or public
  names, a reducible symbol in a lemma term (`fst`, `verify`), a lemma that mentions `KU` or `KD`
  that no clause of the command names (below), an exists-trace lemma no clause names read under a
  restriction that mentions `KU` (Tamarin reads `KU` over its normal dependency graphs, and the
  statement is over every trace; §3), a top-level `rule (modulo AC)`
  (Tamarin reads it as a user-defined intruder rule), builtins the frontend lacks, and `#include`.
  The preprocessor (`#ifdef`, `#else`, `#endif`, `#define`) is read as `tamarin-prover` reads it
  without `-D`. The guidance a model gives Tamarin's proof search (`heuristic:`, `tactic:`,
  `heuristic=…`, the annotations `[+]` and `[-]`) is skipped, with an info message that the
  search does not follow it. The attributes `sources` and
  `use_induction` are followed by `certify_theory` only (by hand: `certify by_induction`); proof
  scripts are skipped.

**Lemmas on `KU` and `KD` in a `.spthy` file.** The command names the layer of each:
`tamarin_theory_file "dh.spthy" restating_non_redundant [types]` states `types` over the model's
non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`, Tamarin's reading), and
`restating [l]` states `l` over every trace of the registry's attacker (`TraceFormula.Holds registry
φ`); an exists-trace lemma is `SatNonRedundant` or `Sat`, and under restrictions the non-redundant
ones are the `Under` forms and the others take `φ.restricted restrictions` or
`φ.admitted restrictions`. Both clauses are optional and may come in either order.
A lemma on `KU` or `KD` that no clause
names is an error, which offers the two clauses as one-click rewrites of the command,
`restating_non_redundant` first. A name that is no lemma of the file, whose lemma mentions neither
`KU` nor `KD`, or that the clauses name twice, is an error. No rule logs the action `KD`, as in
Tamarin, so a restated lemma reads `KD(t) @ #i` as false, with an info message. A restated lemma is
in no `[reuse]` list, being stated over the registry, not over the model as the lemmas against the
textbook attacker are: reuse it with `with`. A restriction is read as written, `KU` included, and
`KD` in it is read as false. `tamarinFormula` refuses a formula that mentions `KD`.

**Restrictions.** The reader reads `restriction`, `axiom` and `_restrict(φ)`, and states the lemmas
over the traces they admit (`model.Holds`, `model.Sat`; each restriction is
`NAME.Restrictions.r`). The tactics prove the restrictions' conjunction implying the lemma. Source
tables read restrictions only through the lemmas that refine them, so Tamarin's pruning of sources
by safety restrictions is absent.
`_restrict(φ)` is desugared as in Tamarin; `#NOW` twice, or a term of `*`, `⊕` or `+` that mixes the
rule's variables with the formula's, is an error. The completeness statements cover the combined
formula where it is in scope; only those on induction name restrictions.

**`[reuse]` and `[sources]`.** A lemma proved under restrictions `Rs` is reused only where the
statement's restrictions contain `Rs` as written
(`TraceFormula.Holds.reuse_restricted`), by `certify` and
`certify_all_traces` before they enter it; `reuse`, `reuse_nonredundant` and `certify_leaf` refuse
it. A proof reuses exactly the lemmas of its `with` clause: unlike Tamarin, nothing is reused
without one. For each lemma `l` of a file the reader emits `NAME.Lemmas.l.reused`, the all-traces
`[reuse]` lemmas before `l` that Tamarin reuses in its proof (`[]` where there are none), and
`certify with NAME.Lemmas.l.reused` is Tamarin's choice: each statement is taken with the theorem
that proves it, and one no theorem proves yet is an error. Under restrictions such a lemma is
added to the statement's restrictions; without, it is seeded as `with [ReusableLemma.ofHolds …]`
seeds it. A lemma's `hide_lemma=l` leaves `l` out of its list (`hide_lemma=ALL` every lemma), and
the list of a `[sources]` lemma has only `[sources]` lemmas, as in Tamarin. A `[sources]` lemma
without `reuse` is not reused: source tables play its part (§2).

## 6. Refutation plans and automation

A refutation plan (`Refutation.Plan`) is finite proof data. The user writes it (`check`,
`check_open_partial`), or an untrusted search finds it (`Tamalean/Engine/Search/RefutationSearch.lean`) for
`certify`, `certify_all_traces` and the step tactics
(`Tamalean/Engine/Tactics/RefutationInteractive.lean`). The kernel checks the plan with
`checkTreeFrom`, with an explicit leaf for every case, each closed by the reflected closer its hint
names. A plan the search finds hands no leaf to Lean's context (`leafPlanOf_leanLeaves_nil`); a plan
written by hand may, with `check_open_partial` (§4.1). A large plan is checked in pieces (§4.1). No code of
the search appears in a proof.

**What the tactics prove.**

- `certify [by_induction] [fuel] [using S] [with L] [with_nonredundant L] [ranked_by h]` proves a
  lemma over non-redundant traces, and a lemma over every trace through the bridge of §8. Where the
  bridge does not apply (the formula mentions `KU`, has an unguarded time point, or is not closed),
  it refuses the goal at once: state the lemma over non-redundant traces
  (`ModuloTheory.HoldsNonRedundant`), or prove it over every trace, with `certify_all_traces` or
  by hand from `refute_enter`. An all-traces conjunction is proved conjunct by conjunct;
  `by_induction` is Tamarin's trace induction (§9).
- `certify_all_traces [by_induction] [fuel] [using S] [with L]` proves a lemma over every trace,
  searching without criteria. It builds no attack: at a solved or stuck leaf it points to `certify`.
- The step tactics (`refute_enter`, `rstep`, `chase`, `refute`, `certify_leaf`, …) build a
  refutation step by step, over non-redundant traces or, where `refute_enter` enters a lemma over
  every trace (§8), over every trace; `check plan` checks a given plan. A step is one of the
  search's: its move, then its simplification of every case (`rstep_raw` applies a reduction
  alone).

**Fuel and bounds.** The search is one greedy pass (`Search.synthPlanE`): at every node it takes the
first move the checker accepts, with no backtracking and no retry. Its step is Tamarin's
(`Engine/Search/Step.lean`): it solves one goal, then simplifies each case (collisions of fresh
values, substitutions in rounds, conjunctions split and existentials opened, the splits of the
equations the step added), asks the leaf test
before each move inside the step, and the whole contradiction test where the step ends. The fuel
(26 by default; `certify 52` sets 52) bounds the steps along each path: a step whose goal costs
fuel costs one unit, and no move inside it is charged. A path that runs out fails, and no attack
is built from its leaf. The bounds on repeated chases and on chain depth (`chaseBound`,
`chainDepthBound` and others in `RefutationSearch.lean`) withhold no move: past a bound the search
ranks the move with the others (its own order, `Heuristic.searchOrder`, defers it to the last
tier), so the fuel ends such a path.

**The saturation of guarded universals** (Tamarin's `S_∀`). Inside each step, after every other
move of the simplification tiers, the search takes
an instance of a guarded universal of the context at a match of its guards, alone
(`Search.saturationStep?`). It takes an instance only where it adds something: the branch closes, or
its residual (the disjuncts the context does not refute) is new and none of its disjuncts holds
already (`Search.usefulInstance`). The record of the instances taken is the context itself: an
instance is not taken again where a formula of the context has every disjunct of its residual and
only disjuncts of its body at its bindings (`Search.coveredIn`), the residual itself or the one an
earlier context left. Where the context then refutes a disjunct of such a stored disjunction that
is not yet split, the search simplifies it in place: the checker's `instantiate` at no binding drops
the refuted disjuncts and adds the rest, or closes the branch (`Search.simplifyInPlace?`). Tamarin
does the same with its sets of formulas: it inserts no implied formula that its formulas or its
solved formulas already have (`insertImpliedFormulas`, `Theory/Constraint/Solver/Simplify.hs:413`,
the test at 422–423; `insertFormula`, `Theory/Constraint/Solver/Reduction.hs:428`, keeps every
formula it inserts in one of the two), and it simplifies a stored formula where the system changes,
moving the original to the solved formulas (`evalFormulaAtoms`, `Simplify.hs:318`, with
`partialAtomValuation` and `simplifyGuarded`, `Theory/Constraint/System/Guarded.hs:688`). The
differences: the record is matched syntactically, after the normal form, so an instance whose
residual a substitution spelled otherwise is taken again; the simplification drops only refuted
top-level disjuncts (`refutedIn`), where Tamarin also values atoms inside conjunctions and makes a
disjunction with a true disjunct true; and the original disjunction stays a formula of the context,
read as opened once a part of it is there, where Tamarin marks it solved. The solved check reads the
same context, so a leaf that passes it satisfies every instance: a formula of the leaf that covers
an instance holds, and each of its disjuncts is one of the instance's
(`SolvedForm.evalT_guarded`).

**What `certify` reports when it fails.** One dead end, the most telling (a solved leaf first,
running out of fuel last), with the path of moves to it and the leaf drawn as `visualize` draws it,
then the headlines of the other failing leaves (`Tamalean/Engine/Search/SearchGoals.lean`). A
*solved* leaf (below) is a candidate attack. For another leaf the report names the first condition
of the solved check it fails, and what stops the search there: **out of fuel** (with the next move),
a **missing source** (the attacker fact and the step that consumes it), a chain that waits at a
message variable, a move the checker accepts but the search does not propose, or **stuck** (the
checker accepts no move), with the reason for a known gap or a leaf outside the check's scope.

```text
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase Out #64` — case-split the sources of Out(?35)
  raise it (`certify 52`) or continue by hand
```

**Ranking.** By default the search ranks its moves by Tamarin's default heuristic, its smart ranking
(`Heuristic.tamarinSmart`, instance `DefaultHeuristic.ofTamarinSmart`); a model's `DefaultHeuristic`
instance, `certify … ranked_by h` or the option `tamalean.heuristic` select another. The order
changes which plan is found and whether the fuel suffices, not what the completeness statements say.
Differences from Tamarin's `smartRanking` (`Tamalean/Engine/Search/TamarinRanking.lean`):

- the fact annotations `[+]` and `[-]` are not supported (the reader skips them);
- loop breakers come from the protocol rules, not their variants, without excluding `[no_precomp]`
  premises; a one-case source is a source-table entry, whose cases can differ from Tamarin's;
- unifying an equation is a move of its own, ranked first (Tamarin unifies inside the step that adds
  the equation), and a source case's whole unification, its variant splits included, comes first;
- the `KU` of an application of a symbol with a table of variants, not known irreducible, is no open
  goal, as Tamarin's rules modulo AC name it by a variable (`variantVar`); where the search cannot
  split it (the head of a ground equation), it waits after every open goal;
- a model's oracle (`oracle := some o`, Tamarin's `O`, as in
  `Tamalean/Examples/Native/WireGuard/Oracle.lean`) rates one goal at a time, so an oracle that orders a
  goal by the others cannot be ported.

**Lemma reuse.** `with [L]` seeds lemmas that hold on every trace (`ReusableLemma.Holds`),
instantiated where an action matches their guard, as Tamarin reuses `[reuse]` lemmas.
`with_nonredundant [L]` seeds lemmas that hold only on the traces the criteria keep
(`ReusableLemma.HoldsOn`, such as a `KU` lemma proved by `certify`); `with` refuses those, and
`certify_all_traces` and a goal entered over every trace take none (§8). A proof seeds exactly the lemmas its clauses list, and none without one.

**The solved check.** A leaf is *solved* when it passes `SolvedForm.solvedB`
(`Tamalean/Engine/Search/SolvedCheck.lean`), a structural test, modeled on Tamarin's solved
constraint systems, meant to say that the leaf describes a non-redundant trace, which a construction
reads off its graph. A failure is one of 23 kinds (`SolvedForm.Failure`). In the scope of §6.1 a
solved leaf gives an attack (`SearchReachable.attack_of_solved`), and a leaf neither solved nor
closed has a move. Outside it, "solved" means "probably false, a candidate attack"; only the
kernel's check of the trace `certify` builds makes an attack. Differences from Tamarin:

- under hand-written criteria splitting a head other than a pair (`TransparentHead`), the `KU` of
  its applications is settled once its arguments' `KU` are (in Tamarin, once a rule solves it);
- a universal guarded by the built-in `Fresh` action is rejected (the construction's `fr` steps log
  actions the leaf does not record), and the leaf is reported as stuck; a universal guarded by `KU`
  is read as any other, as Tamarin matches guards against every action;
- a leaf of a step tactic (`chase`, `steps?`, `refute`) has no certificate; where the check fails,
  the report gives its most telling blocked goal or "nothing left to do", noting it is unchecked;
- the check is designed for the scope of §6.1 without an equational builtin (no destructor in rules
  or seed, the built-in criteria, guarded formulas). Outside it, which includes multiset union and
  `certify_all_traces` (no criteria), a leaf may fail an untested condition, and the report says so.

**What the search does eagerly**, at no fuel, as Tamarin's simplifier does:

- **Collisions of fresh values.** Two steps that consume one fresh name, or two `fr` steps of one
  name, become one node (`freshUnique`, then `nodeEq`), as in Tamarin's rules DG4 and DG3. A branch
  where one `Fr` fact is consumed twice by one step, or by steps of two rules, is closed
  (`freshTwiceClash`).
- **Substitution.** The search substitutes a definition `?x = t` at once (`Reduction.substitute`),
  but a sorted metavariable defined as an application keeps its equation (`~x = 'g'^?y`) for the
  closers to decide, where Tamarin's sorted unification rejects it. The plan keeps a substitution
  only where a step needs it (`respell`). The collision through two observations of one action
  (`chainUnique`) is not proposed once a substitution puts a theory symbol inside the action.
- **Formulas.** A conjunction is split and an existential opened inside the step that adds them
  (`Search.formulaInsertMoves`), as Tamarin does where it inserts a formula (`insertFormula`); a
  disjunction stays a goal.
- **Normal forms.** The checker writes new and substituted constraints and the goal's seed in normal
  form (`Constraint.toNormal`, sound by `Constraint.holds_toNormal`). Left as written: normal-form
  conditions, terms that mention a bound variable, and a term whose normal form would apply a
  destructor or change an arity (`normNodeTerm`): `fst(<fst(?x), ?y>)` stays
  (`Tamalean/Test/Checker/OpenNormalForm.lean`), where Tamarin treats a non-normal node term as a
  contradiction. Inside the completeness scope no such term arises.

**Moves for a leaf that is not yet a trace**, ranked by default with the other goals:
decompose an equation whose sides differ after substitution (`decomposeTermEq`); solve an
action observed at a step that its rule did not bring (`solveAction`); split an open negated
ordering (`splitNotBefore`); solve an unsupplied premise of a fact solved elsewhere
(`solvePremise`); split two atoms of a group equation into equal or apart (`splitGroupAtoms`, §1.2).
Tamarin solves an equation when it is added; this search substitutes a definition at once and
splits the equations a step's cases add inside that step (§1.2), but decomposes an equation whose
sides differ after substitution by a move of its own, ranked first.
Where a premise is supplied by a conclusion equal
to it only modulo the theory, their equation stays; where no move solves it (under xor, one over
summands pairwise apart, §1.2), the leaf gives no trace, where Tamarin unifies them.

**Attack extraction.** When its search fails, `certify` builds a trace from the first leaf it
stopped at for want of a move (never one out of fuel) whose trace the kernel accepts
(`SolvedForm.build`); in the scope of §6.1 that is the first leaf with no move
(`certifyData_first_stuck`). It calls the trace an attack only after the kernel's witness check
(`Witness.check`, plus `Witness.nonRedundantB` under the built-in criteria on a model
without theory symbols). An open variable
becomes an attacker-fresh name or a public name `A'`, `B'`, … (a prime, which no quoted Tamarin name
contains). Where the trace is invalid, the report names the step that cannot fire, the fresh name
generated twice or the redundant step. Under other criteria, `certify` reports the trace as built,
which they need not keep (`Tamalean/Test/Search/ReportedTraces.lean`). Limits:

- **xor.** No attack found on `Tamalean/Test/Attacker/XorGap.lean` (receive `<~s, ~t> ⊕ ~m` and
  `~m`, cancel, project; 11 steps): out of fuel on a `KU` of an xor sum that grows each round. None
  on LAK06's `noninjectiveagreementREADER` (`Tamalean/Test/Search/DeadEndsXor.lean`): out of fuel
  with the whole source table and with the fresh-name entry
  alone. A one-time pad's witness is found (`Tamalean/Test/Spthy/XorPad.lean`).
- **Diffie–Hellman and signatures.** `dh.spthy`'s `exec` needs more than the default fuel
  (`certify 52`, `Tamalean/Examples/DH/Lemmas.lean`). A model with ground equations is searched with
  them, as Tamarin searches one theory with all its equations
  (`Tamalean/Test/Search/GroundTables.lean`).
- **multiset union.** The attack on `Tamalean/Test/Attacker/UnionGap.lean` is found; some traces
  over a builtin are written by hand.

**Contradictions no closer recognizes.** The closer (§4) finds cycles of orderings, a negated
equality of identified time points, a time point between two adjacent ones and occurs-check
failures, and moves reach a few more (above). A leaf with another one and no move is stuck:

- a `KD` of an unconstrained message variable whose `KU` comes first (Tamarin forbids that chain).
  In the scope of §6.1 the search records where the variable comes from (`provenanceMoves`) and the
  cycle closer ends the leaf; a rule that binds an output variable in no premise leaves it stuck;
- an equation between applications of a symbol not normalized argument-wise (Diffie–Hellman
  exponentiation, xor; not the symbols of a theory that keep their arguments, `GTheory.keepsArgs`)
  that neither the open comparison, a split on fresh names, the moves of §1.2
  nor the atom conflict settles.

**Exists-trace lemmas and `witness`.** An exists-trace lemma (`Sat`) or the negation of an
all-traces lemma (`¬ Holds`) is proved by a trace whose replay, fresh names and formula the kernel
checks (`Witness.check`). `certify` finds it by searching for a proof of the opposite lemma over
non-redundant traces, stopping at the first accepted trace as Tamarin stops at its first solved
system; the goal may mention `KU`. If it proves the opposite instead, no non-redundant trace proves
the goal, and where the bridge of §8 does not apply the report says that nothing follows about every
trace: write the trace by hand (`KU(x) @ i & KU(x) @ j ⇒ i = j` fails on two `pub` steps for one
name). Over non-redundant traces (`SatNonRedundant`) the kernel also evaluates the built-in criteria
on the trace, on a model without theory symbols; other criteria go through the bridge of §8, else
`certify` refuses the goal (prove it
by hand, as `Tamalean/Test/Redundancy/UnionElements.lean` does). `witness w` checks a hand-written
trace; its evaluator decides Tamarin's guarded fragment (a guarded message variable must not sit
under `⊕` or `^`) and names a quantifier it does not decide (invariants and `KU` sources lemmas:
§9).

**Other limitations.** The completeness statements of §6.1 say that `certify` proves the lemma in
their scope (`certify_proves`), not that its search ends. Plans refer to exact syntactic formulas
and patterns, numbered as the lemma's seed numbers them (`Seed.seedOf`: the universal message
variables in the order they are quantified), so a change in that numbering or in normalization can
break a written plan; the order of source branches fixes the order of a plan's children. The plan-taking tactics
expect concrete, reducible list or tree syntax, not an opaque definition.

None of these is a soundness gap: an accepted plan is lifted to a kernel-checked proof. The option
`tamalean.check` sets who checks the search's answer: `"kernel"` (default), `"native"` (compiled
code, as `native_decide`, trusting the Lean compiler) or `"none"` (the goal is closed with `sorry`).
Under `"kernel"`, `tamalean.settle` sets how the proof is built: `"slice"` (default) with frames
(`checkTreeFrom`), `"trial"` without (`checkLeafPlan`); the guarantee is the same.
The modes measure each part of the work, with `tamalean.timePhases`. CI rejects `"native"` outside
`Tamalean/Examples/Native/` and `"none"` outside the option's own test, and any declaration whose
proof depends on `sorry`, or on the compiler outside that folder. The folder holds the option's
examples on MinimalPSK, WireGuard over `diffie-hellman-additive`, whose plans the kernel checks, and
the WireGuard example, every proof of which compiled code checks: the
kernel's check of `forward_secrecy`'s plan alone takes about 2 minutes instead of about 30 s.

### 6.1 The completeness statements and their gaps

`certify` ends in a proof the kernel checks, an attack the kernel checks, or out of fuel. The
completeness statements in `Tamalean/Metatheory/Search/Completeness.lean` prove this for every model,
seed and lemma of the scope below, given the certificate of the model's carrier (laws and gaps,
below), whatever order a heuristic gives the moves (`ranked_by`, a
model's `DefaultHeuristic`): the reachable leaves (`SearchReachable`) step by every move the search
accepts, so a heuristic changes only the leaves reached, the plan's size and the fuel needed.

**From a leaf to an attack.** Every open leaf that the solved check rejects has a move
(`SearchReachable.move_of_unsolved`). A solved leaf gives an attack: the trace read off it passes
the witness check against the lemma's negation and is a valid trace that realizes the leaf,
except at the last position of an induction's step case, where the trace need not end. In the
general form (`SearchReachable.attack_of_solved_anyCriteria`, on `AnyCriteriaScope`), for any
criteria on top of the built-in ones, the lemma is false over every trace and, where the bridge
of §8 applies, over the traces the criteria keep; this form covers Diffie-Hellman and xor, and the
criteria `Witness.nonRedundantB` does not decide (normal deduction, normal construction,
commutative deconstruction, the product split, forbidden exponentiation) once their carriers have
the certificate below. In the strong form
(`SearchReachable.attack_of_solved`, on `Scope`), with the built-in criteria and a theory without
symbols (`NoTheorySymbols`), the built-in criteria also keep the trace, so the lemma is false over
the non-redundant traces (`Witness.not_holdsNonRedundant_of_check`).

**The search is never stuck** (`synthPlanE_never_stuck`): with any fuel it finds a plan or fails
at leaves, each of which has a move that costs fuel or gives an attack. No bound withholds a
move (§3.2; past a bound it is still offered, `goalMovesAcross`), and more fuel gives the same
answer unless the search ran out (`synthPlanE_more_fuel`).
`certifyData_never_stuck` (`Metatheory/Search/Completeness.lean`) states what `certify` gets: a
plan; a trace the kernel's Boolean accepts (`Search.Wanted.accepts`: the witness check, and the
built-in criteria where the statement is over the traces they keep); or a failure only where every
failing leaf ran out of fuel. The plan's minimisation stays untrusted, and the kernel's plan
checker accepts the plan with no obligation left in Lean's context (`leafPlanOf_leanLeaves_nil`).

**From the seed to the lemma.**

- `certify_never_stuck` states the same of the lemma given to `certify`, which searches from the
  lemma's seed with the reused lemmas seeded into it (`Seed.certifySeed`, checked against the goal
  by `enterSeed`). A trace realizes the seed exactly when it violates the closed lemma
  (`Seed.seedOf_spec`). The reused lemmas must hold on every valid trace (`LemmasHold`).
- `certify_proves`: with criteria `R` and graph sources the plan checker's soundness theorem
  takes (`checkTree_sound`; the model's tables among them), `certify`
  proves the lemma over the traces `R` keeps, reports an attack the kernel accepts, or runs out of
  fuel. Neither the checker nor the scope reads the move order or the induction hypotheses.
- `certify_proves_lemma`: on the data `certify` builds for a model (`builtinData`: the built-in
  criteria, the source table or its refinement by `source_table … with`, the table of premise
  goals), `certify` proves the lemma over every normalized trace of the registry
  (`TraceFormula.Holds`), which the model's bridge takes to the `.spthy` file's statement, reports
  an attack, or runs out of fuel. It assumes only the carrier's certificate (below), conditions the
  kernel decides (the scope, and `TraceFormula.stuckInvariantB` for the bridges) and the model's
  declarations (`MergeFacts`, the built-in criteria's requirements), which the frontend declares for
  every model that meets them. Graph sources other than the table must be certified over the
  traces the built-in criteria keep (`LemmaScope.sourcesCertified`).
- Induction (`Tamalean/Metatheory/Search/CompletenessInduction.lean`): `certify by_induction` refutes
  Tamarin's step cases (§9). `certify_never_stuck_cases` states, for a lemma under restrictions
  whose step cases are in the scope (`CasesScope`), that plans for all step cases prove it over the
  traces `R` keeps, and that each search gives such a plan, an attack, or a failure only where the
  fuel ran out; `certify_proves_lemma_cases` states it on every normalized trace
  the restrictions admit (`TraceFormula.Holds registry (φ.restricted Rs)`). Both need
  criteria that keep the prefixes of the traces they keep (`RedundancyCriteria.PrefixClosed`), as
  every package the tactics build does; other criteria are outside every statement about `certify
  by_induction`.

**Instances.** MinimalPSK's nonce secrecy (`Tamalean/Test/Search/Completeness.lean`); the
manual's `AlwaysStarts` (with and without `startsOnce`); `BothStart`; WireGuard's seven lemmas
(`Tamalean/Examples/Native/WireGuard/Completeness.lean`): `sources`, `loop_induction_resp` and
`loop_induction_init` (step cases), the negation of `first_message_exec`, and `auth_resp`,
`auth_init` and `forward_secrecy` with the two loop lemmas seeded, whose certificates are their
theorems; the seven lemmas of
`dh.spthy` (`Tamalean/Examples/DH/Completeness.lean`). A lemma with `KU` actions (WireGuard's
`sources`, DH's `types`) is stated over the traces the criteria keep, not against the textbook
attacker (§8). The WireGuard and DH instances hold modulo the gaps of their carriers.

**The only gaps** are the fields of the carrier's certificate (`CarrierGaps`, below), each marked
`TODO (completeness gap)` in the code with the change that discharges it and examples of its
residual cases. A structural carrier has them all (`CarrierCertificate.of_structural`). The
statements take no other hypothesis on the moves, the attack construction or the trace read off a
leaf.

**The scope** (`Scope`) is decided per model and per seed: the model (`ModelScope`), the seed
(`SeedScope`) and the criteria (`CriteriaScope`). The model and the seed alone
(`AnyCriteriaScope`) give the invariant and the general form of the attack, for criteria that
include four of the built-in ones (pairing, the merges, fresh names, deconstruction before
construction) with their forbidden patterns and no union elements
(`BuiltinIncluded`): Tamarin's normal-form conditions apply to every model, which can only add
criteria on top. Outside the scope:

- `certify_all_traces`, whose search runs without the built-in criteria (it reports no attack):
  without merges, two loggings of one `KU` stay apart. The leaf `Unmerged` in
  `Tamalean/Test/Search/ReadOffGaps.lean` has no move, and its trace does not replay.
- a union-element criterion (multiset union): the trace read off a solved leaf constructs a `KU`
  whose two arguments the criterion's split does not log (it logs the union's elements).

*The model* (`ModelScope`) must meet these conditions (every frontend registry meets those on the
intruder, proved once from its shape: `RegistryFacts.ofSplit`):

- Rules apply no destructor, in patterns or side conditions, and every side condition is a sort
  condition on a variable (`GRuleRegistry.constructorOnlyB`, `GRuleRegistry.sidesOnVariablesB`;
  rule validity asks the second, as in Tamarin a sort belongs to a variable, `~x` or `$x`; the
  first is the engine's check, which the kernel makes of each model's protocol rules
  (`SplitAttacker.protocolConstructorOnly`, the registry's flag)).
- Tamarin's intruder: `fr`, `isend`, `irecv`, `coerce`, `pub`, `gen_fresh`, and `ku_f` for every
  constructor. Only `isend` concludes `In`, only `fr` concludes `Fr`, only copies of `fr` log
  `Fresh`, and a rule concludes `KU p` exactly when it logs it (`GRuleRegistry.kuLoggedB`), so
  every `KU` premise is logged before its node, as in Tamarin. Without `pub`, or with an attacker
  rule `[] --[]-> [KU('z')]`, the search can get stuck (`Tamalean/Test/Search/ReadOffGaps.lean`).
- The symbol tables list every fact and action symbol of the signature (`TablesComplete`).
- No public name of a rule has a prime (`GRuleRegistry.unprimedNamesB`), as no quoted name of
  Tamarin has: the attack construction names open public variables `A'`, `B'`, ….
- No rule logs `KU` or `K` with another action (`GRuleRegistry.attackerActionsAloneB`), as Tamarin
  reserves these names.
- Over a carrier whose constructors have equations, every `Fr` premise takes a name or a variable
  (`GRuleRegistry.frTakesAtomB`), as Tamarin's wellformedness check `freshFactArguments` asks.
  `Fr(exp(~x, one))` over Diffie-Hellman is outside, and the frontend warns of it.
- Every rule but `fr` concludes terms built only from public names, public variables and subterms
  that a premise keeps below symbols where the carrier is argument-wise
  (`GRuleRegistry.argwiseBoundB`, `ModelScope.bound`). Tamarin checks that every variable of a
  conclusion occurs in a premise (`unboundCheck`, on its abstraction of the premises,
  `multRestrictedReport`) and that no rule mentions a fresh name as a constant
  (`freshNamesReport`). The check reads conclusions only, as only they carry a name into a later
  fact, and `certify` warns where a rule fails it: `[In('g'^x)] --> [Out(x)]` over
  Diffie–Hellman, `[] --> [Out(~x)]`. Over multiset union it reads through the union, as
  Tamarin's abstraction does (`Tamalean/Test/Redundancy/UnionElements.lean`). Then every fresh
  name of a reachable fact but its own `Fr` was drawn by an earlier step (`fresh_drawn`).
- Beside the scope, in its certificate (below), the carrier has the shape law (`GTheory.ShapeLaw`).
  A structural carrier without groups has it, and so has the carrier the frontend builds
  (`RTheory.withDestructors_shapeLaw`): a builtin or a supplied theory (or none), destructor
  equations, and ground equations whose right-hand sides are nullary constructors such as `true`.
- The source table holds checked plans (`TableScope`): each entry checks with the criteria's own
  data, closes no leaf in Lean's context, starts as a seed does (below; no seed an atom), and each
  case contains a node at the goal's slot, as in Tamarin's precomputed sources. `source_table`
  keeps every entry and marks the ones outside the scope (`SourceEntry.scopeB`); the statements
  take the entries in the scope. A refined table needs its entries' seeds to hold on the traces
  the criteria keep (`SourcesCertified`, `SeedsCertified`), as the theorems it cites give, except
  under restrictions, where the theorems give the seeds only on the traces the restrictions admit.
- Other graph sources keep the invariant (`GraphSource.KeepsInvariant`): premise sources (§1),
  action sources whose cases contain a node at the goal's slot, and the exposure analysis where
  each terminal site's rule logs an action or reads no `KD` (`Exposure.witnessesFollowedB`).
- Nothing is asked of the rules that conclude `KD`: `solvePremise` on a `KD` premise then has a
  case per such rule. A registry with the rule `[KU x] --> [KD x]` is in this part, and a rule
  that destructs its own `KD` premise (`[KD x, KU k] --> [KD x]`) passes normal deduction's check
  (`NormalDeduction.readerOkB`).

*The seed* (`SeedScope`). The tactics write the seed in normal form (`Ctx.toNormal`), as Tamarin
keeps every term of a constraint system normal, and the checks read that form: a lemma may write
`exp(exp('g', ~x), one)` for `'g'^~x` (`Tamalean/Test/Search/SeedNormalForm.lean`). The seed
contains only formulas, and the last position of a step case (`Ctx.formulasAndLastB`), and:

- applies no destructor (`Ctx.constructorOnlyB`): a lemma with a destructor in a term is outside;
- guards its universals by actions other than the built-in `Fresh` (`Ctx.guardedUniversalsB`); a
  `KU` guard is admitted, as Tamarin's `formulaToGuarded` admits any action;
- guards its quantifiers as the witness evaluator reads them (`Ctx.guardedExistentialsB`,
  `Ctx.decidedUniversalsB`): by an action with the variable at an argument-wise position, or an
  equation whose other side is fixed further out;
- uses every binder in its body (`Ctx.bindersOccurB`): `∃x. ⊥` (negated `All x. T`) is outside;
- has no public name with a prime (`Ctx.unprimedNamesB`), and every symbol at its arity
  (`Ctx.wellFormedB`): a lemma written in Lean that applies `pair` to one argument is outside;
- binds a universal's binders at argument-wise positions of its guard (`Ctx.guardsArgwiseB`, §6.2).

*The lemma* (`LemmaScope`) passes four checks the kernel decides: it is closed; the seed with the
reused lemmas passes the seed checks (`Ctx.seedScopeB`); the witness evaluator decides its
negation (`TraceEval.decidesB`); and it is guarded as Tamarin requires when loading a lemma
(`TraceFormula.guardedB`, after Tamarin's `formulaToGuarded`), which implies none of the other
three. This lemma is unguarded and its negation is not decided
(`Tamalean/Test/Semantics/GuardedEqualities.lean`):

```text
All a #i. Act(a)@#i ==> not (Ex y. not (Other(y)@#i))
```

`certify` checks these conditions before it searches and warns of a lemma that fails one, naming
the condition and the place; a search that ends at a leaf with no move points back to the warning
(`Search.certifyScopeIssues`). `certify by_induction` checks each step case (`CasesScope`).

*The criteria* (`CriteriaScope`): the built-in criteria (`Builtin.criteria`, §8) with their
forbidden patterns, and eager substitution (`CriteriaData.eagerSubstitution`), the default; only
`set_option tamalean.certifySubstitution false`, kept for measurements, is outside.
`CriteriaScope.of_checks` gives the built-in criteria's requirements to a model whose carrier is
argument-wise at every constructor and records no commutative symbol, that passes the checks of
fresh names and of deconstruction first (`DeconstructionFirst.okB`), and whose registry is the
default attacker plus protocol rules (`ProtocolSplit`). Every frontend registry has that form, and
no frontend model over a structural carrier records a commutative symbol. `withLeak`, with the
attacker rule `[KU x] --> [KD x]` (`Tamalean/Test/Checker/Chains.lean`), is outside the statements.

**The invariant** (`Invariant`, in `Tamalean/Metatheory/Search/Invariants.lean`) is what the solved
check rests on without testing it. It holds at every context the checker reaches from the seed
(`Reached`), in any plan, written by hand or not, whose data (an instance's bindings, the term a
group equation is solved for, the sides of a split by variants) pass the shape tests
(`Reduction.dataPasses`). The checker accepts other data soundly, but their leaves are outside the
statements; the search skips such moves (`Reduction.dataChecked`). Equalities hold under every
solution of the equations modulo the theory (`Unifies`). The table has one row per field, filled
in `Reached.invariant`; `Tamalean/Test/Search/Completeness.lean` pins their number (16).

| Field | Meaning | Comes from |
|---|---|---|
| `shape` | every pattern, fact, action and rule passes the shape tests (`ShapeTest.scope`) | the rules, the data of every step and the seed pass them |
| `nodesOfRegistry` | every node is of a rule of the registry | the registry has the attacker's rules (`ModelScope.attacker`) |
| `takersCover` | every node has an instance that covers its rule's parameters | |
| `sidesRecorded` | every node's side conditions are recorded as sort conditions, on patterns with the parameters' normal forms under every solution of the equations | side conditions are on variables (`ModelScope.sides`) |
| `actionsUnified` | every node's action is observed at its slot, with one normal form under every solution of the equations | |
| `edgesUnified` | every edge joins two facts with one normal form under every solution of the equations | |
| `kuPremisesLogged` | every `KU` premise of a node is logged at a slot ordered before the node, so the trace read off a leaf supplies it | every rule concluding a `KU` logs it (`ModelScope.kuLogged`) |
| `normalConditions` | every normal-form condition is on an application whose arguments have normal-form instances; none over a carrier without variants or groups | the tables' law `TableLaws.normalApplied` |
| `chainStarts` | every chain starts at a node of `irecv` or of a deconstruction rule | |
| `chainsAtKD` | every chain runs between positions of its nodes that carry `KD` | |
| `followed` | every node whose rule logs no action and reads or concludes a `KD` has an edge or a chain from its slot | |
| `guardedUniversals` | every universal is guarded by actions other than `Fresh`, or states that no step lies between two slots | the seed |
| `guardsArgwise` | every guarded universal binds each binder in its guard below no symbol at which the carrier is not argument-wise | the seed and the table's starts |
| `decidedFormulas` | every formula is decided by the witness evaluator, or states that no step lies between two slots | the seed and the table's starts |
| `noAdjacency` | no formula says that no step lies between two slots (`adjEdges`), so the trace read off a leaf keeps such statements | as `decidedFormulas` |
| `bindersOccur` | every binder of a formula occurs in its body | the seed and the table's starts |

**What the statements take of the carrier: its certificate** (`CarrierCertificate`,
`Metatheory/Search/Completeness.lean`). The carrier is the term theory that normalizes the model's
terms. The scope (`ModelScope`) asks nothing of it; the statements take the carrier's certificate
beside the scope. The certificate holds six laws, which the frontend proves for every model it
builds (`{registry}_tableLaws`, `{registry}_searchFacts`, `{registry}_generic`,
`{registry}_namesKept`, `{registry}_tableHeads`, `{registry}_tableHeadsTabled`; the three about
tables not for a model over an additive builtin or a theory it supplies with tables of variants,
§7.3–7.5, nor `{registry}_tableLaws` where the ground equations fail `DestructorRules.groundArgsB`),
and five gaps (`CarrierGaps`, below). A gap is a conclusion the proofs draw from a fact that holds
on a structural carrier and fails over Diffie–Hellman, stated for any carrier.

| Law (field) | What it says | Where it holds |
|---|---|---|
| `tables` (`TableLaws`) | the tables of variants say what an application is, with patterns that pass the shape tests | every carrier without a table; every carrier the frontend builds but those above (`TableLaws.of_soundModulo`) |
| `search` (`SearchFacts`) | the shape law: the search's moves supply data that pass the shape tests, so its leaves are contexts the checker reaches | every carrier the frontend builds |
| `generic` (`Normalization.Generic`) | an injective renaming of fresh atoms into unused names reflects equality of normal forms | every rewrite theory whose equations mention no name (`ModuloTheory.generic`) |
| `names` (`GTheory.NamesKept`) | normalizing a term without destructors invents no name | every structural carrier; every carrier the frontend builds (`RTheory.withDestructors_namesKept`) |
| `heads` (`GTheory.TableHeadsKept`) | at the head of each normal-form pattern of a table, renaming the arguments of a normal application keeps it normal | every carrier without a table; every carrier the frontend builds but those above (Diffie–Hellman's table at `exp`, ground equations' tables at their heads) |
| `tabled` (`GTheory.TableHeadsTabled`) | each head of a normal-form pattern of a table has a table at that arity | every carrier without a table; every carrier the frontend builds but those above |

**Where the gaps matter.** A structural carrier (no table of variants, no group, argument-wise at
every constructor) has the whole certificate, every gap proved, whatever its rules
(`CarrierCertificate.of_structural`). So the gaps matter only over Diffie–Hellman, xor, the additive
builtins, supplied theories and ground
equations, which bring tables of variants, groups or symbols that are not argument-wise (multiset
models are outside the scope). The statements apply to WireGuard's lemmas modulo the gaps of its
carrier (Diffie–Hellman, destructor equations, and one ground equation at `verify` and `true`;
`Examples/Native/WireGuard/Completeness.lean`).
`dh.spthy`'s carrier has the same shape and residual cases (`Examples/DH/Completeness.lean`).

**What is not a gap**, on every carrier with the certificate's laws: that the contexts the checker
reaches keep the invariant and realize the seed
(`CarrierCertificate.invariant`, `CarrierCertificate.seedRealized`);
and a move or a closer at a pending ordering of a `KD` before a `KU` (`movesAt_unordered`), at a
fresh name that nodes of two classes take (`movesAt_freshTwice`), at a formula the leaf has not
opened (`movesAt_unopened`), at a reducible normal-form condition outside the residual cases of
`reducible` (`reducible_residual`), and at a `KD` of a message variable (`movesAt_kdOfVariable`).
The last follows the variable through normal forms, so it needs a carrier that invents no name and
rules that keep a variable only in a subterm a premise keeps (`GRuleRegistry.argwiseGroundedB`,
which fresh names ask); it reads nothing of the rules that read `KD`, so Diffie–Hellman's
deconstruction rules are covered.

**Normal-form conditions of the built trace.** The check reads a leaf's open variables as fresh
atoms in their order; the trace built from a solved leaf gives primed public names to those the
leaf sorts public (`SolvedForm.openNames`), and a product orders every public name after every
fresh one. So a condition the check accepts holds on the trace only where renaming the arguments
of a normal application and normalizing again keeps it normal (`Normalization.RenamingKeeps`). This
holds at every argument-wise symbol, and fails at `mult` with its identity (kernel example in
`Examples/DH/CompletenessCarrier.lean`). The law `heads` gives it at the heads of the tables'
normal-form patterns, where every condition of a leaf the search reaches sits
(`OpenReachable.normalHeadsKept`): a split by variants writes its conditions there, so do
`solveAction` and `solvePremise` at a construction node they insert at such a head
(`withConstructionNormal`), the search marks a construction node elsewhere only in a plan that
closes the leaf, and source-table entries bring their conditions there. Any other graph source
must prove it as an obligation of the scope (`GraphSource.HeadsKept`), since a case with
`irreducible mult(?0, ?1)` would let a solved leaf carry a condition the built trace fails.

| Gap (`CarrierGaps`) | What it states | Residual cases, with examples | What would discharge it |
|---|---|---|---|
| `realized` | The trace read off a solved leaf realizes the leaf. That the trace is valid, generates each fresh name once and meets the criteria's checks is proved for every carrier (`BuiltFromSolved.traced`); the realization is proved over the certificate's laws outside the residual cases (`RealizedResidual`, `CarrierCertificate.builtRealized`). | `laws`: a carrier without the construction laws (`GTheory.ConstructionLaws`), such as a hand-written carrier whose normal form of `h(~0)` is `fst(~0)`; every carrier the frontend builds has them. `split`: criteria data that split a head where the carrier is not argument-wise, such as hand-written data with `exp` among their transparent heads. With the built-in criteria neither occurs (`CriteriaScope.not_realizedResidual`), so neither occurs on WireGuard. | a proof for such carriers and criteria, or a scope that excludes them |
| `equation` | An open leaf with an equation it does not satisfy has a move (`EquationResidual`, `equation_residual`). Elsewhere the search decomposes the smallest failing equation, splits at a ground equation's head or substitutes a definition, or a closer closes the leaf. Proved over a carrier argument-wise at every constructor (`movesAt_equation_of_argwise`). | `sorted`: a side has a sorted metavariable defined by an application whose sort condition is a residual case of `sort` (`isFresh(?2)` with `?0·?0·~1 = ?2`). `base`: in every description of the carrier as ground equations over a base (`GroundHeads`), the equation fails at a head of the base; on WireGuard at `exp`, `mult`, `inv`, `one` or `DH-neutral`. The counting closers close such a leaf where a ground normal form is an atom (`?0·?0 = DH_neutral`) or a metavariable inside an atom counts it `0` times (`?0·?1 = <?0, ?1>`, `inv(?0) = h(?0)`, §1.2), and the search splits an `exp` not known irreducible inside a product or an inverse of such an equation where it stands, so a leaf open there has a move unless the path split it already. An equation is no such case where a side is an application the leaf marks irreducible, at a symbol with a table, against a name, an application of another argument-wise symbol, a closed term of another head or another marked application, which the closer of irreducible applications or the search's decomposition of the two answers (`MarkedSide`, `baseMarkedSide`: `exp(?0, ?1) = exp(?2, ?3)` with both irreducible), nor where a metavariable sits below argument-wise heads and marked applications only, which the occurs check closes, nor where a side is headed by a symbol of the exponents' group (`mult`, `inv`, `one`) and the search's moves or closers in the group answer the equation (`GroupLeft`, `groupLeft_of_step`, `groupLeft_of_occurs`): the counting closers refute it (`?0·?0 = ~1`), the search splits a sorted metavariable and a name or sorted metavariable of its sort that the leaf neither equates nor keeps apart into equal or apart (`?0·?0·?2 = ~1` with `?2` sorted fresh, `splitGroupAtoms`), solves it for a metavariable of coefficient `±1` (`?0·~1 = ~2`, and `?0 = ?0·?0`, solved by `?0 = one`), has a change of variables or a root in the torsion-free group (`?0·?0 = ~1·~1`, root `?0 = ~1`; `?0 = inv(?0)`, root `?0 = one`, whose definition differs from the equation since the normal form of `?0·?0⁻¹` mentions no `?0`), or splits two atoms that are applications of one symbol with as many arguments, at an argument-wise symbol or both marked irreducible, into equal or apart (`pk(?0)·?2·?2 = pk(?1)`, whose equal case adds `?0 = ?1`, `appsSettled_of_noMove`): that split is a move unless the leaf has every equation of its equal case already, and then one of them fails and is smaller than the equation, so the proof answers it first (`SmallerFails`). The case stays for the equations these leave, such as a group equation without a metavariable of coefficient `±1`, without a linear move and with counts that do not refute it, where two atoms were split on the path already and the leaf neither equates nor keeps them apart (the split's case would still be in the leaf unless a substitution dropped a metavariable that a later move brought back, which a path invariant would have to exclude), where at an occurs check two atoms are applications as above and the leaf fails a smaller equation, a metavariable inside an atom only below a product (`exp(?0, ?1·?2) = ?1·?2` with the `exp` irreducible, which has no solution, though only a count of atoms through the product shows it). Over a carrier whose normalization makes a pattern without destructors larger, every equation is here. `ground`: a side the path split already (`Memo.variantSplit`), whose case the proof at the leaf does not read; or a metavariable inside a term at none of the base's heads, below a head that is neither argument-wise nor marked irreducible, where the split of no application below the root at which the occurs check stops is a move. The search splits such an application where it stands (`occursSplitTargets`) where it has a table, no irreducible pattern of the leaf denotes it, the path has not split it, and each case names something new (`variantCaseNews`): so `?0 = <?1, exp(?0, ?3)>` is no residual case, but `?0 = <?1, inv(?0)>` is, as `inv` has no table. `?0 = verify(?1, ?2, <?0, ?3>, ?4)` with `verify(…)` irreducible is none either, since the occurs check closes it, and `?0 = verify(?1, ?2, exp(?0, ?3), ?4)` with only `verify(…)` irreducible is no leaf the search reaches, since the arguments of a marked application have only argument-wise heads (`Invariant.normalConditions`). `coveredModulo`: a side that an irreducible pattern denotes only modulo the theory, where the normal-form conditions leave a residual case. On WireGuard and `dh.spthy`, a leaf whose equations fail only at `verify`, `true` or argument-wise heads is in the gap only at `ground` or at a case of `sort`. | progress at Diffie–Hellman's heads (the split of an exponentiation not known irreducible, the splits of two atoms of a group equation that the path recorded, and at an occurs check the smaller equation the leaf fails, which the proof answers first only at the other equations); a proof at the leaf for a side the path split already at ground heads, with an occurs check below the heads the leaf does not mark irreducible; the moves at the residual cases of `reducible` |
| `sort` | An open leaf with a sort condition it does not meet has a move (`SortResidual`, `sort_residual`). Elsewhere a closer closes the leaf, or the search evaluates by a table's variants, decomposes an equation between argument-wise applications that hides such a definition or a definition by a group term (`isFresh(?x)` with `<?x, ?c> = <?a·?b, ?d>`), and then substitutes the group term's solution although the definitions skip it as cyclic (as Tamarin's unification splits an equation between pairs and applies the unifier to the whole system), names a group term, solves a group equation for a metavariable of coefficient ±1, or, in a torsion-free group, changes variables (`acceptedMoves_ne_nil_of_linearMove`: from `isFresh(?2)` with `?0·?0·?1·?1·?1 = ?2`, `?0 = ?3·?1⁻¹` leaves `?3·?3·?1 = ?2`, which is solved for `?1`). Proved over a carrier argument-wise at every constructor (`movesAt_sort_of_argwise`). | a sorted metavariable defined by a group term the search does not solve (`GroupUnsolved`): the group's symbols are not of arities 2 and 1 (none on WireGuard), or no unsorted metavariable has coefficient ±1 and the search has no linear move (`linearMove`: a group that is not torsion-free, or one unsorted metavariable whose coefficient does not divide another atom's, as in `isFresh(?2)` with `?0·?0·~1 = ?2`, which `?0 = one`, `?2 = ~1` solves); a head with arguments that has neither a table nor a group (none on WireGuard). | progress at Diffie–Hellman's heads, and a move for a group equation without a linear move |
| `reducible` | An open leaf with a reducible instance of a normal-form condition has a move (`ReducibleResidual`, `reducible_residual`). Over a carrier without tables and groups no leaf has such a condition (`leafFailure_ne_reducible`). | `ac`: a condition up to the arrangement of AC factors that a graph source brings of its own (`irreducibleAC (?0·?1)` with `?1` defined as `inv(?0)`). `untabled`: a condition at a symbol without a table, brought by a graph source (`irreducible (inv(?0))` with `?0` defined as `inv(?1)`). `sorted`: a sorted metavariable defined by an application whose sort condition is a residual case of `sort` (`irreducible (exp(?2, ?6))` with `isFresh(?2)` and `?0·?0·~1 = ?2`). `unnormal`: an argument whose factors the check's names reorder, at a table whose argument pattern reads the order of a product's factors (such as `inv(?0)·?1`). With the tables the frontend registers, only `sorted` and `unnormal` occur (`ReducibleResidual.substituted_of_tables`), and only `sorted` where every argument pattern sits at heads that renaming keeps (`SubstitutedResidual.sortResidual_of_headsKept`), as on WireGuard and `dh.spthy`. | `unnormal`: a carrier law that the check's names change an argument only below the metavariables of the matching case's patterns; `sorted`: the move that `sort` needs; `ac`, `untabled`: a scope that asks hand-written graph sources to bring no condition of their own |
| `trace` | No open leaf fails only the trace check (`TraceResidual`, `trace_residual`). Elsewhere the trace read off a leaf without a move replays, generates each fresh name once, and meets the criteria. | only over a carrier without `TermFacts` (WireGuard's: `exp(exp(g, ~0), one)` normalizes to `exp(g, ~0)`), and only at one criterion, `deconstructionFirst`: a `KU` of a fresh name after its `KD`, from a construction at a symbol where the carrier is not argument-wise, which normalization may collapse to the name (`nameCollapsePairB`: over Diffie–Hellman `ku_exp` of `exp(~n, c)` and `inv(c)`, whose value is `~n`; over xor `ku_xor` of `~n ⊕ a` and `a`). Outside the heads of the tables' normal-form patterns (`exp`) the search marks a construction node irreducible only in the suffixes that close a leaf, so no condition at an open leaf excludes it there; Tamarin closes such a node by its test of non-normal terms (`hasNonNormalTerms`, `Constraint/Solver/Contradictions.hs`). Every other step that concludes the `KU` is no case (`Witness.nameCoercedPairB_of_collapse`): `pub` concludes a public name; `gen_fresh` consumes the name's `Fr`, which a step at or before the `KD` consumed, since every rule but `fr` concludes only the fresh names of its premises (`ModelScope.bound`, `fresh_drawn_conclusion`); and a construction at an argument-wise symbol concludes an application of its symbol. It is not excluded on WireGuard. Pairing, the `KD` merges, fresh names and the rest of deconstruction before construction hold on every carrier (`SolvedLaid.deconstructionFirst_of_names`). | Tamarin's normal-form condition on construction nodes at the leaves the search leaves open |

**What the proofs read of a structural carrier** (`CarrierFacts`). The proofs of the gaps read a
structural carrier through three structures, one per field of `CarrierFacts`: `TableLaws`
(`Metatheory/Search/Invariant/Pieces.lean`), `SearchFacts` (`Metatheory/Search/SearchConcrete.lean`) and
`SolvedForm.TermFacts` (`Metatheory/Search/SolvedFormSound.lean`); a structural carrier has all three
(`CarrierFacts.of_structural`). The table has one row per field (`Test/Search/Completeness.lean`
pins their number). The fifth row and genericity hold on every model the frontend builds, the
first four where it proves `{registry}_tableLaws`;
the other two fail over Diffie–Hellman: normalization does not commute with `exp`, and the
argument-wise gate refuses the group's symbols.

| Fact | What it says | What needs it | On a model of the scope |
|---|---|---|---|
| `TableLaws.sound` | every case of a table says what the application is (`SymbolVariants.Sound`) | a replacement by a variant's case implies the definition or sort condition it replaces | no table; Diffie–Hellman's `exp` table has it, as does every other carrier with `{registry}_tableLaws` (`TableLaws.of_soundModulo`) |
| `TableLaws.shaped` | every case has the symbol's arity, and patterns that pass the scope's shape tests | what a split by variants puts in front passes the shape tests | no table; the frontend's carriers pass the shape check (`GTheory.variantsShapedB`) |
| `TableLaws.normalApplied` | every normal-form pattern of a case is an application whose arguments have normal-form instances under normal values (`appliedNormalB`), such as Diffie–Hellman's `exp(?0, ?1)` | the normal-form conditions a case adds keep the invariant (`Invariant.normalConditions`) | no table; part of the same shape check |
| `TableLaws.argsNormal` | the argument patterns of every case have no fresh name, and each is a normal-form pattern of the case or has normal-form instances at normal values (`caseArgsB`) | progress at a reducible normal-form condition (`reducible_residual`) | no table; every carrier the frontend builds over `diffie-hellman` or over no theory with tables, whose ground equations pass `DestructorRules.groundArgsB`, which the kernel decides (`f(<true, x>) = true` fails it) |
| `SearchFacts.shapes` | the shape law (`GTheory.ShapeLaw`): normalizing a term without destructors and primed public names gives one, and group operations are no destructors | the search's leaves are contexts the checker reaches | a structural carrier without a group (`GTheory.ShapeLaw.of_structural`) |
| `TermFacts.constructorsNormal` | normalization commutes with every constructor | the criteria that the trace read off a leaf meets; the realization of a solved leaf does not need it | a structural carrier |
| `TermFacts.argwise` | the argument-wise gate admits every constructor | the moves at equations, sort conditions and fresh names that two nodes take, and the criteria of the built trace; the realization needs it only at the heads the criteria split (`CriteriaScope.splitArgwise`) | a hypothesis of `CarrierCertificate.of_structural` |
| `TermFacts.generic` | the carrier is generic (`Normalization.Generic`) | the disequations, negated actions and fresh names of the built trace: `¬(?x = ?y ⊕ ~a)` under xor holds whether `?x` and `?y` get fresh or primed public names | a carrier argument-wise at every constructor (`GTheory.generic_of_normArgwise`); the carriers of Diffie–Hellman, xor and multiset union, whose equations mention no name (`Test/Theories/Genericity.lean`) |

**The construction** (`SolvedForm.laidTrace`, `Engine/Search/Layout.lean`) reads a trace off a
solved leaf's graph and cannot fail: every class of slots gets one step at its own position. The
solved check's last condition (`SolvedForm.traceFailure`) decides that this trace replays,
generates each fresh name once, and meets the criteria. The trace realizes the leaf
(`BuiltFromSolved.realized`, `Metatheory/Search/Completeness.lean`): a class takes its first node's
step, or logs the `KU` it observes; the edges give the providers (`BuiltFromSolved.edgeProviders`);
the layout follows every ordering, as `cyclicOrder` closes a leaf with a cycle; a negated action
at a class with neither a node nor an observed action holds on the class's dummy `fr` step. A
guarded universal holds at every match the saturation reads, and the saturation reads a match
wherever the guards hold, whatever their order (`SolvedForm.SolvedBuilt.evalT_universal`,
`BuiltFromSolved.matchRead`; tests in `Test/Search/SolvedFormulas.lean`).

A chain of a solved leaf has ended or was unfolded (`chainUnfolded_of_solved`); what Tamarin reads
as a chain waiting at a message variable is a `KD` of that variable here (see below).

**Open leaves that fail the solved check.** Each kind of failure has a move or a closer, or never
occurs, except at the residual cases of the carrier gaps:

| Failure | Answer |
|---|---|
| a reducible normal-form condition | never without tables and groups (`leafFailure_ne_reducible`); otherwise gap `reducible` |
| a universal guarded by the built-in `Fresh` | never (`leafFailure_ne_unrecordedGuard`) |
| `⊥`; a formula the leaf has not opened | its instance with no binding (`acceptedMoves_ne_nil_of_falsum`); its opening (`acceptedMoves_ne_nil_of_unopened`) |
| a guarded universal with an instance the check finds | the saturation's move (`saturationMove?_isSome_of_uninstantiated`) |
| two instances of one rule at one class, or two rules at one class | a closer, or the eager `nodeEq` (`acceptedMoves_ne_nil_of_twoInstances`, `hasMove_of_twoRules`) |
| a negated equation the check finds equated; a negated action its class logs or observes | closed by `openContra` (`leafFailure_ne_disequation`, `openContra_of_negatedLogged`) |
| two edges that edge uniqueness makes one | the eager `edgeUnique` (`acceptedMoves_ne_nil_of_sharedEdge`) |
| an undecided negated ordering; a pending merge, eager split or ordering | that split or move (`acceptedMoves_ne_nil_of_notBefore`, `hasMove_of_unmerged`, `hasMove_of_unsplit`, `hasMove_of_unordered`) |
| an action at a slot whose class has no step, or that no instance of its class logs | its origin, by the rules or a source-table entry (`acceptedMoves_ne_nil_of_actionWithoutStep`, `hasMove_of_foreignAction`) |
| a `KD` of a message variable | closed by `cyclicOrder` where a `KU` of it comes first (`leafCloses_of_kuBeforeKD`; Tamarin's `hasForbiddenChain`); otherwise the provenance moves (`provenanceMoves`), after which `cyclicOrder` closes the leaf (`VariableWalk.cyclicOrder_of_kdOfVariable`) |
| a fresh name that two classes take or generate | the eager `freshUnique` (`hasMove_of_freshTwice`, `hasMove_of_freshGenerated`) |
| a sort condition the leaf does not meet | a closer (`leafCloses_of_sort`) or a move; residual cases: gap `sort` |
| an equation the leaf does not satisfy | the decomposition of the smallest failing one, or a closer (`not_equation_of_noMove`); residual cases: gap `equation` |
| a premise position no edge ends at; a `KU` or `KD` nothing explains | its solution (`supplyMoves`); its explanation (`explainMoves`) |
| only the trace check | never with `TermFacts`; residual case: gap `trace` |

**Ground equations.** Over a carrier with ground equations, the equation cases are stated through
`GroundHeads` (`Metatheory/Search/GroundProgress.lean`), which the frontend emits as
`{registry}_groundHeads` for every model over free constructors or Diffie–Hellman whose ground
equations pass `GroundHeads.rulesB`.
It needs the base's law that normalization makes no application heavier
(`Normalization.NoHeavier`), which xor and multiset union have no proof of. At a ground
equation's head the search splits only an equation, on the head's two variants
(`SymbolVariants.equationsOnly`), or a `KU` where a source-table entry asks for it in normal form
(`Search.kuSplit?`).
`All z #i. Accepted(z, z) @ #i ==> z = true()`, over a rule that logs
`Accepted(m, verify(s, m, pk(k)))`, ends at `verify(?3, ?0, pk(~?1)) = ?0` with `verify(…)`
irreducible, which the occurs check closes (`occursClash`, `Test/Search/GroundTables.lean`).

**Attacks where the criteria do not merge.** The search proposes the origin of a `KU` at a slot
without a rule only where the criteria merge two loggings of one `KU`, as the built-in ones do.
Otherwise it keeps the attacks it finds: on `known_late` (`Test/Search/ReportedTraces.lean`), whose
criteria are not the built-in ones, a six-step attack that derives the name twice.

**Models outside the scope.** The scope asks for Tamarin's intruder. Two models outside it have
leaves with no move whose trace does not replay (`Test/Search/ReadOffGaps.lean`): an attacker rule
concludes a `KU` without logging it (`ModelScope.kuLogged`), so the trace lacks the step that
derives the `KU` of a public name although the attack exists; or the registry has no `pub` rule
(`ModelScope.nameRules`), so that `KU` counts as trivial but no rule derives it.

**What is assumed.** The never-stuck statement and the statement on what `certify` gets take no
hypothesis on the moves but the certificate's gaps.
Nothing is assumed of `omega` or `grind`: the search hands Lean's context
no leaf (`leafHint_ne_lean`), and the checker accepts the plan with no obligation
(`certify_never_stuck`, `certify_proves`). Outside the statements, `certify` assumes the resources
the search and the kernel take, and its unverified rebuilding of the data as literal terms: a wrong
term is one the kernel refuses, never a theorem. The kernel checks the plan with the model's record
of literal Booleans (`RegistryEvidence.ofSplit`), proved equal for every model to the checks the
statements read (`RegistryEvidence.ofChecks`, `<registry>Evidence_eq`).

**Fuel is not monotone.** Below an attacker move by the rules or a chain, the search explores a
step's cases with fuel while their open leaves stay within `rawLeafBound`, and later cases only with
steps that cost no fuel. So with more fuel the leaves a failed search reports need not grow.

**Lemmas that apply a destructor are outside the statements.** The lemma's seed, the context the
search starts from, must apply no destructor (`Ctx.constructorOnlyB`). Over
`rule R: [In(z)] --[A(z), B(z)]-> []`, the lemma
`All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)` puts `fst(<?1, ?2>)`
into an observation: no normal form, which no reduction rewrites and no closer reads, so `certify`
is stuck on that leaf (`Test/Search/Completeness.lean`). The bridge from the textbook attacker and
the `.spthy` reader refuse such a lemma; a lemma stated against the registry's attacker reaches
`certify` as it is. A table of two variants per destructor (the application reduces, or it is
irreducible) would let the existing variant splits handle such terms.

### 6.2 Universals that bind a variable below a product in their guards

The completeness statements leave out a lemma whose negation has a universal that binds a variable
below a symbol where the carrier does not normalize argument by argument (`mult`, `exp`, `inv`,
xor, multiset union, the head of a ground equation; `Search.argwiseGate`) in the guard that binds
it (`Ctx.guardsArgwiseB`, `SeedScope.guardsArgwise`; for a source table's starts,
`TableScope.guardsArgwise`). The frontend admits `exp`, `inv` and `*` in formulas, and `certify`
runs on such lemmas, but warns before it searches.

**Why.** The saturation finds a guarded universal's instances by matching its action guards one at
a time, in the formula's order, then its equation guards, in passes (`findGuardMatch`,
`matchEqGuards`). Modulo the theory, a guard binds a variable below a product to the factors the
observation writes, and a later guard can need other factors of the same product:

```text
builtins: diffie-hellman
rule R: [ Fr(~k), Fr(~l), Fr(~m) ] --[ Start(~k), B(~k*~l), C(~k*inv(~m)), D(~l*~m) ]-> [ ]
lemma guard_mult:
  "All k #i. Start(k) @ i ==> Ex x y #a #b #c. B(x*y) @ a & C(x) @ b & D(y) @ c"
```

The negation's universal is `∀x y #a #b #c. ¬B(x*y) @ #a ∨ ¬C(x) @ #b ∨ ¬D(y) @ #c`. The
guard `B(x*y)` binds `{x, y}` to `{~k, ~l}`, then `C(x)` fails, and the saturation never takes the
instance `x = ~k*inv(~m)`, `y = ~l*~m`, at which all three guards hold. The search stops at a
solved leaf whose trace violates the universal, and `certify` reports that this trace is no attack
(`GuardMult` in `Test/Search/GuardScope.lean`). With the guards in the order
`C(x) & D(y) & B(x*y)`, the lemma is inside, and `certify` proves it.

**The warning.** Before it searches, `certify` evaluates the condition on its starting context and
warns of a lemma outside. The warning names the universal, the variables, the symbol and the
guard, and proposes another order of the action guards where one meets the condition:

```text
warning: certify: the lemma `guard_mult` is outside the completeness statements, …
- the universal `∀ ?1 ?2 #1 #2 #3. ¬B(mult(?1, ?2)) @ #1 ∨ ¬C(?1) @ #2 ∨ ¬D(?2) @ #3`
  of the lemma's negation binds `?1` and `?2` below the product `mult` in `B(mult(?1, ?2))`, …
  Writing `C(?1)` and `D(?2)` before `B(mult(?1, ?2))` puts the lemma inside.
```

A greedy pass finds the order (each step takes the first remaining guard whose unbound variables
sit only at argument-wise positions), so it finds one wherever one exists. `certify` proposes it
only where the reordered context passes the condition (`Search.argwiseIssues`,
`Engine/Search/ScopeWarning.lean`). The report of a later failure points back to the warning.

**Multiset union** is not argument-wise either, so a guard such as `∃ z. x ++ z = y` (a counter)
or `∃ rest. matchingCom ++ rest = com` (a partially matching session) is outside the condition.

**The condition** (`Guarded.argwiseB`) runs the saturation's matcher symbolically over the bound
variables: each binder sits only at argument-wise positions of the first action guard that
mentions it, or, if an equation guard binds it, of the side the saturation matches. A binder that
an earlier guard binds may sit anywhere (`¬B(x) ∨ ¬C(y) ∨ ¬D(x*y)` is inside). This is what the
proof needs: at such a binder, matching modulo AC on normal forms binds it to its value. Below a
product it may bind another factorization, and below an exponentiation or an inverse a normal
form can change the shape around it (`exp(g, x)` at `x = one` is `g`). Matching the guards jointly
modulo the theory, or trying every order of the guards, would lift the condition, but neither
is implemented or proved complete.

## 7. Term theory and rewrite semantics

The prover takes trace terms modulo the registry's normalizer (`GTheory`,
`Tamalean/Engine/Theory/Theory.lean`), which need not be certified (`GTheory.ofNormalizer`). The
registry is its rules only; the normalizer is an instance of `RegistryCarrier registry`
(`Carrier.lean`). `TraceFormula.Holds` reads the normalizer, not `E`; the registry's
`ModuloTheory` instance names `E` (`ModuloTheory.lean`). A separate instance,
`LawfulCarrier registry`, proves the normalizer faithful to `E` (`LawfulCarrier.lean`), usually
from a `NormalizerCert` (`NormalizationSpec.lean`). `model.Holds` does not read the normalizer.
Every step's premises, actions and conclusions are the normalized instances of its patterns, and
a lemma states a property over `E`-classes (`model.Holds`).

**Supported equational theories.** The frontend builds a model's theory and registers its
`ModuloTheory`, `RegistryCarrier` and `LawfulCarrier` instances. The theory is the certified
theory of the model's equational builtin, if any (Diffie-Hellman, xor, multiset union, the
module of group elements over the ring of exponents or additively homomorphic encryption,
`Tamalean.Metatheory.Theories`; at most one per
model), with the model's own equations in one layer on top (`RTheory.withDestructors`,
`DestructorRules.addGround`).
Each such equation is a *destructor axiom*, whose right-hand side is a variable that occurs in an
argument of the left-hand side (`GRewriteRule.valid`), or a *ground equation*, whose right-hand side
is a declared nullary function symbol that is no builtin constant, written `c` or `c()`
(`groundRhs?` in `Tamalean/Engine/Frontend/TamarinFrontend.lean`). A model has one equation per
head. The frontend reports any other equation as an error, such as `f(g(x, y)) = g(x, y)` or
`f(x) = 'c'`. Any further theory needs its own normalizer and, for statements modulo `E`, a
faithfulness proof (for example from a `NormalizerCert`).

The destructors are the heads of the destructor equations: the engine infers them from the
model's equations (`Destructors`, `DestructorRules.isDestructor`), and the signature does not name
them; a ground equation's head (`verify`) is no destructor. Destructors may appear in declared
rewrite rules, from which the attacker's destruction steps are derived, but not in protocol fact
and action patterns: the specification admits them there, as Tamarin does, and the engine refuses
them. Consequences:

- the patterns of protocol rules and of the default attacker contain no stuck destructor
  applications; protocol rules encode successful destructor use through constructor patterns;
- equality is equality of normal forms, but matching is syntactic (§1.2);
- matching and rewriting are not variant-based: only an equation with an application of a symbol
  that has a table of variants is split on its variants (§1.2).

### 7.1 Well-formedness of a step's valuation is not enforced

The rule validator checks pattern arities (`GProtocolRule.valid`); that a protocol rule has no
destructor symbol is the engine's check (`GProtocolRule.constructorOnly`), which the kernel makes of
each model's protocol rules (`SplitAttacker.protocolConstructorOnly`, the registry's flag). An
attacker rule may apply a destructor; the registry check `GRuleRegistry.constructorOnlyB` rules that
out, and every registry the frontend generates passes it
(`GRuleRegistry.constructorOnly_of_default`). But a step's valuation (`GStep.valuation`) is an
arbitrary total term valuation, so a metavariable in a valid pattern can be instantiated with a
ground application **at the wrong arity**, or with a ground term that contains a destructor.

A trace records the normalized instance. What is proved about its terms:

- **destructor-free**, for a registry whose rules are variable-originating and constructor-only
  (`Grounded`) and a carrier that preserves destructor-freeness and reflects it at metavariables
  (`reachable_destructorFree`, `trace_destructorFree`, `DestructorFreeSound.lean`);
- **well-formed** as well, if the normalizer is structural (no equational builtin, no ground
  equations): the normalized value of a step's metavariable is a subterm of a premise term, or an
  atom (`reachable_wellFormed_of_structural`, `WellFormed.lean`);
- **both**, for a carrier with the construction laws and a registry whose rules bind every variable
  of a conclusion at a premise position below argument-wise symbols (`reachable_constructible`,
  `Constructible.lean`). A carrier with ground equations and no equational builtin has these laws
  (`RTheory.withDestructors_constructionLaws`), and so do the frontend's carriers over
  Diffie-Hellman, with or without ground equations (`constructionLaws_withDestructors`).

For any other registry, trace terms need not be well-formed at arity (enforcing it would need a
well-formedness condition on valuations). So the no-stuck-terms restriction holds syntactically for
the patterns of protocol rules and of a registry that passes its check, and for trace terms only
under the hypotheses above.

### 7.2 The exponent ring and the module against prime-order groups

The ring of exponents (`Metatheory/Theories/ExpRing/`: `add`, `neg`, `zero`, `mult`, `one`) and the module of
group elements over it (`Metatheory/Theories/DHModule/`: `exp`, `gmult` and `DH_neutral` on top of the ring)
are read in the structure they model: exponents in `ZMod q`, and group elements in the cyclic group
of order `q`, written additively, with `exp(g, x)` as `x • g`, `gmult` as `+` and `DH_neutral` as
`0` (`ExpRing/ZMod.lean`, `DHModule/ZMod.lean`). An assignment gives a value to every atom: a name,
or an application of any other symbol.

**What is proved.**

- **Soundness.** Terms equal modulo the theory have the same value in every commutative ring, and in
  every module over one, under every assignment (`ExpRing.interp_eq_of_eqs`,
  `DHModule.rval_eq_of_eqs`, `DHModule.gval_eq_of_eqs`). So every equation of the theory holds in
  every prime-order group.
- **Faithfulness for all large primes.** Terms with the same value in `ZMod p` under every
  assignment, for infinitely many primes `p`, are equal modulo the theory (`eqs_of_zmod_infinite`).
  So two terms are equal modulo the theory if and only if they are equal in `ZMod p` for every prime
  `p` (`eqs_iff_zmod`). The theory is exactly the set of identities that hold in
  every prime-order group of large enough order.
- **Faithfulness for one prime, below a bound.** For one prime `q`, terms whose normal forms have
  every coefficient below `q/2` in absolute value and every degree below `q` are equal modulo the
  theory if and only if they are equal in `ZMod q` under every assignment (`eqs_of_zmod_of_bounded`
  with the soundness above). `Bounded S q t` checks the bound on a term, so `decide` discharges it
  for a concrete one.

**Which equalities are missing.** For one fixed `q`, the group a protocol runs in, the theory misses
every identity that depends on `q`. Each involves a coefficient of at least `q/2` or a degree of at
least `q`:

- `q·1 = 0`, where `q·1` is `one + … + one` with `q` summands, and every equation that follows from
  it, such as `exp(g, q·x) = DH_neutral`, or two exponents whose coefficients differ by a multiple
  of `q`;
- Fermat's `x^q = x`, and every equation that follows from it, such as `x^(q+1) = x^2`.

These are within the attacker's reach: `q·1` takes about `2·log₂ q` additions. A theorem modulo the
theory is therefore about the identities that every large prime-order group shares. Whether the
identities specific to one `q` would change a protocol's verdict is not proved.

### 7.3 The module as a builtin

`diffie-hellman-additive` is Diffie–Hellman with addition in the exponent (no Tamarin builtin) and a
product of group elements: the module of group elements over the ring of exponents, without inverses
of exponents. `builtins: diffie-hellman-additive` selects it (`Tamalean.Metatheory.Theories.DHModule`, §7.2) in
both front ends; the theory's Lean names name the algebra. It is not a Tamarin builtin: a `.spthy`
file with it does not load in Tamarin. Its symbols are `add`, `neg`, `DH_zero`, `mult`, `one`, `exp`,
`DH_neutral` and `gmult`, written `add(…)`, `-` (or `neg(…)`), `DH_zero`, `*`, `one` (or `1`), `^`,
`DH_neutral` and `·` (or `gmult(…)`). The addition has no infix operator: `+` is multiset union
only, as in Tamarin, and is an error under this builtin, which cannot be combined with `multiset` (a
model has at most one equational builtin). Inside Lean, `--` starts a comment, so a double negation
is written `-(-x)`. The `.spthy` reader has no `-` and no `·`, and writes `neg(…)` and `gmult(…)`.

A model over the module gets what a model over Diffie–Hellman gets, where it applies:

- the module's symbols, and its carrier with the model's destructor and ground equations on top
  (`RTheory.withDestructors`), with the `ModuloTheory` instance;
- the attacker's theory-deconstruction rules for the eight symbols (`AttackerRules.kdTheoryRule`);
- the laws of the carrier the completeness proofs read (`emitCarrierLaws`), except its tables'
  laws (§7.4);
- the cancellation of a factor that is never zero in the exponents' ring (`cancel`, §1.2);
- the exposure analysis's sources of fresh names and of protocol symbols over every trace,
  certified from the layer-atom law of the module's table
  (`NormalizedEquationalTheory.layerAtomsClosed`);
- the built-in criteria through its table's parts, as every theory described by a table gets them
  (§7.4): its table is one part, a ring acting on a group merged over its powers, which the kernel
  recognizes from the entries (`PartKind.ringAction`). Its slice (`DHModule.SliceLocal.slice`) has
  Tamarin's normal-form tests at the eight symbols, with `add`, `mult`, `exp` and `gmult` not
  following themselves, the module's closures stated at its symbols, and no deconstruction of a
  term off the model's theory symbols. It reads only the carrier at the eight symbols, so it keeps
  its slice next to other theories of a table, and `certify` searches the traces the criteria keep.
  Where only fresh names' check fails, the model gets the criteria up to the commutative criterion,
  and the frontend says so in an info; where another check of the slice fails (the other
  constructors' roots off the table's symbols, normal construction at the eight), it gets none,
  with an info. On `Tamalean/Examples/DHModule`
  it proves `ni_agreement_init`; forward secrecy still needs its helper `honest_key_secret`, as over
  every trace;
- the bridge from the textbook attacker (`TextbookRequirements`). Its swap of stuck terms reads the
  swap law of a composable theory (`GTheory.destructorNormal_of_swapAtEach`,
  `…_addGround_of_swapAtEach`) and, since the module cancels, the model's normal-construction
  evidence, which comes with the criteria. The model's lemmas are stated against the textbook attacker, as every model's are.

What it does not get:

- **Source tables.** Over every trace the chains of the theory's deconstructions do not end, and
  the frontend computes no table for the traces the criteria keep either; the model's sources are
  the exposure analysis's.
- **Tables of variants at its symbols** but `mult`'s, `gmult`'s and `exp`'s (§7.4). At `add`,
  whose group the carrier records, the search solves equations by the group's steps (§1.2).
- **Facts for the leaf tactics** (`Leaf.LeafTheory`), and the law of the ground equations' heads
  (`GroundHeads`), as for xor and multiset union.

`Tamalean/Test/Frontend/ModuleBuiltin.lean` pins all of this down on a small model, and
`Tamalean/Examples/DHModule` is `dh.spthy`'s protocol over the module.

### 7.4 Theories described per symbol

A base theory a model supplies (`with_theories`) describes its normalizer as a table of the
builder's primitives (`SymbolNormalizer`,
`Tamalean/Engine/Theory/SymbolNormalizer.lean`), whose laws
`symbol_normalizer_laws` proves from the table (`LawfulSymbolNormalizer.ofShapes`,
`Tamalean/Metatheory/Theories/SymbolNormalizer/Shapes.lean`). It states its table's parts once
(`TableParts`), from which a model over it gets its criteria; where it states none, the frontend
gives an error that prints them. What the primitives cannot say needs a proof of its own
(`MergeForm.rule`, or a `LawfulSymbolNormalizer` proof written by hand):

- **Every entry gives its symbol search moves**, computed from the entry: a group's record or a
  table of variants, or none needed (kept, AC only). The frontend rejects a model whose base
  theory's table has an entry that gives none, with an error that names the symbol, the entry and
  why (`SymbolNormalizer.withoutMoves`): a merge or rules at the root given by a function
  (`MergeForm.fn`, `RootForm.fn`), which have no patterns to compute moves from, though such a
  table can have its laws; and an entry whose mechanism the kernel's checks refuse, such as a merge
  by a rule that fails `ruleMergeOk` (below). A group without a merge whose inverse and unit are
  not the table's has no laws, so no lawful table has one
  (`Tamalean/Test/Frontend/TableMoves.lean`).

- **Exponentiation** (`RootForm.action`) is a binary symbol whose second argument is the exponent,
  with an absorbing base; its product is a group's without a merge or a ring's; it distributes only
  over an AC symbol with that base as its unit, without a merge or with the merge linear in its
  exponent over the ring's sum. A symbol has the action or rules at its root, not both.
- **Rules at a root** have arguments of the theory's symbols and a right side of kept symbols over
  variables of the left side, and left sides that clash pairwise. One that is an equation of the
  theory agrees when its arguments are kept, or when its first is a group's linear merge's symbol
  with the merge's value a variable, and the rules have its unit instance; otherwise its laws are
  the theory's to prove. A rule that is no equation of the theory holds as a group's unit rule, as
  a unit instance, or by a proof the theory passes (`symbol_normalizer_laws … with h`).
- **A group's merge** is linear only, at a group's sum, with the unit rule at its symbol.
- **A ring's symbols** must be passed distinct and at their arities
  (`symbol_normalizer_laws … using`).
- **Tables of variants** (`SymbolNormalizer.variants`): a symbol with rules at its root gets one
  where the kernel decides that each rule's right side has only variables of its left side, its
  arguments only kept or foreign symbols below their roots, and its two sides no common instance
  (`SymbolNormalizer.ruleOk`). An AC symbol with a unit gets one without a merge, with equal atoms
  that cancel, or with a linear merge, with `one` only into an action that distributes over the sum
  (`SymbolNormalizer.acTable?`), unless the table records a group at it (`SymbolNormalizer.grouped`,
  as xor with its unit kept): a sum gets either
  its group's moves or tables, a group with a linear merge both. A sum whose merge is a rule gets a
  table where the kernel decides that
  `left` is an application of neither the sum nor its unit, `left` and `right` have only kept or
  foreign symbols below their roots, `right` is `left` with its variables renamed one to one and the
  shared ones kept, and the result has only their variables and only symbols at which normalization
  agrees with the merges' (`SymbolNormalizer.ruleMergeOk`), and none otherwise.
  The split takes one part of a sum at a time, and the search makes it
  only where the part it takes off, the sum's last argument, is a name, a metavariable sorted as one
  or an application at an argument-wise, kept or keyed symbol (`splitBounded`).
  So it does not unfold a sum of any
  length, and a leaf with a sum of parts the context does not know, `f(?0, ?1)` equal to a name,
  stays open. A sum that never cancels, with no merge or a linear merge or a rule into a kept symbol
  other than its unit, also gets a table for sort conditions (`SymbolNormalizer.sortTable?`),
  which the search splits without the bound: such a sum is a name only where one part is the unit.
  An equation of such a sum with a name is still split by its first table, with the bound. The
  closer of irreducible applications reads an irreducible sum as written, so a split of a sum equal
  to a name may leave the case of two atoms out of order open. The frontend proves no
  `{registry}_tableLaws`, `{registry}_tableHeads` or `{registry}_tableHeadsTabled` for a model with
  such a table.
- **A ring's product** gets a table (`SymbolNormalizer.ringTable?`): the cases of a sum at the
  product and the ring's unit, and those of the zero, a sum and a negation as an argument, with the
  same bound on the split. It covers every application, so the search is complete modulo
  termination, and it does not terminate in general: a ring's equations include Diophantine
  equations, which no procedure decides. On `f(?0, n)` equal to a name `m`, a sum for `?0`
  distributes, and each part's product is split again. Nor does the frontend prove those three
  laws of the tables for a model with this table.
- **An action** gets Tamarin's variants of exponentiation, with a ring's zero exponent and, where it
  distributes over an AC symbol, a base that is an application of that symbol, distributed
  (`SymbolNormalizer.actionTableOf`); a group's over no symbol gets exactly Tamarin's five cases.
  Its product and the symbol it distributes over must be the table's entries
  (`SymbolNormalizer.expsAtB`, `SymbolNormalizer.overAtB`).
- The theory's equations besides AC must be ones the table agrees on, syntactically: those its
  entries stand for, or a group's Lankford rules; a linear merge's variables are numbered in the
  order of its symbol's arguments (`linPats`).

### 7.5 Additively homomorphic encryption as a builtin

`builtins: additive-homomorphic-encryption` (`Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption`,
no Tamarin builtin) has the symbols `henc`, `hdec`, `hpk`, `hadd`, `hneg`, `hzero`, `padd`, `pneg`
and `pzero`, written as applications, and the equations AC of `padd` and `hadd`, their units and
inverses, `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)` and `hdec(henc(x, hpk(y)), y) = x`.
Its key symbol `hpk` is its own, not the `pk` of other builtins. A model over it gets and lacks
exactly what a model over the module does (§7.3), from its own table (§7.4), but for the criteria,
the ring's cancellation and the tables of variants: its table, one theory with a group
whose atoms merge, gives it the
built-in criteria (§8); its table's rules at `henc` and `hdec` give one table of variants each,
and its ciphertext group's merge gives one at `hadd`; the search splits on them.
`Tamalean/Test/Frontend/HomomorphicBuiltin.lean` pins this down.

`certify` finds the honest tally, but not the trace in which the attacker cancels a cast vote by
posting the ballot `c` and `hneg(c)` (`Tamalean/Examples/HEncGroup`): the search decrypts a cast
ballot with a key it has not chosen yet (`hdec(henc(~v, hpk(~t)), ?k)`) and splits that ciphertext
on its variants until the fuel runs out. That trace is written by hand.

## 8. Lemmas that mention `KU`, and redundancy criteria

Tamarin's constraint solver rules out attacker derivations for which an equivalent derivation
always remains: the attacker builds a pair from its components instead of coercing it, derives each
message once, and so on. Tamalean calls these *redundancy criteria*, and the traces a model's
criteria keep are its *non-redundant traces*. Tamarin's normal-form conditions (CSF'12, §V-C,
N1–N7) are redundancy criteria in this sense, and its normal dependency graphs are the
non-redundant traces of its attacker under them. Tamalean's built-in criteria are not exactly those
conditions (below), and the registry's attacker has no construction rule for a destructor (§3), so
no theorem relates a model's non-redundant traces to Tamarin's normal dependency graphs.

**How lemmas are read.** A lemma written as `model.Holds (tamarinFormula …)` or read from a `.spthy`
file is, unless it mentions `KU` or `KD`, stated over every trace of the textbook attacker (the
model's statement `model.Holds φ`, §3); one written against the registry's attacker, over
every trace of that attacker. For a *bridgeable* formula (`TraceFormula.bridgeableB`: no `KU`
action, every time quantifier guarded, closed) this is Tamarin's reading: a redundancy elimination
only adds and drops `KU` labels and silent steps, which such a formula cannot see (Tamarin's
Lemma 19). This bridge is proved for all criteria (`RedundancyCriteria.holds_iff`;
`Tamalean/Test/Semantics/GuardedInvariance.lean` shows that each side condition is needed). A time
point is guarded as in Tamarin's guarded fragment (`NNFFormula.timeGuarded`): by an action of its
block's guard, or by a guard equality whose other side is guarded or bound further out, so
`Secret(A, B, s) @ i & j = i ⇒ Honest(A) @ j` is bridgeable. Unlike Tamarin, the check does not ask
message variables to be guarded, and it accepts, soundly, a few formulas outside the guarded
fragment (a guard among the negated atoms of a universal's consequent).

**Lemmas with `KU`.** For a lemma that mentions `KU` the readings may differ. An all-traces lemma
with `KU` over every trace is at least as strong as over non-redundant traces (Tamalean's
counterpart of Tamarin's reading), and can be false where that one holds:
`KU(<'1', x>) @ i ⇒ ∃ j. KU(x) @ j` is false over every trace, and `certify` proves it over
non-redundant traces (`Tamalean/Test/Redundancy/Pairing.lean`; also `FreshNames.lean`,
`Merges.lean`). An exists-trace lemma with `KU` over every trace is at most as strong. So the
`.spthy` reader asks the command to name the layer of a lemma on `KU` or `KD` (§5): the
non-redundant traces, or every trace of the registry's attacker. `chain_origin.spthy`'s
`got_origin` holds over every trace (`Tamalean/Test/Checker/Chains.lean`); `union_elements.spthy`'s
`element_before_union` holds over the non-redundant traces, and is false over every trace
(`Tamalean/Test/Redundancy/UnionElements.lean`).

**Which tactic proves which statement.** `certify` and the tactics that work by hand (`check`,
`check_open_partial`, `refute_enter`, the step tactics) search and check over the
traces some criteria `R` keep (the step tactics see `hnonredundant : R.NonRedundant dt`). A
statement over non-redundant traces is entered as it is, a lemma over every trace through the
bridge, and a lemma against the textbook attacker first through the bridge to the registry's
attacker (§3). Where the bridge does not apply (the formula mentions `KU`, has an unguarded time
point or is not closed, or the model declares no criteria), `refute_enter` enters the lemma over
every trace, as a lemma over the traces no criteria keep (`RedundancyCriteria.holds_iff_none`: `R`
is `RedundancyCriteria.none`, which keeps every trace), and says so in an info line; `refute_enter
all_traces` enters a lemma over every trace so even where the bridge applies. The step tactics,
`certify_leaf` and `refute` then search with the data of no criteria, read only the sources
certified over every trace (§1.3), and seed only lemmas that hold on every trace
(`Tamalean/Test/Tactics/AllTracesByHand.lean`). The other tactics refuse the goal before any search,
name the reason, and offer two ways forward:

- state the lemma over non-redundant traces, `ModuloTheory.HoldsNonRedundant registry
  (tamarinFormula …)` (`Redundancy.lean`; examples in
  `Tamalean/Test/Redundancy/NonRedundantTraces.lean`). The `.spthy` reader states such a
  lemma on the layer its command names (`restating_non_redundant [l]`, §5). Its meaning depends on
  the criteria of the `HasRedundancyCriteria` instance in scope; a lemma over every trace never
  does;
- prove it over every trace with `certify_all_traces`: the same search with no criteria (no eager
  splits, merges, ordering or forbidden patterns), checked by `checkTree_sound`. It only
  proves; at a leaf with no move its report points back to `certify`, and to
  `refute_enter all_traces` to go on by hand.

Limits of this split:

- a lemma over non-redundant traces is reused only over the same traces, with `with_nonredundant
  [L]` (in `certify`, `certify_leaf`) or `reuse_nonredundant [L]`; `with [L]` and the completeness
  statements take only a lemma that holds on every valid trace (`ReusableLemma.Holds`). A lemma
  proved under restrictions becomes a restriction of the goal (§5);
- over every trace there are no criteria to cut a chain: over Diffie–Hellman, a chain of `d_exp`
  deconstructions from a received `pk(~k)` has no end, so without the exposure analysis's sources
  (§2) the search over every trace does not end
  on `dh.spthy`'s lemmas, and a proof by hand stops where the chain starts unless a seeded lemma
  closes the leaf; over such a theory there is no source table over every trace either (§2);
- a goal that a trace proves is `certify`'s (§6); `certify_all_traces` refuses it.

**One set of built-in criteria.** Every model gets the same criteria, as Tamarin has one fixed set
of normal-form conditions for every theory (`Builtin.criteria`, `RedundancyForbidden.lean`), in
this order: normal construction, normal deduction, pairing, the merges, deconstruction at the first
argument of a commutative symbol, deconstruction before construction together with fresh names, the
product split, and forbidden exponentiation. A criterion about a theory restricts only steps at its
symbols, so on a model without theory symbols the set keeps exactly the traces of pairing, the
merges, deconstruction before construction and fresh names (`Builtin.nonRedundant_iff_empty`; see
`Tamalean/Test/Redundancy/BuiltinWithoutTheory.lean`).

The frontend decides the requirements once per model, in the kernel. **A model that fails one gets
a front-end error** naming the requirement and the rules that fail it, and is declared without
criteria; a model over a theory with table parts (xor, additively homomorphic encryption, a theory
the model supplies with table parts) gets an info instead, and no criteria: `certify` refuses its
all-traces lemmas, and `certify_all_traces` proves them over every trace,
as `refute_enter` and the step
tactics do by hand. The usual cause is a Diffie-Hellman rule that fails the multiplication
restriction (below). A model with a rule that takes a variable of a conclusion from no subterm a
premise keeps (where fresh names would be unsound) fails only fresh names' check: it keeps the
criteria up to deconstruction at the first argument of a commutative symbol, with an info.

**Multiset union is the one exception.** Deconstruction before construction is not proved under a
union, so such a model keeps its own criteria (`Builtin.unionCriteria`): pairing, the merges, one
element out, union elements, and fresh names where it passes their requirements. The frontend says
so in an info. The criteria, eager splitting and default sources per model:

| Model (with or without ground equations) | criteria | eager splitting | default sources (§2) |
|---|---|---|---|
| no equational builtin | the set; up to the commutative criterion if a rule takes a variable only from below a ground equation's head | ✓ | derived from the registry; over every trace, the exposure analysis after them |
| Diffie-Hellman | the set; error if a rule fails the multiplication restriction; up to the commutative criterion if one takes a variable only from below a theory symbol, a destructor or a ground equation's head | ✓ | a source table for the traces the criteria keep; the exposure analysis over every trace |
| xor | the set, from its table's slice; up to the commutative criterion if a rule takes a variable only from below a theory symbol, a destructor or a ground equation's head | ✓ | a source table for the traces the criteria keep; the exposure analysis over every trace |
| multiset union | one element out, union elements, pairing, the merges; fresh names unless a rule takes a variable only from below a ground equation's head | ✓, of pairs and unions | the exposure analysis's |
| the module of group elements (`diffie-hellman-additive`) | the set, from its table's slice, with Tamarin's normal-form tests (`NormalForm.deduction`); up to the commutative criterion where only fresh names' check fails (§7.3) | ✓ | the exposure analysis's, over every trace |
| additively homomorphic encryption (`additive-homomorphic-encryption`) | the set, from its table's slices (below) | ✓ | the exposure analysis's, over every trace |

A table that is one theory with a group whose atoms merge (homomorphic encryption over groups,
the builtin's or one a model supplies) states it as its part's kind, checked once with the theory
(`PartKind.merged`), and gets the built-in criteria for that group, with a rule over it only where
the rule is decryption's two rules at the root (`SymbolNormalizer.overShape`; `kindOf` proposes a
table's first such group). A theory with two such groups, decryption written with other rules, or a
model that fails the slices' checks gets the exempt slice: up to deconstruction at the first
argument of a commutative symbol (an info says why). A table of several theories with such a group
gets no criteria.

A table with additive Diffie–Hellman's shape, a ring acting on a group merged over its powers (the
builtin's, or the same entries at other symbols), states it as its part's kind, checked once with
the theory (`PartKind.ringAction`), and gets its slice next to any other part
(`Test/Redundancy/TheoryParts.lean` unites it with xor's).

The criteria in turn (a criterion's *forbidden pattern* closes a branch no non-redundant trace
realizes):

**Pairing** (`RedundancyPairing.lean`) is Tamarin's N2 for `pair`: no `coerce` concludes
`KU(<a, b>)`; the elimination takes the pair apart (`kd_fst`, `kd_snd`) and rebuilds it with
`ku_pair`. It requires the projection and construction rules and a normalizer argument-wise at
`pair`. Its pattern is Tamarin's `illegalCoerce` for pairs, read after the context's definitions (a
`coerce` of `?x` with `?x = <a, b>` counts). Eager splitting of a logged pair needs the carrier law
`GTheory.KeepsArgwiseRoots` (`RootHeads.lean`), which holds without an equational builtin and under
multiset union, and survives ground equations. Under Diffie-Hellman or xor a construction can
cancel to a pair (`(<a, b>^x)^(x⁻¹)`, `<a, b> ⊕ c ⊕ c`); there normal construction gives the same
evidence.

**Normal construction** (`RedundancyNormal.lean`) is the part of Tamarin's N1 (rule instances are
↓-normal) about a construction's conclusion: a construction at a theory symbol (`exp`, `mult`,
`inv`, `one`, `DH_neutral`; `⊕`, `zero`) concludes an application of a theory symbol, never a pair
or another *layer atom* of its premises. So `ku_exp(<a, b>^x, x⁻¹)` and `ku_xor(<a, b> ⊕ c, c)` are
ruled out. Tamarin's N1 asks more (every term of the instance normal). Requirements
(`NormalConstruction.okB`): the default attacker's shape, fresh names from `fr` alone, `coerce`,
theory symbols that are non-argument-wise constructors with a deconstruction rule at every
argument, and the carrier laws `GTheory.OffLayerRoots` and the theory's layer-atom law. Declared
for every model over an equational theory but multiset union.
Its pattern `kuOffLayer` closes the `ku_exp`, `ku_mult`,
`ku_inv` (`ku_xor`) cases of `KU(~x)`, `KU('c')` and `KU(<a, b>)`, but no case of a chain.

**Deconstruction at the first argument of a commutative symbol** (`RedundancyCommutative.lean`).
Tamalean's deconstruction rules are per argument position; at `mult` or `⊕` the second-argument
rule (`d_mult_1`, `d_xor_1`) repeats the first with the arguments swapped. Tamarin, whose rules are
modulo AC, has no second-argument `d_xor` and no deconstruction at `mult`.
The criterion drops steps of the
second-argument rule of a symbol the carrier records as commutative (`GTheory.commutative`).
Requirement (`CommutativeDeconstruction.okB`): each commutative symbol is a binary constructor whose
first-argument rule is in the registry. Pattern: `kdSecondArgument`. The exponent rule `d_exp_1`,
which Tamarin does not have either, is excluded by normal deduction.

**The multiplication restriction** (`DHGroup.multRestrictedB`, `MultRestricted.lean`) is a
requirement under Diffie-Hellman, not a criterion. It gives the *factor invariant*
(`DHGroup.factor_invariant`; CSF'12 extended version, Lemma 13): every atom of a product at an
*accessible* position (no exponent above it) of a concluded fact is known, up to inverse, before the
step. It asks less of a conclusion than Tamarin's `multRestrictedReport'`: it reads only accessible
positions (an exponent may hold anything), and a term there must be *given*, unless it is a public
or fresh variable, a name, or a non-product application whose arguments pass (of an
exponentiation, the base). Given means exposed by a premise (below argument-wise symbols, below
`inv`, in an exponentiation's base; a product only whole) or built by `mult`, `inv`, `one` from
whole `KU`, `KD` and `In` premise terms, modulo the group laws: `[In(x*y), In(x)] --> [Out(y)]`
passes. The kernel looks for the rational combination up to powers of 16 (`DHGroup.eliminateBound`)
and checks it. Each clause is needed (`Tamalean/Test/Theories/DHFactorInvariant.lean`). The check is
incomplete: it compares factors as written (`x^(y*z)` and `(x^y)^z` are two) and knows only `KU`,
`KD` and `In` premises, so `[St(x*x)] --> [Out(x*x*x)]` fails. The attacker's rules pass, as do
`dh_exponent.spthy`, the signed Diffie-Hellman example and Tamarin's 24 CSF'12 DH examples.

**Normal deduction** (`RedundancyDeduction.lean`, generic in a `TheoryDeduction`): the attacker's
steps at theory symbols are Tamarin's. A construction does not cancel (Tamarin's N1 for
construction rules), a deconstruction reads a `KD` the theory admits (where Tamarin has a
non-trivial variant of the rule), and no deconstruction reads the `KD` an earlier one at that symbol
concluded (Tamarin's `forbiddenEdge`). The elimination (`NormalDeduction.eliminate`) is the papers'
induction (CSF'12 extended version, Lemma 1; CSF'18, Theorem 1).

- *Diffie-Hellman* (`Metatheory/Theories/DHGroup/NormalDeduction.lean`): requirements
  (`DHGroup.DeductionRequirements`) are normal construction's, the multiplication restriction, the
  five DH symbols, and every rule that reads `KD` is `coerce`, a theory
  deconstruction, or a destruction whose walk down its carrier is closed. The restriction is
  needed: after `Out(~a*~b)` and `Out(~b)` the attacker learns `~a` only by deconstructing the
  product (`Tamalean/Test/Redundancy/NormalDeduction.lean`).
- *xor* (`Metatheory/Theories/Xor/Slice.lean`): `d_xor_0` steps are Tamarin's two xor
  deconstruction rules in normal form (`[KD(x⊕y), KU(y)] --> [KD(x)]`,
  `[KD(x⊕y), KU(y⊕z)] --> [KD(x⊕z)]`). Requirements (`Xor.PatternLocal.ofCheck`, with
  `Slice.Facts`): normal construction's, the carrier's laws (proved with destructor and ground
  equations), the symbols `⊕` and `zero`, and covered readers of `KD`. Nothing is asked of the
  protocol's rules.
- *diffie-hellman-additive* (`Metatheory/Theories/NormalForm/`, `Metatheory/Theories/DHModule/`):
  normal constructions are Tamarin's normal-form condition N1, the application is its own normal
  form up to the arrangement of an associative-commutative symbol's arguments; `add`, `mult`, `exp`
  and `gmult` do not follow themselves. These tests read nothing of the module; what the module
  proves is a closure at each of its symbols, once for normal deduction and for what the first
  pass keeps (`NormalForm.Mode`), from which its slice's closures follow
  (`NormalForm.Local.Closures`, `DHModule.SliceLocal.slice`). Requirements: normal construction's
  at the eight symbols, the carrier's additive Diffie–Hellman there (from the table part's check),
  and the other constructors' roots off the table's symbols. Nothing is asked of the protocol's
  rules.
  The closures at `add` and `neg` are any abelian group's (`NormalForm/GroupSum.lean`),
  the one at `mult` any commutative ring's (`NormalForm/RingProduct.lean`); those at `exp` and
  `gmult` are the module's. A weaker condition, such as one
  that only asks a construction to keep its arguments' atoms, would prune more traces and could
  probably be proved too; that is future work.

Its patterns are `kdUnadmittedRule` (a step of `d_exp_1`, `d_mult_0`, `d_mult_1`, `d_xor_1`),
`kdUnadmittedPremise` (a premise of an unadmitted shape under every valuation, such as a `d_exp_0`
premise that is no exponentiation), `kdTwice` (a realized edge from one `d_exp_0` or `d_xor_0` into
another) and `kuCancels` (a construction with the arguments of no normal application, such as
`ku_exp` with exponent `one`); under xor also `kdUnadmittedKey` (a `d_xor_0` node whose key cancels
all of the received sum or none of it, read where each summand of the sum and each of the key are
equal or atoms apart by their heads, their sorts or a negated equation). Some theories also have
`kdTrivial` (a deconstruction whose application is its own normal form) and `kdOnePart` (one at a
group that reads a single atom). **Gaps under xor:** in
LAK06 (`Tamalean/Examples/Xor/AgreementTag.lean`) the search for READER runs out of fuel on
a `KU` of a sum that grows each round, where Tamarin splits the attacker's
knowledge of a sum into its parts. The regress on the key of a `d_xor` chain is in §3.2.

**The product split** (`RedundancyProductSplit.lean`) is Tamarin's condition on the `KU` of
products and inverses (`insertAction`; `illegalCoerce` forbids a `coerce` of a product): a step that
logs `KU` of a product or an inverse comes after steps that log the `KU` of each atom. The checker
splits a logged product into the atoms that survive in every instance (`splitPatternAtoms`):
`~a*~b*inv(~c)` gives `~c` only where the context tells `~c` apart from `~a` and `~b`; otherwise
it adds nothing and the search leaves the `KU` to the rules.

**Forbidden exponentiation** (`DHGroup/ForbiddenExp.lean`) is Tamarin's N7 (`hasForbiddenExp`): no
`d_exp_0` step reads `KU(e)` and concludes `KD(g^c)` with `g` free of fresh names and every atom of
`c` an atom of `e` (`forbiddenExp`). Tamarin counts multiplicities; the criterion asks each atom
once. Its pattern acts in the search and in source tables; the base must be a public name as
written. **Not done:** recording that the `KD` premise of `d_exp_0` is irreducible.

The module (`diffie-hellman-additive`) has no counterpart of forbidden exponentiation. Under
Diffie–Hellman the criterion is sound because the attacker knows every atom of an exponent it
knows (the factor invariant, `DHGroup/FactorInvariant.lean`, which holds under the multiplication
restriction), so it can build `c` from them. Over the module the same test would be unsound: with
`[Fr(~a), Fr(~b)] --> [Out(add(~a, ~b)), Out('g'^~b)]`, the attacker learns
`'g'^add(~a * ~b, ~b * ~b)` only by `d_exp_0` on `'g'^~b` and `add(~a, ~b)`, a step the test would
forbid, since it knows neither `~a` nor `~b`. A sound version needs an atom law for the ring: the
attacker knows every atom of a ring term it knows, under a restriction on the model's rules like
the multiplication restriction.

**Bounded chains of deconstructions** (Tamarin's N12, `maxApplications` in
`Theory/Tools/IntruderRules.hs`) restricts nothing on the equations the frontend reads, in Tamarin
either, so there is nothing to port. Tamarin bounds a deconstruction rule from a user's equation
only where the rule's conclusion unifies with the term it takes apart. It generates a rule only
where the conclusion is a proper subterm of that term (for `f(g(h(x))) = g(h(x))` it generates
none), and a term never unifies with a proper subterm of itself, so every such rule gets the bound
0, which the solver reads as no bound. Tamarin's one bounded chain is at xor: a xor deconstruction
never takes apart another's conclusion. Here that is `kdTwice`.

**Union elements** (`RedundancyUnion.lean`) follows Tamarin's solver (no numbered condition):
Tamarin never solves the `KU` of a union by a rule in trace mode, and `insertAction` adds the `KU`
of each flattened argument earlier (`Tamalean/Test/Spthy/spthy/union_elements.spthy`). The criterion
(`ElementsFirst`): a step that logs `KU` of a union comes after steps that log the `KU` of each
element; like Tamarin, it allows a `coerce` of a union whose elements are known. Requirements
(`UnionElements.Requirements`): pairing's, a binary union constructor with its deconstruction and
construction rules, only `coerce` and the union deconstruction read `KD` of a union,
the carrier law `GTheory.UnionCarrier`, and that no other constructor makes a union
(`GTheory.UnionRoots`). No forbidden pattern; its evidence splits a union.
**One element out** (`RedundancyOneElementOut.lean`, `OneElementOut`) is Tamarin's chain step at a
union (`mkDUnionRule`): every union deconstruction concludes an element, never a union.

**Fresh names** (`RedundancyFresh.lean`) is Tamarin's forbidden-`KD` condition (`hasForbiddenKD`,
outside N1–N7): no step concludes `KD(t)` for a `t` without a fresh name, since the attacker can
build `t` from public names. Tamarin also exempts terms with a private function symbol, which
Tamalean does not have. It rests on constructibility (§7.1) and the carrier's construction laws
(`GTheory.ConstructionLaws`). Requirements (`FreshNames.okB`): variable origination with every
variable of a conclusion in a premise subterm below argument-wise symbols only (Tamarin's
well-formedness condition on reducible symbols in premises), `pub` and every construction rule.
So `[In(verify(s, m, p))] --> [Out(m)]` fails, and must: it receives `true` with `m = fst('c')`, a
stuck term no construction builds (`Tamalean/Test/Redundancy/GroundCriteria.lean`). Under multiset
union the check descends through unions (`[In(x ++ y)] --> [Out(x)]` passes). Under Diffie-Hellman
or xor the criterion is part of deconstruction before construction (below). Its pattern `kdFresh`
(Tamarin's `neverContainsFreshPriv`) closes `KD(t)` where `t`, in open normal form after the
context's definitions, applies no destructor and has no fresh name and only public-sorted variables
(`KD(h($A))`, `KD(('g'^~x)^inv(~x))`). Where `normNodeTerm` keeps a term as written, it closes
less (`KD(sdec(senc('c', ~k), ~k))` stays open); that does not arise inside the completeness scope.

**The merges** (`Merges.lean`) are Tamarin's N5↑ and N5↓: no two steps conclude one `KU` fact, nor
one `KD` fact (`kuMerged_iff`, `kdMerged_iff`). Facts are compared as normal forms, so the merges
hold for every model; the rules must derive what they log or conclude (`MergeFacts`).

**Deconstruction before construction** (`DeconstructionFirst.lean`) is Tamarin's N6: no step
concludes `KD(t)` after `KU(t)`, and a step concluding `KU(t)` after `KD(t)` is a `coerce`, unless
`t` is a pair or an application of a non-argument-wise symbol (`exp`, `mult`, `inv`, `⊕`). That
exception makes it weaker than N6 (which asks for the `coerce` there too, except at an inverse), so
a theorem over the traces it keeps holds on more traces. It asks what the checker enforces
(`Reduction.kdBeforeKu`): elsewhere a value need not be an application of that symbol
(`exp(<'a', 'b'>, one)` normalizes to `<'a', 'b'>`). Tamarin's solver enforces the same (its
`exploitUniqueMsgOrder` and `illegalCoerce`).

- *Without an equational builtin*: requirements `DeductionOrder.Requirements.ofEmpty` (the default
  attacker followed by protocol rules, fresh names from `fr` alone, no commutative symbol, and
  every rule reading `KD` is `coerce` or a destruction whose walk down its equation is closed and
  argument-wise) and `GTheory.KeepsArgwiseRoots`.
- *Under Diffie-Hellman or xor* (`RedundancyDeductionOrder.lean`): one criterion with fresh names
  (`DeductionOrder.freshStep`); requirements (`DeductionOrder.FreshRequirements`): normal
  deduction's, `FreshNames.constructOkB`, the construction laws, and that a normal form at a theory
  symbol is a normal application. `[In(x^e)] --> [Out(x)]` fails, and must (at `x = 'h'^fst('c')`,
  `e = inv(fst('c'))` it sends a stuck term); Tamarin's well-formedness check rejects it too. So
  does `[In(x*y), In(x)] --> [Out(y)]`, while `[!Pk(A, 'g'^e)] --> [Out('g'^e)]` passes, as in
  Tamarin (`Tamalean/Test/Redundancy/DeductionFresh.lean`).

**Not done:** the version under multiset union (`d_union` concludes an element that need not be an
argument of the construction that built the union); and Tamarin's chain condition N6′
(`hasForbiddenChain`) as a condition of its own.

**A model's own criteria.** A model may add criteria (`RedundancyCriteria.extend` with a
`RedundancyStep`), proving only trace-level facts: the elimination keeps the trace valid,
establishes the criterion, keeps the earlier ones and the labels that are not `KU` actions
(generic lemmas in `TraceSurgery.lean`; example `Tamalean/Test/Redundancy/NoAbort.lean`). The
elimination is a proof that such a trace exists (`RedundancyStep.Pass.exists` gives one from a
function), and nothing runs it. **The
soundness of a lemma over every trace never depends on the criteria**; they only affect search.

**Patterns and evidence in the checker.** The checker over non-redundant traces (`checkPlanR`)
accepts every plan that `checkPlan` accepts, and more: it closes a leaf whose context matches a
forbidden pattern (`checkCloserR`), and it takes reductions that are sound only on non-redundant
traces, enabled by the criteria's evidence (`ReductionEvidence R`, certified by
`ReductionEvidenceSound R`; the frontend registers `Builtin.evidence`, `Builtin.deductionEvidence`
or `Builtin.unionEvidence`).
Among these are eager splitting (`Reduction.kuImplicit`, Tamarin's `insertAction`: a logged `KU` of
a head the evidence names, or of a union, adds the earlier `KU` of its parts), the merges
(`Reduction.kuUnique`, `Reduction.kdUnique`, Tamarin's N5↑ and N5↓) and the ordering
(`Reduction.kdBeforeKu`, Tamarin's `exploitUniqueMsgOrder`). Each reads terms after the context's
definitions, so `KU(?x)` with `?x = <a, b>` splits as a pair.

**What `certify` does over non-redundant traces.** Before other moves, at no fuel cost, it merges
two slots that log one `KU` (Tamarin's `enforceNodeUniqueness`), logs a step's `KU` premises when
its node is added (Tamarin's `exploitPrem`), orders a logged `KU(t)` after a `KD(t)`, splits the logged `KU`
of a pair or a union (the `KU` of a pair, a union or a public name is never a goal), and merges
recorded `KD` conclusions of one term. It closes a leaf a forbidden pattern matches, and solves a
logged `KU(t)` whose deconstruction a pattern forbids by the rules that log it, as Tamarin does. A
reachable `K(h('c'))`, though, is solved by its sources, which keep the case that the attacker
received it, and the pattern closes that case: `certify` proves
`K(h('c')) @ i ⇒ ∃ j. KU('c') @ j` with the default sources
(`Tamalean/Test/Sources/SourcesUnderCriteria.lean`). The step tactic `refute` closes
leaves by the search's closer only. **Open in the search**, so an open leaf can show it:

- where `normNodeTerm` keeps a term as written, two loggings equal only modulo the theory are not
  merged;
- a `KD` in a state and a logged `KU` of one fresh name, variable or pair are not ordered by the
  search (the reduction accepts them);
- whether a logged `KU(t)` is solved by its logging rules is decided on the term as recorded
  (`kdForbidden`), so `KU(h($A))` goes through its sources, whose `KD` cases the pattern closes.

## 9. Trace induction, and reasoning that is not automated

Not automated: arbitrary temporal arithmetic (only cycles, §4; `omega` in Lean's context, §4.1);
general guarded universal uniqueness; joint reasoning, where one observed action supplies facts for
chasing another; obligations such as `Honest(X)@i` at a known time, beyond §4 and the origin of an
action (§6).

**Trace induction.** `certify by_induction` (also for `certify_all_traces` and `refute_enter`) is
Tamarin's induction (Tamarin's `ginduct`): a counterexample has a shortest violating prefix, on
which the lemma holds before the last position. The tactic refutes the step case of each conjunct
(`Induction.stepCases`): its seed, the restrictions, every conjunct's hypothesis, and `last L`
(Tamarin's `sLastAtom`). In the hypothesis a universal time point gets `¬(#t < L)`, an existential
one `#t < L`; a node after `L` is a contradiction (`lastClash`). For a slot `#t` of the trace,
`¬(#t < L)` makes `#t` the last position in one move with the one case `#t = L`
(`splitNotBefore`), which the search takes at no fuel before any goal (`lastEqualityMoves`), as
Tamarin's insertion of `last(#t)` equates `#t` with the last node (`insertLast`).
`Induction.holdsNonRedundant_of_stepCases` proves the lemma over non-redundant traces of criteria
that keep prefixes (`RedundancyCriteria.PrefixClosed`, as the built-in ones do, and
`RedundancyCriteria.none`, which keeps every trace). A restriction that holds on
every prefix (`NNFFormula.safeIn`: Tamarin's safety formulas and more) is a formula of the step
case; any other, a reused lemma included, also joins each hypothesis, as Tamarin conjoins it to the
counterexample.

**What `by_induction` refuses**, with the reason (`Induction.casesReady`): criteria without
`PrefixClosed`; a lemma or restriction that is not closed; a conjunct that fails the base case on
the empty trace (`holdsOnEmpty`, a sufficient check: a lemma passes if an action guards each
universal block); and a hypothesis with an existential time point no action or equality guards.

**Differences from Tamarin.** Nodes at `#t` and `L` are known to differ only by rule (Tamarin also
compares instances). The ranking follows Tamarin's treatment of the hypotheses
(`Heuristic.forInduction`, `Heuristic.induction`; `ranked_by` overrides it); the step tactics after
`refute_enter by_induction`, or on a step case's statement (`step_case k of L`), do not mark the
hypotheses.
`certify` searches step cases and conjuncts at once, at most `tamalean.threads` (default `0`: no
bound), with the same results; one search runs on one thread by default
(`tamalean.searchThreads`), where Tamarin evaluates a step's cases
in parallel. `certify_never_stuck_cases` (§6.1) covers `by_induction`.

## 10. What is proved for MinimalPSK

`Tamalean/Examples/Minimal` proves by `certify`, over the derived source tables and with no
hand-written sources or stored plans, every lemma of `minimal.spthy` that holds, against the
textbook attacker (§3), in Lean and as read from the file (`SpthyLemmas.lean`,
`Tamalean/Test/Spthy/MinimalSpthy.lean`); `executable` by a 17-step trace `certify` builds; and
`running_implies_fresh`, `register_fresh_unique`, `commit_injective_forall`, `running_before_commit`
and `nonceSecrecyWoHonestyProperty`. Its `Fresh` is the model's own action (§3.1).
`first_message_payload`, `first_payload_pair` and `reply_payload_pair` mention `KU`, which no bridge
takes (§3, §8): they are stated against the registry's attacker and proved by `certify_all_traces`.
`injective_agreement_B` does not hold. `TacticShowcase.lean` proves two of them step by step.
