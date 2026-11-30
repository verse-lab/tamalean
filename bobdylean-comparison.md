# Differences from Bob DyLean (Wallez & Cremers)

A standing reference so the comparison does not have to be re-derived. Written 2026-08-20
after reading the paper, both repositories and the artifact in full.

**Sources.** Paper: Wallez & Cremers, *Bob DyLean*, [eprint 2026/1493](https://eprint.iacr.org/2026/1493),
15 pp., no appendices. Code: `github.com/BobDyLean/dylean` @ `958ebf1` (2026-08-10),
26,346 lines, Lean v4.33.0, no external dependencies. Artifact:
`github.com/BobDyLean/bobdylean-paper-artifact` @ `e24fe13` (2026-07-17), Lean v4.32.0,
five case studies. Their line numbers below are from those commits; the two clones differ
by a line or two in places; our file:line references are to this repository as of
2026-09-29. Ours, at the time: `Tamalean.Core` ≈ 17,800 lines, Lean v4.26.0 + mathlib.
Since then the project has moved to Lean v4.37.0-rc1, and the core (now ≈ 55,900 lines) has been
split into two libraries: `Tamalean.Engine`, everything the plan search, the checker and the
tactics run, depends on nothing outside Lean but ProofWidgets, and the proof library
`Tamalean.Core`, like the models and theories, uses Mathlib.

The full narrative version, with the reasoning, is the gap-analysis report; this file is
the durable checklist.

---

## 0. Claims in circulation that the sources do not support

Worth keeping at the top, because they keep coming back.

| Claim | Verdict |
|---|---|
| DyLean supports blind signatures | **No.** `blind`, `unblind`, `xor`, `homomorph` appear zero times in the paper text or anywhere in either repository. |
| DyLean targets *term-convergent* theories | **Never claimed.** The phrase occurs once in the paper — inside the title of bibliography entry [22]. |
| DyLean goes beyond subterm convergence | **In principle only.** §5 claims any *AC-convergent* theory admits a normalization function and says "a formal proof of this statement remains future work". Their mechanized `EquationalEq` has no AC anywhere. |

What they actually ship is one constructor-level equation — DH commutativity, implemented
as a two-argument sort — plus nine destructor-style equations whose right-hand side is a
subterm, a permutation, or a `Bool`/`Option` constant.

---

## 1. Proof architecture — the difference everything else follows from

**They reason forward; we reason backward.**

DyLean proves Hoare triples over monadic protocol code, with a human-supplied trace
invariant and security labels, discharged by a custom VC-generating `step` tactic
(`DY/Meta/Step/Init.lean`, 786 lines) plus `grind`. Across `Examples/`: 740 `grind`,
206 `step`, 3 `decide`, no `aesop`. Per-protocol `Proof.lean` files run 391–1,168 lines,
at a reported 1–3 person-days each.

We run a backward refutation search: given an observed action, ask *which rule produced
it, with what parameters*, and chase premises to a contradiction. Plans are untrusted
data verified by `checkLeafPlan` / `checkLeafPlan_sound` (`LeafPlanCheckerSound.lean:67`), and
`certify` synthesizes them automatically.

### 1.1 Consequences that are ours alone

* **The equivalent-terms problem is ours, not theirs.** Inverting requires
  matching-determines-the-valuation (`Determinacy.eval_determines`, `Determinacy.lean:31`).
  Modulo a non-trivial theory that is *false* — see `Tamalean/Test/Theories/DHObstacles.lean`,
  `eval_determines_fails`, built at the DH model's own `key = Y^x` shape. DyLean never
  meets this because it never asks which rule produced a fact. Syntactic-equality-is-`≈_E`
  therefore buys them everything; it bought us the statements but not, at first, the proofs.
  *Not fatal*: the ambiguity is positional — it arises only where a pattern
  is an `exp`-tower with two variable exponents. In the DH model that is the derived key
  and nothing else; the message premise
  (`In(sign(format($0, ?2, ?1, exp($g, ?5), ?6), ?4))`) pins both `?5` and `?6`
  determinately. Inverting through the message rather than the key needs no enumeration,
  which is exactly what `dh.spthy`'s `types [sources]` lemma tells Tamarin to do, and
  what our source-refinement layer is the mechanism for. The checker never relies on
  determinacy modulo a theory: it unifies a rule's pattern with its goal only as far as
  every carrier allows (a parameter is bound to the part it faces; an equation of two
  applications is decomposed only where the carrier normalizes argument-wise), and keeps
  the other equations (`Tamalean/Test/Theories/DHObstacles.lean`, "How the checker handles
  this"). The model's source table refined by `types` (`Tamalean/Examples/DH/PossibilityLaw.lean`,
  `DH.baseRegistry_refinedTable`) plays the role it plays for Tamarin, and all seven `dh.spthy`
  lemmas are proved.
* **The source-inversion stack is ours alone.** `DerivedSources` + `Anchoring` +
  `KeyedExtraction` + `AtomicSources` ≈ 4,600 lines, 155 theorems (2,690 and 53 when this
  was written). DyLean has no analogue and needs none. But its correctness rests on
  `ExtractStep.isSubterm` (`DerivedSourcesSound.lean:487-491`), which has no theory-aware
  analogue when a right-hand side is *constructed* rather than contained. So anchoring,
  keyed extraction and the derived sources are stated for registries without
  theory-deconstruction rules (`GRuleRegistry.Standard`, `DerivedSources.lean:148-149`);
  `AtomicSources` also holds over an equational builtin's rules (`StandardWith`). Models
  over a builtin get their other sources from table entries for their criteria and from
  analyses checked over every rule (`ExposureCover.lean`, which builds on `AtomicSources`;
  `InvariantCover.lean`). A model over multiset union gets the first from the frontend: its
  attacker takes a union apart (Tamarin's `d_union`, `AttackerRules.kdUnionRule`), and the
  exposure analysis follows that rule by the converse of the carrier's exposure law at a
  union (`Exposure.UnionExposure`). Its attacker rules are Tamarin's, and its redundancy
  criteria state Tamarin's reading of the `KU` of a union (the elements of a known union
  are known before it, `RedundancyUnion.lean`), which the plan search applies. What it
  lacks is the other sources: none follows a deconstruction under a key, and none covers
  the `KU` of an application other than a pair or a union (`LIMITATIONS.md` §3).
* **Automation level.** Our headline properties are proved by one tactic; theirs by a
  hand-written invariant. Different tools, and the comparison is not "who is better" but
  "who pays where".

---

## 2. Equational theories and normalization

| | Bob DyLean | tamalean |
|---|---|---|
| Stated supported class | a user obligation — "exhibits a normalization function `N`" (Def. 1, §2.2); AC-convergence claimed, unproved | a normalizer certified per theory (`NormalizerCert`, `NormalizationSpec.lean`): the frontend's builtins `diffie-hellman`, `xor` and `multiset` are certified in `Tamalean.Theories`; a model's own equations must be subterm-convergent destructor axioms, a decidable `Bool` check (`GRewriteRule.valid`, `Rewrite.lean:89-96`), or have a ground right-hand side, in the same layer (`DestructorLayer.lean`) |
| Mechanized `x ≈_E y ↔ N x = N y` | yes — `DY/Bytes/NormalizationMetaTheory.lean`, 193 lines | yes — `Tamalean/Engine/Theory/NormalizationSpec.lean` (with its theorems in `Tamalean/Core/Theory/NormalizationSpecSound.lean`), restated over `GTerm` |
| **Instantiated for a real theory** | **no** — never applied to `dh` or anything; `E` is never written down anywhere in the code | **yes** — for every builtin: `top_cert` for Tamarin's full DH theory (`Tamalean/Theories/DHGroup/NormalizeSpec.lean`), `xorTop_cert` (`Xor/NormalizeSpec.lean`), the AC engine's `acTop_cert` for multisets |
| Metatheory actually used | no — `DY/Bytes/Basic.lean:19-21` imports it "to check its proofs, not as a real dependency" | **yes** — a registry's `ModuloTheory` instance carries `IsNormalizingFor` for its normalizer, and `holds_iff` spends it to reduce a `tamarinProperty`, stated over `E`-classes, to the checker's reading (`ModuloTheory.lean`, `ModuloTheorySound.lean`) |
| Equality-mod-E used by the verifier | **yes** — `DecidableEq Bytes` (`DY/Bytes/Basic.lean:71`) *is* `≈_E` by construction | **yes** — every trace term is a normal form, and the checker compares normal forms (`GTheory.TermEq`, the theory's clash test, the closers of `checkCloserT`); `DecidableEq (GTerm)` stays syntactic, over normal forms |
| Normalization enforced or assumed | **assumed.** A meta-property over smart constructors, with a live escape hatch: `Dh.SubF.pack` is a `public abbrev` (`DiffieHellman.lean:126`), and packing directly yields a term that fails their own `dh_commutes`. Theorem 2's conditions (2) and (3) are checked "by inspection" (§2.2) with no record of who inspected what. | **enforced at one point** — a `GStep` is a rule plus a valuation, and its premises, label and conclusion are `pattern.evalT theory valuation`, the normalized instance, attacker steps included (`Semantics.lean:118-125`). It is a definition, not a discipline. |
| DH: single-round `(g^x)^y = (g^y)^x` | yes, wired | yes, wired (`builtins: diffie-hellman`, `Tamalean/Theories/DHGroup`) |
| DH: iterated towers `g^{xyz}` | **no** — `dh (dh (dh_pk a) b) c` hits the `| none =>` fallthrough and does not normalize | **yes** — a tower's exponents become one product, sorted modulo AC (`Tamalean/Theories/DHGroup/Normalize.lean`; `Tamalean/Test/Semantics/DHNormalization.lean`) |
| DH: exponent product `*`, inverses, `1` | no | **yes** — `builtins: diffie-hellman` is Tamarin's full theory (`Tamalean/Theories/DHGroup`) |
| XOR, AC-nilpotent, blind signatures | no | xor (AC with unit and nilpotence) and multiset union yes (`Tamalean/Theories/Xor`, `Tamalean/Theories/Multiset`); blind signatures no |
| Canonical order for normalization | derived from the representation, lawfulness proved (`DY/ALaCarte/Ordering.lean:97-118`) | position in `TSig.funSymbols`, injectivity proved (`funIdx_inj`, `TermOrderSound.lean`). Was `funName`, which is not injective — fixed 2026-08-20 |
| E-unification / narrowing / variants | none; all symbolic bytestrings are ground (§2.2) | none in general: a new node is unified with its goal as far as every carrier allows (`NodeBinding.lean`), and an equation at `exp` is split on the carrier's variants (`Irreducible.lean`) |
| Terms | ground only | patterns with metavariables — which is *why* normalization does not lift for free |

### 2.1 Their theory inventory, in full

Ten equations. `verify_sign` and the ACME DEO `verify` case return `true`; `split_concat`
and its converse, the two `Literal` round-trips, `dhPkInvert`, `kemDecap_kemEncap` and
`kemPkInvert` have subterm right-hand sides; `dh_commutes` is a permutation.
`Hash`, `KdfExtract` and `KdfExpand` carry **no equations at all** — free constructors.

The paper's headline extensibility demo (§4.4, ACME with/without Destructive Exclusive
Ownership) is one extra `Bool`-valued case on `verify` — not a rewrite rule with a new
right-hand side.

---

## 3. Trust, kernel and axioms

* **We must reduce in the kernel; they need not.** Plan acceptance is kernel evaluation of a
  checker: of `checkLeafPlan … = some leaves` for every plan, with an explicit leaf for every
  case — of the search, in `certify`, `certify_leaf`, `certify_all_traces` (over every trace),
  `rclose`, `refute`, `close_suffix`, bare `chase` when it closes the leaf, and written by hand,
  in `check`, `check_open` and `check_open_partial` (`Eq.refl`, in `leafPlanProof`,
  `RefutationInteractive.lean:622-700`) — whose leaves hinted to Lean's context are then closed
  by `omega` and `grind`, one auxiliary theorem each, which the kernel checks too. A single step
  (`rstep`, `chase`, `origin`, `collide`) proves its `checkReductionR` equation by
  `mkDecideProof` after `Kernel.whnf` (`applyReductionCore`, `:272-304`; `kernelWhnf` at
  `RefutationTactic.lean:157`), and keeps every case. So any
  normalizer we adopt must be
  structurally recursive. DyLean can afford well-founded
  recursion (`ALaCarte/Basic.lean:542`) because it never kernel-decides a security theorem.
  (The opt-in development mode `tamalean.nativeCheck` lets compiled code check a plan
  instead, for iterating on a slow proof; a proof that stays must pass the kernel.)
* **`sorry`**: they have 27, all in metaprogramming test/benchmark files
  (`DY/Meta/LetUtils.lean`, `Step/Test.lean`, `Step/Benchmark.lean`), reachable from the
  default target; **zero in `Examples/`**. Their security theorems are clean.
* **`native_decide`**: they confine it to 10 sanity-check and attack-witness sites, each
  with a guarded `#print axioms` recording the extra axiom. Note this puts the §4.4 DEO
  attack — the central extensibility demonstration — on the compiler rather than the kernel.
  On our side no tactic relies on the compiler: every one, `certify` included, has the
  kernel check its plan, so the theorems it proves are axiom-clean. So are the attacks:
  `witness` has the kernel replay the attack trace and evaluate the lemma on it
  (`Tamalean/Examples/Xor/Traces.lean`), and `certify`
  reports an attack it built from its failed search only after the kernel has done the same
  (`Tamalean/Test/Search/AttackExtraction.lean`, and modulo xor
  `Tamalean/Test/Attacker/XorGap.lean`). `native_decide` is left
  only in a few `example` sanity checks, and no library has a `sorry`. The exception is
  opt-in: under `tamalean.nativeCheck` compiled code checks the plan, `#print axioms` shows
  a `native_decide` axiom, and every use logs a warning; no theorem of the libraries uses
  it.
* Both projects guard security results with `#print axioms`; both come out
  `[propext, Classical.choice, Quot.sound]` where it counts.

---

## 4. Scope and evaluation

* **Their case studies (5)**: Signed-DH, Merkle tree, Ratchet (unbounded loops), ACME
  draft 0 in secure and insecure variants, Signed-DH + KEM (post-quantum, with "broken
  primitive" threat models). All prove trace-invariant authentication and secrecy.
* **Ours**: MinimalPSK (nonce secrecy, injective agreement, several more) fully automatic;
  `dh.spthy` over Tamarin's full DH theory (`Tamalean.Examples.DH`), its five security lemmas
  and `exec` by `certify` (`exec` by a trace it builds) and `types` by hand; and LAK06,
  Tamarin's xor case study, over Tamarin's xor theory (`Tamalean.Examples.Xor`), its four lemmas
  settled as Tamarin settles them: `helpingSecrecy` by `certify`, `noninjectiveagreementTAG`
  by an invariant proof, `executable` by a witness trace, and `noninjectiveagreementREADER`
  falsified by the attack trace Tamarin finds.
* **Unbounded loops**: they do it (Ratchet). We have not.
* **Benchmarks**: none in their artifact — no script, no timing table. The numbers live
  only in the paper's Table 1 (LoC / build time / person-time on a ThinkPad X1 Carbon
  Gen 13), whose caption admits "a high ratio of boilerplate code".
* **No comparison against Tamarin, ProVerif, Squirrel or DY\*** appears anywhere in their
  artifact; Table 1's only cross-tool content is a binary ✔/✘ "DY* supports this feature".
* **Frontend**: we read `.spthy` files as written, lemmas included
  (`tamarin_theory_file`), or state them near-verbatim in the `tamarin_theory` command; they
  hand-write specifications in a monadic Lean DSL. No equivalent on their side. The models
  mean what the files mean in Tamarin, with two documented differences about fresh names:
  our `fr` rule logs a built-in action, and the uniqueness of fresh names is stated on it
  (`LIMITATIONS.md` §3.1). The two readings of uniqueness coincide on every registry that
  passes the check `frFromFreshB` (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`), and
  every registry the frontend builds passes it (`GRuleRegistry.frFromFresh_of_default`), so no
  lemma of a case study changes meaning.

---

## 5. Not differences — shared design, reached independently

Worth recording so it does not get re-litigated.

* **Neither has stuck terms.** Destructors are kept out of the term algebra in both.
  DyLean makes `verify : … → Bool` and `split : … → Option (Bytes × Bytes)` metalanguage
  functions and exposes destruction as an attacker-knowledge closure rule
  (`Concat.lean:133-138`); we ban destructor symbols from all patterns
  (`GProtocolRule.constructorOnly`, `Rule.lean:180-183`, required by `valid`) and turn
  each axiom into Tamarin's KD deduction rules (`kdApplyRules`, `Attacker.lean:647-649`).
  Structurally the same move.
* **Neither does E-unification, narrowing or variants.**
* **Neither instantiates its own normalization metatheory for a shipped theory** — until
  2026-08-20, when we did (`dhTop_good`, for an earlier DH normalizer; today every builtin's,
  e.g. `DHGroup.top_cert`).

---

## 6. Where each is ahead

**They are ahead on**: five case studies including unbounded loops and post-quantum
threat models; a Lean-4.33 module-system codebase with no dependencies. (They used to be
ahead on the normal form being wired into the verifier's actual equality; ours is now
too, §2.)

**We are ahead on**: iterated DH towers, and Tamarin's full DH and xor theories; a
`.spthy` frontend; automatic plan synthesis with kernel-checked, axiom-clean results; a
normalization metatheory that is instantiated for every builtin and that the statements
rest on (`ModuloTheory`); and enforcement of the normalization invariant at a single
definition rather than by discipline.

---

## 7. Questions worth putting to them

1. §5 says any AC-convergent theory admits a normalization function, but `EquationalEq`
   is a syntactic closure with no AC. Is the intended proof to quotient by AC, or to
   require each `f̄` to internalise AC by flatten-and-sort? Do Theorems 1 and 2 hold as
   stated in an AC-aware setting?
2. Is there a plan to instantiate `NormConstructorGood` for `dh` — to declare
   `E = {dh(dh_pk x, y) = dh(dh_pk y, x)}` and discharge the three conditions?
3. `dh` only normalizes when its `pk` argument is literally a `dh_pk`, so
   `dh (dh (dh_pk a) b) c` does not normalize. Out of scope by design, or is there a plan
   for exponent products / AC in the exponent?
4. What prevents a protocol author from calling `Dh.SubF.pack` instead of `dh`? Is there
   any mechanized guard, or is the meta-property discipline?
5. Does the normalizing-constructor recipe extend to equations whose right-hand side is
   *not* a subterm of the left (blind signatures being the standard example), given that
   `myN` hands `normMk` only already-normalized arguments? This is the question that would
   settle the claim in §0.

---

## 8. Going modulo-E: completeness, and integration

Recorded here because both questions come back.

### 8.1 Three different completeness notions, kept apart

* **Equational completeness** — do we find all E-matchers? Tamarin variant-refines each
  rule using the finite variant property, so matching modulo E reduces to matching modulo
  AC. For exponent commutativity alone, the E-matcher set is the splittings of a sorted
  exponent list: finite and computable. Same conditions, and our theory satisfies them.
  No gap in principle. In practice the checker computes no E-matchers: where the
  unification of a rule's pattern with its goal would need one, at a symbol of the theory,
  its reductions keep the equation, which the closers decide modulo the theory (§1.1).
* **Case-analysis completeness** — for a refutation prover this is a **soundness**
  obligation, not a completeness one, which is a *sharper* requirement than Tamarin's. We
  assume the property fails and derive False by case-splitting on producers; if the
  producer set misses a case we refute the cases we listed and wrongly conclude False.
  Hence `(rawSources_sound F).complete`, proved from the soundness of the theory's clash test
  (`GTheory.clashFact_sound`). Tamarin's `sources` lemmas play the same role and Tamarin
  verifies them by induction itself. Corollary: modulo E, `clash` going unsound costs us
  **soundness** via `rawSources_sound`, not merely completeness — which is why each
  theory's clash test carries its own soundness proof (`GTheory.clashTerm_sound`), gated by
  what the normalizer preserves (`ClashGated.lean`).
* **Search completeness** — will the automation find the plan? We run one greedy search,
  once (`goGreedyMin`): commit to the first applicable move, branch only on the checker's
  case splits, never backtrack or restart. So does Tamarin, a semi-decision procedure:
  each of its constraint-solving steps is complete, so its goal order changes only proof
  size and termination. Where Tamarin finds a proof and we do not, one of our sources or
  closers is still incomplete on that path (the `chaseMoves` docstring records where our
  ranking departs from Tamarin's to work around this). This is the standing gap, it has
  nothing to do with equational theories, and no amount of normalization work changes it.

Separately, the completeness-of-*model* gap this section used to record is closed:
`builtins: diffie-hellman` now selects Tamarin's full theory, AC exponent product, inverses
and `1` included (`Tamalean/Theories/DHGroup`), decided by an AC normalizer rather than by
AC matching, and all of `dh.spthy`'s lemmas are proved over it (`Tamalean.Examples.DH`).

### 8.2 Could our approach be ported into DyLean?

In principle yes, in practice a large addition, and probably not the best trade.

* Their symbolic bytestrings are **ground** (§2.2). Backward search needs patterns with
  unknowns, so a metavariable layer their design deliberately does not have would have to
  come first.
* Their protocols are monadic *code*, not rule data; inversion needs the protocol as an
  invertible relation on states. Their `step` tactic already walks the code pulling Hoare
  triples, so there is a bridge, but extracting rules from code is real work.
* What would be free on their side: ground-to-ground equality already *is* `≈_E`
  (`DecidableEq Bytes`), so in a delayed-constraint scheme every constraint that becomes
  ground discharges for nothing. Pattern-vs-ground matching modulo E in the verifier is
  the part neither project has (our untrusted search matches lemma guards modulo AC,
  `MatchModulo.lean`, and the checker re-checks every instance it proposes).
* The hook, if the conversation ever goes that way: the paper lists "more automated proof
  methodologies, such as ones inspired from Tamarin's dependency graphs or ProVerif's Horn
  clauses" as future work. Backward search is on their roadmap.
* Practical blocker for *depending* on their code in either direction: Lean v4.33.0 with
  the module system and `grind` versus our v4.26.0 with mathlib, when this was written.
  Since then we are on v4.37.0-rc1, the code that runs (`Tamalean.Engine`) needs no Mathlib, and
  every file is a module, which narrows the gap to the Mathlib our proofs and models import.
  Restating beats depending
  — `NormalizationSpec.lean` and `NormalizationSpecSound.lean` are their metatheory over our
  terms, and that worked.

Best guess at the natural collaboration: share the equational layer and the case-study
models, each project keeping its own proof engine. The pattern layer plus constraint store
is the piece worth designing jointly, because neither codebase has it and it is the hard
part.

## 9. Maintenance

Update this file when: a claim here is contradicted by a new version of the paper or
repos; the equational layer changes (§2 rows); or a case study is added or proved further
(§4). Both of the events this section used to list — a normalizer wired into checker
equality, and a DH case-study lemma proved — have happened. Related: `LIMITATIONS.md`,
`Tamalean/Engine/Theory/NormalizationSpec.lean`, `Tamalean/Core/Theory/NormalizationSpecSound.lean`,
`Tamalean/Engine/Normalized/ModuloTheory.lean`, `Tamalean/Core/Normalized/ModuloTheorySound.lean`,
`Tamalean/Theories/DHGroup/NormalizeSpec.lean`, `Tamalean/Test/Theories/DHObstacles.lean`,
`Tamalean/Examples/DH/Lemmas.lean`, `Tamalean/Examples/Xor/Lemmas.lean`,
`Tamalean/Examples/DH/Properties.lean`.
