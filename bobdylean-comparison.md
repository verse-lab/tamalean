# Differences from Bob DyLean (Wallez & Cremers)

A standing reference so the comparison does not have to be re-derived. Written 2026-08-20
after reading the paper, both repositories and the artifact in full.

**Sources.** Paper: Wallez & Cremers, *Bob DyLean*, [eprint 2026/1493](https://eprint.iacr.org/2026/1493),
15 pp., no appendices. Code: `github.com/BobDyLean/dylean` @ `958ebf1` (2026-08-10),
26,346 lines, Lean v4.33.0, no external dependencies. Artifact:
`github.com/BobDyLean/bobdylean-paper-artifact` @ `e24fe13` (2026-07-17), Lean v4.32.0,
five case studies. Line numbers below are from those commits; the two clones differ by a
line or two in places. Ours, at the time: `TamaleanCore` ≈ 17,800 lines, Lean v4.26.0 +
mathlib. Since then the project has moved to Lean v4.34.1, and `TamaleanCore` has dropped
Mathlib: it depends on nothing outside Lean but ProofWidgets (the models and theories still
use Mathlib).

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
data verified by `checkPlan` / `checkPlan_sound` (`RefutationChecker.lean:2469`), and
`certify` synthesizes them automatically.

### 1.1 Consequences that are ours alone

* **The equivalent-terms problem is ours, not theirs.** Inverting requires
  matching-determines-the-valuation (`Determinacy.eval_determines`, `Determinacy.lean:31`).
  Modulo a non-trivial theory that is *false* — see `TamaleanCore/EqTheoryObstacles.lean`,
  `eval_determines_fails`, built at the DH model's own `key = Y^x` shape. DyLean never
  meets this because it never asks which rule produced a fact. Syntactic-equality-is-`≈_E`
  therefore buys them everything and buys us the statements but not the proofs.
  *Not necessarily fatal*: the ambiguity is positional — it arises only where a pattern
  is an `exp`-tower with two variable exponents. In the DH model that is the derived key
  and nothing else; the message premise
  (`In(sign(format($0, ?2, ?1, exp($g, ?5), ?6), ?4))`) pins both `?5` and `?6`
  determinately. Inverting through the message rather than the key needs no enumeration,
  which is exactly what `dh.spthy`'s `types [sources]` lemma tells Tamarin to do, and
  what our source-refinement layer is the mechanism for.
* **The source-inversion stack is ours alone.** `DerivedSources` + `Anchoring` +
  `KeyedExtraction` + `AtomicSources` ≈ 2,690 lines, 53 theorems. DyLean has no analogue
  and needs none. But its correctness rests on `ExtractStep.isSubterm`
  (`DerivedSources.lean:310-317`), which has no theory-aware analogue when a right-hand
  side is *constructed* rather than contained.
* **Automation level.** Our headline properties are proved by one tactic; theirs by a
  hand-written invariant. Different tools, and the comparison is not "who is better" but
  "who pays where".

---

## 2. Equational theories and normalization

| | Bob DyLean | tamalean |
|---|---|---|
| Stated supported class | a user obligation — "exhibits a normalization function `N`" (Def. 1, §2.2); AC-convergence claimed, unproved | decidable `Bool` check for subterm-convergent destructor axioms (`Rewrite.lean:77-84`) |
| Mechanized `x ≈_E y ↔ N x = N y` | yes — `DY/Bytes/NormalizationMetaTheory.lean`, 193 lines | yes — `TamaleanCore/NormalizationSpec.lean`, restated over `GTerm` |
| **Instantiated for a real theory** | **no** — never applied to `dh` or anything; `E` is never written down anywhere in the code | **yes** — `dhTop_good` / `dhNorm_isNormalizingFor` (`DHNormalizeSpec.lean`) |
| Metatheory actually used | no — `DY/Bytes/Basic.lean:19-21` imports it "to check its proofs, not as a real dependency" | no — same status, and honestly so: it is a specification, not yet a dependency |
| Equality-mod-E used by the verifier | **yes** — `DecidableEq Bytes` (`DY/Bytes/Basic.lean:71`) *is* `≈_E` by construction | **no** — `DecidableEq (GTerm)` is syntactic; `dhNorm` is wired into nothing |
| Normalization enforced or assumed | **assumed.** A meta-property over smart constructors, with a live escape hatch: `Dh.SubF.pack` is a `public abbrev` (`DiffieHellman.lean:126`), and packing directly yields a term that fails their own `dh_commutes`. Theorem 2's conditions (2) and (3) are checked "by inspection" (§2.2) with no record of who inspected what. | **enforceable at one point** — a `GStep` is a rule plus a valuation and every trace term is `pattern.eval valuation`, attacker steps included, so `norm ∘ eval` would normalize everything by construction. Not yet done; but it is a definition, not a discipline. |
| DH: single-round `(g^x)^y = (g^y)^x` | yes, wired | computable, unwired |
| DH: iterated towers `g^{xyz}` | **no** — `dh (dh (dh_pk a) b) c` hits the `| none =>` fallthrough and does not normalize | **yes** — flatten the spine and sort (`DHNormalize.lean`) |
| DH: exponent product `*`, inverses, `1` | no | no |
| XOR, AC-nilpotent, blind signatures | no | no |
| Canonical order for normalization | derived from the representation, lawfulness proved (`DY/ALaCarte/Ordering.lean:97-118`) | position in `TSig.funSymbols`, injectivity proved (`funIdx_inj`). Was `funName`, which is not injective — fixed 2026-08-20 |
| E-unification / narrowing / variants | none; all symbolic bytestrings are ground (§2.2) | none; `Unify.lean` is matching + schema freshening |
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

* **We must reduce in the kernel; they need not.** Plan acceptance is a kernel `decide`
  (`RefutationTactic.lean:397-399`, evaluated via `Kernel.whnf` at `:438`), so any
  normalizer we adopt must be structurally recursive. DyLean can afford well-founded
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
  kernel check its plan, so the theorems it proves are axiom-clean. `native_decide` is left
  only in a few `example` sanity checks and in four lemmas of the legacy `TamaleanMinimal`
  library (which also still has one `sorry`, `running_implies_fresh_theorem`). The
  exception is opt-in: under `tamalean.nativeCheck` compiled code checks the plan,
  `#print axioms` shows a `native_decide` axiom, and every use logs a warning; no theorem
  of the libraries uses it.
* Both projects guard security results with `#print axioms`; both come out
  `[propext, Classical.choice, Quot.sound]` where it counts.

---

## 4. Scope and evaluation

* **Their case studies (5)**: Signed-DH, Merkle tree, Ratchet (unbounded loops), ACME
  draft 0 in secure and insecure variants, Signed-DH + KEM (post-quantum, with "broken
  primitive" threat models). All prove trace-invariant authentication and secrecy.
* **Ours**: MinimalPSK (nonce secrecy, injective agreement, several more) fully automatic;
  `dh.spthy` over Tamarin's full DH theory (`TamaleanDHExample`), its five security lemmas
  by `certify` and `exec`/`types` by hand; and the DH model translated
  (`DhTranslated.lean`) over the exponent-commutation fragment, with its six lemmas
  (`DhProperties.lean`) proved: five by `certify` (`DhCertified.lean`), `exec` by
  replaying a witness trace (`DhTrace.lean`).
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
  (`Registry.lean:179-182`) and turn each axiom into a KD deduction rule
  (`Attacker.lean:165-171`). Structurally the same move.
* **Neither does E-unification, narrowing or variants.**
* **Neither instantiates its own normalization metatheory for a shipped theory** — until
  2026-08-20, when we did (`dhTop_good`).

---

## 6. Where each is ahead

**They are ahead on**: the normal form being wired into the verifier's actual equality;
five case studies including unbounded loops and post-quantum threat models; a
Lean-4.33 module-system codebase with no dependencies.

**We are ahead on**: iterated DH towers; a `.spthy` frontend; automatic plan synthesis
with kernel-checked, axiom-clean results; a normalization metatheory that is actually
instantiated; and — should we wire it — enforcement of the normalization invariant at a
single definition rather than by discipline.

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

## 8. If we ever went modulo-E: completeness, and integration

Recorded here because both questions come back.

### 8.1 Three different completeness notions, kept apart

* **Equational completeness** — do we find all E-matchers? Tamarin variant-refines each
  rule using the finite variant property, so matching modulo E reduces to matching modulo
  AC. For exponent commutativity alone, the E-matcher set is the splittings of a sorted
  exponent list: finite and computable. Same conditions, and our theory satisfies them.
  No gap in principle.
* **Case-analysis completeness** — for a refutation prover this is a **soundness**
  obligation, not a completeness one, which is a *sharper* requirement than Tamarin's. We
  assume the property fails and derive False by case-splitting on producers; if the
  producer set misses a case we refute the cases we listed and wrongly conclude False.
  Hence `rawSources.complete`, proved from `clash_sound`. Tamarin's `sources` lemmas play
  the same role and Tamarin verifies them by induction itself. Corollary: modulo E,
  `clash` going unsound costs us **soundness** via `rawSources.complete`, not merely
  completeness.
* **Search completeness** — will the automation find the plan? We run one greedy search,
  once (`goGreedyMin`): commit to the first applicable move, branch only on the checker's
  case splits, never backtrack or restart. So does Tamarin, a semi-decision procedure:
  each of its constraint-solving steps is complete, so its goal order changes only proof
  size and termination. Where Tamarin finds a proof and we do not, one of our sources or
  closers is still incomplete on that path (the `chaseMoves` docstring records where our
  ranking departs from Tamarin's to work around this). This is the standing gap, it has
  nothing to do with equational theories, and no amount of normalization work changes it.

Separately, a completeness-of-*model* gap: `builtins: diffie-hellman` has the AC exponent
product, inverses and `1`. We would be complete for a strictly weaker theory. Reaching
Tamarin's needs AC matching — multiset reasoning, NP-hard in general — which is a step up,
not an increment.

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
  ground discharges for nothing. Pattern-vs-ground matching modulo E is the part neither
  project has.
* The hook, if the conversation ever goes that way: the paper lists "more automated proof
  methodologies, such as ones inspired from Tamarin's dependency graphs or ProVerif's Horn
  clauses" as future work. Backward search is on their roadmap.
* Practical blocker for *depending* on their code in either direction: Lean v4.33.0 with
  the module system and `grind` versus our v4.26.0 with mathlib, when this was written.
  Since then we are on v4.34.1 and `TamaleanCore` needs no Mathlib, which narrows the gap
  to the module system and the Mathlib our models still import. Restating beats depending
  — `NormalizationSpec.lean` is their metatheory over our terms, and that worked.

Best guess at the natural collaboration: share the equational layer and the case-study
models, each project keeping its own proof engine. The pattern layer plus constraint store
is the piece worth designing jointly, because neither codebase has it and it is the hard
part.

## 9. Maintenance

Update this file when: a claim here is contradicted by a new version of the paper or
repos; we wire a normalizer into checker equality (§2 rows change); or we prove any DH
case-study lemma (§4 changes). Related: `LIMITATIONS.md`,
`TamaleanCore/NormalizationSpec.lean`, `TamaleanCore/DHNormalizeSpec.lean`,
`TamaleanCore/EqTheoryObstacles.lean`, `TamaleanMinimalExample/DhProperties.lean`.
