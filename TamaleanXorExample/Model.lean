import TamaleanCore.Frontend.TamarinFrontend
import TamaleanTheories.Xor

/-!
# LAK06: the model

A frontend translation of `LAK06.spthy` from the Tamarin distribution
(`tamarin-prover/examples/csf18-xor/LAK06.spthy`, byte-identical in `examples/jcs19-xor/`):
the RFID protocol LAK06 as modelled by van Deursen and Radomirovic, restricted to one
reader/tag pair and one reader run.

    R -> T: r0
    T -> R: r1, h(r0 XOR r1 XOR k)
    R -> R: h(h(r0 XOR r1 XOR k) XOR k XOR r0)

Tamarin 1.10.0 on the upstream file: `executable` verified (9 steps), `helpingSecrecy`
verified (2 steps), `noninjectiveagreementTAG` verified (2082 steps),
`noninjectiveagreementREADER` **falsified** (13-step counterexample).  The verdicts are the
same with the `[reuse]`/`[use_induction]` annotations deleted.  The four lemmas are stated in
`Properties.lean` and proved in `Lemmas.lean`.

## The equational theory

`builtins: xor` selects Tamarin's xor theory, `TamaleanTheories.Xor`: `⊕` associative and
commutative, with unit `zero` and nilpotence `x ⊕ x = zero`.  The model's two pair
projections are layered on top as destructor equations (`RTheory.withDestructors`), so the
statements in `Properties.lean` are modulo exactly xor plus `fst`/`snd`.  The registry's
attacker is `defaultAttackerRules protocolSig axioms builtinSymbols`, so besides the
Dolev–Yao rules it has the KD-side theory-deconstruction rules for `xor` (Tamarin's `d_xor`,
`AttackerRules.kdTheoryRule`); `registry_rules` pins this down.

## Every deviation from `LAK06.spthy`

All are lexical or forced by the frontend.  None changes a rule, an equation or a lemma.

* `theory LAK06 begin … end` is `tamarin_theory LAK06 … end`.
* `builtins: xor, hashing` is `builtins: xor` plus `functions: h/1`, which declares exactly
  what `hashing` does (Tamarin's `hashing` is one free unary symbol `h`).  The frontend now
  accepts `hashing` itself; the model keeps the form it was written in.
* Tamarin's pairing is built in: `pair/2` with `fst(<x, y>) = x`, `snd(<x, y>) = y`, and so it
  is in the frontend.  Here it is also declared explicitly (`functions: pair/2, fst/1, snd/1`
  and the two `equations:`), which both tools accept as a restatement.
  `<a, b, c>` is the right-nested pair `<a, <b, c>>` in both tools.
* `XOR` is `⊕`.  The frontend does not support the `XOR` spelling, which would have to be a
  global Lean token.  Both are infix xor; a chain `a ⊕ b ⊕ c` parses left-nested, which is
  immaterial modulo associativity and commutativity.
* The leading-comma layout of the two multi-action rules
  (`--[ Commit(…)\n  , Running(…) ]->`) is written with trailing commas.  Same action list.
* The nested tuple closer `>>` is `> >`, since `>>` lexes as one Lean token.
* Comments: `//` lines are dropped, and the `/* … */` message sketch is a `/- … -/` comment.
* The four `lemma`s are stated in `Properties.lean`, not inside the block.  Their annotations
  `[reuse]` and `[use_induction]` are Tamarin proof-search hints with no counterpart here.
  The upstream file has no `restriction`s, so the rule set is transliterated one to one.
-/

namespace TamaleanXorExample

open TamaleanCore.Frontend

tamarin_theory LAK06

builtins: xor

/- Tamarin's `hashing` builtin, and its implicit pairing with projections. -/
functions: h/1, pair/2, fst/1, snd/1

equations:
  fst(<x, y>) = x,
  snd(<x, y>) = y

/-
  R -> T: r0
  T -> R: r1, h(r0 XOR r1 XOR k)
  R -> R: h(h(r0 XOR r1 XOR k) XOR k XOR r0)
-/

rule setup:
  [ Fr(~k) ]
  --[ OnlyOnce('setup'), Create(~k) ]->
  [ !Reader(~k), !Tag(~k) ]

rule initiatereader:
  [ !Reader(~k), Fr(~r0) ]
  --[ OnlyOnce('initiareader') ]->
  [ ReaderState1(~k, ~r0), Out(~r0) ]

rule tag1:
  [ !Tag(~k), Fr(~r1), In(r0) ]
  --[ Running(<'R', 'T', <~k, r0, ~r1> >) ]->
  [ TagState1(~k, ~r1, r0), Out(<~r1, h(r0 ⊕ ~r1 ⊕ ~k)>) ]

rule acceptreader:
  [ ReaderState1(~k, ~r0), In(<r1, h(~r0 ⊕ r1 ⊕ ~k)>) ]
  --[ Commit(<'R', 'T', <~k, ~r0, r1> >),
     Running(<'T', 'R', <~k, ~r0, r1> >) ]->
  [ Out(h(h(~r0 ⊕ r1 ⊕ ~k) ⊕ ~k ⊕ ~r0)) ]

rule accepttag:
  [ TagState1(~k, ~r1, r0), In(h(h(r0 ⊕ ~r1 ⊕ ~k) ⊕ ~k ⊕ r0)) ]
  --[ Commit(<'T', 'R', <~k, r0, ~r1> >), FinTag() ]->
  [ ]

end

namespace LAK06

open TamaleanCore

/-! ## Pinning the generated model down -/

/-- The protocol rules, in source order. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [setup, initiatereader, tag1, acceptreader, accepttag]

/-- The builtin's symbols, at which the attacker has theory-deconstruction rules. -/
theorem builtinSymbols_eq : builtinSymbols = [Fun.xor, Fun.zero] := rfl

/-- The registry is the default attacker, with the KD-side rules for the xor symbols,
followed by the five protocol rules. -/
theorem registry_rules :
    registry.rules = defaultAttackerRules protocolSig axioms builtinSymbols ++ protocolRules :=
  rfl

/-- The KD-side theory rules are Tamarin's two `d_xor` rules, one per argument position
(`zero` is 0-ary and has none). -/
example : (AttackerRules.kdTheoryRules protocolSig builtinSymbols).map (·.rule.name)
    = ["d_xor_0", "d_xor_1"] := by decide

/-- The carrier: the xor rewrite theory with the two projections layered on top. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl
/- No equation mentions a fresh name: the open-equality closer's gate is on. -/
example : registry.theory.openSubst = true := by decide

example : rtheory.equations
    = (TamaleanTheories.Xor.xorTheory Fun.xor Fun.zero).equations
        ++ destructors.equations := rfl

/-- The statements' equations: xor (AC, unit, nilpotence) and the two projections. -/
example : ModuloTheory.equations registry = rtheory.equations := rfl

example : axioms = [fstAxiom, sndAxiom] := rfl

/-- The metavariable order the frontend assigned (first occurrence: premises, actions,
conclusions): `tag1` is `k ?0, r1 ?1, r0 ?2`; `acceptreader` is `k ?0, r0 ?1, r1 ?2`;
`accepttag` is `k ?0, r1 ?1, r0 ?2`. -/
example : tag1Rule.params.length = 3 ∧ acceptreaderRule.params.length = 3 ∧
    accepttagRule.params.length = 3 := ⟨rfl, rfl, rfl⟩

end LAK06

end TamaleanXorExample
