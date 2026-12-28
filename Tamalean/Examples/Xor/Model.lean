/-
Third-party content: this file restates the signature and the rules of a Tamarin model in the
syntax of `tamarin_theory` (the module documentation lists every deviation).
Origin: examples/csf18-xor/LAK06.spthy of the Tamarin prover,
https://github.com/tamarin-prover/tamarin-prover, as of commit
8b2799afe26dfa7513ea4c75dffef96a61db5ab8.
Copyright, as the Tamarin prover states it: (C) David Basin, Cas Cremers, Jannik Dreier,
Simon Meier, Ralf Sasse, Benedikt Schmidt, 2010-2023.
Licence: GNU General Public License, version 3, the licence of the Tamarin prover. It covers
the whole file, Tamalean's own definitions and theorems in it included.
Changed for Tamalean (2026-09-25): translated into Lean.
SPDX-License-Identifier: GPL-3.0
-/
module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Xor
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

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

`builtins: xor` selects Tamarin's xor theory, `Tamalean.Metatheory.Theories.Xor`: `⊕` associative and
commutative, with unit `zero` and nilpotence `x ⊕ x = zero`.  The model's two pair
projections are layered on top as destructor equations (`RTheory.withDestructors`), so the
statements in `Properties.lean` are modulo exactly xor plus `fst`/`snd`.  The registry's
attacker is the split attacker, so besides the Dolev–Yao rules it has the KD-side
theory-deconstruction rules for `xor` (Tamarin's `d_xor`, `AttackerRules.kdTheoryRule`);
`registry_rules` pins this down.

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

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Xor

open Tamalean.Engine.Frontend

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

open Tamalean.Metatheory Tamalean.Engine

/-! ## Pinning the generated model down -/

/-- The protocol rules, in source order. -/
def protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [setup, initiatereader, tag1, acceptreader, accepttag]

/-- The builtin's symbols, at which the attacker has theory-deconstruction rules. -/
theorem builtinSymbols_eq : builtinSymbols = [Fun.xor, Fun.zero] := rfl

/-- The split attacker gives the xor symbols the theory deconstructions, and no symbol the union
deconstruction. -/
example : SplitAttacker.theorySymbols (.embed theories FA) = builtinSymbols ∧
    SplitAttacker.unionSymbols (.embed theories FA) = [] := by decide +kernel

/-- The registry is the split attacker, followed by the five protocol rules. -/
theorem registry_rules :
    registry.rules = SplitAttacker.attackerRules (.embed theories FA) ++ protocolRules :=
  rfl

end LAK06

end Tamalean.Examples.Xor
