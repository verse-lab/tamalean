/-
Third-party content: this file restates the four lemmas of a Tamarin model in Lean.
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

public import Tamalean.Examples.Xor.Model
public import Tamalean.Metatheory
meta import Tamalean.Examples.Xor.Model
meta import Tamalean.Metatheory
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06: the four upstream lemmas, stated

One `def … : Prop` per `lemma` of `LAK06.spthy`, in source order, each the upstream formula
as written.  `Lemmas.lean` proves the first three, and the **negation** of the fourth, which
Tamarin falsifies.

The trace lemmas are the model's statements
`model.Holds φ`: statements against the textbook
attacker, which applies every function symbol, destructors included (here the two pair
projections), and over equivalence classes modulo the model's equations (xor
and the two pair projections), in which no normalizer appears.  `executable` is an exists-trace
lemma with a message universal nested under `&`, which the property DSL cannot express.  So it
is built as a `TraceFormula` by hand and stated with `model.Sat`, the exists-trace
statement against the same attacker and modulo the same equations.

Lexical correspondence of the property DSL: `'T'` is `"T"`, and Tamarin's `<'T','R',t>` is
the right-nested pair `⟨"T", ⟨"R", t⟩⟩` (the property DSL has binary `⟨_, _⟩` only; the rule
frontend builds the same nesting from `<'T', 'R', t>`).

## Where xor matters

`tag1_out` and `acceptreader_in_matches_tag_hash` below evaluate the *generated* rules at the
key step of Tamarin's READER counterexample.  The tag is sent `r0 := "c"` and answers
`<~r1, h("c" ⊕ ~r1 ⊕ ~k)>`.  The attacker forwards `<~r0 ⊕ "c" ⊕ ~r1, h("c" ⊕ ~r1 ⊕ ~k)>` to
the reader.  The reader's pattern `h(~r0 ⊕ r1 ⊕ ~k)` at `r1 := ~r0 ⊕ "c" ⊕ ~r1` is the tag's
hash only modulo xor (`~r0 ⊕ ~r0 = zero`, `zero` a unit); `attack_needs_xor` records that the
raw syntax differs.
-/

public section

open Tamalean.Spec

namespace Tamalean.Examples.Xor.Properties

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Xor.LAK06

/-! ## The xor step of the READER attack, on the generated rules -/

abbrev Term := protocolSig.GTerm
def kT : Term := .fresh 0
def r0T : Term := .fresh 1
def r1T : Term := .fresh 2
def cT : Term := .const "c"
def xorT (a b : Term) : Term := .func Fun.xor [a, b]
def hT (a : Term) : Term := .func Fun.h [a]
def pairT (a b : Term) : Term := .func Fun.pair [a, b]
def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")
def dfltF : GFactPattern protocolSig := .Out (.const "undef")

/-- What the attacker sends the reader as `r1`: `~r0 ⊕ "c" ⊕ ~r1`. -/
def attR1 : Term := xorT r0T (xorT cT r1T)

/-- The tag's `Out` in `tag1` at `k := ~0, r1 := ~2, r0 := "c"`. -/
theorem tag1_out :
    (tag1Rule.conclusions.getD 1 dfltF).evalT registry.theory (vals [kT, r1T, cT])
      = .Out (pairT r1T (registry.theory.normTerm (hT (xorT (xorT cT r1T) kT)))) := by
  decide +kernel

/-- The reader's `In` in `acceptreader` at `k := ~0, r0 := ~1, r1 := ~1 ⊕ "c" ⊕ ~2`
carries exactly the tag's hash, modulo xor. -/
theorem acceptreader_in_matches_tag_hash :
    (acceptreaderRule.premises.getD 1 dfltF).evalT registry.theory (vals [kT, r0T, attR1])
      = .In (pairT (registry.theory.normTerm attR1)
          (registry.theory.normTerm (hT (xorT (xorT cT r1T) kT)))) := by
  decide +kernel

/-- Without the xor equations the two hashes differ. -/
theorem attack_needs_xor :
    hT (xorT (xorT r0T attR1) kT) ≠ hT (xorT (xorT cT r1T) kT) := by decide

/-! ## The four lemmas -/

/-- The formula of `lemma executable`, as a `TraceFormula` (see the module doc). -/
@[expose] def executableFormula : TraceFormula modelSig :=
  .and
    (.exT ⟨0⟩ (.action (.ProtoAction .FinTag []) ⟨0⟩))
    (.allM .msg ⟨0⟩ <| .allT ⟨1⟩ <| .allT ⟨2⟩ <|
      .imp
        (.and (.action (.ProtoAction .OnlyOnce [.metaVar ⟨0⟩]) ⟨1⟩)
              (.action (.ProtoAction .OnlyOnce [.metaVar ⟨0⟩]) ⟨2⟩))
        (.tEq ⟨1⟩ ⟨2⟩))

/-- `lemma executable: exists-trace
  " (Ex #i. FinTag()@i)
  & (All x #i1 #i2. OnlyOnce(x)@i1 & OnlyOnce(x)@i2 ==> #i1 = #i2)"`,
modulo the model's equations. -/
@[expose] def executable : Prop :=
  model.Sat executableFormula

/-- `lemma helpingSecrecy[reuse]: "All k #i. Create(k)@i ==> not(Ex #j. K(k)@j)"`. -/
@[expose] def helpingSecrecy : Prop :=
  model.Holds (tamarinFormula
    All k #i. Create(k) @ #i ==> not (Ex #j. K(k) @ #j))

/-- The formula of `lemma noninjectiveagreementTAG` over the numbered twin, on which its proof
runs (`AgreementTag.lean`). -/
abbrev noninjectiveagreementTAGFormula : TraceFormula protocolSig :=
  tamarinFormula
    All t #i.
      Commit(⟨"T", ⟨"R", t⟩⟩) @ #i
        ==> (Ex #j. Running(⟨"T", ⟨"R", t⟩⟩) @ #j)

/-- `lemma noninjectiveagreementTAG[use_induction]:
  "All t #i. Commit(<'T','R',t>) @i ==> (Ex #j. Running(<'T','R',t>) @j)"`. -/
@[expose] def noninjectiveagreementTAG : Prop :=
  model.Holds (tamarinFormula
    All t #i.
      Commit(⟨"T", ⟨"R", t⟩⟩) @ #i
        ==> (Ex #j. Running(⟨"T", ⟨"R", t⟩⟩) @ #j))

/-- `lemma noninjectiveagreementREADER[use_induction]:
  "All t #i. Commit(<'R','T',t>) @i ==> (Ex #j. Running(<'R','T',t>) @j)"`, the property as
written upstream.  Tamarin **falsifies** it; `Lemmas.noninjectiveagreementREADER_falsified`
proves its negation. -/
@[expose] def noninjectiveagreementREADER : Prop :=
  model.Holds (tamarinFormula
    All t #i.
      Commit(⟨"R", ⟨"T", t⟩⟩) @ #i
        ==> (Ex #j. Running(⟨"R", ⟨"T", t⟩⟩) @ #j))

end Tamalean.Examples.Xor.Properties
