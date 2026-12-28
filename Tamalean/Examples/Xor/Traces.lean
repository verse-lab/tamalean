module

public import Tamalean.Examples.Xor.Properties
meta import Tamalean.Examples.Xor.Properties
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06: the two lemmas settled by a concrete trace

Both are witnesses checked by `witness`: the kernel replays the steps, checks that their fresh
names are unique, and evaluates the formula on the labels.  The attacker of the registry includes
the KD-side xor rules (`LAK06.registry_rules`); the two traces use none of them.

* `noninjectiveagreementREADER_falsified : ¬ Properties.noninjectiveagreementREADER`:
  Tamarin's falsification, as a 20-step trace.  The tag is sent `r0 := "c"` and
  answers `<~r1, h("c" ⊕ ~r1 ⊕ ~k)>`.  The attacker computes `~r0 ⊕ "c" ⊕ ~r1` from the
  reader's challenge and the tag's nonce, and forwards
  `<~r0 ⊕ "c" ⊕ ~r1, h("c" ⊕ ~r1 ⊕ ~k)>` to the reader.  The reader's `In` matches the tag's
  hash **only modulo xor** (`Properties.acceptreader_in_matches_tag_hash`), so it commits to
  `<~k, ~r0, ~r0 ⊕ "c" ⊕ ~r1>`, while the only `Running('R','T',·)` in the trace is the tag's,
  on `<~k, "c", ~r1>`.
* `executable_holds : Properties.executable`: the upstream exists-trace lemma, by a 17-step
  honest run.  It includes the `OnlyOnce` uniqueness conjunct, over all messages and
  timepoints, which the evaluator decides over the values `OnlyOnce` is logged with.

The statements are the modulo-`E` ones, against the textbook attacker, which applies the pair
projections too: `witness` checks the trace against the registry's attacker
(`ModuloTheory.not_holds_of_witness`, `ModuloTheory.sat_of_witness`), and the bridge one way takes
it to the textbook attacker (`TextbookAttacker.not_holds_of_not_moduloHolds`,
`TextbookAttacker.sat_of_moduloSat`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Examples.Xor.Traces

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Xor.LAK06

/-! ## Common vocabulary -/

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry.theory.normTerm

private def kT : Term := .fresh 0
private def r0T : Term := .fresh 1
private def r1T : Term := .fresh 2
private def cT : Term := .const "c"
private def xorT (a b : Term) : Term := .func Fun.xor [a, b]
private def hT (a : Term) : Term := .func Fun.h [a]
private def pairT (a b : Term) : Term := .func Fun.pair [a, b]

/-! ## The READER attack (Tamarin: `noninjectiveagreementREADER` falsified, 13 steps) -/

namespace Attack

/-- The tag's hash when it is sent `r0 := "c"`. -/
private def H1 : Term := N (hT (xorT (xorT cT r1T) kT))
/-- The tag's output `<~r1, h("c" ⊕ ~r1 ⊕ ~k)>`. -/
def tagOut : Term := N (pairT r1T (hT (xorT (xorT cT r1T) kT)))
private def X1 : Term := N (xorT r0T cT)
/-- What the attacker sends the reader as `r1`: `~r0 ⊕ "c" ⊕ ~r1`. -/
private def R1 : Term := N (xorT X1 r1T)
private def rdrIn : Term := N (pairT R1 H1)

/-- **The attack**: the reader's challenge and the tag's answer to `"c"`, combined. -/
def attack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [kT]), ("setup", [kT]), ("fr", [r0T]), ("initiatereader", [kT, r0T]),
   ("fr", [r1T]), ("pub", [cT]), ("isend", [cT]), ("tag1", [kT, r1T, cT]),
   ("irecv", [tagOut]), ("kd_fst", [r1T, H1]), ("kd_snd", [r1T, H1]), ("coerce", [r1T]),
   ("irecv", [r0T]), ("coerce", [r0T]), ("ku_xor", [r0T, cT]), ("ku_xor", [X1, r1T]),
   ("coerce", [H1]), ("ku_pair", [R1, H1]), ("isend", [rdrIn]),
   ("acceptreader", [kT, r0T, R1])]

end Attack

/-- **`noninjectiveagreementREADER` is false** (modulo xor and the pair projections), as
Tamarin reports: the 20-step attack trace refutes it. -/
theorem noninjectiveagreementREADER_falsified : ¬ Properties.noninjectiveagreementREADER := by
  witness Attack.attack

/-! ## `executable` (Tamarin: verified, 9 steps) — the honest run -/

namespace Exec

/-- The tag's honest output `<~r1, h(~r0 ⊕ ~r1 ⊕ ~k)>`. -/
def tagOut : Term := N (pairT r1T (hT (xorT (xorT r0T r1T) kT)))
/-- The reader's confirmation `h(h(~r0 ⊕ ~r1 ⊕ ~k) ⊕ ~k ⊕ ~r0)`. -/
private def rdrOut : Term := N (hT (xorT (xorT (hT (xorT (xorT r0T r1T) kT)) kT) r0T))

/-- **The honest run**, each message relayed by the attacker. -/
def run : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [kT]), ("setup", [kT]), ("fr", [r0T]), ("initiatereader", [kT, r0T]),
   ("irecv", [r0T]), ("coerce", [r0T]), ("isend", [r0T]),
   ("fr", [r1T]), ("tag1", [kT, r1T, r0T]),
   ("irecv", [tagOut]), ("coerce", [tagOut]), ("isend", [tagOut]),
   ("acceptreader", [kT, r0T, r1T]),
   ("irecv", [rdrOut]), ("coerce", [rdrOut]), ("isend", [rdrOut]),
   ("accepttag", [kT, r1T, r0T])]

end Exec

/-- **`lemma executable`**: the upstream exists-trace lemma, modulo xor and the pair
projections, witnessed by the 17-step honest run. -/
theorem executable_holds : Properties.executable := by
  witness Exec.run

end Tamalean.Examples.Xor.Traces
