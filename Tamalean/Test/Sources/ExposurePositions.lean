module

public import Tamalean.Test.Sources.FreshNamesAllTraces
meta import Tamalean.Test.Sources.FreshNamesAllTraces

/-!
# Where a fresh name comes from, over every trace, with the exponent closed

The exposure analysis reads, per symbol and argument position, whether a fresh name below that
position can reach the attacker.  With the open table of a theory with destructors,
`Exposure.theoryOpen`, every argument of a theory symbol is open, so on the Diffie–Hellman example
(`Examples/DH`, the file `dh.spthy` read as written) Alice's ephemeral `~x`, output only inside
`'g'^~x`, has that output as a way out, and the source of a fresh name gives `KU(~x)` eight cases
(`FreshNamesAllTraces.lean`).

The analysis reads only the open positions of every head, by the carrier's per-position law
(`Exposure.PositionExposureLaw`).  Diffie–Hellman has it with the exponent of `exp` closed
(`DHGroup.positionExposureLaw_expOpen`, from `DHGroup.rtheory_topPositionExposure`): its
normalizer never moves an exponent to a base, `(g^a)^b = g^(a*b)`.  This file registers the
analysis with that table (`DHGroup.expOpen`) as a graph source by hand, as
`FreshNamesAllTraces.lean` does with today's table, and checks:

* the table, checked by the kernel: `Register_key`'s key still reaches the attacker through
  `Corrupt_Ltk`'s output only; Alice's and Bob's ephemerals through no output;
* that `'g'^~x` exposes `~x` under today's table and not under this one;
* the source's cases: at `Register_key`'s key the same four as with today's table; at Alice's
  ephemeral none, so the goal `KU(~x)` is closed; the same at Bob's.

Tamarin's counterpart is the precomputed source of `KU(~t)` saturated under its normal-form
conditions: a forbidden exponentiation chain (`hasForbiddenExp`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs`) ends the deconstruction of `'g'^~x`
there.  Those conditions are about the traces Tamarin's criteria keep; the law here holds on every
trace, from the theory's normalizer alone.
-/

@[expose] public section

namespace Tamalean.Test.Sources.ExposurePositions

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker
open Tamalean.Examples.DH.Dh
open Tamalean.Test.Sources.FreshNamesAllTraces (dhR dhR_composable eq_disjoint argw opn sigSource)

/-! ## The table with the exponent closed -/

/-- The open table: every argument of `mult` and `inv`, the base of `exp`, and the positions of the
model's equations; not the exponent of `exp`. -/
abbrev opnX : OpenTable protocolSig := Tamalean.Theories.DHGroup.expOpen theorySymbols equationRules

-- Today's table opens the exponent, this one does not.
#guard [opn Fun.exp 0 2, opn Fun.exp 1 2, opnX Fun.exp 0 2, opnX Fun.exp 1 2,
  opnX Fun.mult 0 2, opnX Fun.mult 1 2, opnX Fun.inv 0 1] ==
  [true, true, true, false, true, true, true]

-- `'g'^~x` exposes `~x` under today's table, not under this one; `~x * 'g'` does under both.
#guard exposes opn 7 (.func Fun.exp [.const "g", .fresh 7]) &&
  !exposes opnX 7 (.func Fun.exp [.const "g", .fresh 7]) &&
  exposes opnX 7 (.func Fun.mult [.fresh 7, .const "g"])

/-- **The analysis's result with the exponent closed**: `Register_key`'s key reaches the attacker
only through `Corrupt_Ltk`'s output; no other name a rule draws reaches it through any output.
Alice's and Bob's ephemerals are output only as exponents. -/
def tableX : List (ExposureEntry protocolSig) :=
  [⟨Register_key, [(Corrupt_Ltk, .metaVar ⟨1⟩, ⟨1⟩)]⟩,
   ⟨Alice_init, []⟩,
   ⟨Alice_send, []⟩,
   ⟨Bob_init, []⟩,
   ⟨Bob_recvAndSend, []⟩]

/-- The table is the analysis's: the kernel checks every entry. -/
theorem tableX_valid : tableX.all (entryValid argw opnX [] registry.rules) = true := by
  decide +kernel

/-! ## The source -/

/-- **The source with the exponent closed**: the same definition as `FreshNamesAllTraces`'s, over
the new table. -/
def freshSourceX : GraphSource protocolSig :=
  theoryGraphSource registry dhR equationRules tableX

/-- **Its certificate over every trace**, from Diffie–Hellman's per-position law for the table
(`DHGroup.rtheory_topPositionExposure`), which holds for every model over the theory. -/
theorem freshSourceX_extendsOn : freshSourceX.ExtendsOn registry fun _ => True := by
  intro _ hv hn
  exact graphSource_extendsOn_theoryOpenExcept registry dhR equationRules dhR_composable
    eq_disjoint rfl
    (Tamalean.Theories.DHGroup.rtheory_topPositionExposure
      (Tamalean.Theories.DHGroup.groupOpen_expOpen equationRules (by decide)))
    (by decide) (GRuleRegistry.frFromFresh_of_B (by decide)) tableX_valid (fun _ => True) hv hn

instance : CertifiedGraphSources registry [freshSourceX] :=
  ⟨by simp only [List.mem_singleton, forall_eq]; intro _ hv hn; exact freshSourceX_extendsOn hv hn⟩

/-! ### Its cases -/

private def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- A step of `rule`, whose parameters are `?0`, `?1`, …, at `#0`, and `KU(?k)` at `#1`. -/
private def ctxAt (rule : GLawfulProtocolRule protocolSig) (k : Nat) : Ctx protocolSig :=
  [.node ⟨0⟩ (Node.ofSubst rule fun x => .metaVar x), Constraint.observed (.KU (mv k)) ⟨1⟩]

/-- The rules of the nodes each case adds, at `KU(?k)` logged at `#1`. -/
private def caseRules (rule : GLawfulProtocolRule protocolSig) (k : Nat) :
    Option (List (List String)) :=
  (graphActionCases? registry [freshSourceX] (Supply.ofCtx (ctxAt rule k)) (ctxAt rule k) ⟨1⟩
    (.KU (mv k))).map fun cs => cs.map fun c =>
      (c.2.take (c.2.length - (ctxAt rule k).length)).filterMap fun d => match d with
        | .node _ n => some n.rule.rule.name
        | _ => none

-- At `Register_key`'s key: as with today's table.
#guard caseRules Register_key 0 == some [["coerce", "Corrupt_Ltk"], ["ku_exp", "Corrupt_Ltk"],
  ["ku_mult", "Corrupt_Ltk"], ["ku_inv", "Corrupt_Ltk"]]

-- At Alice's ephemeral: no output, so no case, and the goal is closed (eight cases with today's
-- table).
#guard caseRules Alice_send 5 == some []

-- At Bob's ephemeral: the same.
#guard caseRules Bob_recvAndSend 5 == some []

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Sources.ExposurePositions.freshSourceX_extendsOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freshSourceX_extendsOn

end Tamalean.Test.Sources.ExposurePositions
