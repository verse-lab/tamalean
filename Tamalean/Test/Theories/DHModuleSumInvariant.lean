module

public import Tamalean.Metatheory.Theories.DHModule.SumInvariant
public import Tamalean.Test.Theories.DHModuleSumRestricted
import Tamalean.Metatheory.Theories

/-!
# The sum invariant of additive Diffie–Hellman, on runs

At a registry over additive Diffie–Hellman that passes the sum restriction,
`DHModule.sum_invariant` says that every monomial of every sum or negation at an accessible
position of a fact is multiplied in the state (`Multiplied`).  What is checked here:

* **the requirement** (`SumInvRequirements`), from the model's criteria check and the sum
  restriction, which the kernel decides: at the additive Diffie–Hellman example, and at `Given`,
  whose rule `Add` sums two terms it receives;
* **the invariant on runs**: at the example, the attacker negates a name it drew, and the name is
  multiplied before the step; at `Given`, the attacker sends two names it drew, `Add` outputs their
  sum, and both names are multiplied before the step;
* **a run of `SumOut`**, which fails the restriction, that reaches a state without the invariant:
  `R` outputs `add(~a, ~b)`, and nothing multiplies `~a`;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleSumInvariant

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.DHModule
  Tamalean.Engine.Theories.DHModule Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.Theories.DHGroup (InBag)
open Tamalean.Metatheory.Theories.ExpRing (expo)
open Tamalean.Engine.Theories.DHGroup (gflat)
open Tamalean.Engine.Theories.Xor (xflat)

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) :
    S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- A name is a monomial of its own. -/
theorem expo_fresh {TSig : GTermSignature} (S : ExpRingSyms TSig) (n : Nat) :
    expo S (.fresh n : GTerm TSig) = Finsupp.single (.fresh n) 1 := by
  rw [expo, show xflat S.mult S.one (.fresh n : GTerm TSig) = [.fresh n] from rfl]
  simp

/-- A name in the signed bag of a normal form is one of its monomials. -/
theorem single_mem_monomials {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {T : GTheory Sig} {S : Symbols Sig.toGTermSignature} (h : FullCarrier T S) {u : Sig.GTerm}
    (hu : T.normTerm u = u) {n : Nat} (hn : InBag (.fresh n) (gflat S.add S.neg S.zero u)) :
    Finsupp.single (.fresh n) 1 ∈ monomials S.toRing u := by
  rw [← expo_fresh]
  exact expo_mem_monomials (h.isPoly hu) hn

/-- In a state without persistent facts, no multiplied exponent vector has a name: the state knows
nothing, and a multiplied atom has no name. -/
theorem multiplied_fresh {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {T : GTheory Sig} {S : ExpRingSyms Sig.toGTermSignature} {s : GState Sig}
    (hs : s.persistent = ∅) {e : Sig.GTerm →₀ ℕ} (he : Multiplied T S s e) (n : Nat) :
    e (.fresh n) = 0 := by
  induction he with
  | zero => rfl
  | known _ _ hk => rcases hk with hk | hk <;> simp [hs] at hk
  | @atom a _ _ hf _ =>
      have ha : a ≠ .fresh n := by
        rintro rfl
        simp [GTerm.freshFree] at hf
      simp [ha]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-! ## The additive Diffie–Hellman example -/

namespace Dh

open Tamalean.Examples.DHModule.Dh

abbrev S := protocolSig

/-- The additive Diffie–Hellman example passes the sum restriction. -/
theorem passes : sumRestrictedB theorySymbols registry = true := by decide +kernel

/-- **The requirement at the additive Diffie–Hellman example.** -/
theorem restricted : SumInvRequirements registry theorySymbols :=
  .ofModel registryOverTheory registryTheoryCriteriaFull passes

def k : S.GTerm := .fresh 0
def nk : S.GTerm := .func Fun.neg [k]

/-- The attacker draws `~k` and negates it, by its construction rule `ku_neg`. -/
def dt : GDetailedTrace S := registry.traceOf
  [(TextbookAttacker.fr S, vals [k]),
   (AttackerRules.genFresh S, vals [k]),
   (AttackerRules.kuApply S Fun.neg (by decide), vals [k])]

theorem dt_traces : registry.DetailedTraces dt :=
  GRuleRegistry.replay_traces (by decide +kernel)

/-- **The invariant on the last step**: the monomial of the negation the attacker concludes is
multiplied before the step, as `~k` is known. -/
theorem negated_multiplied : ∃ s, GSteps registry initialState (dt.take 2) s ∧
    Multiplied registry.theory theorySymbols.toRing s (.single k 1) := by
  obtain ⟨s, hs, h⟩ := sum_invariant_at restricted dt_traces (i := 2) (by decide)
  have hf : GFact.KU nk ∈ dt[2].conclusion := by decide +kernel
  have hn : registry.theory.normTerm nk = nk := by decide +kernel
  exact ⟨s, hs, h _ hf nk (List.mem_singleton_self _) nk (.inr ⟨k, rfl⟩) (.refl _) _
    (single_mem_monomials restricted.fullCarrier hn (.inr (by decide +kernel)))⟩

end Dh

/-! ## `Given`, whose rule sums what it receives -/

namespace Given

open DHModuleSumRestricted.Given

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- `Given` passes the sum restriction. -/
theorem passes : sumRestrictedB theorySymbols registry = true := by decide +kernel

/-- **The requirement at `Given`**, whose rule `Add` sums two terms it receives. -/
theorem restricted : SumInvRequirements registry theorySymbols :=
  .ofModel registryOverTheory registryTheoryCriteriaFull passes

def a : Term := .fresh 0
def b : Term := .fresh 1
def ab : Term := .func Fun.add [a, b]

/-- The attacker draws `~a` and `~b`, learns them and sends them… -/
def sent : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [a]),
   (AttackerRules.genFresh S, vals [a]),
   (AttackerRules.isend S, vals [a]),
   (TextbookAttacker.fr S, vals [b]),
   (AttackerRules.genFresh S, vals [b]),
   (AttackerRules.isend S, vals [b])]

/-- …and `Add` outputs their sum. -/
def dt : GDetailedTrace S :=
  registry.traceOf (sent ++ [(DHModuleSumRestricted.Given.Add, vals [a, b])])

theorem dt_traces : registry.DetailedTraces dt :=
  GRuleRegistry.replay_traces (by decide +kernel)

example : dt[6].conclusion = {GFact.Out ab} := by decide +kernel

/-- **The invariant on the last step**: in a state the first six steps reach, both summands of the
sum the step outputs are multiplied. -/
theorem summands_multiplied : ∃ s, GSteps registry initialState (dt.take 6) s ∧
    Multiplied registry.theory theorySymbols.toRing s (.single a 1) ∧
    Multiplied registry.theory theorySymbols.toRing s (.single b 1) := by
  obtain ⟨s, hs, h⟩ := sum_invariant_at restricted dt_traces (i := 6) (by decide)
  have hf : GFact.Out ab ∈ dt[6].conclusion := by decide +kernel
  have hm := h _ hf ab (List.mem_singleton_self _) ab (.inl ⟨a, b, rfl⟩) (.refl _)
  have hn : registry.theory.normTerm ab = ab := by decide +kernel
  exact ⟨s, hs, hm _ (single_mem_monomials restricted.fullCarrier hn (.inl (by decide +kernel))),
    hm _ (single_mem_monomials restricted.fullCarrier hn (.inl (by decide +kernel)))⟩

end Given

/-! ## A run of `SumOut` without the invariant -/

namespace SumOut

open DHModuleSumRestricted.SumOut

/-- `R` draws `~a` and `~b` and outputs `add(~a, ~b)`… -/
def run : List (GLawfulProtocolRule protocolSig × protocolSig.TermValuation) :=
  [(TextbookAttacker.fr protocolSig, vals [a]),
   (TextbookAttacker.fr protocolSig, vals [b]),
   (R, vals [a, b])]

/-- …into a state without persistent facts… -/
theorem replayed : ((registry.replay run).map fun s =>
    decide (GFact.Out ab ∈ s.linear ∧ s.persistent = ∅)) = some true := by decide +kernel

/-- …so the run reaches a state without the invariant: `~a`, a monomial of the sum, is not
multiplied. -/
theorem not_sumInv : ∃ s, GSteps registry initialState (registry.traceOf run) s ∧
    ¬ SumInv registry.theory theorySymbols s := by
  have h := replayed
  cases hr : registry.replay run with
  | none => rw [hr] at h; cases h
  | some s =>
      rw [hr, Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
      refine ⟨s, GRuleRegistry.replayFrom_sound _ (fun st hst => ?_) hr, fun hinv => ?_⟩
      · simp only [GRuleRegistry.traceOf, List.mem_map] at hst
        obtain ⟨_, _, rfl⟩ := hst
        rfl
      · have hfull : FullCarrier registry.theory theorySymbols :=
          .of_carrier registryOverTheory.carrier
        have hm := hinv _ (GState.mem_def.mpr (.inl h.1)) ab (List.mem_singleton_self _) ab
          (.inl ⟨a, b, rfl⟩) (.refl _)
        have hn : registry.theory.normTerm ab = ab := by decide +kernel
        have h0 := multiplied_fresh h.2
          (hm _ (single_mem_monomials hfull hn (n := 0) (.inl (by decide +kernel)))) 0
        simp at h0

end SumOut

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Theories.DHModule.sum_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_invariant

/--
info: 'Tamalean.Metatheory.Theories.DHModule.sum_invariant_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_invariant_at

end Tamalean.Test.Theories.DHModuleSumInvariant
