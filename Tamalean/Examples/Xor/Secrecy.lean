module

public import Tamalean.Examples.Xor.ExposureLaw
public import Tamalean.Examples.Xor.Properties
public import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories.Xor.Atoms
meta import Tamalean.Examples.Xor.ExposureLaw
meta import Tamalean.Examples.Xor.Properties
meta import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories.Xor.Atoms
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06: `helpingSecrecy`

    lemma helpingSecrecy[reuse]: "All k #i. Create(k)@i ==> not(Ex #j. K(k)@j)"

(Tamarin: verified, 2 steps.)

`~k` occurs in honest outputs only under `h`: in `h(r0 ⊕ ~r1 ⊕ ~k)` and in
`h(h(~r0 ⊕ r1 ⊕ ~k) ⊕ ~k ⊕ ~r0)`.  So the invariant cannot be "`~k` is not a subterm" (false:
the outputs are public).  It is **exposure** (`Tamalean.Engine.Exposure`): `~n` is exposed in `T`
when it is reachable from the root of `T` through open positions, here both arguments of
`xor` and of `pair`, but not the argument of `h` (`ExposureLaw.xorOpen`).  The exposure
analysis of the model's rules finds no output through which `~k` can reach the attacker
(`ExposureLaw.table`: `setup` has no site), which Tamarin reads off its precomputed sources.

* `helpingSecrecy_proved`: the upstream lemma, by `certify` over the model's sources for its
  criteria, the source table the frontend computes (`LAK06.registry_sourceTable`), whose entry of
  a fresh name is the one the proof reads.
* `secrecy_invariant`: the same analysis, read as an invariant of the attacker's knowledge
  (`Exposure.entry_secret`): once a `setup` step has consumed `Fr(~k)`, the attacker never
  knows a term exposing `~k`.  `noninjectiveagreementTAG` (`AgreementTag.lean`) uses it.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.KnowledgeInvariant
  Tamalean.Engine.KnowledgeInvariant Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.Xor (xorLayer)
open Tamalean.Spec

namespace Tamalean.Examples.Xor.LAK06

/-! ## Exposure -/

/-- The xor layer of the model: `xor` and `zero`. -/
abbrev xorL : Fun → Bool := xorLayer (TSig := protocolSig.toGTermSignature) Fun.xor Fun.zero

/-- **`~n` is exposed in `T`**: reachable from the root through `xor` and `pair`, the model's
open positions (`ExposureLaw.xorOpen`).  An argument of `fst` or `snd` does not count: a stuck
projection reveals nothing, so the table leaves those positions closed. -/
def Exposed (n : Nat) (T : Term) : Prop :=
  Exposure.exposes ExposureLaw.xorOpen (.fresh n) T = true

theorem Exposed.fresh {n : Nat} : Exposed n (.fresh n) := by
  simp [Exposed, Exposure.exposes]

/-- A summand of a term exposing `~n` exposes it in the term: the xor layer is open. -/
theorem exposed_of_mem_xflat {n : Nat} {t e : Term}
    (he : e ∈ Tamalean.Engine.Theories.Xor.xflat Fun.xor Fun.zero t) (hexp : Exposed n e) :
    Exposed n t := by
  have hopn : ∀ f, xorL f = true → ∀ i k, ExposureLaw.xorOpen f i k = true :=
    fun f hf i k => by
      simp only [xorL, xorLayer, Bool.not_eq_true'] at hf
      simp [ExposureLaw.xorOpen, Exposure.theoryOpen, hf]
  obtain ⟨w, hw, hew⟩ := (Exposure.exposes_iff_layerAtoms hopn e).mp hexp
  exact (Exposure.exposes_iff_layerAtoms hopn t).mpr
    ⟨w, Tamalean.Metatheory.Theories.Xor.mem_xorAtoms_of_mem_xflat (TSig := protocolSig.toGTermSignature)
      Fun.xor Fun.zero he hw, hew⟩

/-! ## `setup` steps -/

/-- A `setup` step: it consumed the freshness resource of the key `k`. -/
def SetupAt (dt : GDetailedTrace protocolSig) (i : Nat) (k : Term) : Prop :=
  ∃ hi : i < dt.length, (dt[i]'hi).lawfulRule = setup ∧ GFact.Fr k ∈ (dt[i]'hi).premise

theorem SetupAt.consumes {dt : GDetailedTrace protocolSig} {i : Nat} {k : Term}
    (h : SetupAt dt i k) : Consumes dt i k := ⟨h.1, h.2.2⟩

/-- If the step consuming `Fr k` fired a rule other than `setup`, contradiction. -/
theorem SetupAt.not_other {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {i j : Nat} {k : Term} (hS : SetupAt dt i k) (hj : Consumes dt j k)
    {R : GLawfulProtocolRule protocolSig} (hR : (dt[j]'hj.1).lawfulRule = R)
    (hne : R.rule.name ≠ "setup") : False := by
  have := Consumes.same_rule registry_frFromFresh htr hfu hj hS.consumes
  rw [hR, hS.2.1] at this
  exact hne (by rw [this]; rfl)

/-! ## The invariant -/

/-- **The key-secrecy invariant.**  Once a `setup` step consumed `Fr(~k)`, the attacker never
knows a term exposing `~k`: the exposure analysis's entry for `setup` has no site
(`Exposure.entry_secret`). -/
theorem secrecy_invariant {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {is kn : Nat} (hS : SetupAt dt is (.fresh kn)) :
    ∀ p T, Exposed kn T → ¬ KnownAt registry dt p T := by
  intro p T hexp hK
  obtain ⟨his, hrule, hfr⟩ := hS
  have key := fun {s : GState protocolSig} (hpre : GSteps registry initialState (dt.take p) s) =>
    Exposure.entry_secret registry ExposureLaw.xorOpen ExposureLaw.law
      (Exposure.argwiseExposure_argwise _ _) ExposureLaw.noUnion
      ExposureLaw.consts ExposureLaw.payload registry_frFromFresh
      (.of_entryValid ExposureLaw.table_valid) (e := ⟨.name setup, []⟩)
      (by simp [ExposureLaw.table]) rfl rfl htr hfu his hrule hfr p hpre hexp
  rcases hK with ⟨s, hpre, hKU⟩ | ⟨s, hpre, hKD⟩
  · exact (key hpre).1 hKU
  · exact (key hpre).2 hKD

/-! ## `helpingSecrecy` -/

/-- **`lemma helpingSecrecy[reuse]` of `LAK06.spthy`, modulo xor and the pair projections**,
by plan search over the model's sources for its criteria: the table entry of `KU` of a fresh
name in the model's source table (`LAK06.registry_sourceTable`), Tamarin's precomputed source. -/
theorem helpingSecrecy_proved : Properties.helpingSecrecy := by
  unfold Properties.helpingSecrecy
  certify

end Tamalean.Examples.Xor.LAK06
