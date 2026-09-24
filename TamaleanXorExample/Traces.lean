import TamaleanXorExample.Properties

/-!
# LAK06: the two lemmas settled by a concrete trace

Both are kernel-checked replays of a single trace of the registry.  Its attacker includes the
KD-side xor rules (`LAK06.registry_rules`); the two traces use none of them.

* `noninjectiveagreementREADER_falsified : ¬ Properties.noninjectiveagreementREADER`:
  Tamarin's falsification, replayed as a 20-step trace.  The tag is sent `r0 := "c"` and
  answers `<~r1, h("c" ⊕ ~r1 ⊕ ~k)>`.  The attacker computes `~r0 ⊕ "c" ⊕ ~r1` from the
  reader's challenge and the tag's nonce, and forwards
  `<~r0 ⊕ "c" ⊕ ~r1, h("c" ⊕ ~r1 ⊕ ~k)>` to the reader.  The reader's `In` matches the tag's
  hash **only modulo xor** (`Properties.acceptreader_in_matches_tag_hash`), so it commits to
  `<~k, ~r0, ~r0 ⊕ "c" ⊕ ~r1>`, while the only `Running('R','T',·)` in the trace is the tag's,
  on `<~k, "c", ~r1>`.
* `executable_holds : Properties.executable`: the upstream exists-trace lemma, by a 17-step
  honest run.  It includes the `OnlyOnce` uniqueness conjunct, over all messages and
  timepoints.

Each transition is a `GTransition.mk'`: rule membership by `simp` over the registry's rule
list, and the side conditions, persistent premises and the states before and after (all
normalized) by `decide +kernel`.  The statements are the modulo-`E` ones, reached through
`ModuloTheory.holds_iff` and `ModuloTheory.sat_iff`.
-/

namespace TamaleanXorExample.Traces

open TamaleanCore TamaleanXorExample.LAK06

/-! ## Common vocabulary -/

private abbrev Term := protocolSig.GTerm
private abbrev N : Term → Term := registry.theory.normTerm

private def kT : Term := .fresh 0
private def r0T : Term := .fresh 1
private def r1T : Term := .fresh 2
private def cT : Term := .const "c"
private def xorT (a b : Term) : Term := .func .xor [a, b]
private def hT (a : Term) : Term := .func .h [a]
private def pairT (a b : Term) : Term := .func .pair [a, b]

private def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

private def mkStep (r : GLawfulProtocolRule protocolSig)
    (v : protocolSig.TermValuation) : GStep protocolSig where
  lawfulRule := r
  valuation := v
  theory := registry.theory

private def kuXor : GLawfulProtocolRule protocolSig :=
  ⟨AttackerRules.kuApplyRule protocolSig .xor, .attacker,
    AttackerRules.kuApplyRule_valid protocolSig .xor rfl⟩
private def kuPair : GLawfulProtocolRule protocolSig :=
  ⟨AttackerRules.kuApplyRule protocolSig .pair, .attacker,
    AttackerRules.kuApplyRule_valid protocolSig .pair rfl⟩

private def readerF : GFact protocolSig := .ProtoFact .Reader [kT]
private def tagF : GFact protocolSig := .ProtoFact .Tag [kT]
private def P0 : Finset (GFact protocolSig) := {readerF, tagF}

/-! ## The READER attack (Tamarin: `noninjectiveagreementREADER` falsified, 13 steps) -/

namespace Attack

/-- The tag's hash when it is sent `r0 := "c"`. -/
private def H1 : Term := N (hT (xorT (xorT cT r1T) kT))
/-- The tag's output `<~r1, h("c" ⊕ ~r1 ⊕ ~k)>`. -/
private def tagOut : Term := N (pairT r1T (hT (xorT (xorT cT r1T) kT)))
private def X1 : Term := N (xorT r0T cT)
/-- What the attacker sends the reader as `r1`: `~r0 ⊕ "c" ⊕ ~r1`. -/
private def R1 : Term := N (xorT X1 r1T)
private def rdrIn : Term := N (pairT R1 H1)
private def rdrOut : Term := N (hT (xorT (xorT (hT (xorT (xorT r0T R1) kT)) kT) r0T))

private def rs1F : GFact protocolSig := .ProtoFact .ReaderState1 [kT, r0T]
private def ts1F : GFact protocolSig := .ProtoFact .TagState1 [kT, r1T, cT]

private def s01 := mkStep (AttackerRules.fr protocolSig) (vals [kT])
private def s02 := mkStep setup (vals [kT])
private def s03 := mkStep (AttackerRules.fr protocolSig) (vals [r0T])
private def s04 := mkStep initiatereader (vals [kT, r0T])
private def s05 := mkStep (AttackerRules.fr protocolSig) (vals [r1T])
private def s06 := mkStep (AttackerRules.pub protocolSig) (vals [cT])
private def s07 := mkStep (AttackerRules.isend protocolSig) (vals [cT])
private def s08 := mkStep tag1 (vals [kT, r1T, cT])
private def s09 := mkStep (AttackerRules.irecv protocolSig) (vals [tagOut])
private def s10 := mkStep (AttackerRules.kdApply protocolSig fstAxiom) (vals [r1T, H1])
private def s11 := mkStep (AttackerRules.kdApply protocolSig sndAxiom) (vals [r1T, H1])
private def s12 := mkStep (AttackerRules.coerce protocolSig) (vals [r1T])
private def s13 := mkStep (AttackerRules.irecv protocolSig) (vals [r0T])
private def s14 := mkStep (AttackerRules.coerce protocolSig) (vals [r0T])
private def s15 := mkStep kuXor (vals [r0T, cT])
private def s16 := mkStep kuXor (vals [X1, r1T])
private def s17 := mkStep (AttackerRules.coerce protocolSig) (vals [H1])
private def s18 := mkStep kuPair (vals [R1, H1])
private def s19 := mkStep (AttackerRules.isend protocolSig) (vals [rdrIn])
private def s20 := mkStep acceptreader (vals [kT, r0T, R1])

private def K08 : Finset (GFact protocolSig) := P0 ∪ {.KU cT}
private def K09 : Finset (GFact protocolSig) := K08 ∪ {.KD tagOut}
private def K10 : Finset (GFact protocolSig) := K09 ∪ {.KD r1T}
private def K11 : Finset (GFact protocolSig) := K10 ∪ {.KD H1}
private def K12 : Finset (GFact protocolSig) := K11 ∪ {.KU r1T}
private def K13 : Finset (GFact protocolSig) := K12 ∪ {.KD r0T}
private def K14 : Finset (GFact protocolSig) := K13 ∪ {.KU r0T}
private def K15 : Finset (GFact protocolSig) := K14 ∪ {.KU X1}
private def K16 : Finset (GFact protocolSig) := K15 ∪ {.KU R1}
private def K17 : Finset (GFact protocolSig) := K16 ∪ {.KU H1}
private def K18 : Finset (GFact protocolSig) := K17 ∪ {.KU rdrIn}

private def st00 : GState protocolSig := initialState
private def st01 : GState protocolSig := ⟨{.Fr kT}, ∅⟩
private def st02 : GState protocolSig := ⟨0, P0⟩
private def st03 : GState protocolSig := ⟨{.Fr r0T}, P0⟩
private def st04 : GState protocolSig := ⟨{rs1F, .Out r0T}, P0⟩
private def st05 : GState protocolSig := ⟨{rs1F, .Out r0T, .Fr r1T}, P0⟩
private def st06 : GState protocolSig := ⟨{rs1F, .Out r0T, .Fr r1T}, K08⟩
private def st07 : GState protocolSig := ⟨{rs1F, .Out r0T, .Fr r1T, .In cT}, K08⟩
private def st08 : GState protocolSig := ⟨{rs1F, .Out r0T, ts1F, .Out tagOut}, K08⟩
private def st09 : GState protocolSig := ⟨{rs1F, .Out r0T, ts1F}, K09⟩
private def st10 : GState protocolSig := ⟨{rs1F, .Out r0T, ts1F}, K10⟩
private def st11 : GState protocolSig := ⟨{rs1F, .Out r0T, ts1F}, K11⟩
private def st12 : GState protocolSig := ⟨{rs1F, .Out r0T, ts1F}, K12⟩
private def st13 : GState protocolSig := ⟨{rs1F, ts1F}, K13⟩
private def st14 : GState protocolSig := ⟨{rs1F, ts1F}, K14⟩
private def st15 : GState protocolSig := ⟨{rs1F, ts1F}, K15⟩
private def st16 : GState protocolSig := ⟨{rs1F, ts1F}, K16⟩
private def st17 : GState protocolSig := ⟨{rs1F, ts1F}, K17⟩
private def st18 : GState protocolSig := ⟨{rs1F, ts1F}, K18⟩
private def st19 : GState protocolSig := ⟨{rs1F, ts1F, .In rdrIn}, K18⟩
private def st20 : GState protocolSig := ⟨{ts1F, .Out rdrOut}, K18⟩

private def t01 : GTransition registry st00 s01 st01 :=
  .mk' s01 ⟨0, ∅⟩ (by simp [s01, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t02 : GTransition registry st01 s02 st02 :=
  .mk' s02 ⟨0, ∅⟩ (by simp [s02, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t03 : GTransition registry st02 s03 st03 :=
  .mk' s03 st02 (by simp [s03, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t04 : GTransition registry st03 s04 st04 :=
  .mk' s04 ⟨0, P0⟩ (by simp [s04, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t05 : GTransition registry st04 s05 st05 :=
  .mk' s05 st04 (by simp [s05, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t06 : GTransition registry st05 s06 st06 :=
  .mk' s06 st05 (by simp [s06, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t07 : GTransition registry st06 s07 st07 :=
  .mk' s07 st06 (by simp [s07, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t08 : GTransition registry st07 s08 st08 :=
  .mk' s08 ⟨{rs1F, .Out r0T}, K08⟩ (by simp [s08, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t09 : GTransition registry st08 s09 st09 :=
  .mk' s09 ⟨{rs1F, .Out r0T, ts1F}, K08⟩
    (by simp [s09, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t10 : GTransition registry st09 s10 st10 :=
  .mk' s10 st09 (by simp [s10, mkStep, registry, defaultAttackerRules,
      AttackerRules.kdApplyRules, axioms])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t11 : GTransition registry st10 s11 st11 :=
  .mk' s11 st10 (by simp [s11, mkStep, registry, defaultAttackerRules,
      AttackerRules.kdApplyRules, axioms])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t12 : GTransition registry st11 s12 st12 :=
  .mk' s12 st11 (by simp [s12, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t13 : GTransition registry st12 s13 st13 :=
  .mk' s13 ⟨{rs1F, ts1F}, K12⟩ (by simp [s13, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t14 : GTransition registry st13 s14 st14 :=
  .mk' s14 st13 (by simp [s14, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t15 : GTransition registry st14 s15 st15 :=
  .mk' s15 st14 (by simp [s15, mkStep, registry, defaultAttackerRules,
      AttackerRules.kuApplyRules, kuXor, protocolSig])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t16 : GTransition registry st15 s16 st16 :=
  .mk' s16 st15 (by simp [s16, mkStep, registry, defaultAttackerRules,
      AttackerRules.kuApplyRules, kuXor, protocolSig])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t17 : GTransition registry st16 s17 st17 :=
  .mk' s17 st16 (by simp [s17, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t18 : GTransition registry st17 s18 st18 :=
  .mk' s18 st17 (by simp [s18, mkStep, registry, defaultAttackerRules,
      AttackerRules.kuApplyRules, kuPair, protocolSig])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t19 : GTransition registry st18 s19 st19 :=
  .mk' s19 st18 (by simp [s19, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t20 : GTransition registry st19 s20 st20 :=
  .mk' s20 ⟨{ts1F}, K18⟩ (by simp [s20, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def attackTrace : GDetailedTrace protocolSig :=
  [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10,
   s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]

theorem attackTrace_traces : registry.DetailedTraces attackTrace :=
  ⟨st20,
    .ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
      (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
        (.refl _) t01) t02) t03) t04) t05) t06) t07) t08) t09) t10) t11)
        t12) t13) t14) t15) t16) t17) t18) t19) t20⟩

theorem attackTrace_freshUnique : attackTrace.FreshUnique :=
  GDetailedTrace.freshUnique_of_occ (by decide +kernel)

/-- The reader's `Commit` data: `<~k, ~r0, ~r0 ⊕ "c" ⊕ ~r1>`. -/
private def tW : Term := pairT kT (pairT r0T R1)

private def commitPat : GActionPattern protocolSig :=
  .ProtoAction .Commit [.func .pair [.concrete (.const "R"),
    .func .pair [.concrete (.const "T"), .metaVar ⟨0⟩]]]
private def runningPat : GActionPattern protocolSig :=
  .ProtoAction .Running [.func .pair [.concrete (.const "R"),
    .func .pair [.concrete (.const "T"), .metaVar ⟨0⟩]]]
private def tvW : protocolSig.TermValuation :=
  (TraceFormula.dummyTV protocolSig).set ⟨0⟩ (N tW)

/-- The reader commits (step 20, index 19). -/
private theorem commit_at :
    ∃ h : 19 < attackTrace.length,
      commitPat.evalT registry.theory tvW ∈ (attackTrace[19]'h).label :=
  ⟨by decide, by decide +kernel⟩

/-- No step of the trace is labelled with the matching `Running` — the only
`Running('R','T',·)` is the tag's, on `<~k, "c", ~r1>`. -/
private theorem no_running :
    ∀ j (h : j < attackTrace.length),
      runningPat.evalT registry.theory tvW ∉ (attackTrace[j]'h).label := by
  decide +kernel

end Attack

open Attack in
/-- **`noninjectiveagreementREADER` is false** (modulo xor and the pair projections), as
Tamarin reports: the 20-step attack trace refutes it. -/
theorem noninjectiveagreementREADER_falsified : ¬ Properties.noninjectiveagreementREADER := by
  unfold Properties.noninjectiveagreementREADER
  rw [ModuloTheory.holds_iff]
  refine TraceFormula.not_Holds_of_Sat_neg ⟨attackTrace, attackTrace_traces,
    attackTrace_freshUnique, ?_⟩
  intro hall
  obtain ⟨j, hj⟩ := hall (Attack.tW) trivial 19 Attack.commit_at
  obtain ⟨hlt, hmem⟩ := hj
  exact Attack.no_running j hlt hmem


/-! ## `executable` (Tamarin: verified, 9 steps) — the honest run -/

namespace Exec

/-- The tag's honest output `<~r1, h(~r0 ⊕ ~r1 ⊕ ~k)>`. -/
private def tagOut : Term := N (pairT r1T (hT (xorT (xorT r0T r1T) kT)))
/-- The reader's confirmation `h(h(~r0 ⊕ ~r1 ⊕ ~k) ⊕ ~k ⊕ ~r0)`. -/
private def rdrOut : Term := N (hT (xorT (xorT (hT (xorT (xorT r0T r1T) kT)) kT) r0T))

private def rs1F : GFact protocolSig := .ProtoFact .ReaderState1 [kT, r0T]
private def ts1F : GFact protocolSig := .ProtoFact .TagState1 [kT, r1T, r0T]

private def s01 := mkStep (AttackerRules.fr protocolSig) (vals [kT])
private def s02 := mkStep setup (vals [kT])
private def s03 := mkStep (AttackerRules.fr protocolSig) (vals [r0T])
private def s04 := mkStep initiatereader (vals [kT, r0T])
private def s05 := mkStep (AttackerRules.irecv protocolSig) (vals [r0T])
private def s06 := mkStep (AttackerRules.coerce protocolSig) (vals [r0T])
private def s07 := mkStep (AttackerRules.isend protocolSig) (vals [r0T])
private def s08 := mkStep (AttackerRules.fr protocolSig) (vals [r1T])
private def s09 := mkStep tag1 (vals [kT, r1T, r0T])
private def s10 := mkStep (AttackerRules.irecv protocolSig) (vals [tagOut])
private def s11 := mkStep (AttackerRules.coerce protocolSig) (vals [tagOut])
private def s12 := mkStep (AttackerRules.isend protocolSig) (vals [tagOut])
private def s13 := mkStep acceptreader (vals [kT, r0T, r1T])
private def s14 := mkStep (AttackerRules.irecv protocolSig) (vals [rdrOut])
private def s15 := mkStep (AttackerRules.coerce protocolSig) (vals [rdrOut])
private def s16 := mkStep (AttackerRules.isend protocolSig) (vals [rdrOut])
private def s17 := mkStep accepttag (vals [kT, r1T, r0T])

private def K05 : Finset (GFact protocolSig) := P0 ∪ {.KD r0T}
private def K06 : Finset (GFact protocolSig) := K05 ∪ {.KU r0T}
private def K10 : Finset (GFact protocolSig) := K06 ∪ {.KD tagOut}
private def K11 : Finset (GFact protocolSig) := K10 ∪ {.KU tagOut}
private def K14 : Finset (GFact protocolSig) := K11 ∪ {.KD rdrOut}
private def K15 : Finset (GFact protocolSig) := K14 ∪ {.KU rdrOut}

private def st00 : GState protocolSig := initialState
private def st01 : GState protocolSig := ⟨{.Fr kT}, ∅⟩
private def st02 : GState protocolSig := ⟨0, P0⟩
private def st03 : GState protocolSig := ⟨{.Fr r0T}, P0⟩
private def st04 : GState protocolSig := ⟨{rs1F, .Out r0T}, P0⟩
private def st05 : GState protocolSig := ⟨{rs1F}, K05⟩
private def st06 : GState protocolSig := ⟨{rs1F}, K06⟩
private def st07 : GState protocolSig := ⟨{rs1F, .In r0T}, K06⟩
private def st08 : GState protocolSig := ⟨{rs1F, .In r0T, .Fr r1T}, K06⟩
private def st09 : GState protocolSig := ⟨{rs1F, ts1F, .Out tagOut}, K06⟩
private def st10 : GState protocolSig := ⟨{rs1F, ts1F}, K10⟩
private def st11 : GState protocolSig := ⟨{rs1F, ts1F}, K11⟩
private def st12 : GState protocolSig := ⟨{rs1F, ts1F, .In tagOut}, K11⟩
private def st13 : GState protocolSig := ⟨{ts1F, .Out rdrOut}, K11⟩
private def st14 : GState protocolSig := ⟨{ts1F}, K14⟩
private def st15 : GState protocolSig := ⟨{ts1F}, K15⟩
private def st16 : GState protocolSig := ⟨{ts1F, .In rdrOut}, K15⟩
private def st17 : GState protocolSig := ⟨0, K15⟩

private def t01 : GTransition registry st00 s01 st01 :=
  .mk' s01 ⟨0, ∅⟩ (by simp [s01, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t02 : GTransition registry st01 s02 st02 :=
  .mk' s02 ⟨0, ∅⟩ (by simp [s02, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t03 : GTransition registry st02 s03 st03 :=
  .mk' s03 st02 (by simp [s03, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t04 : GTransition registry st03 s04 st04 :=
  .mk' s04 ⟨0, P0⟩ (by simp [s04, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t05 : GTransition registry st04 s05 st05 :=
  .mk' s05 ⟨{rs1F}, P0⟩ (by simp [s05, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t06 : GTransition registry st05 s06 st06 :=
  .mk' s06 st05 (by simp [s06, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t07 : GTransition registry st06 s07 st07 :=
  .mk' s07 st06 (by simp [s07, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t08 : GTransition registry st07 s08 st08 :=
  .mk' s08 st07 (by simp [s08, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t09 : GTransition registry st08 s09 st09 :=
  .mk' s09 ⟨{rs1F}, K06⟩ (by simp [s09, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t10 : GTransition registry st09 s10 st10 :=
  .mk' s10 ⟨{rs1F, ts1F}, K06⟩ (by simp [s10, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t11 : GTransition registry st10 s11 st11 :=
  .mk' s11 st10 (by simp [s11, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t12 : GTransition registry st11 s12 st12 :=
  .mk' s12 st11 (by simp [s12, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t13 : GTransition registry st12 s13 st13 :=
  .mk' s13 ⟨{ts1F}, K11⟩ (by simp [s13, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t14 : GTransition registry st13 s14 st14 :=
  .mk' s14 ⟨{ts1F}, K11⟩ (by simp [s14, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t15 : GTransition registry st14 s15 st15 :=
  .mk' s15 st14 (by simp [s15, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t16 : GTransition registry st15 s16 st16 :=
  .mk' s16 st15 (by simp [s16, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def t17 : GTransition registry st16 s17 st17 :=
  .mk' s17 ⟨0, K15⟩ (by simp [s17, mkStep, registry, defaultAttackerRules])
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def honestTrace : GDetailedTrace protocolSig :=
  [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12, s13, s14, s15, s16, s17]

theorem honestTrace_traces : registry.DetailedTraces honestTrace :=
  ⟨st17,
    .ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
      (.ext (.ext (.ext (.ext (.ext
        (.refl _) t01) t02) t03) t04) t05) t06) t07) t08) t09) t10) t11)
        t12) t13) t14) t15) t16) t17⟩

theorem honestTrace_freshUnique : honestTrace.FreshUnique :=
  GDetailedTrace.freshUnique_of_occ (by decide +kernel)

/-- The `OnlyOnce` payload of an action, if it is one. -/
private def ooArg : GAction protocolSig → Option (List Term)
  | .ProtoAction .OnlyOnce args => some args
  | _ => none

/-- Only steps 2 and 4 (indices 1 and 3) carry `OnlyOnce`, with distinct payloads. -/
private theorem oo_positions :
    ∀ j (h : j < honestTrace.length), ∀ a ∈ (honestTrace[j]'h).label,
      ooArg a = none ∨ (j = 1 ∧ ooArg a = some [.const "setup"]) ∨
        (j = 3 ∧ ooArg a = some [.const "initiareader"]) := by
  decide +kernel

private theorem oo_unique (a : GAction protocolSig) (hA : ∃ l, ooArg a = some l)
    (k1 k2 : Nat) (h1 : honestTrace.actionAtIdx a k1) (h2 : honestTrace.actionAtIdx a k2) :
    k1 = k2 := by
  obtain ⟨l, hl⟩ := hA
  obtain ⟨hk1, hm1⟩ := h1
  obtain ⟨hk2, hm2⟩ := h2
  have c1 := oo_positions k1 hk1 a hm1
  have c2 := oo_positions k2 hk2 a hm2
  rw [hl] at c1 c2
  simp only [reduceCtorEq, false_or, Option.some.injEq] at c1 c2
  rcases c1 with ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;> rcases c2 with ⟨e2, h⟩ | ⟨e2, h⟩ <;>
    first | omega | simp at h

private theorem finTag_at :
    ∃ h : 16 < honestTrace.length,
      (GActionPattern.ProtoAction (Sig := protocolSig) .FinTag []).evalT registry.theory
        (TraceFormula.dummyTV protocolSig) ∈ (honestTrace[16]'h).label :=
  ⟨by decide, by decide +kernel⟩

end Exec

/-- **`lemma executable`**: the upstream exists-trace lemma, modulo xor and the pair
projections, witnessed by the 17-step honest run. -/
theorem executable_holds : Properties.executable := by
  unfold Properties.executable
  rw [ModuloTheory.sat_iff]
  refine ⟨Exec.honestTrace, Exec.honestTrace_traces, Exec.honestTrace_freshUnique, ?_, ?_⟩
  · exact ⟨16, Exec.finTag_at⟩
  · intro t _ k1 k2 ⟨h1, h2⟩
    exact Exec.oo_unique _ ⟨_, rfl⟩ _ _ h1 h2

end TamaleanXorExample.Traces
