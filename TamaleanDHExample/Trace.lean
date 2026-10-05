import TamaleanDHExample.Model
import TamaleanCore.Normalized.Semantics

/-!
# An executable honest trace of the signed DH model

The upstream `exec` lemma asks for one trace containing both

* `Commit("R", "I", <A, B, k>)`, and
* `Commit("I", "R", <A, B, k>)`

for the same agents and key.  The trace below is a concrete kernel-checked
witness.  Network delivery is not implicit: each honest `Out` is relayed by
the standard attacker steps `irecv`, `coerce`, and `isend` before the matching
honest `In` premise is consumed.

Alice computes `("g"^y)^x`, while Bob computes `("g"^x)^y`.  Both rule labels
contain the single DH normal form `sharedKey`; consequently the final
membership checks are ordinary syntactic checks over normalized actions.
-/

namespace TamaleanDHExample.Trace

open TamaleanCore
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory

private abbrev Term := protocolSig.GTerm

private def A : Term := .const "A"
private def B : Term := .const "B"
private def skA : Term := .fresh 0
private def skB : Term := .fresh 1
private def ridA : Term := .fresh 2
private def ridB : Term := .fresh 3
private def x : Term := .fresh 4
private def y : Term := .fresh 5

private def app1 (f : protocolSig.FunSym) (a : Term) : Term := .func f [a]
private def app2 (f : protocolSig.FunSym) (a b : Term) : Term := .func f [a, b]
private def exp (a b : Term) : Term := app2 .exp a b
private def pair (a b : Term) : Term := app2 .pair a b
private def sign (m k : Term) : Term := app2 .sign m k
private def pk (k : Term) : Term := app1 .pk k
private def format (a b c d e : Term) : Term := .func .format [a, b, c, d, e]

private def gx : Term := exp (.const "g") x
private def gy : Term := exp (.const "g") y
private def sharedKey : Term := exp gx y
private def agreementData : Term := pair A (pair B sharedKey)

private def bobMessage : Term := format (.const "0") B A gx gy
private def bobSignature : Term := sign bobMessage skB
private def aliceMessage : Term := format (.const "1") A B gy gx
private def aliceSignature : Term := sign aliceMessage skA

private def skAF : GFact protocolSig := .ProtoFact .Sk [A, skA]
private def pubkAF : GFact protocolSig := .ProtoFact .Pubk [A, pk skA]
private def skBF : GFact protocolSig := .ProtoFact .Sk [B, skB]
private def pubkBF : GFact protocolSig := .ProtoFact .Pubk [B, pk skB]
private def setupAF : GFact protocolSig :=
  .ProtoFact .Setup_Alice [ridA, A, B, skA, skB]
private def setupBF : GFact protocolSig :=
  .ProtoFact .Setup_Bob [ridB, B, A, skB, skA]
private def stA1F : GFact protocolSig :=
  .ProtoFact .St_Alice_1 [ridA, A, B, skA, skB, x]
private def stA2F : GFact protocolSig :=
  .ProtoFact .St_Alice_2 [ridA, A, B, skA, skB, x, gy]
private def stB1F : GFact protocolSig :=
  .ProtoFact .St_Bob_1 [ridB, B, A, skB, skA, y, gx]
private def stB2F : GFact protocolSig :=
  .ProtoFact .St_Bob_2 [ridB, B, A, skB, skA, y, gx]

private def persistentKeys : Finset (GFact protocolSig) :=
  {skAF, pubkAF, skBF, pubkBF}

/-- A positional valuation, matching the frontend's first-occurrence ordering. -/
private def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

private def mkStep (r : GLawfulProtocolRule protocolSig)
    (v : protocolSig.TermValuation) : GStep protocolSig where
  lawfulRule := r
  valuation := v
  theory := registry.theory

/- Key registration, session setup, and Alice's first message. -/
private def s01 := mkStep (AttackerRules.fr protocolSig) (vals [skA])
private def s02 := mkStep Register_key (vals [skA, A])
private def s03 := mkStep (AttackerRules.fr protocolSig) (vals [skB])
private def s04 := mkStep Register_key (vals [skB, B])
private def s05 := mkStep (AttackerRules.fr protocolSig) (vals [ridA])
private def s06 := mkStep Alice_init (vals [ridA, A, skA, B, skB])
private def s07 := mkStep (AttackerRules.fr protocolSig) (vals [ridB])
private def s08 := mkStep Bob_init (vals [ridB, B, skB, A, skA])
private def s09 := mkStep (AttackerRules.fr protocolSig) (vals [x])
private def s10 := mkStep Alice_send (vals [ridA, A, B, skA, skB, x])

/- Relay Alice's public DH value to Bob. -/
private def s11 := mkStep (AttackerRules.irecv protocolSig) (vals [gx])
private def s12 := mkStep (AttackerRules.coerce protocolSig) (vals [gx])
private def s13 := mkStep (AttackerRules.isend protocolSig) (vals [gx])

/- Bob chooses `y`, receives `g^x`, and sends his signed response. -/
private def s14 := mkStep (AttackerRules.fr protocolSig) (vals [y])
private def s15 := mkStep Bob_recvAndSend
  (vals [ridB, B, A, skB, skA, y, gx])

/- Relay Bob's signed response to Alice. -/
private def s16 := mkStep (AttackerRules.irecv protocolSig) (vals [bobSignature])
private def s17 := mkStep (AttackerRules.coerce protocolSig) (vals [bobSignature])
private def s18 := mkStep (AttackerRules.isend protocolSig) (vals [bobSignature])

/- Alice accepts Bob's response, commits, and sends her signed confirmation. -/
private def s19 := mkStep Alice_recvAndSend
  (vals [ridA, A, B, skA, skB, x, gy])

/- Relay Alice's confirmation to Bob, who then commits. -/
private def s20 := mkStep (AttackerRules.irecv protocolSig) (vals [aliceSignature])
private def s21 := mkStep (AttackerRules.coerce protocolSig) (vals [aliceSignature])
private def s22 := mkStep (AttackerRules.isend protocolSig) (vals [aliceSignature])
private def s23 := mkStep Bob_recv
  (vals [ridB, B, A, skB, skA, y, gx])

/- Intermediate states.  The public-key `Out` facts are harmless and remain
linear; the three relayed protocol messages accumulate as persistent attacker
knowledge. -/
private def st00 : GState protocolSig := initialState
private def st01 : GState protocolSig := ⟨{.Fr skA}, ∅⟩
private def st02 : GState protocolSig :=
  ⟨{.Out (pk skA)}, {skAF, pubkAF}⟩
private def st03 : GState protocolSig :=
  ⟨{.Out (pk skA), .Fr skB}, {skAF, pubkAF}⟩
private def st04 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB)}, persistentKeys⟩
private def st05 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), .Fr ridA}, persistentKeys⟩
private def st06 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupAF}, persistentKeys⟩
private def st07 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupAF, .Fr ridB}, persistentKeys⟩
private def st08 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupAF, setupBF}, persistentKeys⟩
private def st09 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupAF, setupBF, .Fr x}, persistentKeys⟩
private def st10 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupBF, stA1F, .Out gx}, persistentKeys⟩
private def st11 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupBF, stA1F}, persistentKeys ∪ {.KD gx}⟩
private def st12 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupBF, stA1F},
    persistentKeys ∪ {.KD gx, .KU gx}⟩
private def st13 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupBF, stA1F, .In gx},
    persistentKeys ∪ {.KD gx, .KU gx}⟩
private def st14 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), setupBF, stA1F, .In gx, .Fr y},
    persistentKeys ∪ {.KD gx, .KU gx}⟩
private def st15 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stA1F, stB1F, .Out bobSignature},
    persistentKeys ∪ {.KD gx, .KU gx}⟩
private def st16 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stA1F, stB1F},
    persistentKeys ∪ {.KD gx, .KU gx, .KD bobSignature}⟩
private def st17 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stA1F, stB1F},
    persistentKeys ∪ {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature}⟩
private def st18 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stA1F, stB1F, .In bobSignature},
    persistentKeys ∪ {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature}⟩
private def st19 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stB1F, stA2F, .Out aliceSignature},
    persistentKeys ∪ {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature}⟩
private def st20 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stB1F, stA2F},
    persistentKeys ∪
      {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature, .KD aliceSignature}⟩
private def st21 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stB1F, stA2F},
    persistentKeys ∪
      {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature,
       .KD aliceSignature, .KU aliceSignature}⟩
private def st22 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stB1F, stA2F, .In aliceSignature},
    persistentKeys ∪
      {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature,
       .KD aliceSignature, .KU aliceSignature}⟩
private def st23 : GState protocolSig :=
  ⟨{.Out (pk skA), .Out (pk skB), stA2F, stB2F},
    persistentKeys ∪
      {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature,
       .KD aliceSignature, .KU aliceSignature}⟩

/- Each transition is assembled with `GTransition.mk'`.  Membership selects an
actual registry rule; the remaining decidable obligations check side
conditions, persistent premises, and both concrete state equations. -/
private theorem t01 : GTransition registry st00 s01 st01 :=
  .mk' s01 ⟨0, ∅⟩ (by simp [s01, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t02 : GTransition registry st01 s02 st02 :=
  .mk' s02 ⟨0, ∅⟩ (by simp [s02, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t03 : GTransition registry st02 s03 st03 :=
  .mk' s03 st02 (by simp [s03, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t04 : GTransition registry st03 s04 st04 :=
  .mk' s04 ⟨{.Out (pk skA)}, {skAF, pubkAF}⟩
    (by simp [s04, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t05 : GTransition registry st04 s05 st05 :=
  .mk' s05 st04 (by simp [s05, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t06 : GTransition registry st05 s06 st06 :=
  .mk' s06 ⟨{.Out (pk skA), .Out (pk skB)}, persistentKeys⟩
    (by simp [s06, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t07 : GTransition registry st06 s07 st07 :=
  .mk' s07 st06 (by simp [s07, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t08 : GTransition registry st07 s08 st08 :=
  .mk' s08 ⟨{.Out (pk skA), .Out (pk skB), setupAF}, persistentKeys⟩
    (by simp [s08, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t09 : GTransition registry st08 s09 st09 :=
  .mk' s09 st08 (by simp [s09, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t10 : GTransition registry st09 s10 st10 :=
  .mk' s10 ⟨{.Out (pk skA), .Out (pk skB), setupBF}, persistentKeys⟩
    (by simp [s10, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t11 : GTransition registry st10 s11 st11 :=
  .mk' s11 ⟨{.Out (pk skA), .Out (pk skB), setupBF, stA1F}, persistentKeys⟩
    (by simp [s11, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t12 : GTransition registry st11 s12 st12 :=
  .mk' s12 st11 (by simp [s12, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t13 : GTransition registry st12 s13 st13 :=
  .mk' s13 st12 (by simp [s13, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t14 : GTransition registry st13 s14 st14 :=
  .mk' s14 st13 (by simp [s14, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t15 : GTransition registry st14 s15 st15 :=
  .mk' s15 ⟨{.Out (pk skA), .Out (pk skB), stA1F},
      persistentKeys ∪ {.KD gx, .KU gx}⟩
    (by simp [s15, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t16 : GTransition registry st15 s16 st16 :=
  .mk' s16 ⟨{.Out (pk skA), .Out (pk skB), stA1F, stB1F},
      persistentKeys ∪ {.KD gx, .KU gx}⟩
    (by simp [s16, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t17 : GTransition registry st16 s17 st17 :=
  .mk' s17 st16 (by simp [s17, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t18 : GTransition registry st17 s18 st18 :=
  .mk' s18 st17 (by simp [s18, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t19 : GTransition registry st18 s19 st19 :=
  .mk' s19 ⟨{.Out (pk skA), .Out (pk skB), stB1F},
      persistentKeys ∪ {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature}⟩
    (by simp [s19, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t20 : GTransition registry st19 s20 st20 :=
  .mk' s20 ⟨{.Out (pk skA), .Out (pk skB), stB1F, stA2F},
      persistentKeys ∪ {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature}⟩
    (by simp [s20, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t21 : GTransition registry st20 s21 st21 :=
  .mk' s21 st20 (by simp [s21, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t22 : GTransition registry st21 s22 st22 :=
  .mk' s22 st21 (by simp [s22, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)
private theorem t23 : GTransition registry st22 s23 st23 :=
  .mk' s23 ⟨{.Out (pk skA), .Out (pk skB), stA2F},
      persistentKeys ∪
        {.KD gx, .KU gx, .KD bobSignature, .KU bobSignature,
         .KD aliceSignature, .KU aliceSignature}⟩
    (by simp [s23, mkStep, registry, defaultAttackerRules])
    rfl (by decide) (by decide) (by decide) (by decide)

/-- The complete honest execution. -/
def honestTrace : GDetailedTrace protocolSig :=
  [s01, s02, s03, s04, s05, s06, s07, s08, s09, s10, s11, s12,
   s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23]

/-- Every step above is an actual transition of the translated registry. -/
theorem honestTrace_traces : registry.DetailedTraces honestTrace :=
  ⟨st23,
    .ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
      (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext (.ext
        (.refl _) t01) t02) t03) t04) t05) t06) t07) t08) t09) t10) t11)
        t12) t13) t14) t15) t16) t17) t18) t19) t20) t21) t22) t23⟩

/-- The six generated names are pairwise distinct, so the witness is a valid
Tamarin-style trace. -/
theorem honestTrace_freshUnique : honestTrace.FreshUnique :=
  GDetailedTrace.freshUnique_of_occ (by decide)

/-- Both commits on one key occur in the honest trace itself. -/
theorem honestTrace_commits :
    ∃ (i j : Nat) (a b k : Term),
      registry.actionAtIdx honestTrace
        (.ProtoAction .Commit [.const "R", .const "I", pair a (pair b k)]) i ∧
      registry.actionAtIdx honestTrace
        (.ProtoAction .Commit [.const "I", .const "R", pair a (pair b k)]) j := by
  refine ⟨22, 18, A, B, sharedKey, ?_, ?_⟩
  · unfold GRuleRegistry.actionAtIdx GDetailedTrace.actionAtIdx
    exact ⟨by decide, by decide⟩
  · unfold GRuleRegistry.actionAtIdx GDetailedTrace.actionAtIdx
    exact ⟨by decide, by decide⟩

/-- The upstream `exec` property over the base model, proved by the concrete trace above.
`Modulo.exec` carries it to `DH.registry` (the whole upstream theory). -/
theorem exec :
    registry.existsTrace (fun dt =>
      ∃ (i j : Nat) (a b k : Term),
        registry.actionAtIdx dt
          (.ProtoAction .Commit [.const "R", .const "I", pair a (pair b k)]) i ∧
        registry.actionAtIdx dt
          (.ProtoAction .Commit [.const "I", .const "R", pair a (pair b k)]) j) :=
  ⟨honestTrace, honestTrace_traces, honestTrace_freshUnique, honestTrace_commits⟩

end TamaleanDHExample.Trace
