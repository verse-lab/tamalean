module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Normalized.TraceReplay
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Normalized.TraceReplay

/-!
# Deconstruction below the root

Tamarin gives an equation a deconstruction rule for every function application on the way from
its left-hand side's root to the right-hand side (`destructionRules` in
`lib/theory/src/Theory/Tools/IntruderRules.hs`), and then drops the redundant ones.  Two small
files, each checked against the rule list Tamarin 1.10 shows for it:

* `deep.spthy` — `dec(enc(g(x), k), k) = x`, whose right-hand side sits two levels below the
  argument carrying it.  The attacker gets Tamarin's `d_0_dec` and `d_0_0_dec_enc`.  With the
  second one he learns `~s` from `g(~s)` and `~k`, so `secret_reachable` holds, by a nine-step
  witness, and `secret` is false, as Tamarin finds.  An attacker with the outermost rule only
  cannot decrypt anything here: no protocol rule sends an `enc(…)`;
* `destructions.spthy` — a right-hand side in two arguments, a walk that meets the right-hand
  side as a sibling, a right-hand side that is an argument, rules two equations share, and a
  rule another one makes redundant.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy.DeepDestructors

open Tamalean.Metatheory Tamalean.Engine

tamarin_theory_file "spthy/deep.spthy"

namespace Deep

/-- The attacker's deconstruction rules: implicit pairing's projections, then Tamarin's `d_0_dec`
and `d_0_0_dec_enc`. -/
example : (registry.rules.filter ("kd_".toList.isPrefixOf ·.rule.name.toList)).map (toString ·.rule) =
    ["kd_fst: [KD(pair(?0, ?1))] --[]-> [KD(?0)]",
     "kd_snd: [KD(pair(?0, ?1))] --[]-> [KD(?1)]",
     "kd_dec: [KD(enc(g(?0), ?1)), KU(?1)] --[]-> [KD(?0)]",
     "kd_0_0_dec_enc: [KD(g(?0)), KU(?1), KU(?1)] --[]-> [KD(?0)]"] := by decide +kernel

abbrev Term := protocolSig.GTerm

def s : Term := .fresh 0
def k : Term := .fresh 1

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- `kd_0_0_dec_enc`, the rule below the root of `dec`'s equation. -/
def kdDecEnc : GLawfulProtocolRule protocolSig :=
  ⟨AttackerRules.kdRule protocolSig decAxiom.rhs
      { name := "kd_0_0_dec_enc", carrier := .func Fun.g [.metaVar ⟨0⟩],
        keys := [.metaVar ⟨1⟩, .metaVar ⟨1⟩] },
    .attacker, by decide⟩

/-- **The attack**: `Setup` sends `g(~s)` and `~k`; the attacker receives both and applies
`kd_0_0_dec_enc` to `g(~s)` with the key `~k`. -/
def attack : List (GLawfulProtocolRule protocolSig × protocolSig.TermValuation) :=
  [(TextbookAttacker.fr protocolSig, vals [s]),
   (TextbookAttacker.fr protocolSig, vals [k]),
   (Setup, vals [s, k]),
   (AttackerRules.irecv protocolSig, vals [.func Fun.g [s]]),
   (AttackerRules.irecv protocolSig, vals [k]),
   (AttackerRules.coerce protocolSig, vals [k]),
   (kdDecEnc, vals [s, k]),
   (AttackerRules.coerce protocolSig, vals [s]),
   (AttackerRules.isend protocolSig, vals [s])]

/-- Every instance fires in turn, from the initial state. -/
theorem attack_replays : (registry.replay attack).isSome = true := by decide

/-- **`secret_reachable`**, which Tamarin verifies: `Secret(~s)` at step 2, `K(~s)` at step 8.
The reader states it as the model's statement, which its bridge takes to the textbook attacker,
to which the bridge one way takes the trace, one of the registry's attacker
(`TextbookAttacker.sat_of_sat`). -/
theorem secret_reachable : Lemmas.secret_reachable :=
  (model_sat_iff (by decide +kernel)).mpr <| TextbookAttacker.sat_of_sat (by decide)
    ⟨registry.traceOf attack, GRuleRegistry.replay_traces attack_replays,
      GDetailedTrace.freshUnique_of_occ (by decide), s, trivial, 2, 8,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- **`secret` is false**, as Tamarin finds: the trace of `secret_reachable` attacks it. -/
theorem secret_false : ¬ Lemmas.secret := by
  intro h
  obtain ⟨dt, htr, hfu, t, hok, i, j, hS, hK⟩ :=
    (ModuloTheory.sat_iff registry.textbook _).mp
      ((model_sat_iff (by decide +kernel)).mp secret_reachable)
  exact (ModuloTheory.holds_iff registry.textbook _).mp
    ((model_holds_iff (by decide +kernel)).mp h) dt htr hfu t hok i j
    ⟨hS, hK⟩

/-- So `certify` does not prove it. -/
example : True := by
  fail_if_success
    have : Lemmas.secret := by certify
  trivial

end Deep

tamarin_theory_file "spthy/destructions.spthy"

namespace Destructions

/-- `mc`'s right-hand side is in both arguments: a rule at the root for each, Tamarin's `d_0_mc`
and `d_1_mc`. -/
example : (AttackerRules.pathDestructions protocolSig mcAxiom).map
      (fun d => (d.name, d.carrier.toString, d.keys.map GTerm.toString)) =
    [("kd_0_mc", "c(?0, ?1)", ["h(?0)"]), ("kd_1_mc", "h(?0)", ["c(?0, ?1)"])] := by
  decide +kernel

/-- `idk`'s right-hand side is an argument: no rule. -/
example : (AttackerRules.kdRulesOf protocolSig ⟨idkAxiom, rfl⟩).length = 0 := by decide +kernel

/-- The attacker's deconstruction rules: Tamarin's seven, pairing's first, then the file's in
declaration order.  `sdec`'s rule is gone, since `leak`'s concludes the same from fewer premises.
Below `keyed`'s root are `mc`'s two rules; of two identical rules minimization keeps the later, so
here they carry `keyed`'s names (Tamarin's `d_0_0_keyed_c` and `d_1_0_keyed_c`), and in
Tamarin, which orders the equations alphabetically, `mc`'s. -/
example : (registry.rules.filter ("kd_".toList.isPrefixOf ·.rule.name.toList)).map (toString ·.rule) =
    ["kd_fst: [KD(pair(?0, ?1))] --[]-> [KD(?0)]",
     "kd_snd: [KD(pair(?0, ?1))] --[]-> [KD(?1)]",
     "kd_leak: [KD(senc(?0, ?1))] --[]-> [KD(?0)]",
     "kd_dup: [KD(c(?0, h(?0)))] --[]-> [KD(?0)]",
     "kd_keyed: [KD(c(c(?0, ?1), h(?0)))] --[]-> [KD(?0)]",
     "kd_0_0_keyed_c: [KD(c(?0, ?1)), KU(h(?0))] --[]-> [KD(?0)]",
     "kd_1_0_keyed_c: [KD(h(?0)), KU(c(?0, ?1))] --[]-> [KD(?0)]"] := by decide +kernel

end Destructions

end Tamalean.Test.Spthy.DeepDestructors
