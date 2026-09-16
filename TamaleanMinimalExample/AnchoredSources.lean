import TamaleanCore.DerivedSources
import TamaleanCore.Anchoring
import TamaleanMinimalExample.NonceSecrecy

/-!
# Output-anchored (Tamarin-precise) sources for MinimalPSK

This discharges the framework's `SelfAnchored` obligation for the protocol's two ciphertexts, so
the generic `anchoredReceived_sound` yields the lean `KD(t) ⟸ [Out t]` source with **no**
deconstruct branches — the machine-checked replacement for the hand-written
`firstCiphertext_KD_source_Out` and its bespoke `ExtractionPath` machinery.

The argument is the one Tamarin makes.  `SelfAnchored` is stated over `Extractable` — the attacker's
deconstruction chain — not over subterm containment, and that is exactly what makes it hold
here: `b2Send` outputs `senc(⟨'2', h(n)⟩, psk)` whose `n` is attacker-supplied, so a ciphertext
may well *occur* inside a reachable output.  It is never *reachable*, because `h(n)` matches no
destructor carrier.  Under plain containment neither ciphertext would be self-anchored at all.
-/

namespace TamaleanMinimalExample.AnchoredSources

open TamaleanCore TamaleanCore.DerivedSources TamaleanCore.Refutation.Checker
  TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.NonceSecrecy TamaleanMinimalExample.Properties

/-! ## The protocol's extraction moves -/

/-- MinimalPSK's three destructor axioms give exactly three extraction moves: the two pair
projections, and `sdec`'s *message* part.  Note what is absent — no move reaches inside a
hash, and none reaches an encryption **key**. -/
theorem extractStep_cases {o mid : Term} (h : ExtractStep registry o mid) :
    (∃ a b, o = pairT a b ∧ (mid = a ∨ mid = b)) ∨ (∃ m key, o = sencT m key ∧ mid = m) := by
  obtain ⟨ax, hax, carrier, tv, hfilter, ho, hmid⟩ :=
    ExtractStep.axiom_inversion (registry := registry) (axioms := axioms)
      (ps := protocolRules) rfl (by decide) h
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl
  · -- `fst(⟨x,y⟩) → x`
    obtain rfl : carrier = pairP (mv 0) (mv 1) := by
      simp only [show fstAxiom.rule.args.filter (fstAxiom.rule.rhs.occursIn ·)
        = [pairP (mv 0) (mv 1)] from rfl, List.cons.injEq, and_true] at hfilter
      exact hfilter.symm
    exact Or.inl ⟨tv ⟨0⟩, tv ⟨1⟩, by simpa [pairT, pairP, mv, GTermPattern.eval] using ho,
      Or.inl (by simpa [fstAxiom, mv, GTermPattern.eval] using hmid)⟩
  · -- `snd(⟨x,y⟩) → y`
    obtain rfl : carrier = pairP (mv 0) (mv 1) := by
      simp only [show sndAxiom.rule.args.filter (sndAxiom.rule.rhs.occursIn ·)
        = [pairP (mv 0) (mv 1)] from rfl, List.cons.injEq, and_true] at hfilter
      exact hfilter.symm
    exact Or.inl ⟨tv ⟨0⟩, tv ⟨1⟩, by simpa [pairT, pairP, mv, GTermPattern.eval] using ho,
      Or.inr (by simpa [sndAxiom, mv, GTermPattern.eval] using hmid)⟩
  · -- `sdec(senc(m,k),k) → m`: the carrier is the ciphertext, the key is not exposed
    obtain rfl : carrier = sencP (mv 0) (mv 1) := by
      simp only [show sdecAxiom.rule.args.filter (sdecAxiom.rule.rhs.occursIn ·)
        = [sencP (mv 0) (mv 1)] from rfl, List.cons.injEq, and_true] at hfilter
      exact hfilter.symm
    exact Or.inr ⟨tv ⟨0⟩, tv ⟨1⟩, by simpa [sencT, sencP, mv, GTermPattern.eval] using ho,
      by simpa [sdecAxiom, mv, GTermPattern.eval] using hmid⟩

/-- A fresh atom is an extraction dead end: every carrier is `pair`- or `senc`-headed. -/
theorem no_extractStep_fresh {n mid : Term} (hn : n.IsFresh) : ¬ ExtractStep registry n mid := by
  intro h
  rcases extractStep_cases h with ⟨a, b, hab, _⟩ | ⟨m, key, hmk, _⟩
  · exact hn.not_func .pair [a, b] hab
  · exact hn.not_func .senc [m, key] hmk

/-- A constant is an extraction dead end. -/
theorem no_extractStep_const {c : String} {mid : Term} :
    ¬ ExtractStep registry (.const c) mid := by
  intro h
  rcases extractStep_cases h with ⟨a, b, hab, _⟩ | ⟨m, key, hmk, _⟩
  · simp [pairT] at hab
  · simp [sencT] at hmk

/-- A hash is an extraction dead end — **the** reason the ciphertexts are self-anchored. -/
theorem no_extractStep_hash {t : Term} {mid : Term} : ¬ ExtractStep registry (hashT t) mid := by
  intro h
  rcases extractStep_cases h with ⟨a, b, hab, _⟩ | ⟨m, key, hmk, _⟩
  · simp [hashT, pairT] at hab
  · simp [hashT, sencT] at hmk

/-! ## What the attacker can reach in each protocol output -/

/-- Everything reachable in the honest first message `senc(⟨'1', n⟩, psk)` with `n` fresh. -/
theorem firstMsg_extractables {n psk c : Term} (hn : n.IsFresh)
    (h : Extractable registry (sencT (pairT (.const "1") n) psk) c) :
    c = sencT (pairT (.const "1") n) psk ∨ c = pairT (.const "1") n ∨
      c = .const "1" ∨ c = n := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · rcases extractStep_cases hstep with ⟨a, b, hab, _⟩ | ⟨m, key, hmk, hmid⟩
        · simp [sencT, pairT] at hab
        · simp only [sencT, GTerm.func.injEq, List.cons.injEq] at hmk
          exact Or.inr (Or.inl (by rw [hmid, ← hmk.2.1]))
      · rcases extractStep_cases hstep with ⟨a, b, hab, hmid⟩ | ⟨m, key, hmk, _⟩
        · simp only [pairT, GTerm.func.injEq, List.cons.injEq] at hab
          rcases hmid with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hab.2.1.symm))
          · exact Or.inr (Or.inr (Or.inr hab.2.2.1.symm))
        · simp [pairT, sencT] at hmk
      · exact absurd hstep no_extractStep_const
      · exact absurd hstep (no_extractStep_fresh hn)

/-- Everything reachable in the honest second message `senc(⟨'2', h(t)⟩, psk)`.  The payload
`t` is arbitrary — attacker-supplied, even — and that costs nothing: the chain stops at the
hash. -/
theorem secondMsg_extractables {t psk c : Term}
    (h : Extractable registry (sencT (pairT (.const "2") (hashT t)) psk) c) :
    c = sencT (pairT (.const "2") (hashT t)) psk ∨ c = pairT (.const "2") (hashT t) ∨
      c = .const "2" ∨ c = hashT t := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · rcases extractStep_cases hstep with ⟨a, b, hab, _⟩ | ⟨m, key, hmk, hmid⟩
        · simp [sencT, pairT] at hab
        · simp only [sencT, GTerm.func.injEq, List.cons.injEq] at hmk
          exact Or.inr (Or.inl (by rw [hmid, ← hmk.2.1]))
      · rcases extractStep_cases hstep with ⟨a, b, hab, hmid⟩ | ⟨m, key, hmk, _⟩
        · simp only [pairT, GTerm.func.injEq, List.cons.injEq] at hab
          rcases hmid with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl hab.2.1.symm))
          · exact Or.inr (Or.inr (Or.inr hab.2.2.1.symm))
        · simp [pairT, sencT] at hmk
      · exact absurd hstep no_extractStep_const
      · exact absurd hstep no_extractStep_hash

/-- Everything reachable in a compromised PSK: nothing but the key itself. -/
theorem revealed_extractables {k c : Term} (hk : k.IsFresh)
    (h : Extractable registry k c) : c = k := by
  induction h with
  | refl => rfl
  | step _ hstep ih => rw [ih] at hstep; exact absurd hstep (no_extractStep_fresh hk)

/-! ## Self-anchoring of the two ciphertexts -/

/-- The shape of every reachable output, packaged for the self-anchoring proofs. -/
private theorem out_shape {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {b : Nat} {o : Term}
    (hOut : ReachableFactBefore registry dt b (GFact.Out o)) :
    (∃ k, k.IsFresh ∧ o = k) ∨
    (∃ n psk, n.IsFresh ∧ o = sencT (pairT (.const "1") n) psk) ∨
    (∃ t psk, o = sencT (pairT (.const "2") (hashT t)) psk) := by
  obtain ⟨i, _hi, state, hpre, hmem⟩ := hOut
  obtain ⟨p, hp, _hpi, hconcl, hrule, hside⟩ := fact_origin hpre hmem
  have htheory := registry.step_theory htr hp
  rcases out_only_revealPsk_i1Send_b2Send hrule htheory hconcl with
      ⟨hreveal, hkey⟩ | ⟨hi1, hcarrier⟩ | ⟨_hb2, hcarrier⟩
  · exact Or.inl ⟨_, revealPsk_key_isFresh htr hp hreveal, hkey.symm⟩
  · refine Or.inr (Or.inl ⟨_, _, ?_, hcarrier.symm⟩)
    have h := hside (GTermCondition.isFresh (mv 4)) (by rw [hi1]; simp [i1Send, i1SendRule, mv])
    simpa [GTermCondition.evalT, GTermCondition.eval, htheory,
      registry_theory, mv] using h
  · exact Or.inr (Or.inr ⟨_, _, hcarrier.symm⟩)

/-- **The first ciphertext is self-anchored.**  No reachable output exposes it to the attacker
except by being it. -/
theorem firstCipher_selfAnchored {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "1") s) k) := by
  intro tv b o hOut hchain
  rw [show (sencP (pairP (constP "1") s) k).eval tv
      = sencT (pairT (.const "1") (s.eval tv)) (k.eval tv) from rfl] at hchain ⊢
  rcases out_shape htr hOut with ⟨key, hkfresh, rfl⟩ | ⟨n, psk, hn, rfl⟩ | ⟨t, psk, rfl⟩
  · exact absurd (revealed_extractables hkfresh hchain).symm (hkfresh.not_func _ _)
  · rcases firstMsg_extractables hn hchain with heq | heq | heq | heq
    · exact heq.symm
    · simp [sencT, pairT] at heq
    · simp [sencT] at heq
    · exact absurd heq.symm (hn.not_func _ _)
  · rcases secondMsg_extractables hchain with heq | heq | heq | heq
    · exact heq.symm
    · simp [sencT, pairT, hashT] at heq
    · simp [sencT] at heq
    · simp [sencT, hashT] at heq

/-- **The second ciphertext is self-anchored**, by the same argument. -/
theorem secondCipher_selfAnchored {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "2") (hashP s)) k) := by
  intro tv b o hOut hchain
  rw [show (sencP (pairP (constP "2") (hashP s)) k).eval tv
      = sencT (pairT (.const "2") (hashT (s.eval tv))) (k.eval tv) from rfl] at hchain ⊢
  rcases out_shape htr hOut with ⟨key, hkfresh, rfl⟩ | ⟨n, psk, hn, rfl⟩ | ⟨t, psk, rfl⟩
  · exact absurd (revealed_extractables hkfresh hchain).symm (hkfresh.not_func _ _)
  · rcases firstMsg_extractables hn hchain with heq | heq | heq | heq
    · exact heq.symm
    · simp [sencT, pairT, hashT] at heq
    · simp [sencT] at heq
    · exact absurd heq.symm (hn.not_func _ _)
  · rcases secondMsg_extractables hchain with heq | heq | heq | heq
    · exact heq.symm
    · simp [sencT, pairT, hashT] at heq
    · simp [sencT] at heq
    · simp [sencT, hashT] at heq

/-! ## The anchored source, derived -/

/-- `KD(senc(⟨'1',s⟩,k))` is sourced by `[Out …]` **alone** — the generic
`anchoredReceived_sound` instantiated at the proved self-anchoring.  This is the source Tamarin
computes, obtained here with no protocol-specific source machinery. -/
theorem firstCipher_anchored (s k : protocolSig.GTermPattern) :
    ∀ {dt : GDetailedTrace protocolSig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {ctx : Ctx protocolSig} {cases : List (FactSourceCase protocolSig)},
      (some [{ description := "received (anchored)",
               ingredientFacts := [.Out (sencP (pairP (constP "1") s) k)] }] :
        Option (List (FactSourceCase protocolSig))) = some cases →
    ∀ {querySlot : TimeMetaId},
      Constraint.factInState (.KD (sencP (pairP (constP "1") s) k)) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  intro dt htr hfu
  exact anchoredReceived_sound registry
    ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩ (by decide) _ htr hfu
    (firstCipher_selfAnchored htr s k)


/-! ## The same self-anchoring, decided

The hand proofs above walk MinimalPSK's extraction chains explicitly.  The generic
`TamaleanCore.Anchoring` check does that walk *as a computation* over the registry; all the
protocol has to supply is its sorting fact — the `AtomicOracle` — which here is one lemma: a
registered PSK is a fresh name. -/

open TamaleanCore.Anchoring in
/-- The protocol's atomicity flags: a metavariable is an atom when the rule side-conditions it
fresh, or when it sits in the key slot of a `psk` premise. -/
def atomicMeta (R : GProtocolRule protocolSig) (x : TermMetaId) : Bool :=
  R.sideConditions.any (fun c => match c with
    | .isFresh (.metaVar y) => decide (y = x)
    | _ => false)
  || R.premises.any (fun fp => match fp with
    | .ProtoFact .Psk [_, _, .metaVar y] => decide (y = x)
    | _ => false)

/-- **The protocol's sorting fact.**  Every `psk` fact reachable in a trace carries a fresh key,
because `registerPsk` is its only producer and it consumes an `Fr`. -/
theorem psk_key_isFresh {dt : GDetailedTrace protocolSig} {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {A B k : Term}
    (h : GFact.ProtoFact Fact.Psk [A, B, k] ∈ state) : k.IsFresh := by
  obtain ⟨q, hq, hqi, hconcl, hqrule, hqside⟩ := fact_origin hpre h
  have hqTake : q < (dt.take i).length := by simp; omega
  have hqtheory : dt[q].theory = registry.theory := by
    have hstep := hpre.step_theory (dt.take i)[q] (List.getElem_mem hqTake)
    simpa [List.getElem_take] using hstep
  obtain ⟨hregister, hkey⟩ := psk_only_registerPsk hqrule hqtheory hconcl
  have hfresh := hqside (GTermCondition.isFresh (mv 0))
    (by rw [hregister]; simp [registerPsk, registerPskRule, mv])
  simpa [GTermCondition.evalT, GTermCondition.eval, hqtheory,
    registry_theory, mv, hkey] using hfresh

open TamaleanCore.Anchoring in
/-- The oracle discharged: a flagged metavariable never holds a compound term. -/
theorem atomicMeta_oracle {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) : AtomicOracle registry atomicMeta dt := by
  intro p hp _hrule x hx g gargs hcontra
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  have htheory := htrans.theory_eq
  rw [atomicMeta, Bool.or_eq_true] at hx
  rcases hx with hside | hprem
  · -- an `isFresh` side condition pins it directly
    obtain ⟨c, hc, hcx⟩ := List.any_eq_true.mp hside
    rcases c with p' | p'
    · rcases p' with y | _ | _
      · simp only [decide_eq_true_eq] at hcx
        subst hcx
        have := htrans.side _ hc
        rw [GTermCondition.evalT, htheory, registry_theory,
          GTermPattern.eval, hcontra] at this
        exact this
      · simp at hcx
      · simp at hcx
    · simp at hcx
  · -- a `psk` premise pins it through the registration invariant
    obtain ⟨fp, hfp, hfpx⟩ := List.any_eq_true.mp hprem
    rcases fp with _ | _ | _ | _ | _ | ⟨s, args⟩
    case ProtoFact =>
      rcases s with _ | _ | _ | _ | _
      case Psk =>
        rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨cc, _ | ⟨d, rest⟩⟩⟩⟩ <;>
          first
            | simp at hfpx
            | (rcases cc with y | _ | _ <;> [skip; simp at hfpx; simp at hfpx]
               simp only [decide_eq_true_eq] at hfpx
               subst hfpx
               have hmem : GFact.ProtoFact Fact.Psk
                   [a.eval (dt[p]'hp).valuation, b.eval (dt[p]'hp).valuation,
                    (dt[p]'hp).valuation y] ∈ state0 := by
                 apply htrans.premise_avail
                 rw [GStep.mem_premise]
                 exact ⟨.ProtoFact .Psk [a, b, .metaVar y], hfp, by
                   simp [GFactPattern.evalT, GFactPattern.eval, htheory,
                     registry_theory, GTermPattern.eval]⟩
               have := psk_key_isFresh hpre0 hmem
               rw [hcontra] at this
               exact this)
      all_goals simp at hfpx
    all_goals simp at hfpx

open TamaleanCore.Anchoring in
/-- The registry walk accepts every `Out` conclusion for the `senc` head — a single `decide`
that covers **both** ciphertexts, since the check depends only on the queried head symbol. -/
theorem senc_outputs_safe :
    outputsSafe registry axioms atomicMeta Fun.senc = true := by decide

open TamaleanCore.Anchoring in
/-- `firstCipher_selfAnchored`, obtained from the decision procedure instead of by hand. -/
theorem firstCipher_selfAnchored_decided {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "1") s) k) :=
  selfAnchored_of_outputsSafe rfl (by decide) (by decide) (atomicMeta_oracle htr) senc_outputs_safe

open TamaleanCore.Anchoring in
/-- `secondCipher_selfAnchored`, likewise — same check, no extra work. -/
theorem secondCipher_selfAnchored_decided {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "2") (hashP s)) k) :=
  selfAnchored_of_outputsSafe rfl (by decide) (by decide) (atomicMeta_oracle htr) senc_outputs_safe

/-! ### The check is not vacuous

`senc` passes, but `pair` and `hash` do not — and rightly so: `sdec` exposes the payload pair of
either output, and `snd` then exposes `h(n)`.  Dropping the PSK sorting fact fails too, since
`revealPsk`'s bare `Out(?2)` becomes an unbounded wildcard.  So each ingredient is load-bearing. -/

section Regression
open TamaleanCore.Anchoring

example : outputsSafe registry axioms atomicMeta Fun.pair = false := by decide
example : outputsSafe registry axioms atomicMeta Fun.h = false := by decide
example : outputsSafe registry axioms
    (fun R x => R.sideConditions.any (fun c => match c with
      | .isFresh (.metaVar y) => decide (y = x) | _ => false)) Fun.senc = false := by decide

end Regression

#print axioms firstCipher_selfAnchored_decided
#print axioms secondCipher_selfAnchored_decided

#print axioms firstCipher_selfAnchored
#print axioms secondCipher_selfAnchored
#print axioms firstCipher_anchored

end TamaleanMinimalExample.AnchoredSources
