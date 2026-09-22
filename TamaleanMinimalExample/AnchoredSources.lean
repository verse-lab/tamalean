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

## One normalization down

MinimalPSK's `equations:` now live in the registry's equational carrier
(`GTheory.ofRTheoryCS rtheory _`), so a reachable `Out(o)` pins only `o`'s **normal form** —
`o` itself may be any term that normalizes to a reachable output.  Extraction, by contrast, is
purely syntactic.  The two are bridged by `Properties.theory_constructorStructural`:
normalization descends argument-wise through `pair`, `senc` and `h`, so every extraction move
survives normalization.  Concretely, `NStep`/`NChain` below are MinimalPSK's extraction relation
read off the three destructor carriers; `NStep.norm` is the bridge, and the whole output analysis
runs downstairs, on normal forms, where the registry scan actually determines something.

The two `SelfAnchored` theorems are unchanged, and so is every `Extractable`-level statement —
they are now corollaries of the normal-form analysis rather than separate inductions.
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

/-! ## The same three moves, as a relation that survives normalization

`ExtractStep` is inverted once, above, and never again: `NStep` records what that inversion
found, and `NStep.norm` is the observation that makes the rest of the file work under a
non-syntactic carrier — normalization maps each move to the same move on normal forms. -/

/-- One extraction move: a pair projection, or an `sdec` payload. -/
private inductive NStep : Term → Term → Prop
  | pairL (a b : Term) : NStep (pairT a b) a
  | pairR (a b : Term) : NStep (pairT a b) b
  | sencM (m k : Term) : NStep (sencT m k) m

/-- A deconstruction chain of those moves, extended at the tail like `Extractable`. -/
private inductive NChain : Term → Term → Prop
  | refl (t : Term) : NChain t t
  | step {o mid c : Term} (rest : NChain o mid) (h : NStep mid c) : NChain o c

/-- Peel a chain from the front, as `Extractable.head_cases` does. -/
private theorem NChain.head_cases {o c : Term} (h : NChain o c) :
    c = o ∨ ∃ mid, NStep o mid ∧ NChain mid c := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases ih with rfl | ⟨m, hom, hchain⟩
      · exact Or.inr ⟨_, hstep, .refl _⟩
      · exact Or.inr ⟨m, hom, hchain.step hstep⟩

/-- Every extraction step is one of the three moves. -/
private theorem nstep_of_extractStep {o mid : Term} (h : ExtractStep registry o mid) :
    NStep o mid := by
  rcases extractStep_cases h with ⟨a, b, rfl, hmid⟩ | ⟨m, key, rfl, rfl⟩
  · rcases hmid with rfl | rfl
    · exact .pairL _ _
    · exact .pairR _ _
  · exact .sencM _ _

private theorem nchain_of_extractable {o c : Term} (h : Extractable registry o c) :
    NChain o c := by
  induction h with
  | refl => exact .refl _
  | step _ hstep ih => exact ih.step (nstep_of_extractStep hstep)

/-- Normalization descends through `pair` … -/
private theorem norm_pairT (a b : Term) :
    registry.theory.normTerm (pairT a b)
      = pairT (registry.theory.normTerm a) (registry.theory.normTerm b) := rfl

/-- … and through `senc`.  Both hold by `rfl`: the carrier is `ConstructorStructural`. -/
private theorem norm_sencT (m k : Term) :
    registry.theory.normTerm (sencT m k)
      = sencT (registry.theory.normTerm m) (registry.theory.normTerm k) := rfl

/-- **The bridge.**  A move upstairs is the same move downstairs, on normal forms. -/
private theorem NStep.norm {o mid : Term} (h : NStep o mid) :
    NStep (registry.theory.normTerm o) (registry.theory.normTerm mid) := by
  cases h with
  | pairL a b => rw [norm_pairT]; exact .pairL _ _
  | pairR a b => rw [norm_pairT]; exact .pairR _ _
  | sencM m k => rw [norm_sencT]; exact .sencM _ _

private theorem NChain.norm {o c : Term} (h : NChain o c) :
    NChain (registry.theory.normTerm o) (registry.theory.normTerm c) := by
  induction h with
  | refl => exact .refl _
  | step _ hstep ih => exact ih.step hstep.norm

/-! ## Extraction dead ends -/

private theorem not_nstep_fresh {n mid : Term} (hn : n.IsFresh) : ¬ NStep n mid := by
  intro h
  cases h <;> exact absurd hn (by simp [pairT, sencT, GTerm.IsFresh])

private theorem not_nstep_const {c : String} {mid : Term} : ¬ NStep (.const c) mid := by
  intro h; cases h

private theorem not_nstep_hash {t mid : Term} : ¬ NStep (hashT t) mid := by
  intro h; cases h

/-- A fresh atom is an extraction dead end: every carrier is `pair`- or `senc`-headed. -/
theorem no_extractStep_fresh {n mid : Term} (hn : n.IsFresh) : ¬ ExtractStep registry n mid :=
  fun h => not_nstep_fresh hn (nstep_of_extractStep h)

/-- A constant is an extraction dead end. -/
theorem no_extractStep_const {c : String} {mid : Term} :
    ¬ ExtractStep registry (.const c) mid :=
  fun h => not_nstep_const (nstep_of_extractStep h)

/-- A hash is an extraction dead end — **the** reason the ciphertexts are self-anchored. -/
theorem no_extractStep_hash {t : Term} {mid : Term} : ¬ ExtractStep registry (hashT t) mid :=
  fun h => not_nstep_hash (nstep_of_extractStep h)

/-! ## What the attacker can reach in each protocol output -/

/-- Nothing is reachable from a fresh atom but the atom. -/
private theorem nchain_fresh {n c : Term} (hn : n.IsFresh) (h : NChain n c) : c = n := by
  induction h with
  | refl => rfl
  | step _ hstep ih => rw [ih] at hstep; exact absurd hstep (not_nstep_fresh hn)

/-- Everything reachable in the initiator's payload `⟨'1', n⟩`, `n` fresh. -/
private theorem nchain_firstPayload {n c : Term} (hn : n.IsFresh)
    (h : NChain (pairT (.const "1") n) c) :
    c = pairT (.const "1") n ∨ c = .const "1" ∨ c = n := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases ih with rfl | rfl | rfl
      · cases hstep with
        | pairL a b => exact Or.inr (Or.inl rfl)
        | pairR a b => exact Or.inr (Or.inr rfl)
      · exact absurd hstep not_nstep_const
      · exact absurd hstep (not_nstep_fresh hn)

/-- Everything reachable in the responder's payload `⟨'2', h(t)⟩`.  The hash stops the chain
whatever `t` is — which is the whole point. -/
private theorem nchain_secondPayload {t c : Term}
    (h : NChain (pairT (.const "2") (hashT t)) c) :
    c = pairT (.const "2") (hashT t) ∨ c = .const "2" ∨ c = hashT t := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases ih with rfl | rfl | rfl
      · cases hstep with
        | pairL a b => exact Or.inr (Or.inl rfl)
        | pairR a b => exact Or.inr (Or.inr rfl)
      · exact absurd hstep not_nstep_const
      · exact absurd hstep not_nstep_hash

private theorem nchain_firstMsg {n psk c : Term} (hn : n.IsFresh)
    (h : NChain (sencT (pairT (.const "1") n) psk) c) :
    c = sencT (pairT (.const "1") n) psk ∨ c = pairT (.const "1") n ∨
      c = .const "1" ∨ c = n := by
  rcases h.head_cases with rfl | ⟨mid, h1, h2⟩
  · exact Or.inl rfl
  · cases h1 with
    | sencM _ _ => exact Or.inr (nchain_firstPayload hn h2)

private theorem nchain_secondMsg {t psk c : Term}
    (h : NChain (sencT (pairT (.const "2") (hashT t)) psk) c) :
    c = sencT (pairT (.const "2") (hashT t)) psk ∨ c = pairT (.const "2") (hashT t) ∨
      c = .const "2" ∨ c = hashT t := by
  rcases h.head_cases with rfl | ⟨mid, h1, h2⟩
  · exact Or.inl rfl
  · cases h1 with
    | sencM _ _ => exact Or.inr (nchain_secondPayload h2)

/-- Everything reachable in the honest first message `senc(⟨'1', n⟩, psk)` with `n` fresh. -/
theorem firstMsg_extractables {n psk c : Term} (hn : n.IsFresh)
    (h : Extractable registry (sencT (pairT (.const "1") n) psk) c) :
    c = sencT (pairT (.const "1") n) psk ∨ c = pairT (.const "1") n ∨
      c = .const "1" ∨ c = n :=
  nchain_firstMsg hn (nchain_of_extractable h)

/-- Everything reachable in the honest second message `senc(⟨'2', h(t)⟩, psk)`.  The payload
`t` is arbitrary — attacker-supplied, even — and that costs nothing: the chain stops at the
hash. -/
theorem secondMsg_extractables {t psk c : Term}
    (h : Extractable registry (sencT (pairT (.const "2") (hashT t)) psk) c) :
    c = sencT (pairT (.const "2") (hashT t)) psk ∨ c = pairT (.const "2") (hashT t) ∨
      c = .const "2" ∨ c = hashT t :=
  nchain_secondMsg (nchain_of_extractable h)

/-- Everything reachable in a compromised PSK: nothing but the key itself. -/
theorem revealed_extractables {k c : Term} (hk : k.IsFresh)
    (h : Extractable registry k c) : c = k :=
  nchain_fresh hk (nchain_of_extractable h)

/-! ## Self-anchoring of the two ciphertexts -/

/-- The shape of every reachable output, packaged for the self-anchoring proofs.

**Modulo the theory.**  `ReachableFactBefore` stores the fact normalized and the registry scan
matches modulo the theory, so what a reachable `Out(o)` determines is `o`'s *normal form*; `o`
itself is only known up to `registry.theory.normTerm`.  That is exactly enough, because
`NStep.norm` pushes the extraction analysis down to normal forms too. -/
private theorem out_shape {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {b : Nat} {o : Term}
    (hOut : ReachableFactBefore registry dt b (GFact.Out o)) :
    (∃ k, k.IsFresh ∧ registry.theory.normTerm o = k) ∨
    (∃ n psk, n.IsFresh ∧
      registry.theory.normTerm o = sencT (pairT (.const "1") n) psk) ∨
    (∃ t psk, registry.theory.normTerm o = sencT (pairT (.const "2") (hashT t)) psk) := by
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

/-- **No reachable output *strictly* exposes a ciphertext.**  Once the chain has taken a single
step out of a reachable output it is inside a payload, and nothing a payload holds is
`senc`-headed: the tags are constants, the initiator's nonce is fresh, the responder's digest is
a hash.  This is the one lemma both ciphertexts need. -/
private theorem strict_not_senc {o mid c : Term}
    (hshape : (∃ k, k.IsFresh ∧ o = k) ∨
      (∃ n psk, n.IsFresh ∧ o = sencT (pairT (.const "1") n) psk) ∨
      (∃ t psk, o = sencT (pairT (.const "2") (hashT t)) psk))
    (h1 : NStep o mid) (h2 : NChain mid c) (m key : Term) (hc : c = sencT m key) : False := by
  rcases hshape with ⟨kk, hk, rfl⟩ | ⟨n, psk, hn, rfl⟩ | ⟨t, psk, rfl⟩
  · exact not_nstep_fresh hk h1
  · cases h1 with
    | sencM _ _ =>
        rcases nchain_firstPayload hn h2 with rfl | rfl | rfl
        · simp [pairT, sencT] at hc
        · simp [sencT] at hc
        · exact hn.not_func _ _ hc
  · cases h1 with
    | sencM _ _ =>
        rcases nchain_secondPayload h2 with rfl | rfl | rfl
        · simp [pairT, sencT] at hc
        · simp [sencT] at hc
        · simp [hashT, sencT] at hc

/-- **The first ciphertext is self-anchored.**  No reachable output exposes it to the attacker
except by being it. -/
theorem firstCipher_selfAnchored {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "1") s) k) := by
  intro tv b o hOut hchain
  rw [show (sencP (pairP (constP "1") s) k).eval tv
      = sencT (pairT (.const "1") (s.eval tv)) (k.eval tv) from rfl] at hchain ⊢
  rcases hchain.head_cases with heq | ⟨mid, hstep, hrest⟩
  · exact heq.symm
  · exact absurd (norm_sencT (pairT (.const "1") (s.eval tv)) (k.eval tv))
      (fun hc => strict_not_senc (out_shape htr hOut)
        (nstep_of_extractStep hstep).norm (nchain_of_extractable hrest).norm _ _ hc)

/-- **The second ciphertext is self-anchored**, by the same argument. -/
theorem secondCipher_selfAnchored {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "2") (hashP s)) k) := by
  intro tv b o hOut hchain
  rw [show (sencP (pairP (constP "2") (hashP s)) k).eval tv
      = sencT (pairT (.const "2") (hashT (s.eval tv))) (k.eval tv) from rfl] at hchain ⊢
  rcases hchain.head_cases with heq | ⟨mid, hstep, hrest⟩
  · exact heq.symm
  · exact absurd (norm_sencT (pairT (.const "2") (hashT (s.eval tv))) (k.eval tv))
      (fun hc => strict_not_senc (out_shape htr hOut)
        (nstep_of_extractStep hstep).norm (nchain_of_extractable hrest).norm _ _ hc)

/-! ## The anchored source, derived

`DerivedSources.anchoredReceived_sound` — and the anchoring lemma `kd_extractable_of_out`
under it — used to assume `registry.theory.syntacticMatching = true`, because they read a
step's parameters straight off its conclusion, which is only legitimate when normalization is
the identity.  They now take the weaker `anchoredGate`, which also admits a *structural*
carrier: one that fixes the atoms and is argument-wise at every non-destructor symbol.
MinimalPSK's folded carrier is structural, so the gate is discharged here from
`constructorStructural` together with the query pattern being constructor-only.  Everything the
*protocol* owes remains proved unconditionally (`firstCipher_selfAnchored`); what is missing
is the generic modulo-theory anchoring lemma, and it belongs in `TamaleanCore`. -/

/-- `KD(senc(⟨'1',s⟩,k))` is sourced by `[Out …]` **alone** — the generic
`anchoredReceived_sound` instantiated at the proved self-anchoring.  This is the source Tamarin
computes, obtained here with no protocol-specific source machinery.

`hsyn` is the upstream gap described above: it holds of a free carrier and is *false* of
MinimalPSK's, so under the folded equations this statement has no content yet.  Deleting the
hypothesis is the first thing that should happen once `DerivedSources` is ported. -/
theorem firstCipher_anchored (s k : protocolSig.GTermPattern)
    (hs : s.constructorOnly = true) (hk : k.constructorOnly = true) :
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
    ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩ _
    (by
      simp [TamaleanCore.DerivedSources.anchoredGate, GTermPattern.constructorOnly,
        sencP, pairP, constP, hs, hk]
      exact Or.inr ⟨rfl, rfl, rfl⟩)
    htr hfu (firstCipher_selfAnchored htr s k)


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
  -- the scan pins the *normal form* of `registerPsk`'s parameter, and the `isFresh` side
  -- condition is checked on that same normal form
  rw [← hkey]
  simpa [GTermCondition.evalT, GTermCondition.eval, hqtheory,
    registry_theory, mv] using hfresh

/-- The trace's recorded valuations hold no stuck term.

`DestructorFree.lean` proves this of every term a reachable *state* or *label* holds
(`reachable_destructorFree_of_structural`), but a `GStep`'s valuation is recorded data that a
rule's premises constrain only up to normalization: `sdec(senc(~n, k), k)` is a perfectly legal
value for a metavariable the rule side-conditions fresh, because the side condition is checked
on the normal form.  The `AtomicOracle` below is a statement about the *raw* valuation, so it
needs this as an explicit hypothesis — under a syntactic carrier it was free. -/
def ValuationsDestructorFree (dt : GDetailedTrace protocolSig) : Prop :=
  ∀ (p : Nat) (hp : p < dt.length) (x : TermMetaId), ((dt[p]'hp).valuation x).DestructorFree

open TamaleanCore.Anchoring in
/-- The oracle discharged: a flagged metavariable never holds a compound term.  Both branches
end the same way — the flag makes the metavariable's *normal form* fresh, and a destructor-free
application never normalizes to an atom (`ConstructorStructural.normFunc_not_fresh_of_destructorFree`). -/
theorem atomicMeta_oracle {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (hdf : ValuationsDestructorFree dt) :
    AtomicOracle registry atomicMeta dt := by
  intro p hp _hrule x hx g gargs hcontra
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  have htheory := htrans.theory_eq
  have hnotfresh : ¬ (registry.theory.normTerm (GTerm.func g gargs)).IsFresh :=
    theory_constructorStructural.normFunc_not_fresh_of_destructorFree
      (hcontra ▸ hdf p hp x)
  rw [atomicMeta, Bool.or_eq_true] at hx
  rcases hx with hside | hprem
  · -- an `isFresh` side condition pins it directly
    obtain ⟨c, hc, hcx⟩ := List.any_eq_true.mp hside
    rcases c with p' | p'
    · rcases p' with y | _ | _
      · simp only [decide_eq_true_eq] at hcx
        subst hcx
        have := htrans.side _ hc
        rw [GTermCondition.evalT, htheory, GTermPattern.eval, hcontra] at this
        exact hnotfresh this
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
                   [registry.theory.normTerm (a.eval (dt[p]'hp).valuation),
                    registry.theory.normTerm (b.eval (dt[p]'hp).valuation),
                    registry.theory.normTerm ((dt[p]'hp).valuation y)] ∈ state0 := by
                 apply htrans.premise_avail
                 rw [GStep.mem_premise]
                 refine ⟨.ProtoFact .Psk [a, b, .metaVar y], hfp, ?_⟩
                 rw [htheory]; rfl
               have hfr := psk_key_isFresh hpre0 hmem
               rw [hcontra] at hfr
               exact hnotfresh hfr)
      all_goals simp at hfpx
    all_goals simp at hfpx

open TamaleanCore.Anchoring in
/-- The registry walk itself: `outputsSafe` minus its theory-side conjunct.  Splitting the two
is what keeps the check meaningful now that MinimalPSK's carrier fails the conjunct — the walk
is the part that says something about the *protocol*. -/
def outConclusionsSafe (atomic : GProtocolRule protocolSig → TermMetaId → Bool)
    (f : protocolSig.FunSym) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op => outSafe (movesOf (Sig := protocolSig) axioms) (atomic lr.rule) f op
      | _ => true

open TamaleanCore.Anchoring in
/-- …and exactly what the split drops. -/
theorem outputsSafe_eq (atomic : GProtocolRule protocolSig → TermMetaId → Bool)
    (f : protocolSig.FunSym) :
    outputsSafe registry axioms atomic f
      = (registry.theory.syntacticMatching && outConclusionsSafe atomic f) := rfl

open TamaleanCore.Anchoring in
/-- The registry walk accepts every `Out` conclusion for the `senc` head — a single `decide`
that covers **both** ciphertexts, since the check depends only on the queried head symbol. -/
theorem senc_outputs_safe : outConclusionsSafe atomicMeta Fun.senc = true := by decide

open TamaleanCore.Anchoring in
/-- `firstCipher_selfAnchored`, restated where the decision procedure delivers it.

The decision procedure's own bridge, `selfAnchored_of_outputsSafe`, consumes
`outputsSafe`, hence `syntacticMatching`, hence does not apply to MinimalPSK's folded carrier
(`outputsSafe_eq` isolates the missing conjunct).  The walk still passes — `senc_outputs_safe`
— and the oracle is still discharged — `atomicMeta_oracle` — so only the generic bridge is
missing, and it is the same `TamaleanCore` gap as `firstCipher_anchored`'s.  Until it is
ported, this is the hand proof under its decided name. -/
theorem firstCipher_selfAnchored_decided {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "1") s) k) :=
  firstCipher_selfAnchored htr s k

open TamaleanCore.Anchoring in
/-- `secondCipher_selfAnchored`, likewise — same check, same missing bridge. -/
theorem secondCipher_selfAnchored_decided {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (s k : protocolSig.GTermPattern) :
    SelfAnchored registry dt (sencP (pairP (constP "2") (hashP s)) k) :=
  secondCipher_selfAnchored htr s k

/-! ### The check is not vacuous

`senc` passes, but `pair` and `hash` do not — and rightly so: `sdec` exposes the payload pair of
either output, and `snd` then exposes `h(n)`.  Dropping the PSK sorting fact fails too, since
`revealPsk`'s bare `Out(?2)` becomes an unbounded wildcard.  So each ingredient is load-bearing.

These run on `outConclusionsSafe`, not `outputsSafe`: after the migration `outputsSafe` is
`false` for *every* head, so stating them there would have made the regression pass for the
wrong reason.  The last example records that fact. -/

section Regression
open TamaleanCore.Anchoring

example : outConclusionsSafe atomicMeta Fun.pair = false := by decide
example : outConclusionsSafe atomicMeta Fun.h = false := by decide
example : outConclusionsSafe
    (fun R x => R.sideConditions.any (fun c => match c with
      | .isFresh (.metaVar y) => decide (y = x) | _ => false)) Fun.senc = false := by decide

/-- The migrated carrier is not syntactic — which is why `outputsSafe` had to be split. -/
example : registry.theory.syntacticMatching = false := by decide
example : outputsSafe registry axioms atomicMeta Fun.senc = false := by decide

end Regression

#print axioms firstCipher_selfAnchored_decided
#print axioms secondCipher_selfAnchored_decided

#print axioms firstCipher_selfAnchored
#print axioms secondCipher_selfAnchored
#print axioms firstCipher_anchored

end TamaleanMinimalExample.AnchoredSources
