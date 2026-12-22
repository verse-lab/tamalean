module

public import Tamalean.Examples.DHModule.ElGamal.Model
public import Tamalean.Metatheory.Theories.DHModule.Honest
public import Tamalean.Metatheory.Proof.Invariants.InvariantCoverSubst
meta import Tamalean.Examples.DHModule.ElGamal.Model

/-!
# ElGamal: Bob's message stays secret

`secrecyB`, by a forward invariant of every trace.  The attacker knows Bob's ciphertext
`'g'^(m + k * y)` for Alice's key `k`, and a bound on the degree of honest names cannot tell it
from the secret `'g'^m`.  Replacing each such `m` by `-(k * y)` (`mask`) can: the ciphertext
becomes `'g'^0`, and the secret becomes `'g'^(-(k * y))`, of degree 2 in the honest names, the
keys no step reveals and Bob's ephemerals (`Honest`).

**The invariant** (`Inv`): every term the attacker knows or the network holds is good for those
names after the replacement (`Honest.Good`, read through `Sound.substFresh`); a key fact holds a
key that `GenKey` drew for its party, and a public key fact its power of `'g'`.  The attacker's
rules keep it by the cover check (`table_valid`), the four protocol rules by hand: `GenKey`
publishes `'g'^k`, `RevealKey` a key that is then not honest, and `BobEncrypts` `'g'^y` and the
ciphertext, which the replacement takes to `'g'^0` when Alice's key is honest, and which has
degree 1 otherwise.  `AliceReceives` publishes nothing.

**The lemma**: the steps follow Bob's `Secret` back to his session and Alice's key, and the
attacker's `K` back to its `KU`; Alice's key is honest, since a step that revealed it would log
`Compromised(A)`, and the invariant refutes the attacker's knowledge of `'g'^m`.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.DHModule.ElGamalCase.Secrecy

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.InvariantCover
  Tamalean.Engine.InvariantCover Tamalean.Metatheory.Refutation.Leaf Tamalean.Engine.Refutation.Leaf
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.DHModule.Honest Tamalean.Examples.DHModule.ElGamalCase.ElGamal
open Tamalean.Metatheory.Theories.DHModule (gden)
open Tamalean.Metatheory.Theories.ExpRing (den)
open MvPolynomial (X)

abbrev Term := protocolSig.GTerm
local notation "N" => registry.theory.normTerm
abbrev gT : Term := .const "g"

/-! ## The carrier -/

theorem carrier : Carrier registry.theory theorySymbols (flatHeads theorySymbols destructors) :=
  Carrier.ofWithDestructors theorySymbols destructors _ _

theorem faithful : IsNormalizingFor rtheory.equations registry.theory.normTerm :=
  fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm

theorem stable : FreshSubstStable registry.theory.normTerm :=
  faithful.freshSubstStable (by decide)

theorem payload : registry.freshPayloadCheck = true := by decide +kernel

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide +kernel)

/-! ## The domain, over the attacker's rules -/

/-- The protocol's rules, which the invariant keeps by hand. -/
def protoNames : List String := ["GenKey", "RevealKey", "BobEncrypts", "AliceReceives"]

/-- The attacker's rules. -/
def attackerRules : List (GLawfulProtocolRule protocolSig) :=
  registry.rules.filter fun R => !protoNames.contains R.rule.name

/-- No attacker rule draws an honest name. -/
def names : List String := []

/-- The module's domain at this model's carrier, reading no pattern with a fresh atom. -/
abbrev domain : CoverDomain protocolSig Cls :=
  (Tamalean.Metatheory.Theories.DHModule.Honest.domain theorySymbols
    (flatHeads theorySymbols destructors) registry.theory.argwise (fun _ => false)).freshFree

/-- The table of the protocol's state facts, computed. -/
def table : PosTable protocolSig Cls := leastTable domain names attackerRules

/-- **The kernel checks the table** against every attacker rule. -/
theorem table_valid : coverCheck domain names table attackerRules = true := by decide +kernel

/-! ## The rules, read off the registry -/

/-- A protocol fact's pattern. -/
def isProto : GFactPattern protocolSig → Bool
  | .ProtoFact _ _ => true
  | _ => false

theorem attacker_rules : ∀ R ∈ registry.rules, protoNames.contains R.rule.name = false →
    ∀ F ∈ R.rule.premises ++ R.rule.conclusions, isProto F = false := by
  decide +kernel

abbrev mv (n : ℕ) : protocolSig.GTermPattern := .metaVar ⟨n⟩

theorem genKey_rule : ∀ R ∈ registry.rules, R.rule.name = "GenKey" →
    R.rule.premises = [.Fr (mv 0)] ∧
    R.rule.conclusions = [.ProtoFact .SKey [mv 1, mv 0],
      .ProtoFact .PubKey [mv 1, .func .exp [.const "g", mv 0]], .Out (.func .exp [.const "g", mv 0])] := by
  decide +kernel

theorem revealKey_rule : ∀ R ∈ registry.rules, R.rule.name = "RevealKey" →
    R.rule.premises = [.ProtoFact .SKey [mv 0, mv 1]] ∧
    R.rule.actions = [.ProtoAction .Compromised [mv 0]] ∧ R.rule.conclusions = [.Out (mv 1)] := by
  decide +kernel

theorem bobEncrypts_rule : ∀ R ∈ registry.rules, R.rule.name = "BobEncrypts" →
    R.rule.premises = [.ProtoFact .PubKey [mv 0, .func .exp [.const "g", mv 1]], .Fr (mv 2),
      .Fr (mv 3)] ∧
    R.rule.conclusions = [.Out (.func .pair [mv 4, .func .exp [.const "g", mv 2]]),
      .Out (.func .gmult [.func .exp [.const "g", mv 3],
        .func .exp [.func .exp [.const "g", mv 1], mv 2]])] ∧
    GTermCondition.isConst (mv 4) ∈ R.rule.sideConditions ∧
    R.rule.actions = [.ProtoAction .Secret [mv 4, mv 0, .func .exp [.const "g", mv 3]],
      .ProtoAction .BobSent [mv 4, mv 0, .func .exp [.const "g", mv 3]]] := by
  decide +kernel

theorem aliceReceives_rule : ∀ R ∈ registry.rules, R.rule.name = "AliceReceives" →
    R.rule.conclusions = [] := by
  decide +kernel

/-! ## Honest names and the mask, per trace -/

section Trace

variable {dt : GDetailedTrace protocolSig}

theorem step_facts (htr : registry.DetailedTraces dt) {p : ℕ} (hp : p < dt.length) :
    (dt[p]'hp).lawfulRule ∈ registry.rules ∧ (dt[p]'hp).theory = registry.theory ∧
    ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s₀, _s₁, hpre, htrans⟩ := hsteps.decompose hp
  exact ⟨htrans.rule_mem, registry.step_theory htr hp, s₀, hpre, htrans.premise_avail⟩

/-- A fresh premise of a step is a fresh name the step consumes. -/
theorem fr_fresh (htr : registry.DetailedTraces dt) {p : ℕ} (hp : p < dt.length) {m : TermMetaId}
    (hFm : GFactPattern.Fr (.metaVar m) ∈ (dt[p]'hp).lawfulRule.rule.premises) :
    ∃ n, N ((dt[p]'hp).valuation m) = .fresh n ∧
      GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
  obtain ⟨-, hthy, s₀, hpre, havail⟩ := step_facts htr hp
  have hFr : GFact.Fr (N ((dt[p]'hp).valuation m)) ∈ (dt[p]'hp).premise := by
    have := GStep.mem_premise.mpr ⟨_, hFm, rfl⟩
    rwa [hthy, KnowledgeInvariant.evalT_Fr, GTermPattern.eval_metaVar] at this
  have hfresh := reachable_Fr_isFresh registry payload hpre (havail _ hFr)
  obtain ⟨n, hn⟩ : ∃ n, N ((dt[p]'hp).valuation m) = .fresh n := by
    revert hfresh
    cases N ((dt[p]'hp).valuation m) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  rw [hn] at hFr
  exact ⟨n, hn, Multiset.mem_filter.mpr ⟨hFr, by simp [GFact.isPersistent]⟩⟩

/-- Two steps that consume one fresh name are one step. -/
theorem same_step (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n p q : ℕ}
    (hp : p < dt.length) (hq : q < dt.length)
    (h₁ : GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise)
    (h₂ : GFact.Fr (.fresh n) ∈ filterLinear (dt[q]'hq).premise) : p = q :=
  fresh_consumed_unique frFromFresh htr hfu hp hq h₁ h₂

variable (dt) in
/-- `GenKey` drew `~n` for the party `B`. -/
def KeyOf (B : Term) (n : ℕ) : Prop :=
  ∃ p, ∃ hp : p < dt.length, (dt[p]'hp).lawfulRule.rule.name = "GenKey" ∧
    GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise ∧ N ((dt[p]'hp).valuation ⟨1⟩) = B

variable (dt) in
/-- **An honest key**: drawn by `GenKey`, and revealed by no step. -/
def HonKey (n : ℕ) : Prop :=
  (∃ B, KeyOf dt B n) ∧ ∀ q, ∀ hq : q < dt.length, (dt[q]'hq).lawfulRule.rule.name = "RevealKey" →
    N ((dt[q]'hq).valuation ⟨1⟩) ≠ .fresh n

variable (dt) in
/-- Bob's ephemeral: the exponent of his share. -/
def EphY (n : ℕ) : Prop :=
  ∃ p, ∃ hp : p < dt.length, (dt[p]'hp).lawfulRule.rule.name = "BobEncrypts" ∧
    N ((dt[p]'hp).valuation ⟨2⟩) = .fresh n

variable (dt) in
def Honest (n : ℕ) : Prop := HonKey dt n ∨ EphY dt n

variable (dt) in
/-- `~n` is the message exponent of a step of `BobEncrypts` at `p` under the honest key `~k`. -/
def Masks (n p k : ℕ) : Prop :=
  ∃ hp : p < dt.length, (dt[p]'hp).lawfulRule.rule.name = "BobEncrypts" ∧
    N ((dt[p]'hp).valuation ⟨3⟩) = .fresh n ∧
    N (.func .exp [gT, (dt[p]'hp).valuation ⟨1⟩]) = N (.func .exp [gT, .fresh k]) ∧ HonKey dt k

variable (dt) in
/-- Bob's ephemeral at step `p`. -/
def yAt (p : ℕ) : Term := if hp : p < dt.length then N ((dt[p]'hp).valuation ⟨2⟩) else .const ""

open Classical in
variable (dt) in
/-- **The mask**: a message exponent under an honest key `k`, with Bob's ephemeral `y`, becomes
`-(k * y)`; every other name stays. -/
noncomputable def mask (n : ℕ) : Term :=
  if h : ∃ pk : ℕ × ℕ, Masks dt n pk.1 pk.2 then
    .func .neg [.func .mult [.fresh (Classical.choose h).2, yAt dt (Classical.choose h).1]]
  else .fresh n

end Trace

/-! ## Normal forms -/

/-- The model's symbols are the module's. -/
theorem fun_exp : (Fun.exp : Fun) = theorySymbols.exp := rfl
theorem fun_mult : (Fun.mult : Fun) = theorySymbols.mult := rfl
theorem fun_gmult : (Fun.gmult : Fun) = theorySymbols.gmult := rfl
theorem fun_neg : (Fun.neg : Fun) = theorySymbols.neg := rfl

theorem den_fresh (n : ℕ) : den theorySymbols.toRing (.fresh n : Term) = X (.fresh n) :=
  Tamalean.Metatheory.Theories.DHModule.Honest.den_atom (fun _ _ h => by cases h)

/-- The coefficient of a power of `'g'` at `'g'`: its exponent's polynomial. -/
theorem gden_exp_g (e : Term) :
    gden theorySymbols (N (.func .exp [gT, e])) =
      Finsupp.single gT (den theorySymbols.toRing (N e)) := by
  rw [fun_exp, carrier.gden_exp, carrier.const,
    Tamalean.Metatheory.Theories.DHModule.Honest.gden_atom (fun _ _ h => by cases h)]
  simp

theorem gden_gmult (a b : Term) :
    gden theorySymbols (N (.func .gmult [a, b])) =
      gden theorySymbols (N a) + gden theorySymbols (N b) := by
  rw [fun_gmult, carrier.mod theorySymbols.gmult (by decide)]
  simp only [List.map_cons, List.map_nil, Tamalean.Metatheory.Theories.DHModule.top_gmult]
  exact Tamalean.Metatheory.Theories.DHModule.gden_gmultTop
    (Tamalean.Metatheory.Theories.DHModule.isGrp_of_canon theorySymbols (carrier.canon a))
    (Tamalean.Metatheory.Theories.DHModule.isGrp_of_canon theorySymbols (carrier.canon b))

theorem N_pair (a b : Term) : N (.func .pair [a, b]) = .func .pair [N a, N b] :=
  normTerm_kept theorySymbols destructors _ _ (by decide) (by decide) [a, b]

theorem den_neg (a : Term) :
    den theorySymbols.toRing (N (.func .neg [a])) = - den theorySymbols.toRing (N a) := by
  rw [fun_neg, carrier.mod theorySymbols.neg (by decide)]
  simp only [List.map_cons, List.map_nil, Tamalean.Metatheory.Theories.DHModule.top_neg]
  exact Tamalean.Metatheory.Theories.ExpRing.den_ginv _

/-- A power of `'g'` reads its exponent's normal form. -/
theorem N_exp_g (e : Term) : N (.func .exp [gT, e]) = N (.func .exp [gT, N e]) := by
  rw [fun_exp, carrier.mod theorySymbols.exp (by decide),
    carrier.mod theorySymbols.exp (by decide)]
  simp [registry.theory.normTerm_idempotent]

/-- An element at `'g'` alone is good when its coefficient has good or honest variables and
degree at most 1 in the honest names. -/
theorem good_of_single {hon : ℕ → Prop} {t : Term} {P : MvPolynomial Term ℤ}
    (ht : gden theorySymbols t = Finsupp.single gT P)
    (hv : ∀ v ∈ P.vars, ¬ Hon hon v → Good theorySymbols (fun _ => false) hon v)
    (hd : HDeg hon 1 P) : Good theorySymbols (fun _ => false) hon t := by
  classical
  rw [good_iff_gden, ht]
  refine ⟨fun b hb => ?_, fun b v hvb hn => ?_, fun b => ?_⟩
  · have := Finsupp.support_single_subset hb
    rw [Finset.mem_singleton] at this
    subst this; exact Good.const
  · rw [Finsupp.single_apply] at hvb
    split at hvb
    · exact hv v hvb hn
    · simp [MvPolynomial.vars_0] at hvb
  · rw [Finsupp.single_apply]
    split
    · exact hd
    · intro s hs; simp at hs

/-! ## The mask, step by step -/

section Mask

variable {dt : GDetailedTrace protocolSig}

/-- The fresh names a step of `BobEncrypts` draws: Bob's ephemeral and his message. -/
theorem bob_fresh (htr : registry.DetailedTraces dt) {p : ℕ} (hp : p < dt.length)
    (hB : (dt[p]'hp).lawfulRule.rule.name = "BobEncrypts") (j : ℕ) (hj : j = 2 ∨ j = 3) :
    ∃ n, N ((dt[p]'hp).valuation ⟨j⟩) = .fresh n ∧
      GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
  obtain ⟨hR, -⟩ := step_facts htr hp
  obtain ⟨hprems, -⟩ := bobEncrypts_rule _ hR hB
  exact fr_fresh htr hp (m := ⟨j⟩) (by rw [hprems]; rcases hj with rfl | rfl <;> simp)

/-- Bob's ephemeral and his message are two names. -/
theorem bob_two (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {p : ℕ}
    (hp : p < dt.length) (hB : (dt[p]'hp).lawfulRule.rule.name = "BobEncrypts") :
    N ((dt[p]'hp).valuation ⟨2⟩) ≠ N ((dt[p]'hp).valuation ⟨3⟩) := by
  intro h
  obtain ⟨hR, hthy, -⟩ := step_facts htr hp
  obtain ⟨hprems, -⟩ := bobEncrypts_rule _ hR hB
  have h1 := fresh_consumed_once frFromFresh htr hfu (N ((dt[p]'hp).valuation ⟨3⟩)) hp
  have h2 : 2 ≤ (dt[p]'hp).linConsumes (GFact.Fr (N ((dt[p]'hp).valuation ⟨3⟩))) := by
    simp only [GStep.linConsumes, filterLinear, GStep.premise, hprems, hthy]
    rw [Multiset.count_filter_of_pos (p := fun f : GFact protocolSig => f.isPersistent = false) rfl,
      Multiset.coe_count]
    simp [KnowledgeInvariant.evalT_Fr, h]
  omega

theorem masks_step {n p k : ℕ} (htr : registry.DetailedTraces dt) (h : Masks dt n p k) :
    ∃ hp : p < dt.length, GFact.Fr (.fresh n) ∈ filterLinear (dt[p]'hp).premise := by
  obtain ⟨hp, hB, hm, -⟩ := h
  obtain ⟨n', hn', hfr⟩ := bob_fresh htr hp hB 3 (.inr rfl)
  rw [hm] at hn'
  cases hn'
  exact ⟨hp, hfr⟩

/-- A name is masked at one step, under one key. -/
theorem masks_unique (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n p k p' k' : ℕ}
    (h : Masks dt n p k) (h' : Masks dt n p' k') : p = p' ∧ k = k' := by
  obtain ⟨hp, hB, hn, hk, -⟩ := h
  obtain ⟨hp', hB', hn', hk', -⟩ := h'
  obtain ⟨n₁, e₁, hfr⟩ := bob_fresh htr hp hB 3 (.inr rfl)
  rw [hn] at e₁
  cases e₁
  obtain ⟨n₂, e₂, hfr'⟩ := bob_fresh htr hp' hB' 3 (.inr rfl)
  rw [hn'] at e₂
  cases e₂
  have hpp := same_step htr hfu hp hp' hfr hfr'
  subst hpp
  have e := congrArg (fun t => gden theorySymbols t gT) (hk.symm.trans hk')
  simp only [gden_exp_g, Finsupp.single_eq_same, carrier.fresh, den_fresh] at e
  have := MvPolynomial.X_injective e
  cases this
  exact ⟨rfl, rfl⟩

theorem mask_of_masks (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n p k : ℕ}
    (h : Masks dt n p k) : mask dt n = .func .neg [.func .mult [.fresh k, yAt dt p]] := by
  unfold mask
  split
  · rename_i he
    obtain ⟨rfl, rfl⟩ := masks_unique htr hfu (Classical.choose_spec he) h
    rfl
  · rename_i hne
    exact absurd ⟨(p, k), h⟩ hne

theorem mask_of_not {n : ℕ} (h : ∀ p k, ¬ Masks dt n p k) : mask dt n = .fresh n := by
  unfold mask
  split
  · rename_i he
    exact absurd (Classical.choose_spec he) (h _ _)
  · rfl

theorem yAt_eq {p : ℕ} (hp : p < dt.length) : yAt dt p = N ((dt[p]'hp).valuation ⟨2⟩) := by
  unfold yAt
  split
  · rfl
  · contradiction

/-- A name a step consumes is masked only as the message of a step of `BobEncrypts`. -/
theorem not_masks (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n q : ℕ}
    (hq : q < dt.length) (hfr : GFact.Fr (.fresh n) ∈ filterLinear (dt[q]'hq).premise)
    (hnot : (dt[q]'hq).lawfulRule.rule.name = "BobEncrypts" →
      N ((dt[q]'hq).valuation ⟨3⟩) ≠ .fresh n) : ∀ p k, ¬ Masks dt n p k := by
  intro p k hm
  obtain ⟨hp, hB, hn, -⟩ := hm
  obtain ⟨n₁, e₁, hfrp⟩ := bob_fresh htr hp hB 3 (.inr rfl)
  rw [hn] at e₁
  cases e₁
  have hpq := same_step htr hfu hp hq hfrp hfr
  subst hpq
  exact hnot hB hn

end Mask

/-! ## The invariant -/

section Inv

variable {dt : GDetailedTrace protocolSig}

variable (dt) in
/-- The classes, read after the mask. -/
def γm (a : Cls) (t : Term) : Prop :=
  γ theorySymbols (fun _ => false) (Honest dt) a (N (t.substFresh (mask dt)))

theorem sound : Sound domain registry.theory (γm dt) :=
  (domain_sound (hon := Honest dt) carrier rfl).substFresh stable carrier.const (mask dt)

variable (dt) in
/-- The invariant on the protocol's facts: a key `GenKey` drew for its party, and its public key. -/
def ProtoInv : Fact → List Term → Prop
  | .SKey, [B, t] => ∃ n, t = .fresh n ∧ KeyOf dt B n
  | .PubKey, [B, t] => ∃ n, t = N (.func .exp [gT, .fresh n]) ∧ KeyOf dt B n
  | _, _ => False

variable (dt) in
/-- **The invariant**: the protocol's facts as `ProtoInv` says, and every term the attacker knows
or the network holds good for the honest names, after the mask. -/
def Inv : GFact protocolSig → Prop
  | .ProtoFact s args => ProtoInv dt s args
  | f => FactInv domain (γm dt) table f

theorem inv_eq {f : GFact protocolSig} (h : ∀ s a, f ≠ .ProtoFact s a) :
    Inv dt f = FactInv domain (γm dt) table f := by
  cases f with
  | ProtoFact s a => exact absurd rfl (h s a)
  | _ => rfl

/-- The mask reads a normal form as it reads the term. -/
theorem N_mask (t : Term) : N ((N t).substFresh (mask dt)) = N (t.substFresh (mask dt)) :=
  stable _ _ _ (registry.theory.normTerm_idempotent t)

/-- A name that is not masked and not honest is good. -/
theorem good_name {n : ℕ} (hm : ∀ p k, ¬ Masks dt n p k) (hh : ¬ Honest dt n) :
    γm dt .good (.fresh n) := by
  show Good _ _ _ (N ((GTerm.fresh n : Term).substFresh (mask dt)))
  rw [GTerm.substFresh_fresh, mask_of_not hm, carrier.fresh]
  exact .fresh hh

/-- A power of `'g'` with a name that is not masked is good. -/
theorem good_exp_name {n : ℕ} (hm : ∀ p k, ¬ Masks dt n p k) :
    Good theorySymbols (fun _ => false) (Honest dt)
      (N ((N (.func .exp [gT, .fresh n])).substFresh (mask dt))) := by
  rw [N_mask, GTerm.substFresh_func]
  simp only [List.map_cons, List.map_nil, GTerm.substFresh_const,
    GTerm.substFresh_fresh, mask_of_not hm]
  refine good_of_single (P := X (.fresh n)) (by rw [gden_exp_g, carrier.fresh, den_fresh])
    (fun v hv hn => ?_) (hdeg_X _)
  rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
  subst hv
  exact .fresh fun h => hn ⟨n, rfl, h⟩

theorem evalT_not_proto {F : GFactPattern protocolSig} (hF : isProto F = false)
    (ρ : protocolSig.TermValuation) : ∀ s a, F.evalT registry.theory ρ ≠ .ProtoFact s a := by
  intro s a h
  cases F <;> simp_all [isProto]

/-- **The invariant holds of every fact of every reachable state.** -/
theorem inv_all (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (i : ℕ) {s : GState protocolSig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, Inv dt f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro s hpre f hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
  obtain ⟨-, hthy, s₀, hpre₀, havail⟩ := step_facts htr hp
  have hprem : ∀ g ∈ (dt[p]'hp).premise, Inv dt g := fun g hg => ih p hpi hpre₀ g (havail g hg)
  have hpremF : ∀ G ∈ (dt[p]'hp).lawfulRule.rule.premises,
      Inv dt (G.evalT registry.theory (dt[p]'hp).valuation) := fun G hG => by
    have := hprem _ (GStep.mem_premise.mpr ⟨G, hG, rfl⟩); rwa [hthy] at this
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hconcl
  rw [hthy]
  set ρ := (dt[p]'hp).valuation
  by_cases hproto : protoNames.contains (dt[p]'hp).lawfulRule.rule.name = true
  · simp only [protoNames, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at hproto
    rcases hproto with hn | hn | hn | hn
    · -- `GenKey`: a key, its public key, and the public key on the network
      obtain ⟨hprems, hconcs⟩ := genKey_rule _ hrule hn
      obtain ⟨n, hN, hfr⟩ := fr_fresh htr hp (m := ⟨0⟩) (by rw [hprems]; simp)
      have hk : KeyOf dt (N (ρ ⟨1⟩)) n := ⟨p, hp, hn, hfr, rfl⟩
      have hm : ∀ p k, ¬ Masks dt n p k :=
        not_masks htr hfu hp hfr fun hB => by rw [hn] at hB; exact absurd hB (by decide)
      have hexp : N (.func .exp [gT, ρ ⟨0⟩]) = N (.func .exp [gT, .fresh n]) := by
        rw [N_exp_g, hN]
      rw [hconcs] at hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
          GTermPattern.eval_metaVar]
        exact ⟨n, hN, hk⟩
      · simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
          GTermPattern.eval_func, GTermPattern.eval_metaVar, GTermPattern.eval_const]
        exact ⟨n, hexp, hk⟩
      · simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_func, GTermPattern.eval_metaVar,
          GTermPattern.eval_const, List.map_cons, List.map_nil]
        show Good _ _ _ _
        rw [hexp]
        exact good_exp_name hm
    · -- `RevealKey`: a key that is then not honest
      obtain ⟨hprems, -, hconcs⟩ := revealKey_rule _ hrule hn
      have hsk := hpremF _ (by rw [hprems]; simp :
        (GFactPattern.ProtoFact Fact.SKey [mv 0, mv 1] : GFactPattern protocolSig) ∈ _)
      simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar] at hsk
      obtain ⟨n, hN, q, hq, hqn, hfrq, -⟩ := hsk
      rw [hconcs] at hF
      simp only [List.mem_singleton] at hF
      subst hF
      simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_metaVar]
      show γm dt .good (N (ρ ⟨1⟩))
      rw [hN]
      have hnB : (dt[q]'hq).lawfulRule.rule.name = "BobEncrypts" →
          N ((dt[q]'hq).valuation ⟨3⟩) ≠ .fresh n := fun hB => by rw [hqn] at hB; exact absurd hB (by decide)
      refine good_name (not_masks htr hfu hq hfrq hnB) ?_
      rintro (⟨-, hrev⟩ | ⟨q', hq', hB', hy⟩)
      · exact hrev p hp hn hN
      · obtain ⟨n', hn', hfr'⟩ := bob_fresh htr hq' hB' 2 (.inl rfl)
        rw [hy] at hn'
        cases hn'
        obtain rfl := same_step htr hfu hq hq' hfrq hfr'
        rw [hqn] at hB'; exact absurd hB' (by decide)
    · -- `BobEncrypts`: his share, and the ciphertext
      obtain ⟨hprems, hconcs, hB4, -⟩ := bobEncrypts_rule _ hrule hn
      have hpk := hpremF _ (by rw [hprems]; simp :
        (GFactPattern.ProtoFact Fact.PubKey [mv 0, .func .exp [.const "g", mv 1]] :
          GFactPattern protocolSig) ∈ _)
      simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar, GTermPattern.eval_func, GTermPattern.eval_const] at hpk
      obtain ⟨k, hk, hkey⟩ := hpk
      obtain ⟨y, hy, hfry⟩ := bob_fresh htr hp hn 2 (.inl rfl)
      obtain ⟨m, hmN, hfrm⟩ := bob_fresh htr hp hn 3 (.inr rfl)
      have hym : y ≠ m := fun h => bob_two htr hfu hp hn (by rw [hy, hmN, h])
      have hyM : ∀ p k, ¬ Masks dt y p k := not_masks htr hfu hp hfry fun _ => by
        rw [hmN]; exact fun h => hym (by cases h; rfl)
      have hyH : Honest dt y := .inr ⟨p, hp, hn, hy⟩
      obtain ⟨q, hq, hqn, hfrq, -⟩ := hkey
      have hkM : ∀ p k', ¬ Masks dt k p k' :=
        not_masks htr hfu hq hfrq fun hB => by rw [hqn] at hB; exact absurd hB (by decide)
      -- the exponents after the mask
      have hY : N ((ρ ⟨2⟩).substFresh (mask dt)) = .fresh y := by
        rw [← N_mask, hy, GTerm.substFresh_fresh, mask_of_not hyM, carrier.fresh]
      have hK : den theorySymbols.toRing (N ((ρ ⟨1⟩).substFresh (mask dt))) = X (.fresh k) := by
        have e := stable (mask dt) _ _ hk
        simp only [GTerm.substFresh_func, List.map_cons, List.map_nil,
          GTerm.substFresh_const, GTerm.substFresh_fresh, mask_of_not hkM] at e
        have e' := congrArg (fun t => gden theorySymbols t gT) e
        simp only [gden_exp_g, Finsupp.single_eq_same, carrier.fresh, den_fresh] at e'
        exact e'
      rw [hconcs] at hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · -- his share, with his name
        simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_func, GTermPattern.eval_metaVar,
          GTermPattern.eval_const, List.map_cons, List.map_nil]
        show Good _ _ _ _
        rw [N_mask, GTerm.substFresh_func]
        simp only [List.map_cons, List.map_nil, GTerm.substFresh_func,
          GTerm.substFresh_const]
        rw [N_pair]
        refine .alien (by decide) fun a ha => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · have hc := hside _ hB4
          simp only [GTermCondition.evalT, hthy, GTermPattern.eval_metaVar] at hc
          rw [← N_mask]
          revert hc
          cases N (ρ ⟨4⟩) with
          | const c => intro _; rw [GTerm.substFresh_const, carrier.const]; exact .const
          | metaVar e => exact e.elim
          | fresh _ | func _ _ => intro h; exact h.elim
        · rw [N_exp_g, hY]
          refine good_of_single (P := X (.fresh y)) (by rw [gden_exp_g, carrier.fresh, den_fresh])
            (fun v hv hnv => ?_) (hdeg_X _)
          rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
          subst hv; exact absurd ⟨y, rfl, hyH⟩ hnv
      · -- the ciphertext
        simp only [KnowledgeInvariant.evalT_Out, GTermPattern.eval_func, GTermPattern.eval_metaVar,
          GTermPattern.eval_const, List.map_cons, List.map_nil]
        show Good _ _ _ _
        rw [N_mask]
        simp only [GTerm.substFresh_func, List.map_cons, List.map_nil,
          GTerm.substFresh_const]
        have hcoef : ∀ P, den theorySymbols.toRing (N ((ρ ⟨3⟩).substFresh (mask dt))) = P →
            gden theorySymbols (N (.func .gmult [.func .exp [gT, (ρ ⟨3⟩).substFresh (mask dt)],
              .func .exp [.func .exp [gT, (ρ ⟨1⟩).substFresh (mask dt)],
                (ρ ⟨2⟩).substFresh (mask dt)]])) =
              Finsupp.single gT (P + X (.fresh y) * X (.fresh k)) := by
          intro P hP
          rw [gden_gmult, gden_exp_g, hP, fun_exp, carrier.gden_exp, ← fun_exp, gden_exp_g, hK, hY,
            den_fresh, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
        by_cases hhon : HonKey dt k
        · -- the mask cancels the ciphertext
          have hM : Masks dt m p k := ⟨hp, hn, hmN, hk, hhon⟩
          have hz : -(X (.fresh k) * X (.fresh y)) + X (.fresh y) * X (.fresh k) =
              (0 : MvPolynomial Term ℤ) := by ring
          refine good_of_single (hcoef _ ?_) (by rw [hz]; simp [MvPolynomial.vars_0])
            (by rw [hz]; exact hdeg_mono (Nat.zero_le 1) hdeg_zero_zero)
          rw [← N_mask, hmN, GTerm.substFresh_fresh, mask_of_masks htr hfu hM, yAt_eq hp, hy,
            den_neg, fun_mult, carrier.den_mult, carrier.fresh, carrier.fresh, den_fresh, den_fresh]
        · -- the ciphertext has degree 1
          have hmM : ∀ p' k', ¬ Masks dt m p' k' := by
            intro p' k' h'
            obtain ⟨hp', hB', hn', hk', hhon'⟩ := h'
            obtain ⟨n₁, e₁, hfrp'⟩ := bob_fresh htr hp' hB' 3 (.inr rfl)
            rw [hn'] at e₁
            cases e₁
            have hpp := same_step htr hfu hp' hp hfrp' hfrm
            subst hpp
            have e := congrArg (fun t => gden theorySymbols t gT) (hk.symm.trans hk')
            simp only [gden_exp_g, Finsupp.single_eq_same, carrier.fresh, den_fresh] at e
            have := MvPolynomial.X_injective e
            cases this
            exact hhon hhon'
          have hmH : ¬ Honest dt m := by
            rintro (⟨⟨B', q', hq', hqn', hfrq', -⟩, -⟩ | ⟨q', hq', hB', hy'⟩)
            · obtain rfl := same_step htr hfu hp hq' hfrm hfrq'
              rw [hn] at hqn'; exact absurd hqn' (by decide)
            · obtain ⟨n', hn', hfr'⟩ := bob_fresh htr hq' hB' 2 (.inl rfl)
              rw [hy'] at hn'
              cases hn'
              obtain rfl := same_step htr hfu hp hq' hfrm hfr'
              exact hym (by rw [hy] at hy'; cases hy'; rfl)
          have hkH : ¬ Honest dt k := by
            rintro (h | ⟨q', hq', hB', hy'⟩)
            · exact hhon h
            · obtain ⟨n', hn', hfr'⟩ := bob_fresh htr hq' hB' 2 (.inl rfl)
              rw [hy'] at hn'
              cases hn'
              obtain rfl := same_step htr hfu hq hq' hfrq hfr'
              rw [hqn] at hB'; exact absurd hB' (by decide)
          refine good_of_single (hcoef (X (.fresh m)) ?_) (fun v hv hnv => ?_) ?_
          · rw [← N_mask, hmN, GTerm.substFresh_fresh, mask_of_not hmM, carrier.fresh, den_fresh]
          · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv) with h | h
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h
              subst h; exact .fresh hmH
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h) with h | h <;>
                rw [MvPolynomial.vars_X, Finset.mem_singleton] at h <;> subst h
              · exact absurd ⟨y, rfl, hyH⟩ hnv
              · exact .fresh hkH
          · refine hdeg_add (hdeg_X _) ?_
            have := hdeg_mul (hdeg_X (hon := Honest dt) (.fresh y : Term))
              (hdeg_zero_of_goodP (S := theorySymbols) (kh := fun _ => false)
                (goodP_X.mpr (Good.fresh hkH)))
            simpa using this
    · -- `AliceReceives`: nothing
      rw [aliceReceives_rule _ hrule hn] at hF; cases hF
  · -- the attacker's rules: the cover check
    have hnp : ∀ G ∈ (dt[p]'hp).lawfulRule.rule.premises ++ (dt[p]'hp).lawfulRule.rule.conclusions,
        isProto G = false := attacker_rules _ hrule (by simpa using hproto)
    have hprem' : ∀ g ∈ (dt[p]'hp).premise, FactInv domain (γm dt) table g := by
      intro g hg
      obtain ⟨G, hG, rfl⟩ := GStep.mem_premise.mp hg
      have := hprem _ hg
      rw [hthy] at this ⊢
      rwa [inv_eq (evalT_not_proto (hnp G (List.mem_append_left _ hG)) _)] at this
    have hcheckR : ruleCheck domain names table (dt[p]'hp).lawfulRule = true :=
      List.all_eq_true.mp table_valid _ (List.mem_filter.mpr ⟨hrule, by simpa using hproto⟩)
    have hfr : ∀ m, GFactPattern.Fr (.metaVar m) ∈ (dt[p]'hp).lawfulRule.rule.premises →
        γm dt (if names.contains (dt[p]'hp).lawfulRule.rule.name then domain.frIn
          else domain.frOut) (registry.theory.normTerm ((dt[p]'hp).valuation m)) := by
      intro m hFm
      obtain ⟨n, hN, hfrn⟩ := fr_fresh htr hp hFm
      show γm dt .good _
      rw [hN]
      have hnotB : (dt[p]'hp).lawfulRule.rule.name ≠ "BobEncrypts" := fun h => by
        simp [h, protoNames] at hproto
      have hnotG : (dt[p]'hp).lawfulRule.rule.name ≠ "GenKey" := fun h => by
        simp [h, protoNames] at hproto
      refine good_name (not_masks htr hfu hp hfrn fun h => absurd h hnotB) ?_
      rintro (⟨⟨B, q, hq, hqn, hfrq, -⟩, -⟩ | ⟨q, hq, hqn, hy⟩)
      · obtain rfl := same_step htr hfu hp hq hfrn hfrq; exact hnotG hqn
      · obtain ⟨n', hn', hfr'⟩ := bob_fresh htr hq hqn 2 (.inl rfl)
        rw [hy] at hn'
        cases hn'
        obtain rfl := same_step htr hfu hp hq hfrn hfr'
        exact hnotB hqn
    have := step_sound sound (dt[p]'hp) hthy hside hprem' hfr hcheckR _ hconcl
    rw [hthy] at this
    rwa [inv_eq (evalT_not_proto (hnp F (List.mem_append_right _ hF)) _)]

end Inv

/-! ## The secret -/

section Secret

variable {dt : GDetailedTrace protocolSig}

/-- A key `GenKey` drew has one party. -/
theorem keyOf_unique (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {A B : Term}
    {k : ℕ} (h₁ : KeyOf dt A k) (h₂ : KeyOf dt B k) : A = B := by
  obtain ⟨p, hp, -, hfr, rfl⟩ := h₁
  obtain ⟨q, hq, -, hfr', rfl⟩ := h₂
  obtain rfl := same_step htr hfu hp hq hfr hfr'
  rfl

/-- **A key of a party that is never compromised is honest**: a step that reveals it reads its
key fact, of that party, and logs `Compromised` of it. -/
theorem honKey_of (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {A : Term} {k : ℕ}
    (hkA : KeyOf dt A k)
    (hnc : ∀ l, ¬ dt.actionAtIdx (.ProtoAction .Compromised [A]) l) : HonKey dt k := by
  refine ⟨⟨A, hkA⟩, fun q hq hqn hqk => ?_⟩
  obtain ⟨hR, hthy, s₀, hpre, havail⟩ := step_facts htr hq
  obtain ⟨hprems, hacts, -⟩ := revealKey_rule _ hR hqn
  have hsk : GFact.ProtoFact Fact.SKey [N ((dt[q]'hq).valuation ⟨0⟩),
      N ((dt[q]'hq).valuation ⟨1⟩)] ∈ (dt[q]'hq).premise := by
    refine GStep.mem_premise.mpr ⟨_, by rw [hprems]; exact List.mem_singleton_self _, ?_⟩
    rw [hthy]
    simp [KnowledgeInvariant.evalT_ProtoFact]
  have hinv := inv_all htr hfu q hpre _ (havail _ hsk)
  obtain ⟨n, hn, hkB⟩ := hinv
  rw [hqk] at hn
  cases hn
  have hAB := keyOf_unique htr hfu hkA hkB
  refine hnc q ⟨hq, GStep.mem_label.mpr ⟨_, by rw [hacts]; exact List.mem_singleton_self _, ?_⟩⟩
  rw [hthy, hAB]
  simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval, GAction.mapTerms]

/-- **Bob's message under an honest key is never known**: after the mask, the attacker would know
`'g'^(-(k * y))`, of degree 2 in the honest names. -/
theorem secret_unknown (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {p j k : ℕ}
    (hp : p < dt.length) (hB : (dt[p]'hp).lawfulRule.rule.name = "BobEncrypts")
    (hk : N (.func .exp [gT, (dt[p]'hp).valuation ⟨1⟩]) = N (.func .exp [gT, .fresh k]))
    (hhon : HonKey dt k)
    (hK : InState registry dt (.KU (N (.func .exp [gT, (dt[p]'hp).valuation ⟨3⟩]))) j) :
    False := by
  obtain ⟨s, hs, ht⟩ := hK
  have hg : Good theorySymbols (fun _ => false) (Honest dt) _ := inv_all htr hfu j hs _ ht
  obtain ⟨y, hy, hfry⟩ := bob_fresh htr hp hB 2 (.inl rfl)
  obtain ⟨m, hmN, hfrm⟩ := bob_fresh htr hp hB 3 (.inr rfl)
  have hM : Masks dt m p k := ⟨hp, hB, hmN, hk, hhon⟩
  rw [N_mask, GTerm.substFresh_func] at hg
  simp only [List.map_cons, List.map_nil, GTerm.substFresh_const] at hg
  refine not_good_of_weight (b := gT) ?_ hg
  rw [gden_exp_g, Finsupp.single_eq_same, ← N_mask, hmN, GTerm.substFresh_fresh,
    mask_of_masks htr hfu hM, yAt_eq hp, hy, den_neg, fun_mult, carrier.den_mult, carrier.fresh,
    carrier.fresh, den_fresh, den_fresh]
  intro h
  have hs : Finsupp.single (.fresh k : Term) 1 + Finsupp.single (.fresh y) 1 ∈
      (-(X (.fresh k) * X (.fresh y)) : MvPolynomial Term ℤ).support := by
    rw [MvPolynomial.mem_support_iff, X, X, MvPolynomial.monomial_mul_monomial, ← map_neg,
      MvPolynomial.coeff_monomial]
    simp
  have := h _ hs
  have hwk : wt (Honest dt) (.fresh k : Term) = 1 := by
    have : Hon (Honest dt) (.fresh k : Term) := ⟨k, rfl, .inl hhon⟩
    simp only [wt, this, ite_true]
  have hwy : wt (Honest dt) (.fresh y : Term) = 1 := by
    have : Hon (Honest dt) (.fresh y : Term) := ⟨y, rfl, .inr ⟨p, hp, hB, hy⟩⟩
    simp only [wt, this, ite_true]
  rw [map_add, Finsupp.weight_single, Finsupp.weight_single, hwk, hwy] at this
  simp at this

end Secret

/-! ## The lemma -/

section Leaf

variable {dt : GDetailedTrace protocolSig}

/-- **The leaf**: Bob's step at `iB` logs `Secret` of `'g'^m` for `A`, whose public key `'g'^a` it
read, `GenKey` drew `A`'s key at `iG`, `A` is never compromised, and the attacker knows `'g'^m`. -/
theorem leaf (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {A B a kk m : Term}
    {iB iG j : ℕ} (hRB : RuleAt dt BobEncrypts iB)
    (hpk : PremAt dt (.ProtoFact .PubKey [A, N (.func .exp [gT, a])]) iB)
    (hsec : dt.actionAtIdx (.ProtoAction .Secret [B, A, N (.func .exp [gT, m])]) iB)
    (hRG : RuleAt dt GenKey iG) (hfrk : LinPremAt dt (.Fr kk) iG) (hkf : kk.IsFresh)
    (hsk : ConcAt dt (.ProtoFact .SKey [A, kk]) iG)
    (heq : N (.func .exp [gT, kk]) = N (.func .exp [gT, a]))
    (hnc : ∀ l, ¬ dt.actionAtIdx (.ProtoAction .Compromised [A]) l)
    (hK : InState registry dt (.KU (N (.func .exp [gT, m]))) j) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, kk = .fresh k := by
    cases kk <;> first | exact ⟨_, rfl⟩ | exact hkf.elim
  -- Bob's step
  obtain ⟨hp, hRp⟩ := hRB
  have hB : (dt[iB]'hp).lawfulRule.rule.name = "BobEncrypts" := by rw [hRp]; rfl
  obtain ⟨hR, hthy, -⟩ := step_facts htr hp
  obtain ⟨hprems, -, -, hacts⟩ := bobEncrypts_rule _ hR hB
  have hk1 : N (.func .exp [gT, (dt[iB]'hp).valuation ⟨1⟩]) = N (.func .exp [gT, a]) := by
    obtain ⟨_, hmem⟩ := hpk
    obtain ⟨F, hF, hFe⟩ := GStep.mem_premise.mp hmem
    rw [hprems] at hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl <;> rw [hthy] at hFe
    · simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar, GTermPattern.eval_func, GTermPattern.eval_const,
        GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hFe
      exact hFe.2
    · simp [KnowledgeInvariant.evalT_Fr] at hFe
    · simp [KnowledgeInvariant.evalT_Fr] at hFe
  have hm3 : N (.func .exp [gT, m]) = N (.func .exp [gT, (dt[iB]'hp).valuation ⟨3⟩]) := by
    obtain ⟨_, hmem⟩ := hsec
    obtain ⟨G, hG, hGe⟩ := GStep.mem_label.mp hmem
    rw [hacts] at hG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl <;> rw [hthy] at hGe <;>
      simp [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval, GAction.mapTerms]
        at hGe
    exact hGe.2.2.symm
  -- `A`'s key
  have hkA : KeyOf dt A k := by
    obtain ⟨hq, hRq⟩ := hRG
    have hG : (dt[iG]'hq).lawfulRule.rule.name = "GenKey" := by rw [hRq]; rfl
    obtain ⟨hR', hthy', -⟩ := step_facts htr hq
    obtain ⟨-, hconcs⟩ := genKey_rule _ hR' hG
    obtain ⟨_, hfr⟩ := hfrk
    refine ⟨iG, hq, hG, hfr, ?_⟩
    obtain ⟨_, hmem⟩ := hsk
    obtain ⟨F, hF, hFe⟩ := GStep.mem_conclusion.mp hmem
    rw [hconcs] at hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl <;> rw [hthy'] at hFe
    · simp only [KnowledgeInvariant.evalT_ProtoFact, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
        true_and] at hFe
      exact hFe.1
    · simp [KnowledgeInvariant.evalT_ProtoFact] at hFe
    · simp [KnowledgeInvariant.evalT_Out] at hFe
  rw [hm3] at hK
  exact secret_unknown htr hfu hp hB (hk1.trans heq.symm) (honKey_of htr hfu hkA hnc) hK

end Leaf

/-- **`lemma secrecyB`**: a message Bob encrypts for a party that is never compromised is never
known.
    All Gm A B #i. Secret(B, A, Gm)@i & not (Ex #l. Compromised(A)@l) ==> not (Ex #j. K(Gm)@j)
The hypotheses `realize` states are named by their number. -/
theorem secrecyB : Lemmas.secrecyB := by
  refute_enter
  origin Secret
  chase PubKey
  origin K
  realize
  exact leaf htr hfu h24 h26 h52 h9 h11 h15 h12 h17 h53 h1

/-- info: 'Tamalean.Examples.DHModule.ElGamalCase.Secrecy.secrecyB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secrecyB

end Tamalean.Examples.DHModule.ElGamalCase.Secrecy
