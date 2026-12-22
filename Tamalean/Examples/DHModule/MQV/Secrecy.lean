module

public import Tamalean.Examples.DHModule.MQV.Model
public import Tamalean.Metatheory.Theories.DHModule.Honest
meta import Tamalean.Examples.DHModule.MQV.Model

/-!
# MQV: secrecy of the agreed key

`secrecyI` and `secrecyR`, each by `refute_enter` and the step tactics, to the leaf where the
attacker knows the key of a session between two parties registered by `GenKey`; the forward
invariant of honest exponents (`Metatheory/Theories/DHModule/Honest.lean`) closes it.

* **The invariant**: every term the attacker knows is good for the long-term keys (`names`): no
  key in the clear, and in every exponent at most one of them, at degree 1.  The confirmation
  messages are encrypted under the session key, so `senc` is a keyed head (`keyed`): the
  invariant reads its plaintext, not its key.  The table of the model's state facts is computed
  and checked by the kernel (`table_valid`).
* **The key is not good** (`key_not_good`): the exponent of the initiator's key,
  `(er + b * mu('g'^er)) * (x + a * mu('g'^x))`, has the monomial `a * b * mu('g'^er) * mu('g'^x)`,
  of degree 2, whatever share `'g'^er` the attacker sent, since `mu('g'^er)` is no variable of
  `er` (`Honest.not_weight_le_one_mul`).  The responder's key is the same with the roles swapped.
* **The steps** follow the agreement back to the session's state, the party's own key and its
  peer's public key, which `GenKey` registered: a compromised peer is excluded by the lemma.  The
  hypotheses `realize` states are named by their number.
-/

open Tamalean.Spec

@[expose] public section

namespace Tamalean.Examples.DHModule.MQVCase.Secrecy

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.InvariantCover
  Tamalean.Engine.InvariantCover Tamalean.Metatheory.Refutation.Leaf Tamalean.Engine.Refutation.Leaf
open Tamalean.Metatheory.Theories.DHModule.Honest Tamalean.Examples.DHModule.MQVCase.MQV
open Tamalean.Metatheory.Theories.DHModule (gden)
open Tamalean.Metatheory.Theories.ExpRing (den)
open MvPolynomial (X)

/-! ## The invariant's table -/

/-- The rules whose fresh names are honest: the long-term keys. -/
def names : List String := ["GenKey"]

/-- The head whose last argument, the key, the invariant does not read. -/
def keyed (f : Fun) : Bool := decide (f = .senc)

/-- The module's domain at this model's carrier. -/
abbrev domain : CoverDomain protocolSig Cls :=
  Tamalean.Metatheory.Theories.DHModule.Honest.domain theorySymbols
    (flatHeads theorySymbols destructors) registry.theory.argwise keyed

/-- The table of the protocol's state facts, computed. -/
def table : PosTable protocolSig Cls := leastTable domain names registry.rules

/-- **The kernel checks the table** against every rule of the registry, the attacker's
included. -/
theorem table_valid : coverCheck domain names table registry.rules = true := by decide +kernel

theorem carrier : Carrier registry.theory theorySymbols (flatHeads theorySymbols destructors) :=
  Carrier.ofWithDestructors theorySymbols destructors _ _

theorem payload : registry.freshPayloadCheck = true := by decide +kernel

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide +kernel)

/-! ## The initiator's key -/

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry.theory.normTerm

/-- The generator. -/
abbrev gT : Term := .const "g"

/-- The initiator's key with its peer's share `'g'^er` and key `'g'^b`, its own share `'g'^x` and
key `a`, as the search writes it: `(er + b * mu('g'^er)) * (x + a * mu('g'^x))`, expanded. -/
def keyTerm (er x a b : Term) : Term :=
  N (.func .exp [gT, N (.func .add [N (.func .add [N (.func .add [N (.func .mult [er, x]),
      N (.func .mult [N (.func .mult [er, a]), .func .mu [N (.func .exp [gT, x])]])]),
      N (.func .mult [N (.func .mult [x, b]), .func .mu [N (.func .exp [gT, er])]])]),
      N (.func .mult [N (.func .mult [N (.func .mult [a, b]), .func .mu [N (.func .exp [gT, er])]]),
        .func .mu [N (.func .exp [gT, x])]])])])

theorem normTerm_mu (t : Term) : N (.func .mu [t]) = .func .mu [N t] :=
  normTerm_kept theorySymbols destructors _ _ (by decide) (by decide) [t]

theorem den_fresh (n : ℕ) : den theorySymbols.toRing (.fresh n : Term) = X (.fresh n) :=
  Tamalean.Metatheory.Theories.DHModule.Honest.den_atom (fun _ _ h => by cases h)

theorem den_mu (t : Term) : den theorySymbols.toRing (.func .mu [t] : Term) = X (.func .mu [t]) :=
  Tamalean.Metatheory.Theories.DHModule.Honest.den_atom fun f args h hf => by
    cases h; rcases hf with h | h | h | h | h <;> cases h

/-- The model's symbols are the module's. -/
theorem fun_exp : (Fun.exp : Fun) = theorySymbols.exp := rfl
theorem fun_add : (Fun.add : Fun) = theorySymbols.add := rfl
theorem fun_mult : (Fun.mult : Fun) = theorySymbols.mult := rfl

/-- The coefficient of a power of `'g'` at `'g'`: its exponent's polynomial. -/
theorem gden_exp_g (e : Term) :
    (gden theorySymbols (N (.func .exp [gT, e]))) gT = den theorySymbols.toRing (N e) := by
  rw [fun_exp, carrier.gden_exp, carrier.const,
    Tamalean.Metatheory.Theories.DHModule.Honest.gden_atom (fun _ _ h => by cases h)]
  simp

/-- `mu` of a power of `'g'`. -/
abbrev M (e : Term) : Term := .func .mu [N (.func .exp [gT, e])]

/-- **A key of two honest long-term keys is not good.** -/
theorem key_not_good {hon : ℕ → Prop} {er t : Term} {na nb nx : ℕ} (hna : hon na) (hnb : hon nb)
    (her : N er = er)
    (hP : (gden theorySymbols t) gT = (den theorySymbols.toRing er + X (.fresh nb) * X (M er)) *
      (X (.fresh nx) + X (.fresh na) * X (M (.fresh nx)))) :
    ¬ Good theorySymbols keyed hon t := by
  refine not_good_of_weight (b := gT) ?_
  rw [hP]
  refine not_weight_le_one_mul (wt hon) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wt, Hon, hna]
  · simp [wt, Hon, hnb]
  · simp [wt, Hon, M]
  · simp [wt, Hon, M]
  · simp [M]
  · simp [M]
  · intro hv
    have hs := isSubterm_of_mem_vars_gden (S := theorySymbols) (t := N (.func .exp [gT, er]))
      (b := gT) (by rw [gden_exp_g, her]; exact hv)
    have := IsSubterm.sizeOf_le hs
    simp [M] at this
    omega
  · intro hv
    rw [MvPolynomial.vars_X, Finset.mem_singleton] at hv
    simp [M] at hv

/-- The exponent of a public key: from `'g'^kb = 'g'^b`, `b`'s polynomial is `kb`'s. -/
theorem den_of_pk {b : Term} {nb : ℕ} (hb : N (.func .exp [gT, .fresh nb]) = N (.func .exp [gT, b])) :
    den theorySymbols.toRing (N b) = X (.fresh nb) := by
  have := congrArg (fun t => (gden theorySymbols t) gT) hb
  simp only [gden_exp_g, carrier.fresh, den_fresh] at this
  exact this.symm

/-- **The initiator's key with an honest responder is never known.** -/
theorem key_unknown {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {er x a b kb : Term} {i j k : ℕ} (her : N er = er) (hx : x.IsFresh)
    (hR₁ : RuleAt dt GenKey i) (ha : LinPremAt dt (.Fr a) i) (haf : a.IsFresh)
    (hR₂ : RuleAt dt GenKey j) (hkb : LinPremAt dt (.Fr kb) j) (hkbf : kb.IsFresh)
    (hb : N (.func .exp [gT, kb]) = N (.func .exp [gT, b]))
    (hk : InState registry dt (.KU (keyTerm er x a b)) k) : False := by
  obtain ⟨na, rfl, hna⟩ := ephUse_of_step (names := names) hR₁ (by decide) ha haf
  obtain ⟨nb, rfl, hnb⟩ := ephUse_of_step (names := names) hR₂ (by decide) hkb hkbf
  obtain ⟨nx, rfl⟩ : ∃ n, x = .fresh n := by
    cases x <;> first | exact ⟨_, rfl⟩ | exact hx.elim
  refine key_not_good (nx := nx) hna hnb her ?_
    (good_of_inState registry carrier rfl table_valid payload frFromFresh htr hfu hk)
  rw [keyTerm, gden_exp_g]
  simp only [fun_add, fun_mult, carrier.den_add, carrier.den_mult, registry.theory.normTerm_idempotent,
    normTerm_mu, den_mu, her, carrier.fresh, den_fresh, den_of_pk hb]
  ring

/-- The responder's key with the initiator's share `'g'^ei` and key `'g'^a`, its own share `'g'^y`
and key `b`, as the search writes it: `(ei + a * mu('g'^ei)) * (y + b * mu('g'^y))`, expanded. -/
def keyTermR (ei y b a : Term) : Term :=
  N (.func .exp [gT, N (.func .add [N (.func .add [N (.func .add [N (.func .mult [ei, y]),
      N (.func .mult [N (.func .mult [b, ei]), .func .mu [N (.func .exp [gT, y])]])]),
      N (.func .mult [N (.func .mult [a, y]), .func .mu [N (.func .exp [gT, ei])]])]),
      N (.func .mult [N (.func .mult [N (.func .mult [b, a]), .func .mu [N (.func .exp [gT, ei])]]),
        .func .mu [N (.func .exp [gT, y])]])])])

/-- **The responder's key with an honest initiator is never known.** -/
theorem key_unknownR {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {ei y a b ka : Term} {i j k : ℕ} (hei : N ei = ei) (hy : y.IsFresh)
    (hR₁ : RuleAt dt GenKey i) (hb : LinPremAt dt (.Fr b) i) (hbf : b.IsFresh)
    (hR₂ : RuleAt dt GenKey j) (hka : LinPremAt dt (.Fr ka) j) (hkaf : ka.IsFresh)
    (ha : N (.func .exp [gT, ka]) = N (.func .exp [gT, a]))
    (hk : InState registry dt (.KU (keyTermR ei y b a)) k) : False := by
  obtain ⟨nb, rfl, hnb⟩ := ephUse_of_step (names := names) hR₁ (by decide) hb hbf
  obtain ⟨na, rfl, hna⟩ := ephUse_of_step (names := names) hR₂ (by decide) hka hkaf
  obtain ⟨ny, rfl⟩ : ∃ n, y = .fresh n := by
    cases y <;> first | exact ⟨_, rfl⟩ | exact hy.elim
  refine key_not_good (nx := ny) hnb hna hei ?_
    (good_of_inState registry carrier rfl table_valid payload frFromFresh htr hfu hk)
  rw [keyTermR, gden_exp_g]
  simp only [fun_add, fun_mult, carrier.den_add, carrier.den_mult, registry.theory.normTerm_idempotent,
    normTerm_mu, den_mu, hei, carrier.fresh, den_fresh, den_of_pk ha]
  ring

/-! ## The secrecy lemmas -/

/-- **`lemma secrecyI`**: the key an initiator agrees on with an uncompromised responder is never
known.
    All I R k #i. AgreeKeyI(I, R, k)@i & not (Ex #c. Compromised(I)@c)
      & not (Ex #c. Compromised(R)@c) ==> not (Ex #j. K(k)@j)
-/
theorem secrecyI : Lemmas.secrecyI := by
  refute_enter
  origin AgreeKeyI
  chase Initiated
  chase SKey
  chase PubKey
  origin K #3
  realize
  exact key_unknown htr hfu (hnv _) h55 h26 h28 h32 h9 h11 h15 (h17.trans h57) h1

/-- **`lemma secrecyR`**: the key a responder agrees on with an uncompromised initiator is never
known, by the same path from the responder's side.
    All R I k #i. AgreeKeyR(R, I, k)@i & not (Ex #c. Compromised(I)@c)
      & not (Ex #c. Compromised(R)@c) ==> not (Ex #j. K(k)@j)
-/
theorem secrecyR : Lemmas.secrecyR := by
  refute_enter
  origin AgreeKeyR
  chase ReceiverSend
  chase SKey
  chase PubKey
  origin K #3
  realize
  exact key_unknownR htr hfu (hnv _) h62 h26 h28 h32 h9 h11 h15 h17 h1

/-- info: 'Tamalean.Examples.DHModule.MQVCase.Secrecy.secrecyI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secrecyI

/-- info: 'Tamalean.Examples.DHModule.MQVCase.Secrecy.secrecyR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms secrecyR

end Tamalean.Examples.DHModule.MQVCase.Secrecy
