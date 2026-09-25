import TamaleanDHExample.Types
import TamaleanDHExample.SignatureOrigin
import TamaleanDHExample.KeySecrecy
import TamaleanDHExample.KeyAlgebra
import TamaleanDHExample.KeyExposure

/-!
# `forward_secrecy` for the signed Diffie–Hellman case study

The upstream lemma (`dh.spthy`):

    All #i A B m. Secret(A, B, m)@i ==>
      (not (Ex #j. K(m)@j)) | (Ex #j. Corrupt(A)@j & j < i) | (Ex #j. Corrupt(B)@j & j < i)

modulo all of `dh.spthy`'s equations.  It is proved in the checker's reading over the base
model `DH.baseRegistry`: Tamarin's full DH group (`builtins: diffie-hellman`) plus the model's
destructors.  `Modulo.holds_of_base` then carries it to `DH.registry`, which adds the ground
verify equation.

Two halves.  **Authentication before `i`:** if neither endpoint was corrupted before the
session, the peer share is honest — signature origin (`SignatureOrigin`) plus long-term-key
secrecy *at time `i`* (`KeySecrecy`).  **Symbolic Diffie–Hellman:** with both exponents honest
ephemerals, the attacker never knows `'g'^(x*y)`.  The invariant is `gd`: every term the
attacker knows is *possible*, i.e. at every DH-layer exponent the coefficient vector over `~x`,
`~y` (`DHGroup.coef`) may mention one of them but never both.  It is closed under construction
at a DH head and — because the closure only needs every argument to be known, `KU` or `KD`
alike — under the KD-side theory rules (`d_exp`, …) too.
-/

namespace TamaleanDHExample.ForwardSecrecy
open TamaleanCore
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory

abbrev Term := protocolSig.GTerm

def cf (n : Nat) (e : Term) : Int :=
  TamaleanTheories.DHGroup.coef theorySymbols.mult theorySymbols.inv theorySymbols.one (.fresh n) e

def allowedB (x y : Nat) (e : Term) : Bool :=
  if x = y then (cf x e == 0 || cf x e == 1)
  else ((cf x e == 0 && cf y e == 0) || (cf x e == 1 && cf y e == 0) ||
    (cf x e == 0 && cf y e == 1))

mutual
def gd (x y : Nat) : Bool → Term → Bool
  | m, .fresh n => m || !(decide (n = x) || decide (n = y))
  | _, .const _ => true
  | _, .func Fun.exp [b, e] => gd x y false b && gd x y true e && allowedB x y e
  | m, .func Fun.mult [a, b] => gd x y m a && gd x y m b
  | m, .func Fun.inv [a] => gd x y m a
  | _, .func Fun.sign [msg, _] => gd x y false msg
  | _, .func Fun.pk _ => true
  | _, .func _ args => gdL x y args
def gdL (x y : Nat) : List Term → Bool
  | [] => true
  | t :: ts => gd x y false t && gdL x y ts
end
open TamaleanTheories.DHGroup

variable {x y : Nat}

local notation "gflatN" => gflat Fun.mult Fun.inv Fun.one
local notation "IsAtomN" => IsGAtom Fun.mult Fun.inv Fun.one

@[simp] theorem gd_fresh (m : Bool) (n : Nat) :
    gd x y m (.fresh n) = (m || !(decide (n = x) || decide (n = y))) := by simp [gd]
@[simp] theorem gd_const (m : Bool) (c : String) : gd x y m (.const c) = true := by simp [gd]
@[simp] theorem gd_exp (m : Bool) (b e : Term) :
    gd x y m (.func .exp [b, e]) = (gd x y false b && gd x y true e && allowedB x y e) := by
  simp [gd]
@[simp] theorem gd_mult (m : Bool) (a b : Term) :
    gd x y m (.func .mult [a, b]) = (gd x y m a && gd x y m b) := by simp [gd]
@[simp] theorem gd_inv (m : Bool) (a : Term) : gd x y m (.func .inv [a]) = gd x y m a := by
  simp [gd]
@[simp] theorem gd_sign (m : Bool) (a b : Term) :
    gd x y m (.func .sign [a, b]) = gd x y false a := by simp [gd]
@[simp] theorem gd_pk (m : Bool) (args : List Term) : gd x y m (.func .pk args) = true := by
  simp [gd]

theorem gdL_iff {l : List Term} : gdL x y l = true ↔ ∀ t ∈ l, gd x y false t = true := by
  induction l with
  | nil => simp [gdL]
  | cons t ts ih => simp [gdL, ih]

/-- the default clause -/
theorem gd_default (m : Bool) (f : Fun) (args : List Term)
    (h1 : ¬ (f = .exp ∧ args.length = 2)) (h2 : ¬ (f = .mult ∧ args.length = 2))
    (h3 : ¬ (f = .inv ∧ args.length = 1)) (h4 : ¬ (f = .sign ∧ args.length = 2))
    (h5 : f ≠ .pk) :
    gd x y m (.func f args) = gdL x y args := by
  rw [gd.eq_8]
  · rintro b e rfl rfl; exact h1 ⟨rfl, rfl⟩
  · rintro a b rfl rfl; exact h2 ⟨rfl, rfl⟩
  · rintro a rfl rfl; exact h3 ⟨rfl, rfl⟩
  · rintro a b rfl rfl; exact h4 ⟨rfl, rfl⟩
  · exact h5

@[simp] theorem gd_one (m : Bool) : gd x y m (.func .one []) = true := by
  rw [gd_default] <;> simp [gdL]

/-- Off the group layer (and off fresh atoms) the mode is irrelevant. -/
theorem gd_mode_atom {t : Term} (ht : IsAtomN t) (hnf : ∀ n, t ≠ .fresh n) (m : Bool) :
    gd x y m t = gd x y false t := by
  match t with
  | .fresh n => exact absurd rfl (hnf n)
  | .const c => simp
  | .func f args =>
    by_cases h1 : f = .exp ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h1
      match args, hl with
      | [b, e], _ => simp
    by_cases h2 : f = .mult ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h2
      match args, hl with
      | [a, b], _ => exact absurd ⟨a, b, rfl⟩ ht.1
    by_cases h3 : f = .inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h3
      match args, hl with
      | [a], _ => exact absurd rfl (ht.2.1 a)
    by_cases h4 : f = .sign ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h4
      match args, hl with
      | [a, b], _ => simp
    by_cases h5 : f = .pk
    · subst h5; simp
    rw [gd_default m f args h1 h2 h3 h4 h5, gd_default false f args h1 h2 h3 h4 h5]

/-- **Mode monotonicity**: a possible term may also sit in an exponent. -/
theorem gd_true_of_false : ∀ t : Term, gd x y false t = true → gd x y true t = true := by
  intro t
  induction t using gInduction (TSig := protocolSig.toGTermSignature) (mult := Fun.mult) (inv := Fun.inv) (one := Fun.one) with
  | mul a b iha ihb =>
      intro h; simp only [gd_mult, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | neg a iha => intro h; simp only [gd_inv] at h ⊢; exact iha h
  | unit => intro _; simp
  | atom t ht =>
      intro h
      by_cases hf : ∃ n, t = .fresh n
      · obtain ⟨n, rfl⟩ := hf; simp
      · push_neg at hf; rwa [gd_mode_atom ht hf]

/-- **`gd` reads the group layer atom by atom.** -/
theorem gd_iff_atoms (m : Bool) : ∀ t : Term,
    gd x y m t = true ↔ ∀ v, InBag v (gflatN t) → gd x y m v = true := by
  intro t
  induction t using gInduction (TSig := protocolSig.toGTermSignature) (mult := Fun.mult) (inv := Fun.inv) (one := Fun.one) with
  | mul a b iha ihb =>
      rw [gd_mult, gflat_mult, Bool.and_eq_true, iha, ihb]
      constructor
      · rintro ⟨ha, hb⟩ v hv
        rcases inBag_gadd hv with h | h
        · exact ha v h
        · exact hb v h
      · intro h
        refine ⟨fun v hv => h v ?_, fun v hv => h v ?_⟩
        · rcases hv with hv | hv
          · exact Or.inl (List.mem_append_left _ hv)
          · exact Or.inr (List.mem_append_left _ hv)
        · rcases hv with hv | hv
          · exact Or.inl (List.mem_append_right _ hv)
          · exact Or.inr (List.mem_append_right _ hv)
  | neg a iha =>
      rw [gd_inv, gflat_inv, iha]
      constructor
      · intro h v hv; exact h v hv.symm
      · intro h v hv; exact h v hv.symm
  | unit => simp [gflat_one, InBag]
  | atom t ht =>
      rw [gflat_atom ht]
      constructor
      · intro h v hv
        rcases hv with hv | hv
        · rw [List.mem_singleton.mp hv]; exact h
        · simp at hv
      · intro h; exact h t (Or.inl (List.mem_singleton_self _))

/-- A possible term has no secret atom in its group layer. -/
theorem cf_zero_of_gd {t : Term} (h : gd x y false t = true) : cf x t = 0 ∧ cf y t = 0 := by
  have hnot : ∀ n, (n = x ∨ n = y) → ¬ InBag (.fresh n) (gflatN t) := by
    intro n hn hin
    have := (gd_iff_atoms false t).mp h _ hin
    rcases hn with rfl | rfl <;> simp at this
  have hc : ∀ n, (n = x ∨ n = y) → cf n t = 0 := by
    intro n hn
    have hn' := hnot n hn
    simp only [cf, coef, gcoef]
    have h1 : List.count (GTerm.fresh n) (gflatN t).1 = 0 :=
      List.count_eq_zero.mpr (fun hm => hn' (Or.inl hm))
    have h2 : List.count (GTerm.fresh n) (gflatN t).2 = 0 :=
      List.count_eq_zero.mpr (fun hm => hn' (Or.inr hm))
    show (List.count _ (gflatN t).1 : Int) - (List.count _ (gflatN t).2 : Int) = 0
    rw [h1, h2]; rfl
  exact ⟨hc x (Or.inl rfl), hc y (Or.inr rfl)⟩


local notation "gNFN" => gNF Fun.mult Fun.inv Fun.one
local notation "gmulN" => gmul Fun.mult Fun.inv Fun.one
local notation "ginvN" => ginv Fun.mult Fun.inv Fun.one

/-- A group normal form over possible atoms is possible. -/
theorem gd_gNF (m : Bool) {X : SBag protocolSig.toGTermSignature}
    (hat : ∀ v, InBag v X → IsAtomN v) (h : ∀ v, InBag v X → gd x y m v = true) :
    gd x y m (gNFN X) = true := by
  rw [gd_iff_atoms, gflat_gNF hat]
  intro v hv
  exact h v (mem_nfPair hv)

theorem gd_gmul (m : Bool) {a b : Term} (ha : gd x y m a = true) (hb : gd x y m b = true) :
    gd x y m (gmulN a b) = true := by
  refine gd_gNF m (atoms_gadd_gflat a b) ?_
  intro v hv
  rcases inBag_gadd hv with h | h
  · exact (gd_iff_atoms m a).mp ha v h
  · exact (gd_iff_atoms m b).mp hb v h

theorem gd_ginv (m : Bool) {a : Term} (ha : gd x y m a = true) : gd x y m (ginvN a) = true := by
  refine gd_gNF m (atoms_swap_gflat a) ?_
  intro v hv
  exact (gd_iff_atoms m a).mp ha v hv.symm

theorem cf_gmul (n : Nat) (a b : Term) : cf n (gmulN a b) = cf n a + cf n b :=
  coef_gmul _ a b

/-- The allowed secret part depends only on the two secret coefficients. -/
theorem allowedB_congr {e e' : Term} (hx : cf x e = cf x e') (hy : cf y e = cf y e') :
    allowedB x y e = allowedB x y e' := by
  simp only [allowedB, hx, hy]

theorem allowedB_gmul {e t : Term} (he : allowedB x y e = true) (ht : gd x y false t = true) :
    allowedB x y (gmulN e t) = true := by
  obtain ⟨h1, h2⟩ := cf_zero_of_gd ht
  rw [allowedB_congr (e' := e) (by rw [cf_gmul, h1, Int.add_zero])
    (by rw [cf_gmul, h2, Int.add_zero])]
  exact he

theorem allowedB_of_gd {t : Term} (ht : gd x y false t = true) : allowedB x y t = true := by
  obtain ⟨h1, h2⟩ := cf_zero_of_gd ht
  simp [allowedB, h1, h2]

local notation "expTopN" =>
  TamaleanTheories.DHMonoid.expTop Fun.exp Fun.one Fun.DH_neutral (gmul Fun.mult Fun.inv Fun.one)

/-- **The exponent layer preserves possibility.** -/
theorem gd_expTop {b e : Term} (hb : gd x y false b = true) (he : gd x y false e = true) :
    gd x y false (expTopN b e) = true := by
  by_cases he1 : e = .func Fun.one []
  · subst he1; rw [TamaleanTheories.DHMonoid.expTop_one]; exact hb
  by_cases hbn : b = .func Fun.DH_neutral []
  · subst hbn; rw [TamaleanTheories.DHMonoid.expTop_neutral he1]
    rw [gd_default] <;> simp [gdL]
  by_cases hba : TamaleanCore.Spine.IsApp Fun.exp b
  · obtain ⟨b', e', rfl⟩ := hba
    simp only [gd_exp, Bool.and_eq_true] at hb
    obtain ⟨⟨hb', he'⟩, hal⟩ := hb
    rw [TamaleanTheories.DHMonoid.expTop_exp he1]
    split
    · exact hb'
    · simp only [gd_exp, Bool.and_eq_true]
      exact ⟨⟨hb', gd_gmul true he' (gd_true_of_false e he)⟩, allowedB_gmul hal he⟩
  · rw [TamaleanTheories.DHMonoid.expTop_other he1 hbn hba]
    simp only [gd_exp, Bool.and_eq_true]
    exact ⟨⟨hb, gd_true_of_false e he⟩, allowedB_of_gd he⟩

/-- Everything but `exp` at arity two is possible when its arguments are. -/
theorem gd_func_of_args (f : Fun) (args : List Term) (hf : ¬ (f = .exp ∧ args.length = 2))
    (h : ∀ a ∈ args, gd x y false a = true) : gd x y false (.func f args) = true := by
  by_cases h2 : f = .mult ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := h2
    match args, hl, h with
    | [a, b], _, h => simp only [gd_mult, Bool.and_eq_true]; exact ⟨h a (by simp), h b (by simp)⟩
  by_cases h3 : f = .inv ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h3
    match args, hl, h with
    | [a], _, h => rw [gd_inv]; exact h a (by simp)
  by_cases h4 : f = .sign ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := h4
    match args, hl, h with
    | [a, b], _, h => rw [gd_sign]; exact h a (by simp)
  by_cases h5 : f = .pk
  · subst h5; simp
  rw [gd_default false f args hf h2 h3 h4 h5, gdL_iff]
  exact h

/-- **`theory_head_closure`, positive form**: the DH group's normalizing constructor maps
possible arguments to a possible term. -/
theorem gd_top (f : Fun) (args : List Term) (h : ∀ a ∈ args, gd x y false a = true) :
    gd x y false (TamaleanTheories.DHGroup.top theorySymbols f args) = true := by
  match args, h with
  | [a], h =>
      by_cases hf : f = .inv
      · subst hf
        rw [show TamaleanTheories.DHGroup.top theorySymbols Fun.inv [a] = ginvN a from
          TamaleanTheories.DHGroup.top_inv theorySymbols a]
        exact gd_ginv false (h a (by simp))
      · rw [show TamaleanTheories.DHGroup.top theorySymbols f [a] = .func f [a] by
          simp [TamaleanTheories.DHGroup.top, theorySymbols, hf]]
        exact gd_func_of_args f [a] (by simp) h
  | [a, b], h =>
      by_cases hm : f = .mult
      · subst hm
        rw [show TamaleanTheories.DHGroup.top theorySymbols Fun.mult [a, b] = gmulN a b from
          TamaleanTheories.DHGroup.top_mult theorySymbols a b]
        exact gd_gmul false (h a (by simp)) (h b (by simp))
      by_cases he : f = .exp
      · subst he
        rw [show TamaleanTheories.DHGroup.top theorySymbols Fun.exp [a, b] = expTopN a b from
          TamaleanTheories.DHGroup.top_exp theorySymbols a b]
        exact gd_expTop (h a (by simp)) (h b (by simp))
      · rw [show TamaleanTheories.DHGroup.top theorySymbols f [a, b] = .func f [a, b] by
          simp [TamaleanTheories.DHGroup.top, theorySymbols, hm, he]]
        exact gd_func_of_args f [a, b] (by simp [he]) h
  | [], h =>
      rw [show TamaleanTheories.DHGroup.top theorySymbols f [] = .func f [] from rfl]
      exact gd_func_of_args f [] (by simp) h
  | a :: b :: c :: rest, h =>
      rw [show TamaleanTheories.DHGroup.top theorySymbols f (a :: b :: c :: rest) =
        .func f (a :: b :: c :: rest) from rfl]
      exact gd_func_of_args f _ (by simp) h

/-! ## Registry-level closure: construction, the DH collapse, deconstruction -/

open TamaleanDHExample.Types (registry_standard registry_split normFact_of_mem setupBob_facts
  fun_cases norm_argwise)

local notation "N" => registry.theory.normTerm

theorem dhSym_of_theory {f : Fun}
    (hf : (TamaleanTheories.DHGroup.rtheory theorySymbols).isOpaque f = false) :
    TamaleanDHExample.KeyExposure.dhSym f = true := by
  revert hf; cases f <;> decide

/-- **Construction closure** at every non-destructor head (argument-wise or DH). -/
theorem gd_nrm_func (f : Fun) (hnd : protocolSig.isDestructor f = false) (as : List Term)
    (h : ∀ a ∈ as, gd x y false (N a) = true) : gd x y false (N (.func f as)) = true := by
  have h' : ∀ a ∈ as.map N, gd x y false a = true := by
    intro a ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha; exact h c hc
  rcases fun_cases f hnd with hop | hop
  · rw [norm_argwise hop]
    refine gd_func_of_args f _ ?_ h'
    rintro ⟨rfl, _⟩; exact absurd hop (by decide)
  · have e : N (.func f as) = TamaleanTheories.DHGroup.top theorySymbols f (as.map N) :=
      TamaleanDHExample.KeyExposure.nrm_dh (dhSym_of_theory hop) as
    rw [e]
    exact gd_top f _ h'

/-- **`theory_head_closure`** in the requested shape: at a DH symbol, an impossible normal form
had an impossible argument.  (The incoming KD-side theory rule reuses exactly this.) -/
theorem theory_head_closure {f : Fun} (hf : TamaleanDHExample.KeyExposure.dhSym f = true)
    (as : List Term) (h : gd x y false (N (.func f as)) = false) :
    ∃ a ∈ as, gd x y false (N a) = false := by
  by_contra hne
  push_neg at hne
  have hall : ∀ a ∈ as.map N, gd x y false a = true := by
    intro a ha; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    simpa using hne c hc
  have e : N (.func f as) = TamaleanTheories.DHGroup.top theorySymbols f (as.map N) :=
    TamaleanDHExample.KeyExposure.nrm_dh hf as
  rw [e, gd_top f _ hall] at h
  exact Bool.noConfusion h

/-- **Deconstruction closure**: each of the six axioms yields a possible term from a possible
`KD` carrier. -/
theorem gd_kd {ax : GLawfulRewriteRule protocolSig.toGTermSignature} (hax : ax ∈ axioms)
    (ρ : protocolSig.TermValuation)
    (hcar : ∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true →
      gd x y false (N (c.eval ρ)) = true) :
    gd x y false (N (ax.rule.rhs.eval ρ)) = true := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl <;>
    have h := hcar _ (List.mem_singleton_self _) rfl <;>
    simp only [extractAxiom, ex1Axiom, ex2Axiom, ex3Axiom, ex4Axiom, ex5Axiom,
      GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      TamaleanDHExample.KeyAlgebra.normTerm_sign, TamaleanDHExample.KeyAlgebra.normTerm_format,
      gd_sign] at h ⊢
  · exact h
  all_goals
    rw [gd_default] at h <;> simp_all [gdL]

/-! ## The secret -/

theorem cf_fresh (n m : Nat) : cf n (.fresh m) = if n = m then 1 else 0 := by
  rw [cf, TamaleanDHExample.KeyAlgebra.coef_fresh]
  simp

theorem allowedB_fresh (n : Nat) : allowedB x y (.fresh n) = true := by
  simp only [allowedB, cf_fresh]
  by_cases hxy : x = y <;> by_cases hx : x = n <;> by_cases hy : y = n <;> simp_all

/-- An honest share `'g'^~n` is possible. -/
theorem gd_gpow_fresh (n : Nat) : gd x y false (N (.func .exp [.const "g", .fresh n])) = true := by
  rw [TamaleanDHExample.KeyAlgebra.normTerm_gpow_fresh]
  simp [allowedB_fresh]

/-- **The honest session key `'g'^(x*y)` is impossible.** -/
theorem gd_key_false :
    gd x y false (.func .exp [.const "g", gmulN (.fresh y) (.fresh x)]) = false := by
  simp only [gd_exp, Bool.and_eq_false_iff]
  right
  simp only [allowedB, cf_gmul, cf_fresh]
  by_cases hxy : x = y
  · simp_all
  · have hyx : ¬ y = x := fun h => hxy h.symm
    simp [hxy, hyx]

/-! ## Trace level: the possibility invariant -/

open TamaleanCore.KnowledgeInvariant TamaleanCore.DerivedSources

theorem gd_of_const {t : Term} (h : t.IsConst) : gd x y false t = true := by
  cases t with
  | const c => simp
  | fresh _ => exact h.elim
  | func _ _ => exact h.elim

/-- `~n` is an honest ephemeral: its `Fr` was consumed by `Alice_send` or `Bob_recvAndSend`. -/
def EphUse (dt : GDetailedTrace protocolSig) (n : Nat) : Prop :=
  ∃ r, ∃ hr : r < dt.length, GFact.Fr (.fresh n : Term) ∈ filterLinear (dt[r]'hr).premise ∧
    ((dt[r]'hr).lawfulRule = Alice_send ∨ (dt[r]'hr).lawfulRule = Bob_recvAndSend)

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

theorem alice_send_ne_register : Alice_send ≠ Register_key := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Alice_send, Alice_sendRule, Register_key, Register_keyRule] at this
theorem bob_ne_register : Bob_recvAndSend ≠ Register_key := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Bob_recvAndSend, Bob_recvAndSendRule, Register_key, Register_keyRule] at this
theorem alice_send_ne_genFresh : Alice_send ≠ AttackerRules.genFresh protocolSig := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Alice_send, Alice_sendRule, AttackerRules.genFresh] at this
theorem bob_ne_genFresh : Bob_recvAndSend ≠ AttackerRules.genFresh protocolSig := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Bob_recvAndSend, Bob_recvAndSendRule, AttackerRules.genFresh] at this

section Trace

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique)

include htr in
theorem consumes_of_premise {r : Nat} (hr : r < dt.length) {k : Nat}
    (hk : GFactPattern.Fr (.metaVar ⟨k⟩) ∈ (dt[r]'hr).lawfulRule.rule.premises) :
    GFact.Fr (N ((dt[r]'hr).valuation ⟨k⟩)) ∈ filterLinear (dt[r]'hr).premise := by
  have hth := registry.step_theory htr hr
  refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
  rw [GStep.mem_premise]
  exact ⟨_, hk, by simp [hth]⟩

include htr hfu in
/-- An honest ephemeral is never a registered long-term key. -/
theorem EphUse.ne_register {n : Nat} (he : EphUse dt n) {r : Nat} (hr : r < dt.length)
    (hrule : (dt[r]'hr).lawfulRule = Register_key)
    (hc : GFact.Fr (.fresh n) ∈ filterLinear (dt[r]'hr).premise) : False := by
  obtain ⟨r', hr', hc', hrule'⟩ := he
  have := fresh_consumed_unique frFromFresh htr hfu hr hr' hc hc'
  subst this
  rcases hrule' with h | h <;> rw [h] at hrule
  · exact alice_send_ne_register hrule
  · exact bob_ne_register hrule

/-- A term valuation given by a list of values. -/
private def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

include htr in
/-- `!Sk(a, s)`: `s`'s `Fr` was consumed by a `Register_key` step. -/
theorem sk_consumed {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a s : Term} (h : GFact.ProtoFact Fact.Sk [a, s] ∈ state) :
    ∃ r, ∃ hr : r < dt.length, (dt[r]'hr).lawfulRule = Register_key ∧
      GFact.Fr s ∈ filterLinear (dt[r]'hr).premise := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hna, hns⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Sk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory (valOf [a, s]) ∈ state := by
    simpa [valOf, hna, hns] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  have hc := consumes_of_premise htr hp (k := 0) (by rw [hrule]; simp [Register_key,
    Register_keyRule])
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and, valOf] at hSk
    obtain ⟨_, hsv⟩ := hSk
    have hS : N ((dt[p]'hp).valuation ⟨0⟩) = s := by rw [← hsv]; simpa using hns
    rw [hS] at hc
    exact ⟨p, hp, hrule, hc⟩
  · simp at hPubk
  · simp at hOut

/-! ### Steps that log `KU` (copied from the concurrent `KeySecrecy.lean`) -/

theorem ku_conclusion_of_label {step : GStep protocolSig} {pat : protocolSig.GTermPattern}
    (hC : step.lawfulRule.rule.conclusions = [.KU pat])
    (hA : step.lawfulRule.rule.actions = [.KU pat]) {t : Term}
    (h : GAction.KU t ∈ step.label) : GFact.KU t ∈ step.conclusion := by
  rw [GStep.label, hA] at h
  rw [GStep.conclusion, hC]
  simp only [List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton,
    evalT_actKU, GAction.KU.injEq] at h
  simp [h]

omit htr hfu in
theorem ku_label_rule {step : GStep protocolSig} (hmem : step.lawfulRule ∈ registry.rules)
    {t : Term} (h : GAction.KU t ∈ step.label) :
    step.lawfulRule = AttackerRules.coerce protocolSig ∨
      step.lawfulRule = AttackerRules.pub protocolSig ∨
      step.lawfulRule = AttackerRules.genFresh protocolSig ∨
      ∃ f, protocolSig.isDestructor f = false ∧
        step.lawfulRule.rule = AttackerRules.kuApplyRule protocolSig f := by
  rcases rule_cases registry_split hmem with hb | ⟨f, hf, hku⟩ | ⟨ax, _, hkd⟩ | hps
  · rcases hb with h' | h' | h' | h' | h' | h' | h'
    · rw [GStep.label, h'] at h
      simp [AttackerRules.fr, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rw [GStep.label, h'] at h
      simp [AttackerRules.isend, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.irecv] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.iequality] at h
  · exact .inr (.inr (.inr ⟨f, hf, hku⟩))
  · rw [GStep.label, hkd] at h; simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at h
  · rcases hps with ⟨f, -, -, i, -, hkdt⟩ | hps
    · -- a theory-deconstruction step (`d_exp`, …) logs no action at all
      obtain ⟨ap, hap, -⟩ := GStep.mem_label.mp h
      rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
    · obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
      obtain ⟨s, args, rfl⟩ := registry_split.action_shape hps hap
      simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at hev

/-! ### The cases (generic in the goal `G`) -/

/-- The term predicate: impossible terms. -/
abbrev Bad (x y : Nat) (T : Term) : Prop := gd x y false T = false

omit htr hfu in
theorem case_ctor {G : Nat → Prop} : ∀ p, Below registry dt (Bad x y) G p →
    ∀ q (hq : q < dt.length), q < p →
    ∀ (f : Fun) (as : List Term), protocolSig.isDestructor f = false →
    (∀ c ∈ as, KUAt registry dt q (N c)) →
    GAction.KU (N (.func f as)) ∈ (dt[q]'hq).label →
    Bad x y (N (.func f as)) → G p := by
  intro p below q _ hqp f as hnd hargs _ hbad
  by_contra hG
  have : gd x y false (N (.func f as)) = true := by
    refine gd_nrm_func f hnd as (fun c hc => ?_)
    by_contra hc'
    exact hG (below q hqp _ (by simpa using hc') (.inl (hargs c hc)))
  simp only [Bad, this] at hbad; exact Bool.noConfusion hbad

omit htr hfu in
/-- **A theory-headed conclusion with every argument known** (`KU` or `KD`): the construction
case at a DH head, and verbatim the case the planned KD-side theory rule
`[KD xᵢ, KU xⱼ (j ≠ i)] → [KD f(x₁…xₙ)]` adds to `knowledge_induction`. -/
theorem case_theory_head {G : Nat → Prop} {p : Nat} (below : Below registry dt (Bad x y) G p)
    {q : Nat} (hqp : q < p) {f : Fun}
    (hf : (TamaleanTheories.DHGroup.rtheory theorySymbols).isOpaque f = false) (as : List Term)
    (hargs : ∀ c ∈ as, KnownAt registry dt q (N c)) (hbad : Bad x y (N (.func f as))) :
    G p := by
  obtain ⟨c, hc, hbc⟩ := theory_head_closure (dhSym_of_theory hf) as hbad
  exact below q hqp _ hbc (hargs c hc)

omit htr hfu in
theorem case_kd {G : Nat → Prop} : ∀ p, Below registry dt (Bad x y) G p →
    ∀ q (hq : q < dt.length), q < p →
    ∀ ax ∈ axioms, (dt[q]'hq).lawfulRule = AttackerRules.kdApply protocolSig ax →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true →
      KDAt registry dt q (N (c.eval (dt[q]'hq).valuation))) →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = false →
      KUAt registry dt q (N (c.eval (dt[q]'hq).valuation))) →
    Bad x y (N (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p := by
  intro p below q hq hqp ax hax _ hcar _ hbad
  by_contra hG
  have : gd x y false (N (ax.rule.rhs.eval (dt[q]'hq).valuation)) = true := by
    refine gd_kd hax _ (fun c hc hocc => ?_)
    by_contra hc'
    exact hG (below q hqp _ (by simpa using hc') (.inr (hcar c hc hocc)))
  simp only [Bad, this] at hbad; exact Bool.noConfusion hbad


omit htr hfu in
/-- **Theory deconstruction** (`d_exp` and friends).  Every argument was known, so this is
`case_theory_head` — the DH-secrecy invariant does not care whether an argument was learned by
construction or by deconstruction. -/
theorem case_kdTheory {G : Nat → Prop} : ∀ p, Below registry dt (Bad x y) G p →
    ∀ q, q < dt.length → q < p →
    ∀ f ∈ builtinSymbols, protocolSig.isDestructor f = false →
    ∀ (as : List Term) (i : Nat) (hi : i < as.length),
    KDAt registry dt q (N (as[i]'hi)) →
    (∀ j (hj : j < as.length), j ≠ i → KUAt registry dt q (N (as[j]'hj))) →
    (∀ c ∈ as, KnownAt registry dt q (N c)) →
    Bad x y (N (.func f as)) → G p := by
  intro p below q _ hqp f hf _ as _ _ _ _ hknown hbad
  have hop : (TamaleanTheories.DHGroup.rtheory theorySymbols).isOpaque f = false := by
    simp only [builtinSymbols, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  exact case_theory_head below hqp hop as hknown hbad

end Trace

@[simp] theorem normTerm_pk (a : Term) : N (.func Fun.pk [a]) = .func Fun.pk [N a] := rfl

@[simp] theorem gd_format (m : Bool) (a b c d e : Term) :
    gd x y m (.func .format [a, b, c, d, e]) = gdL x y [a, b, c, d, e] := by
  rw [gd_default] <;> simp

theorem gd_fresh_bad {t : Term} (ht : t.IsFresh) (h : gd x y false t = false) :
    ∃ n, t = .fresh n ∧ (n = x ∨ n = y) := by
  cases t with
  | fresh n =>
      refine ⟨n, rfl, ?_⟩
      simp only [gd_fresh, Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_false,
        Bool.or_eq_true, decide_eq_true_eq] at h
      exact h
  | const _ => exact ht.elim
  | func _ _ => exact ht.elim

theorem gd_share {t : Term} (ht : (N t).IsFresh) :
    gd x y false (N (.func .exp [.const "g", t])) = true := by
  obtain ⟨n, hn⟩ : ∃ n, N t = .fresh n := by
    cases h : N t with
    | fresh n => exact ⟨n, rfl⟩
    | const _ => rw [h] at ht; exact ht.elim
    | func _ _ => rw [h] at ht; exact ht.elim
  have e := TamaleanDHExample.KeyAlgebra.normTerm_exp_normTerm_exp (.const "g") t
  simp only [TamaleanDHExample.KeyAlgebra.expT] at e
  rw [← e, hn]
  exact gd_gpow_fresh n

section Out

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) (hx : EphUse dt x) (hy : EphUse dt y)

include htr hfu hx hy in
/-- **Network receipt.**  Every honest output is possible, given that the step's inputs were. -/
theorem case_out {G : Nat → Prop} : ∀ p, Below registry dt (Bad x y) G p →
    ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → Bad x y T → G p := by
  intro p below r hr hrp hmem hside ⟨s, hpre, hprem⟩ T hOut hbad
  by_contra hG
  -- an input known before `r` is possible
  have possible_of_known : ∀ j, j < r → ∀ U, KnownAt registry dt j U → gd x y false U = true := by
    intro j hj U hK
    by_contra hU
    exact hG (below j (Nat.lt_trans hj hrp) U (by simpa using hU) hK)
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  simp only [Bad] at hbad
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · -- Register_key: `Out(pk(~k))`: `pk` shields
    rw [GStep.conclusion, h] at hOut
    simp [Register_key, Register_keyRule, hth] at hOut
    rw [hOut, gd_pk] at hbad
    exact Bool.noConfusion hbad
  · -- Corrupt_Ltk: `Out(~k)` with `!Sk(A, ~k)`: `~k` is a long-term key, no ephemeral
    rw [GStep.conclusion, h] at hOut
    simp [Corrupt_Ltk, Corrupt_LtkRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hbad
    obtain ⟨n, hn, hnxy⟩ := gd_fresh_bad hfr hbad
    have hSk : GFact.ProtoFact Fact.Sk [N ((dt[r]'hr).valuation ⟨0⟩),
        N ((dt[r]'hr).valuation ⟨1⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      exact ⟨_, List.mem_singleton_self _, by simp [hth]⟩
    obtain ⟨r0, hr0, hrule0, hcons0⟩ := sk_consumed htr hpre hSk
    rw [hn] at hcons0
    rcases hnxy with rfl | rfl
    · exact hx.ne_register htr hfu hr0 hrule0 hcons0
    · exact hy.ne_register htr hfu hr0 hrule0 hcons0
  · -- Alice_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Alice_init, Alice_initRule] at hOut
  · -- Alice_send: `Out('g'^~x)`: a share
    rw [GStep.conclusion, h] at hOut
    simp [Alice_send, Alice_sendRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by rw [h]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut, gd_share hfr] at hbad
    exact Bool.noConfusion hbad
  · -- Alice_recvAndSend: every field of the output is a field of the input
    rw [GStep.conclusion, h] at hOut
    simp [Alice_recvAndSend, Alice_recvAndSendRule, hth] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hIn : GFact.In (.func Fun.sign [.func Fun.format [.const "0", N (ρ ⟨2⟩), N (ρ ⟨1⟩),
        N (.func Fun.exp [.const "g", ρ ⟨5⟩]), N (ρ ⟨6⟩)], N (ρ ⟨4⟩)]) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      simp [hth, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    have hin := possible_of_known j hjr _ (.inl hKU)
    simp only [gd_sign, gd_format, gdL, Bool.and_eq_true, gd_const, true_and] at hin
    rw [hOut] at hbad
    simp only [gd_sign, gd_format, gdL, gd_const, true_and, hin.1, hin.2.1, hin.2.2.1,
      hin.2.2.2.1, Bool.true_and] at hbad
    exact Bool.noConfusion hbad
  · -- Bob_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_init, Bob_initRule] at hOut
  · -- Bob_recvAndSend: public names, the received `X`, and a share
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recvAndSend, Bob_recvAndSendRule, hth] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by
      rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    have hIn : GFact.In (N (ρ ⟨6⟩)) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨.In (.metaVar ⟨6⟩), by simp [Bob_recvAndSend, Bob_recvAndSendRule], ?_⟩
      simp [hth, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    have hX := possible_of_known j hjr _ (.inl hKU)
    have hSetup : GFact.ProtoFact Fact.Setup_Bob [N (ρ ⟨0⟩), N (ρ ⟨1⟩), N (ρ ⟨2⟩),
        N (ρ ⟨3⟩), N (ρ ⟨4⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, hρ]
    obtain ⟨hbc, hac, -⟩ := setupBob_facts htr hpre hSetup
    rw [hOut] at hbad
    simp only [gd_sign, gd_format, gdL, gd_const, true_and, gd_of_const hbc, gd_of_const hac,
      hX, gd_share hfr, Bool.true_and] at hbad
    exact Bool.noConfusion hbad
  · -- Bob_recv: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recv, Bob_recvRule] at hOut

end Out


section Atom

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) (hx : EphUse dt x) (hy : EphUse dt y)

include htr hfu hx hy in
/-- **Atoms.**  An impossible atom is `~x` or `~y`.  The step that logged `KU` of it is
classified (`ku_label_rule`); `gen_fresh` would consume the ephemeral's `Fr`, and the two
recursive possibilities go to the outer induction hypothesis (goal capped at `p`). -/
theorem case_atom {p : Nat}
    (ih : ∀ m < p, ∀ T, Bad x y T → KnownAt registry dt m T → False) :
    ∀ p₀ q (hq : q < dt.length), q < p₀ → ∀ T, Bad x y T → (T.IsConst ∨ T.IsFresh) →
      GAction.KU T ∈ (dt[q]'hq).label → p₀ ≤ p → False := by
  intro p₀ q hq hqp₀ T hbad hat hlab hp₀
  have lift : ∀ U, Bad x y U → KnownAt registry dt q U → False :=
    fun U hU hK => ih q (Nat.lt_of_lt_of_le hqp₀ hp₀) U hU hK
  simp only [Bad] at hbad
  rcases hat with hc | hf
  · rw [gd_of_const hc] at hbad; exact Bool.noConfusion hbad
  obtain ⟨n, rfl, hn⟩ := gd_fresh_bad hf hbad
  have hth : (dt[q]'hq).theory = registry.theory := registry.step_theory htr hq
  obtain ⟨s0, _, hpre0, htrans⟩ := htr.choose_spec.decompose hq
  rcases ku_label_rule (registry.rule_mem_of_traces htr hq) hlab with h | h | h | ⟨f, hnd, h⟩
  · -- coerce: `KD(~n)` was known after `q` steps
    have hconcl := ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl)
      (by rw [h]; rfl) hlab
    rw [GStep.conclusion, h] at hconcl
    simp [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id, hth] at hconcl
    have hKD : GFact.KD (.fresh n) ∈ s0 := by
      apply htrans.premise_avail
      rw [GStep.mem_premise, h]
      exact ⟨.KD AttackerRules.x, by simp [AttackerRules.coerce], by
        simp [AttackerRules.x, AttackerRules.x_id, hth, hconcl]⟩
    exact lift _ hbad (.inr ⟨s0, hpre0, hKD⟩)
  · -- pub: a constant
    have hconcl := ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl)
      (by rw [h]; rfl) hlab
    exact (AttackerRules.pub_concludes_const hq h hconcl htrans.side).elim
  · -- gen_fresh: it would consume the ephemeral's `Fr`
    have hconcl := ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl)
      (by rw [h]; rfl) hlab
    have heph : EphUse dt n := by rcases hn with rfl | rfl <;> assumption
    obtain ⟨r, hr, hcons, hrule⟩ := heph
    refine AttackerRules.genFresh_not_producer frFromFresh htr hfu hq hr h hconcl hcons ?_
    rcases hrule with e | e <;> rw [e]
    · exact alice_send_ne_genFresh
    · exact bob_ne_genFresh
  · -- construction collapsing onto `~n`: an impossible argument, known after `q` steps
    have hconcl := ku_conclusion_of_label (by rw [h]; rfl) (by rw [h]; rfl) hlab
    set as : List Term :=
      (List.range (protocolSig.funArity f)).map fun k => (dt[q]'hq).valuation ⟨k⟩ with has
    have hT : (.fresh n : Term) = N (.func f as) := by
      rw [GStep.conclusion, h] at hconcl
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func,
        List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
      rw [hconcl, hth]
    by_contra hne
    have hall : gd x y false (N (.func f as)) = true := by
      refine gd_nrm_func f hnd as (fun c hc => ?_)
      by_contra hc'
      have hKU : KUAt registry dt q (N c) := by
        rw [has, List.mem_map] at hc
        obtain ⟨k, hk, rfl⟩ := hc
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        refine ⟨.KU (.metaVar ⟨k⟩), ?_, by simp [hth]⟩
        simp only [AttackerRules.kuApplyRule, List.mem_map]
        exact ⟨.metaVar ⟨k⟩, ⟨k, hk, rfl⟩, rfl⟩
      exact lift _ (by simpa [Bad] using hc') (.inl hKU)
    rw [← hT, hbad] at hall
    exact Bool.noConfusion hall

end Atom


/-! ## The possibility invariant, assembled -/

section Invariant

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique)

include htr hfu in
/-- **The symbolic Diffie–Hellman invariant.**  If `~x` and `~y` are honest ephemerals (their
`Fr` consumed by `Alice_send` / `Bob_recvAndSend`), everything the attacker ever knows is
possible: in particular no known term's exponent carries both `~x` and `~y`.  No hypothesis
about corruption: forward secrecy is exactly that corrupting long-term keys never helps. -/
theorem possible_invariant (hx : EphUse dt x) (hy : EphUse dt y) :
    ∀ p T, KnownAt registry dt p T → gd x y false T = true := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  have ih' : ∀ m < p, ∀ T, Bad x y T → KnownAt registry dt m T → False := by
    intro m hm T hb hK
    have := ih m hm T hK
    simp only [Bad, this] at hb
    exact Bool.noConfusion hb
  have key := knowledge_induction registry_standard registry_split htr (Bad x y)
    (fun p₀ => p₀ ≤ p → False)
    (fun p₀ p₁ h01 hG hp₁ => hG (Nat.le_trans h01 hp₁))
    (case_atom htr hfu hx hy ih') (fun p₀ => case_ctor p₀)
    (case_out htr hfu hx hy) (fun p₀ => case_kd p₀) (fun p₀ => case_kdTheory p₀)
  intro T hK
  by_contra hT
  exact key p T (by simpa [Bad] using hT) hK (Nat.le_refl p)

include htr hfu in
/-- **DH secrecy.**  The attacker never knows `'g'^(y*x)` for honest ephemerals `~x`, `~y`. -/
theorem dh_key_secret (hx : EphUse dt x) (hy : EphUse dt y) (p : Nat) :
    ¬ KnownAt registry dt p (.func .exp [.const "g", gmulN (.fresh y) (.fresh x)]) := by
  intro hK
  have := possible_invariant htr hfu hx hy p _ hK
  rw [gd_key_false] at this
  exact Bool.noConfusion this

end Invariant

end TamaleanDHExample.ForwardSecrecy


/-! # Assembly: `forward_secrecy` (signature origin + key secrecy + DH secrecy) -/

namespace TamaleanDHExample.ForwardSecrecy.Assembly

open TamaleanCore TamaleanCore.KnowledgeInvariant
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory
open TamaleanDHExample.Types (registry_split)
open TamaleanDHExample.ForwardSecrecy (EphUse dh_key_secret)

local notation "N" => registry.theory.normTerm

/-- A `K(t)` action is logged only by `isend`, which consumed `KU(t)`. -/
theorem kuAt_of_K_label {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {j : Nat} (hj : j < dt.length) {t : protocolSig.GTerm}
    (h : GAction.K t ∈ (dt[j]'hj).label) : KUAt registry dt j t := by
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose hj
  have hth : (dt[j]'hj).theory = registry.theory := registry.step_theory htr hj
  refine ⟨s₁, hpre, ht.premise_avail _ ?_⟩
  have hmem := registry.rule_mem_of_traces htr hj
  rcases rule_cases registry_split hmem with hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | hps
  · rcases hb with h' | h' | h' | h' | h' | h' | h' <;> rw [GStep.label, h'] at h
    · simp [AttackerRules.fr, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · simp [AttackerRules.coerce] at h
    · simp [AttackerRules.pub] at h
    · simp [AttackerRules.genFresh] at h
    · simp [AttackerRules.isend, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
      rw [GStep.mem_premise, h']
      exact ⟨.KU AttackerRules.x, by simp [AttackerRules.isend], by
        simp [AttackerRules.x, AttackerRules.x_id, h, hth]⟩
    · simp [AttackerRules.irecv] at h
    · simp [AttackerRules.iequality] at h
  · rw [GStep.label, hku] at h; simp [AttackerRules.kuApplyRule] at h
  · rw [GStep.label, hkd] at h; simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at h
  · rcases hps with ⟨f, -, -, i, -, hkdt⟩ | hps
    · -- a theory-deconstruction step (`d_exp`, …) logs no action at all
      obtain ⟨ap, hap, -⟩ := GStep.mem_label.mp h
      rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
    · obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
      obtain ⟨s, args, rfl⟩ := registry_split.action_shape hps hap
      simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at hev

/-- The shared key of two honest shares, normalized. -/
theorem key_nf {Y e : protocolSig.GTerm} {z : protocolSig.GTerm} {a b : Nat}
    (hY : N Y = N (.func .exp [.const "g", z])) (hz : N z = .fresh b) (he : N e = .fresh a) :
    N (.func .exp [Y, e]) =
      .func .exp [.const "g", TamaleanTheories.DHGroup.gmul Fun.mult Fun.inv Fun.one
        (.fresh b) (.fresh a)] := by
  have e1 := TamaleanDHExample.KeyAlgebra.normTerm_exp_normTerm_base Y e
  have e2 := TamaleanDHExample.KeyAlgebra.normTerm_exp_normTerm_exp (N Y) e
  have e3 := TamaleanDHExample.KeyAlgebra.normTerm_exp_normTerm_exp (.const "g") z
  have e4 := TamaleanDHExample.KeyAlgebra.normTerm_exp_normTerm_base
    (TamaleanDHExample.KeyAlgebra.expT (.const "g") (.fresh b)) (.fresh a)
  simp only [TamaleanDHExample.KeyAlgebra.expT] at e1 e2 e3 e4
  rw [← e1, ← e2, he, hY, ← e3, hz, e4]
  exact TamaleanDHExample.KeyAlgebra.normTerm_key_fresh a b

abbrev fsFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B m #i.
      Secret(A, B, m) @ #i
        ==> (not (Ex #j. K(m) @ #j))
          | (Ex #j. Corrupt(A) @ #j & #j < #i)
          | (Ex #k. Corrupt(B) @ #k & #k < #i)

example : TamaleanDHExample.Properties.forwardSecrecy = ModuloTheory.Holds DH.registry fsFormula :=
  rfl

theorem fs_checker : fsFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro A _ B _ m _ i hSec
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent,
    GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms, GActionPattern.eval] at hSec ⊢
  obtain ⟨hi, hmem, hrule, _hside, _s₁, _hpre, _hprem⟩ := actionAtIdx_origin htr hSec
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hps := protoAction_emitter registry_split hrule hmem
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hps
  -- the `K(m)` disjunct, from an impossible `m`
  have noK : ∀ M : protocolSig.GTerm, (∀ p, ¬ KnownAt registry dt p M) →
      ∀ j, ¬ dt.actionAtIdx (GAction.K M) j := by
    intro M hM j ⟨hj, hl⟩
    exact hM j (.inl (kuAt_of_K_label htr hj hl))
  rcases hps with h | h | h | h | h | h | h | h
  · rw [GStep.label, h] at hmem; simp [Register_key, Register_keyRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Corrupt_Ltk, Corrupt_LtkRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_init, Alice_initRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_send, Alice_sendRule] at hmem
  · -- Alice_recvAndSend: `Secret(A, B, Y^x)`
    set τa := (dt[i]'hi).valuation with hτa
    have hlab : (dt[i]'hi).label = ↑(Alice_recvAndSendRule.actions.map
        (·.evalT registry.theory τa)) := by rw [GStep.label, h, hth]; rfl
    rw [hlab, TamaleanDHExample.KeyAlgebra.alice_recvAndSend_actions] at hmem
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GAction.ProtoAction.injEq, reduceCtorEq, false_and, List.cons.injEq, and_true,
      false_or, or_false, true_and] at hmem
    obtain ⟨hA, hB, hm⟩ := hmem
    rcases TamaleanDHExample.SignatureOrigin.alice_commit_origin htr hi h with
      ⟨r, hr, _, hbob, hmsg, -⟩ | ⟨k, hk, hki, hl⟩
    · left
      apply noK
      intro p hK
      -- Alice's exponent: an honest ephemeral
      obtain ⟨s, hpre, hSt, -⟩ := TamaleanDHExample.SignatureOrigin.alice_recvAndSend_state htr hi h
      obtain ⟨p0, hp0, hAS, hFr0, -, nx, hnx⟩ :=
        TamaleanDHExample.SignatureOrigin.stAlice1_origin htr hpre hSt
      have hx : EphUse dt nx := ⟨p0, hp0, hnx ▸ hFr0, .inl hAS⟩
      -- Bob's exponent: an honest ephemeral
      obtain ⟨-, -, hyfr, -⟩ := TamaleanDHExample.SignatureOrigin.bob_step_facts htr hr hbob
      obtain ⟨ny, hny⟩ : ∃ n, N ((dt[r]'hr).valuation ⟨5⟩) = .fresh n := by
        revert hyfr
        cases N ((dt[r]'hr).valuation ⟨5⟩) with
        | fresh n => exact fun _ => ⟨n, rfl⟩
        | const _ => exact fun h => absurd h id
        | func _ _ => exact fun h => absurd h id
      have hFr1 := TamaleanDHExample.SignatureOrigin.consumes_of_premise htr hr (k := 5) (by
        rw [hbob]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      have hy : EphUse dt ny := ⟨r, hr, hny ▸ hFr1, .inr hbob⟩
      -- the key is `'g'^(y*x)`
      simp only [TamaleanDHExample.KeyAlgebra.aliceIn, TamaleanDHExample.KeyAlgebra.bobOut,
        TamaleanDHExample.KeyAlgebra.normTerm_sign, TamaleanDHExample.KeyAlgebra.normTerm_format,
        GTerm.func.injEq, List.cons.injEq, true_and, and_true] at hmsg
      obtain ⟨⟨-, -, -, hY⟩, -⟩ := hmsg
      rw [hm] at hK
      rw [key_nf hY hny hnx] at hK
      exact dh_key_secret htr hfu hx hy p hK
    · -- `KU(skB)` logged before `i`: `B` was corrupted before `i`
      right; right
      obtain ⟨c, hc, hcl, hl'⟩ := TamaleanDHExample.KeySecrecy.alice_recvAndSend_peer_secrecy
        htr hfu hi h (.inl (TamaleanDHExample.SignatureOrigin.kuAt_of_label htr hk hl))
      exact ⟨c, ⟨hc, by rw [hB]; exact hl'⟩, by omega⟩
  · rw [GStep.label, h] at hmem; simp [Bob_init, Bob_initRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Bob_recvAndSend, Bob_recvAndSendRule] at hmem
  · -- Bob_recv: `Secret(A, B, X^y)`
    set τb := (dt[i]'hi).valuation with hτb
    have hlab : (dt[i]'hi).label = ↑(Bob_recvRule.actions.map
        (·.evalT registry.theory τb)) := by rw [GStep.label, h, hth]; rfl
    rw [hlab, TamaleanDHExample.KeyAlgebra.bob_recv_actions] at hmem
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GAction.ProtoAction.injEq, reduceCtorEq, false_and, List.cons.injEq, and_true,
      false_or, or_false, true_and] at hmem
    obtain ⟨hA, hB, hm⟩ := hmem
    rcases TamaleanDHExample.SignatureOrigin.bob_commit_origin htr hi h with
      ⟨r, hr, _, halice, hmsg, -⟩ | ⟨k, hk, hki, hl⟩
    · left
      apply noK
      intro p hK
      -- Bob's exponent
      obtain ⟨s, hpre, hSt, -⟩ := TamaleanDHExample.SignatureOrigin.bob_recv_state htr hi h
      obtain ⟨q0, hq0, hBR, hFr0, -, ny, hny⟩ :=
        TamaleanDHExample.SignatureOrigin.stBob1_origin htr hpre hSt
      have hy : EphUse dt ny := ⟨q0, hq0, hny ▸ hFr0, .inr hBR⟩
      -- Alice's exponent
      obtain ⟨s', hpre', hSt', -⟩ :=
        TamaleanDHExample.SignatureOrigin.alice_recvAndSend_state htr hr halice
      obtain ⟨p0, hp0, hAS, hFr1, -, nx, hnx⟩ :=
        TamaleanDHExample.SignatureOrigin.stAlice1_origin htr hpre' hSt'
      have hx : EphUse dt nx := ⟨p0, hp0, hnx ▸ hFr1, .inl hAS⟩
      simp only [TamaleanDHExample.KeyAlgebra.bobIn, TamaleanDHExample.KeyAlgebra.aliceOut,
        TamaleanDHExample.KeyAlgebra.normTerm_sign, TamaleanDHExample.KeyAlgebra.normTerm_format,
        GTerm.func.injEq, List.cons.injEq, true_and, and_true] at hmsg
      obtain ⟨⟨-, -, -, hX⟩, -⟩ := hmsg
      rw [hm] at hK
      rw [key_nf hX hnx hny] at hK
      exact dh_key_secret htr hfu hy hx p hK
    · -- `KU(skA)` logged before `i`: `A` was corrupted before `i`
      right; left
      obtain ⟨c, hc, hcl, hl'⟩ := TamaleanDHExample.KeySecrecy.bob_recv_peer_secrecy
        htr hfu hi h (.inl (TamaleanDHExample.SignatureOrigin.kuAt_of_label htr hk hl))
      exact ⟨c, ⟨hc, by rw [hA]; exact hl'⟩, by omega⟩

/-- **`lemma forward_secrecy` of `dh.spthy`**, modulo all its equations (the DH group, the six
destructor equations and the verify equation): exactly `Properties.forwardSecrecy`.  The
checker-level proof over the base model is carried to `DH.registry` by
`Modulo.holds_of_base`. -/
theorem forward_secrecy_proved : TamaleanDHExample.Properties.forwardSecrecy :=
  TamaleanDHExample.Modulo.holds_of_base (by decide) fs_checker

end TamaleanDHExample.ForwardSecrecy.Assembly
