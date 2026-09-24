import TamaleanDHExample.Model
import TamaleanTheories.DHGroup.Atoms

/-!
# Key exposure over `diffie-hellman ⊎ destructors`

The long-term-key secrecy argument for the signed-DH model cannot run on "subterm": `pk(~sk)`
and `sign(m, ~sk)` are public, yet `~sk` must stay secret.  What the attacker can get *out of*
a term is what its deconstruction rules reach — and over the full DH theory, what a
construction step can *collapse onto*.  This file defines that notion for the registry's own
carrier (`registry.theory`, i.e. Tamarin's full `diffie-hellman` together with the model's six
destructor equations) and proves the closure facts the secrecy induction consumes.

## The notion

`Exposed n T` — the fresh name `~n` is reachable from the root of `T` through

* the **message** argument of `sign` (the rule `extract(sign(m, k)) = m`),
* **any field** of a five-field `format` (`ex1` … `ex5`),
* **any DH-layer position**: every argument of `exp`, `mult`, `inv` (and the 0-ary `one`,
  `DH-neutral`, which have none).

It does **not** pass through `pk`, the **key** argument of `sign`, `verify`, `true`, `pair`
(this registry declares no `fst`/`snd`), or the destructor symbols themselves.

The DH clause is a deliberate **over-approximation**: `Exposed ~5 ('g'^~5)` holds although the
attacker cannot take a discrete logarithm.  Treating every DH-layer atom as exposed is what makes
the construction case provable without modelling the attacker's DH algebra: whatever the
normalizer does at a DH symbol, the result's DH-layer atoms are DH-layer atoms of the arguments
(`TamaleanTheories.DHGroup.top_layerAtomsClosed`).  It costs nothing for long-term keys, which
never sit in a DH position of an honest output.

## The closure facts

The secrecy induction quantifies over every term that exposes the key (the *key proof
technique*: `∀ T, Exposed n T → KU T / KD T available before p → goal`), so it needs, for each
way the attacker learns a term, that an exposing conclusion had an exposing premise:

* **(i) construction at a foreign constructor** (`sign`, `pk`, `verify`, `true`, `format`,
  `pair`): `exposed_construct_opaque` — normalization is argument-wise there, and `pk` and the
  key position of `sign` shield (`not_exposed_pk`, `exposed_sign_iff`);
* **(ii) construction at a DH symbol**: `exposed_construct_dh`, from the layer-atom law;
* **(iii) deconstruction**: `exposed_deconstruct` — for each of the six destructor axioms, an
  exposing result came from an exposing **`KD` carrier** (the premise the rule deconstructs);
  as a statement about the generated attacker rule, `exposed_kdApply`;
* **(iv) theory deconstruction** (`d_exp`, …: `KD` of a DH symbol over known arguments): again
  `exposed_nrm_func`, since every argument is a `KD` or `KU` premise.

(i) and (ii), and the destructor heads as well, combine into one law with no side condition on
the head: `exposed_nrm_func` — **normalization never invents exposure**; as a statement about
the generated construction rules, `exposed_kuApply`.

All attacker rules at once: `exposed_attacker_premise` (rule level) and `exposed_attacker_step`
(on the facts of a `GTransition`) — a default-attacker step concluding an exposing `KU`/`KD` fact
had an exposing `KU`, `KD`, `Fr` (`gen_fresh`) or `Out` (`irecv`) premise.  That is the whole
attacker half of the secrecy induction's step case; what remains for secrecy is the protocol
half (which honest `Out`s can expose a long-term key) and fresh-name uniqueness.

## Decidability

`Exposed` is decidable (`exposedB`, `exposed_iff`), so the sanity checks at the end are `decide`.
-/

namespace TamaleanDHExample.KeyExposure

open TamaleanCore TamaleanCore.Normalization
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory
open TamaleanTheories.DHGroup (dhLayer dhAtoms layerAtoms mem_layerAtoms_func_in
  layerAtoms_func_out top_layerAtomsClosed)

/-- Ground terms of the model. -/
abbrev Term := protocolSig.GTerm

/-- Term patterns of the model. -/
abbrev TermPattern := protocolSig.GTermPattern

/-- **The DH layer** of the model: `exp`, `mult`, `inv`, `one`, `DH_neutral`. -/
abbrev dhSym (f : Fun) : Bool := dhLayer theorySymbols f

/-- The registry's normalizer: Tamarin's full DH theory together with the six destructor
equations. -/
abbrev nrm : Term → Term := registry.theory.normTerm

/-! ## The notion -/

/-- **`~n` is exposed in `T`**: reachable from the root through the message of a `sign`, a field
of a `format`, or any DH-layer position — and through nothing else. -/
inductive Exposed (n : Nat) : Term → Prop
  | fresh : Exposed n (.fresh n)
  /-- `extract(sign(m, k)) = m`: the message is exposed, the key is not. -/
  | sign {m k : Term} : Exposed n m → Exposed n (.func Fun.sign [m, k])
  /-- `exᵢ(format(x₁, …, x₅)) = xᵢ`: every field is exposed. -/
  | format {x₁ x₂ x₃ x₄ x₅ x : Term} : x ∈ [x₁, x₂, x₃, x₄, x₅] → Exposed n x →
      Exposed n (.func Fun.format [x₁, x₂, x₃, x₄, x₅])
  /-- The over-approximation: every DH-layer position is exposed. -/
  | dh {f : Fun} {args : List Term} {a : Term} : dhSym f = true → a ∈ args → Exposed n a →
      Exposed n (.func f args)

/-! ### Decidability -/

mutual

/-- `Exposed`, as a structurally recursive `Bool`. -/
def exposedB (n : Nat) : Term → Bool
  | .fresh m => decide (m = n)
  | .const _ => false
  | .func f args =>
      (dhSym f && exposedAnyB n args) ||
      (decide (f = Fun.format) && args.length == 5 && exposedAnyB n args) ||
      (decide (f = Fun.sign) && args.length == 2 && exposedHeadB n args)

/-- Some element is exposed. -/
def exposedAnyB (n : Nat) : List Term → Bool
  | [] => false
  | t :: ts => exposedB n t || exposedAnyB n ts

/-- The first element is exposed. -/
def exposedHeadB (n : Nat) : List Term → Bool
  | [] => false
  | t :: _ => exposedB n t

end

theorem exposedAnyB_iff {n : Nat} :
    ∀ {l : List Term}, exposedAnyB n l = true ↔ ∃ t ∈ l, exposedB n t = true
  | [] => by simp [exposedAnyB]
  | t :: ts => by
      simp only [exposedAnyB, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
      rw [exposedAnyB_iff]

theorem exposedHeadB_iff {n : Nat} {l : List Term} :
    exposedHeadB n l = true ↔ ∃ t ts, l = t :: ts ∧ exposedB n t = true := by
  cases l with
  | nil => simp [exposedHeadB]
  | cons t ts => simp [exposedHeadB]

theorem exposedB_func {n : Nat} {f : Fun} {args : List Term} :
    exposedB n (.func f args) =
      ((dhSym f && exposedAnyB n args) ||
        (decide (f = Fun.format) && args.length == 5 && exposedAnyB n args) ||
        (decide (f = Fun.sign) && args.length == 2 && exposedHeadB n args)) := by
  simp only [exposedB]

theorem exposed_of_exposedB {n : Nat} : ∀ {t : Term}, exposedB n t = true → Exposed n t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh m =>
      intro h
      simp only [exposedB, decide_eq_true_eq] at h
      subst h; exact .fresh
  | const c => intro h; simp [exposedB] at h
  | func f args ih =>
      intro h
      rw [exposedB_func, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · rw [Bool.and_eq_true] at h
        obtain ⟨hf, hany⟩ := h
        obtain ⟨a, ha, hea⟩ := exposedAnyB_iff.mp hany
        exact .dh hf ha (ih a ha hea)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨rfl, hl⟩, hany⟩ := h
        obtain ⟨a, ha, hea⟩ := exposedAnyB_iff.mp hany
        match args, hl, ha, ih with
        | [x₁, x₂, x₃, x₄, x₅], _, ha, ih => exact .format ha (ih a ha hea)
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨rfl, hl⟩, hhd⟩ := h
        obtain ⟨m, ts, rfl, hm⟩ := exposedHeadB_iff.mp hhd
        match ts, hl, ih with
        | [k], _, ih => exact .sign (ih m (by simp) hm)

theorem exposedB_of_exposed {n : Nat} {t : Term} (h : Exposed n t) : exposedB n t = true := by
  induction h with
  | fresh => simp [exposedB]
  | sign _ ih =>
      rw [exposedB_func]
      simp [exposedHeadB, ih]
  | @format x₁ x₂ x₃ x₄ x₅ x hx _ ih =>
      rw [exposedB_func]
      have : exposedAnyB n [x₁, x₂, x₃, x₄, x₅] = true := exposedAnyB_iff.mpr ⟨x, hx, ih⟩
      simp [this]
  | dh hf ha _ ih =>
      rw [exposedB_func]
      have := exposedAnyB_iff.mpr ⟨_, ha, ih⟩
      simp [hf, this]

/-- **`Exposed` is decided by `exposedB`.** -/
theorem exposed_iff {n : Nat} {t : Term} : Exposed n t ↔ exposedB n t = true :=
  ⟨exposedB_of_exposed, exposed_of_exposedB⟩

instance (n : Nat) (t : Term) : Decidable (Exposed n t) :=
  decidable_of_iff _ exposed_iff.symm

/-! ### Basic facts -/

/-- Exposure refines containment. -/
theorem Exposed.subterm {n : Nat} {t : Term} (h : Exposed n t) : (GTerm.fresh n).IsSubterm t := by
  induction h with
  | fresh => exact .refl _
  | sign _ ih => exact .func (by simp) ih
  | format hx _ ih => exact .func hx ih
  | dh _ ha _ ih => exact .func ha ih

/-- **`pk` shields**: nothing is exposed under a public key. -/
theorem not_exposed_pk {n : Nat} (args : List Term) : ¬ Exposed n (.func Fun.pk args) := by
  intro h
  cases h with
  | dh hf _ _ => exact absurd hf (by decide)

/-- **The key position of `sign` shields**: a signature exposes exactly what its message
exposes. -/
theorem exposed_sign_iff {n : Nat} {m k : Term} :
    Exposed n (.func Fun.sign [m, k]) ↔ Exposed n m := by
  constructor
  · intro h
    cases h with
    | sign hm => exact hm
    | dh hf _ _ => exact absurd hf (by decide)
  · exact .sign

/-- A `verify` application exposes nothing. -/
theorem not_exposed_verify {n : Nat} (args : List Term) : ¬ Exposed n (.func Fun.verify args) := by
  intro h
  cases h with
  | dh hf _ _ => exact absurd hf (by decide)

/-- **Off the DH layer, exposure is at the head**: an exposing application of a non-DH symbol
exposes through one of its arguments (for `sign`, the message; for `format`, a field; for
everything else, never). -/
theorem exposed_func_offLayer {n : Nat} {f : Fun} {args : List Term} (hf : dhSym f = false)
    (h : Exposed n (.func f args)) : ∃ a ∈ args, Exposed n a := by
  cases h with
  | sign hm => exact ⟨_, by simp, hm⟩
  | format hx hxe => exact ⟨_, hx, hxe⟩
  | dh hf' _ _ => rw [hf] at hf'; cases hf'

/-- **Exposure lives on the DH-layer atoms**: `~n` is exposed in `T` exactly when it is exposed
in one of `T`'s DH-layer atoms. -/
theorem exposed_iff_atoms {n : Nat} {t : Term} :
    Exposed n t ↔ ∃ w ∈ dhAtoms theorySymbols t, Exposed n w := by
  constructor
  · intro h
    induction h with
    | fresh => exact ⟨_, by simp, .fresh⟩
    | @sign m k hm _ =>
        refine ⟨.func Fun.sign [m, k], ?_, .sign hm⟩
        rw [dhAtoms, layerAtoms_func_out (by decide)]
        exact List.mem_singleton_self _
    | @format x₁ x₂ x₃ x₄ x₅ x hx hxe _ =>
        refine ⟨.func Fun.format [x₁, x₂, x₃, x₄, x₅], ?_, .format hx hxe⟩
        rw [dhAtoms, layerAtoms_func_out (by decide)]
        exact List.mem_singleton_self _
    | dh hf ha _ ih =>
        obtain ⟨w, hw, hew⟩ := ih
        exact ⟨w, (mem_layerAtoms_func_in hf).mpr ⟨_, ha, hw⟩, hew⟩
  · induction t using GTerm.inductionOn with
    | fresh m =>
        rintro ⟨w, hw, hew⟩
        simp only [dhAtoms, TamaleanTheories.DHGroup.layerAtoms_fresh,
          List.mem_singleton] at hw
        subst hw; exact hew
    | const c =>
        rintro ⟨w, hw, hew⟩
        simp only [dhAtoms, TamaleanTheories.DHGroup.layerAtoms_const,
          List.mem_singleton] at hw
        subst hw; exact hew
    | func f args ih =>
        rintro ⟨w, hw, hew⟩
        cases hf : dhSym f with
        | true =>
            obtain ⟨a, ha, hwa⟩ := (mem_layerAtoms_func_in hf).mp hw
            exact .dh hf ha (ih a ha ⟨w, hwa, hew⟩)
        | false =>
            have hw' : w ∈ layerAtoms (dhLayer theorySymbols) (.func f args) := hw
            rw [layerAtoms_func_out hf, List.mem_singleton] at hw'
            subst hw'; exact hew

/-! ## The registry's normalizer, head by head -/

theorem nrm_eq :
    nrm = norm (destrTop (TamaleanTheories.DHGroup.rtheory theorySymbols) destructors) := rfl

/-- DH symbols carry no destructor rule. -/
theorem ruleFor_dh {f : Fun} (hf : dhSym f = true) : destructors.ruleFor f = none := by
  cases f <;> first | rfl | exact absurd hf (by decide)

/-- At a DH symbol the registry's normalizer is the DH group's `top` on normalized
arguments. -/
theorem nrm_dh {f : Fun} (hf : dhSym f = true) (ts : List Term) :
    nrm (.func f ts) = TamaleanTheories.DHGroup.top theorySymbols f (ts.map nrm) := by
  show norm (destrTop _ destructors) (.func f ts) = _
  rw [norm_func, destrTop_of_none _ _ (ruleFor_dh hf)]
  rfl

/-- Off the DH layer, the DH group's `top` is `GTerm.func`. -/
theorem top_offLayer {f : Fun} (hf : dhSym f = false) (cs : List Term) :
    TamaleanTheories.DHGroup.top theorySymbols f cs = .func f cs := by
  refine TamaleanTheories.DHGroup.top_id theorySymbols f cs ?_ ?_
  · rintro ⟨h | h, _⟩ <;> (subst h; exact absurd hf (by decide))
  · rintro ⟨h, _⟩; subst h; exact absurd hf (by decide)

/-- At a combined-opaque head (a constructor foreign to the DH theory, without a destructor
rule), normalization is argument-wise. -/
theorem nrm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (ts : List Term) :
    nrm (.func f ts) = .func f (ts.map nrm) :=
  rtheory.gated.argwise f hf ts

theorem dhSym_of_opaque {f : Fun} (hf : rtheory.isOpaque f = true) : dhSym f = false := by
  revert hf; cases f <;> decide

/-! ## (iii) Deconstruction: the six destructor axioms -/

/-- **Each destructor axiom's result is exposed only if its carrier is**, at any valuation:
`extract(sign(m, k)) = m` and `exᵢ(format(x₁, …, x₅)) = xᵢ`.  The carrier is the argument the
result occurs in — the one the generated attacker rule consumes as `KD`. -/
theorem exposed_axiom_carrier {n : Nat} {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) (τ : protocolSig.TermValuation) (h : Exposed n (ax.rule.rhs.eval τ)) :
    ∃ p ∈ ax.rule.args, ax.rule.rhs.occursIn p = true ∧ Exposed n (p.eval τ) := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨_, List.mem_singleton_self _, rfl, ?_⟩ <;>
    simp only [extractAxiom, ex1Axiom, ex2Axiom, ex3Axiom, ex4Axiom, ex5Axiom,
      GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil] at h ⊢
  · exact .sign h
  all_goals exact .format (by simp) h

/-- The destructor rules of the carrier are the axioms' rules. -/
theorem mem_destructors {r : GRewriteRule protocolSig.toGTermSignature}
    (hr : r ∈ destructors.rules) : ∃ ax ∈ axioms, ax.rule = r := by
  have : r ∈ axioms.map (·.rule) := hr
  obtain ⟨ax, hax, rfl⟩ := List.mem_map.mp this
  exact ⟨ax, hax, rfl⟩

/-- On a carrier pattern, the registry's normalizer commutes with evaluation: `sign` and
`format` are argument-wise. -/
theorem nrm_eval_carrier {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) {p : TermPattern} (hp : p ∈ ax.rule.args) (ρ : protocolSig.TermValuation) :
    nrm (p.eval ρ) = p.eval (fun x => nrm (ρ x)) := by
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [extractAxiom, ex1Axiom, ex2Axiom, ex3Axiom, ex4Axiom, ex5Axiom,
      List.mem_singleton] at hp <;>
    subst hp <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil] <;>
    exact nrm_argwise (by decide) _

/-- **(iii) Deconstruction closure.**  For each of the six destructor axioms, if the
(normalized) result of deconstruction exposes `~n`, so does the (normalized) carrier the
attacker deconstructed. -/
theorem exposed_deconstruct {n : Nat} {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) (ρ : protocolSig.TermValuation)
    (h : Exposed n (nrm (ax.rule.rhs.eval ρ))) :
    ∃ p ∈ ax.rule.args, ax.rule.rhs.occursIn p = true ∧ Exposed n (nrm (p.eval ρ)) := by
  have hrhs : nrm (ax.rule.rhs.eval ρ) = ax.rule.rhs.eval (fun x => nrm (ρ x)) := by
    simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hrhs] at h
  obtain ⟨p, hp, hocc, hexp⟩ := exposed_axiom_carrier hax _ h
  exact ⟨p, hp, hocc, by rwa [nrm_eval_carrier hax hp]⟩

/-- **(iii), at the generated attacker rule**: an exposing conclusion `KD(rhs)` of a `kdApply`
step had an exposing `KD` premise. -/
theorem exposed_kdApply {n : Nat} {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) (ρ : protocolSig.TermValuation)
    (h : Exposed n (nrm (ax.rule.rhs.eval ρ))) :
    ∃ p, GFactPattern.KD p ∈ (AttackerRules.kdApplyRule protocolSig ax.rule).premises ∧
      Exposed n (nrm (p.eval ρ)) := by
  obtain ⟨p, hp, hocc, hexp⟩ := exposed_deconstruct hax ρ h
  refine ⟨p, ?_, hexp⟩
  simp only [AttackerRules.kdApplyRule, List.mem_map]
  exact ⟨p, hp, by simp [hocc]⟩

/-! ## (i) and (ii) Construction -/

/-- **(i) Construction at a foreign constructor** (`sign`, `pk`, `verify`, `true`, `format`,
`pair`): normalization is argument-wise, and only `sign`'s message and `format`'s fields pass
exposure up — `pk` and the key of `sign` shield. -/
theorem exposed_construct_opaque {n : Nat} {f : Fun} (hf : rtheory.isOpaque f = true)
    (ts : List Term) (h : Exposed n (nrm (.func f ts))) : ∃ t ∈ ts, Exposed n (nrm t) := by
  rw [nrm_argwise hf] at h
  obtain ⟨c, hc, hec⟩ := exposed_func_offLayer (dhSym_of_opaque hf) h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact ⟨t, ht, hec⟩

/-- **(ii) Construction at a DH symbol**, from the layer-atom law: the exposing DH-layer atom of
the result is a DH-layer atom of a normalized argument.  Cancellation may *remove* exposure
(`~5 · ~5⁻¹ = one`); it never *creates* it. -/
theorem exposed_construct_dh {n : Nat} {f : Fun} (hf : dhSym f = true) (ts : List Term)
    (h : Exposed n (nrm (.func f ts))) : ∃ t ∈ ts, Exposed n (nrm t) := by
  rw [nrm_dh hf] at h
  obtain ⟨w, hw, hew⟩ := exposed_iff_atoms.mp h
  obtain ⟨c, hc, hwc⟩ := top_layerAtomsClosed theorySymbols f hf _ w hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  exact ⟨t, ht, exposed_iff_atoms.mpr ⟨w, hwc, hew⟩⟩

/-- (ii) with normalized arguments: literally an argument. -/
theorem exposed_construct_dh_of_normal {n : Nat} {f : Fun} (hf : dhSym f = true)
    {ts : List Term} (hts : ∀ t ∈ ts, nrm t = t) (h : Exposed n (nrm (.func f ts))) :
    ∃ t ∈ ts, Exposed n t := by
  obtain ⟨t, ht, hexp⟩ := exposed_construct_dh hf ts h
  exact ⟨t, ht, by rwa [hts t ht] at hexp⟩

/-- **Normalization never invents exposure** — at every head, with no side condition: a DH
symbol (ii), a foreign constructor (i), or a destructor (whose projection is exposed only if
the carrier it projects from is, by (iii); a stuck destructor application exposes nothing). -/
theorem exposed_nrm_func {n : Nat} (f : Fun) (ts : List Term)
    (h : Exposed n (nrm (.func f ts))) : ∃ t ∈ ts, Exposed n (nrm t) := by
  cases hdh : dhSym f with
  | true => exact exposed_construct_dh hdh ts h
  | false =>
      suffices hs : ∃ c ∈ ts.map nrm, Exposed n c by
        obtain ⟨c, hc, hec⟩ := hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
        exact ⟨t, ht, hec⟩
      have h' : Exposed n
          (destrTop (TamaleanTheories.DHGroup.rtheory theorySymbols) destructors f
            (ts.map nrm)) := by
        have := h
        rw [nrm_eq, norm_func] at this
        exact this
      cases hr : destructors.ruleFor f with
      | none =>
          rw [destrTop_of_none _ _ hr] at h'
          exact exposed_func_offLayer hdh (by rwa [← top_offLayer hdh (ts.map nrm)])
      | some r =>
          cases hm : dmatchList r.args (ts.map nrm) [] with
          | none =>
              rw [destrTop_of_nomatch _ _ hr hm] at h'
              exact exposed_func_offLayer hdh (by rwa [← top_offLayer hdh (ts.map nrm)])
          | some σ =>
              rw [destrTop_of_match _ _ hr hm] at h'
              obtain ⟨hrmem, _⟩ := destructors.ruleFor_some hr
              obtain ⟨ax, hax, rfl⟩ := mem_destructors hrmem
              have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
              obtain ⟨p, hp, _, hexp⟩ := exposed_axiom_carrier hax _ h'
              exact ⟨_, hargs ▸ List.mem_map_of_mem hp, hexp⟩

/-- **(i)+(ii), at the generated attacker rule**: an exposing conclusion `KU(f(x₀,…))` of a
`kuApply f` step had an exposing `KU` premise. -/
theorem exposed_kuApply {n : Nat} (f : Fun) (ρ : protocolSig.TermValuation) {c : TermPattern}
    (hc : GFactPattern.KU c ∈ (AttackerRules.kuApplyRule protocolSig f).conclusions)
    (h : Exposed n (nrm (c.eval ρ))) :
    ∃ p, GFactPattern.KU p ∈ (AttackerRules.kuApplyRule protocolSig f).premises ∧
      Exposed n (nrm (p.eval ρ)) := by
  simp only [AttackerRules.kuApplyRule, List.mem_singleton, GFactPattern.KU.injEq] at hc
  subst hc
  rw [GTermPattern.eval_func] at h
  obtain ⟨t, ht, hexp⟩ := exposed_nrm_func f _ h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  refine ⟨p, ?_, hexp⟩
  simp only [AttackerRules.kuApplyRule]
  exact List.mem_map_of_mem hp

/-! ## One attacker step never invents exposure -/

/-- A constant exposes nothing. -/
theorem not_exposed_const {n : Nat} {t : Term} (ht : t.IsConst) : ¬ Exposed n t := by
  intro h
  cases h <;> simp [GTerm.IsConst] at ht

/-- **Every attacker step that concludes an exposing `KU`/`KD` fact has an exposing premise.**
For a rule of the default attacker whose side conditions hold at `ρ`, if the normalized
conclusion `KU c` or `KD c` exposes `~n`, then some premise — a `KU` or `KD` fact (construction,
deconstruction, coercion), an `Fr` fact (the attacker's own fresh name, `gen_fresh`), or an `Out`
fact (the network, `irecv`) — carries a pattern whose normalized instance exposes `~n`.  `pub`
concludes a constant, which exposes nothing; `fr`, `isend` and `iequality` conclude no `K` fact.

This is the step case of the secrecy induction for the attacker rules, all at once: `KU`/`KD`
premises go to the induction hypothesis, `Fr` to fresh-name uniqueness, `Out` to the protocol's
output analysis. -/
theorem exposed_attacker_premise {n : Nat} {lr : GLawfulProtocolRule protocolSig}
    (hlr : lr ∈ defaultAttackerRules protocolSig axioms builtinSymbols)
    (ρ : protocolSig.TermValuation)
    (hside : ∀ sc ∈ lr.rule.sideConditions, sc.evalT registry.theory ρ)
    {c : TermPattern}
    (hc : GFactPattern.KU c ∈ lr.rule.conclusions ∨ GFactPattern.KD c ∈ lr.rule.conclusions)
    (h : Exposed n (nrm (c.eval ρ))) :
    ∃ p, (GFactPattern.KU p ∈ lr.rule.premises ∨ GFactPattern.KD p ∈ lr.rule.premises ∨
        GFactPattern.Fr p ∈ lr.rule.premises ∨ GFactPattern.Out p ∈ lr.rule.premises) ∧
      Exposed n (nrm (p.eval ρ)) := by
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hku) | hkd) | hkdt
  · -- fr: concludes `Fr`
    simp [AttackerRules.fr] at hc
  · -- coerce: `KD x → KU x`
    simp only [AttackerRules.coerce, List.mem_singleton, GFactPattern.KU.injEq,
      reduceCtorEq, or_false] at hc
    subst hc
    exact ⟨_, Or.inr (Or.inl (by simp [AttackerRules.coerce])), h⟩
  · -- pub: concludes a constant
    simp only [AttackerRules.pub, List.mem_singleton, GFactPattern.KU.injEq,
      reduceCtorEq, or_false] at hc
    subst hc
    have hconst := hside (.isConst AttackerRules.x) (by simp [AttackerRules.pub])
    exact absurd h (not_exposed_const hconst)
  · -- gen_fresh: `Fr x → KU x`
    simp only [AttackerRules.genFresh, List.mem_singleton, GFactPattern.KU.injEq,
      reduceCtorEq, or_false] at hc
    subst hc
    exact ⟨_, Or.inr (Or.inr (Or.inl (by simp [AttackerRules.genFresh]))), h⟩
  · -- isend: concludes `In`
    simp [AttackerRules.isend] at hc
  · -- irecv: `Out x → KD x`
    simp only [AttackerRules.irecv, List.mem_singleton, GFactPattern.KD.injEq,
      reduceCtorEq, false_or] at hc
    subst hc
    exact ⟨_, Or.inr (Or.inr (Or.inr (by simp [AttackerRules.irecv]))), h⟩
  · -- iequality: concludes nothing
    simp [AttackerRules.iequality] at hc
  · -- construction
    simp only [AttackerRules.kuApplyRules, List.mem_map] at hku
    obtain ⟨⟨f, _⟩, _, rfl⟩ := hku
    rcases hc with hc | hc
    · obtain ⟨p, hp, hexp⟩ := exposed_kuApply f ρ hc h
      exact ⟨p, Or.inl hp, hexp⟩
    · simp [AttackerRules.kuApplyRule] at hc
  · -- deconstruction
    simp only [AttackerRules.kdApplyRules, List.mem_map] at hkd
    obtain ⟨ax, hax, rfl⟩ := hkd
    rcases hc with hc | hc
    · simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at hc
    · simp only [AttackerRules.kdApply, AttackerRules.kdApplyRule, List.mem_singleton,
        GFactPattern.KD.injEq] at hc
      subst hc
      obtain ⟨p, hp, hexp⟩ := exposed_kdApply hax ρ h
      exact ⟨p, Or.inr (Or.inl hp), hexp⟩
  · -- theory deconstruction (`d_exp`, …): normalization never invents exposure, and every
    -- argument is a `KD` (position `i`) or `KU` (the others) premise
    obtain ⟨f, -, -, i, -, hr, -⟩ := AttackerRules.mem_kdTheoryRules protocolSig hkdt
    rw [hr] at hc ⊢
    rcases hc with hc | hc
    · simp [AttackerRules.kdTheoryRule] at hc
    · simp only [AttackerRules.kdTheoryRule, List.mem_singleton, GFactPattern.KD.injEq] at hc
      subst hc
      rw [GTermPattern.eval_func] at h
      obtain ⟨t, ht, hexp⟩ := exposed_nrm_func f _ h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      refine ⟨.metaVar ⟨k⟩, ?_, hexp⟩
      have hmem : (if k = i then GFactPattern.KD (.metaVar ⟨k⟩) else .KU (.metaVar ⟨k⟩)) ∈
          (AttackerRules.kdTheoryRule protocolSig f i).premises := by
        simp only [AttackerRules.kdTheoryRule]
        exact List.mem_map_of_mem hk
      by_cases hki : k = i
      · rw [if_pos hki] at hmem; exact Or.inr (Or.inl hmem)
      · rw [if_neg hki] at hmem; exact Or.inl hmem

/-- Reading a `K` fact of an instantiated fact list back to its pattern. -/
private theorem mem_evalT_KU {l : List (GFactPattern protocolSig)} {ρ : protocolSig.TermValuation}
    {t : Term} (h : GFact.KU t ∈ l.map (·.evalT registry.theory ρ)) :
    ∃ c, GFactPattern.KU c ∈ l ∧ t = nrm (c.eval ρ) := by
  obtain ⟨F, hF, heq⟩ := List.mem_map.mp h
  cases F <;> simp [GFactPattern.evalT, registry.theory.normFact_eq, GFactPattern.eval,
    GFact.mapTerms] at heq
  exact ⟨_, hF, heq.symm⟩

private theorem mem_evalT_KD {l : List (GFactPattern protocolSig)} {ρ : protocolSig.TermValuation}
    {t : Term} (h : GFact.KD t ∈ l.map (·.evalT registry.theory ρ)) :
    ∃ c, GFactPattern.KD c ∈ l ∧ t = nrm (c.eval ρ) := by
  obtain ⟨F, hF, heq⟩ := List.mem_map.mp h
  cases F <;> simp [GFactPattern.evalT, registry.theory.normFact_eq, GFactPattern.eval,
    GFact.mapTerms] at heq
  exact ⟨_, hF, heq.symm⟩

/-- **The attacker-step closure, on the facts of a trace step.**  In a transition of the
registry that fires a default-attacker rule, a concluded `KU t` or `KD t` exposing `~n` had a
premise fact — `KU u`, `KD u`, `Fr u` or `Out u` — with `u` exposing `~n`.  No side condition
beyond the transition itself: the side conditions and the carrier come from `GTransition`. -/
theorem exposed_attacker_step {n : Nat} {s s' : GState protocolSig} {ra : GStep protocolSig}
    (htr : GTransition registry s ra s')
    (hatt : ra.lawfulRule ∈ defaultAttackerRules protocolSig axioms builtinSymbols) {t : Term}
    (ht : GFact.KU t ∈ ra.conclusion ∨ GFact.KD t ∈ ra.conclusion) (h : Exposed n t) :
    ∃ u, (GFact.KU u ∈ ra.premise ∨ GFact.KD u ∈ ra.premise ∨ GFact.Fr u ∈ ra.premise ∨
      GFact.Out u ∈ ra.premise) ∧ Exposed n u := by
  have htheory := htr.theory_eq
  have hside : ra.sideConditionsHold := by cases htr; assumption
  obtain ⟨lr, ρ, T⟩ := ra
  simp only at htheory
  subst htheory
  simp only [GStep.conclusion, GStep.premise, Multiset.mem_coe] at ht ⊢
  have hc : ∃ c, (GFactPattern.KU c ∈ lr.rule.conclusions ∨
      GFactPattern.KD c ∈ lr.rule.conclusions) ∧ t = nrm (c.eval ρ) := by
    rcases ht with ht | ht
    · obtain ⟨c, hc, rfl⟩ := mem_evalT_KU ht
      exact ⟨c, Or.inl hc, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := mem_evalT_KD ht
      exact ⟨c, Or.inr hc, rfl⟩
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨p, hp, hexp⟩ := exposed_attacker_premise hatt ρ hside hc h
  refine ⟨nrm (p.eval ρ), ?_, hexp⟩
  have hmem : ∀ F ∈ lr.rule.premises,
      F.evalT registry.theory ρ ∈ lr.rule.premises.map (·.evalT registry.theory ρ) :=
    fun F hF => List.mem_map_of_mem hF
  rcases hp with hp | hp | hp | hp
  · exact Or.inl (hmem _ hp)
  · exact Or.inr (Or.inl (hmem _ hp))
  · exact Or.inr (Or.inr (Or.inl (hmem _ hp)))
  · exact Or.inr (Or.inr (Or.inr (hmem _ hp)))

/-! ## The hypotheses are dischargeable -/

example : rtheory.isOpaque Fun.sign = true := by decide
example : rtheory.isOpaque Fun.pk = true := by decide
example : rtheory.isOpaque Fun.format = true := by decide
example : dhSym Fun.exp = true := by decide
example : dhSym Fun.inv = true := by decide
example : dhSym Fun.extract = false := by decide
example : extractAxiom ∈ axioms := by simp [axioms]
example : ex3Axiom ∈ axioms := by simp [axioms]

/-! ## Sanity checks -/

/-- A fresh name exposes itself. -/
example : Exposed 5 (.fresh 5) := by decide
/-- …and no other. -/
example : ¬ Exposed 5 (.fresh 6) := by decide
/-- `pk` shields. -/
example : ¬ Exposed 5 (.func Fun.pk [.fresh 5]) := by decide
/-- The key of a signature is not exposed… -/
example : ¬ Exposed 5 (.func Fun.sign [.const "m", .fresh 5]) := by decide
/-- …its message is. -/
example : Exposed 5 (.func Fun.sign [.fresh 5, .fresh 7]) := by decide
/-- **The over-approximation, on purpose**: a DH exponent counts as exposed. -/
example : Exposed 5 (.func Fun.exp [.const "g", .fresh 5]) := by decide
/-- `pk` shields even under the DH layer. -/
example : ¬ Exposed 5 (.func Fun.exp [.func Fun.pk [.fresh 5], .fresh 3]) := by decide
/-- `verify` and `pair` (no destructor in this registry) expose nothing. -/
example : ¬ Exposed 5 (.func Fun.verify [.fresh 5, .fresh 5]) := by decide
example : ¬ Exposed 5 (.func Fun.pair [.fresh 5, .fresh 5]) := by decide

/-- Bob's honest output `sign(format('0', B, A, X, 'g'^~y), ~skB)`, with Alice's share `X`, does
not expose Bob's long-term key `~5`… -/
example : ¬ Exposed 5
    (.func Fun.sign [.func Fun.format [.const "0", .const "B", .const "A",
      .func Fun.exp [.const "g", .fresh 7], .func Fun.exp [.const "g", .fresh 8]], .fresh 5]) := by
  decide
/-- …but a share the attacker built from `~5` would sit exposed in a field. -/
example : Exposed 5
    (.func Fun.sign [.func Fun.format [.const "0", .const "B", .const "A",
      .func Fun.exp [.const "g", .fresh 5], .func Fun.exp [.const "g", .fresh 8]], .fresh 7]) := by
  decide

/-- DH-layer atoms: through `exp`, `mult`, `inv`… -/
example : dhAtoms theorySymbols
    (.func Fun.exp [.const "g", .func Fun.mult [.fresh 1, .func Fun.inv [.fresh 2]]]) =
      [.const "g", .fresh 1, .fresh 2] := by decide
/-- …stopping at a foreign head. -/
example : dhAtoms theorySymbols (.func Fun.exp [.func Fun.pk [.fresh 1], .fresh 2]) =
    [.func Fun.pk [.fresh 1], .fresh 2] := by decide

/-- Normalization removes exposure by cancellation (`~5 · ~5⁻¹ = one`)… -/
example : ¬ Exposed 5 (nrm (.func Fun.mult [.fresh 5, .func Fun.inv [.fresh 5]])) := by decide
/-- …and collapses (`('g'^~5)^(~5⁻¹) = 'g'`), but never creates it. -/
example : nrm (.func Fun.exp [.func Fun.exp [.const "g", .fresh 5], .func Fun.inv [.fresh 5]]) =
    .const "g" := by decide
/-- A destructor exposes what it projects: `extract(sign(~5, ~7))` normalizes to `~5`. -/
example : Exposed 5 (nrm (.func Fun.extract [.func Fun.sign [.fresh 5, .fresh 7]])) := by decide
/-- …and a stuck destructor application exposes nothing. -/
example : ¬ Exposed 5 (nrm (.func Fun.extract [.fresh 5])) := by decide

end TamaleanDHExample.KeyExposure
