import TamaleanDHExample.Model
import TamaleanTheories.DHGroup.Atoms

/-!
# Key exposure over `diffie-hellman ⊎ destructors`

Long-term-key secrecy for the signed-DH model cannot rest on "subterm": `pk(~sk)`
and `sign(m, ~sk)` are public, yet `~sk` must stay secret.  What the attacker can get *out of*
a term is what its deconstruction rules reach — and over the full DH theory, what a
construction step can *collapse onto*.  This file defines that notion for the registry's own
carrier (`registry.theory`, i.e. Tamarin's full `diffie-hellman` together with the model's six
destructor equations) and proves the one law the generic exposure analysis consumes.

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

## The law

The exposure analysis (`ExposureLaw.lean`, generic in `TamaleanCore.ExposureCover`) needs one
fact about the carrier: **normalization never invents exposure** (`exposed_nrm_func`).  It
follows from argument-wise normalization at the foreign constructors, the layer-atom law at the
DH symbols (`exposed_construct_dh`), and the six destructor equations, head by head
(`exposed_axiom_carrier`).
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


/-! ### Basic facts -/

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

/-! ## The six destructor equations -/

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

/-! ## Construction, and the law -/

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

end TamaleanDHExample.KeyExposure
