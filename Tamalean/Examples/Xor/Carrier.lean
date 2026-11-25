module

public import Tamalean.Examples.Xor.Model
public import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Core.Proof.Invariants.FreshOrigin
meta import Tamalean.Examples.Xor.Model
meta import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
meta import Tamalean.Core.Proof.Invariants.FreshOrigin
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# LAK06: the registry and its carrier

Facts about the generated registry that every proof file uses.

* **Discipline**: the registry is standard for the builtin's symbols, split as the default
  attacker followed by the five protocol rules, and every `Fr` fact is fresh-payload
  (`registry_standard`, `registry_split`, `registry_frFromFresh`), each by `decide`.
* **Carrier**: `nrm`, the registry's normalizer, is xor's normalizer with the two projections
  layered on top.  It is argument-wise at `h` and `pair` (`nrm_h`, `nrm_pair`), and at the
  xor symbols it is xor's `top` on normalized arguments (`nrm_theory`).  Every
  non-destructor symbol is one or the other (`fun_cases`).
* **The two carrier obligations of `KnowledgeInvariant.fresh_origin`**: the normalizer never
  invents a fresh atom as a subterm (`registry_normFreshSubterm`, the generic
  `withDestructors_theory_normFreshSubterm` at xor), and both destructor axioms project onto
  a direct argument of a normalized `pair` (`registry_projectsSubterm`).
-/

public section

namespace Tamalean.Examples.Xor.LAK06

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.Normalization

/-! ## The registry is standard and split -/

theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

theorem registry_split : ProtocolSplit registry axioms protocolRules builtinSymbols :=
  ⟨rfl, by decide⟩

theorem registry_frFromFresh : registry.frFromFresh :=
  GRuleRegistry.frFromFresh_of_B (by decide)

/-! ## The carrier -/

/-- Ground terms of the model. -/
abbrev Term := protocolSig.GTerm

/-- The registry's normalizer: xor (AC + unit + nilpotence) with the two projections. -/
abbrev nrm : Term → Term := registry.theory.normTerm

/-- The base theory: Tamarin's xor, before the model's destructors are layered on. -/
abbrev xorR : RTheory protocolSig.toGTermSignature :=
  Tamalean.Theories.Xor.xorTheory Fun.xor Fun.zero

theorem xor_disjoint : destructors.DisjointFrom xorR := ⟨by decide, by decide, by decide⟩

theorem xorR_composable : xorR.Composable := _root_.Tamalean.Theories.Xor.xorTheory_composable _ _

/-- The attacker's theory-deconstruction rules sit at symbols of the xor theory. -/
theorem builtin_theory {f : Fun} (hf : f ∈ builtinSymbols) : xorR.isOpaque f = false := by
  simp only [builtinSymbols, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> decide

theorem nrm_eq_norm : nrm = norm (destrTop xorR destructors) := rfl

theorem nrm_eq_withDestructors :
    nrm = (RTheory.withDestructors xorR destructors xorR_composable xor_disjoint).rNorm := rfl

@[simp] theorem nrm_nrm (t : Term) : nrm (nrm t) = nrm t :=
  registry.theory.normTerm_idempotent t

@[simp] theorem nrm_fresh (n : Nat) : nrm (.fresh n) = .fresh n := rfl
@[simp] theorem nrm_const (c : String) : nrm (.const c) = .const c := rfl

/-- Normalization is argument-wise at a combined-opaque head (`h`, `pair`). -/
theorem nrm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    nrm (.func f args) = .func f (args.map nrm) :=
  rtheory.gated.argwise f hf args

theorem nrm_h (a : Term) : nrm (.func Fun.h [a]) = .func Fun.h [nrm a] := by
  simpa using nrm_argwise (f := Fun.h) (by decide) [a]

theorem nrm_pair (a b : Term) : nrm (.func Fun.pair [a, b]) = .func Fun.pair [nrm a, nrm b] := by
  simpa using nrm_argwise (f := Fun.pair) (by decide) [a, b]

/-- At a symbol of the xor theory, the combined normalizer is xor's `top` on normalized
arguments (the destructor layer never fires there). -/
theorem nrm_theory {f : Fun} (hf : xorR.isOpaque f = false) (args : List Term) :
    nrm (.func f args) = xorR.top f (args.map nrm) := by
  rw [nrm_eq_norm, norm_func, destrTop_of_none xorR destructors
    (ruleFor_of_inTheory xorR destructors xor_disjoint hf)]

/-- Every non-destructor symbol is argument-wise for the combined carrier (`h`, `pair`) or a
symbol of the xor theory (`xor`, `zero`). -/
theorem fun_cases (f : Fun) (hf : protocolSig.isDestructor f = false) :
    rtheory.isOpaque f = true ∨ xorR.isOpaque f = false := by
  cases f <;> first | exact .inl (by decide) | exact .inr (by decide) | exact absurd hf (by decide)

/-! ## Reachable protocol state -/

/-- Facts in a reachable state are normalized. -/
theorem normFact_of_mem {dt : GDetailedTrace protocolSig} {i : Nat}
    {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {f : GFact protocolSig} (hf : f ∈ state) :
    registry.theory.normFact f = f := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  rcases hf with hlinear | hpersistent
  · exact hstateNorm.1 _ hlinear
  · exact hstateNorm.2 _ hpersistent

/-! ## Destructor projections -/

/-- Both destructor axioms project a direct argument of a `pair` carrier. -/
theorem axiom_carrier : ∀ ax ∈ axioms, ∃ ps : List protocolSig.GTermPattern,
    GTermPattern.func Fun.pair ps ∈ ax.rule.args ∧
    ax.rule.rhs.occursIn (.func Fun.pair ps) = true ∧ ax.rule.rhs ∈ ps := by
  intro ax hax
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl
  all_goals exact ⟨[.metaVar ⟨0⟩, .metaVar ⟨1⟩], by decide, by decide, by decide⟩

theorem nrm_eval_pair (ps : List protocolSig.GTermPattern) (tv : protocolSig.TermValuation) :
    nrm ((GTermPattern.func Fun.pair ps).eval tv) =
      .func Fun.pair ((ps.map (·.eval tv)).map nrm) := by
  rw [GTermPattern.eval_func, nrm_argwise (by decide)]

/-- A projected argument is a subterm of the normalized `pair` carrier. -/
theorem rhs_sub_carrier {ps : List protocolSig.GTermPattern} {rhs : protocolSig.GTermPattern}
    (hrhs : rhs ∈ ps) (tv : protocolSig.TermValuation) :
    (nrm (rhs.eval tv)).IsSubterm (nrm ((GTermPattern.func Fun.pair ps).eval tv)) := by
  rw [nrm_eval_pair]
  exact GTerm.IsSubterm.of_mem (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rhs, hrhs, rfl⟩, rfl⟩)

/-- **The deconstruction obligation of fresh origin**: both projections are subterms of their
normalized `pair` carrier. -/
theorem registry_projectsSubterm : ProjectsSubterm registry axioms := by
  refine ProjectsSubterm.of_noPath (fun ax hax tv => ?_) (by decide)
  obtain ⟨ps, hmem, hocc, hrhs⟩ := axiom_carrier ax hax
  exact ⟨_, hmem, hocc, rhs_sub_carrier hrhs tv⟩

/-- **The construction obligation of fresh origin**: normalization never invents a fresh atom
as a subterm (xor's `Composable` law, through the destructor layer). -/
theorem registry_normFreshSubterm : NormFreshSubterm registry.theory.normTerm :=
  withDestructors_theory_normFreshSubterm _ _ _ _

end Tamalean.Examples.Xor.LAK06
